package com.example.myapp;

import android.Manifest;
import android.app.Activity;
import android.app.PendingIntent;
import android.content.BroadcastReceiver;
import android.content.Context;
import android.content.Intent;
import android.content.IntentFilter;
import android.content.pm.PackageInfo;
import android.content.pm.PackageInstaller;
import android.content.pm.PackageManager;
import android.graphics.Bitmap;
import android.graphics.BitmapFactory;
import android.graphics.Color;
import android.graphics.Typeface;
import android.graphics.drawable.ColorDrawable;
import android.graphics.drawable.GradientDrawable;
import android.media.AudioManager;
import android.media.MediaPlayer;
import android.media.audiofx.Visualizer;
import android.net.Uri;
import android.os.Build;
import android.os.Bundle;
import android.os.Handler;
import android.os.Looper;
import android.provider.Settings;
import android.text.InputType;
import android.text.TextUtils;
import android.util.TypedValue;
import android.view.Gravity;
import android.view.KeyEvent;
import android.view.View;
import android.view.ViewGroup;
import android.view.Window;
import android.view.WindowInsets;
import android.view.WindowInsetsController;
import android.view.WindowManager;
import android.view.inputmethod.EditorInfo;
import android.view.inputmethod.InputMethodManager;
import android.widget.BaseAdapter;
import android.widget.EditText;
import android.widget.FrameLayout;
import android.widget.ImageView;
import android.widget.LinearLayout;
import android.widget.ListView;
import android.widget.TextView;

import org.json.JSONArray;
import org.json.JSONObject;

import java.io.BufferedReader;
import java.io.File;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.io.InputStream;
import java.io.InputStreamReader;
import java.io.OutputStream;
import java.net.HttpURLConnection;
import java.net.URL;
import java.net.URLEncoder;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.List;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

public class MainActivity extends Activity {

    private static final int MATCH = ViewGroup.LayoutParams.MATCH_PARENT;
    private static final int WRAP = ViewGroup.LayoutParams.WRAP_CONTENT;
    private static final int PERM_AUDIO = 7;

    private static final String[] FALLBACK_HOSTS = new String[]{
            "https://discoveryprovider.audius.co",
            "https://discoveryprovider2.audius.co",
            "https://discoveryprovider3.audius.co",
            "https://audius-discovery-1.cultur3stake.com",
            "https://dn-usa.audius.metadata.fyi"
    };

    private static final Pattern LRC_TAG = Pattern.compile("\\[(\\d{1,2}):(\\d{2})(?:\\.(\\d{1,3}))?\\]");
    private static final Pattern BRACKETS = Pattern.compile("[\\(\\[].*?[\\)\\]]");

    private float density;

    private FrameLayout root;
    private VisualizerView visView;

    private LinearLayout topBar;
    private FrameLayout.LayoutParams topBarLp;
    private EditText searchInput;
    private TextView btnFs;

    private LinearLayout resultsDrawer;
    private FrameLayout.LayoutParams resultsDrawerLp;
    private TextView resultsLabel;
    private TextView btnCloseResults;
    private ListView resultsList;
    private TextView statusView;

    private LinearLayout lyricsStage;
    private FrameLayout.LayoutParams lyricsStageLp;
    private TextView lyricPrev;
    private TextView lyricCurr;
    private TextView lyricNext;

    private LinearLayout bottomDock;
    private FrameLayout.LayoutParams bottomDockLp;
    private TextView btnPlayPause;
    private TextView nowTitle;
    private ProgressView progressView;
    private TextView timeLabel;

    private ImageView btnSettings;
    private LinearLayout settingsPanel;
    private TextView settingsVersion;
    private TextView settingsStatus;
    private TextView btnCheckUpdate;
    private TextView btnInstallUpdate;
    private int updateToken = 0;
    private boolean updating = false;
    private String pendingUpdateUrl = "";
    private String pendingUpdateVersion = "";
    private BroadcastReceiver installReceiver;
    private static final String UPDATE_ACTION_SUFFIX = ".UPDATE_INSTALL_STATUS";

    private TrackAdapter adapter;
    private final List<Track> tracks = new ArrayList<Track>();
    private final List<String> hosts = new ArrayList<String>();
    private final HashMap<String, Bitmap> artCache = new HashMap<String, Bitmap>();
    private String resultsHost = null;
    private int selectedTrackPos = -1;
    private boolean fullscreen = false;

    private int playToken = 0;
    private Track playingTrack = null;
    private List<String> playHosts = new ArrayList<String>();
    private int playHostIndex = 0;

    private final ExecutorService exec = Executors.newCachedThreadPool();
    private final Handler ui = new Handler(Looper.getMainLooper());

    private MediaPlayer player;
    private boolean playerPrepared = false;
    private Visualizer visualizer;
    private boolean hasAudioPermission = false;

    private int lyricToken = 0;
    private final List<LyricLine> syncedLyrics = new ArrayList<LyricLine>();
    private final List<String> plainLyrics = new ArrayList<String>();
    private int lastLyricIdx = -2;
    private String currentTitle = "";
    private String currentArtist = "";
    private int currentDuration = 0;

    private Runnable ticker;

    private static class Track {
        String id;
        String title;
        String artist;
        String artUrl;
        int duration;
    }

    private static class LyricLine {
        float time;
        String text;
    }

    private int dp(float v) {
        return (int) (v * density + 0.5f);
    }

    private static float clampF(float v, float a, float b) {
        return v < a ? a : (v > b ? b : v);
    }

    @Override
    protected void onCreate(Bundle savedInstanceState) {
        super.onCreate(savedInstanceState);
        density = getResources().getDisplayMetrics().density;
        for (int i = 0; i < FALLBACK_HOSTS.length; i++) {
            hosts.add(FALLBACK_HOSTS[i]);
        }

        buildUi();
        setContentView(root);
        setupInsets();
        setupWindow();
        checkAudioPermission();

        ticker = new Runnable() {
            @Override
            public void run() {
                updatePlaybackUI();
                ui.postDelayed(this, 100);
            }
        };
        ui.postDelayed(ticker, 100);

        exec.execute(new Runnable() {
            @Override
            public void run() {
                resolveAudiusHosts();
            }
        });
    }

    /* ===================== UI ===================== */

    private GradientDrawable glassBox(float radiusDp) {
        GradientDrawable d = new GradientDrawable(GradientDrawable.Orientation.TL_BR,
                new int[]{0x1CFFFFFF, 0xB8161A24, 0xDB0C0F16});
        d.setCornerRadius(dp(radiusDp));
        d.setStroke(Math.max(1, dp(1)), 0x2EFFFFFF);
        return d;
    }

    private GradientDrawable glassCircle() {
        GradientDrawable d = new GradientDrawable(GradientDrawable.Orientation.TL_BR,
                new int[]{0x1CFFFFFF, 0xB8161A24, 0xDB0C0F16});
        d.setShape(GradientDrawable.OVAL);
        d.setStroke(Math.max(1, dp(1)), 0x2EFFFFFF);
        return d;
    }

    private GradientDrawable roundedBox(float radiusDp, int fill, int strokeColor) {
        GradientDrawable d = new GradientDrawable();
        d.setShape(GradientDrawable.RECTANGLE);
        d.setCornerRadius(dp(radiusDp));
        d.setColor(fill);
        if (strokeColor != 0) d.setStroke(Math.max(1, dp(1)), strokeColor);
        return d;
    }

    private void buildUi() {
        root = new FrameLayout(this);
        root.setBackgroundColor(0xFF000000);
        root.setFocusableInTouchMode(true);

        visView = new VisualizerView(this);
        root.addView(visView, new FrameLayout.LayoutParams(MATCH, MATCH));

        buildLyricsStage();
        buildTopBar();
        buildResultsDrawer();
        buildBottomDock();
        buildSettingsPanel();
    }

    private void buildLyricsStage() {
        lyricsStage = new LinearLayout(this);
        lyricsStage.setOrientation(LinearLayout.VERTICAL);
        lyricsStage.setGravity(Gravity.CENTER_HORIZONTAL);
        lyricsStage.setClickable(false);
        lyricsStage.setFocusable(false);

        lyricPrev = new TextView(this);
        lyricPrev.setTextSize(TypedValue.COMPLEX_UNIT_SP, 12f);
        lyricPrev.setTextColor(0x5CD7E4F8);
        lyricPrev.setSingleLine(true);
        lyricPrev.setEllipsize(TextUtils.TruncateAt.END);
        lyricPrev.setGravity(Gravity.CENTER);
        lyricsStage.addView(lyricPrev, new LinearLayout.LayoutParams(MATCH, WRAP));

        lyricCurr = new TextView(this);
        lyricCurr.setTextSize(TypedValue.COMPLEX_UNIT_SP, 15.5f);
        lyricCurr.setTypeface(Typeface.DEFAULT_BOLD);
        lyricCurr.setTextColor(0xFFFFFFFF);
        lyricCurr.setGravity(Gravity.CENTER);
        lyricCurr.setPadding(dp(12), dp(4), dp(12), dp(4));
        lyricCurr.setBackground(roundedBox(12f, 0x6B0E121A, 0x14FFFFFF));
        lyricCurr.setShadowLayer(Math.max(1f, dp(8)), 0f, dp(2), 0xA6D2E6FF);
        lyricCurr.setVisibility(View.GONE);
        LinearLayout.LayoutParams lcLp = new LinearLayout.LayoutParams(WRAP, WRAP);
        lcLp.topMargin = dp(5);
        lcLp.bottomMargin = dp(5);
        lyricsStage.addView(lyricCurr, lcLp);

        lyricNext = new TextView(this);
        lyricNext.setTextSize(TypedValue.COMPLEX_UNIT_SP, 12f);
        lyricNext.setTextColor(0x5CD7E4F8);
        lyricNext.setSingleLine(true);
        lyricNext.setEllipsize(TextUtils.TruncateAt.END);
        lyricNext.setGravity(Gravity.CENTER);
        lyricsStage.addView(lyricNext, new LinearLayout.LayoutParams(MATCH, WRAP));

        lyricsStageLp = new FrameLayout.LayoutParams(MATCH, WRAP, Gravity.BOTTOM | Gravity.CENTER_HORIZONTAL);
        lyricsStageLp.leftMargin = dp(16);
        lyricsStageLp.rightMargin = dp(16);
        lyricsStageLp.bottomMargin = dp(74);
        root.addView(lyricsStage, lyricsStageLp);
    }

    private void buildTopBar() {
        topBar = new LinearLayout(this);
        topBar.setOrientation(LinearLayout.HORIZONTAL);
        topBar.setGravity(Gravity.CENTER_VERTICAL);

        LinearLayout searchBox = new LinearLayout(this);
        searchBox.setOrientation(LinearLayout.HORIZONTAL);
        searchBox.setGravity(Gravity.CENTER_VERTICAL);
        searchBox.setBackground(glassBox(21f));
        searchBox.setPadding(dp(14), 0, dp(6), 0);
        topBar.addView(searchBox, new LinearLayout.LayoutParams(0, dp(42), 1f));

        searchInput = new EditText(this);
        searchInput.setBackground(null);
        searchInput.setHint("Поиск трека или артиста...");
        searchInput.setHintTextColor(0x73DCE6F5);
        searchInput.setTextColor(0xFFFFFFFF);
        searchInput.setTextSize(TypedValue.COMPLEX_UNIT_SP, 13.5f);
        searchInput.setSingleLine(true);
        searchInput.setInputType(InputType.TYPE_CLASS_TEXT);
        searchInput.setImeOptions(EditorInfo.IME_ACTION_SEARCH);
        searchInput.setHighlightColor(0x40B8D4FF);
        searchInput.setPadding(0, 0, 0, 0);
        searchBox.addView(searchInput, new LinearLayout.LayoutParams(0, WRAP, 1f));
        searchInput.setOnEditorActionListener(new TextView.OnEditorActionListener() {
            @Override
            public boolean onEditorAction(TextView v, int actionId, KeyEvent event) {
                if (actionId == EditorInfo.IME_ACTION_SEARCH || actionId == EditorInfo.IME_ACTION_DONE
                        || (event != null && event.getKeyCode() == KeyEvent.KEYCODE_ENTER
                        && event.getAction() == KeyEvent.ACTION_DOWN)) {
                    doSearch();
                    return true;
                }
                return false;
            }
        });

        TextView searchBtn = new TextView(this);
        searchBtn.setText("Найти");
        searchBtn.setTextSize(TypedValue.COMPLEX_UNIT_SP, 11.5f);
        searchBtn.setTypeface(Typeface.DEFAULT_BOLD);
        searchBtn.setTextColor(0xFFFFFFFF);
        searchBtn.setLetterSpacing(0.04f);
        searchBtn.setGravity(Gravity.CENTER);
        searchBtn.setBackground(roundedBox(15f, 0x26FFFFFF, 0x3DFFFFFF));
        searchBtn.setPadding(dp(14), 0, dp(14), 0);
        LinearLayout.LayoutParams sbLp = new LinearLayout.LayoutParams(WRAP, dp(30));
        sbLp.leftMargin = dp(8);
        searchBox.addView(searchBtn, sbLp);
        searchBtn.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                doSearch();
            }
        });

        btnFs = new TextView(this);
        btnFs.setText("⤢");
        btnFs.setTextSize(TypedValue.COMPLEX_UNIT_SP, 17f);
        btnFs.setTextColor(0xE6EBF4FF);
        btnFs.setGravity(Gravity.CENTER);
        btnFs.setBackground(glassCircle());
        LinearLayout.LayoutParams fsLp = new LinearLayout.LayoutParams(dp(42), dp(42));
        fsLp.leftMargin = dp(8);
        topBar.addView(btnFs, fsLp);
        btnFs.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                toggleFullscreen();
            }
        });

        btnSettings = new ImageView(this);
        btnSettings.setImageResource(R.drawable.ic_settings);
        btnSettings.setColorFilter(0xE6EBF4FF);
        btnSettings.setPadding(dp(11), dp(11), dp(11), dp(11));
        btnSettings.setBackground(glassCircle());
        btnSettings.setContentDescription("Настройки");
        LinearLayout.LayoutParams gsLp = new LinearLayout.LayoutParams(dp(42), dp(42));
        gsLp.leftMargin = dp(8);
        topBar.addView(btnSettings, gsLp);
        btnSettings.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                openSettings();
            }
        });

        topBarLp = new FrameLayout.LayoutParams(MATCH, WRAP);
        topBarLp.gravity = Gravity.TOP;
        topBarLp.leftMargin = dp(12);
        topBarLp.rightMargin = dp(12);
        topBarLp.topMargin = dp(12);
        root.addView(topBar, topBarLp);
    }

    private void buildResultsDrawer() {
        resultsDrawer = new LinearLayout(this);
        resultsDrawer.setOrientation(LinearLayout.VERTICAL);
        resultsDrawer.setBackground(glassBox(20f));
        resultsDrawer.setVisibility(View.GONE);

        LinearLayout header = new LinearLayout(this);
        header.setOrientation(LinearLayout.HORIZONTAL);
        header.setGravity(Gravity.CENTER_VERTICAL);
        header.setPadding(dp(16), dp(10), dp(10), dp(10));

        resultsLabel = new TextView(this);
        resultsLabel.setText("Результаты поиска");
        resultsLabel.setTextSize(TypedValue.COMPLEX_UNIT_SP, 11f);
        resultsLabel.setTextColor(0xADD7E4F8);
        resultsLabel.setLetterSpacing(0.05f);
        resultsLabel.setSingleLine(true);
        resultsLabel.setEllipsize(TextUtils.TruncateAt.END);
        header.addView(resultsLabel, new LinearLayout.LayoutParams(0, WRAP, 1f));

        btnCloseResults = new TextView(this);
        btnCloseResults.setText("✕");
        btnCloseResults.setTextSize(TypedValue.COMPLEX_UNIT_SP, 16f);
        btnCloseResults.setTextColor(0xBFFFFFFF);
        btnCloseResults.setGravity(Gravity.CENTER);
        btnCloseResults.setPadding(dp(8), dp(2), dp(8), dp(2));
        header.addView(btnCloseResults, new LinearLayout.LayoutParams(WRAP, WRAP));
        btnCloseResults.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                showDrawer(false);
            }
        });
        resultsDrawer.addView(header, new LinearLayout.LayoutParams(MATCH, WRAP));

        View sep = new View(this);
        sep.setBackgroundColor(0x1AFFFFFF);
        resultsDrawer.addView(sep, new LinearLayout.LayoutParams(MATCH, Math.max(1, dp(1))));

        resultsList = new ListView(this);
        resultsList.setDivider(null);
        resultsList.setSelector(new ColorDrawable(0x00000000));
        resultsList.setVerticalScrollBarEnabled(false);
        resultsList.setOverScrollMode(View.OVER_SCROLL_NEVER);
        resultsList.setPadding(dp(6), dp(6), dp(6), dp(6));
        resultsList.setClipToPadding(false);
        resultsDrawer.addView(resultsList, new LinearLayout.LayoutParams(MATCH, WRAP));

        statusView = new TextView(this);
        statusView.setTextSize(TypedValue.COMPLEX_UNIT_SP, 12.5f);
        statusView.setTextColor(0xBFD7E4F8);
        statusView.setGravity(Gravity.CENTER);
        statusView.setPadding(dp(14), dp(18), dp(14), dp(18));
        statusView.setVisibility(View.GONE);
        resultsDrawer.addView(statusView, new LinearLayout.LayoutParams(MATCH, WRAP));

        resultsDrawerLp = new FrameLayout.LayoutParams(MATCH, WRAP);
        resultsDrawerLp.gravity = Gravity.TOP;
        resultsDrawerLp.leftMargin = dp(12);
        resultsDrawerLp.rightMargin = dp(12);
        resultsDrawerLp.topMargin = dp(62);
        root.addView(resultsDrawer, resultsDrawerLp);

        adapter = new TrackAdapter();
        resultsList.setAdapter(adapter);
    }

    private void buildBottomDock() {
        bottomDock = new LinearLayout(this);
        bottomDock.setOrientation(LinearLayout.HORIZONTAL);
        bottomDock.setGravity(Gravity.CENTER_VERTICAL);
        bottomDock.setBackground(glassBox(25f));
        bottomDock.setPadding(dp(10), 0, dp(14), 0);

        btnPlayPause = new TextView(this);
        btnPlayPause.setText("▶");
        btnPlayPause.setTextSize(TypedValue.COMPLEX_UNIT_SP, 13f);
        btnPlayPause.setTextColor(0xFFFFFFFF);
        btnPlayPause.setGravity(Gravity.CENTER);
        GradientDrawable pbg = new GradientDrawable();
        pbg.setShape(GradientDrawable.OVAL);
        pbg.setColor(0x24FFFFFF);
        pbg.setStroke(Math.max(1, dp(1)), 0x40FFFFFF);
        btnPlayPause.setBackground(pbg);
        bottomDock.addView(btnPlayPause, new LinearLayout.LayoutParams(dp(34), dp(34)));
        btnPlayPause.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                togglePlay();
            }
        });

        LinearLayout nowInfo = new LinearLayout(this);
        nowInfo.setOrientation(LinearLayout.VERTICAL);
        LinearLayout.LayoutParams niLp = new LinearLayout.LayoutParams(0, WRAP, 1f);
        niLp.leftMargin = dp(10);
        bottomDock.addView(nowInfo, niLp);

        nowTitle = new TextView(this);
        nowTitle.setText("Введите название трека в поиске");
        nowTitle.setTextSize(TypedValue.COMPLEX_UNIT_SP, 12.5f);
        nowTitle.setTypeface(Typeface.DEFAULT_BOLD);
        nowTitle.setTextColor(0xFFFFFFFF);
        nowTitle.setSingleLine(true);
        nowTitle.setEllipsize(TextUtils.TruncateAt.END);
        nowInfo.addView(nowTitle, new LinearLayout.LayoutParams(MATCH, WRAP));

        progressView = new ProgressView(this);
        LinearLayout.LayoutParams pvLp = new LinearLayout.LayoutParams(MATCH, dp(5));
        pvLp.topMargin = dp(5);
        nowInfo.addView(progressView, pvLp);
        progressView.setOnSeekListener(new ProgressView.OnSeekListener() {
            @Override
            public void onSeek(float ratio) {
                if (player != null && playerPrepared) {
                    try {
                        int dur = player.getDuration();
                        if (dur > 0) {
                            player.seekTo((int) (ratio * dur));
                        }
                    } catch (Exception ignored) {
                    }
                }
            }
        });

        timeLabel = new TextView(this);
        timeLabel.setText("0:00");
        timeLabel.setTextSize(TypedValue.COMPLEX_UNIT_SP, 10.5f);
        timeLabel.setTextColor(0xADD7E4F8);
        LinearLayout.LayoutParams tlLp = new LinearLayout.LayoutParams(WRAP, WRAP);
        tlLp.leftMargin = dp(10);
        bottomDock.addView(timeLabel, tlLp);

        bottomDockLp = new FrameLayout.LayoutParams(MATCH, dp(50));
        bottomDockLp.gravity = Gravity.BOTTOM;
        bottomDockLp.leftMargin = dp(12);
        bottomDockLp.rightMargin = dp(12);
        bottomDockLp.bottomMargin = dp(12);
        root.addView(bottomDock, bottomDockLp);
    }

    /* ===================== SETTINGS & UPDATE ===================== */

    private String appVersionName() {
        try {
            PackageInfo pi = getPackageManager().getPackageInfo(getPackageName(), 0);
            if (pi.versionName != null && pi.versionName.length() > 0) return pi.versionName;
        } catch (Exception ignored) {
        }
        return "1.0";
    }

    private void buildSettingsPanel() {
        settingsPanel = new LinearLayout(this);
        settingsPanel.setOrientation(LinearLayout.VERTICAL);
        settingsPanel.setBackground(glassBox(22f));
        settingsPanel.setPadding(dp(18), dp(18), dp(18), dp(14));
        settingsPanel.setVisibility(View.GONE);
        settingsPanel.setClickable(true);

        TextView title = new TextView(this);
        title.setText("Настройки");
        title.setTextSize(TypedValue.COMPLEX_UNIT_SP, 16f);
        title.setTypeface(Typeface.DEFAULT_BOLD);
        title.setTextColor(0xFFFFFFFF);
        settingsPanel.addView(title, new LinearLayout.LayoutParams(MATCH, WRAP));

        settingsVersion = new TextView(this);
        settingsVersion.setText("Версия " + appVersionName());
        settingsVersion.setTextSize(TypedValue.COMPLEX_UNIT_SP, 13.5f);
        settingsVersion.setTextColor(0xCCD7E4F8);
        LinearLayout.LayoutParams svLp = new LinearLayout.LayoutParams(MATCH, WRAP);
        svLp.topMargin = dp(8);
        settingsPanel.addView(settingsVersion, svLp);

        settingsStatus = new TextView(this);
        settingsStatus.setText("Проверьте наличие обновлений");
        settingsStatus.setTextSize(TypedValue.COMPLEX_UNIT_SP, 12.5f);
        settingsStatus.setTextColor(0x9ED2E0F5);
        LinearLayout.LayoutParams ssLp = new LinearLayout.LayoutParams(MATCH, WRAP);
        ssLp.topMargin = dp(8);
        settingsPanel.addView(settingsStatus, ssLp);

        btnCheckUpdate = new TextView(this);
        btnCheckUpdate.setText("Проверить обновление");
        btnCheckUpdate.setTextSize(TypedValue.COMPLEX_UNIT_SP, 12.5f);
        btnCheckUpdate.setTypeface(Typeface.DEFAULT_BOLD);
        btnCheckUpdate.setTextColor(0xFFFFFFFF);
        btnCheckUpdate.setGravity(Gravity.CENTER);
        btnCheckUpdate.setBackground(roundedBox(15f, 0x26FFFFFF, 0x3DFFFFFF));
        btnCheckUpdate.setPadding(dp(16), dp(11), dp(16), dp(11));
        LinearLayout.LayoutParams cuLp = new LinearLayout.LayoutParams(MATCH, WRAP);
        cuLp.topMargin = dp(14);
        settingsPanel.addView(btnCheckUpdate, cuLp);
        btnCheckUpdate.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                checkForUpdates();
            }
        });

        btnInstallUpdate = new TextView(this);
        btnInstallUpdate.setText("Обновить");
        btnInstallUpdate.setTextSize(TypedValue.COMPLEX_UNIT_SP, 12.5f);
        btnInstallUpdate.setTypeface(Typeface.DEFAULT_BOLD);
        btnInstallUpdate.setTextColor(0xFFFFFFFF);
        btnInstallUpdate.setGravity(Gravity.CENTER);
        btnInstallUpdate.setBackground(roundedBox(15f, 0x40B8D4FF, 0x66B8D4FF));
        btnInstallUpdate.setPadding(dp(16), dp(11), dp(16), dp(11));
        btnInstallUpdate.setVisibility(View.GONE);
        LinearLayout.LayoutParams iuLp = new LinearLayout.LayoutParams(MATCH, WRAP);
        iuLp.topMargin = dp(10);
        settingsPanel.addView(btnInstallUpdate, iuLp);
        btnInstallUpdate.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                startUpdateDownload();
            }
        });

        TextView btnCloseSettings = new TextView(this);
        btnCloseSettings.setText("Закрыть");
        btnCloseSettings.setTextSize(TypedValue.COMPLEX_UNIT_SP, 12f);
        btnCloseSettings.setTextColor(0xBFFFFFFF);
        btnCloseSettings.setGravity(Gravity.CENTER);
        btnCloseSettings.setPadding(dp(10), dp(12), dp(10), dp(4));
        LinearLayout.LayoutParams clLp = new LinearLayout.LayoutParams(MATCH, WRAP);
        clLp.topMargin = dp(4);
        settingsPanel.addView(btnCloseSettings, clLp);
        btnCloseSettings.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                closeSettings();
            }
        });

        FrameLayout.LayoutParams lp = new FrameLayout.LayoutParams(MATCH, WRAP, Gravity.CENTER);
        lp.leftMargin = dp(22);
        lp.rightMargin = dp(22);
        root.addView(settingsPanel, lp);
    }

    private void openSettings() {
        hideKeyboard();
        searchInput.clearFocus();
        showDrawer(false);
        settingsVersion.setText("Версия " + appVersionName());
        settingsPanel.setVisibility(View.VISIBLE);
    }

    private void closeSettings() {
        settingsPanel.setVisibility(View.GONE);
    }

    private static int compareVersions(String a, String b) {
        String[] pa = a.replaceAll("[^0-9.]", "").split("\\.");
        String[] pb = b.replaceAll("[^0-9.]", "").split("\\.");
        int n = Math.max(pa.length, pb.length);
        for (int i = 0; i < n; i++) {
            int va = 0, vb = 0;
            try {
                if (i < pa.length && pa[i].length() > 0) va = Integer.parseInt(pa[i]);
            } catch (Exception ignored) {
            }
            try {
                if (i < pb.length && pb[i].length() > 0) vb = Integer.parseInt(pb[i]);
            } catch (Exception ignored) {
            }
            if (va != vb) return va < vb ? -1 : 1;
        }
        return 0;
    }

    private void checkForUpdates() {
        if (updating) return;
        final int token = ++updateToken;
        btnCheckUpdate.setEnabled(false);
        btnCheckUpdate.setAlpha(0.6f);
        settingsStatus.setText("Проверка обновлений...");
        btnInstallUpdate.setVisibility(View.GONE);
        pendingUpdateUrl = "";
        pendingUpdateVersion = "";
        final String current = appVersionName();

        exec.execute(new Runnable() {
            @Override
            public void run() {
                String remoteVersion = null;
                String apkUrl = "";
                String error = null;
                try {
                    HttpURLConnection c = openUrl("https://raw.githubusercontent.com/gaparan/MerfiMusic/main/version.json", 6000);
                    try {
                        int code = c.getResponseCode();
                        if (code == 200) {
                            JSONObject j = new JSONObject(readBody(c));
                            remoteVersion = j.optString("versionName", j.optString("version", ""));
                            apkUrl = j.optString("apkUrl", "");
                        } else {
                            error = "HTTP " + code;
                        }
                    } finally {
                        c.disconnect();
                    }
                } catch (Throwable t) {
                    error = t.getMessage();
                }

                if (remoteVersion == null || remoteVersion.length() == 0) {
                    HttpURLConnection c = null;
                    try {
                        c = openUrl("https://api.github.com/repos/gaparan/MerfiMusic/releases/latest", 6000);
                        c.setRequestProperty("Accept", "application/vnd.github+json");
                        int code = c.getResponseCode();
                        if (code == 200) {
                            JSONObject j = new JSONObject(readBody(c));
                            remoteVersion = j.optString("tag_name", "");
                            if (remoteVersion.startsWith("v") || remoteVersion.startsWith("V")) {
                                remoteVersion = remoteVersion.substring(1);
                            }
                            JSONArray assets = j.optJSONArray("assets");
                            if (assets != null && assets.length() > 0) {
                                String fallback = "";
                                for (int i = 0; i < assets.length(); i++) {
                                    JSONObject a = assets.optJSONObject(i);
                                    if (a == null) continue;
                                    String name = a.optString("name", "");
                                    String url = a.optString("browser_download_url", "");
                                    if (name.endsWith(".apk") && url.length() > 0) {
                                        String lower = name.toLowerCase();
                                        if (lower.contains("release") || lower.contains("universal")) {
                                            apkUrl = url;
                                            break;
                                        }
                                        if (fallback.length() == 0) fallback = url;
                                    }
                                }
                                if (apkUrl.length() == 0) apkUrl = fallback;
                            }
                        } else {
                            error = "HTTP " + code;
                        }
                    } catch (Throwable t) {
                        error = t.getMessage();
                    } finally {
                        if (c != null) c.disconnect();
                    }
                }

                final String fv = remoteVersion;
                final String fa = apkUrl;
                final String fe = error;
                runOnUiThread(new Runnable() {
                    @Override
                    public void run() {
                        if (token != updateToken) return;
                        btnCheckUpdate.setEnabled(true);
                        btnCheckUpdate.setAlpha(1f);
                        if (fv == null || fv.length() == 0) {
                            settingsStatus.setText(fe != null && fe.length() > 0
                                    ? "Не удалось проверить обновления"
                                    : "Не удалось получить версию");
                            return;
                        }
                        if (compareVersions(fv, current) > 0) {
                            pendingUpdateVersion = fv;
                            pendingUpdateUrl = fa == null ? "" : fa;
                            if (pendingUpdateUrl.length() > 0) {
                                settingsStatus.setText("Доступна новая версия " + fv);
                                btnInstallUpdate.setText("Обновить до " + fv);
                                btnInstallUpdate.setVisibility(View.VISIBLE);
                            } else {
                                settingsStatus.setText("Доступна версия " + fv + ", но APK ещё не опубликован");
                            }
                        } else {
                            settingsStatus.setText("У вас последняя версия (" + current + ")");
                        }
                    }
                });
            }
        });
    }

    private void startUpdateDownload() {
        if (updating) return;
        final String url = pendingUpdateUrl;
        if (url == null || url.length() == 0) return;

        if (Build.VERSION.SDK_INT >= 26 && !getPackageManager().canRequestPackageInstalls()) {
            settingsStatus.setText("Разрешите установку приложений для этого приложения, затем нажмите «Обновить» ещё раз");
            try {
                startActivity(new Intent(Settings.ACTION_MANAGE_UNKNOWN_APP_SOURCES,
                        Uri.parse("package:" + getPackageName())));
            } catch (Exception ignored) {
            }
            return;
        }

        updating = true;
        btnInstallUpdate.setEnabled(false);
        btnCheckUpdate.setEnabled(false);
        settingsStatus.setText("Загрузка обновления...");

        exec.execute(new Runnable() {
            @Override
            public void run() {
                File baseDir = getExternalFilesDir(null);
                if (baseDir == null) baseDir = getFilesDir();
                final File apkFile = new File(baseDir, "update.apk");
                HttpURLConnection c = null;
                InputStream in = null;
                FileOutputStream out = null;
                try {
                    c = openUrl(url, 15000);
                    c.setInstanceFollowRedirects(true);
                    int code = c.getResponseCode();
                    if (code != 200) throw new Exception("HTTP " + code);
                    int total = c.getContentLength();
                    in = c.getInputStream();
                    out = new FileOutputStream(apkFile);
                    byte[] buf = new byte[16384];
                    int n;
                    long done = 0;
                    long lastPost = 0;
                    while ((n = in.read(buf)) > 0) {
                        out.write(buf, 0, n);
                        done += n;
                        long nowMs = System.currentTimeMillis();
                        if (nowMs - lastPost > 200) {
                            lastPost = nowMs;
                            final int pct = total > 0 ? (int) (done * 100 / total) : -1;
                            final long fd = done;
                            runOnUiThread(new Runnable() {
                                @Override
                                public void run() {
                                    if (!updating) return;
                                    settingsStatus.setText(pct >= 0
                                            ? "Загрузка обновления... " + pct + "%"
                                            : "Загрузка обновления... " + (fd / 1024) + " КБ");
                                }
                            });
                        }
                    }
                    out.flush();
                    out.close();
                    out = null;
                    in.close();
                    in = null;
                    runOnUiThread(new Runnable() {
                        @Override
                        public void run() {
                            settingsStatus.setText("Установка обновления...");
                            installApk(apkFile);
                        }
                    });
                } catch (Throwable t) {
                    if (out != null) {
                        try {
                            out.close();
                        } catch (Exception ignored) {
                        }
                    }
                    if (in != null) {
                        try {
                            in.close();
                        } catch (Exception ignored) {
                        }
                    }
                    runOnUiThread(new Runnable() {
                        @Override
                        public void run() {
                            updating = false;
                            btnInstallUpdate.setEnabled(true);
                            btnCheckUpdate.setEnabled(true);
                            settingsStatus.setText("Ошибка загрузки обновления");
                        }
                    });
                } finally {
                    if (c != null) c.disconnect();
                }
            }
        });
    }

    @SuppressWarnings("deprecation")
    private static Intent getConfirmInstallIntent(Intent intent) {
        return intent.getParcelableExtra(Intent.EXTRA_INTENT);
    }

    private void installApk(final File apkFile) {
        try {
            final PackageInstaller installer = getPackageManager().getPackageInstaller();
            PackageInstaller.SessionParams params = new PackageInstaller.SessionParams(
                    PackageInstaller.SessionParams.MODE_FULL_INSTALL);
            params.setSize(apkFile.length());
            final int sessionId = installer.createSession(params);
            PackageInstaller.Session session = installer.openSession(sessionId);
            FileInputStream in = new FileInputStream(apkFile);
            OutputStream out = session.openWrite("base.apk", 0, apkFile.length());
            byte[] buf = new byte[16384];
            int n;
            while ((n = in.read(buf)) > 0) out.write(buf, 0, n);
            session.fsync(out);
            out.close();
            in.close();

            final String action = getPackageName() + UPDATE_ACTION_SUFFIX;
            if (installReceiver != null) {
                try {
                    unregisterReceiver(installReceiver);
                } catch (Exception ignored) {
                }
                installReceiver = null;
            }
            installReceiver = new BroadcastReceiver() {
                @Override
                public void onReceive(Context context, Intent intent) {
                    int status = intent.getIntExtra(PackageInstaller.EXTRA_STATUS, PackageInstaller.STATUS_FAILURE);
                    if (status == PackageInstaller.STATUS_PENDING_USER_ACTION) {
                        Intent confirm = getConfirmInstallIntent(intent);
                        if (confirm != null) {
                            confirm.addFlags(Intent.FLAG_ACTIVITY_NEW_TASK);
                            try {
                                startActivity(confirm);
                            } catch (Exception ignored) {
                            }
                        }
                        settingsStatus.setText("Подтвердите установку обновления");
                        return;
                    }
                    updating = false;
                    btnCheckUpdate.setEnabled(true);
                    btnInstallUpdate.setEnabled(true);
                    if (status == PackageInstaller.STATUS_SUCCESS) {
                        settingsStatus.setText("Обновление установлено");
                    } else {
                        String msg = intent.getStringExtra(PackageInstaller.EXTRA_STATUS_MESSAGE);
                        settingsStatus.setText("Не удалось установить обновление"
                                + (msg != null && msg.length() > 0 ? ": " + msg : ""));
                    }
                    if (installReceiver != null) {
                        try {
                            unregisterReceiver(installReceiver);
                        } catch (Exception ignored) {
                        }
                        installReceiver = null;
                    }
                }
            };
            IntentFilter filter = new IntentFilter(action);
            if (Build.VERSION.SDK_INT >= 33) {
                registerReceiver(installReceiver, filter, Context.RECEIVER_NOT_EXPORTED);
            } else {
                registerReceiver(installReceiver, filter);
            }
            PendingIntent pending = PendingIntent.getBroadcast(this, sessionId,
                    new Intent(action).setPackage(getPackageName()),
                    PendingIntent.FLAG_UPDATE_CURRENT | PendingIntent.FLAG_MUTABLE);
            session.commit(pending.getIntentSender());
            session.close();
        } catch (Throwable t) {
            updating = false;
            btnCheckUpdate.setEnabled(true);
            btnInstallUpdate.setEnabled(true);
            settingsStatus.setText("Ошибка установки обновления");
        }
    }

    /* ===================== INSETS & WINDOW ===================== */

    private void setupInsets() {
        root.setOnApplyWindowInsetsListener(new View.OnApplyWindowInsetsListener() {
            @Override
            public WindowInsets onApplyWindowInsets(View v, WindowInsets insets) {
                int top = fullscreen ? 0 : insets.getSystemWindowInsetTop();
                int bottom = fullscreen ? 0 : insets.getSystemWindowInsetBottom();
                applySafeMargins(top, bottom);
                return insets;
            }
        });
    }

    private void applySafeMargins(int top, int bottom) {
        topBarLp.topMargin = dp(12) + top;
        topBar.setLayoutParams(topBarLp);
        resultsDrawerLp.topMargin = dp(62) + top;
        resultsDrawer.setLayoutParams(resultsDrawerLp);
        lyricsStageLp.bottomMargin = dp(74) + bottom;
        lyricsStage.setLayoutParams(lyricsStageLp);
        bottomDockLp.bottomMargin = dp(12) + bottom;
        bottomDock.setLayoutParams(bottomDockLp);
    }

    private void setupWindow() {
        Window w = getWindow();
        w.setStatusBarColor(Color.TRANSPARENT);
        w.setNavigationBarColor(Color.TRANSPARENT);
        if (Build.VERSION.SDK_INT >= 30) {
            w.setDecorFitsSystemWindows(false);
        }
        fullscreen = true;
        w.addFlags(WindowManager.LayoutParams.FLAG_FULLSCREEN);
        hideSystemBars();
        btnFs.setText("⤡");
        applySafeMargins(0, 0);
        root.requestApplyInsets();
    }

    private void hideSystemBars() {
        Window w = getWindow();
        if (Build.VERSION.SDK_INT >= 30) {
            WindowInsetsController c = w.getInsetsController();
            if (c != null) {
                c.setSystemBarsBehavior(WindowInsetsController.BEHAVIOR_SHOW_TRANSIENT_BARS_BY_SWIPE);
                c.hide(WindowInsets.Type.statusBars() | WindowInsets.Type.navigationBars());
            }
        } else {
            View decor = w.getDecorView();
            decor.setSystemUiVisibility(View.SYSTEM_UI_FLAG_IMMERSIVE_STICKY
                    | View.SYSTEM_UI_FLAG_FULLSCREEN
                    | View.SYSTEM_UI_FLAG_HIDE_NAVIGATION
                    | View.SYSTEM_UI_FLAG_LAYOUT_STABLE
                    | View.SYSTEM_UI_FLAG_LAYOUT_HIDE_NAVIGATION
                    | View.SYSTEM_UI_FLAG_LAYOUT_FULLSCREEN);
        }
    }

    private void showSystemBars() {
        Window w = getWindow();
        if (Build.VERSION.SDK_INT >= 30) {
            WindowInsetsController c = w.getInsetsController();
            if (c != null) {
                c.show(WindowInsets.Type.statusBars() | WindowInsets.Type.navigationBars());
            }
        } else {
            View decor = w.getDecorView();
            decor.setSystemUiVisibility(View.SYSTEM_UI_FLAG_LAYOUT_STABLE
                    | View.SYSTEM_UI_FLAG_LAYOUT_FULLSCREEN
                    | View.SYSTEM_UI_FLAG_LAYOUT_HIDE_NAVIGATION);
        }
    }

    private void applyNormalUi() {
        showSystemBars();
        root.requestApplyInsets();
    }

    private void toggleFullscreen() {
        fullscreen = !fullscreen;
        Window w = getWindow();
        if (fullscreen) {
            w.addFlags(WindowManager.LayoutParams.FLAG_FULLSCREEN);
            btnFs.setText("⤡");
            hideSystemBars();
            applySafeMargins(0, 0);
        } else {
            w.clearFlags(WindowManager.LayoutParams.FLAG_FULLSCREEN);
            btnFs.setText("⤢");
            applyNormalUi();
            ui.postDelayed(new Runnable() {
                @Override
                public void run() {
                    root.requestApplyInsets();
                }
            }, 200);
        }
    }

    @Override
    public void onWindowFocusChanged(boolean hasFocus) {
        super.onWindowFocusChanged(hasFocus);
        if (hasFocus && fullscreen) hideSystemBars();
    }

    private void hideKeyboard() {
        try {
            InputMethodManager imm = (InputMethodManager) getSystemService(INPUT_METHOD_SERVICE);
            if (imm != null) imm.hideSoftInputFromWindow(searchInput.getWindowToken(), 0);
        } catch (Exception ignored) {
        }
    }

    /* ===================== PERMISSIONS ===================== */

    private void checkAudioPermission() {
        if (checkSelfPermission(Manifest.permission.RECORD_AUDIO) == PackageManager.PERMISSION_GRANTED) {
            hasAudioPermission = true;
        } else {
            requestPermissions(new String[]{Manifest.permission.RECORD_AUDIO}, PERM_AUDIO);
        }
    }

    @Override
    public void onRequestPermissionsResult(int requestCode, String[] permissions, int[] grantResults) {
        super.onRequestPermissionsResult(requestCode, permissions, grantResults);
        if (requestCode == PERM_AUDIO) {
            if (grantResults.length > 0 && grantResults[0] == PackageManager.PERMISSION_GRANTED) {
                hasAudioPermission = true;
                if (player != null && playerPrepared) {
                    startVisualizer(player);
                }
            }
        }
    }

    /* ===================== NETWORK ===================== */

    private static HttpURLConnection openUrl(String urlStr, int timeoutMs) throws Exception {
        HttpURLConnection c = (HttpURLConnection) new URL(urlStr).openConnection();
        c.setConnectTimeout(timeoutMs);
        c.setReadTimeout(timeoutMs + 3000);
        c.setRequestMethod("GET");
        c.setRequestProperty("User-Agent", "GlassBassVisualizer/1.0");
        return c;
    }

    private static String readBody(HttpURLConnection c) throws Exception {
        StringBuilder sb = new StringBuilder();
        InputStream in = c.getInputStream();
        BufferedReader br = new BufferedReader(new InputStreamReader(in, "UTF-8"));
        char[] buf = new char[8192];
        int n;
        while ((n = br.read(buf)) > 0) {
            sb.append(buf, 0, n);
        }
        br.close();
        return sb.toString();
    }

    private JSONObject getJson(String urlStr) throws Exception {
        HttpURLConnection c = openUrl(urlStr, 5000);
        try {
            int code = c.getResponseCode();
            if (code != 200) throw new Exception("HTTP " + code);
            return new JSONObject(readBody(c));
        } finally {
            c.disconnect();
        }
    }

    private static String enc(String s) {
        try {
            return URLEncoder.encode(s, "UTF-8");
        } catch (Exception e) {
            return s;
        }
    }

    private void resolveAudiusHosts() {
        try {
            JSONObject json = getJson("https://api.audius.co");
            JSONArray arr = json.optJSONArray("data");
            if (arr != null && arr.length() > 0) {
                List<String> resolved = new ArrayList<String>();
                for (int i = 0; i < arr.length(); i++) {
                    String h = arr.optString(i, "");
                    if (h != null && h.length() > 0) resolved.add(h);
                }
                synchronized (hosts) {
                    for (int i = resolved.size() - 1; i >= 0; i--) {
                        String h = resolved.get(i);
                        if (!hosts.contains(h)) hosts.add(0, h);
                    }
                }
            }
        } catch (Throwable ignored) {
        }
    }

    /* ===================== SEARCH ===================== */

    private void showDrawer(boolean open) {
        resultsDrawer.setVisibility(open ? View.VISIBLE : View.GONE);
    }

    private void doSearch() {
        final String q = searchInput.getText().toString().trim();
        if (q.length() == 0) return;

        hideKeyboard();
        searchInput.clearFocus();
        showDrawer(true);
        resultsLabel.setText("Поиск...");
        tracks.clear();
        selectedTrackPos = -1;
        adapter.notifyDataSetChanged();
        resultsList.setVisibility(View.GONE);
        statusView.setVisibility(View.VISIBLE);
        statusView.setText("Ищем треки...");

        exec.execute(new Runnable() {
            @Override
            public void run() {
                List<String> hostList;
                synchronized (hosts) {
                    hostList = new ArrayList<String>(hosts);
                }
                JSONArray data = null;
                String usedHost = null;
                for (int hi = 0; hi < hostList.size(); hi++) {
                    String host = hostList.get(hi);
                    while (host.endsWith("/")) host = host.substring(0, host.length() - 1);
                    try {
                        String url = host + "/v1/tracks/search?query=" + enc(q)
                                + "&app_name=GlassBassVisualizer";
                        JSONObject json = getJson(url);
                        JSONArray arr = json.optJSONArray("data");
                        if (arr != null) {
                            data = arr;
                            usedHost = host;
                            break;
                        }
                    } catch (Throwable ignored) {
                    }
                }
                final JSONArray fdata = data;
                final String fhost = usedHost;
                runOnUiThread(new Runnable() {
                    @Override
                    public void run() {
                        onSearchResult(q, fdata, fhost);
                    }
                });
            }
        });
    }

    private void onSearchResult(String query, JSONArray data, String host) {
        tracks.clear();
        selectedTrackPos = -1;
        resultsHost = host;

        if (data == null) {
            resultsLabel.setText("Ошибка");
            resultsList.setVisibility(View.GONE);
            statusView.setVisibility(View.VISIBLE);
            statusView.setText("Не удалось подключиться. Проверьте интернет или VPN.");
            adapter.notifyDataSetChanged();
            return;
        }

        for (int i = 0; i < data.length(); i++) {
            JSONObject tr = data.optJSONObject(i);
            if (tr == null) continue;
            Track t = new Track();
            t.id = tr.optString("id", "");
            t.title = tr.optString("title", "Untitled");
            t.duration = tr.optInt("duration", 0);
            JSONObject user = tr.optJSONObject("user");
            t.artist = user != null ? user.optString("name", "Unknown Artist") : "Unknown Artist";
            JSONObject art = tr.optJSONObject("artwork");

...9695 bytes truncated...

The tool call succeeded but the output was truncated. Full output saved to: /root/.local/share/opencode/tool-output/tool_2c323337d001MvNV6btlPiipOa
Use the Task tool to have explore agent process this file with Grep and Read (with offset/limit). Do NOT read the full file yourself - delegate to save context.