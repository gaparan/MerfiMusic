package com.example.myapp;

import android.Manifest;
import android.app.Activity;
import android.app.PendingIntent;
import android.content.BroadcastReceiver;
import android.content.Context;
import android.content.Intent;
import android.content.IntentFilter;
import android.content.SharedPreferences;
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
import android.util.LruCache;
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
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Set;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

public class MainActivity extends Activity {

    private static final int MATCH = ViewGroup.LayoutParams.MATCH_PARENT;
    private static final int WRAP = ViewGroup.LayoutParams.WRAP_CONTENT;
    private static final int PERM_AUDIO = 7;

    private static final String APP_NAME = "MerfiMusic";
    private static final String AUDIUS_BASE = "https://api.audius.co";
    private static final String WAVE_PREFS = "merfi_wave";
    private static final String WAVE_KEY = "played_ids";
    private static final String[] WAVE_TAGS = new String[]{
            "Scally Milano", "MORGENSHTERN", "ICEGERGERT", "3GOTH",
            "ЦУЕФА", "LoTOR", "Соня Белькевич", "5sta Family",
            "Катрин Штоль", "Ханна Club", "Анюта", "Миша Каштан",
            "Nicebeatzprod", "PUTRI ADILIANI", "русский тикток", "тренды тиктока"
    };

    private static final Pattern LRC_TAG = Pattern.compile("\\[(\\d{1,2}):(\\d{2})(?:\\.(\\d{1,3}))?\\]");
    private static final Pattern BRACKETS = Pattern.compile("[\\(\\[].*?[\\)\\]]");
    private static final Pattern LYRICS_NOISE = Pattern.compile("(?i)\\b(sped\\s*up|slowed|reverb|remix|tiktok|official|audio|lyrics?|version|visualizer)\\b");
    private static final Pattern AI_TRACK = Pattern.compile("(?i)(нейросет|(^|[^a-z0-9])(suno|udio|ai)([^a-z0-9]|$))");

    private float density;

    private FrameLayout root;
    private VisualizerView visView;

    private LinearLayout topBar;
    private FrameLayout.LayoutParams topBarLp;
    private EditText searchInput;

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
    private TextView nowTitle;
    private TextView timeLabel;

    private FrameLayout navOverlay;
    private LinearLayout navControls;
    private FrameLayout.LayoutParams navControlsLp;
    private ImageView btnPrev;
    private ImageView btnPlayPause;
    private ImageView btnNext;

    private ImageView btnList;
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
    private String pendingUpdateFallbackUrl = "";
    private BroadcastReceiver installReceiver;
    private static final String UPDATE_ACTION_SUFFIX = ".UPDATE_INSTALL_STATUS";

    private TrackAdapter adapter;
    private final List<Track> tracks = new ArrayList<Track>();
    private final LruCache<String, Bitmap> artCache = new LruCache<String, Bitmap>(8 * 1024 * 1024) {
        @Override
        protected int sizeOf(String key, Bitmap value) {
            return value.getByteCount();
        }
    };
    private int selectedTrackPos = -1;
    private int searchToken = 0;
    private boolean waveMode = false;
    private boolean waveLoading = false;
    private final LinkedHashSet<String> wavePlayed = new LinkedHashSet<String>();

    private int playToken = 0;
    private Track playingTrack = null;

    private final ExecutorService exec = Executors.newCachedThreadPool();
    private final Handler ui = new Handler(Looper.getMainLooper());
    private volatile boolean destroyed = false;

    private MediaPlayer player;
    private boolean playerPrepared = false;
    private boolean playerPreparing = false;
    private Visualizer visualizer;
    private boolean hasAudioPermission = false;

    private int lyricToken = 0;
    private final List<LyricLine> syncedLyrics = new ArrayList<LyricLine>();
    private final List<String> plainLyrics = new ArrayList<String>();
    private int lastLyricIdx = -2;

    private Runnable ticker;

    private static class Track {
        String id;
        String title;
        String artist;
        String artUrl;
        String streamUrl;
        String source;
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
        SharedPreferences wavePrefs = getSharedPreferences(WAVE_PREFS, MODE_PRIVATE);
        Set<String> savedPlayed = wavePrefs.getStringSet(WAVE_KEY, null);
        if (savedPlayed != null) wavePlayed.addAll(savedPlayed);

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
        buildNavControls();
        buildTopBar();
        buildResultsDrawer();
        buildBottomDock();
        buildSettingsPanel();
    }

    private GradientDrawable navButtonBg(boolean primary) {
        GradientDrawable d = new GradientDrawable();
        d.setShape(GradientDrawable.RECTANGLE);
        d.setCornerRadius(dp(12));
        d.setColor(primary ? 0x4DFFFFFF : 0x26FFFFFF);
        d.setStroke(Math.max(1, dp(1)), primary ? 0x66FFFFFF : 0x3DFFFFFF);
        return d;
    }

    private void buildNavControls() {
        navOverlay = new FrameLayout(this);
        navOverlay.setClickable(false);
        navOverlay.setFocusable(false);

        navControls = new LinearLayout(this);
        navControls.setOrientation(LinearLayout.HORIZONTAL);
        navControls.setGravity(Gravity.CENTER);
        navControls.setClickable(false);

        btnPrev = new ImageView(this);
        btnPrev.setImageResource(R.drawable.ic_prev);
        btnPrev.setColorFilter(0xFFFFFFFF);
        btnPrev.setBackground(navButtonBg(false));
        btnPrev.setPadding(dp(8), dp(8), dp(8), dp(8));
        btnPrev.setContentDescription("Предыдущий трек");
        LinearLayout.LayoutParams prevLp = new LinearLayout.LayoutParams(dp(32), dp(32));
        prevLp.leftMargin = dp(2);
        prevLp.rightMargin = dp(2);
        navControls.addView(btnPrev, prevLp);
        btnPrev.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                skipTrack(-1);
            }
        });

        btnPlayPause = new ImageView(this);
        btnPlayPause.setImageResource(R.drawable.ic_play);
        btnPlayPause.setColorFilter(0xFFFFFFFF);
        btnPlayPause.setBackground(navButtonBg(true));
        btnPlayPause.setPadding(dp(10), dp(10), dp(10), dp(10));
        btnPlayPause.setContentDescription("Воспроизвести");
        LinearLayout.LayoutParams playLp = new LinearLayout.LayoutParams(dp(42), dp(42));
        playLp.leftMargin = dp(2);
        playLp.rightMargin = dp(2);
        navControls.addView(btnPlayPause, playLp);
        btnPlayPause.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                togglePlay();
            }
        });

        btnNext = new ImageView(this);
        btnNext.setImageResource(R.drawable.ic_next);
        btnNext.setColorFilter(0xFFFFFFFF);
        btnNext.setBackground(navButtonBg(false));
        btnNext.setPadding(dp(8), dp(8), dp(8), dp(8));
        btnNext.setContentDescription("Следующий трек");
        LinearLayout.LayoutParams nextLp = new LinearLayout.LayoutParams(dp(32), dp(32));
        nextLp.leftMargin = dp(2);
        nextLp.rightMargin = dp(2);
        navControls.addView(btnNext, nextLp);
        btnNext.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                skipTrack(1);
            }
        });

        navControlsLp = new FrameLayout.LayoutParams(WRAP, WRAP, Gravity.TOP | Gravity.CENTER_HORIZONTAL);
        navOverlay.addView(navControls, navControlsLp);

        root.addView(navOverlay, new FrameLayout.LayoutParams(MATCH, MATCH));

        root.addOnLayoutChangeListener(new View.OnLayoutChangeListener() {
            @Override
            public void onLayoutChange(View v, int left, int top, int right, int bottom,
                                       int oldLeft, int oldTop, int oldRight, int oldBottom) {
                positionNavControls();
            }
        });
        navControls.addOnLayoutChangeListener(new View.OnLayoutChangeListener() {
            @Override
            public void onLayoutChange(View v, int left, int top, int right, int bottom,
                                       int oldLeft, int oldTop, int oldRight, int oldBottom) {
                positionNavControls();
            }
        });
    }

    private void positionNavControls() {
        if (root == null || navControls == null || navControlsLp == null) return;
        int top = dp(62);
        if (navControlsLp.topMargin == top && navControls.getTranslationY() == 0f) return;
        navControlsLp.topMargin = top;
        navControls.setLayoutParams(navControlsLp);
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

        btnList = new ImageView(this);
        btnList.setImageResource(R.drawable.ic_list);
        btnList.setColorFilter(0xE6EBF4FF);
        btnList.setPadding(dp(11), dp(11), dp(11), dp(11));
        btnList.setBackground(glassCircle());
        btnList.setContentDescription("Список треков");
        LinearLayout.LayoutParams listLp = new LinearLayout.LayoutParams(dp(42), dp(42));
        listLp.leftMargin = dp(8);
        topBar.addView(btnList, listLp);
        btnList.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                toggleTrackList();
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
        resultsDrawerLp.topMargin = dp(112);
        root.addView(resultsDrawer, resultsDrawerLp);

        adapter = new TrackAdapter();
        resultsList.setAdapter(adapter);
    }

    private void buildBottomDock() {
        bottomDock = new LinearLayout(this);
        bottomDock.setOrientation(LinearLayout.HORIZONTAL);
        bottomDock.setGravity(Gravity.CENTER_VERTICAL);
        bottomDock.setBackground(glassBox(25f));
        bottomDock.setPadding(dp(16), 0, dp(16), 0);

        nowTitle = new TextView(this);
        nowTitle.setText("Введите название трека в поиске");
        nowTitle.setTextSize(TypedValue.COMPLEX_UNIT_SP, 12.5f);
        nowTitle.setTypeface(Typeface.DEFAULT_BOLD);
        nowTitle.setTextColor(0xFFFFFFFF);
        nowTitle.setSingleLine(true);
        nowTitle.setEllipsize(TextUtils.TruncateAt.END);
        bottomDock.addView(nowTitle, new LinearLayout.LayoutParams(0, WRAP, 1f));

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
                long stamp = System.currentTimeMillis();
                String[] versionUrls = new String[] {
                        "https://raw.githubusercontent.com/gaparan/MerfiMusic/main/version.json?t=" + stamp,
                        "https://cdn.jsdelivr.net/gh/gaparan/MerfiMusic@main/version.json?t=" + stamp,
                        "https://github.com/gaparan/MerfiMusic/raw/main/version.json?t=" + stamp
                };
                for (int i = 0; i < versionUrls.length; i++) {
                    HttpURLConnection c = null;
                    try {
                        c = openUrl(versionUrls[i], 6000);
                        c.setInstanceFollowRedirects(true);
                        c.setRequestProperty("Cache-Control", "no-cache");
                        c.setRequestProperty("Pragma", "no-cache");
                        int code = c.getResponseCode();
                        if (code == 200) {
                            JSONObject j = new JSONObject(readBody(c));
                            remoteVersion = j.optString("versionName", j.optString("version", ""));
                            apkUrl = j.optString("apkUrl", "");
                            if (remoteVersion.length() > 0) break;
                        } else {
                            error = "HTTP " + code;
                        }
                    } catch (Throwable t) {
                        error = t.getMessage();
                    } finally {
                        if (c != null) c.disconnect();
                    }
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
        if (!url.startsWith("https://")) {
            settingsStatus.setText("Некорректная ссылка обновления");
            return;
        }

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
                                    if (destroyed || !updating) return;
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
                            if (destroyed) return;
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
                            if (destroyed) return;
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
        PackageInstaller.Session session = null;
        FileInputStream in = null;
        OutputStream out = null;
        boolean committed = false;
        try {
            final PackageInstaller installer = getPackageManager().getPackageInstaller();
            PackageInstaller.SessionParams params = new PackageInstaller.SessionParams(
                    PackageInstaller.SessionParams.MODE_FULL_INSTALL);
            params.setSize(apkFile.length());
            final int sessionId = installer.createSession(params);
            session = installer.openSession(sessionId);
            in = new FileInputStream(apkFile);
            out = session.openWrite("base.apk", 0, apkFile.length());
            byte[] buf = new byte[16384];
            int n;
            while ((n = in.read(buf)) > 0) out.write(buf, 0, n);
            session.fsync(out);
            out.close();
            out = null;
            in.close();
            in = null;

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
            committed = true;
            session.close();
            session = null;
        } catch (Throwable t) {
            updating = false;
            btnCheckUpdate.setEnabled(true);
            btnInstallUpdate.setEnabled(true);
            settingsStatus.setText("Ошибка установки обновления");
        } finally {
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
            if (session != null) {
                if (!committed) {
                    try {
                        session.abandon();
                    } catch (Exception ignored) {
                    }
                }
                try {
                    session.close();
                } catch (Exception ignored) {
                }
            }
        }
    }

    /* ===================== INSETS & WINDOW ===================== */

    private void setupInsets() {
        root.setOnApplyWindowInsetsListener(new View.OnApplyWindowInsetsListener() {
            @Override
            public WindowInsets onApplyWindowInsets(View v, WindowInsets insets) {
                applySafeMargins(0, 0);
                return insets;
            }
        });
    }

    private void applySafeMargins(int top, int bottom) {
        topBarLp.topMargin = dp(12) + top;
        topBar.setLayoutParams(topBarLp);
        resultsDrawerLp.topMargin = dp(112) + top;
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
        w.addFlags(WindowManager.LayoutParams.FLAG_FULLSCREEN);
        hideSystemBars();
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

    @Override
    public void onWindowFocusChanged(boolean hasFocus) {
        super.onWindowFocusChanged(hasFocus);
        if (hasFocus) hideSystemBars();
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
        c.setRequestProperty("User-Agent", "MerfiMusic/1.3");
        return c;
    }

    private static String readBody(HttpURLConnection c) throws Exception {
        StringBuilder sb = new StringBuilder();
        InputStream in = c.getInputStream();
        BufferedReader br = new BufferedReader(new InputStreamReader(in, "UTF-8"));
        try {
            char[] buf = new char[8192];
            int n;
            while ((n = br.read(buf)) > 0) {
                sb.append(buf, 0, n);
            }
            return sb.toString();
        } finally {
            br.close();
        }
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

    /* ===================== SEARCH ===================== */

    private void showDrawer(boolean open) {
        resultsDrawer.setVisibility(open ? View.VISIBLE : View.GONE);
        if (!open) restoreTopBar();
    }

    private void restoreTopBar() {
        if (topBar == null) return;
        topBar.setVisibility(View.VISIBLE);
        topBar.setAlpha(1f);
        topBar.setTranslationY(0f);
        if (topBarLp != null) topBar.setLayoutParams(topBarLp);
    }

    private void toggleTrackList() {
        hideKeyboard();
        searchInput.clearFocus();
        closeSettings();
        if (resultsDrawer.getVisibility() == View.VISIBLE) {
            showDrawer(false);
            return;
        }
        if (tracks.isEmpty()) {
            String q = searchInput.getText().toString().trim();
            if (q.length() > 0) {
                doSearch(false);
            } else {
                showDrawer(true);
                resultsLabel.setText("Выбор треков");
                resultsList.setVisibility(View.GONE);
                statusView.setVisibility(View.VISIBLE);
                statusView.setText("Введите название трека в поиске сверху и нажмите «Найти»");
            }
            return;
        }
        showDrawer(true);
    }

    private void doSearch() {
        doSearch(false);
    }

    private void doSearch(final boolean autoPlay) {
        final String q = searchInput.getText().toString().trim();
        if (q.length() == 0) return;

        hideKeyboard();
        searchInput.clearFocus();
        closeSettings();
        showDrawer(true);
        resultsLabel.setText("Поиск...");
        tracks.clear();
        selectedTrackPos = -1;
        adapter.notifyDataSetChanged();
        resultsList.setVisibility(View.GONE);
        statusView.setVisibility(View.VISIBLE);
        statusView.setText("Ищем треки...");
        final int req = ++searchToken;
        waveMode = false;
        waveLoading = false;

        exec.execute(new Runnable() {
            @Override
            public void run() {
                List<Track> found = new ArrayList<Track>();
                boolean ok = false;
                try {
                    found = searchAudius(q);
                    ok = true;
                } catch (Throwable ignored) {
                }
                if (found.isEmpty()) {
                    try {
                        found = searchDeezer(q);
                        ok = true;
                    } catch (Throwable ignored) {
                    }
                }
                final List<Track> result = found;
                final boolean failed = !ok;
                ui.post(new Runnable() {
                    @Override
                    public void run() {
                        if (req != searchToken) return;
                        onSearchResult(q, result, failed, autoPlay);
                    }
                });
            }
        });
    }

    private List<Track> searchAudius(String query) throws Exception {
        String url = AUDIUS_BASE + "/v1/tracks/search?query=" + enc(query)
                + "&limit=40&app_name=" + APP_NAME;
        JSONObject json = getJson(url);
        JSONArray arr = json.optJSONArray("data");
        List<Track> out = new ArrayList<Track>();
        if (arr != null) {
            for (int i = 0; i < arr.length(); i++) {
                JSONObject tr = arr.optJSONObject(i);
                if (tr == null) continue;
                String id = tr.optString("id", "");
                if (id.length() == 0) continue;
                Track t = new Track();
                t.id = id;
                t.title = tr.optString("title", "Untitled");
                t.duration = tr.optInt("duration", 0);
                JSONObject user = tr.optJSONObject("user");
                t.artist = user != null ? user.optString("name", "Unknown Artist") : "Unknown Artist";
                JSONObject art = tr.optJSONObject("artwork");
                t.artUrl = "";
                if (art != null) {
                    String a = art.optString("150x150", "");
                    if (a.length() == 0) a = art.optString("480x480", "");
                    t.artUrl = a;
                }
                t.source = "audius";
                t.streamUrl = AUDIUS_BASE + "/v1/tracks/" + enc(id)
                        + "/stream?app_name=" + APP_NAME;
                out.add(t);
            }
        }
        return out;
    }

    private List<Track> searchDeezer(String query) throws Exception {
        String url = "https://api.deezer.com/search?q=" + enc(query) + "&limit=40";
        JSONObject json = getJson(url);
        JSONArray arr = json.optJSONArray("data");
        List<Track> out = new ArrayList<Track>();
        if (arr != null) {
            for (int i = 0; i < arr.length(); i++) {
                JSONObject tr = arr.optJSONObject(i);
                if (tr == null) continue;
                String preview = tr.optString("preview", "");
                if (preview.length() == 0) continue;
                Track t = new Track();
                t.id = "dz:" + tr.optString("id", "");
                t.title = tr.optString("title", "Untitled");
                JSONObject artist = tr.optJSONObject("artist");
                t.artist = artist != null ? artist.optString("name", "Unknown Artist") : "Unknown Artist";
                t.duration = 30;
                JSONObject album = tr.optJSONObject("album");
                t.artUrl = album != null ? album.optString("cover_medium", "") : "";
                t.source = "deezer";
                t.streamUrl = preview;
                out.add(t);
            }
        }
        return out;
    }

    private void onSearchResult(String query, List<Track> result, boolean failed, boolean autoPlay) {
        tracks.clear();
        selectedTrackPos = -1;
        tracks.addAll(result);
        adapter.notifyDataSetChanged();
        if (failed) {
            resultsLabel.setText("Ошибка");
            resultsList.setVisibility(View.GONE);
            statusView.setVisibility(View.VISIBLE);
            statusView.setText("Не удалось выполнить поиск. Проверьте интернет.");
            return;
        }
        resultsLabel.setText("Найдено: " + query);
        if (tracks.isEmpty()) {
            resultsList.setVisibility(View.GONE);
            statusView.setVisibility(View.VISIBLE);
            statusView.setText("Треки не найдены. Попробуйте другой запрос.");
        } else {
            statusView.setVisibility(View.GONE);
            resultsList.setVisibility(View.VISIBLE);
            updateListHeight(tracks.size());
            if (autoPlay) {
                selectedTrackPos = 0;
                showDrawer(false);
                playTrack(tracks.get(0));
            }
        }
    }

    private void startWave() {
        if (waveLoading) return;
        hideKeyboard();
        searchInput.clearFocus();
        closeSettings();
        showDrawer(false);
        waveMode = true;
        waveLoading = true;
        final int req = ++searchToken;
        final HashSet<String> played = new HashSet<String>(wavePlayed);
        exec.execute(new Runnable() {
            @Override
            public void run() {
                List<String> tags = new ArrayList<String>();
                for (int i = 0; i < WAVE_TAGS.length; i++) tags.add(WAVE_TAGS[i]);
                Collections.shuffle(tags);
                List<Track> found = new ArrayList<Track>();
                HashSet<String> ids = new HashSet<String>();
                boolean reset = false;
                for (int attempt = 0; attempt < tags.size() && found.size() < 12; attempt++) {
                    List<Track> got = waveTracksForTag(tags.get(attempt));
                    int addedThisTag = 0;
                    for (int i = 0; i < got.size() && addedThisTag < 4 && found.size() < 12; i++) {
                        Track tr = got.get(i);
                        if (tr.id == null || tr.id.length() == 0 || ids.contains(tr.id)) continue;
                        if (!played.contains(tr.id)) {
                            ids.add(tr.id);
                            found.add(tr);
                            addedThisTag++;
                        }
                    }
                }
                if (found.isEmpty()) {
                    reset = true;
                    for (int attempt = 0; attempt < Math.min(3, tags.size()) && found.isEmpty(); attempt++) {
                        List<Track> got = waveTracksForTag(tags.get(attempt));
                        for (int i = 0; i < got.size(); i++) {
                            Track tr = got.get(i);
                            if (tr.id == null || tr.id.length() == 0 || ids.contains(tr.id)) continue;
                            ids.add(tr.id);
                            found.add(tr);
                        }
                    }
                }
                Collections.shuffle(found);
                final List<Track> result = found;
                final boolean wasReset = reset;
                ui.post(new Runnable() {
                    @Override
                    public void run() {
                        if (req != searchToken) return;
                        waveLoading = false;
                        if (result.isEmpty()) {
                            waveMode = false;
                            showDrawer(true);
                            resultsLabel.setText("Моя волна");
                            resultsList.setVisibility(View.GONE);
                            statusView.setVisibility(View.VISIBLE);
                            statusView.setText("Не удалось запустить волну. Проверьте интернет.");
                            return;
                        }
                        if (wasReset) {
                            wavePlayed.clear();
                            persistWavePlayed();
                        }
                        tracks.clear();
                        tracks.addAll(result);
                        selectedTrackPos = 0;
                        adapter.notifyDataSetChanged();
                        resultsLabel.setText("Моя волна (TikTok)");
                        showDrawer(false);
                        playTrack(tracks.get(0));
                    }
                });
            }
        });
    }

    private static boolean isLikelyAiTrack(Track tr) {
        String check = ((tr.title == null ? "" : tr.title) + " "
                + (tr.artist == null ? "" : tr.artist)).toLowerCase(Locale.ROOT);
        return AI_TRACK.matcher(check).find();
    }

    private static List<Track> filterNonAi(List<Track> got) {
        List<Track> clean = new ArrayList<Track>();
        for (int i = 0; i < got.size(); i++) {
            Track tr = got.get(i);
            if (!isLikelyAiTrack(tr)) clean.add(tr);
        }
        return clean;
    }

    private List<Track> waveTracksForTag(String tag) {
        try {
            List<Track> got = filterNonAi(searchDeezer(tag));
            if (!got.isEmpty()) return got;
        } catch (Throwable ignored) {
        }
        try {
            return filterNonAi(searchAudius(tag));
        } catch (Throwable ignored) {
        }
        return new ArrayList<Track>();
    }

    private void persistWavePlayed() {
        getSharedPreferences(WAVE_PREFS, MODE_PRIVATE).edit()
                .putStringSet(WAVE_KEY, new HashSet<String>(wavePlayed)).apply();
    }

    private void markWavePlayed(Track tr) {
        if (!waveMode || tr == null || tr.id == null || tr.id.length() == 0) return;
        wavePlayed.add(tr.id);
        while (wavePlayed.size() > 500) {
            String first = wavePlayed.iterator().next();
            wavePlayed.remove(first);
        }
        persistWavePlayed();
    }

    private void updateListHeight(int count) {
        if (count <= 0) return;
        int dmH = getResources().getDisplayMetrics().heightPixels;
        int maxH = (int) (dmH * 0.55f) - dp(40);
        int h = count * dp(56) + dp(12);
        if (h > maxH) h = maxH;
        ViewGroup.LayoutParams lp = resultsList.getLayoutParams();
        if (lp != null) {
            lp.height = h;
            resultsList.setLayoutParams(lp);
        }
    }

    private void loadArtwork(final String url, final ImageView view) {
        Bitmap cached;
        synchronized (artCache) {
            cached = artCache.get(url);
        }
        if (cached != null) {
            view.setImageBitmap(cached);
            return;
        }
        exec.execute(new Runnable() {
            @Override
            public void run() {
                Bitmap bmp = null;
                HttpURLConnection conn = null;
                try {
                    conn = openUrl(url, 6000);
                    if (conn.getResponseCode() == 200) {
                        InputStream in = conn.getInputStream();
                        bmp = BitmapFactory.decodeStream(in);
                        in.close();
                    }
                } catch (Throwable ignored) {
                } finally {
                    if (conn != null) conn.disconnect();
                }
                if (bmp != null) {
                    synchronized (artCache) {
                        artCache.put(url, bmp);
                    }
                    final Bitmap b = bmp;
                    runOnUiThread(new Runnable() {
                        @Override
                        public void run() {
                            if (url.equals(view.getTag())) {
                                view.setImageBitmap(b);
                            }
                        }
                    });
                }
            }
        });
    }

    /* ===================== PLAYER ===================== */

    private String resolveRedirect(String urlStr) {
        String current = urlStr;
        for (int hop = 0; hop < 6; hop++) {
            HttpURLConnection c = null;
            try {
                c = openUrl(current, 6000);
                c.setInstanceFollowRedirects(false);
                c.setRequestProperty("Accept", "*/*");
                int code = c.getResponseCode();
                if (code >= 300 && code < 400) {
                    String loc = c.getHeaderField("Location");
                    if (loc == null || loc.length() == 0) return null;
                    if (loc.startsWith("http://") || loc.startsWith("https://")) {
                        current = loc;
                    } else {
                        current = new URL(new URL(current), loc).toString();
                    }
                } else if (code == 200 || code == 206) {
                    return current;
                } else {
                    return null;
                }
            } catch (Throwable t) {
                return null;
            } finally {
                if (c != null) c.disconnect();
            }
        }
        return current;
    }

    private void playTrack(final Track tr) {
        if (tr == null || tr.streamUrl == null || tr.streamUrl.length() == 0) return;
        playingTrack = tr;

        final int token = ++playToken;
        restoreTopBar();
        nowTitle.setText(tr.artist + " — " + tr.title);
        timeLabel.setText("0:00");
        markWavePlayed(tr);

        clearLyrics();
        lyricCurr.setVisibility(View.VISIBLE);
        lyricCurr.setText("Поиск текста песни...");
        fetchLyrics(tr.title, tr.artist, tr.duration);

        releasePlayer();
        setPlayPauseIcon(false);

        final String stream = tr.streamUrl;
        exec.execute(new Runnable() {
            @Override
            public void run() {
                String candidate = resolveRedirect(stream);
                if (candidate == null) candidate = stream;
                final String chosen = candidate;
                ui.post(new Runnable() {
                    @Override
                    public void run() {
                        if (token == playToken) startPlayer(chosen, token, tr);
                    }
                });
            }
        });
    }

    private void startPlayer(final String streamUrl, final int token, final Track tr) {
        releasePlayer();
        visView.setPlaying(false);
        try {
            final MediaPlayer mp = new MediaPlayer();
            player = mp;
            playerPreparing = true;
            mp.setAudioStreamType(AudioManager.STREAM_MUSIC);
            mp.setOnPreparedListener(new MediaPlayer.OnPreparedListener() {
                @Override
                public void onPrepared(MediaPlayer m) {
                    if (token != playToken || player != m) return;
                    playerPreparing = false;
                    playerPrepared = true;
                    startVisualizer(m);
                    try {
                        m.start();
                    } catch (Exception ignored) {
                    }
                    setPlayPauseIcon(true);
                    visView.setPlaying(true);
                }
            });
            mp.setOnCompletionListener(new MediaPlayer.OnCompletionListener() {
                @Override
                public void onCompletion(MediaPlayer m) {
                    if (token != playToken || player != m) return;
                    playerPrepared = false;
                    setPlayPauseIcon(false);
                    visView.setPlaying(false);
                    if (tracks.size() > 1 || waveMode) {
                        ui.postDelayed(new Runnable() {
                            @Override
                            public void run() {
                                if (token == playToken) skipTrack(1);
                            }
                        }, 120);
                    }
                }
            });
            mp.setOnErrorListener(new MediaPlayer.OnErrorListener() {
                @Override
                public boolean onError(MediaPlayer m, int what, int extra) {
                    if (token == playToken && player == m) {
                        playerPreparing = false;
                        playerPrepared = false;
                        setPlayPauseIcon(false);
                        visView.setPlaying(false);
                        nowTitle.setText("Ошибка воспроизведения трека");
                        if (tracks.size() > 1 || waveMode) {
                            ui.postDelayed(new Runnable() {
                                @Override
                                public void run() {
                                    if (token == playToken) skipTrack(1);
                                }
                            }, 350);
                        }
                    }
                    return true;
                }
            });
            mp.setDataSource(streamUrl);
            mp.prepareAsync();
        } catch (Throwable e) {
            releasePlayer();
            nowTitle.setText("Ошибка воспроизведения трека");
            setPlayPauseIcon(false);
        }
    }

    private void setPlayPauseIcon(boolean playing) {
        if (btnPlayPause == null) return;
        btnPlayPause.setImageResource(playing ? R.drawable.ic_pause : R.drawable.ic_play);
        btnPlayPause.setContentDescription(playing ? "Пауза" : "Воспроизвести");
    }

    private void skipTrack(int direction) {
        if (tracks.isEmpty()) {
            if (direction > 0 && waveMode) startWave();
            return;
        }
        int size = tracks.size();
        int idx = -1;
        if (playingTrack != null) {
            for (int i = 0; i < size; i++) {
                Track t = tracks.get(i);
                if (t.id != null && t.id.equals(playingTrack.id)) {
                    idx = i;
                    break;
                }
            }
        }
        if (idx < 0) idx = selectedTrackPos;
        if (idx < 0 || idx >= size) idx = 0;
        idx = (idx + direction) % size;
        if (idx < 0) idx += size;
        if (waveMode && direction > 0 && idx == 0) {
            selectedTrackPos = 0;
            startWave();
            return;
        }
        selectedTrackPos = idx;
        if (adapter != null) adapter.notifyDataSetChanged();
        showDrawer(false);
        closeSettings();
        playTrack(tracks.get(idx));
    }

    private void togglePlay() {
        if (playerPreparing) return;
        if (player == null || !playerPrepared) {
            hideKeyboard();
            searchInput.clearFocus();
            closeSettings();
            if (!tracks.isEmpty()) {
                int idx = selectedTrackPos;
                if (idx < 0 || idx >= tracks.size()) idx = 0;
                selectedTrackPos = idx;
                if (adapter != null) adapter.notifyDataSetChanged();
                playTrack(tracks.get(idx));
            } else if (waveMode) {
                startWave();
            } else if (searchInput.getText().toString().trim().length() > 0) {
                doSearch(true);
            } else {
                startWave();
            }
            return;
        }
        try {
            if (player.isPlaying()) {
                player.pause();
                setPlayPauseIcon(false);
                visView.setPlaying(false);
            } else {
                player.start();
                setPlayPauseIcon(true);
                visView.setPlaying(true);
            }
        } catch (Exception ignored) {
        }
    }

    private void releaseVisualizer() {
        if (visualizer != null) {
            try {
                visualizer.setEnabled(false);
            } catch (Exception ignored) {
            }
            try {
                visualizer.release();
            } catch (Exception ignored) {
            }
            visualizer = null;
        }
        visView.setLiveSpectrum(null, 0f, 0f, false);
    }

    private void releasePlayer() {
        playerPreparing = false;
        visView.setPlaying(false);
        releaseVisualizer();
        if (player != null) {
            try {
                player.reset();
            } catch (Exception ignored) {
            }
            try {
                player.release();
            } catch (Exception ignored) {
            }
            player = null;
        }
        playerPrepared = false;
    }

    private void startVisualizer(MediaPlayer mp) {
        if (!hasAudioPermission) return;
        releaseVisualizer();
        try {
            int[] range = Visualizer.getCaptureSizeRange();
            int desired = 1024;
            int captureSize = desired;
            if (range != null && range.length >= 2) {
                if (captureSize > range[1]) captureSize = range[1];
                if (captureSize < range[0]) captureSize = range[0];
                captureSize = Math.max(range[0], Math.min(range[1], captureSize));
            }
            final int fftSize = captureSize;
            final Visualizer v = new Visualizer(mp.getAudioSessionId());
            v.setCaptureSize(captureSize);
            v.setDataCaptureListener(new Visualizer.OnDataCaptureListener() {
                @Override
                public void onWaveFormDataCapture(Visualizer visualizer, byte[] waveform, int samplingRate) {
                }

                @Override
                public void onFftDataCapture(Visualizer visualizer, byte[] fft, int samplingRate) {
                    if (fft == null || fft.length < 4) return;
                    int bins = fft.length / 2;
                    float[] sp = new float[bins];
                    float energy = 0f;
                    for (int i = 0; i < bins; i++) {
                        float re = fft[2 * i];
                        float im = fft[2 * i + 1];
                        float mag = (float) Math.sqrt(re * re + im * im) / 128f;
                        if (mag > 1f) mag = 1f;
                        float shaped = (float) Math.pow(mag, 0.62) * 1.6f;
                        if (shaped > 1f) shaped = 1f;
                        sp[i] = shaped;
                        energy += mag;
                    }
                    float binWidth = samplingRate / (float) fftSize;
                    int maxBin = Math.min(bins - 1, Math.max(2, (int) Math.floor(160f / binWidth)));
                    float bs = 0f;
                    int bc = 0;
                    for (int b = 1; b <= maxBin; b++) {
                        bs += sp[b];
                        bc++;
                    }
                    float realBass = bc > 0 ? bs / bc : 0f;
                    boolean valid = energy > 0.015f;
                    visView.setLiveSpectrum(sp, binWidth, realBass, valid);
                }
            }, Visualizer.getMaxCaptureRate(), false, true);
            v.setEnabled(true);
            visualizer = v;
        } catch (Throwable t) {
            visualizer = null;
        }
    }

    private static String formatTime(int seconds) {
        if (seconds < 0) seconds = 0;
        int m = seconds / 60;
        int s = seconds % 60;
        return m + ":" + (s < 10 ? "0" : "") + s;
    }

    private void updatePlaybackUI() {
        if (player == null || !playerPrepared) return;
        try {
            int cur = player.getCurrentPosition();
            timeLabel.setText(formatTime(cur / 1000));
            updateLyricsDisplay(cur / 1000f);
        } catch (Exception ignored) {
        }
    }

    /* ===================== LYRICS ===================== */

    private void clearLyrics() {
        lyricToken++;
        syncedLyrics.clear();
        plainLyrics.clear();
        lastLyricIdx = -2;
        lyricPrev.setText("");
        lyricNext.setText("");
        lyricCurr.setText("");
        lyricCurr.setVisibility(View.GONE);
    }

    private void setCurrLyric(String text) {
        if (text == null) text = "";
        lyricCurr.setText(text);
        lyricCurr.setVisibility(text.length() == 0 ? View.GONE : View.VISIBLE);
    }

    private static List<LyricLine> parseLrc(String lrcText) {
        List<LyricLine> out = new ArrayList<LyricLine>();
        String[] lines = lrcText.split("\n");
        for (int i = 0; i < lines.length; i++) {
            String line = lines[i];
            if (line == null) continue;
            if (line.endsWith("\r")) line = line.substring(0, line.length() - 1);
            Matcher m = LRC_TAG.matcher(line);
            List<Float> times = new ArrayList<Float>();
            while (m.find()) {
                int min = Integer.parseInt(m.group(1));
                int sec = Integer.parseInt(m.group(2));
                String msStr = m.group(3);
                int ms = 0;
                if (msStr != null) {
                    while (msStr.length() < 3) msStr = msStr + "0";
                    if (msStr.length() > 3) msStr = msStr.substring(0, 3);
                    ms = Integer.parseInt(msStr);
                }
                times.add(min * 60 + sec + ms / 1000f);
            }
            String text = LRC_TAG.matcher(line).replaceAll("").trim();
            if (!times.isEmpty() && text.length() > 0) {
                for (int t = 0; t < times.size(); t++) {
                    LyricLine ll = new LyricLine();
                    ll.time = times.get(t);
                    ll.text = text;
                    out.add(ll);
                }
            }
        }
        Collections.sort(out, new Comparator<LyricLine>() {
            @Override
            public int compare(LyricLine a, LyricLine b) {
                return Float.compare(a.time, b.time);
            }
        });
        return out;
    }

    private static String stripBrackets(String title) {
        String s = LYRICS_NOISE.matcher(BRACKETS.matcher(title).replaceAll("")).replaceAll(" ");
        s = s.replaceAll("\\s+", " ").trim();
        return s.length() > 0 ? s : title;
    }

    private void fetchLyrics(final String title, final String artist, final int duration) {
        final int token = lyricToken;
        exec.execute(new Runnable() {
            @Override
            public void run() {
                try {
                    String cleanTitle = stripBrackets(title);
                    String cleanArtist = artist == null ? "" : artist.trim();
                    String q = enc((cleanArtist + " " + cleanTitle).trim());
                    HttpURLConnection c = openUrl("https://lrclib.net/api/search?q=" + q, 5000);
                    JSONArray list;
                    try {
                        int code = c.getResponseCode();
                        if (code != 200) throw new Exception("HTTP " + code);
                        list = new JSONArray(readBody(c));
                    } finally {
                        c.disconnect();
                    }

                    JSONObject best = null;
                    if (list.length() > 0) {
                        for (int i = 0; i < list.length(); i++) {
                            JSONObject item = list.optJSONObject(i);
                            if (item == null) continue;
                            String synced = item.optString("syncedLyrics", "");
                            if (synced != null && synced.length() > 0) {
                                int d = item.optInt("duration", 0);
                                if (duration <= 0 || Math.abs(d - duration) < 10) {
                                    best = item;
                                    break;
                                }
                            }
                        }
                        if (best == null) {
                            for (int i = 0; i < list.length(); i++) {
                                JSONObject item = list.optJSONObject(i);
                                if (item != null && item.optString("syncedLyrics", "").length() > 0) {
                                    best = item;
                                    break;
                                }
                            }
                        }
                        if (best == null) best = list.optJSONObject(0);
                    }

                    final List<LyricLine> parsed;
                    final List<String> plain;
                    if (best != null && best.optString("syncedLyrics", "").length() > 0) {
                        parsed = parseLrc(best.optString("syncedLyrics", ""));
                        plain = new ArrayList<String>();
                    } else if (best != null && best.optString("plainLyrics", "").length() > 0) {
                        parsed = new ArrayList<LyricLine>();
                        plain = new ArrayList<String>();
                        String[] lines = best.optString("plainLyrics", "").split("\n");
                        for (int i = 0; i < lines.length; i++) {
                            String t = lines[i].trim();
                            if (t.length() > 0) plain.add(t);
                        }
                    } else {
                        parsed = new ArrayList<LyricLine>();
                        plain = new ArrayList<String>();
                    }

                    runOnUiThread(new Runnable() {
                        @Override
                        public void run() {
                            if (token != lyricToken) return;
                            syncedLyrics.clear();
                            syncedLyrics.addAll(parsed);
                            plainLyrics.clear();
                            plainLyrics.addAll(plain);
                            lastLyricIdx = -2;
                            if (!syncedLyrics.isEmpty()) {
                                setCurrLyric("");
                                updateLyricsDisplay(player != null && playerPrepared
                                        ? player.getCurrentPosition() / 1000f : 0f);
                            } else if (!plainLyrics.isEmpty()) {
                                setCurrLyric(plainLyrics.get(0));
                                lyricNext.setText(plainLyrics.size() > 1 ? plainLyrics.get(1) : "");
                            } else {
                                setCurrLyric("");
                            }
                        }
                    });
                } catch (Throwable e) {
                    runOnUiThread(new Runnable() {
                        @Override
                        public void run() {
                            if (token == lyricToken) setCurrLyric("");
                        }
                    });
                }
            }
        });
    }

    private void updateLyricsDisplay(float curTime) {
        if (!syncedLyrics.isEmpty()) {
            int idx = -1;
            for (int i = 0; i < syncedLyrics.size(); i++) {
                if (syncedLyrics.get(i).time <= curTime + 0.15f) idx = i;
                else break;
            }
            if (idx != lastLyricIdx) {
                lastLyricIdx = idx;
                lyricPrev.setText(idx > 0 ? syncedLyrics.get(idx - 1).text : "");
                setCurrLyric(idx >= 0 ? syncedLyrics.get(idx).text : "♪ ♪ ♪");
                lyricNext.setText(idx + 1 < syncedLyrics.size() ? syncedLyrics.get(idx + 1).text : "");
            }
        } else if (!plainLyrics.isEmpty() && player != null && playerPrepared) {
            int dur = 0;
            try {
                dur = player.getDuration();
            } catch (Exception ignored) {
            }
            if (dur > 0) {
                float ratio = clampF(curTime / (dur / 1000f), 0f, 0.999f);
                int idx = (int) Math.floor(ratio * plainLyrics.size());
                if (idx >= plainLyrics.size()) idx = plainLyrics.size() - 1;
                if (idx != lastLyricIdx) {
                    lastLyricIdx = idx;
                    lyricPrev.setText(idx > 0 ? plainLyrics.get(idx - 1) : "");
                    setCurrLyric(plainLyrics.get(idx));
                    lyricNext.setText(idx + 1 < plainLyrics.size() ? plainLyrics.get(idx + 1) : "");
                }
            }
        }
    }

    /* ===================== ADAPTER ===================== */

    private class TrackAdapter extends BaseAdapter {
        @Override
        public int getCount() {
            return tracks.size();
        }

        @Override
        public Object getItem(int position) {
            return tracks.get(position);
        }

        @Override
        public long getItemId(int position) {
            return position;
        }

        @Override
        public View getView(final int position, View convertView, ViewGroup parent) {
            final Track tr = tracks.get(position);

            LinearLayout row = new LinearLayout(MainActivity.this);
            row.setOrientation(LinearLayout.HORIZONTAL);
            row.setGravity(Gravity.CENTER_VERTICAL);
            row.setPadding(dp(10), dp(8), dp(10), dp(8));

            GradientDrawable rbg = new GradientDrawable();
            rbg.setCornerRadius(dp(13));
            rbg.setColor(position == selectedTrackPos ? 0x26FFFFFF : 0x00000000);
            row.setBackground(rbg);

            ImageView art = new ImageView(MainActivity.this);
            art.setScaleType(ImageView.ScaleType.CENTER_CROP);
            GradientDrawable abg = new GradientDrawable();
            abg.setCornerRadius(dp(9));
            abg.setColor(0x14FFFFFF);
            abg.setStroke(Math.max(1, dp(1)), 0x1FFFFFFF);
            art.setBackground(abg);
            art.setClipToOutline(true);
            LinearLayout.LayoutParams artLp = new LinearLayout.LayoutParams(dp(40), dp(40));
            artLp.rightMargin = dp(10);
            row.addView(art, artLp);
            if (tr.artUrl != null && tr.artUrl.length() > 0) {
                art.setTag(tr.artUrl);
                loadArtwork(tr.artUrl, art);
            }

            LinearLayout meta = new LinearLayout(MainActivity.this);
            meta.setOrientation(LinearLayout.VERTICAL);
            row.addView(meta, new LinearLayout.LayoutParams(0, WRAP, 1f));

            TextView title = new TextView(MainActivity.this);
            title.setText(tr.title);
            title.setTextSize(TypedValue.COMPLEX_UNIT_SP, 13f);
            title.setTypeface(Typeface.DEFAULT_BOLD);
            title.setTextColor(0xFFFFFFFF);
            title.setSingleLine(true);
            title.setEllipsize(TextUtils.TruncateAt.END);
            meta.addView(title, new LinearLayout.LayoutParams(MATCH, WRAP));

            TextView artist = new TextView(MainActivity.this);
            artist.setText(tr.artist);
            artist.setTextSize(TypedValue.COMPLEX_UNIT_SP, 11.5f);
            artist.setTextColor(0x9ED2E0F5);
            artist.setSingleLine(true);
            artist.setEllipsize(TextUtils.TruncateAt.END);
            LinearLayout.LayoutParams aLp = new LinearLayout.LayoutParams(MATCH, WRAP);
            aLp.topMargin = dp(2);
            meta.addView(artist, aLp);

            TextView dur = new TextView(MainActivity.this);
            dur.setText(formatTime(tr.duration));
            dur.setTextSize(TypedValue.COMPLEX_UNIT_SP, 11f);
            dur.setTextColor(0x80D2E0F5);
            LinearLayout.LayoutParams dLp = new LinearLayout.LayoutParams(WRAP, WRAP);
            dLp.leftMargin = dp(10);
            row.addView(dur, dLp);

            row.setOnClickListener(new View.OnClickListener() {
                @Override
                public void onClick(View v) {
                    selectedTrackPos = position;
                    TrackAdapter.this.notifyDataSetChanged();
                    showDrawer(false);
                    playTrack(tr);
                }
            });
            return row;
        }
    }

    /* ===================== LIFECYCLE ===================== */

    @Override
    public void onBackPressed() {
        if (settingsPanel != null && settingsPanel.getVisibility() == View.VISIBLE) {
            closeSettings();
            return;
        }
        if (resultsDrawer.getVisibility() == View.VISIBLE) {
            showDrawer(false);
            return;
        }
        super.onBackPressed();
    }

    @Override
    protected void onDestroy() {
        destroyed = true;
        playToken++;
        searchToken++;
        lyricToken++;
        updateToken++;
        ui.removeCallbacksAndMessages(null);
        super.onDestroy();
        if (installReceiver != null) {
            try {
                unregisterReceiver(installReceiver);
            } catch (Exception ignored) {
            }
            installReceiver = null;
        }
        releasePlayer();
        exec.shutdownNow();
    }
}
