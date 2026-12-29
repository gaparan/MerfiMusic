package com.example.myapp;

import android.content.Context;
import android.graphics.Bitmap;
import android.graphics.Canvas;
import android.graphics.Paint;
import android.graphics.Path;
import android.graphics.RadialGradient;
import android.graphics.RectF;
import android.graphics.Shader;
import android.view.View;

import java.util.Random;

public class VisualizerView extends View {

    private static final int M = 84;
    private static final int POINT_COUNT = 2 * M - 2;
    private static final float F_MIN = 20f;
    private static final float F_MAX = 18000f;
    private static final int FOG_TEX_SIZE = 128;
    private static final int SNOW_COUNT = 80;

    private final float density;

    private float W = 360f, H = 640f;
    private float cx = 180f, cy = 288f, R = 60f, maxAmp = 72f;
    private float time = 0f, pulse = 0f, shake = 0f;
    private long lastNanos = 0L;

    private final float[] freqArr = new float[M];
    private final float[] weightArr = new float[M];
    private final float[] notchArr = new float[M];
    private final float[] sinArr = new float[M];
    private final float[] cosArr = new float[M];
    private final float[] rawSpec = new float[M];
    private final float[] rawTmp = new float[M];
    private final float[] spec = new float[M];
    private final float[] heightArr = new float[M];
    private final float[] kickShape = new float[M];
    private final float[] snareShape = new float[M];
    private final float[] hatShape = new float[M];
    private final float[] ptsX = new float[POINT_COUNT];
    private final float[] ptsY = new float[POINT_COUNT];

    private final Path spectrumPath = new Path();

    private final Paint fillPaint = new Paint(Paint.ANTI_ALIAS_FLAG);
    private final Paint strokePaint = new Paint(Paint.ANTI_ALIAS_FLAG);
    private final Paint bitmapPaint = new Paint(Paint.FILTER_BITMAP_FLAG | Paint.ANTI_ALIAS_FLAG);

    private RadialGradient vigShader;

    private final FogLayer[] fogLayers = new FogLayer[2];
    private final Bitmap[] flakeSprites = new Bitmap[4];

    private static class FogLayer {
        Bitmap tex;
        float ox, oy, vx, vy, scale, baseAlpha, pulseBoost;
    }

    private static class SnowP {
        float x, y, z, drawSize, alpha, rot, rotSpeed, swayAmp, swayPhase, swayFreq, fallSpeed;
        int type;
    }

    private final SnowP[] snow = new SnowP[SNOW_COUNT];
    private final Random rnd = new Random();

    private volatile float[] liveSpec;
    private volatile float liveBass = 0f;
    private volatile float liveBinWidth = 43.066f;
    private volatile boolean liveValid = false;
    private volatile boolean playing = false;

    private float currentBass = 0f;
    private float bassPrev = 0f;
    private long lastBeatNanos = -1000000000000L;

    public VisualizerView(Context context) {
        super(context);
        density = context.getResources().getDisplayMetrics().density;
        W = context.getResources().getDisplayMetrics().widthPixels;
        H = context.getResources().getDisplayMetrics().heightPixels;
        cx = W * 0.5f;
        cy = H * 0.45f;
        float minDim = Math.min(W, H);
        R = Math.max(44f * density, minDim * 0.16f);
        maxAmp = R * 1.22f;

        fillPaint.setStyle(Paint.Style.FILL);
        strokePaint.setStyle(Paint.Style.STROKE);

        initSpectrum();
        initFog();
        buildFlakeSprites();
        for (int i = 0; i < SNOW_COUNT; i++) {
            snow[i] = new SnowP();
            spawnSnow(snow[i], true);
        }
    }

    public void setLiveSpectrum(float[] spectrum, float binWidth, float bass, boolean valid) {
        liveSpec = spectrum;
        liveBinWidth = binWidth;
        liveBass = bass;
        liveValid = valid;
    }

    public void setPlaying(boolean p) {
        playing = p;
    }

    private static float clamp(float v, float a, float b) {
        return v < a ? a : (v > b ? b : v);
    }

    /* ===================== SPECTRUM SETUP ===================== */

    private void initSpectrum() {
        for (int i = 0; i < M; i++) {
            float t = i / (float) (M - 1);
            float theta = t * (float) Math.PI;
            freqArr[i] = (float) (F_MIN * Math.pow(F_MAX / F_MIN, t));
            weightArr[i] = 1f - 0.50f * (float) Math.pow(t, 0.70);
            notchArr[i] = 1f - 0.42f * (float) Math.exp(-Math.pow(t / 0.055, 2));
            sinArr[i] = (float) Math.sin(theta);
            cosArr[i] = (float) Math.cos(theta);
        }
        for (int i = 0; i < M; i++) {
            double lf = Math.log(freqArr[i]);
            kickShape[i] = (float) Math.exp(-Math.pow((lf - Math.log(65.0)) / 0.85, 2));
            snareShape[i] = (float) Math.exp(-Math.pow((lf - Math.log(700.0)) / 1.00, 2));
            hatShape[i] = (float) Math.exp(-Math.pow((lf - Math.log(9500.0)) / 0.65, 2));
        }
    }

    /* ===================== FOG ===================== */

    private static float hash2D(int ix, int iy, int seed) {
        int n = ix * 374761393 + iy * 668265263 + seed * 1442695041;
        n ^= (n >>> 13);
        n *= 1274126177;
        n ^= (n >>> 16);
        return (n & 0xFFFFFFFFL) / 4294967295f;
    }

    private static float tileNoise(float x, float y, int period, int seed) {
        int xi = (int) Math.floor(x);
        int yi = (int) Math.floor(y);
        float xf = x - xi;
        float yf = y - yi;

        float u = xf * xf * (3 - 2 * xf);
        float v = yf * yf * (3 - 2 * yf);

        int x0 = ((xi % period) + period) % period;
        int x1 = (x0 + 1) % period;
        int y0 = ((yi % period) + period) % period;
        int y1 = (y0 + 1) % period;

        float a = hash2D(x0, y0, seed);
        float b = hash2D(x1, y0, seed);
        float c = hash2D(x0, y1, seed);
        float d = hash2D(x1, y1, seed);

        return (a * (1 - u) + b * u) * (1 - v) + (c * (1 - u) + d * u) * v;
    }

    private Bitmap createFogTexture(int seed, float baseFreq, int octaves, float contrastPower, int r, int g, int b) {
        int[] px = new int[FOG_TEX_SIZE * FOG_TEX_SIZE];
        for (int y = 0; y < FOG_TEX_SIZE; y++) {
            float ny = y / (float) FOG_TEX_SIZE;
            for (int x = 0; x < FOG_TEX_SIZE; x++) {
                float nx = x / (float) FOG_TEX_SIZE;
                float val = 0f, amp = 0.5f, freq = baseFreq, norm = 0f;
                for (int o = 0; o < octaves; o++) {
                    val += tileNoise(nx * freq, ny * freq, (int) freq, seed + o * 97) * amp;
                    norm += amp;
                    amp *= 0.5f;
                    freq *= 2f;
                }
                val /= norm;
                float ridge = 1f - Math.abs(val * 2f - 1f);
                float density = val * 0.62f + ridge * ridge * 0.38f;
                density = clamp((density - 0.28f) / 0.72f, 0f, 1f);
                density = (float) Math.pow(density, contrastPower);
                int a = Math.round(density * 255f);
                px[y * FOG_TEX_SIZE + x] = (a << 24) | (r << 16) | (g << 8) | b;
            }
        }
        Bitmap bm = Bitmap.createBitmap(FOG_TEX_SIZE, FOG_TEX_SIZE, Bitmap.Config.ARGB_8888);
        bm.setPixels(px, 0, FOG_TEX_SIZE, 0, 0, FOG_TEX_SIZE, FOG_TEX_SIZE);
        return bm;
    }

    private void initFog() {
        FogLayer l1 = new FogLayer();
        l1.tex = createFogTexture(17, 3, 4, 1.6f, 178, 180, 186);
        l1.ox = 0.12f; l1.oy = 0.25f; l1.vx = 0.012f; l1.vy = -0.005f;
        l1.scale = 1.35f; l1.baseAlpha = 0.13f; l1.pulseBoost = 0.07f;

        FogLayer l2 = new FogLayer();
        l2.tex = createFogTexture(73, 4, 4, 1.8f, 208, 210, 216);
        l2.ox = 0.64f; l2.oy = 0.48f; l2.vx = -0.020f; l2.vy = -0.008f;
        l2.scale = 1.05f; l2.baseAlpha = 0.10f; l2.pulseBoost = 0.09f;

        fogLayers[0] = l1;
        fogLayers[1] = l2;
    }

    private void updateFog(float dt) {
        float speedBoost = 1f + pulse * 0.4f;
        for (int i = 0; i < 2; i++) {
            FogLayer l = fogLayers[i];
            l.ox = (l.ox + l.vx * dt * speedBoost) % 1f;
            l.oy = (l.oy + l.vy * dt * speedBoost) % 1f;
            if (l.ox < 0) l.ox += 1f;
            if (l.oy < 0) l.oy += 1f;
        }
    }

    private void drawFog(Canvas canvas) {
        float baseSpan = Math.max(W, H);
        RectF dst = new RectF();
        for (int i = 0; i < 2; i++) {
            FogLayer l = fogLayers[i];
            float tileSize = baseSpan * l.scale;
            float startX = -l.ox * tileSize;
            float startY = -l.oy * tileSize;
            float alphaF = clamp(l.baseAlpha + pulse * l.pulseBoost, 0f, 0.45f);
            bitmapPaint.setAlpha((int) (alphaF * 255f));
            for (float x = startX; x < W; x += tileSize) {
                for (float y = startY; y < H; y += tileSize) {
                    dst.set(x, y, x + tileSize + 1f, y + tileSize + 1f);
                    canvas.drawBitmap(l.tex, null, dst, bitmapPaint);
                }
            }
        }
        bitmapPaint.setAlpha(255);
    }

    /* ===================== SNOW ===================== */

    private void buildFlakeSprites() {
        for (int type = 0; type < 4; type++) {
            Bitmap bm = Bitmap.createBitmap(64, 64, Bitmap.Config.ARGB_8888);
            Canvas c = new Canvas(bm);
            c.scale(2f, 2f);
            c.translate(16f, 16f);

            Paint p = new Paint(Paint.ANTI_ALIAS_FLAG);
            p.setColor(0xFFFFFFFF);
            p.setStyle(Paint.Style.FILL);
            Paint sp = new Paint(Paint.ANTI_ALIAS_FLAG);
            sp.setColor(0xFFFFFFFF);
            sp.setStyle(Paint.Style.STROKE);
            sp.setStrokeCap(Paint.Cap.ROUND);

            float s = 12f;

            if (type == 0) {
                c.drawCircle(0, 0, 4.5f, p);
                p.setColor(0x47FFFFFF);
                c.drawCircle(0, 0, 9.5f, p);
            } else if (type == 1) {
                sp.setStrokeWidth(2.0f);
                for (int k = 0; k < 6; k++) {
                    double a = (k / 6.0) * Math.PI * 2;
                    c.drawLine(0, 0, (float) (Math.cos(a) * s), (float) (Math.sin(a) * s), sp);
                }
                c.drawCircle(0, 0, 2.2f, p);
            } else if (type == 2) {
                sp.setStrokeWidth(1.7f);
                for (int k = 0; k < 6; k++) {
                    double a = (k / 6.0) * Math.PI * 2;
                    float ca = (float) Math.cos(a);
                    float sa = (float) Math.sin(a);
                    c.drawLine(0, 0, ca * s, sa * s, sp);

                    float[] branches = {0.52f, 0.78f};
                    for (int bi = 0; bi < 2; bi++) {
                        float f = branches[bi];
                        float bx = ca * s * f;
                        float by = sa * s * f;
                        float bl = s * (1 - f) * 0.65f;
                        double a1 = a + Math.PI * 0.55;
                        double a2 = a - Math.PI * 0.55;
                        c.drawLine(bx, by, bx + (float) (Math.cos(a1) * bl), by + (float) (Math.sin(a1) * bl), sp);
                        c.drawLine(bx, by, bx + (float) (Math.cos(a2) * bl), by + (float) (Math.sin(a2) * bl), sp);
                    }
                }
                c.drawCircle(0, 0, 2.2f, p);
            } else {
                sp.setStrokeWidth(1.5f);
                for (int k = 0; k < 12; k++) {
                    double a = (k / 12.0) * Math.PI * 2;
                    float len = (k % 2 == 0) ? s : s * 0.65f;
                    c.drawLine(0, 0, (float) (Math.cos(a) * len), (float) (Math.sin(a) * len), sp);
                }
                c.drawCircle(0, 0, 2.2f, p);
            }

            flakeSprites[type] = bm;
        }
    }

    private void spawnSnow(SnowP p, boolean initial) {
        p.z = rnd.nextFloat();
        float depth = 0.35f + p.z * 0.65f;

        p.x = rnd.nextFloat() * W;
        p.y = initial ? rnd.nextFloat() * H : (-20f - rnd.nextFloat() * 30f) * density;
        p.drawSize = (7f + rnd.nextFloat() * 11f) * depth * density;
        p.alpha = (0.28f + rnd.nextFloat() * 0.52f) * (0.45f + p.z * 0.55f);
        p.rot = rnd.nextFloat() * (float) Math.PI * 2f;
        p.rotSpeed = (rnd.nextFloat() - 0.5f) * 1.4f * depth;
        p.swayAmp = (8f + rnd.nextFloat() * 18f) * depth * density;
        p.swayPhase = rnd.nextFloat() * (float) Math.PI * 2f;
        p.swayFreq = 0.35f + rnd.nextFloat() * 0.55f;
        p.fallSpeed = (16f + rnd.nextFloat() * 26f) * depth * density;

        float r = rnd.nextFloat();
        if (p.z < 0.35f) p.type = 0;
        else if (p.z < 0.62f) p.type = r < 0.6f ? 1 : 0;
        else if (p.z < 0.84f) p.type = r < 0.5f ? 2 : 1;
        else p.type = r < 0.55f ? 2 : 3;
    }

    private void updateSnow(float dt) {
        for (int i = 0; i < SNOW_COUNT; i++) {
            SnowP p = snow[i];
            p.x += (float) Math.sin(time * p.swayFreq + p.swayPhase) * p.swayAmp * dt;
            p.y += p.fallSpeed * dt;
            p.rot += p.rotSpeed * dt;
            if (p.y > H + 25f * density || p.x < -40f * density || p.x > W + 40f * density) {
                spawnSnow(p, false);
            }
        }
    }

    private void drawSnow(Canvas canvas) {
        RectF dst = new RectF();
        for (int i = 0; i < SNOW_COUNT; i++) {
            SnowP p = snow[i];
            if (p.alpha < 0.02f) continue;
            bitmapPaint.setAlpha((int) (p.alpha * 255f));
            float half = p.drawSize * 0.5f;
            if (p.type == 0) {
                dst.set(p.x - half, p.y - half, p.x + half, p.y + half);
                canvas.drawBitmap(flakeSprites[0], null, dst, bitmapPaint);
            } else {
                int s = canvas.save();
                canvas.translate(p.x, p.y);
                canvas.rotate((float) Math.toDegrees(p.rot));
                dst.set(-half, -half, half, half);
                canvas.drawBitmap(flakeSprites[p.type], null, dst, bitmapPaint);
                canvas.restoreToCount(s);
            }
        }
        bitmapPaint.setAlpha(255);
    }

    /* ===================== SIZE ===================== */

    @Override
    protected void onSizeChanged(int w, int h, int oldw, int oldh) {
        super.onSizeChanged(w, h, oldw, oldh);
        if (w <= 0 || h <= 0) return;
        W = w;
        H = h;
        cx = W * 0.5f;
        cy = H * 0.45f;
        float minDim = Math.min(W, H);
        R = Math.max(44f * density, minDim * 0.16f);
        maxAmp = R * 1.22f;

        float outer = (float) Math.hypot(W, H) * 0.52f;
        vigShader = new RadialGradient(cx, cy, Math.max(1f, outer),
                new int[]{0x00000000, 0x5C000000, 0xF2000000},
                new float[]{0f, 0.55f, 1f}, Shader.TileMode.CLAMP);

        for (int i = 0; i < SNOW_COUNT; i++) {
            spawnSnow(snow[i], true);
        }
    }

    /* ===================== AUDIO INPUT ===================== */

    private void updateAmbientWave(boolean playingNoCors) {
        float speed = playingNoCors ? 2.5f : 0.85f;
        float beatPos = time * speed;
        float frac = beatPos - (float) Math.floor(beatPos);
        int beatIdx = (int) Math.floor(beatPos);
        int barBeat = beatIdx % 4;

        float baseLevel = playingNoCors ? 0.85f : 0.24f;
        float kick = (float) Math.exp(-frac * 6.0f) * Math.min(1f, frac / 0.015f) * baseLevel;
        if (barBeat == 1 || barBeat == 3) kick *= 0.55f;

        float snare = 0f;
        if (barBeat == 1 || barBeat == 3) {
            snare = (float) Math.exp(-frac * 9.0f) * Math.min(1f, frac / 0.01f) * (baseLevel * 0.6f);
        }

        float hat = (0.5f + 0.5f * (float) Math.sin(time * (playingNoCors ? 18f : 5f))) * (baseLevel * 0.35f);

        currentBass = kick;
        for (int i = 0; i < M; i++) {
            float ripple = 0.055f * (0.5f + 0.5f * (float) Math.sin(i * 0.31f - time * 2.6f))
                    + 0.03f * (0.5f + 0.5f * (float) Math.sin(i * 0.73f + time * 3.4f));
            float v = kick * kickShape[i] + snare * snareShape[i] + hat * hatShape[i] + ripple;
            rawSpec[i] = v > 1f ? 1f : v;
        }
    }

    private void readAudio() {
        float[] ls = liveSpec;
        if (!playing) {
            updateAmbientWave(false);
            return;
        }
        if (!liveValid || ls == null || ls.length == 0) {
            updateAmbientWave(true);
            return;
        }
        currentBass = clamp(liveBass, 0f, 1f);
        float bw = liveBinWidth > 0f ? liveBinWidth : 43.066f;
        int n = ls.length;
        for (int i = 0; i < M; i++) {
            float bin = freqArr[i] / bw;
            int b0 = (int) Math.floor(bin);
            int b1 = b0 + 1;
            if (b0 < 0) b0 = 0;
            if (b0 >= n) b0 = n - 1;
            if (b1 >= n) b1 = n - 1;
            float val = (ls[b0] + ls[b1]) * 0.5f;
            rawSpec[i] = val > 1f ? 1f : (val < 0f ? 0f : val);
        }
    }

    private void smoothSpectrum(float dt) {
        rawTmp[0] = rawSpec[0] * 0.5f + rawSpec[1] * 0.5f;
        rawTmp[M - 1] = rawSpec[M - 1] * 0.5f + rawSpec[M - 2] * 0.5f;
        for (int i = 1; i < M - 1; i++) {
            rawTmp[i] = rawSpec[i] * 0.5f + (rawSpec[i - 1] + rawSpec[i + 1]) * 0.25f;
        }

        float kA = 1f - (float) Math.exp(-dt * 55f);
        float kR = 1f - (float) Math.exp(-dt * 14f);

        for (int i = 0; i < M; i++) {
            float target = rawTmp[i] * weightArr[i] * notchArr[i];
            float cur = spec[i];
            spec[i] = cur + (target - cur) * (target > cur ? kA : kR);
        }
    }

    private void buildPoints(float baseR) {
        int idx = 0;
        for (int i = 0; i < M; i++) {
            float r = baseR + heightArr[i];
            ptsX[idx] = cx + sinArr[i] * r;
            ptsY[idx] = cy - cosArr[i] * r;
            idx++;
        }
        for (int i = M - 2; i >= 1; i--) {
            float r = baseR + heightArr[i];
            ptsX[idx] = cx - sinArr[i] * r;
            ptsY[idx] = cy - cosArr[i] * r;
            idx++;
        }
    }

    private void buildPath() {
        spectrumPath.reset();
        int n = POINT_COUNT;
        int last = n - 1;
        spectrumPath.moveTo((ptsX[last] + ptsX[0]) * 0.5f, (ptsY[last] + ptsY[0]) * 0.5f);
        for (int i = 0; i < n; i++) {
            int next = (i + 1 == n) ? 0 : (i + 1);
            spectrumPath.quadTo(ptsX[i], ptsY[i],
                    (ptsX[i] + ptsX[next]) * 0.5f, (ptsY[i] + ptsY[next]) * 0.5f);
        }
        spectrumPath.close();
    }

    private void detectBeat(float bass) {
        long now = System.nanoTime();
        if (bass > 0.22f && bass > bassPrev * 1.18f && now - lastBeatNanos > 130000000L) {
            lastBeatNanos = now;
            shake = Math.max(shake, clamp(bass * 1.20f, 0.12f, 1f));
        }
        bassPrev = bass;
    }

    /* ===================== DRAWING ===================== */

    private void drawGlow(Canvas canvas) {
        float[] scales = {1.20f, 1.09f, 1.02f};
        int[] alphas = {28, 62, 130};
        int[] colors = {0xFF8FC4FF, 0xFFB8D8FF, 0xFFDCEBFF};
        for (int i = 0; i < 3; i++) {
            int s = canvas.save();
            canvas.scale(scales[i], scales[i], cx, cy);
            fillPaint.setColor(colors[i]);
            fillPaint.setAlpha(Math.min(255, (int) (alphas[i] * (1f + pulse * 0.55f))));
            canvas.drawPath(spectrumPath, fillPaint);
            canvas.restoreToCount(s);
        }
        fillPaint.setAlpha(255);
    }

    private void drawSpectrum(Canvas canvas) {
        fillPaint.setColor(0xFFF2F7FF);
        fillPaint.setAlpha(255);
        canvas.drawPath(spectrumPath, fillPaint);
        strokePaint.setStyle(Paint.Style.STROKE);
        strokePaint.setStrokeWidth(1.2f * density);
        strokePaint.setColor(0x8CE1F0FF);
        canvas.drawPath(spectrumPath, strokePaint);
    }

    private void drawGlassCenter(Canvas canvas, float cr) {
        int s0 = canvas.save();

        RadialGradient g = new RadialGradient(cx, cy, Math.max(1f, cr),
                new int[]{0xF03B3F47, 0xF516181C, 0xFA060708, 0xFA22252B},
                new float[]{0f, 0.38f, 0.85f, 1f}, Shader.TileMode.CLAMP);
        fillPaint.setShader(g);
        canvas.drawCircle(cx, cy, cr, fillPaint);
        fillPaint.setShader(null);

        canvas.save();
        Path clip = new Path();
        clip.addCircle(cx, cy, cr, Path.Direction.CW);
        canvas.clipPath(clip);

        float hx = cx - cr * 0.24f;
        float hy = cy - cr * 0.36f;
        float hrx = cr * 0.44f;
        float hry = cr * 0.24f;
        canvas.save();
        canvas.rotate((float) Math.toDegrees(-0.45), hx, hy);
        RadialGradient hs = new RadialGradient(hx, hy, Math.max(1f, hrx),
                new int[]{0x5CFFFFFF, 0x00FFFFFF}, new float[]{0f, 1f}, Shader.TileMode.CLAMP);
        fillPaint.setShader(hs);
        canvas.drawOval(new RectF(hx - hrx, hy - hry, hx + hrx, hy + hry), fillPaint);
        fillPaint.setShader(null);
        canvas.restore();

        float bx = cx + cr * 0.22f;
        float by = cy + cr * 0.48f;
        float brx = cr * 0.36f;
        float bry = cr * 0.14f;
        canvas.save();
        canvas.rotate((float) Math.toDegrees(-0.25), bx, by);
        fillPaint.setColor(0x24FFFFFF);
        canvas.drawOval(new RectF(bx - brx, by - bry, bx + brx, by + bry), fillPaint);
        canvas.restore();

        canvas.restore();

        strokePaint.setStyle(Paint.Style.STROKE);
        strokePaint.setStrokeWidth(1.6f * density);
        int a = (int) ((0.32f + pulse * 0.38f) * 255f);
        if (a > 255) a = 255;
        if (a < 0) a = 0;
        strokePaint.setColor((a << 24) | 0x00E1F0FF);
        canvas.drawCircle(cx, cy, Math.max(0f, cr - 0.75f * density), strokePaint);

        float rimR = Math.max(1f, cr - 1.2f * density);
        float startDeg = (time * 34f) % 360f;
        strokePaint.setStrokeWidth(2.4f * density);
        strokePaint.setStrokeCap(Paint.Cap.ROUND);
        int arcA = (int) ((0.45f + pulse * 0.45f) * 255f);
        if (arcA > 255) arcA = 255;
        strokePaint.setColor((arcA << 24) | 0x00F5FAFF);
        canvas.drawArc(new RectF(cx - rimR, cy - rimR, cx + rimR, cy + rimR),
                startDeg, 48f + pulse * 36f, false, strokePaint);
        strokePaint.setStrokeCap(Paint.Cap.BUTT);

        canvas.restoreToCount(s0);
    }

    private void render(Canvas canvas) {
        canvas.drawColor(0xFF000000);

        drawFog(canvas);
        drawSnow(canvas);

        float sx = (rnd.nextFloat() * 2f - 1f) * shake * 11f * density;
        float sy = (rnd.nextFloat() * 2f - 1f) * shake * 11f * density;

        int save = canvas.save();
        canvas.translate(sx, sy);

        float idleBreath = (float) Math.sin(time * 2.2f) * 0.012f;
        float baseR = R * (1f + idleBreath + pulse * 0.075f);

        buildPoints(baseR);
        buildPath();
        drawGlow(canvas);
        drawSpectrum(canvas);
        drawGlassCenter(canvas, baseR);

        canvas.restoreToCount(save);

        if (vigShader != null) {
            fillPaint.setColor(0xFFFFFFFF);
            fillPaint.setShader(vigShader);
            canvas.drawRect(0, 0, W, H, fillPaint);
            fillPaint.setShader(null);
        }
    }

    @Override
    protected void onDraw(Canvas canvas) {
        super.onDraw(canvas);

        long now = System.nanoTime();
        if (lastNanos == 0L) lastNanos = now;
        float dt = (now - lastNanos) / 1000000000f;
        if (dt > 0.05f) dt = 0.05f;
        if (dt < 0f) dt = 0f;
        lastNanos = now;
        time += dt;

        readAudio();
        float bassLevel = currentBass;

        if (bassLevel > pulse) pulse = bassLevel;
        else pulse *= (float) Math.exp(-dt * 12f);
        if (pulse < 0.0005f) pulse = 0f;

        detectBeat(bassLevel);

        shake *= (float) Math.exp(-dt * 8.5f);
        if (shake < 0.001f) shake = 0f;

        smoothSpectrum(dt);

        for (int i = 0; i < M; i++) {
            heightArr[i] = (float) Math.pow(spec[i], 0.95) * maxAmp;
        }

        updateFog(dt);
        updateSnow(dt);
        render(canvas);

        postInvalidateOnAnimation();
    }
}
