package com.example.myapp;

import android.content.Context;
import android.graphics.Canvas;
import android.graphics.LinearGradient;
import android.graphics.Paint;
import android.graphics.RectF;
import android.graphics.Shader;
import android.view.MotionEvent;
import android.view.View;

public class ProgressView extends View {

    public interface OnSeekListener {
        void onSeek(float ratio);
    }

    private float progress = 0f;
    private OnSeekListener listener;
    private final Paint bgPaint = new Paint(Paint.ANTI_ALIAS_FLAG);
    private final Paint fillPaint = new Paint(Paint.ANTI_ALIAS_FLAG);
    private Shader fillShader;

    public ProgressView(Context context) {
        super(context);
        bgPaint.setColor(0x26FFFFFF);
        bgPaint.setStyle(Paint.Style.FILL);
        fillPaint.setStyle(Paint.Style.FILL);
    }

    public void setOnSeekListener(OnSeekListener l) {
        listener = l;
    }

    public void setProgress(float p) {
        if (p < 0f) p = 0f;
        if (p > 1f) p = 1f;
        if (Math.abs(p - progress) < 0.0005f) return;
        progress = p;
        invalidate();
    }

    @Override
    protected void onSizeChanged(int w, int h, int oldw, int oldh) {
        super.onSizeChanged(w, h, oldw, oldh);
        if (w > 0) {
            fillShader = new LinearGradient(0, 0, w, 0, 0xFFB8D4FF, 0xFFFFFFFF, Shader.TileMode.CLAMP);
        }
    }

    @Override
    protected void onDraw(Canvas canvas) {
        super.onDraw(canvas);
        float w = getWidth();
        float h = getHeight();
        float r = h * 0.5f;

        RectF full = new RectF(0, 0, w, h);
        canvas.drawRoundRect(full, r, r, bgPaint);

        float fw = w * progress;
        if (fw > 0.5f) {
            fillPaint.setShader(fillShader);
            canvas.drawRoundRect(new RectF(0, 0, fw, h), Math.min(r, fw * 0.5f), Math.min(r, fw * 0.5f), fillPaint);
            fillPaint.setShader(null);
        }
    }

    private void seekFromX(float x) {
        if (listener == null) return;
        float w = getWidth();
        if (w <= 0f) return;
        float ratio = x / w;
        if (ratio < 0f) ratio = 0f;
        if (ratio > 1f) ratio = 1f;
        listener.onSeek(ratio);
    }

    @Override
    public boolean onTouchEvent(MotionEvent event) {
        int action = event.getActionMasked();
        if (action == MotionEvent.ACTION_DOWN) {
            seekFromX(event.getX());
            return true;
        } else if (action == MotionEvent.ACTION_MOVE) {
            seekFromX(event.getX());
            return true;
        } else if (action == MotionEvent.ACTION_UP) {
            seekFromX(event.getX());
            return true;
        }
        return super.onTouchEvent(event);
    }
}
