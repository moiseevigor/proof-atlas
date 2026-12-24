FROM python:3.12-slim
LABEL org.opencontainers.image.source="https://github.com/moiseevigor/proof-atlas"
COPY dist/*.whl /wheels/
RUN pip install --no-cache-dir --no-index /wheels/*.whl && proof-atlas init /demo --example reversals && proof-atlas build /demo /site
USER 65534:65534
EXPOSE 8766
CMD ["python", "-m", "http.server", "8766", "--directory", "/site"]
