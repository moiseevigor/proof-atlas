"""Optional URL adapter. Import from a Django host's URL configuration."""

from inspect import iscoroutinefunction
from mimetypes import guess_type
from pathlib import PurePosixPath

from django.http import HttpResponse, HttpResponseForbidden, HttpResponseNotAllowed, HttpResponseNotFound
from django.urls import include, path
from django.views.decorators.cache import never_cache

from .edition import Edition, EditionUnavailable

TYPES = {
    ".js": "text/javascript",
    ".mjs": "text/javascript",
    ".gz": "application/gzip",
    ".lean": "text/plain; charset=utf-8",
    ".tex": "text/plain; charset=utf-8",
    ".woff2": "font/woff2",
}


def mount(route, source, *, allow, name=None):
    """Mount a trusted snapshot under a fixed prefix, with a host policy on every request."""
    if not callable(allow) or iscoroutinefunction(allow):
        raise TypeError("Supply synchronous allow(request) for every reader and edition asset")
    if route and (not route.endswith("/") or route.startswith("/") or "<" in route):
        raise ValueError("Use a fixed Django URL prefix with a trailing slash")
    edition = source if isinstance(source, Edition) else Edition(source)

    @never_cache
    def serve(request, asset="", **kwargs):
        if allow(request) is not True:
            return HttpResponseForbidden()
        if request.method not in ("GET", "HEAD"):
            return HttpResponseNotAllowed(["GET", "HEAD"])
        try:
            body = edition.read(asset)
        except EditionUnavailable:
            return HttpResponse(status=503)
        if body is None:
            return HttpResponseNotFound()
        filename = asset or "index.html"
        mime = TYPES.get(PurePosixPath(filename).suffix.lower()) or guess_type(filename)[0]
        return HttpResponse(
            body if request.method == "GET" else b"",
            content_type=mime or "application/octet-stream",
            headers={"Content-Length": str(len(body)), "X-Content-Type-Options": "nosniff"},
        )

    return path(route, include([path("", serve, name=name), path("<path:asset>", serve)]))
