#!/bin/sh
set -eu
cd "$(dirname "$0")"
exec lake env python3 -B verify.py
