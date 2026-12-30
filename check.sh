#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lean -t0 -DwarningAsError=true TwoMarks.lean
lake build
lake env lean -t0 -DwarningAsError=true Audit.lean
python3 -B verify.py
