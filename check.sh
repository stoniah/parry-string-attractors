#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lean -t0 -DwarningAsError=true TwoMarks.lean
lake build
lake env lean -t0 -DwarningAsError=true Audit.lean
python3 -B verify.py
lake env lean -t0 -DwarningAsError=true BBWTAudit.lean
python3 -B BBWT/verify_linear.py --max-length 7 --local-length 8 --random 100
python3 -B BBWT/stress.py
