#!/bin/bash
# regen_host_certs.sh: regenerate the Lean sources of the 36 host layer certificates (Models/Q4S: 36 x 322 chunk modules, C.lean,
# MANIFEST.json) from the public Qwen3-4B checkpoint with the joint paper's generator, and check them file by file.
#   bash regen_host_certs.sh GEN_LAYERS_N_PY QWEN3_4B_DIR OUT_DIR
# GEN_LAYERS_N_PY: the joint paper's gen_layers_n.py (sha256 81585cc01a33e7ed...); QWEN3_4B_DIR: Qwen/Qwen3-4B at revision
# 1cfa9a7208912126459214e8b04321603b3df60c (config.json, model.safetensors.index.json, model-0000{1,2,3}-of-00003.safetensors).
# Needs python3 with numpy. About 52 s and 1.4 GB per layer in one process (36 layers: about 30 minutes); writes 14.66 GB.
set -eu
GEN=$1; MODEL=$2; OUT=$3
HERE=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$OUT"
python3 -I "$GEN" --model "$MODEL" --out "$OUT" --name Q4S
( cd "$OUT" && sha256sum -c --quiet "$HERE/HOST_CERTS_Q4S.sha256" ) && echo "ALL 11594 FILES EQUAL"
