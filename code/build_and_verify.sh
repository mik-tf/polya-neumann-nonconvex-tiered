#!/usr/bin/env bash
set -euo pipefail

# Build and verify all C99 and C++17 programs for polya-neumann-nonconvex-tiered.
# Enforces MT-401 on code/certify_rays_c99.c:
#   - -ffp-contract=off -mno-fma -fno-builtin -frounding-math
#   - zero libm dynamic linkage (readelf -d / ldd)
#   - FMA=0 in objdump -d for both -O0 and -O2
#   - byte-identical -O0 == -O2 output verified by sha256sum
#
# Run from the paper directory (containing code/ and results/).

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PAPER_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
BUILD_DIR="${BUILD_DIR:-${PAPER_DIR}/.build_verify}"
mkdir -p "${BUILD_DIR}" "${PAPER_DIR}/results"

LOG="${PAPER_DIR}/results/build_and_parity.log"
C99_LOG="${PAPER_DIR}/code/c99_build_check.log"
: > "${LOG}"
: > "${C99_LOG}"

log() {
  printf '%s\n' "$*" | tee -a "${LOG}"
}

check_fma_zero() {
  local bin="$1"
  local label="$2"
  local hits
  hits="$(objdump -d "${bin}" | grep -iE '\bv?fn?m(add|sub)' || true)"
  if [[ -n "${hits}" ]]; then
    log "FAIL ${label}: FMA instructions detected!"
    printf '%s\n' "${hits}" | head -n 10 >> "${LOG}"
    exit 1
  fi
  log "[PASS] ${label}: FMA=0"
}

log "=== Build & Parity Verification ($(date -u +%Y-%m-%dT%H:%M:%SZ)) ==="
log "Host: $(hostname) ($(uname -m))"
log "GCC: $(gcc --version | head -n 1)"

# 1. Standalone C99 zero-libm directed-rounding interval certifier (MT-401)
C99_FLAGS=(-std=c99 -ffp-contract=off -mno-fma -fno-builtin -frounding-math -Wall -Wextra -Werror)
gcc -O0 "${C99_FLAGS[@]}" "${PAPER_DIR}/code/certify_rays_c99.c" -o "${BUILD_DIR}/cert_O0"
gcc -O2 "${C99_FLAGS[@]}" "${PAPER_DIR}/code/certify_rays_c99.c" -o "${BUILD_DIR}/cert_O2"

if readelf -d "${BUILD_DIR}/cert_O2" | grep -qi 'libm\.so'; then
  log "FAIL certify_rays_c99: libm.so linked!"
  exit 1
fi
log "[PASS] certify_rays_c99: zero libm linkage (readelf -d clean)"

check_fma_zero "${BUILD_DIR}/cert_O0" "certify_rays_c99 -O0"
check_fma_zero "${BUILD_DIR}/cert_O2" "certify_rays_c99 -O2"

"${BUILD_DIR}/cert_O0" > "${BUILD_DIR}/cert_O0.txt"
"${BUILD_DIR}/cert_O2" > "${BUILD_DIR}/cert_O2.txt"
SHA_O0="$(sha256sum "${BUILD_DIR}/cert_O0.txt" | awk '{print $1}')"
SHA_O2="$(sha256sum "${BUILD_DIR}/cert_O2.txt" | awk '{print $1}')"
if [[ "${SHA_O0}" != "${SHA_O2}" ]]; then
  log "FAIL certify_rays_c99: O0 vs O2 SHA-256 mismatch (${SHA_O0} vs ${SHA_O2})"
  exit 1
fi
cp "${BUILD_DIR}/cert_O2.txt" "${PAPER_DIR}/results/certify_rays_c99.txt"
log "[PASS] certify_rays_c99: -O0 == -O2 byte-identical (sha256=${SHA_O2})"

cat > "${C99_LOG}" <<EOF
certify_rays_c99.c MT-401 verification record
flags: -std=c99 -ffp-contract=off -mno-fma -fno-builtin -frounding-math -Wall -Wextra -Werror (no -lm)
libm_linked: 0
FMA=0 (-O0 and -O2 objdump -d verified)
-O0 == -O2 (byte-identical sha256)
sha256_O0: ${SHA_O0}
sha256_O2: ${SHA_O2}
EOF

# 2. C++17 verifiers (balls, Burton-Miller BEM, corroborating ray tracing)
CXX_FLAGS=(-std=c++17 -ffp-contract=off -mno-fma -Wall -Wextra)
for name in verify_neumann_balls verify_neumann_bem verify_rays_tiered; do
  g++ -O0 "${CXX_FLAGS[@]}" "${PAPER_DIR}/code/${name}.cpp" -o "${BUILD_DIR}/${name}_O0" -lm
  g++ -O2 "${CXX_FLAGS[@]}" "${PAPER_DIR}/code/${name}.cpp" -o "${BUILD_DIR}/${name}_O2" -lm
  check_fma_zero "${BUILD_DIR}/${name}_O0" "${name} -O0"
  check_fma_zero "${BUILD_DIR}/${name}_O2" "${name} -O2"
  "${BUILD_DIR}/${name}_O2" > "${PAPER_DIR}/results/${name}.txt"
  if [[ "${name}" != "verify_neumann_bem" ]]; then
    "${BUILD_DIR}/${name}_O0" > "${BUILD_DIR}/${name}_O0.txt"
    s0="$(sha256sum "${BUILD_DIR}/${name}_O0.txt" | awk '{print $1}')"
    s2="$(sha256sum "${PAPER_DIR}/results/${name}.txt" | awk '{print $1}')"
    if [[ "${s0}" != "${s2}" ]]; then
      log "FAIL ${name}: O0 vs O2 SHA-256 mismatch (${s0} vs ${s2})"
      exit 1
    fi
    log "[PASS] ${name}: -O0 == -O2 byte-identical (sha256=${s2})"
  else
    s2="$(sha256sum "${PAPER_DIR}/results/${name}.txt" | awk '{print $1}')"
    log "[PASS] ${name}: -O2 completed with FMA=0 (sha256=${s2})"
  fi
done

# 3. Exact rational Python minorant verifier
python3 -I "${PAPER_DIR}/code/verify_minorants_exact.py" > "${PAPER_DIR}/results/verify_minorants_exact.txt"
log "[PASS] verify_minorants_exact.py completed"

rm -rf "${BUILD_DIR}"
log "ALL BUILD AND PARITY CHECKS PASSED."
