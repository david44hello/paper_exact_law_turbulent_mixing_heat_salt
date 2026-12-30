# Cryptographic Timestamp Proof — paper_exact_law_turbulent_mixing_heat_salt (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_exact_law_turbulent_mixing_heat_salt (v3)`
- **Proof Package Generated:** `2026-12-30 02:45:22 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e62681a6d66e83e9adba2e919c41ad88808e1e2c129a61d1a9db394c2d83cf14`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-30 02:45:16 UTC** (signed by DigiCert, serial `0x1647181932EBD2605163E2D62D49864B`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-30 02:45 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `exact_law_turbulent_mixing_heat_salt_v3.pdf` | 1,029,752 | `c7432ada84b31206e6f1f2e55d89ab161a8682ccf787b614eb6b51fbecd968ed` |
| `exact_law_turbulent_mixing_heat_salt_v3.tex` | 120,194 | `85bddb464cb4ee4bcf72922616a6e65475d6d890c202f2fdb4fb5c1543682053` |
| `exact_law_turbulent_mixing_heat_salt_v3_source.zip` | 373,187 | `ed06522256240b3da58b171dd3a7b9af937999c6ff1e6690d99725bf2a528580` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e62681a6d66e83e9adba2e919c41ad88808e1e2c129a61d1a9db394c2d83cf14`) at **`2026-12-30 02:45:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `exact_law_turbulent_mixing_heat_salt_v3.pdf.tsr` certifies `exact_law_turbulent_mixing_heat_salt_v3.pdf` (SHA-256 `c7432ada84b31206e6f1f2e55d89ab161a8682ccf787b614eb6b51fbecd968ed`) at **`2026-12-30 02:45:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e62681a6d66e83e9adba2e919c41ad88808e1e2c129a61d1a9db394c2d83cf14`) — **Pending Bitcoin confirmation — submitted 2026-12-30 02:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `exact_law_turbulent_mixing_heat_salt_v3.pdf.ots` certifies `exact_law_turbulent_mixing_heat_salt_v3.pdf` (SHA-256 `c7432ada84b31206e6f1f2e55d89ab161a8682ccf787b614eb6b51fbecd968ed`) — **Pending Bitcoin confirmation — submitted 2026-12-30 02:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25774854
- **GitHub:** https://github.com/david44hello/paper_exact_law_turbulent_mixing_heat_salt/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25774854`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_exact_law_turbulent_mixing_heat_salt/tree/v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_exact_law_turbulent_mixing_heat_salt`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_exact_law_turbulent_mixing_heat_salt (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `exact_law_turbulent_mixing_heat_salt_v3.pdf` and `exact_law_turbulent_mixing_heat_salt_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
