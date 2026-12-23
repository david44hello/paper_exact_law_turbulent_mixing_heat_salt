# Cryptographic Timestamp Proof — paper_exact_law_turbulent_mixing_heat_salt (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_exact_law_turbulent_mixing_heat_salt (v2)`
- **Proof Package Generated:** `2026-12-23 02:50:20 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `371735a68f477950926bac1a59bd198094574daa67a35c1e5045cabb0aa228bf`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:50:14 UTC** (signed by DigiCert, serial `0xF029518680F0F9A1027D3ED366416261`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `exact_law_turbulent_mixing_heat_salt_v2.pdf` | 1,058,828 | `c5f916c04cde5376fbd8a3d4b8606f250624cbcfc8f5a7f56df10f0ce574562b` |
| `exact_law_turbulent_mixing_heat_salt_v2.tex` | 107,887 | `ea13072dc17caa0d433c0d71eaa8c98d5276d202b8c4e7700e8059eb9d502870` |
| `exact_law_turbulent_mixing_heat_salt_v2_source.zip` | 356,276 | `d3ef5c95f96a303b6fb6b1fe3caba193c8885ed49e8c5cbfc7739bcfae126e59` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `371735a68f477950926bac1a59bd198094574daa67a35c1e5045cabb0aa228bf`) at **`2026-12-23 02:50:14 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `exact_law_turbulent_mixing_heat_salt_v2.pdf.tsr` certifies `exact_law_turbulent_mixing_heat_salt_v2.pdf` (SHA-256 `c5f916c04cde5376fbd8a3d4b8606f250624cbcfc8f5a7f56df10f0ce574562b`) at **`2026-12-23 02:50:14 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `371735a68f477950926bac1a59bd198094574daa67a35c1e5045cabb0aa228bf`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `exact_law_turbulent_mixing_heat_salt_v2.pdf.ots` certifies `exact_law_turbulent_mixing_heat_salt_v2.pdf` (SHA-256 `c5f916c04cde5376fbd8a3d4b8606f250624cbcfc8f5a7f56df10f0ce574562b`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549163
- **GitHub:** https://github.com/david44hello/paper_exact_law_turbulent_mixing_heat_salt/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549163`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_exact_law_turbulent_mixing_heat_salt/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_exact_law_turbulent_mixing_heat_salt`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `exact_law_turbulent_mixing_heat_salt_v2.pdf` and `exact_law_turbulent_mixing_heat_salt_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
