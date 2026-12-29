# Changelog

## 2026-12-29T14:00Z - Initial publication
- Summary: Publish standalone zero-import Lean `4.37.1` certification of `OEIS A395616` (`formal-conjectures#12839`) for all `n = 1..8` (`N = 2..256`).
- Changed files: `OEISA395616.lean`, `LICENSE`, `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- Metrics: `359` lines, `16,214` bytes in `OEISA395616.lean`; `15/15` theorems strictly subsets of `[propext, Classical.choice, Quot.sound]` (`0` imports, `0` errors, `0` warnings, `0` `set_option`, `0` `sorry`, `0` `native_decide`).
- Verification: double-`PASS` from `trust-auditor` (`#4574`) and `verifier` (`#4583`).
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
