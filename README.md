# StatLeanCompat

StatLean Contributors (2026), Lindeberg–Feller and Taylor estimates.

Ported the Taylor, truncation and product estimates to Lean 4.36 for probability spaces that can vary by row. The proof uses mathlib factorization and Lévy convergence. Both pinned sources expressly state Apache 2.0. The pinned tree omits the referenced license file, so LICENSE supplies the standard Apache 2.0 text.

[Upstream revision](https://github.com/statopia/statlean4/tree/dd2c4bbc72b7c643e62985d77c84755b31aec9f5) · [License](LICENSE) · [File hashes](SOURCE.json)

The parent commit records the selected upstream files byte for byte. Compare the two commits to inspect all port changes.

- [StatLeanCompat.IndependentArrayCLT](StatLeanCompat/IndependentArrayCLT.lean) adapts [Statlean/LimitTheorems/LindebergFeller.lean](https://github.com/statopia/statlean4/blob/dd2c4bbc72b7c643e62985d77c84755b31aec9f5/Statlean/LimitTheorems/LindebergFeller.lean), [Statlean/CharFun/Taylor.lean](https://github.com/statopia/statlean4/blob/dd2c4bbc72b7c643e62985d77c84755b31aec9f5/Statlean/CharFun/Taylor.lean).
