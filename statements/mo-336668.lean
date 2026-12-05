import Mathlib

/-!
# What is the right notion of exponentiation in beta N?

Source: https://mathoverflow.net/questions/336668
Credit: @bry789123-star

The post says that addition on the Stone-Cech compactification of the positive integers,
`p + q = lim_{n → p} lim_{m → q} (n + m)`, is not commutative, so that the order of the two
limits matters: `lim_{n → p} lim_{m → q} (n + m) ≠ lim_{m → q} lim_{n → p} (n + m)` (for some
`p, q`). We use the standard model of beta N as the ultrafilters on `ℕ+`; the extension to beta N
of a map `f : ℕ+ → βℕ+` is `p ↦ p.bind f`, and of `m ↦ n + m` is `q ↦ q.map (n + ·)`, so the two
iterated limits are the two `bind`/`map` expressions below. Stated: there exist `p, q` for which
they differ. The post's other remarks (failure of continuity and distributivity, the
multiplicative version) and its actual question about exponentiation are not stated here.
-/

namespace OMA.S_mo_336668

theorem main : ∃ p q : Ultrafilter ℕ+,
    p.bind (fun n => q.map (fun m => n + m)) ≠ q.bind (fun m => p.map (fun n => n + m)) := by
  sorry

end OMA.S_mo_336668
