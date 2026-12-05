import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Data.ZMod.Defs

/-!
# Closed subgroup of `GL₂(ℤ_ℓ)` whose reduction contains `SL₂(𝔽_ℓ)`

Source: https://mathoverflow.net/questions/255902
Credit: @yhay81

The question is about Lemma 1 of Swinnerton-Dyer's paper on `ℓ`-adic representations
(stated there for `ℓ > 3`). In the comments, after another comment notes that
`SL₂(ℤ/ℓ^(n-1)ℤ)` is perfect at least for `ℓ ≥ 5`, Uri Bader writes: "In fact, it is perfect
for every `ℓ ≠ 2`. You can see this by induction". That claim is stated here as written:
for every prime `ℓ ≠ 2` and every `k ≥ 1` (the exponent `n - 1` with `n > 1`), the group
`SL₂(ℤ/ℓ^k ℤ)` equals its commutator subgroup.

The claim is false for `ℓ = 3`: already `SL₂(𝔽₃)` (`k = 1`) is not perfect.

Not stated here: Swinnerton-Dyer's lemma and the question itself, which concern `ℓ > 3` and
are not affected.
-/

namespace OMA.S_mo_255902

/-- Uri Bader's claim: `SL₂(ℤ/ℓ^k ℤ)` is perfect for every prime `ℓ ≠ 2` and every `k ≥ 1`. -/
theorem main :
    ∀ l k : ℕ, l.Prime → l ≠ 2 → 1 ≤ k →
      commutator (Matrix.SpecialLinearGroup (Fin 2) (ZMod (l ^ k))) = ⊤ := by
  sorry

end OMA.S_mo_255902
