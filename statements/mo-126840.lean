import Mathlib

/-!
# Height of contracted prime ideals in power series rings

Source: https://mathoverflow.net/questions/126840

Let `K` be a field of characteristic zero, `Rₙ = K[[X₁, ..., Xₙ]]`, `P ⊂ Rₙ`
a prime ideal, and `Q = P ∩ Rₙ₋₁`. The question asks whether
`height(Q) ≥ height(P) - 1`.

Conventions taken here:
* `Rₙ` is `MvPowerSeries (Fin n) K`, and the inclusion `Rₙ → Rₙ₊₁` is
  `MvPowerSeries.rename (R := K) Fin.castSucc`.
* `Q = P ∩ Rₙ` is `P.comap (MvPowerSeries.rename Fin.castSucc).toRingHom`.
* `height(Q) ≥ height(P) - 1` is stated in `ℕ∞` as `P.height ≤ Q.height + 1`.
-/

namespace OMA.S_mo_126840

/-- Claim: for every field `K` of characteristic zero, every `n : ℕ`, and every
prime ideal `P` of `K[[X₀, ..., Xₙ]]`, the contraction `Q` of `P` to
`K[[X₀, ..., Xₙ₋₁]]` satisfies `P.height ≤ Q.height + 1`. -/
theorem main :
    ∀ (K : Type) [Field K] [CharZero K] (n : ℕ)
      (P : Ideal (MvPowerSeries (Fin (n + 1)) K)),
      P.IsPrime →
      P.height ≤
        (P.comap (MvPowerSeries.rename (R := K) Fin.castSucc).toRingHom).height + 1 := by
  sorry

end OMA.S_mo_126840
