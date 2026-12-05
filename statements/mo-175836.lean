import Mathlib

/-! To reconstruct rationals in (0,1) given a common denominator bound K,
read enough base-q digits that q^m > 2K². For each rational, its prefix
determines a unique fraction of denominator at most K in the prefix
interval. It occurs among the continued-fraction convergents of the left
endpoint. Taking the least common multiple of these recovered denominators
gives the smallest common denominator, still at most K.

Source: https://mathoverflow.net/questions/175836
-/

namespace OMA.S_mo_175836

theorem main :
    ∀ (n q K m : ℕ) (x : Fin n → ℚ),
      2 ≤ q → 2 * K^2 < q^m → (∀ i, 0 < x i ∧ x i < 1) →
      (∃ N, 0 < N ∧ N ≤ K ∧ ∀ i, (x i).den ∣ N) →
      ∀ a : Fin n → ℤ, (∀ i, a i = ⌊(q : ℚ)^m * x i⌋) →
      let b := fun i => (a i : ℚ) / (q : ℚ)^m
      (∀ i, (∃ j, ((b i : ℚ) : ℝ).convergent j = x i) ∧
        (∀ r : ℚ, r.den ≤ K → b i ≤ r → r < b i + 1 / (q : ℚ)^m → r = x i)) ∧
      let N := Finset.univ.lcm (fun i => (x i).den)
      0 < N ∧ N ≤ K ∧ (∀ i, (x i).den ∣ N) ∧
        ∀ M : ℕ, (∀ i, (x i).den ∣ M) → N ∣ M := by sorry

end OMA.S_mo_175836
