import Mathlib

namespace OMA.S_arxiv_2108_03664

noncomputable def completeQuotientStep (x : ℝ) : ℝ :=
  (x - (Int.floor x : ℝ))⁻¹

noncomputable def continuedDigit (x : ℝ) (n : ℕ) : ℕ :=
  (Int.floor ((completeQuotientStep^[n + 1]) x)).toNat

noncomputable def positionalDigit (b : ℕ) (x : ℝ) (n : ℕ) : ℕ :=
  (Int.floor (x * (b : ℝ) ^ (n + 1)) -
    (b : ℤ) * Int.floor (x * (b : ℝ) ^ n)).toNat

noncomputable def concatenatedPrefix (b : ℕ) (x : ℝ) (n : ℕ) : List ℕ :=
  (List.ofFn fun i : Fin n => continuedDigit x i.val).flatMap
    (fun a => (Nat.digits b a).reverse)

def IsTrott (b : ℕ) (x : ℝ) : Prop :=
  2 ≤ b ∧ 0 < x ∧ x < 1 ∧ Irrational x ∧
    ∀ n : ℕ, let digits := concatenatedPrefix b x n
      digits = List.ofFn (fun j : Fin digits.length => positionalDigit b x j.val)

/-- The two-base disjointness conjecture for Trott numbers. -/
theorem main :
    ∀ (b c : ℕ) (x : ℝ), b ≠ c → IsTrott b x → IsTrott c x → False := by
  sorry

end OMA.S_arxiv_2108_03664
