import FormalConjectures.OEIS.«228425»

/-! Reduction of Zhi-Wei Sun's mixed polygonal-number conjecture into the three independent
fixed-`k` families.  The triangular (`k = 3`), square (`k = 4`), and hexagonal (`k = 6`)
inputs can be attacked separately. -/

namespace OMA.R_OeisA228425_conjecture_3_R1

/-- The triangular case `k = 3`. -/
def H1 : Prop :=
  ∀ m : ℕ, 3 < m → ¬ m ≡ 3 [MOD 2] →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber 3 x + Nat.polygonalNumber m y)

/-- The square case `k = 4`. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 < m → ¬ m ≡ 4 [MOD 2] →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber 4 x + Nat.polygonalNumber m y)

/-- The hexagonal case `k = 6`. -/
def H3 : Prop :=
  ∀ m : ℕ, 6 < m → ¬ m ≡ 6 [MOD 2] →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber 6 x + Nat.polygonalNumber m y)

theorem main : H1 → H2 → H3 → type_of% @OeisA228425.conjecture_3 := by
  intro h3 h4 h6 k m hk hm hmod
  rcases hk with rfl | rfl | rfl
  · exact h3 m hm hmod
  · exact h4 m hm hmod
  · exact h6 m hm hmod

end OMA.R_OeisA228425_conjecture_3_R1
