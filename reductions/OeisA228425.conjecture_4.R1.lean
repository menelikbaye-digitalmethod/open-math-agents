import FormalConjectures.OEIS.«228425»

/-! Reduction of the `k = 5` mixed polygonal-number conjecture into its two independent
residue-class regimes modulo `6`. -/

namespace OMA.R_OeisA228425_conjecture_4_R1

/-- The case `m ≡ 0 (mod 6)`. -/
def H1 : Prop :=
  ∀ m : ℕ, 5 < m → m ≡ 0 [MOD 6] →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber 5 x + Nat.polygonalNumber m y)

/-- The case `m ≡ 4 (mod 6)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 5 < m → m ≡ 4 [MOD 6] →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber 5 x + Nat.polygonalNumber m y)

theorem main : H1 → H2 → type_of% @OeisA228425.conjecture_4 := by
  intro h0 h4 m hm hmod
  rcases hmod with h | h
  · exact h0 m hm h
  · exact h4 m hm h

end OMA.R_OeisA228425_conjecture_4_R1
