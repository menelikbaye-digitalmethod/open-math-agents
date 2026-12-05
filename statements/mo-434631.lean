import Mathlib

/-!
# An explicit embedding of real projective space in dimension 2n + 1

Source: https://mathoverflow.net/questions/434631

The question asks for explicit continuous coordinates that recover a vector in
real (n + 1)-space up to sign, with an affine number of coordinates in n.
The coefficients of the square of the polynomial with the vector as its
coefficient list give such coordinates. Restricting to the unit sphere and
identifying antipodal points gives a topological embedding of real projective space.
-/

namespace OMA.S_mo_434631

open Polynomial

noncomputable def encode (n : ℕ) (v : Fin (n + 1) → ℝ) : Fin (2 * n + 1) → ℝ :=
  fun k => ((ofFn (n + 1) v) ^ 2).coeff k.val

def unitSphere (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {v | ∑ i, (v i)^2 = 1}

def antipodal (n : ℕ) : Setoid (unitSphere n) where
  r v w := v.val = w.val ∨ v.val = -w.val
  iseqv := by
    constructor
    · intro v
      exact Or.inl rfl
    · intro v w h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by simpa using (congrArg Neg.neg h).symm)
    · intro v w z h₁ h₂
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact Or.inl (h₁.trans h₂)
      · exact Or.inr (h₁.trans h₂)
      · exact Or.inr (h₁.trans (congrArg Neg.neg h₂))
      · exact Or.inl (by simpa using h₁.trans (congrArg Neg.neg h₂))

abbrev RealProjective (n : ℕ) := Quotient (antipodal n)

theorem main : ∀ n : ℕ,
    Continuous (encode n) ∧
      (∀ v w, encode n v = encode n w ↔ v = w ∨ v = -w) ∧
      ∃ f : RealProjective n → (Fin (2 * n + 1) → ℝ),
        Topology.IsEmbedding f ∧
        ∀ v : unitSphere n, f (@Quotient.mk' _ (antipodal n) v) = encode n v.val := by
  sorry

end OMA.S_mo_434631
