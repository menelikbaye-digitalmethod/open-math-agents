import Mathlib

namespace OMA.S_mo_18860

abbrev K := AlgebraicClosure (ZMod 2)
abbrev I (n : ℕ) := Fin (2 ^ n)
abbrev Exp (n : ℕ) := I n →₀ ℕ
abbrev Poly (n : ℕ) := MvPolynomial (I n) K

noncomputable def shift {n : ℕ} (a : I n) (d : Exp n) : Exp n :=
  d.equivMapDomain (Equiv.addLeft a)

def rotations (n : ℕ) : Setoid (Exp n) where
  r d e := ∃ a : I n, shift a d = e
  iseqv := {
    refl := fun d => ⟨0, by ext i; change d (-(0 : I n) + i) = d i; simp⟩
    symm := by
      rintro d _ ⟨a, rfl⟩
      exact ⟨-a, by ext i; change d (-a + (- -a + i)) = d i; simp⟩
    trans := by
      rintro d _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨b + a, by ext i; change d (-(b + a) + i) = d (-a + (-b + i)); congr 1; abel⟩ }

abbrev Necklace (n : ℕ) := Quotient (rotations n)
def necklace {n : ℕ} (d : Exp n) : Necklace n := Quotient.mk _ d

def invariant {n : ℕ} (p : Poly n) : Prop :=
  ∀ a : I n, MvPolynomial.rename (Equiv.addLeft a) p = p

def coordinates {n : ℕ} (p : Poly n) (c : Necklace n →₀ K) : Prop :=
  ∀ d, p.coeff d = c (necklace d)

theorem main : ∀ n : ℕ,
    (∀ p : Poly n, invariant p ↔ ∃! c, coordinates p c) ∧
    (∀ c : Necklace n →₀ K, ∃! p, coordinates p c) ∧
    (∀ (p q : Poly n) (b c : Necklace n →₀ K), coordinates p b → coordinates q c →
      ∀ d, (p * q).coeff d =
        ∑ t ∈ Finset.HasAntidiagonal.antidiagonal d, b (necklace t.1) * c (necklace t.2)) := by
  sorry

end OMA.S_mo_18860
