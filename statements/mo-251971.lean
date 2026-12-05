import Mathlib

/-! Source: https://mathoverflow.net/questions/251971 -/

namespace OMA.S_mo_251971

open MvPolynomial

def IsLatin {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧ (∀ j, Function.Bijective (fun i => L i j))

noncomputable def tableDet {n : ℕ} (L : Fin n → Fin n → Fin n) :
    MvPolynomial (Fin n) ℂ :=
  Matrix.det (fun i j => X (L i j) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ))

def FrobeniusPattern {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ r : ℕ, ∃ P : Fin r → MvPolynomial (Fin n) ℂ,
    (∀ i, Irreducible (P i)) ∧ Pairwise (fun i j => ¬ Associated (P i) (P j)) ∧
    p = ∏ i, (P i) ^ (P i).totalDegree

theorem main : ∀ (n : ℕ) (L : Fin n → Fin n → Fin n), IsLatin L →
    FrobeniusPattern (tableDet L) →
    ∃ (σ : Equiv.Perm (Fin n)) (G : Group (Fin n)),
      ∀ i j, L (σ i) j = @Mul.mul _ G.toMul i j := by sorry

end OMA.S_mo_251971
