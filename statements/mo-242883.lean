import Mathlib
/-! # How are Polynomials of Toric ideals Studied with Exponents as ST-cuts?
https://mathoverflow.net/questions/242883
The proposed binomial ideal membership in the independent vertex model,
with perfect terminals and two-terminal connectivity as structure function.
Cut exponents are incidence vectors of terminal-preserving cuts. -/
namespace OMA.S_mo_242883
abbrev R (n : ℕ) := MvPolynomial (Fin n) ℚ
def survive {n : ℕ} (U : Finset (Fin n)) : Finset (Option (Fin n)) :=
  insert none (U.image some)
def available {n : ℕ} (U : Finset (Fin n)) (v : Option (Fin n) ⊕ Unit) : Prop :=
  v = Sum.inr () ∨ ∃ w ∈ survive U, v = Sum.inl w
def connected {n : ℕ} (A : (Option (Fin n) ⊕ Unit) → (Option (Fin n) ⊕ Unit) → Prop)
    (U : Finset (Fin n)) : Prop :=
  Relation.ReflTransGen (fun a b => A a b ∧ available U a ∧ available U b)
    (Sum.inl none) (Sum.inr ())
noncomputable def expectation {n : ℕ}
    (A : (Option (Fin n) ⊕ Unit) → (Option (Fin n) ⊕ Unit) → Prop)
    (i : Fin n) : R n := by
  classical
  exact ∑ U ∈ ((Finset.univ.erase i).powerset).filter (connected A),
    (∏ v ∈ U, MvPolynomial.X v) *
    ∏ v ∈ (Finset.univ.erase i) \ U, (1 - MvPolynomial.X v)
noncomputable def cutMonomial {n : ℕ} (C : Finset (Fin n)) : R n :=
  ∏ v ∈ C, MvPolynomial.X v
noncomputable def cutIdeal {n : ℕ}
    (A : (Option (Fin n) ⊕ Unit) → (Option (Fin n) ⊕ Unit) → Prop) : Ideal (R n) :=
  Ideal.span {q | ∃ H S : Finset (Fin n),
    ¬ connected A (Finset.univ \ H) ∧ ¬ connected A (Finset.univ \ S) ∧
    q = cutMonomial H - cutMonomial S}
theorem main : ∀ (n : ℕ)
    (A : (Option (Fin n) ⊕ Unit) → (Option (Fin n) ⊕ Unit) → Prop)
    (i j : Fin n), expectation A j - expectation A i ∈ cutIdeal A := by sorry
end OMA.S_mo_242883
