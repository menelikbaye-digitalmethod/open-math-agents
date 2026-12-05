import Mathlib

namespace OMA.S_mo_119765

abbrev N (n : ℕ) := Fin n
abbrev T := Fin 3

noncomputable def stacked {n : ℕ}
    (A : Matrix (N n) (N n × T) ℂ) (B : Matrix (N n) (T × N n) ℂ) :
    Matrix ((N n × N n) ⊕ (N n × N n)) ((N n × T) × N n) ℂ :=
  Matrix.of fun r p => match r with
    | .inl ij => Matrix.kronecker A (1 : Matrix (N n) (N n) ℂ) ij p
    | .inr ij => Matrix.kronecker (1 : Matrix (N n) (N n) ℂ) B ij (p.1.1, p.1.2, p.2)

noncomputable def leftPencil {n : ℕ} (A : Matrix (N n) (N n × T) ℂ) (b : T → ℂ) :
    Matrix (N n) (N n) ℂ := Matrix.of fun r i => ∑ t, A r (i,t) * b t

noncomputable def rightPencil {n : ℕ} (B : Matrix (N n) (T × N n) ℂ) (b : T → ℂ) :
    Matrix (N n) (N n) ℂ := Matrix.of fun r j => ∑ t, B r (t,j) * b t

def pureVec {n : ℕ} (a : N n → ℂ) (b : T → ℂ) (c : N n → ℂ) :
    (N n × T) × N n → ℂ := fun p => a p.1.1 * b p.1.2 * c p.2

theorem main : ∀ (n : ℕ) (A : Matrix (N n) (N n × T) ℂ) (B : Matrix (N n) (T × N n) ℂ),
    (∀ v, (stacked A B).mulVec v = 0 ↔
      (∀ j, A.mulVec (fun p => v (p,j)) = 0) ∧
      (∀ i, B.mulVec (fun p => v ((i,p.1),p.2)) = 0)) ∧
    (∀ b : T → ℂ, b ≠ 0 →
      ((∃ a c : N n → ℂ, a ≠ 0 ∧ c ≠ 0 ∧ (stacked A B).mulVec (pureVec a b c) = 0) ↔
        (leftPencil A b).det = 0 ∧ (rightPencil B b).det = 0)) := by
  sorry

end OMA.S_mo_119765
