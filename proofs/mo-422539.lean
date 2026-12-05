import OMAStatements.S_mo_422539
import Mathlib

namespace D8Triangular
open MvPolynomial OMA.S_mo_422539

lemma generators (a : ℕ → ℂ) (n : ℕ) :
    bind₁ (triangular a) (triangular a n) = X n := by
  cases n with
  | zero => simp [triangular]
  | succ n =>
    simp [triangular]

lemma bounds (a : ℕ → ℂ) (n : ℕ) :
    (triangular a n).totalDegree ≤ n+1 ∧
    (∀ j ∈ (triangular a n).vars, j ≤ n) ∧
    IsWeightedHomogeneous (fun j : ℕ => j+1) (triangular a n) (n+1) := by
  classical
  cases n with
  | zero =>
    refine ⟨by simp [triangular], ?_, ?_⟩
    · intro j hj
      simpa [triangular] using hj
    · exact isWeightedHomogeneous_X ℂ (fun j : ℕ => j+1) 0
  | succ n =>
    change (C (a n) * X 0 ^ (n+2) - X (n+1)).totalDegree ≤ n+1+1 ∧ _
    have hp : ((X 0 : MvPolynomial ℕ ℂ) ^ (n+2)).totalDegree ≤ n+2 := by
      simpa using totalDegree_pow (X 0 : MvPolynomial ℕ ℂ) (n+2)
    have hm : (C (a n) * X 0 ^ (n+2)).totalDegree ≤ n+2 := by
      apply (totalDegree_mul _ _).trans
      simpa using hp
    refine ⟨(totalDegree_sub _ _).trans (max_le (by simpa using hm) (by simp)), ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_union.mp ((vars_sub_subset (p := C (a n) * X 0 ^ (n+2)) (q := X (n+1))) hj) with hj | hj
      · rcases Finset.mem_union.mp (vars_mul _ _ hj) with hj | hj
        · simpa using hj
        · have hzero : j=0 := by
            simpa using vars_pow (X 0 : MvPolynomial ℕ ℂ) (n+2) hj
          omega
      · have heq : j=n+1 := by simpa using hj
        omega
    · have hpow : IsWeightedHomogeneous (fun j : ℕ => j+1)
          ((X 0 : MvPolynomial ℕ ℂ)^(n+2)) (n+1+1) := by
        simpa using (isWeightedHomogeneous_X (R := ℂ) (fun j : ℕ => j+1) 0).pow (n+2)
      exact (hpow.C_mul (a n)).sub (isWeightedHomogeneous_X ℂ (fun j : ℕ => j+1) (n+1))

lemma nonidentity (a : ℕ → ℂ) (n : ℕ) : triangular a (n+1) ≠ X (n+1) := by
  classical
  intro h
  have he := congrArg (eval (fun j : ℕ => if j=n+1 then (1 : ℂ) else 0)) h
  have hn : (0 : ℕ) ≠ n+1 := by omega
  have hp : n+2 ≠ 0 := by omega
  simp [triangular, hn, zero_pow hp] at he
  norm_num at he

lemma full : ∀ a : ℕ → ℂ,
      (∀ n, bind₁ (triangular a) (triangular a n) = X n) ∧
      (∀ n, (triangular a n).totalDegree ≤ n+1 ∧
        (∀ j ∈ (triangular a n).vars, j ≤ n) ∧
        IsWeightedHomogeneous (fun j => j + 1) (triangular a n) (n + 1)) ∧
      (∀ n, triangular a (n+1) ≠ X (n+1)) ∧
      Function.Involutive (bind₁ (triangular a)) := by
  intro a
  refine ⟨generators a, bounds a, nonidentity a, ?_⟩
  intro p
  rw [bind₁_bind₁]
  have hf : (fun i => bind₁ (triangular a) (triangular a i)) = X :=
    funext (generators a)
  rw [hf, bind₁_X_left]
  rfl
end D8Triangular

theorem OMA.solution : type_of% @OMA.S_mo_422539.main := D8Triangular.full
