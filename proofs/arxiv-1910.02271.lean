import OMAStatements.S_arxiv_1910_02271
import Mathlib

namespace OMA.S_arxiv_1910_02271

private lemma R_neg_x : ∀ (n : ℕ) (ν x : ℂ), R n ν (-x) = (-1) ^ n * R n ν x := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ν x
    match n with
    | 0 => simp [R]
    | 1 =>
      simp only [R, pow_one]
      ring
    | m + 2 =>
      simp only [R]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      rw [pow_succ, pow_succ]
      ring

private lemma R_shift_rec :
    ∀ (n : ℕ) (ν x : ℂ),
      R (n + 2) ν x = 2 * ν / x * R (n + 1) (ν + 1) x - R n (ν + 2) x := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ν x
    match n with
    | 0 =>
      simp only [R, Nat.cast_one]
      ring
    | 1 =>
      simp only [R, Nat.cast_ofNat, Nat.cast_one]
      ring
    | m + 2 =>
      have h1 := ih (m + 1) (by omega) ν x
      have h2 := ih m (by omega) ν x
      change 2 * (ν + ((m + 2 + 1 : ℕ) : ℂ)) / x * R (m + 3) ν x - R (m + 2) ν x =
        2 * ν / x * R (m + 3) (ν + 1) x - R (m + 2) (ν + 2) x
      rw [h1, h2]
      have hR3 : R (m + 3) (ν + 1) x =
          2 * ((ν + 1) + ((m + 2 : ℕ) : ℂ)) / x * R (m + 2) (ν + 1) x - R (m + 1) (ν + 1) x := rfl
      have hR2 : R (m + 2) (ν + 2) x =
          2 * ((ν + 2) + ((m + 1 : ℕ) : ℂ)) / x * R (m + 1) (ν + 2) x - R m (ν + 2) x := rfl
      rw [hR3, hR2]
      push_cast
      ring

private lemma R_reflect : ∀ (n : ℕ) (ν x : ℂ), (-1) ^ n * R n ν x = R n (1 - (n : ℂ) - ν) x := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ν x
    match n with
    | 0 => simp [R]
    | 1 =>
      simp only [R, pow_one, Nat.cast_one]
      ring
    | m + 2 =>
      rw [R_shift_rec m (1 - ((m + 2 : ℕ) : ℂ) - ν) x]
      have harg1 : (1 - ((m + 2 : ℕ) : ℂ) - ν) + 1 = 1 - ((m + 1 : ℕ) : ℂ) - ν := by
        push_cast; ring
      have harg2 : (1 - ((m + 2 : ℕ) : ℂ) - ν) + 2 = 1 - (m : ℂ) - ν := by
        push_cast; ring
      rw [harg1, harg2, ← ih (m + 1) (by omega) ν x, ← ih m (by omega) ν x]
      change (-1) ^ (m + 2) * (2 * (ν + ((m + 1 : ℕ) : ℂ)) / x * R (m + 1) ν x - R m ν x) =
        2 * (1 - ((m + 2 : ℕ) : ℂ) - ν) / x * ((-1) ^ (m + 1) * R (m + 1) ν x) -
          (-1) ^ m * R m ν x
      rw [pow_succ, pow_succ]
      push_cast
      ring

private lemma solution_aux : type_of% @OMA.S_arxiv_1910_02271.main := by
  intro n
  refine ⟨?_, ?_⟩
  · intro ν x _
    exact ⟨R_neg_x n ν x, R_reflect n ν x⟩
  · intro α _ z
    unfold Q
    rw [R_reflect n ((1 - (n : ℂ) - (n : ℂ) * z) / 2) (Complex.I * (α : ℂ) * (n : ℂ))]
    congr 1
    ring

end OMA.S_arxiv_1910_02271

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02271.main :=
  OMA.S_arxiv_1910_02271.solution_aux
