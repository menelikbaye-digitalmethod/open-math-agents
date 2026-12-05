import OMAReductions.R_oeis_a087792_R1

namespace OMA.R_oeis_a087792_R1_H3_R1

open OMA.S_oeis_a087792

def H1 : Prop := ∃ C : ℕ, ∀ N : ℕ,
  8 * Nat.count (fun k => (⌈S^[k] 1⌉ : ℤ) % 3 = 1) N ≤
    8 * Nat.count (fun k => (⌈S^[k] 1⌉ : ℤ) % 3 = 0) N + N + C

def H2 : Prop := ∃ C : ℕ, ∀ N : ℕ,
  8 * Nat.count (fun k => (⌈S^[k] 1⌉ : ℤ) % 3 = 2) N ≤
    8 * Nat.count (fun k => (⌈S^[k] 1⌉ : ℤ) % 3 = 0) N + N + C

lemma integer_step (k : ℕ) : P (k + 1) ↔ (⌈S^[k] 1⌉ : ℤ) % 3 = 0 := by
  unfold P
  rw [Function.iterate_succ_apply']
  unfold S
  have heq (z : ℤ) : (4 / 3 : ℚ) * z = ((4 * z : ℤ) : ℚ) / (3 : ℤ) := by
    push_cast
    ring
  rw [heq, Rat.den_div_intCast_eq_one_iff _ _ (by norm_num)]
  omega

lemma residue_partition (N : ℕ) :
    Nat.count (fun k => (⌈S^[k] 1⌉ : ℤ) % 3 = 0) N +
      Nat.count (fun k => (⌈S^[k] 1⌉ : ℤ) % 3 = 1) N +
      Nat.count (fun k => (⌈S^[k] 1⌉ : ℤ) % 3 = 2) N = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.count_succ, Nat.count_succ, Nat.count_succ]
    have h0 := Int.emod_nonneg (⌈S^[N] 1⌉ : ℤ) (by norm_num : (3 : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos (⌈S^[N] 1⌉ : ℤ) (by norm_num : (0 : ℤ) < 3)
    split_ifs <;> omega

lemma shifted_count (N : ℕ) :
    Nat.count P (N + 1) =
      Nat.count (fun k => (⌈S^[k] 1⌉ : ℤ) % 3 = 0) N + 1 := by
  induction N with
  | zero => norm_num [P, Nat.count_succ]
  | succ N ih =>
    rw [Nat.count_succ P (N + 1),
      Nat.count_succ (fun k => (⌈S^[k] 1⌉ : ℤ) % 3 = 0) N, ih]
    simp only [integer_step]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a087792_R1.H3 := by
  rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
  refine ⟨C₁ + C₂ + 1, ?_⟩
  intro n
  have h₁' := h₁ (4 * n + (C₁ + C₂ + 1))
  have h₂' := h₂ (4 * n + (C₁ + C₂ + 1))
  have hp := residue_partition (4 * n + (C₁ + C₂ + 1))
  have hc := shifted_count (4 * n + (C₁ + C₂ + 1))
  have hlt : n < Nat.count P (4 * n + (C₁ + C₂ + 1) + 1) := by omega
  have hn := Nat.nth_lt_of_lt_count hlt
  change Nat.nth P n ≤ 4 * n + (C₁ + C₂ + 1)
  omega

end OMA.R_oeis_a087792_R1_H3_R1
