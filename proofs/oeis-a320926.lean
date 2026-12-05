import OMAStatements.S_oeis_a320926
import Mathlib

-- Both words satisfy S = 0 π(S). With F(n) = ⌊n α + ρ⌋ the image of the prefix of length n of the Sturmian word
-- has length G(n) = 1 + 3n - 2F(n), and F(G(n) + r) = n - F(n) for r = 0, 1, 2 (r = 0 is all that is needed
-- when the n-th letter is 1), because 1 - 3α = α (1 - 2α).

namespace OMA.A320926

open OMA.S_oeis_a320926

noncomputable def α : ℝ := 1 - 1 / Real.sqrt 2
noncomputable def ρ : ℝ := 3 / 2 - Real.sqrt 2

noncomputable def F (n : ℕ) : ℤ := ⌊(n : ℝ) * α + ρ⌋

lemma s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
lemma s_lo : (1.414 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
lemma s_hi : Real.sqrt 2 < 1.415 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

lemma α_eq : α = 1 - Real.sqrt 2 / 2 := by
  have h : Real.sqrt 2 ≠ 0 := by have := s_lo; positivity
  unfold α
  field_simp
  nlinarith [s2]

lemma F_le (n : ℕ) : (F n : ℝ) ≤ n * α + ρ := Int.floor_le _
lemma lt_F (n : ℕ) : (n : ℝ) * α + ρ < F n + 1 := Int.lt_floor_add_one _

lemma F_zero : F 0 = 0 := by
  unfold F ρ
  rw [Int.floor_eq_iff]
  have := s_lo; have := s_hi
  push_cast
  constructor <;> linarith

lemma F_bounds (n : ℕ) : 0 ≤ F n ∧ F n ≤ n := by
  have h1 := s_lo; have h2 := s_hi
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · apply Int.floor_nonneg.2
    rw [α_eq, ρ]
    nlinarith
  · have h := F_le n
    rw [α_eq, ρ] at h
    have : (F n : ℝ) < (n : ℝ) + 1 := by nlinarith
    have : F n < (n : ℤ) + 1 := by exact_mod_cast this
    omega

/-- strictness, from irrationality of `√2` -/
lemma F_ne (n : ℕ) : (F n : ℝ) ≠ n * α + ρ := by
  intro h
  rw [α_eq, ρ] at h
  have hirr := irrational_sqrt_two
  apply hirr
  refine ⟨((n : ℚ) + 3 / 2 - F n) / ((n : ℚ) / 2 + 1), ?_⟩
  push_cast
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_eq_iff (by positivity)]
  linarith

noncomputable def G (n : ℕ) : ℕ := (1 + 3 * (n : ℤ) - 2 * F n).toNat

lemma G_eq (n : ℕ) : (G n : ℤ) = 1 + 3 * n - 2 * F n := by
  have := F_bounds n
  exact Int.toNat_of_nonneg (by omega)

lemma F_G (n r : ℕ) (hr : r ≤ 2) : F (G n + r) = n - F n := by
  have hG : (G n : ℝ) = 1 + 3 * n - 2 * F n := by exact_mod_cast G_eq n
  have h1 := F_le n
  have h2 := lt_F n
  have h3 : (F n : ℝ) < n * α + ρ := lt_of_le_of_ne h1 (F_ne n)
  have hs := s2; have hl := s_lo; have hu := s_hi
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast hr
  unfold F at *
  rw [Int.floor_eq_iff]
  push_cast
  rw [hG]
  set f : ℝ := ((⌊(n : ℝ) * α + ρ⌋ : ℤ) : ℝ) with hf
  rw [α_eq, ρ] at *
  constructor
  · nlinarith [mul_pos (show (0 : ℝ) < Real.sqrt 2 - 1 by linarith) (sub_pos.2 h2),
      mul_nonneg hr0 (show (0 : ℝ) ≤ 1 - Real.sqrt 2 / 2 by linarith)]
  · nlinarith [mul_pos (show (0 : ℝ) < Real.sqrt 2 - 1 by linarith) (sub_pos.2 h3),
      mul_nonneg (sub_nonneg.2 hr2) (show (0 : ℝ) ≤ 1 - Real.sqrt 2 / 2 by linarith)]

noncomputable def t (i : ℕ) : ℕ := (F (i + 1) - F i).toNat

lemma t_cases (i : ℕ) : F (i + 1) = F i ∨ F (i + 1) = F i + 1 := by
  have h1 := F_le i; have h2 := lt_F i
  have h3 := F_le (i + 1); have h4 := lt_F (i + 1)
  have hl := s_lo; have hu := s_hi
  rw [α_eq] at *
  push_cast at *
  have a1 : (F i : ℝ) < F (i + 1) + 1 := by linarith
  have a2 : (F (i + 1) : ℝ) < F i + 2 := by linarith
  have b1 : F i < F (i + 1) + 1 := by exact_mod_cast a1
  have b2 : F (i + 1) < F i + 2 := by exact_mod_cast a2
  omega

noncomputable def T (n : ℕ) : List ℕ := (List.range n).map t

lemma T_succ (n : ℕ) : T (n + 1) = T n ++ [t n] := by
  simp [T, List.range_succ]

lemma morph_append (u v : List ℕ) : pellMorph (u ++ v) = pellMorph u ++ pellMorph v := by
  simp [pellMorph]

lemma T_image (n : ℕ) : [0] ++ pellMorph (T n) = T (G n) := by
  induction n with
  | zero =>
    have hG : G 0 = 0 + 1 := by simp [G, F_zero]
    have h := F_G 0 0 (by norm_num)
    rw [hG] at h
    rw [hG, T_succ]
    simp only [F_zero] at h
    simp [T, t, pellMorph, F_zero, h]
  | succ n ih =>
    rw [T_succ, morph_append, ← List.append_assoc, ih]
    have g0 := F_G n 0 (by norm_num)
    have g1 := F_G n 1 (by norm_num)
    have g2 := F_G n 2 (by norm_num)
    have g3 := F_G (n + 1) 0 (by norm_num)
    have e := G_eq n
    have e' := G_eq (n + 1)
    simp only [Nat.add_zero] at g0 g3
    rcases t_cases n with h | h
    · have hG : G (n + 1) = G n + 1 + 1 + 1 := by push_cast at e'; omega
      rw [hG] at g3 ⊢
      rw [T_succ, T_succ, T_succ]
      have ht : t n = 0 := by simp [t, h]
      have t0 : t (G n) = 0 := by simp [t, g0, g1]
      have t1 : t (G n + 1) = 0 := by simp [t, g1, g2]
      have t2 : t (G n + 1 + 1) = 1 := by
        unfold t
        rw [g3, show G n + 1 + 1 = G n + 2 by omega, g2, h]
        push_cast
        simp
      rw [ht, t0, t1, t2]
      simp [pellMorph]
    · have hG : G (n + 1) = G n + 1 := by push_cast at e'; omega
      rw [hG, T_succ]
      have ht : t n = 1 := by simp [t, h]
      have t0 : t (G n) = 0 := by simp [t, g0, g1]
      rw [ht, t0]
      simp [pellMorph]

lemma concat_succ (k : ℕ) : prefixConcat (k + 1) = [0] ++ pellMorph (prefixConcat k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show prefixConcat (k + 1 + 1) = prefixConcat (k + 1) ++ segment (k + 1 + 1) from rfl]
    conv_lhs => rw [ih]
    rw [show prefixConcat (k + 1) = prefixConcat k ++ segment (k + 1) from rfl, morph_append,
      List.append_assoc]
    rfl

lemma concat_eq (k : ℕ) : ∃ N, k + 1 ≤ N ∧ prefixConcat k = T N := by
  induction k with
  | zero =>
    refine ⟨G 0, ?_, ?_⟩
    · have := G_eq 0; rw [F_zero] at this; push_cast at this; omega
    · rw [← T_image]; rfl
  | succ k ih =>
    obtain ⟨N, h1, h2⟩ := ih
    refine ⟨G N, ?_, ?_⟩
    · have := G_eq N; have := F_bounds N; omega
    · rw [concat_succ, h2, T_image]

end OMA.A320926

open OMA.A320926 in
theorem OMA.solution : type_of% @OMA.S_oeis_a320926.main := by
  intro n hn
  obtain ⟨N, h1, h2⟩ := concat_eq n
  unfold OMA.S_oeis_a320926.a OMA.S_oeis_a320926.sturmian
  rw [if_neg (by omega), h2]
  have hg : (T N).getD (n - 1) 0 = t (n - 1) := by
    unfold T
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  rw [hg]
  have hf : F (n - 1 + 1) - F (n - 1) = ((t (n - 1) : ℕ) : ℤ) := by
    unfold t
    rw [Int.toNat_of_nonneg]
    rcases t_cases (n - 1) with h | h <;> omega
  rw [← hf]
  rfl
