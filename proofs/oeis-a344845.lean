import OMAStatements.S_oeis_a344845
import Mathlib

namespace ZetaAux
open OMA.S_oeis_a344845

lemma key (A B C : ℤ × ℤ) (h : NonObtuse A B C) :
    3 * (shortest A B C) ^ 2 ≤ 4 * ((twiceArea A B C : ℕ) : ℤ) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold twiceArea
  rw [Int.natAbs_sq]
  unfold shortest
  unfold dotAt at h1 h2 h3
  unfold sqd
  obtain ⟨a1, a2⟩ := A
  obtain ⟨b1, b2⟩ := B
  obtain ⟨c1, c2⟩ := C
  simp only at h1 h2 h3 ⊢
  set u1 := b1 - a1
  set u2 := b2 - a2
  set v1 := c1 - a1
  set v2 := c2 - a2
  have ep : (a1 - b1) ^ 2 + (a2 - b2) ^ 2 = u1 ^ 2 + u2 ^ 2 := by ring
  have eq' : (c1 - a1) ^ 2 + (c2 - a2) ^ 2 = v1 ^ 2 + v2 ^ 2 := by ring
  have er : (b1 - c1) ^ 2 + (b2 - c2) ^ 2 = (u1 ^ 2 + u2 ^ 2) + (v1 ^ 2 + v2 ^ 2) - 2 * (u1 * v1 + u2 * v2) := by ring
  have e2 : (c1 - b1) * (a1 - b1) + (c2 - b2) * (a2 - b2) = (u1 ^ 2 + u2 ^ 2) - (u1 * v1 + u2 * v2) := by ring
  have e3 : (a1 - c1) * (b1 - c1) + (a2 - c2) * (b2 - c2) = (v1 ^ 2 + v2 ^ 2) - (u1 * v1 + u2 * v2) := by ring
  have eD : (u1 * v2 - u2 * v1) ^ 2 = (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) - (u1 * v1 + u2 * v2) ^ 2 := by ring
  rw [ep, eq', er]
  rw [e2] at h2
  rw [e3] at h3
  rw [eD]
  set p := u1 ^ 2 + u2 ^ 2
  set q := v1 ^ 2 + v2 ^ 2
  set d := u1 * v1 + u2 * v2
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by positivity
  set mm := min (min p (p + q - 2 * d)) q with hmm
  have hm1 : mm ≤ p := le_trans (min_le_left _ _) (min_le_left _ _)
  have hm2 : mm ≤ p + q - 2 * d := le_trans (min_le_left _ _) (min_le_right _ _)
  have hm3 : mm ≤ q := min_le_right _ _
  have hm0 : 0 ≤ mm := by
    rcases min_choice (min p (p + q - 2 * d)) q with h | h <;> rw [hmm, h]
    · rcases min_choice p (p + q - 2 * d) with h' | h' <;> rw [h'] <;> linarith
    · exact hq0
  nlinarith [mul_nonneg hm0 (by linarith : (0:ℤ) ≤ (p - mm) + (q - mm) + (p + q - 2 * d - mm)),
    mul_nonneg (by linarith : (0:ℤ) ≤ p - mm) (by linarith : (0:ℤ) ≤ q - d),
    mul_nonneg (by linarith : (0:ℤ) ≤ q - mm) (by linarith : (0:ℤ) ≤ p - d),
    mul_nonneg (by linarith : (0:ℤ) ≤ p + q - 2 * d - mm) h1]

lemma ne_three (t k : ℕ) (hk : 0 < k) : 4 * t ^ 2 ≠ 3 * k ^ 2 := by
  intro h
  have ht : t ≠ 0 := by
    rintro rfl
    simp at h
    omega
  have hv := congrArg (padicValNat 3) h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [padicValNat.mul (by norm_num) (by positivity), padicValNat.mul (by norm_num) (by positivity),
    padicValNat.pow t 2, padicValNat.pow k 2, padicValNat.self (by norm_num),
    padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 4)] at hv
  omega

lemma inf_set : {k | IsSumTwoSq k}.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => k ^ 2)
  · intro x y hxy
    exact Nat.pow_left_injective (by norm_num) hxy
  · intro k
    exact ⟨k, 0, by simp⟩

end ZetaAux

open OMA.S_oeis_a344845 in
theorem OMA.solution : type_of% @OMA.S_oeis_a344845.main := by
  intro n hn
  have hinf := ZetaAux.inf_set
  have hpos : 0 < m n :=
    lt_of_le_of_lt (Nat.zero_le _) (Nat.nth_strictMono hinf (show 0 < n by omega))
  obtain ⟨x, y, hxy⟩ : IsSumTwoSq (m n) := Nat.nth_mem_of_infinite hinf n
  have hne : {t : ℕ | ∃ A B C : ℤ × ℤ, NonObtuse A B C ∧ shortest A B C = (m n : ℤ) ∧
      t = twiceArea A B C}.Nonempty := by
    refine ⟨_, (0, 0), ((x : ℤ), (y : ℤ)), (-(y : ℤ), (x : ℤ)), ?_, ?_, rfl⟩
    · refine ⟨?_, ?_, ?_⟩ <;> simp only [dotAt] <;> nlinarith [sq_nonneg (x : ℤ), sq_nonneg (y : ℤ)]
    · have hm : ((m n : ℕ) : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by rw [← hxy]; push_cast; ring
      have e1 : sqd (0, 0) ((x : ℤ), (y : ℤ)) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by simp only [sqd]; ring
      have e2 : sqd ((x : ℤ), (y : ℤ)) (-(y : ℤ), (x : ℤ)) = 2 * ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) := by
        simp only [sqd]; ring
      have e3 : sqd (-(y : ℤ), (x : ℤ)) (0, 0) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by simp only [sqd]; ring
      rw [hm]
      unfold shortest
      rw [e1, e2, e3, min_eq_left (min_le_left _ _)]
      exact min_eq_left (by nlinarith [sq_nonneg (x : ℤ), sq_nonneg (y : ℤ)])
  obtain ⟨A, B, C, hob, hsh, ht⟩ := Nat.sInf_mem hne
  have hk := ZetaAux.key A B C hob
  rw [hsh, ← ht] at hk
  have hk' : 3 * (m n) ^ 2 ≤ 4 * (a n) ^ 2 := by exact_mod_cast hk
  have hlt : 3 * (m n) ^ 2 < 4 * (a n) ^ 2 :=
    lt_of_le_of_ne hk' (fun h => ZetaAux.ne_three (a n) (m n) hpos h.symm)
  have hltR : (3 : ℝ) * (m n : ℝ) ^ 2 < 4 * (a n : ℝ) ^ 2 := by exact_mod_cast hlt
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith
