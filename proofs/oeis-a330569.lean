import OMAStatements.S_oeis_a330569
import Mathlib

open OMA.S_oeis_a330569

namespace OMA

theorem g_zz (x : ZMod 2) : x + x = 0 := by revert x; decide

theorem g_00 : gasket 0 0 = (1, 1) := by
  rw [gasket.eq_def]; simp

theorem g_v_even (a j : ℕ) : (gasket (2 * a) j).1 = (gasket a (j / 2)).1 := by
  by_cases h : 2 * a + j = 0
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ j = 0 := by omega
    rfl
  · have e1 : 2 * a / 2 = a := by omega
    have e2 : 2 * a % 2 = 0 := by omega
    rw [gasket.eq_def (2 * a) j, if_neg h]
    simp [e1, e2]

theorem g_v_odd (a j : ℕ) : (gasket (2 * a + 1) j).1 =
    (if 2 ≤ j then (gasket (2 * a + 1) (j - 2)).1 else 0) + (gasket a (j / 2)).2 := by
  have h : ¬ (2 * a + 1 + j = 0) := by omega
  have e1 : (2 * a + 1) / 2 = a := by omega
  have e2 : (2 * a + 1) % 2 = 1 := by omega
  rw [gasket.eq_def (2 * a + 1) j, if_neg h]
  simp [e1, e2]

theorem g_h_even (i b : ℕ) : (gasket i (2 * b)).2 = (gasket (i / 2) b).2 := by
  by_cases h : i + 2 * b = 0
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ b = 0 := by omega
    rfl
  · have e1 : 2 * b / 2 = b := by omega
    have e2 : 2 * b % 2 = 0 := by omega
    rw [gasket.eq_def i (2 * b), if_neg h]
    simp [e1, e2]

theorem g_h_odd (i b : ℕ) : (gasket i (2 * b + 1)).2 =
    (if 0 < i then (gasket (i - 1) (2 * b + 1)).2 else 0) + (gasket i (2 * b + 1)).1 := by
  have h : ¬ (i + (2 * b + 1) = 0) := by omega
  have e2 : (2 * b + 1) % 2 = 1 := by omega
  rw [gasket.eq_def i (2 * b + 1), if_neg h]
  simp [e2]

theorem g_h_row0 (i : ℕ) : (gasket i 0).2 = 1 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [g_00]
    · have h1 := g_h_even i 0
      rw [mul_zero] at h1
      rw [h1]; exact ih _ (by omega)

theorem g_v_row0 (i : ℕ) : (gasket i 0).1 = 1 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.even_or_odd' i with ⟨a, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · rw [mul_zero, g_00]
      · rw [g_v_even]; simpa using ih a (by omega)
    · rw [g_v_odd]; simp [g_h_row0]

theorem g_v_row1 (i : ℕ) : (gasket i 1).1 = 1 := by
  rcases Nat.even_or_odd' i with ⟨a, rfl | rfl⟩
  · rw [g_v_even]; simpa using g_v_row0 a
  · rw [g_v_odd]; simp [g_h_row0]

theorem g_h_row1 (i : ℕ) : (gasket i 1).2 = if i % 2 = 0 then 1 else 0 := by
  induction i with
  | zero =>
    have h1 := g_h_odd 0 0
    simp only [mul_zero, zero_add] at h1
    rw [h1, g_v_row1]; simp
  | succ n ih =>
    have h1 := g_h_odd (n + 1) 0
    simp only [mul_zero, zero_add] at h1
    rw [h1, g_v_row1, if_pos (by omega), Nat.add_sub_cancel, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : (n + 1) % 2 = 1 := by omega
      rw [if_pos h, if_neg (by omega)]; decide
    · have h' : (n + 1) % 2 = 0 := by omega
      rw [if_neg (by omega), if_pos h']; decide

theorem g_v_pair (i l : ℕ) : (gasket i (2 * l + 1)).1 = (gasket i (2 * l)).1 := by
  rcases Nat.even_or_odd' i with ⟨a, rfl | rfl⟩
  · rw [g_v_even, g_v_even]
    have e1 : (2 * l + 1) / 2 = l := by omega
    have e2 : 2 * l / 2 = l := by omega
    rw [e1, e2]
  · induction l with
    | zero => rw [g_v_odd a (2 * 0 + 1), g_v_odd a (2 * 0)]; simp
    | succ l ih =>
      rw [g_v_odd a (2 * (l + 1) + 1), g_v_odd a (2 * (l + 1))]
      have e1 : 2 * (l + 1) + 1 - 2 = 2 * l + 1 := by omega
      have e2 : 2 * (l + 1) - 2 = 2 * l := by omega
      have e3 : (2 * (l + 1) + 1) / 2 = l + 1 := by omega
      have e4 : 2 * (l + 1) / 2 = l + 1 := by omega
      rw [if_pos (by omega), if_pos (by omega), e1, e2, e3, e4, ih]

end OMA

namespace OMA
open OMA.S_oeis_a330569

def g_colpre (t s : ℕ) : ZMod 2 := ∑ u ∈ Finset.range (s + 1), (gasket t u).2
def g_Rs (N j : ℕ) : ZMod 2 := ∑ t ∈ Finset.range N, (gasket t j).1
def g_C (N u : ℕ) : ZMod 2 := ∑ t ∈ Finset.range N, (gasket t u).2
def g_D (N s : ℕ) : ZMod 2 := ∑ t ∈ Finset.range N, g_colpre t s

theorem g_colpre_zero (t : ℕ) : g_colpre t 0 = (gasket t 0).2 := by
  simp [g_colpre]

theorem g_colpre_succ (t s : ℕ) : g_colpre t (s + 1) = g_colpre t s + (gasket t (s + 1)).2 := by
  unfold g_colpre; exact Finset.sum_range_succ _ _

theorem g_v_oddcol (a j : ℕ) : (gasket (2 * a + 1) j).1 = g_colpre a (j / 2) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [g_v_odd a j]
    by_cases hj : 2 ≤ j
    · rw [if_pos hj, ih (j - 2) (by omega)]
      have e : j / 2 = (j - 2) / 2 + 1 := by omega
      rw [e, g_colpre_succ]
    · rw [if_neg hj, zero_add]
      have e : j / 2 = 0 := by omega
      rw [e, g_colpre_zero]

theorem g_h_oddrow (i b : ℕ) : (gasket i (2 * b + 1)).2 = g_Rs (i + 1) (2 * b + 1) := by
  induction i with
  | zero => rw [g_h_odd]; simp [g_Rs]
  | succ n ih =>
    rw [g_h_odd, if_pos (by omega), Nat.add_sub_cancel, ih]
    unfold g_Rs
    rw [Finset.sum_range_succ _ (n + 1)]

theorem g_Rs_double (N j : ℕ) : g_Rs (2 * N) j = g_Rs N (j / 2) + g_D N (j / 2) := by
  induction N with
  | zero => simp [g_Rs, g_D]
  | succ N ih =>
    have e : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [e]
    unfold g_Rs g_D at *
    rw [Finset.sum_range_succ _ (2 * N + 1), Finset.sum_range_succ _ (2 * N), ih,
      Finset.sum_range_succ _ N, Finset.sum_range_succ _ N, g_v_even, g_v_oddcol]
    ring

theorem g_D_zero (N : ℕ) : g_D N 0 = g_C N 0 := by
  unfold g_D g_C
  exact Finset.sum_congr rfl (fun t _ => g_colpre_zero t)

theorem g_D_succ (N s : ℕ) : g_D N (s + 1) = g_D N s + g_C N (s + 1) := by
  unfold g_D g_C
  simp only [g_colpre_succ, Finset.sum_add_distrib]

theorem g_C_double_even (N b : ℕ) : g_C (2 * N) (2 * b) = 0 := by
  induction N with
  | zero => simp [g_C]
  | succ N ih =>
    have e : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [e]; unfold g_C at *
    rw [Finset.sum_range_succ _ (2 * N + 1), Finset.sum_range_succ _ (2 * N), ih, g_h_even, g_h_even]
    have e1 : (2 * N + 1) / 2 = N := by omega
    have e2 : 2 * N / 2 = N := by omega
    rw [e1, e2, zero_add, g_zz]

theorem g_C_double_odd (N b : ℕ) : g_C (2 * N) (2 * b + 1) = g_D N b := by
  induction N with
  | zero => simp [g_C, g_D]
  | succ N ih =>
    have e : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [e]; unfold g_C g_D at *
    rw [Finset.sum_range_succ _ (2 * N + 1), Finset.sum_range_succ _ (2 * N), ih,
      Finset.sum_range_succ _ N]
    rw [g_h_odd (2 * N + 1) b, if_pos (by omega), Nat.add_sub_cancel, g_v_oddcol]
    have e1 : (2 * b + 1) / 2 = b := by omega
    rw [e1]
    linear_combination g_zz (gasket (2 * N) (2 * b + 1)).2

theorem g_Rs_D_zero (N : ℕ) : g_Rs N 0 = g_D N 0 := by
  rw [g_D_zero]; unfold g_Rs g_C
  exact Finset.sum_congr rfl (fun t _ => by rw [g_v_row0, g_h_row0])

theorem g_D_odd0 (q : ℕ) (hq : q % 2 = 1) : g_D q 0 = 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 1 := ⟨q / 2, by omega⟩
  rw [g_D_zero]
  unfold g_C
  rw [Finset.sum_range_succ]
  have := g_C_double_even r 0
  unfold g_C at this
  rw [mul_zero] at this
  rw [this, g_h_row0, zero_add]

end OMA

namespace OMA
open OMA.S_oeis_a330569

theorem g_D_pow (a : ℕ) : ∀ q, q % 2 = 1 → ∀ s, s < 2 ^ a →
    g_D (2 ^ a * q) s = if s = 2 ^ a - 1 then 1 else 0 := by
  induction a with
  | zero =>
    intro q hq s hs
    have hs0 : s = 0 := by simp at hs; omega
    subst hs0
    rw [pow_zero, one_mul, g_D_odd0 q hq]; simp
  | succ a ih =>
    intro q hq s hs
    have hP : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
    have e : 2 ^ (a + 1) * q = 2 * (2 ^ a * q) := by ring
    have hP1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    rw [e, hP]; rw [hP] at hs
    induction s with
    | zero =>
      rw [g_D_zero, show (0:ℕ) = 2 * 0 by rfl, g_C_double_even, if_neg (by omega)]
    | succ s ihs =>
      rw [g_D_succ, ihs (by omega), if_neg (by omega), zero_add]
      rcases Nat.even_or_odd' (s + 1) with ⟨b, hb | hb⟩
      · rw [hb, g_C_double_even, if_neg (by omega)]
      · rw [hb, g_C_double_odd, ih q hq b (by omega)]
        by_cases hb2 : b = 2 ^ a - 1
        · rw [if_pos hb2, if_pos (by omega)]
        · rw [if_neg hb2, if_neg (by omega)]

theorem g_Rs_pow (k : ℕ) (hk : 1 ≤ k) : ∀ q, q % 2 = 1 → ∀ j, j ≤ 2 ^ k →
    g_Rs (2 ^ (k + 1) * q) j = if j = 2 ^ k then 1 else 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro q hq j hj
    have e : 2 ^ (1 + 1) * q = 2 * (2 * q) := by ring
    rw [e, g_Rs_double]
    have hD := g_D_pow 1 q hq (j / 2) (by norm_num; omega)
    rw [show 2 ^ 1 * q = 2 * q by ring] at hD
    rw [hD]
    have hR : g_Rs (2 * q) (j / 2) = 0 := by
      rw [g_Rs_double, show j / 2 / 2 = 0 by omega, g_Rs_D_zero, g_zz]
    rw [hR, zero_add]
    by_cases hj2 : j = 2
    · rw [if_pos (by norm_num; omega), if_pos (by norm_num; omega)]
    · rw [if_neg (by norm_num; omega), if_neg (by norm_num; omega)]
  | succ k hk ih =>
    intro q hq j hj
    have hP : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have e : 2 ^ (k + 1 + 1) * q = 2 * (2 ^ (k + 1) * q) := by ring
    have hP2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    rw [e, g_Rs_double, ih q hq (j / 2) (by rw [hP] at hj; omega),
      g_D_pow (k + 1) q hq (j / 2) (by rw [hP] at hj ⊢; omega)]
    rw [hP] at hj ⊢
    rw [if_neg (by omega : ¬ (j / 2 = 2 * 2 ^ k - 1)), add_zero]
    by_cases hj2 : j = 2 * 2 ^ k
    · rw [if_pos (by omega), if_pos hj2]
    · rw [if_neg (by omega), if_neg hj2]

theorem g_colpre_one (t s : ℕ) (h0 : (gasket t 0).2 = 1)
    (h1 : ∀ u, 0 < u → u ≤ s → (gasket t u).2 = 0) : g_colpre t s = 1 := by
  induction s with
  | zero => rw [g_colpre_zero, h0]
  | succ s ih =>
    rw [g_colpre_succ, ih (fun u hu hus => h1 u hu (by omega)), h1 (s + 1) (by omega) le_rfl, add_zero]

theorem g_Rs_pair (N b : ℕ) : g_Rs N (2 * b + 1) = g_Rs N (2 * b) := by
  unfold g_Rs
  exact Finset.sum_congr rfl (fun t _ => g_v_pair t b)

end OMA

namespace OMA
open OMA.S_oeis_a330569

theorem g_bottom (e : ℕ) : ∀ q, q % 2 = 1 → IsBottomHeight (2 ^ e * q) (heightForValuation e) := by
  induction e with
  | zero =>
    intro q hq
    simp only [pow_zero, one_mul, heightForValuation]
    refine ⟨by norm_num, g_h_row0 _, ?_, ?_, ?_⟩
    · rw [g_h_row1, if_pos (by omega)]
    · intro j hj1 hj2; omega
    · intro j hj
      have : j = 0 := by omega
      subst this
      exact ⟨g_v_row0 _, g_v_row0 _⟩
  | succ e ih =>
    intro q hq
    rcases e with _ | k
    · simp only [zero_add, pow_one, heightForValuation, pow_zero]
      refine ⟨by norm_num, g_h_row0 _, ?_, ?_, ?_⟩
      · have h1 := g_h_even (2 * q - 1) 1
        rw [mul_one] at h1
        rw [show (1 + 1 : ℕ) = 2 by rfl, h1, show (2 * q - 1) / 2 = q - 1 by omega, g_h_row1,
          if_pos (by omega)]
      · intro j hj1 hj2
        have : j = 1 := by omega
        subst this
        rw [g_h_row1, if_neg (by omega)]
      · intro j hj
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · exact ⟨g_v_row0 _, g_v_row0 _⟩
        · exact ⟨g_v_row1 _, g_v_row1 _⟩
    · have IH := ih q hq
      simp only [heightForValuation] at IH ⊢
      obtain ⟨_, IH0, _, IHmid, IHv⟩ := IH
      obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ (k + 1) * q := ⟨_, rfl⟩
      rw [← hm] at IH0 IHmid IHv
      have hq1 : 1 ≤ q := by omega
      have hm1 : 1 ≤ m := by rw [hm]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      have e : 2 ^ (k + 1 + 1) * q = 2 * m := by rw [hm]; ring
      have hP : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hRs : ∀ j, j ≤ 2 ^ (k + 1) → g_Rs (2 * m) j = if j = 2 ^ (k + 1) then 1 else 0 := by
        intro j hj; rw [← e]; exact g_Rs_pow (k + 1) (by omega) q hq j hj
      rw [e]
      have e1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
      have e2 : (2 * m - 1) / 2 = m - 1 := by omega
      have e3 : 2 * m - 1 + 1 = 2 * m := by omega
      refine ⟨by omega, g_h_row0 _, ?_, ?_, ?_⟩
      · rw [hP, g_h_oddrow, e3, g_Rs_pair, hRs _ (by omega), if_pos (by omega)]
      · intro j hj0 hj
        rcases Nat.even_or_odd' j with ⟨l, rfl | rfl⟩
        · rw [g_h_even, e2]
          exact IHmid l (by omega) (by omega)
        · rw [g_h_oddrow, e3, hRs _ (by omega), if_neg (by omega)]
      · intro j hj
        constructor
        · rw [e1, g_v_oddcol]
          exact g_colpre_one (m - 1) (j / 2) IH0 (fun u hu hus => IHmid u hu (by omega))
        · rw [g_v_even]
          exact (IHv (j / 2) (by omega)).2

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a330569.main := by
  intro n hn
  obtain ⟨e, q, hq, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  have hq' : q % 2 = 1 := Nat.odd_iff.mp hq
  have hfac : (2 ^ e * q).factorization 2 = e := by
    have hq0 : q ≠ 0 := by omega
    have hnd : ¬ 2 ∣ q := by omega
    rw [Nat.factorization_mul (by positivity) hq0, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnd]
    simp
  rw [hfac]
  exact OMA.g_bottom e q hq'
