import OMAStatements.S_oeis_a391959
import Mathlib

open OMA.S_oeis_a391959

open Finset

section pcore
variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def vv (k : ℕ) : ℤ := (padicValNat p k : ℤ)
noncomputable def SS (N : ℕ) : ℤ := ∑ k ∈ range N, vv p (k + 1)
noncomputable def AA (N : ℕ) : ℤ := ∑ k ∈ range N, (4 * ((k : ℤ) + 1) - 2 * (N : ℤ) - 1) * vv p (k + 1)

theorem val_prod (f : ℕ → ℤ) (n : ℕ) :
    padicValRat p (∏ k ∈ Icc 1 n, (k : ℚ) ^ (f k)) = ∑ k ∈ range n, f (k + 1) * vv p (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega), sum_range_succ, ← ih, padicValRat.mul]
    · congr 1
      rw [padicValRat.zpow, padicValRat.of_nat]
      · rfl
    · apply prod_ne_zero_iff.mpr
      intro a ha
      have : (a : ℚ) ≠ 0 := by
        have := (mem_Icc.mp ha).1; exact_mod_cast (show a ≠ 0 by omega)
      exact zpow_ne_zero _ this
    · exact zpow_ne_zero _ (by exact_mod_cast (show n + 1 ≠ 0 by omega))

theorem AA_eq (n : ℕ) : padicValRat p (∏ k ∈ Icc 1 n, (k : ℚ) ^ (4 * (k : ℤ) - 2 * n - 1)) = AA p n := by
  rw [val_prod]
  unfold AA
  apply sum_congr rfl
  intro k _
  push_cast
  ring_nf

theorem VL (m N0 t : ℕ) (hd : p ^ m ∣ N0) (h1 : 1 ≤ t) (h2 : t < p ^ m) :
    padicValNat p (N0 + t) = padicValNat p t := by
  have hp1 := hp.out.one_lt
  set e := padicValNat p t with he
  have hte : p ^ e ∣ t := pow_padicValNat_dvd
  have hem : e < m := by
    have : p ^ e ≤ t := Nat.le_of_dvd (by omega) hte
    exact (Nat.pow_lt_pow_iff_right (by omega)).mp (by omega)
  have hN : p ^ (e + 1) ∣ N0 := (pow_dvd_pow p (by omega)).trans hd
  have hnot : ¬ p ^ (e + 1) ∣ t := pow_succ_padicValNat_not_dvd (by omega)
  apply le_antisymm
  · by_contra hc
    push_neg at hc
    have : p ^ (e + 1) ∣ N0 + t := (padicValNat_dvd_iff_le (by omega)).mpr hc
    exact hnot ((Nat.dvd_add_right hN).mp this)
  · apply (padicValNat_dvd_iff_le (by omega)).mp
    exact dvd_add ((pow_dvd_pow p hem.le).trans hd) hte

theorem SS_split (N0 D : ℕ) (hD : 1 ≤ D) (hv : ∀ t, 1 ≤ t → t < D → vv p (N0 + t) = vv p t) :
    SS p (N0 + D) = SS p N0 + SS p D + (vv p (N0 + D) - vv p D) := by
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  unfold SS
  rw [sum_range_add, sum_range_succ, sum_range_succ]
  have : ∑ x ∈ range D', vv p (N0 + x + 1) = ∑ x ∈ range D', vv p (x + 1) := by
    apply sum_congr rfl
    intro x hx
    rw [add_assoc]; exact hv (x + 1) (by omega) (by simp at hx; omega)
  simp only [add_assoc] at this ⊢
  rw [this]
  ring

theorem AA_split (N0 D : ℕ) (hD : 1 ≤ D) (hv : ∀ t, 1 ≤ t → t < D → vv p (N0 + t) = vv p t) :
    AA p (N0 + D) = AA p N0 + AA p D - 2 * D * SS p N0 + 2 * N0 * SS p D +
      (2 * ((N0 : ℤ) + D) - 1) * (vv p (N0 + D) - vv p D) := by
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  unfold AA SS
  rw [sum_range_add, sum_range_succ, sum_range_succ, sum_range_succ]
  have e1 : ∑ x ∈ range D', (4 * (((N0 + x : ℕ) : ℤ) + 1) - 2 * ((N0 + (D' + 1) : ℕ) : ℤ) - 1) *
      vv p (N0 + x + 1) = ∑ x ∈ range D', (4 * ((x : ℤ) + 1) - 2 * ((D' + 1 : ℕ) : ℤ) - 1) *
      vv p (x + 1) + 2 * (N0 : ℤ) * ∑ x ∈ range D', vv p (x + 1) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    rw [add_assoc N0 x 1, hv (x + 1) (by omega) (by simp at hx; omega)]
    push_cast; ring
  have e2 : ∑ x ∈ range N0, (4 * ((x : ℤ) + 1) - 2 * ((N0 + (D' + 1) : ℕ) : ℤ) - 1) * vv p (x + 1) =
      ∑ x ∈ range N0, (4 * ((x : ℤ) + 1) - 2 * (N0 : ℤ) - 1) * vv p (x + 1) -
      2 * ((D' + 1 : ℕ) : ℤ) * ∑ x ∈ range N0, vv p (x + 1) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    push_cast; ring
  rw [e1, e2]
  simp only [show N0 + D' + 1 = N0 + (D' + 1) by omega]
  push_cast
  ring

theorem vv_mul_pow (j m : ℕ) (hj : j ≠ 0) : vv p (j * p ^ m) = vv p j + m := by
  unfold vv
  rw [padicValNat.mul hj (pow_ne_zero _ hp.out.ne_zero), padicValNat.prime_pow]
  push_cast; ring

theorem vv_pow (m : ℕ) : vv p (p ^ m) = m := by
  unfold vv; rw [padicValNat.prime_pow]

theorem vv_coprime (j : ℕ) (h : ¬ p ∣ j) : vv p j = 0 := by
  unfold vv; rw [padicValNat.eq_zero_of_not_dvd h]; rfl

theorem T1 (m : ℕ) : ∀ j, j < p → AA p (j * p ^ m) = j * AA p (p ^ m) ∧ SS p (j * p ^ m) = j * SS p (p ^ m) := by
  intro j
  induction j with
  | zero => intro _; simp [AA, SS]
  | succ j ih =>
    intro hj
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hv : ∀ t, 1 ≤ t → t < p ^ m → vv p (j * p ^ m + t) = vv p t := by
      intro t h1 h2; unfold vv; rw [VL p m _ t (dvd_mul_left _ _) h1 h2]
    have hpm : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.out.pos
    have hend : vv p (j * p ^ m + p ^ m) - vv p (p ^ m) = 0 := by
      rw [show j * p ^ m + p ^ m = (j + 1) * p ^ m by ring, vv_mul_pow p _ _ (by omega),
        vv_coprime p (j + 1) (fun h => by have := Nat.le_of_dvd (by omega) h; omega), vv_pow]
      ring
    have s1 := AA_split p (j * p ^ m) (p ^ m) hpm hv
    have s2 := SS_split p (j * p ^ m) (p ^ m) hpm hv
    rw [hend] at s1 s2
    rw [show (j + 1) * p ^ m = j * p ^ m + p ^ m by ring]
    constructor
    · rw [s1, ih1, ih2]; push_cast; ring
    · rw [s2, ih2]; push_cast; ring

theorem SS_one_add (n : ℕ) : SS p (n + 1) = SS p n + vv p (n + 1) := by
  unfold SS; rw [sum_range_succ]

theorem SSblock (m : ℕ) : ∀ n, SS p (n * p ^ m) = n * SS p (p ^ m) + SS p n := by
  intro n
  induction n with
  | zero => simp [SS]
  | succ n ih =>
    have hv : ∀ t, 1 ≤ t → t < p ^ m → vv p (n * p ^ m + t) = vv p t := by
      intro t h1 h2; unfold vv; rw [VL p m _ t (dvd_mul_left _ _) h1 h2]
    have hpm : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.out.pos
    have s2 := SS_split p (n * p ^ m) (p ^ m) hpm hv
    rw [show n * p ^ m + p ^ m = (n + 1) * p ^ m by ring, vv_mul_pow p _ _ (by omega), vv_pow] at s2
    rw [s2, ih, SS_one_add]
    push_cast; ring

theorem SS_p : SS p p = 1 := by
  have h := (T1 p 0 (p - 1) (by have := hp.out.pos; omega)).2
  have hp1 := hp.out.one_lt
  have : SS p (p - 1 + 1) = SS p (p - 1) + vv p (p - 1 + 1) := SS_one_add p (p - 1)
  rw [show p - 1 + 1 = p by omega] at this
  rw [this]
  simp only [pow_zero, mul_one] at h
  have hvp : vv p p = 1 := by unfold vv; rw [padicValNat.self hp.out.one_lt]; rfl
  rw [h, hvp]
  simp [SS, vv]

theorem SS_pow_succ (m : ℕ) : SS p (p ^ (m + 1)) = p * SS p (p ^ m) + 1 := by
  rw [show p ^ (m + 1) = p * p ^ m by ring, SSblock, SS_p]

theorem sum_vpi (n : ℕ) : ∑ i ∈ Icc 1 n, (padicValNat p (p * i) : ℤ) = n + SS p n := by
  induction n with
  | zero => simp [SS]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, SS_one_add, padicValNat.mul hp.out.ne_zero (by omega),
      padicValNat.self hp.out.one_lt]
    unfold vv; push_cast; ring

theorem T3 (n m c : ℕ) (hc0 : 0 < c) (hc : c < p) :
    AA p (n * p ^ (m + 1) + p ^ m * c) = AA p (n * p ^ (m + 1)) + c * AA p (p ^ m) -
      2 * c * p ^ m * (n + SS p n) := by
  have hpm : 1 ≤ p ^ m * c := Nat.mul_pos (pow_pos hp.out.pos m) hc0
  have hlt : p ^ m * c < p ^ (m + 1) := by
    rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left hc (pow_pos hp.out.pos m)
  have hv : ∀ t, 1 ≤ t → t < p ^ m * c → vv p (n * p ^ (m + 1) + t) = vv p t := by
    intro t h1 h2; unfold vv; rw [VL p (m + 1) _ t (dvd_mul_left _ _) h1 (by omega)]
  have hend : vv p (n * p ^ (m + 1) + p ^ m * c) - vv p (p ^ m * c) = 0 := by
    unfold vv; rw [VL p (m + 1) _ _ (dvd_mul_left _ _) hpm hlt]; ring
  have s1 := AA_split p _ _ hpm hv
  rw [hend] at s1
  rw [s1, mul_comm (p ^ m) c, (T1 p m c hc).1, (T1 p m c hc).2, SSblock, SS_pow_succ]
  push_cast; ring

end pcore

theorem f3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩

theorem a_eq (n : ℕ) : a n = AA 3 n := by
  have := f3
  unfold a A391956
  exact AA_eq 3 n

theorem OMA.solution : type_of% @OMA.S_oeis_a391959.main := by
  have := f3
  refine ⟨?_, ?_, ?_⟩
  · rw [a_eq]; simp [AA, vv]
  · intro n hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [a_eq, a_eq]
    have hv : ∀ t, 1 ≤ t → t < 3 ^ n → vv 3 (2 * 3 ^ n + t) = vv 3 t := by
      intro t h1 h2; unfold vv; rw [VL 3 n _ t (dvd_mul_left _ _) h1 h2]
    have hpm : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have hend : vv 3 (2 * 3 ^ n + 3 ^ n) - vv 3 (3 ^ n) = 1 := by
      rw [show 2 * 3 ^ n + 3 ^ n = 3 ^ (n + 1) by ring, vv_pow, vv_pow]; push_cast; ring
    have s1 := AA_split 3 (2 * 3 ^ n) (3 ^ n) hpm hv
    rw [hend, (T1 3 n 2 (by norm_num)).1, (T1 3 n 2 (by norm_num)).2] at s1
    rw [show 3 ^ (n + 1) = 2 * 3 ^ n + 3 ^ n by ring, s1]
    push_cast; ring
  · intro n m k hm hk0 hk
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [a_eq, a_eq, a_eq, T3 3 n m k hk0 hk]
    simp only [A051064]
    rw [sum_vpi]
    push_cast; ring
