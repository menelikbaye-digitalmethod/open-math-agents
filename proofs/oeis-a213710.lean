import OMAStatements.S_oeis_a213710
import Mathlib

open OMA.S_oeis_a213710 Function

theorem R (n : ℕ) : s2 n = n % 2 + s2 (n / 2) := by
  rcases n.eq_zero_or_pos with rfl | h
  · rfl
  · simp [s2, Nat.digits_def' (by norm_num : 1 < 2) h]

theorem S1 (n : ℕ) : s2 (n + 1) ≤ s2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [R (n + 1), R n]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [show (2 * k + 1) / 2 = 2 * k / 2 by omega]; omega
    · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
      have := ih k (by omega); omega

theorem S0 : ∀ n, 0 < n → 0 < s2 n
  | n + 1, _ => by
    rw [R]
    have := S0 ((n + 1) / 2)
    omega

theorem P2 (n c : ℕ) (h : c < 2 ^ n) : s2 (2 ^ n + c) = s2 c + 1 := by
  induction n generalizing c with
  | zero => obtain rfl : c = 0 := by omega
            rfl
  | succ n ih =>
    rw [R, R c, pow_succ, show (2 ^ n * 2 + c) / 2 = 2 ^ n + c / 2 by omega, ih _ (by rw [pow_succ] at h; omega)]
    omega

theorem M : Monotone f := monotone_nat_of_le_succ fun n => by unfold f; have := S1 n; omega

theorem D (x : ℕ) : f x ≤ x := Nat.sub_le _ _

theorem DL (x : ℕ) (h : 0 < x) : f x < x := by unfold f; have := S0 x h; omega

theorem V (n : ℕ) (hn : 2 ≤ n) (c : ℕ) (hc : c < 4) : f (2 ^ n + c) = 2 ^ n + c - (s2 c + 1) := by
  unfold f; rw [P2 n c (lt_of_lt_of_le hc (by calc 4 = 2 ^ 2 := rfl
                                                  _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn))]

theorem K (n : ℕ) (hn : n ≠ 1) : f (2 ^ n + 2) = 2 ^ n ∧ ∃ c, f c ≤ 2 ^ n ∧ 2 ^ n + 2 ≤ f (c + 1) := by
  rcases (by omega : n = 0 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | h
  · exact ⟨by simp [f, s2], 3, by simp [f, s2], by simp [f, s2]⟩
  · exact ⟨by simp [f, s2], 7, by simp [f, s2], by simp [f, s2]⟩
  · have e2 := V n (by omega) 2 (by omega)
    have e3 := V n (by omega) 3 (by omega)
    have e4 : f (2 ^ n + 4) = 2 ^ n + 4 - (s2 4 + 1) := by
      unfold f; rw [P2 n 4 (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) h))]
    have : s2 2 = 1 := by simp [s2]
    have : s2 3 = 2 := by simp [s2]
    have : s2 4 = 1 := by simp [s2]
    refine ⟨?_, 2 ^ n + 3, ?_, ?_⟩
    all_goals try rw [show 2 ^ n + 3 + 1 = 2 ^ n + 4 by ring]
    all_goals generalize 2 ^ n = t at *; omega

theorem H (n : ℕ) (hn : n ≠ 1) : ∀ y, 2 ^ n ≤ y → y ≠ 2 ^ n + 1 → ∃ i, f^[i] y = 2 ^ n := by
  obtain ⟨h2, c, hc1, hc2⟩ := K n hn
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro h1 h3
    rcases h1.eq_or_lt with rfl | h1
    · exact ⟨0, rfl⟩
    have : 2 ^ n ≤ f y := h2 ▸ M (by omega : 2 ^ n + 2 ≤ y)
    have hne : f y ≠ 2 ^ n + 1 := by
      intro e
      rcases le_or_gt y c with h | h
      · have := M h; omega
      · have := M (show c + 1 ≤ y by omega); omega
    obtain ⟨i, hi⟩ := ih (f y) (DL y (by omega)) this hne
    exact ⟨i + 1, by rw [iterate_succ_apply, hi]⟩

theorem IL (k x : ℕ) : f^[k] x ≤ x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply]; exact (ih _).trans (D x)

theorem Z (k x : ℕ) : f^[k] x ≤ x - k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply]
    have := ih (f x)
    have : f x ≤ x - 1 := by
      rcases x.eq_zero_or_pos with rfl | h
      · rfl
      · have := DL x h; omega
    omega

theorem TT (n : ℕ) (hn : n ≠ 1) : T (2 ^ n) := fun N =>
  ⟨max N (2 ^ n + 2), le_max_left _ _, H n hn _ (by omega) (by omega)⟩

theorem TO (n : ℕ) (hn : n ≠ 1) (i : ℕ) : T (f^[i] (2 ^ n)) := by
  induction i with
  | zero => exact TT n hn
  | succ i ih =>
    intro N
    obtain ⟨y, hy, j, hj⟩ := ih N
    exact ⟨y, hy, j + 1, by rw [iterate_succ_apply', hj, iterate_succ_apply']⟩

theorem BL (n : ℕ) (hn : n ≠ 1) (x : ℕ) (hx : T x) (hle : x ≤ 2 ^ n) : ∃ i, f^[i] (2 ^ n) = x := by
  obtain ⟨y, hy, j, rfl⟩ := hx (2 ^ n + 2)
  obtain ⟨i, hi⟩ := H n hn y (by omega) (by omega)
  rcases le_total i j with h | h
  · exact ⟨j - i, by rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel h]⟩
  · have := IL (i - j) (f^[j] y)
    rw [← iterate_add_apply, Nat.sub_add_cancel h, hi] at this
    exact ⟨0, le_antisymm this hle⟩

theorem SD (n i j : ℕ) (h : i < j) (hj : j ≤ a n) : f^[j] (2 ^ n) < f^[i] (2 ^ n) := by
  have h0 : f^[i] (2 ^ n) ≠ 0 := Nat.notMem_of_lt_sInf (s := {j | f^[j] (2 ^ n) = 0}) (show i < a n by omega)
  have := IL (j - (i + 1)) (f^[i + 1] (2 ^ n))
  rw [← iterate_add_apply, Nat.sub_add_cancel h, iterate_succ_apply'] at this
  exact this.trans_lt (DL _ (by omega))

open scoped Classical in
theorem CT (n : ℕ) (hn : n ≠ 1) : Nat.count T (2 ^ n) = a n := by
  have ha : f^[a n] (2 ^ n) = 0 :=
    Nat.sInf_mem (s := {j | f^[j] (2 ^ n) = 0}) ⟨2 ^ n, by have := Z (2 ^ n) (2 ^ n); simp at this ⊢; omega⟩
  have ha1 : 1 ≤ a n := Nat.pos_of_ne_zero (by rintro e; rw [e] at ha; simp at ha)
  rw [Nat.count_eq_card_filter_range]
  have : (Finset.range (2 ^ n)).filter T = (Finset.Icc 1 (a n)).image (fun i => f^[i] (2 ^ n)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, rfl⟩ := BL n hn _ h2 h1.le
      have : i ≠ 0 := by rintro rfl; exact lt_irrefl _ h1
      by_cases hi : i ≤ a n
      · exact ⟨i, ⟨by omega, hi⟩, rfl⟩
      · refine ⟨a n, ⟨ha1, le_rfl⟩, ?_⟩
        rw [ha, ← Nat.sub_add_cancel (le_of_not_ge hi), iterate_add_apply, ha]
        exact (iterate_fixed (by simp [f] : f 0 = 0) _).symm
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      exact ⟨by simpa using SD n 0 i (by omega) h2, TO n hn i⟩
  rw [this, Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
  intro i hi j hj e
  simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
  by_contra ne
  rcases lt_or_gt_of_ne ne with h | h
  · exact (SD n i j h hj.2).ne e.symm
  · exact (SD n j i h hi.2).ne e

open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_oeis_a213710.main := fun n hn => by
  rw [← CT n hn]; exact Nat.nth_count (TT n hn)
