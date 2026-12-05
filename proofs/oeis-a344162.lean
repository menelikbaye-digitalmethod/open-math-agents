import OMAStatements.S_oeis_a344162
import Mathlib

namespace OMA.P_oeis_a344162

open OMA.S_oeis_a344162

theorem sp_succ (n : ℕ) : sp (n + 1) = sp n + if sMem n then 1 else 0 := by
  unfold sp
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem tp_succ (n : ℕ) : tp (n + 1) = tp n + if tMem n then 1 else 0 := by
  unfold tp
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem sp_form (j : ℕ) : sp (3 * j + 1) = 2 * j ∧ sp (3 * j + 2) = 2 * j + 1 ∧
    sp (3 * j + 3) = 2 * j + 1 := by
  induction j with
  | zero => refine ⟨by decide, by decide, by decide⟩
  | succ k ih =>
    have h1 : sp (3 * (k + 1) + 1) = 2 * (k + 1) := by
      rw [show 3 * (k + 1) + 1 = (3 * k + 3) + 1 by ring, sp_succ, ih.2.2]
      rw [if_pos (by simp only [sMem]; omega)]
      omega
    have h2 : sp (3 * (k + 1) + 2) = 2 * (k + 1) + 1 := by
      rw [show 3 * (k + 1) + 2 = (3 * (k + 1) + 1) + 1 by ring, sp_succ, h1]
      rw [if_pos (by simp only [sMem]; omega)]
    have h3 : sp (3 * (k + 1) + 3) = 2 * (k + 1) + 1 := by
      rw [show 3 * (k + 1) + 3 = (3 * (k + 1) + 2) + 1 by ring, sp_succ, h2]
      rw [if_neg (by simp only [sMem]; omega)]
    exact ⟨h1, h2, h3⟩

theorem tp_form (j : ℕ) : tp (3 * j) = j ∧ tp (3 * j + 1) = j ∧ tp (3 * j + 2) = j := by
  induction j with
  | zero => refine ⟨by decide, by decide, by decide⟩
  | succ k ih =>
    have h1 : tp (3 * (k + 1)) = k + 1 := by
      rw [show 3 * (k + 1) = (3 * k + 2) + 1 by ring, tp_succ, ih.2.2]
      rw [if_pos (by simp only [tMem]; omega)]
    have h2 : tp (3 * (k + 1) + 1) = k + 1 := by
      rw [tp_succ, h1, if_neg (by simp only [tMem]; omega)]
    have h3 : tp (3 * (k + 1) + 2) = k + 1 := by
      rw [show 3 * (k + 1) + 2 = (3 * (k + 1) + 1) + 1 by ring, tp_succ, h2]
      rw [if_neg (by simp only [tMem]; omega)]
    exact ⟨h1, h2, h3⟩

theorem w_t (j : ℕ) : w (3 * j + 2) = 1 :: w j := by
  rcases j with _ | k
  · simp [w]
  · rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by ring, w,
      if_neg (by simp only [sMem]; omega), show (3 * k + 2) + 3 = 3 * (k + 1) + 2 by ring,
      (tp_form (k + 1)).2.2]

theorem w_s1 (j : ℕ) : w (3 * j + 1) = 0 :: w (2 * j) := by
  rcases j with _ | k
  · simp [w]
  · rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by ring, w,
      if_pos (by simp only [sMem]; omega), show (3 * k + 1) + 3 = 3 * (k + 1) + 1 by ring,
      (sp_form (k + 1)).1]

theorem w_s3 (j : ℕ) : w (3 * j + 3) = 0 :: w (2 * j + 1) := by
  rw [show 3 * j + 3 = (3 * j) + 3 by ring, w,
    if_pos (by simp only [sMem]; omega), (sp_form j).2.2]

theorem cases3 (m : ℕ) : m = 0 ∨ (∃ j, m = 3 * j + 1) ∨ (∃ j, m = 3 * j + 2) ∨
    (∃ j, m = 3 * j + 3) := by
  rcases Nat.even_or_odd m with _ | _ <;>
  · have := Nat.mod_lt m (show 3 > 0 by norm_num)
    have hm := Nat.div_add_mod m 3
    interval_cases h : m % 3
    · rcases Nat.eq_zero_or_pos (m / 3) with h0 | h0
      · left; omega
      · right; right; right; exact ⟨m / 3 - 1, by omega⟩
    · right; left; exact ⟨m / 3, by omega⟩
    · right; right; left; exact ⟨m / 3, by omega⟩

theorem w_bin (m : ℕ) : ∀ x ∈ w m, x < 2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases cases3 m with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp [w]
    · rw [w_s1]; intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · norm_num
      · exact ih _ (by omega) x hx
    · rw [w_t]; intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · norm_num
      · exact ih _ (by omega) x hx
    · rw [w_s3]; intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · norm_num
      · exact ih _ (by omega) x hx

theorem w_inj : ∀ i j : ℕ, w i = w j → i = j := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro j h
    rcases cases3 i with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases cases3 j with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    simp only [w_s1, w_t, w_s3, List.cons.injEq, true_and] at h <;>
    first
    | rfl
    | (simp [w] at h)
    | (simp at h)
    | (have := ih _ (by omega) _ h; omega)

theorem w_surj : ∀ u : List ℕ, (∀ x ∈ u, x < 2) → ∃ j, w j = u := by
  intro u
  induction u with
  | nil => intro _; exact ⟨0, by simp [w]⟩
  | cons x u ih =>
    intro hu
    obtain ⟨k, hk⟩ := ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))
    have hx : x < 2 := hu x List.mem_cons_self
    interval_cases x
    · rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact ⟨3 * j + 1, by rw [w_s1, show 2 * j = k by omega, hk]⟩
      · exact ⟨3 * j + 3, by rw [w_s3, show 2 * j + 1 = k by omega, hk]⟩
    · exact ⟨3 * k + 2, by rw [w_t, hk]⟩

/-- A word starting with 1 sits at position 3j+2 with w j the tail. -/
theorem w_one (m : ℕ) (u : List ℕ) (h : w m = 1 :: u) : ∃ j, m = 3 * j + 2 ∧ w j = u := by
  rcases cases3 m with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp [w] at h
  · rw [w_s1] at h; simp at h
  · rw [w_t] at h; exact ⟨j, rfl, (List.cons.inj h).2⟩
  · rw [w_s3] at h; simp at h

theorem bin_form (n : ℕ) (hn : 1 ≤ n) : ∃ u : List ℕ, (Nat.digits 2 n).reverse = 1 :: u ∧
    ∀ x ∈ u, x < 2 := by
  have hne : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 (by omega)
  have hlast := Nat.getLast_digit_ne_zero 2 (show n ≠ 0 by omega)
  have hlt : (Nat.digits 2 n).getLast hne < 2 := Nat.digits_lt_base (by norm_num) (List.getLast_mem hne)
  refine ⟨(Nat.digits 2 n).dropLast.reverse, ?_, ?_⟩
  · conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append]
    congr 1
    omega
  · intro x hx
    rw [List.mem_reverse] at hx
    exact Nat.digits_lt_base (by norm_num) (List.dropLast_subset _ hx)

theorem a_spec (n : ℕ) (hn : 1 ≤ n) : ∃ u j, (Nat.digits 2 n).reverse = 1 :: u ∧
    w j = u ∧ a n = 3 * j + 2 := by
  obtain ⟨u, hu, hu2⟩ := bin_form n hn
  obtain ⟨j, hj⟩ := w_surj u hu2
  have hmem : 3 * j + 2 ∈ {m : ℕ | 1 ≤ m ∧ w m = (Nat.digits 2 n).reverse} :=
    ⟨by omega, by rw [w_t, hj, hu]⟩
  have hne : ({m : ℕ | 1 ≤ m ∧ w m = (Nat.digits 2 n).reverse} : Set ℕ).Nonempty := ⟨_, hmem⟩
  have hin := Nat.sInf_mem hne
  obtain ⟨_, hw⟩ := hin
  obtain ⟨j', hj', hwj'⟩ := w_one _ _ (hw.trans hu)
  have : j' = j := w_inj _ _ (hwj'.trans hj.symm)
  exact ⟨u, j, hu, hj, by unfold a; rw [hj', this]⟩

theorem mod3 (n : ℕ) (hn : 1 ≤ n) : OMA.S_oeis_a344162.a n % 3 = 2 := by
  obtain ⟨u, j, -, -, h⟩ := a_spec n hn
  omega

theorem sol : type_of% @OMA.S_oeis_a344162.main := by
  refine ⟨Set.mapsTo_univ _ _, ?_, ?_⟩
  · intro n hn m hm hnm
    obtain ⟨u, j, hu, hj, h⟩ := a_spec n hn
    obtain ⟨v, k, hv, hk, h'⟩ := a_spec m hm
    simp only [h, h'] at hnm
    have hjk : j = k := by omega
    subst hjk
    have : (Nat.digits 2 n).reverse = (Nat.digits 2 m).reverse := by rw [hu, hv, ← hj, ← hk]
    rw [List.reverse_inj] at this
    exact Nat.digits_inj_iff.1 this
  · intro j _
    set u := w j
    let L := u.reverse ++ [1]
    have hL1 : ∀ l ∈ L, l < 2 := by
      intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact w_bin j l (List.mem_reverse.1 hl)
      · simp at hl; omega
    have hL2 : ∀ h : L ≠ [], L.getLast h ≠ 0 := by
      intro h; simp [L]
    have hd : Nat.digits 2 (Nat.ofDigits 2 L) = L := Nat.digits_ofDigits 2 (by norm_num) L hL1 hL2
    have hn : 1 ≤ Nat.ofDigits 2 L := by
      by_contra h0
      have : Nat.ofDigits 2 L = 0 := by omega
      rw [this] at hd
      simp [L] at hd
    refine ⟨Nat.ofDigits 2 L, hn, ?_⟩
    obtain ⟨v, k, hv, hk, h⟩ := a_spec _ hn
    rw [hd] at hv
    simp only [L, List.reverse_append, List.reverse_singleton, List.reverse_reverse,
      List.singleton_append, List.cons.injEq, true_and] at hv
    have : k = j := w_inj _ _ (hk.trans hv.symm)
    simp only [h, this]
    omega

end OMA.P_oeis_a344162

theorem OMA.solution : type_of% @OMA.S_oeis_a344162.main := OMA.P_oeis_a344162.sol
