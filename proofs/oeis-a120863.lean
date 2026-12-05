import OMAStatements.S_oeis_a120863
import Mathlib

namespace OMA.P_oeis_a120863

open OMA.S_oeis_a120863

private noncomputable def a (n : ℕ) : ℤ := ⌊alpha * (n : ℝ)⌋

private theorem alpha_bounds : 2 < alpha ∧ 3 * alpha < 7 := by
  have hlo : (3 : ℝ) < Real.sqrt 13 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 13 < (11 : ℝ) / 3 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold alpha
  constructor <;> linarith

private theorem alpha_sq : alpha ^ 2 = alpha + 3 := by
  unfold alpha
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)]

private theorem a_mono : Monotone a := by
  intro n m h
  apply Int.floor_mono
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by linarith [alpha_bounds.1])

private theorem f_linear (n : ℕ) : (f n : ℤ) = 4 * (n : ℤ) + 3 * a n + 3 := by
  have h : ((11 + 3 * Real.sqrt 13) / 2) * (n : ℝ) =
      ((4 * (n : ℤ) + 3 * a n : ℤ) : ℝ) + 3 * Int.fract (alpha * (n : ℝ)) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, a, Int.fract, alpha]
    ring
  unfold f
  rw [h, Int.floor_intCast_add, add_sub_cancel_right]
  have ha : 0 ≤ a n := Int.floor_nonneg.mpr
    (mul_nonneg (by linarith [alpha_bounds.1]) (Nat.cast_nonneg n))
  exact Int.toNat_of_nonneg (by omega)

private theorem a_step (n : ℕ) : a (f n) = 7 * a n + 9 * (n : ℤ) + 6 := by
  let t := Int.fract (alpha * (n : ℝ))
  have ht0 : 0 ≤ t := Int.fract_nonneg _
  have ht1 : t < 1 := Int.fract_lt_one _
  have hc : (f n : ℝ) = 4 * (n : ℝ) + 3 * (a n : ℝ) + 3 := by
    exact_mod_cast f_linear n
  have ha : (a n : ℝ) = alpha * (n : ℝ) - t := by
    simp only [a, t, Int.fract]
    ring
  have he : alpha * (f n : ℝ) =
      7 * (a n : ℝ) + 9 * (n : ℝ) + (3 * alpha + (7 - 3 * alpha) * t) := by
    rw [hc, ha]
    linear_combination 3 * (n : ℝ) * alpha_sq
  have hlo : 6 ≤ 3 * alpha + (7 - 3 * alpha) * t := by
    linarith [alpha_bounds.1, mul_nonneg (sub_nonneg.mpr alpha_bounds.2.le) ht0]
  have hhi : 3 * alpha + (7 - 3 * alpha) * t < 7 := by
    linarith [mul_pos (sub_pos.mpr alpha_bounds.2) (sub_pos.mpr ht1)]
  apply Int.floor_eq_iff.mpr
  push_cast
  rw [he]
  constructor <;> linarith

private theorem f_recurrence (n : ℕ) : f (f n) + n = 11 * f n := by
  have h := f_linear (f n)
  rw [a_step] at h
  have h' := f_linear n
  omega

private theorem f_gt (n : ℕ) : n < f n := by
  have h := f_linear n
  have ha : 0 ≤ a n := Int.floor_nonneg.mpr
    (mul_nonneg (by linarith [alpha_bounds.1]) (Nat.cast_nonneg n))
  omega

private theorem f_gap (n m : ℕ) (hnm : n < m) : f n + 4 ≤ f m := by
  have hn := f_linear n
  have hm := f_linear m
  have ha := a_mono hnm.le
  omega

private theorem f_strict : StrictMono f := by
  intro n m h
  have := f_gap n m h
  omega

private theorem f_skips (n m : ℕ) : f m ≠ f n + 1 := by
  rcases le_or_gt m n with h | h
  · have := f_strict.monotone h
    omega
  · have := f_gap n m h
    omega

private theorem row_step_aux (n h : ℕ) :
    row n (h + 2) = f (row n (h + 1)) ∧ row n (h + 3) = f (row n (h + 2)) := by
  have hrec (i : ℕ) : row n (i + 3) = 11 * row n (i + 2) - row n (i + 1) := by
    simp only [row]
  induction h with
  | zero =>
    constructor
    · simp only [row]
    · rw [hrec 0]
      simp only [row]
      have := f_recurrence n
      omega
  | succ h ih =>
    refine ⟨ih.2, ?_⟩
    rw [hrec (h + 1)]
    change 11 * row n (h + 3) - row n (h + 2) = f (row n (h + 3))
    rw [ih.2]
    have := f_recurrence (row n (h + 2))
    omega

private theorem row_step (n h : ℕ) (hh : 1 ≤ h) : row n (h + 1) = f (row n h) := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, h = t + 1 := ⟨h - 1, by omega⟩
  exact (row_step_aux n t).1

private theorem d_step (g h : ℕ) (hh : 1 ≤ h) : D g (h + 1) = f (D g h) :=
  row_step _ _ hh

private def unused (g : ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∀ r : ℕ, 1 ≤ r → r < g → ∀ h : ℕ, 1 ≤ h → D r h ≠ n}

private theorem start_eq (g : ℕ) : D g 1 = sInf (unused g) := by
  rw [D, row, rowStart, unused]
  rfl

private theorem unused_nonempty (g : ℕ) : (unused g).Nonempty := by
  let m := (Finset.range g).sup (fun r => D r 1)
  refine ⟨f m + 1, by omega, ?_⟩
  intro r _ hrg h hh heq
  by_cases h1 : h = 1
  · subst h
    have hr : D r 1 ≤ m := Finset.le_sup (Finset.mem_range.2 hrg)
    have hf := f_gt m
    omega
  · obtain ⟨t, rfl, ht⟩ : ∃ t : ℕ, h = t + 1 ∧ 1 ≤ t :=
      ⟨h - 1, by omega, by omega⟩
    rw [d_step r t ht] at heq
    exact f_skips m (D r t) heq

private theorem start_least (g : ℕ) : IsLeast (unused g) (D g 1) := by
  rw [start_eq]
  exact ⟨Nat.sInf_mem (unused_nonempty g), fun _ hm => Nat.sInf_le hm⟩

private theorem start_pos (g : ℕ) : 0 < D g 1 := (start_least g).1.1

private theorem start_strict (g r : ℕ) (hg : 1 ≤ g) (hgr : g < r) : D g 1 < D r 1 := by
  obtain ⟨hpos, hnew⟩ := (start_least r).1
  exact lt_of_le_of_ne ((start_least g).2
    ⟨hpos, fun i hi hig => hnew i hi (hig.trans hgr)⟩) (hnew g hg hgr 1 le_rfl)

private theorem start_ge (g : ℕ) (hg : 1 ≤ g) : g ≤ D g 1 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, g = t + 1 := ⟨g - 1, by omega⟩
  induction t with
  | zero => exact start_pos 1
  | succ t ih =>
    change t + 2 ≤ D (t + 2) 1
    have h := start_strict (t + 1) (t + 2) (by omega) (by omega)
    omega

private theorem earlier_of_lt_start (n g : ℕ) (hn : 0 < n) (hng : n < D g 1) :
    ∃ r : ℕ, 1 ≤ r ∧ r < g ∧ ∃ h : ℕ, 1 ≤ h ∧ D r h = n := by
  classical
  by_contra! h
  exact (not_le_of_gt hng) ((start_least g).2 ⟨hn, h⟩)

private theorem in_array (n : ℕ) (hn : 0 < n) :
    ∃ g h : ℕ, 1 ≤ g ∧ 1 ≤ h ∧ D g h = n := by
  rcases eq_or_lt_of_le (start_ge n hn) with h | h
  · exact ⟨n, 1, hn, le_rfl, h.symm⟩
  · obtain ⟨g, hg, _, t, ht, he⟩ := earlier_of_lt_start n n hn h
    exact ⟨g, t, hg, ht, he⟩

private theorem start_not_step (g n : ℕ) (hn : 0 < n) : f n ≠ D g 1 := by
  intro he
  have hlt : n < D g 1 := he ▸ f_gt n
  obtain ⟨r, hr, hrg, h, hh, hd⟩ := earlier_of_lt_start n g hn hlt
  apply (start_least g).1.2 r hr hrg (h + 1) (by omega)
  rw [d_step r h hh, hd, he]

private theorem d_ge (g h : ℕ) : h + 1 ≤ D g (h + 1) := by
  induction h with
  | zero => exact start_pos g
  | succ h ih =>
    rw [show h + 1 + 1 = (h + 1) + 1 by rfl, d_step g (h + 1) (by omega)]
    have := f_gt (D g (h + 1))
    omega

private theorem indices_unique (h : ℕ) :
    ∀ (g r t : ℕ), 1 ≤ g → 1 ≤ r →
      D g (h + 1) = D r (t + 1) → g = r ∧ h = t := by
  induction h with
  | zero =>
    intro g r t hg hr he
    cases t with
    | zero =>
      refine ⟨?_, rfl⟩
      by_contra h
      rcases lt_or_gt_of_ne h with hgr | hrg
      · exact (start_strict g r hg hgr).ne he
      · exact (start_strict r g hr hrg).ne he.symm
    | succ t =>
      rw [d_step r (t + 1) (by omega)] at he
      exact False.elim (start_not_step g _ (by have := d_ge r t; omega) he.symm)
  | succ h ih =>
    intro g r t hg hr he
    cases t with
    | zero =>
      rw [d_step g (h + 1) (by omega)] at he
      exact False.elim (start_not_step r _ (by have := d_ge g h; omega) he)
    | succ t =>
      rw [d_step g (h + 1) (by omega), d_step r (t + 1) (by omega)] at he
      obtain ⟨rfl, rfl⟩ := ih g r t hg hr (f_strict.injective he)
      exact ⟨rfl, rfl⟩

private theorem interspersed (g r : ℕ) (hg : 1 ≤ g) (hgr : g < r) :
    ∃ h : ℕ, 1 ≤ h ∧
      ∀ t : ℕ, D g (h + t) < D r (1 + t) ∧ D r (1 + t) < D g (h + t + 1) := by
  classical
  have he : ∃ h : ℕ, D r 1 < D g (h + 1) := ⟨D r 1, by have := d_ge g (D r 1); omega⟩
  let h := Nat.find he
  have hright : D r 1 < D g (h + 1) := Nat.find_spec he
  have hpos : 1 ≤ h := by
    by_contra! hh
    have hz : h = 0 := by omega
    rw [hz] at hright
    exact (start_strict g r hg hgr).asymm hright
  have hleft : D g h < D r 1 := by
    have hle := le_of_not_gt (Nat.find_min he (show h - 1 < h by omega))
    rw [Nat.sub_add_cancel hpos] at hle
    exact lt_of_le_of_ne hle ((start_least r).1.2 g hg hgr h hpos)
  refine ⟨h, hpos, fun t => ?_⟩
  induction t with
  | zero => exact ⟨hleft, hright⟩
  | succ t ih =>
    have h₁ := f_strict ih.1
    have h₂ := f_strict ih.2
    rw [← d_step g (h + t) (by omega), ← d_step r (1 + t) (by omega)] at h₁
    rw [← d_step r (1 + t) (by omega), ← d_step g (h + t + 1) (by omega)] at h₂
    exact ⟨h₁, h₂⟩

/-! The two components of the Pell update preserve the value of k. -/

private noncomputable def m (n : ℕ) : ℤ := 2 * (a n + 1) - (n : ℤ)

private noncomputable def k (n : ℕ) : ℤ := (a n + 1) ^ 2 - (a n + 1) * (n : ℤ) - 3 * (n : ℤ) ^ 2

private theorem k_identity (n : ℕ) : 4 * k n = m n ^ 2 - 13 * (n : ℤ) ^ 2 := by
  unfold k m
  ring

private theorem k_step (n : ℕ) : k (f n) = k n := by
  have hm : 2 * m (f n) = 11 * m n + 39 * (n : ℤ) := by
    unfold m
    rw [a_step, f_linear]
    ring
  have hf : 2 * (f n : ℤ) = 3 * m n + 11 * (n : ℤ) := by
    rw [f_linear]
    unfold m
    ring
  have e₁ := congrArg (fun z : ℤ => z ^ 2) hm
  have e₂ := congrArg (fun z : ℤ => z ^ 2) hf
  nlinarith only [k_identity (f n), k_identity n, e₁, e₂]

private theorem positive_solution (n : ℕ) (hn : 0 < n) :
    0 < k n ∧ 0 < m n - k n - 1 := by
  have hnr : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set x := Real.sqrt 13 * (n : ℝ) with hx
  have hx0 : 0 ≤ x := mul_nonneg (Real.sqrt_nonneg _) hnr
  have hxs : x ^ 2 = 13 * (n : ℝ) ^ 2 := by
    rw [hx, mul_pow, Real.sq_sqrt (by norm_num)]
  have hfloor₁ : (a n : ℝ) ≤ alpha * (n : ℝ) := Int.floor_le _
  have hfloor₂ : alpha * (n : ℝ) < (a n : ℝ) + 1 := Int.lt_floor_add_one _
  have hm : (m n : ℝ) = 2 * ((a n : ℝ) + 1) - (n : ℝ) := by simp [m]
  have hax : 2 * (alpha * (n : ℝ)) = (n : ℝ) + x := by
    rw [hx, alpha]
    ring
  have hml : (m n : ℝ) - 2 < x := by
    have hle : (m n : ℝ) - 2 ≤ x := by linarith
    apply lt_of_le_of_ne hle
    intro he
    have hirr : Irrational x := irrational_mul_natCast_iff.mpr
      ⟨hn.ne', by simpa using (show Nat.Prime 13 by norm_num).irrational_sqrt⟩
    exact hirr.ne_int (m n - 2) (by push_cast; exact he.symm)
  have hmu : x < (m n : ℝ) := by linarith
  have hml0 : 0 ≤ (m n : ℝ) - 2 := by
    have ha : (n : ℤ) ≤ a n := Int.le_floor.mpr (by
      push_cast
      nlinarith [mul_nonneg (show 0 ≤ alpha - 1 by linarith [alpha_bounds.1]) hnr])
    have har : (n : ℝ) ≤ (a n : ℝ) := by exact_mod_cast ha
    linarith
  have hk : 4 * (k n : ℝ) = (m n : ℝ) ^ 2 - 13 * (n : ℝ) ^ 2 := by
    exact_mod_cast k_identity n
  have hsl := (sq_lt_sq₀ hml0 hx0).2 hml
  have hsu := (sq_lt_sq₀ hx0 (hx0.trans hmu.le)).2 hmu
  have hkpos : 0 < (k n : ℝ) := by linarith
  have hjpos : 0 < (m n : ℝ) - (k n : ℝ) - 1 := by nlinarith only [hsl, hk, hxs]
  exact ⟨by exact_mod_cast hkpos, by exact_mod_cast hjpos⟩

private theorem d_k (g h : ℕ) : k (D g (h + 1)) = k (D g 1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [d_step g (h + 1) (by omega), k_step, ih]

private theorem row_fixed_k (g : ℕ) :
    ∃ k : ℤ, 0 < k ∧ ∀ h : ℕ, 1 ≤ h → ∃ j : ℤ, 0 < j ∧
      (j + k + 1) ^ 2 - 4 * k = 13 * (D g h : ℤ) ^ 2 := by
  refine ⟨k (D g 1), (positive_solution _ (start_pos g)).1, fun h hh => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, h = t + 1 := ⟨h - 1, by omega⟩
  let n := D g (t + 1)
  have hn : 0 < n := by
    have := d_ge g t
    dsimp [n]
    omega
  rw [← d_k g t]
  refine ⟨m n - k n - 1, (positive_solution n hn).2, ?_⟩
  rw [show m n - k n - 1 + k n + 1 = m n by ring]
  linarith only [k_identity n]

end OMA.P_oeis_a120863

open OMA.S_oeis_a120863 OMA.P_oeis_a120863

theorem OMA.solution : type_of% @OMA.S_oeis_a120863.main := by
  refine ⟨?_, fun g _ => start_least g, ?_, interspersed, fun g _ => row_fixed_k g⟩
  · apply le_antisymm _ (start_pos 1)
    exact (start_least 1).2 ⟨by omega, fun r hr hr' => by omega⟩
  · intro n hn
    obtain ⟨g, h, hg, hh, he⟩ := in_array n hn
    refine ⟨(g, h), ⟨hg, hh, he⟩, ?_⟩
    rintro ⟨r, t⟩ ⟨hr, ht, he'⟩
    obtain ⟨h, rfl⟩ : ∃ h' : ℕ, h = h' + 1 := ⟨h - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t' : ℕ, t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨rfl, rfl⟩ := indices_unique h g r t hg hr (he.trans he'.symm)
    rfl
