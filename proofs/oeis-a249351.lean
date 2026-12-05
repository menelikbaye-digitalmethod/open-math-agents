import OMAStatements.S_oeis_a249351
import Mathlib

open OMA.S_oeis_a249351

namespace Z

theorem tri (k n : ℕ) : k * (k + 1) / 2 ≤ n ↔ k * (k + 1) ≤ 2 * n := by
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
  rw [ht]
  omega

theorem hd (i c : ℕ) (hi : 1 ≤ i) : i * (i + 1) ≤ 2 * (i * c) ↔ i * i < 2 * (i * c) := by
  constructor
  · intro h
    nlinarith
  · intro h
    have h1 : i < 2 * c := Nat.lt_of_mul_lt_mul_left (a := i) (by linarith)
    have h2 := Nat.mul_le_mul_left i (show i + 1 ≤ 2 * c from h1)
    linarith

/-- For `k (k+1)/2 ≤ n`: `k ∣ n - k (k+1)/2` iff `k ∣ n` (`k` odd) or `k ∣ n - k/2` (`k` even). -/
theorem dv (k n : ℕ) (h : k * (k + 1) / 2 ≤ n) :
    k ∣ n - k * (k + 1) / 2 ↔ if k % 2 = 1 then k ∣ n else k ∣ n - k / 2 := by
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' k
  · have e : 2 * r * (2 * r + 1) / 2 = 2 * r * r + r := by
      rw [show 2 * r * (2 * r + 1) = 2 * (2 * r * r + r) from by ring]
      omega
    rw [e] at h ⊢
    rw [if_neg (by omega), show 2 * r / 2 = r from by omega,
      show n - (2 * r * r + r) = n - r - 2 * r * r from by omega]
    exact Nat.dvd_sub_iff_left (by omega) (dvd_mul_right _ _)
  · have e : (2 * r + 1) * (2 * r + 1 + 1) / 2 = (2 * r + 1) * (r + 1) := by
      rw [show (2 * r + 1) * (2 * r + 1 + 1) = 2 * ((2 * r + 1) * (r + 1)) from by ring]
      omega
    rw [e] at h ⊢
    rw [if_pos (by omega)]
    exact Nat.dvd_sub_iff_left h (dvd_mul_right _ _)

theorem P (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).filter (fun k => k * (k + 1) / 2 ≤ n)).filter (fun i => i % 2 = 1 ∧ i ∣ n) =
      n.divisors.filter (fun e => e % 2 = 1 ∧ e * e < 2 * n) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, tri]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, h2⟩, h3, ⟨c, rfl⟩⟩
    exact ⟨⟨Dvd.intro c rfl, by omega⟩, h3, (hd i c h1).mp h2⟩
  · rintro ⟨⟨⟨c, rfl⟩, h0⟩, h3, h4⟩
    have h1 : 1 ≤ i := by omega
    have hc : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · subst h
        omega
      · exact h
    exact ⟨⟨⟨h1, Nat.le_mul_of_pos_right i hc⟩, (hd i c h1).mpr h4⟩, h3, Dvd.intro c rfl⟩

theorem N (j : ℕ) (hj : 1 ≤ j) :
    (((Finset.Icc 1 j).filter (fun k => k * (k + 1) / 2 ≤ j)).filter
      (fun i => i % 2 = 0 ∧ i ∣ (j - i / 2))).card =
      (j.divisors.filter (fun h => ¬ (2 * h ∣ j) ∧ 2 * h * h < j)).card := by
  apply Finset.card_nbij' (fun i => i / 2) (fun h => 2 * h)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, tri] at hi ⊢
    obtain ⟨⟨⟨h1, _⟩, h2⟩, h3, h4⟩ := hi
    obtain ⟨h, rfl⟩ : ∃ h, i = 2 * h := ⟨i / 2, by omega⟩
    have hh : 1 ≤ h := by omega
    rw [show 2 * h / 2 = h by omega] at h4 ⊢
    have hle : h ≤ j := by nlinarith
    obtain ⟨t, ht⟩ := h4
    have hj' : j = h * (2 * t + 1) := by
      have : j = (j - h) + h := by omega
      rw [this, ht]
      ring
    refine ⟨⟨Dvd.intro _ hj'.symm, by omega⟩, ?_, by nlinarith⟩
    rintro ⟨s, hs⟩
    have : h * (2 * t + 1) = h * (2 * s) := by rw [← hj', hs]; ring
    have := Nat.eq_of_mul_eq_mul_left hh this
    omega
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, tri] at hh ⊢
    obtain ⟨⟨⟨c, rfl⟩, h0⟩, h3, h4⟩ := hh
    have hh1 : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos h with h' | h'
      · subst h'; simp at h0
      · exact h'
    have hc : 2 * h < c := by
      have : h * (2 * h) < h * c := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' c
    · exfalso
      apply h3
      exact ⟨t, by rw [ht]; ring⟩
    · refine ⟨⟨⟨by omega, by nlinarith⟩, by nlinarith⟩, by omega, ?_⟩
      rw [show 2 * h / 2 = h by omega]
      refine ⟨t, ?_⟩
      rw [ht]
      have : h * (2 * t + 1) = 2 * h * t + h := by ring
      omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter] at hi
    show 2 * (i / 2) = i
    omega
  · intro h _
    show 2 * h / 2 = h
    omega

theorem E (j : ℕ) :
    (j.divisors.filter (fun h => 2 * h ∣ j ∧ 2 * h * h < j)).card =
      (j.divisors.filter (fun e => e % 2 = 0 ∧ e * e < 2 * j)).card := by
  apply Finset.card_nbij' (fun h => 2 * h) (fun e => e / 2)
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hh ⊢
    obtain ⟨⟨_, h0⟩, h3, h4⟩ := hh
    exact ⟨⟨h3, h0⟩, by omega, by nlinarith⟩
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at he ⊢
    obtain ⟨⟨h1, h0⟩, h3, h4⟩ := he
    obtain ⟨h, rfl⟩ : ∃ h, e = 2 * h := ⟨e / 2, by omega⟩
    rw [show 2 * h / 2 = h by omega]
    exact ⟨⟨dvd_trans (Dvd.intro_left 2 rfl) h1, h0⟩, h1, by nlinarith⟩
  · intro h _
    show 2 * h / 2 = h
    omega
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter] at he
    show 2 * (e / 2) = e
    omega

theorem md (j : ℕ) :
    A067742 j = (j.divisors.filter (fun d => j ≤ 2 * (d * d) ∧ d * d < 2 * j)).card := by
  unfold A067742
  congr 1
  apply Finset.filter_congr
  intro d _
  rw [Real.sqrt_le_left (by positivity), Real.lt_sqrt (by positivity), div_le_iff₀ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast (by linarith : (j : ℝ) ≤ 2 * ((d : ℝ) * d)), by exact_mod_cast (by linarith : (d : ℝ) * d < 2 * j)⟩
  · rintro ⟨h1, h2⟩
    have h1' : (j : ℝ) ≤ 2 * ((d : ℝ) * d) := by exact_mod_cast h1
    have h2' : (d : ℝ) * d < 2 * j := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩

/-- The signed count over the legs is the number of middle divisors. -/
theorem core (j : ℕ) (hn : 1 ≤ j) :
    ∑ k ∈ (Finset.Icc 1 j).filter (fun k => k * (k + 1) / 2 ≤ j),
      (-1 : ℤ) ^ (k + 1) * (if k ∣ j - k * (k + 1) / 2 then 1 else 0) =
    ((j.divisors.filter (fun d => j ≤ 2 * (d * d) ∧ d * d < 2 * j)).card : ℤ) := by
  have ht : ∀ k ∈ (Finset.Icc 1 j).filter (fun k => k * (k + 1) / 2 ≤ j),
      (-1 : ℤ) ^ (k + 1) * (if k ∣ j - k * (k + 1) / 2 then 1 else 0) =
        (if k % 2 = 1 ∧ k ∣ j then (1 : ℤ) else 0) - (if k % 2 = 0 ∧ k ∣ j - k / 2 then 1 else 0) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have hv := dv k j hk.2
    by_cases h1 : k % 2 = 1
    · have c0 : ¬ (k % 2 = 0 ∧ k ∣ j - k / 2) := fun h => by omega
      rw [if_pos h1] at hv
      rw [if_congr hv rfl rfl, Even.neg_one_pow (by rw [Nat.even_add_one, Nat.not_even_iff]; exact h1),
        if_neg c0, sub_zero, one_mul]
      by_cases hd : k ∣ j
      · have c1 : k % 2 = 1 ∧ k ∣ j := ⟨h1, hd⟩
        rw [if_pos hd, if_pos c1]
      · have c1 : ¬ (k % 2 = 1 ∧ k ∣ j) := fun h => hd h.2
        rw [if_neg hd, if_neg c1]
    · have h0 : k % 2 = 0 := by omega
      have c1 : ¬ (k % 2 = 1 ∧ k ∣ j) := fun h => h1 h.1
      rw [if_neg h1] at hv
      rw [if_congr hv rfl rfl, Odd.neg_one_pow (by rw [Nat.odd_add_one, Nat.not_odd_iff]; exact h0),
        if_neg c1, zero_sub]
      by_cases hd : k ∣ j - k / 2
      · have c0 : k % 2 = 0 ∧ k ∣ j - k / 2 := ⟨h0, hd⟩
        rw [if_pos hd, if_pos c0]
        norm_num
      · have c0 : ¬ (k % 2 = 0 ∧ k ∣ j - k / 2) := fun h => hd h.2
        rw [if_neg hd, if_neg c0]
        norm_num
  rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
    P j hn, N j hn]
  have hS := Finset.card_filter_add_card_filter_not (s := j.divisors.filter (fun e => e * e < 2 * j))
    (fun e => 2 * e * e < j)
  have hS2 := Finset.card_filter_add_card_filter_not (s := j.divisors.filter (fun e => e * e < 2 * j))
    (fun e => e % 2 = 0)
  have hT := Finset.card_filter_add_card_filter_not (s := j.divisors.filter (fun e => 2 * e * e < j))
    (fun e => 2 * e ∣ j)
  rw [Finset.filter_filter, Finset.filter_filter] at hS hS2 hT
  have e1 : j.divisors.filter (fun e => e * e < 2 * j ∧ 2 * e * e < j) =
      j.divisors.filter (fun e => 2 * e * e < j) :=
    Finset.filter_congr (fun e _ => ⟨fun h => h.2, fun h => ⟨by nlinarith, h⟩⟩)
  have e2 : j.divisors.filter (fun e => e * e < 2 * j ∧ ¬ (2 * e * e < j)) =
      j.divisors.filter (fun d => j ≤ 2 * (d * d) ∧ d * d < 2 * j) :=
    Finset.filter_congr (fun e _ => ⟨fun h => ⟨by nlinarith [h.2], h.1⟩, fun h => ⟨h.2, by nlinarith [h.1]⟩⟩)
  have e3 : j.divisors.filter (fun e => e * e < 2 * j ∧ e % 2 = 0) =
      j.divisors.filter (fun e => e % 2 = 0 ∧ e * e < 2 * j) :=
    Finset.filter_congr (fun e _ => and_comm)
  have e4 : j.divisors.filter (fun e => e * e < 2 * j ∧ ¬ (e % 2 = 0)) =
      j.divisors.filter (fun e => e % 2 = 1 ∧ e * e < 2 * j) :=
    Finset.filter_congr (fun e _ => ⟨fun h => ⟨by omega, h.1⟩, fun h => ⟨h.2, by omega⟩⟩)
  have e5 : j.divisors.filter (fun e => 2 * e * e < j ∧ 2 * e ∣ j) =
      j.divisors.filter (fun h => 2 * h ∣ j ∧ 2 * h * h < j) :=
    Finset.filter_congr (fun e _ => and_comm)
  have e6 : j.divisors.filter (fun e => 2 * e * e < j ∧ ¬ (2 * e ∣ j)) =
      j.divisors.filter (fun h => ¬ (2 * h ∣ j) ∧ 2 * h * h < j) :=
    Finset.filter_congr (fun e _ => and_comm)
  rw [e1, e2] at hS
  rw [e3, e4] at hS2
  rw [e5, e6] at hT
  have hE := E j
  push_cast
  omega

theorem r (n k : ℕ) : k ≤ A003056 n ↔ k * (k + 1) / 2 ≤ n := by
  unfold A003056
  have mono : ∀ a b : ℕ, a ≤ b → a * (a + 1) / 2 ≤ b * (b + 1) / 2 := fun a b h =>
    Nat.div_le_div_right (Nat.mul_le_mul h (by omega))
  constructor
  · intro h
    have h0 : Nat.findGreatest (fun k => k * (k + 1) / 2 ≤ n) n *
        (Nat.findGreatest (fun k => k * (k + 1) / 2 ≤ n) n + 1) / 2 ≤ n :=
      Nat.findGreatest_spec (P := fun k => k * (k + 1) / 2 ≤ n) (Nat.zero_le n) (by simp)
    exact le_trans (mono _ _ h) h0
  · intro h
    have hk := (tri k n).mp h
    exact Nat.le_findGreatest (by nlinarith) h

theorem S1 (m : ℕ) : S m 1 = m := by
  unfold S
  norm_num
  split_ifs <;> omega

theorem S0 (m k : ℕ) (h : ¬ k ≤ A003056 m) : S m k = 0 := by
  unfold S
  rw [if_neg (fun h' => h ((r m k).mpr h'))]

theorem Sm (m k : ℕ) (hk : 1 ≤ k) : S m (k + 1) ≤ S m k := by
  have h0 : k * (k + 1) / 2 ≤ (k + 1) * (k + 1 + 1) / 2 := Nat.div_le_div_right (by nlinarith)
  unfold S
  by_cases h1 : (k + 1) * (k + 1 + 1) / 2 ≤ m
  · rw [if_pos h1, if_pos (le_trans h0 h1)]
    have := Nat.div_le_div (show m - (k + 1) * (k + 1 + 1) / 2 ≤ m - k * (k + 1) / 2 by omega)
      (show k ≤ k + 1 by omega) (by omega)
    omega
  · rw [if_neg h1]
    exact Nat.zero_le _

theorem tel (m : ℕ) : ∀ c, ∑ j ∈ Finset.range c, leg m (j + 1) + S m (c + 1) = S m 1
  | 0 => by simp
  | c + 1 => by
    rw [Finset.sum_range_succ, ← tel m c]
    have := Sm m (c + 1) (by omega)
    unfold leg
    omega

theorem cntL (L : ℕ → ℕ) (b : Bool) : ∀ c, ((List.range c).flatMap fun j =>
    List.replicate (L j) (j % 2 == 0)).count b = ∑ j ∈ Finset.range c, if (j % 2 == 0) = b then L j else 0
  | 0 => by simp
  | c + 1 => by
    rw [List.range_succ, List.flatMap_append, List.count_append, cntL L b c, Finset.sum_range_succ]
    simp [List.count_replicate]

theorem lenL (L : ℕ → ℕ) : ∀ c, ((List.range c).flatMap fun j =>
    List.replicate (L j) (j % 2 == 0)).length = ∑ j ∈ Finset.range c, L j
  | 0 => by simp
  | c + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, lenL L c, Finset.sum_range_succ]
    simp

def R (m : ℕ) : ℕ := ∑ j ∈ Finset.range (A003056 m), if j % 2 = 0 then leg m (j + 1) else 0

/-- After `m` steps the `m`-th path is at its middle point `(R m, m - (m - R m))`. -/
theorem half (m : ℕ) : pt m m = ((R m : ℤ), (R m : ℤ)) := by
  have ht := tel m (A003056 m)
  rw [S0 m _ (by omega), S1, add_zero] at ht
  have hsplit : ∀ j ∈ Finset.range (A003056 m),
      (if j < A003056 m then leg m (j + 1) else leg m (A003056 m + A003056 m - j)) = leg m (j + 1) :=
    fun j hj => if_pos (Finset.mem_range.mp hj)
  have hl := lenL (fun j => if j < A003056 m then leg m (j + 1) else leg m (A003056 m + A003056 m - j)) (A003056 m)
  have hT := cntL (fun j => if j < A003056 m then leg m (j + 1) else leg m (A003056 m + A003056 m - j)) true (A003056 m)
  have hF := cntL (fun j => if j < A003056 m then leg m (j + 1) else leg m (A003056 m + A003056 m - j)) false (A003056 m)
  beta_reduce at hl hT hF
  rw [Finset.sum_congr rfl hsplit] at hl
  have hRF : ∑ j ∈ Finset.range (A003056 m), (if (j % 2 == 0) = true then
        (if j < A003056 m then leg m (j + 1) else leg m (A003056 m + A003056 m - j)) else 0) = R m ∧
      ∑ j ∈ Finset.range (A003056 m), (if (j % 2 == 0) = false then
        (if j < A003056 m then leg m (j + 1) else leg m (A003056 m + A003056 m - j)) else 0) + R m = m := by
    refine ⟨Finset.sum_congr rfl fun j hj => ?_, Eq.trans ?_ ht⟩
    · rw [hsplit j hj]
      by_cases h : j % 2 = 0 <;> simp [h]
    · rw [R, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hsplit j hj]
      by_cases h : j % 2 = 0 <;> simp [h]
  have := hRF.2
  unfold pt steps
  rw [two_mul, List.range_add, List.flatMap_append, List.take_left' (by rw [hl, ht]), hT, hF, hRF.1]
  refine Prod.ext rfl ?_
  simp only
  omega

/-- The leg sum as an alternating sum of the tails. -/
theorem alt (m : ℕ) : ∀ c, ((∑ j ∈ Finset.range c, if j % 2 = 0 then leg m (j + 1) else 0 : ℕ) : ℤ) =
    ∑ j ∈ Finset.range c, (-1 : ℤ) ^ j * (S m (j + 1) : ℤ) - (if c % 2 = 1 then (S m (c + 1) : ℤ) else 0)
  | 0 => by simp
  | c + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, alt m c]
    have hm := Sm m (c + 1) (by omega)
    unfold leg
    by_cases h : c % 2 = 0
    · rw [Even.neg_one_pow (Nat.even_iff.mpr h), if_pos h, if_neg (by omega), if_pos (by omega)]
      push_cast [hm]
      ring
    · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), if_neg h, if_pos (by omega), if_neg (by omega)]
      push_cast
      ring

theorem RE (m N : ℕ) (hN : A003056 m ≤ N) :
    (R m : ℤ) = ∑ j ∈ Finset.range N, (-1 : ℤ) ^ j * (S m (j + 1) : ℤ) := by
  unfold R
  rw [alt, S0 m _ (by omega), Nat.cast_zero, ite_self, sub_zero]
  obtain ⟨d, rfl⟩ : ∃ d, N = A003056 m + d := ⟨N - A003056 m, by omega⟩
  rw [Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range d)
    (fun j _ => by rw [S0 m _ (by omega)]; simp), add_zero]

theorem dS (m k : ℕ) (hk : 1 ≤ k) : (S (m + 1) k : ℤ) - S m k =
    if k * (k + 1) / 2 ≤ m + 1 ∧ k ∣ m + 1 - k * (k + 1) / 2 then 1 else 0 := by
  unfold S
  by_cases c : k * (k + 1) / 2 ≤ m
  · rw [if_pos (show k * (k + 1) / 2 ≤ m + 1 by omega), if_pos c,
      show m + 1 - k * (k + 1) / 2 = m - k * (k + 1) / 2 + 1 from by omega, Nat.succ_div]
    split_ifs with h1 h2 <;> first | omega | (push_cast; ring)
  · rw [if_neg c]
    by_cases c' : k * (k + 1) / 2 ≤ m + 1
    · rw [if_pos c', if_pos ⟨c', by rw [show m + 1 - k * (k + 1) / 2 = 0 from by omega]; exact dvd_zero k⟩,
        show m + 1 - k * (k + 1) / 2 = 0 from by omega]
      simp
    · rw [if_neg c', if_neg (fun h => c' h.1)]
      simp

end Z

theorem OMA.solution : type_of% @OMA.S_oeis_a249351.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hc : ∀ q, A003056 q ≤ q := fun q => Nat.findGreatest_le q
  unfold T
  rw [Nat.add_sub_cancel, Z.half, Z.half, min_self, Z.RE (m + 1) (m + 1) (hc _), Z.RE m (m + 1) (by
    have := hc m; omega), ← Finset.sum_sub_distrib, Z.md, ← Z.core (m + 1) hn]
  rw [Finset.sum_filter]
  apply Finset.sum_nbij' (fun j => j + 1) (fun k => k - 1)
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Icc] at *
    omega
  · intro k hk
    simp only [Finset.mem_range, Finset.mem_Icc] at *
    omega
  · intro j _
    simp
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    omega
  · intro j _
    rw [← mul_sub, Z.dS m (j + 1) (by omega)]
    by_cases h : (j + 1) * (j + 1 + 1) / 2 ≤ m + 1
    · rw [if_pos h]
      by_cases hd : j + 1 ∣ m + 1 - (j + 1) * (j + 1 + 1) / 2
      · rw [if_pos ⟨h, hd⟩, if_pos hd, pow_succ, pow_succ]
        ring
      · rw [if_neg (fun h' => hd h'.2), if_neg hd]
        ring
    · rw [if_neg h, if_neg (fun h' => h h'.1)]
      ring
