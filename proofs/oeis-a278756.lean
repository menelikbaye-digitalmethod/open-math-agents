import OMAStatements.S_oeis_a278756
import Mathlib

namespace OMA.S_oeis_a278756

open PowerSeries

def E (m : ℤ) (i j : ℤ) : Bool :=
  if (j = 0 ∧ -m ≤ i ∧ i ≤ m) ∨ (i = 0 ∧ -m ≤ j ∧ j ≤ m) ∨ (-1 ≤ i ∧ i ≤ 1 ∧ -1 ≤ j ∧ j ≤ 1)
  then true else false

def O (m : ℤ) (i j : ℤ) : Bool :=
  if (-1 ≤ i ∧ i ≤ 1 ∧ -m ≤ j ∧ j ≤ m) ∨ (-1 ≤ j ∧ j ≤ 1 ∧ -m ≤ i ∧ i ≤ m) ∨
    (j = 0 ∧ (i = m + 1 ∨ i = -m - 1)) ∨ (i = 0 ∧ (j = m + 1 ∨ j = -m - 1))
  then false else true

lemma cls (m i : ℤ) (hm : 2 ≤ m) :
    i ≤ -m-3 ∨ i = -m-2 ∨ i = -m-1 ∨ i = -m ∨ (-m+1 ≤ i ∧ i ≤ -2) ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨
    (2 ≤ i ∧ i ≤ m-1) ∨ i = m ∨ i = m+1 ∨ i = m+2 ∨ m+3 ≤ i := by omega

lemma stepEO (m : ℤ) (hm : 2 ≤ m) (i j : ℤ) :
    (65 : ℕ).testBit ((E m i j).toNat + 2 * ((E m (i + 1) j).toNat +
      (E m (i - 1) j).toNat + (E m i (j + 1)).toNat + (E m i (j - 1)).toNat)) = O m i j := by
  rcases cls m i hm with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1 <;>
  rcases cls m j hm with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2|h2|h2|h2 <;>
  (simp (disch := omega) only [E, O, if_pos, if_neg]; (try decide); (try (split_ifs <;> first | omega | decide)))

lemma stepOE (m : ℤ) (hm : 2 ≤ m) (i j : ℤ) :
    (65 : ℕ).testBit ((O m i j).toNat + 2 * ((O m (i + 1) j).toNat +
      (O m (i - 1) j).toNat + (O m i (j + 1)).toNat + (O m i (j - 1)).toNat)) = E (m + 1) i j := by
  rcases cls m i hm with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1 <;>
  rcases cls m j hm with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2|h2|h2|h2 <;>
  (simp (disch := omega) only [E, O, if_pos, if_neg]; (try decide); (try (split_ifs <;> first | omega | decide)))

lemma cell_succ (t : ℕ) (i j : ℤ) : cell 65 (t + 1) i j =
    (65 : ℕ).testBit ((cell 65 t i j).toNat + 2 * ((cell 65 t (i + 1) j).toNat +
      (cell 65 t (i - 1) j).toNat + (cell 65 t i (j + 1)).toNat + (cell 65 t i (j - 1)).toNat)) := rfl

lemma far : ∀ t : ℕ, ∀ i j : ℤ, (t : ℤ) < (max i (-i) + max j (-j)) → cell 65 t i j = decide (t % 2 = 1) := by
  intro t
  induction t with
  | zero =>
    intro i j h
    simp only [cell, Nat.zero_mod, Nat.zero_ne_one, decide_false, decide_eq_false_iff_not]
    omega
  | succ t ih =>
    intro i j h
    rw [cell_succ, ih i j (by push_cast at h; omega), ih (i + 1) j (by push_cast at h; omega),
      ih (i - 1) j (by push_cast at h; omega), ih i (j + 1) (by push_cast at h; omega),
      ih i (j - 1) (by push_cast at h; omega)]
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h0
    · have : (t + 1) % 2 = 1 := by omega
      simp [h0, this] <;> decide
    · have : (t + 1) % 2 = 0 := by omega
      simp [h0, this] <;> decide

lemma cell5 : cell 65 5 = O 2 := by
  funext i j
  by_cases hw : -5 ≤ i ∧ i ≤ 5 ∧ -5 ≤ j ∧ j ≤ 5
  · obtain ⟨h1, h2, h3, h4⟩ := hw
    interval_cases i <;> interval_cases j <;> decide +kernel
  · rw [far 5 i j (by omega)]
    simp only [O]
    rw [if_neg (by omega)]
    decide

lemma cell_pat (k : ℕ) : cell 65 (2 * k + 5) = O ((k : ℤ) + 2) ∧ cell 65 (2 * k + 6) = E ((k : ℤ) + 3) := by
  induction k with
  | zero =>
    have h5 : cell 65 5 = O 2 := cell5
    have h6 : cell 65 6 = E 3 := by
      funext i j
      rw [cell_succ, h5]
      have := stepOE 2 (by norm_num) i j
      norm_num at this ⊢
      exact this
    exact ⟨by simpa using h5, by simpa using h6⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : cell 65 (2 * (k + 1) + 5) = O (((k + 1 : ℕ) : ℤ) + 2) := by
      funext i j
      have e : 2 * (k + 1) + 5 = (2 * k + 6) + 1 := by ring
      rw [e, cell_succ, h2]
      have := stepEO ((k : ℤ) + 3) (by omega) i j
      rw [this]
      push_cast
      simp only [O]
      congr 1
    refine ⟨h3, ?_⟩
    funext i j
    have e : 2 * (k + 1) + 6 = (2 * (k + 1) + 5) + 1 := by ring
    rw [e, cell_succ, h3]
    have := stepOE (((k + 1 : ℕ) : ℤ) + 2) (by omega) i j
    rw [this]
    push_cast
    try ring_nf

lemma sumlt (n c : ℕ) (g : ℕ → ℤ) (hc : c ≤ n + 1) :
    ∑ k ∈ Finset.range (n + 1), (if k < c then g k else 0) = ∑ k ∈ Finset.range c, g k := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext k; simp; omega

lemma geomtail (n c : ℕ) (hc : c ≤ n + 1) :
    ∑ k ∈ Finset.range c, (2 : ℤ) ^ (n - k) = 2 ^ (n + 1) - 2 ^ (n + 1 - c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    obtain ⟨d, hd⟩ : ∃ d, n = c + d := ⟨n - c, by omega⟩
    subst hd
    have e1 : c + d - c = d := by omega
    have e2 : c + d + 1 - c = d + 1 := by omega
    have e3 : c + d + 1 - (c + 1) = d := by omega
    rw [e1, e2, e3]; ring

lemma aEven (p : ℕ) (hp : 3 ≤ p) : a (2 * p) = 2 ^ (2 * p + 1) - 2 ^ p := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  have e : 2 * (k + 3) = 2 * k + 6 := by ring
  unfold a
  rw [e, (cell_pat k).2]
  have h : ∀ x : ℕ, (if E ((k : ℤ) + 3) (x : ℤ) 0 = true then (2 : ℤ) ^ (2 * k + 6 - x) else 0) =
      if x < k + 4 then (2 : ℤ) ^ (2 * k + 6 - x) else 0 := by
    intro x
    have hE : E ((k : ℤ) + 3) (x : ℤ) 0 = true ↔ x < k + 4 := by
      simp only [E]; split_ifs with hc <;> (try simp only [true_and] at hc)
      · exact ⟨fun _ => by omega, fun _ => rfl⟩
      · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
    exact if_congr hE rfl rfl
  simp only [h]
  rw [sumlt _ _ (fun x => (2 : ℤ) ^ (2 * k + 6 - x)) (by omega), geomtail _ _ (by omega)]
  have e2 : 2 * k + 6 + 1 - (k + 4) = k + 3 := by omega
  rw [e2]

lemma aOdd (p : ℕ) (hp : 2 ≤ p) : a (2 * p + 1) = 2 ^ p - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  have e : 2 * (k + 2) + 1 = 2 * k + 5 := by ring
  unfold a
  rw [e, (cell_pat k).1]
  have h : ∀ x : ℕ, (if O ((k : ℤ) + 2) (x : ℤ) 0 = true then (2 : ℤ) ^ (2 * k + 5 - x) else 0) =
      (2 : ℤ) ^ (2 * k + 5 - x) - if x < k + 4 then (2 : ℤ) ^ (2 * k + 5 - x) else 0 := by
    intro x
    have hO : O ((k : ℤ) + 2) (x : ℤ) 0 = true ↔ ¬ x < k + 4 := by
      simp only [O]; split_ifs with hc <;> (try simp only [true_and] at hc)
      · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
      · exact ⟨fun _ => by omega, fun _ => rfl⟩
    by_cases hx : x < k + 4
    · rw [if_pos hx, if_neg (fun h => (hO.1 h) hx)]; simp
    · rw [if_neg hx, if_pos (hO.2 hx)]; simp
  simp only [h]
  rw [Finset.sum_sub_distrib, sumlt _ _ (fun x => (2 : ℤ) ^ (2 * k + 5 - x)) (by omega),
    geomtail _ _ (by omega), geomtail _ _ (by omega)]
  have e2 : 2 * k + 5 + 1 - (k + 4) = k + 2 := by omega
  rw [e2]
  have e3 : 2 * k + 5 + 1 - (2 * k + 5 + 1) = 0 := by omega
  rw [e3]
  have : (2 : ℤ) ^ (2 * k + 5 + 1) - 2 ^ 0 - (2 ^ (2 * k + 5 + 1) - 2 ^ (k + 2)) = 2 ^ (k + 2) - 1 := by ring
  exact this

lemma a_vals : a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 6 ∧ a 3 = 1 ∧ a 4 = 28 ∧ a 5 = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma aEvenAll (p : ℕ) : a (2 * p) = 2 ^ (2 * p + 1) - 2 ^ p := by
  by_cases h : 3 ≤ p
  · exact aEven p h
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := a_vals
    interval_cases p
    · simpa using h0
    · simpa using h2
    · simpa using h4

lemma aOddAll (p : ℕ) : a (2 * p + 1) = 2 ^ p - 1 := by
  by_cases h : 2 ≤ p
  · exact aOdd p h
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := a_vals
    interval_cases p
    · simpa using h1
    · simpa using h3

lemma a_rec (m : ℕ) : (a (m + 6) : ℚ) = 7 * a (m + 4) - 14 * a (m + 2) + 8 * a m := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · have e1 : 2 * q + 6 = 2 * (q + 3) := by ring
    have e2 : 2 * q + 4 = 2 * (q + 2) := by ring
    have e3 : 2 * q + 2 = 2 * (q + 1) := by ring
    rw [e1, e2, e3, aEvenAll, aEvenAll, aEvenAll, aEvenAll]
    push_cast
    ring
  · have e1 : 2 * q + 1 + 6 = 2 * (q + 3) + 1 := by ring
    have e2 : 2 * q + 1 + 4 = 2 * (q + 2) + 1 := by ring
    have e3 : 2 * q + 1 + 2 = 2 * (q + 1) + 1 := by ring
    rw [e1, e2, e3, aOddAll, aOddAll, aOddAll, aOddAll]
    push_cast
    ring

theorem coeff_eq (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk (fun n => (a n : ℚ)) * (8 * X ^ 6 - 14 * X ^ 4 + 7 * X ^ 2 - 1 : PowerSeries ℚ)) =
      PowerSeries.coeff n (4 * X ^ 5 - X ^ 3 + X ^ 2 - 1 : PowerSeries ℚ) := by
  have e : (8 * X ^ 6 - 14 * X ^ 4 + 7 * X ^ 2 - 1 : PowerSeries ℚ) =
      C 8 * X ^ 6 - C 14 * X ^ 4 + C 7 * X ^ 2 - C 1 * X ^ 0 := by
    simp only [map_one, map_ofNat]; ring
  have e2 : (4 * X ^ 5 - X ^ 3 + X ^ 2 - 1 : PowerSeries ℚ) =
      C 4 * X ^ 5 - C 1 * X ^ 3 + C 1 * X ^ 2 - C 1 * X ^ 0 := by
    simp only [map_one, map_ofNat]; ring
  rw [e, e2, mul_comm]
  simp only [sub_mul, add_mul, mul_assoc, map_sub, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, coeff_mk, one_mul, map_one,
    PowerSeries.coeff_one]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := a_vals
  by_cases hn : n < 6
  · interval_cases n <;> simp [h0, h1, h2, h3, h4, h5] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have := a_rec m
    simp
    linarith

end OMA.S_oeis_a278756

theorem OMA.solution : type_of% @OMA.S_oeis_a278756.main := by
  refine ⟨fun n hn => ?_, PowerSeries.ext OMA.S_oeis_a278756.coeff_eq⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have := OMA.S_oeis_a278756.a_rec m
  simpa using this
