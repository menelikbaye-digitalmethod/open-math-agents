import OMAStatements.S_mo_424136
import Mathlib

-- Problem: partitions into at most two parts vs. parts of size at most two (MathOverflow 424136)
-- Both sets have exactly ⌊n/2⌋ + 1 elements: the first is parametrized by the smaller part
-- j ∈ [0, n/2] ({n - j, j}), the second by the number j ∈ [0, n/2] of parts equal to 2.

namespace OMA.P424136

/-- Parts `2` repeated `j` times and `1` repeated `n - 2j` times (with `j` capped at `n/2`). -/
def Q (n j : ℕ) : n.Partition where
  parts := Multiset.replicate (min j (n / 2)) 2 + Multiset.replicate (n - 2 * min j (n / 2)) 1
  parts_pos := by
    intro i hi
    rw [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate] at hi
    rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul,
      smul_eq_mul]
    have : min j (n / 2) ≤ n / 2 := min_le_right _ _
    omega

/-- The partition `{n - j, j}` (with `j` capped at `n/2`, zero parts removed). -/
def P2 (n j : ℕ) : n.Partition where
  parts := if min j (n / 2) = 0 then (if n = 0 then 0 else {n})
    else {n - min j (n / 2), min j (n / 2)}
  parts_pos := by
    intro i hi
    have h1 : min j (n / 2) ≤ n / 2 := min_le_right _ _
    split_ifs at hi with h h'
    · simp at hi
    · rw [Multiset.mem_singleton] at hi; omega
    · rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi; omega
  parts_sum := by
    have h1 : min j (n / 2) ≤ n / 2 := min_le_right _ _
    split_ifs with h h'
    · simp [h']
    · simp
    · rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]; omega

theorem Q_count (n j : ℕ) : (Q n j).parts.count 2 = min j (n / 2) := by
  simp [Q, Multiset.count_replicate]

theorem P2_sq (n j : ℕ) (hj : j ≤ n / 2) :
    ((P2 n j).parts.map (fun x => x ^ 2)).sum = (n - j) ^ 2 + j ^ 2 := by
  have hm : min j (n / 2) = j := min_eq_left hj
  simp only [P2, hm]
  split_ifs with h h'
  · subst h; subst h'; simp
  · subst h; simp
  · simp

theorem A_eq (n : ℕ) :
    Finset.univ.filter (fun p : n.Partition => Multiset.card p.parts ≤ 2) =
      (Finset.range (n / 2 + 1)).image (P2 n) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hc
    have hsum := p.parts_sum
    have hpos : ∀ i ∈ p.parts, 0 < i := fun i hi => p.parts_pos hi
    interval_cases hcard : Multiset.card p.parts
    · rw [Multiset.card_eq_zero] at hcard
      rw [hcard, Multiset.sum_zero] at hsum
      refine ⟨0, by omega, ?_⟩
      ext1
      simp [P2, hcard, ← hsum]
    · obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 hcard
      rw [ha, Multiset.sum_singleton] at hsum
      have ha0 := hpos a (by rw [ha]; exact Multiset.mem_singleton_self a)
      refine ⟨0, by omega, ?_⟩
      ext1
      simp only [P2, Nat.zero_min, if_true]
      rw [if_neg (by omega), ha, hsum]
    · obtain ⟨a, c, hac⟩ := Multiset.card_eq_two.1 hcard
      rw [hac, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
      have ha0 := hpos a (by rw [hac]; simp)
      have hc0 := hpos c (by rw [hac]; simp)
      refine ⟨min a c, by omega, ?_⟩
      ext1
      have hm : min (min a c) (n / 2) = min a c := min_eq_left (by omega)
      simp only [P2, hm]
      rw [if_neg (by omega), hac]
      rcases le_total a c with h | h
      · rw [min_eq_left h, show n - a = c by omega, Multiset.pair_comm]
      · rw [min_eq_right h, show n - c = a by omega]
  · rintro ⟨j, -, rfl⟩
    simp only [P2]
    split_ifs <;> simp

theorem B_eq (n : ℕ) :
    Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ 2) =
      (Finset.range (n / 2 + 1)).image (Q n) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hle
    have hpos : ∀ i ∈ p.parts, 0 < i := fun i hi => p.parts_pos hi
    set j := p.parts.count 2
    set m := p.parts.count 1
    have hdec : p.parts = Multiset.replicate j 2 + Multiset.replicate m 1 := by
      ext a
      rw [Multiset.count_add]
      by_cases h2 : a = 2
      · subst h2
        simp [Multiset.count_replicate, j]
      · by_cases h1 : a = 1
        · subst h1
          simp [Multiset.count_replicate, m]
        · rw [Multiset.count_eq_zero.2 (fun h => h2 (Multiset.mem_replicate.1 h).2),
            Multiset.count_eq_zero.2 (fun h => h1 (Multiset.mem_replicate.1 h).2),
            Multiset.count_eq_zero.2 (fun ha => by have := hle a ha; have := hpos a ha; omega)]
    have hsum := p.parts_sum
    rw [hdec, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul,
      smul_eq_mul] at hsum
    refine ⟨j, by omega, ?_⟩
    ext1
    have hm : min j (n / 2) = j := min_eq_left (by omega)
    simp only [Q, hm]
    rw [hdec, show n - 2 * j = m by omega]
  · rintro ⟨j, -, rfl⟩
    intro i hi
    simp only [Q, Multiset.mem_add, Multiset.mem_replicate] at hi
    rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num

end OMA.P424136

open OMA.P424136 in
theorem OMA.solution : type_of% @OMA.S_mo_424136.main := by
  intro n
  have hQ : Set.InjOn (Q n) (Finset.range (n / 2 + 1) : Set ℕ) := by
    intro j hj j' hj' h
    simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
    have := congrArg (fun p : n.Partition => p.parts.count 2) h
    simp only [Q_count] at this
    rw [min_eq_left (by omega), min_eq_left (by omega)] at this
    exact this
  have hP : Set.InjOn (P2 n) (Finset.range (n / 2 + 1) : Set ℕ) := by
    intro j hj j' hj' h
    simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
    have e := congrArg (fun p : n.Partition => (p.parts.map (fun x => x ^ 2)).sum) h
    rw [P2_sq n j (by omega), P2_sq n j' (by omega)] at e
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨a, ha⟩ : ∃ a, n = j' + j' + a := ⟨n - 2 * j', by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, j' = j + b + 1 := ⟨j' - j - 1, by omega⟩
      subst ha
      subst hb
      have e2 : (j + b + 1 + (j + b + 1) + a - j) = j + 2 * b + 2 + a := by omega
      have e3 : (j + b + 1 + (j + b + 1) + a - (j + b + 1)) = j + b + 1 + a := by omega
      rw [e2, e3] at e
      nlinarith
    · obtain ⟨a, ha⟩ : ∃ a, n = j + j + a := ⟨n - 2 * j, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, j = j' + b + 1 := ⟨j - j' - 1, by omega⟩
      subst ha
      subst hb
      have e2 : (j' + b + 1 + (j' + b + 1) + a - j') = j' + 2 * b + 2 + a := by omega
      have e3 : (j' + b + 1 + (j' + b + 1) + a - (j' + b + 1)) = j' + b + 1 + a := by omega
      rw [e2, e3] at e
      nlinarith
  rw [A_eq, B_eq, Finset.card_image_of_injOn hP, Finset.card_image_of_injOn hQ]
