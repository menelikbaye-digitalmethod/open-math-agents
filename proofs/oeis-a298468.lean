import OMAStatements.S_oeis_a298468
import Mathlib

open OMA.S_oeis_a298468

def a298_E (s : ℕ) : ℕ := if padicValNat 2 s % 2 = 1 then 1 else 0

def a298_B (j : ℕ) : ℕ := 5 * j + 2 - a298_E j

theorem a298_Ele (s : ℕ) : a298_E s ≤ 1 := by
  unfold a298_E; split_ifs <;> omega

theorem a298_Eodd (s : ℕ) : a298_E (2 * s + 1) = 0 := by
  unfold a298_E
  rw [padicValNat.eq_zero_of_not_dvd (by omega)]
  simp

theorem a298_Eeven (s : ℕ) (hs : 1 ≤ s) : a298_E (2 * s) = 1 - a298_E s := by
  unfold a298_E
  rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
  split_ifs <;> omega

theorem a298_Bb (j : ℕ) : 5 * j + 1 ≤ a298_B j ∧ a298_B j ≤ 5 * j + 2 := by
  unfold a298_B; have := a298_Ele j; omega

theorem a298_ln (S : Finset ℕ) (v : ℕ) (hv : 0 < v) (hvS : v ∉ S)
    (hlt : ∀ y, 0 < y → y < v → y ∈ S) : leastNew S = v := by
  unfold leastNew
  rw [Nat.find_eq_iff]
  exact ⟨⟨hv, hvS⟩, fun y hy h => h.2 (hlt y h.1 hy)⟩

theorem a298_succ (n : ℕ) : step (n + 1) =
    ((leastNew (step n).2, leastNew (step n).2 + (step n).1.2.2,
      leastNew (insert (leastNew (step n).2 + (step n).1.2.2) (insert (leastNew (step n).2) (step n).2))),
      insert (leastNew (insert (leastNew (step n).2 + (step n).1.2.2)
        (insert (leastNew (step n).2) (step n).2)))
        (insert (leastNew (step n).2 + (step n).1.2.2) (insert (leastNew (step n).2) (step n).2))) := by
  rfl

def a298_Q (t : ℕ) : Prop := (step (2 * t)).1.2.2 = 5 * t + 3 ∧
  ∀ x, x ∈ (step (2 * t)).2 ↔ (1 ≤ x ∧ x ≤ 5 * t + 3) ∨ ∃ j, t < j ∧ j ≤ 2 * t ∧ x = a298_B j

theorem a298_odd (t : ℕ) (hQ : a298_Q t) : (step (2 * t + 1)).1 = (5 * t + 4, 10 * t + 7, 5 * t + 5) ∧
    ∀ x, x ∈ (step (2 * t + 1)).2 ↔
      (1 ≤ x ∧ x ≤ 5 * t + 5) ∨ ∃ j, t < j ∧ j ≤ 2 * t + 1 ∧ x = a298_B j := by
  obtain ⟨hc, hm⟩ := hQ
  rw [a298_succ, hc]
  generalize (step (2 * t)).2 = S at hm
  have ha : leastNew S = 5 * t + 4 := by
    apply a298_ln _ _ (by omega)
    · rw [hm]
      rintro (h | ⟨j, hj1, _, hj⟩)
      · omega
      · have := a298_Bb j; omega
    · intro y hy1 hy2; rw [hm]; left; omega
  rw [ha]
  have hc' : leastNew (insert (5 * t + 4 + (5 * t + 3)) (insert (5 * t + 4) S)) = 5 * t + 5 := by
    apply a298_ln _ _ (by omega)
    · simp only [Finset.mem_insert, hm]
      rintro (h | h | h | ⟨j, hj1, _, hj⟩)
      · omega
      · omega
      · omega
      · have := a298_Bb j; omega
    · intro y hy1 hy2
      simp only [Finset.mem_insert, hm]
      omega
  rw [hc']
  refine ⟨by ring_nf, ?_⟩
  intro x
  simp only [Finset.mem_insert, hm]
  have hB : a298_B (2 * t + 1) = 10 * t + 7 := by
    unfold a298_B; rw [a298_Eodd]; omega
  constructor
  · rintro (h | h | h | h | ⟨j, hj1, hj2, hj⟩)
    · left; omega
    · right; exact ⟨2 * t + 1, by omega, le_refl _, by omega⟩
    · left; omega
    · left; omega
    · right; exact ⟨j, hj1, by omega, hj⟩
  · rintro (h | ⟨j, hj1, hj2, hj⟩)
    · by_cases h1 : x = 5 * t + 5
      · left; exact h1
      · by_cases h2 : x = 5 * t + 4
        · right; right; left; exact h2
        · right; right; right; left; omega
    · by_cases hj3 : j = 2 * t + 1
      · subst hj3; right; left; omega
      · right; right; right; right; exact ⟨j, hj1, by omega, hj⟩

theorem a298_even (t : ℕ) (hc : (step (2 * t + 1)).1.2.2 = 5 * t + 5)
    (hm : ∀ x, x ∈ (step (2 * t + 1)).2 ↔
      (1 ≤ x ∧ x ≤ 5 * t + 5) ∨ ∃ j, t < j ∧ j ≤ 2 * t + 1 ∧ x = a298_B j) :
    (step (2 * (t + 1))).1.1 = 5 * (t + 1) + 1 + a298_E (t + 1) ∧ a298_Q (t + 1) := by
  rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring]
  unfold a298_Q
  rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring]
  rw [a298_succ, hc]
  generalize (step (2 * t + 1)).2 = S at hm
  have he := a298_Ele (t + 1)
  have hBt : a298_B (t + 1) = 5 * t + 7 - a298_E (t + 1) := by unfold a298_B; omega
  have hBe : a298_B (2 * t + 1 + 1) = 10 * t + 11 + a298_E (t + 1) := by
    unfold a298_B
    rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, a298_Eeven (t + 1) (by omega)]
    omega
  have ha : leastNew S = 5 * t + 6 + a298_E (t + 1) := by
    apply a298_ln _ _ (by omega)
    · rw [hm]
      rintro (h | ⟨j, hj1, _, hj⟩)
      · omega
      · have := a298_Bb j
        by_cases hj3 : j = t + 1
        · subst hj3; omega
        · omega
    · intro y hy1 hy2; rw [hm]
      by_cases hy : y ≤ 5 * t + 5
      · left; omega
      · right; exact ⟨t + 1, by omega, by omega, by omega⟩
  rw [ha]
  have hc' : leastNew (insert (5 * t + 6 + a298_E (t + 1) + (5 * t + 5))
      (insert (5 * t + 6 + a298_E (t + 1)) S)) = 5 * t + 8 := by
    apply a298_ln _ _ (by omega)
    · simp only [Finset.mem_insert, hm]
      rintro (h | h | h | ⟨j, hj1, _, hj⟩)
      · omega
      · omega
      · omega
      · have := a298_Bb j
        by_cases hj3 : j = t + 1
        · subst hj3; omega
        · omega
    · intro y hy1 hy2
      simp only [Finset.mem_insert, hm]
      by_cases hy : y ≤ 5 * t + 5
      · right; right; left; omega
      · by_cases hy' : y = 5 * t + 6 + a298_E (t + 1)
        · right; left; exact hy'
        · right; right; right; exact ⟨t + 1, by omega, by omega, by omega⟩
  rw [hc']
  refine ⟨by ring, by ring, ?_⟩
  intro x
  simp only [Finset.mem_insert, hm]
  constructor
  · rintro (h | h | h | h | ⟨j, hj1, hj2, hj⟩)
    · left; omega
    · right; exact ⟨2 * t + 1 + 1, by omega, by omega, by omega⟩
    · left; omega
    · left; omega
    · by_cases hj3 : j = t + 1
      · subst hj3; left; omega
      · right; exact ⟨j, by omega, by omega, hj⟩
  · rintro (h | ⟨j, hj1, hj2, hj⟩)
    · by_cases h1 : x = 5 * t + 8
      · left; omega
      · by_cases h2 : x ≤ 5 * t + 5
        · right; right; right; left; omega
        · by_cases h3 : x = 5 * t + 6 + a298_E (t + 1)
          · right; right; left; exact h3
          · right; right; right; right; exact ⟨t + 1, by omega, by omega, by omega⟩
    · by_cases hj3 : j = 2 * t + 1 + 1
      · subst hj3; right; left; omega
      · right; right; right; right; exact ⟨j, by omega, by omega, hj⟩

theorem a298_all (t : ℕ) : a298_Q t := by
  induction t with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro x
    show x ∈ ({1, 2, 3} : Finset ℕ) ↔ _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  | succ t ih =>
    obtain ⟨h1, h2⟩ := a298_odd t ih
    exact (a298_even t (by rw [h1]) h2).2

theorem OMA.solution : type_of% @OMA.S_oeis_a298468.main := by
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    obtain ⟨h1, h2⟩ := a298_odd s (a298_all s)
    have := (a298_even s (by rw [h1]) h2).1
    unfold aa
    rw [this]
    rfl
  · intro t
    unfold aa
    rw [(a298_odd t (a298_all t)).1]
