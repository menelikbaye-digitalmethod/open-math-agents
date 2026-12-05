import OMAStatements.S_oeis_a163000
import Mathlib

open OMA.S_oeis_a163000

lemma s_even (y : ℕ) : A000120 (2 * y) = A000120 y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · rfl
  unfold A000120
  rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * y)]
  rw [show 2 * y % 2 = 0 by omega, show 2 * y / 2 = y by omega]
  simp

lemma s_odd (y : ℕ) : A000120 (2 * y + 1) = A000120 y + 1 := by
  unfold A000120
  rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * y + 1)]
  rw [show (2 * y + 1) % 2 = 1 by omega, show (2 * y + 1) / 2 = y by omega]
  simp

lemma s_succ : ∀ t : ℕ, A000120 (t + 1) ≤ A000120 t + 1 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.even_or_odd' t with ⟨a, rfl | rfl⟩
    · rw [s_odd, s_even]
    · rw [show 2 * a + 1 + 1 = 2 * (a + 1) by ring, s_even, s_odd]
      have := ih a (by omega); omega

lemma s_sub : ∀ x y : ℕ, A000120 (x + y) ≤ A000120 x + A000120 y := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y
    rcases Nat.even_or_odd' x with ⟨a, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' y with ⟨b, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp [A000120]
      rw [show 2 * a + 2 * b = 2 * (a + b) by ring, s_even, s_even, s_even]
      exact ih a (by omega) b
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp [A000120]
      rw [show 2 * a + (2 * b + 1) = 2 * (a + b) + 1 by ring, s_odd, s_even, s_odd]
      have := ih a (by omega) b; omega
    · rw [show 2 * a + 1 + 2 * b = 2 * (a + b) + 1 by ring, s_odd, s_odd, s_even]
      have := ih a (by omega) b; omega
    · rw [show 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) by ring, s_even, s_odd, s_odd]
      have h1 := ih a (by omega) b
      have h2 := s_succ (a + b)
      omega

lemma split_sum (f : ℕ → ℕ) : ∀ N : ℕ,
    ∑ x ∈ Finset.range (2 * N), f x = ∑ y ∈ Finset.range N, (f (2 * y) + f (2 * y + 1))
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      split_sum f N, Finset.sum_range_succ]
    ring

def F (n j : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun x => A000120 x + A000120 (n - x) = A000120 n + j)).card

def G (m j : ℕ) : ℕ :=
  ((Finset.range m).filter
    (fun y => A000120 y + A000120 (m - 1 - y) + 2 = A000120 m + j)).card

lemma F_odd (m j : ℕ) : F (2 * m + 1) j = 2 * F m j := by
  unfold F
  rw [Finset.card_filter, Finset.card_filter, show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
    split_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  have hy' := Finset.mem_range.1 hy
  rw [show 2 * m + 1 - 2 * y = 2 * (m - y) + 1 by omega,
    show 2 * m + 1 - (2 * y + 1) = 2 * (m - y) by omega]
  simp only [s_odd, s_even]
  have e1 : (A000120 y + (A000120 (m - y) + 1) = A000120 m + 1 + j) ↔
      (A000120 y + A000120 (m - y) = A000120 m + j) := by omega
  have e2 : (A000120 y + 1 + A000120 (m - y) = A000120 m + 1 + j) ↔
      (A000120 y + A000120 (m - y) = A000120 m + j) := by omega
  simp only [e1, e2]
  split_ifs <;> omega

lemma F_even (m j : ℕ) (hm : 1 ≤ m) : F (2 * m) j = F m j + G m j := by
  unfold F G
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.sum_range_succ,
    split_sum, Finset.sum_range_succ]
  have hrest : ∀ y ∈ Finset.range m,
      ((if A000120 (2 * y) + A000120 (2 * m - 2 * y) = A000120 (2 * m) + j then 1 else 0) +
        (if A000120 (2 * y + 1) + A000120 (2 * m - (2 * y + 1)) = A000120 (2 * m) + j
          then 1 else 0)) =
      (if A000120 y + A000120 (m - y) = A000120 m + j then 1 else 0) +
        (if A000120 y + A000120 (m - 1 - y) + 2 = A000120 m + j then 1 else 0) := by
    intro y hy
    have hy' := Finset.mem_range.1 hy
    rw [show 2 * m - 2 * y = 2 * (m - y) by omega,
      show 2 * m - (2 * y + 1) = 2 * (m - 1 - y) + 1 by omega, s_even, s_even, s_even, s_odd,
      s_odd]
    have e : (A000120 y + 1 + (A000120 (m - 1 - y) + 1) = A000120 m + j) ↔
        (A000120 y + A000120 (m - 1 - y) + 2 = A000120 m + j) := by omega
    simp only [e]
  rw [Finset.sum_congr rfl hrest, Finset.sum_add_distrib]
  simp only [s_even, Nat.sub_self]
  ring

lemma G0 (m : ℕ) (hm : 1 ≤ m) (j : ℕ) (hj : j ≤ 1) (hjm : j = 1 → m % 2 = 0) : G m j = 0 := by
  unfold G
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y hy h
  have hy' := Finset.mem_range.1 hy
  have hsub := s_sub y (m - 1 - y)
  rw [show y + (m - 1 - y) = m - 1 by omega] at hsub
  have hs := s_succ (m - 1)
  rw [show m - 1 + 1 = m by omega] at hs
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · omega
  · have he := hjm rfl
    obtain ⟨t, rfl⟩ : ∃ t, m = 2 * (t + 1) := ⟨m / 2 - 1, by omega⟩
    rw [s_even, show 2 * (t + 1) - 1 - y = 2 * t + 1 - y by omega] at h
    have hsub2 := s_sub y (2 * t + 1 - y)
    rw [show y + (2 * t + 1 - y) = 2 * t + 1 by omega, s_odd] at hsub2
    have := s_succ t
    omega

lemma G1 (t : ℕ) : G (2 * t + 1) 1 = F (2 * t) 0 := by
  unfold G F
  rw [show 2 * t + 1 = 2 * t + 1 from rfl]
  congr 1
  apply Finset.filter_congr
  intro y _
  rw [show 2 * t + 1 - 1 - y = 2 * t - y by omega, s_odd, s_even]
  omega

def AL (L : List ℕ) : ℕ :=
  ((List.range L.length).filter (fun k => L.getD k 0 = 0 ∧ L.getD (k + 1) 0 = 1)).length

lemma AL_cons (b : ℕ) (L : List ℕ) :
    AL (b :: L) = AL L + (if b = 0 ∧ L.getD 0 0 = 1 then 1 else 0) := by
  unfold AL
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  have hc : (fun k => decide ((b :: L).getD k 0 = 0 ∧ (b :: L).getD (k + 1) 0 = 1)) ∘ Nat.succ =
      fun k => decide (L.getD k 0 = 0 ∧ L.getD (k + 1) 0 = 1) := by
    funext k; simp
  rw [hc]
  by_cases h : b = 0 ∧ L.getD 0 0 = 1
  · rw [if_pos (by simpa using h), if_pos h]; simp
  · rw [if_neg (by simpa using h), if_neg h]; simp

lemma dig_even (m : ℕ) (hm : 1 ≤ m) : Nat.digits 2 (2 * m) = 0 :: Nat.digits 2 m := by
  rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * m)]
  rw [show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega]

lemma dig_odd (m : ℕ) : Nat.digits 2 (2 * m + 1) = 1 :: Nat.digits 2 m := by
  rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * m + 1)]
  rw [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]

lemma A_even (m : ℕ) (hm : 1 ≤ m) :
    A033264 (2 * m) = A033264 m + (if m % 2 = 1 then 1 else 0) := by
  show AL (Nat.digits 2 (2 * m)) = AL (Nat.digits 2 m) + _
  rw [dig_even m hm, AL_cons]
  have : (Nat.digits 2 m).getD 0 0 = m % 2 := by
    rw [Nat.digits_def' (by norm_num) (by omega : 0 < m)]; rfl
  rw [this]
  simp

lemma A_odd (m : ℕ) : A033264 (2 * m + 1) = A033264 m := by
  show AL (Nat.digits 2 (2 * m + 1)) = AL (Nat.digits 2 m)
  rw [dig_odd, AL_cons]
  simp

lemma s_pos : ∀ m : ℕ, 1 ≤ m → 1 ≤ A000120 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.even_or_odd' m with ⟨a, rfl | rfl⟩
    · rw [s_even]; exact ih a (by omega) (by omega)
    · rw [s_odd]; omega

lemma key : ∀ n : ℕ, F n 0 = 2 ^ A000120 n ∧ F n 1 = A033264 n * 2 ^ (A000120 n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · decide
      · obtain ⟨h0, h1⟩ := ih m (by omega)
        refine ⟨?_, ?_⟩
        · rw [F_even m 0 hm, G0 m hm 0 (by omega) (by omega), h0, s_even, Nat.add_zero]
        · rw [F_even m 1 hm, h1, s_even, A_even m hm]
          rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
          · rw [G0 _ hm 1 le_rfl (fun _ => by omega)]
            simp
          · rw [G1, (ih (2 * t) (by omega)).1, s_odd, s_even]
            simp only [show (2 * t + 1) % 2 = 1 by omega, if_true, Nat.add_sub_cancel]
            ring
    · obtain ⟨h0, h1⟩ := ih m (by omega)
      refine ⟨?_, ?_⟩
      · rw [F_odd, h0, s_odd, pow_succ]; ring
      · rw [F_odd, h1, s_odd, A_odd, Nat.add_sub_cancel]
        rcases Nat.eq_zero_or_pos (A000120 m) with h | h
        · rw [h]
          have : A033264 m = 0 := by
            rcases Nat.eq_zero_or_pos m with h0 | h0
            · subst h0; rfl
            · have := s_pos m h0; omega
          rw [this]; simp
        · rw [show A000120 m = (A000120 m - 1) + 1 by omega, pow_succ]
          simp only [Nat.add_sub_cancel]
          ring

theorem OMA.solution : type_of% @OMA.S_oeis_a163000.main := by
  intro n _
  exact (key n).2
