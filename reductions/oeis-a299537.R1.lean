import OMAStatements.S_oeis_a299537
import Mathlib

-- Reduction oeis-a299537.R1 of A299537 (representations of n^2 as x^2 + y^2 + z^2 + w^2 with power-of-4 conditions).
-- Credit: @PieLord757
-- Proved here: the descent a(4n) = a(n) for every n (every admissible quadruple for (4n)^2 is 4 times
-- one for n^2), and its consequences, so that all three parts of the conjecture reduce to the
-- numbers n not divisible by 4. Part (ii) also scales by 4, with n = 4 given by (2, 2, 2, 2).

namespace OMA.R_oeis_a299537_R1

open OMA.S_oeis_a299537

/-- Part (i), positivity, for n not divisible by 4. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ¬ 4 ∣ n → 0 < a n

/-- Part (i), the case a(n) = 1, for n not divisible by 4. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ 4 ∣ n →
  (a n = 1 ↔ n ∈ ({1, 2, 3, 5, 7, 11, 15, 19, 43, 47, 135, 1103} : Finset ℕ))

/-- Part (ii) for n > 1 not divisible by 4. -/
def H3 : Prop := ∀ n : ℕ, 1 < n → ¬ 4 ∣ n → ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2 ∧
  (IsPow4 (2 * x) ∨ IsPow4 (2 * y)) ∧ IsPow4 (2 * (x + 3 * y))

lemma pow4_mul {v : ℕ} (h : IsPow4 v) : IsPow4 (4 * v) := by
  obtain ⟨j, rfl⟩ := h
  exact ⟨j + 1, by ring⟩

lemma pow4_even {v : ℕ} (h : IsPow4 v) (he : 2 ∣ v) : 4 ∣ v ∧ IsPow4 (v / 4) := by
  obtain ⟨j, rfl⟩ := h
  cases j with
  | zero => norm_num at he
  | succ j =>
    refine ⟨⟨4 ^ j, by ring⟩, j, ?_⟩
    rw [pow_succ]; simp

lemma sq_mod8 (x : ℕ) : (x % 2 = 1 ∧ x ^ 2 % 8 = 1) ∨ (x % 2 = 0 ∧ (x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 4)) := by
  have h : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := Nat.pow_mod x 2 8
  have : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have h2 : x % 2 = x % 8 % 2 := (Nat.mod_mod_of_dvd x (by norm_num)).symm
  interval_cases hx : x % 8 <;> simp_all

lemma sq_mod4 (x : ℕ) : (x % 2 = 1 ∧ x ^ 2 % 4 = 1) ∨ (x % 2 = 0 ∧ x ^ 2 % 4 = 0) := by
  have h : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := Nat.pow_mod x 2 4
  have : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h2 : x % 2 = x % 4 % 2 := (Nat.mod_mod_of_dvd x (by norm_num)).symm
  interval_cases hx : x % 4 <;> simp_all

/-- Every admissible quadruple for (4n)^2 has all entries divisible by 4. -/
lemma all_div4 (n x y z w : ℕ) (hs : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (4 * n) ^ 2)
    (hp : IsPow4 x ∨ IsPow4 y) (hq : IsPow4 (x + 3 * y)) :
    4 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z ∧ 4 ∣ w := by
  have h8 : (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) % 8 = 0 := by
    rw [hs]; ring_nf; omega
  have ex : x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0 ∧ w % 2 = 0 := by
    rcases sq_mod8 x with hx | hx <;> rcases sq_mod8 y with hy | hy <;>
      rcases sq_mod8 z with hz | hz <;> rcases sq_mod8 w with hw | hw <;> omega
  obtain ⟨ex, ey, ez, ew⟩ := ex
  have hxy : 4 ∣ x ∧ 4 ∣ y := by
    have h3 := (pow4_even hq (by omega)).1
    rcases hp with hp | hp
    · have := (pow4_even hp (by omega)).1
      omega
    · have := (pow4_even hp (by omega)).1
      omega
  obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := hxy
  obtain ⟨z', rfl⟩ : 2 ∣ z := by omega
  obtain ⟨w', rfl⟩ : 2 ∣ w := by omega
  have hs' : z' ^ 2 + w' ^ 2 = 4 * (n ^ 2 - x' ^ 2 - y' ^ 2) := by
    have : 4 * (4 * x' ^ 2 + 4 * y' ^ 2 + z' ^ 2 + w' ^ 2) = 4 * (4 * n ^ 2) := by
      rw [show 4 * (4 * n ^ 2) = (4 * n) ^ 2 by ring, ← hs]; ring
    omega
  have h4 : (z' ^ 2 + w' ^ 2) % 4 = 0 := by omega
  have : z' % 2 = 0 ∧ w' % 2 = 0 := by
    rcases sq_mod4 z' with hz | hz <;> rcases sq_mod4 w' with hw | hw <;> omega
  refine ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ?_, ?_⟩ <;> omega

lemma le_of_sq_le {x n : ℕ} (h : x ^ 2 ≤ n ^ 2) : x ≤ n := by
  nlinarith

/-- The descent: a(4n) = a(n). -/
lemma a_four_mul (n : ℕ) : a (4 * n) = a n := by
  unfold a
  symm
  apply Finset.card_nbij' (fun t : ℕ × ℕ × ℕ × ℕ => (4 * t.1, 4 * t.2.1, 4 * t.2.2.1, 4 * t.2.2.2))
    (fun t : ℕ × ℕ × ℕ × ℕ => (t.1 / 4, t.2.1 / 4, t.2.2.1 / 4, t.2.2.2 / 4))
  · rintro ⟨x, y, z, w⟩ ht
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Finset.mem_range] at ht ⊢
    obtain ⟨⟨hx, hy, hz, hw⟩, hs, hzw, hp, hq⟩ := ht
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_, by omega, ?_, ?_⟩
    · rw [show (4 * n) ^ 2 = 16 * n ^ 2 by ring, ← hs]; ring
    · rcases hp with hp | hp
      · exact Or.inl (pow4_mul hp)
      · exact Or.inr (pow4_mul hp)
    · have := pow4_mul hq
      rwa [show 4 * (x + 3 * y) = 4 * x + 3 * (4 * y) by ring] at this
  · rintro ⟨x, y, z, w⟩ ht
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Finset.mem_range] at ht ⊢
    obtain ⟨-, hs, hzw, hp, hq⟩ := ht
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩, ⟨w', rfl⟩⟩ := all_div4 n x y z w hs hp hq
    simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)]
    have hs' : x' ^ 2 + y' ^ 2 + z' ^ 2 + w' ^ 2 = n ^ 2 := by
      have : 16 * (x' ^ 2 + y' ^ 2 + z' ^ 2 + w' ^ 2) = 16 * n ^ 2 := by
        rw [← show (4 * n) ^ 2 = 16 * n ^ 2 by ring, ← hs]; ring
      omega
    have bx : x' ≤ n := le_of_sq_le (by nlinarith)
    have bY : y' ≤ n := le_of_sq_le (by nlinarith)
    have bz : z' ≤ n := le_of_sq_le (by nlinarith)
    have bw : w' ≤ n := le_of_sq_le (by nlinarith)
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, hs', by omega, ?_, ?_⟩
    · rcases hp with hp | hp
      · left
        have := (pow4_even hp ⟨2 * x', by ring⟩).2
        simpa using this
      · right
        have := (pow4_even hp ⟨2 * y', by ring⟩).2
        simpa using this
    · have := (pow4_even hq ⟨2 * (x' + 3 * y'), by ring⟩).2
      rwa [show (4 * x' + 3 * (4 * y')) / 4 = x' + 3 * y' by omega] at this
  · rintro ⟨x, y, z, w⟩ -
    simp
  · rintro ⟨x, y, z, w⟩ ht
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Finset.mem_range] at ht
    obtain ⟨-, hs, hzw, hp, hq⟩ := ht
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩, ⟨w', rfl⟩⟩ := all_div4 n x y z w hs hp hq
    simp

/-- Write a positive n as 4^k * m with 4 not dividing m, by strong induction. -/
lemma reduce (P : ℕ → Prop) (h4 : ∀ m, 0 < m → P m → P (4 * m)) (h0 : ∀ m, 0 < m → ¬ 4 ∣ m → P m) :
    ∀ n, 0 < n → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h
      exact h4 m (by omega) (ih m (by omega) (by omega))
    · exact h0 n hn h

lemma L_not_dvd (m : ℕ) (hm : m ∈ ({1, 2, 3, 5, 7, 11, 15, 19, 43, 47, 135, 1103} : Finset ℕ)) : ¬ 4 ∣ m := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

lemma fam_four (m : ℕ) : (∃ k : ℕ, ∃ c ∈ ({1, 2, 3, 5, 7, 11, 15, 19, 43, 47, 135, 1103} : Finset ℕ), 4 * m = 4 ^ k * c) ↔ (∃ k : ℕ, ∃ c ∈ ({1, 2, 3, 5, 7, 11, 15, 19, 43, 47, 135, 1103} : Finset ℕ), m = 4 ^ k * c) := by
  constructor
  · rintro ⟨k, c, hc, h⟩
    cases k with
    | zero =>
      exact absurd ⟨m, by simpa using h.symm⟩ (L_not_dvd c hc)
    | succ k =>
      refine ⟨k, c, hc, ?_⟩
      rw [pow_succ] at h
      have : 4 * m = 4 * (4 ^ k * c) := by rw [h]; ring
      omega
  · rintro ⟨k, c, hc, h⟩
    exact ⟨k + 1, c, hc, by rw [h, pow_succ]; ring⟩

lemma fam_base (m : ℕ) (hm : ¬ 4 ∣ m) : (∃ k : ℕ, ∃ c ∈ ({1, 2, 3, 5, 7, 11, 15, 19, 43, 47, 135, 1103} : Finset ℕ), m = 4 ^ k * c) ↔ m ∈ ({1, 2, 3, 5, 7, 11, 15, 19, 43, 47, 135, 1103} : Finset ℕ) := by
  constructor
  · rintro ⟨k, c, hc, h⟩
    cases k with
    | zero => simpa [h] using hc
    | succ k => exact absurd ⟨4 ^ k * c, by rw [h, pow_succ]; ring⟩ hm
  · intro h
    exact ⟨0, m, h, by simp⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a299537.main := by
  intro h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · apply reduce (fun n => 0 < a n)
    · intro m _ hm
      simpa [a_four_mul] using hm
    · exact h1
  · have := reduce (fun n => a n = 1 ↔ ∃ k : ℕ, ∃ c ∈ ({1, 2, 3, 5, 7, 11, 15, 19, 43, 47, 135, 1103} : Finset ℕ), n = 4 ^ k * c)
      (fun m _ hm => by rw [a_four_mul, fam_four]; exact hm)
      (fun m hm h4 => by rw [fam_base m h4]; exact h2 m hm h4)
    exact this
  · have key : ∀ n, 0 < n → (1 < n → ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2 ∧
        (IsPow4 (2 * x) ∨ IsPow4 (2 * y)) ∧ IsPow4 (2 * (x + 3 * y))) := by
      apply reduce
      · intro m hm0 hm _
        by_cases hm1 : m = 1
        · subst hm1
          exact ⟨2, 2, 2, 2, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨2, by norm_num⟩⟩
        · obtain ⟨x, y, z, w, hs, hp, hq⟩ := hm (by omega)
          refine ⟨4 * x, 4 * y, 4 * z, 4 * w, ?_, ?_, ?_⟩
          · rw [show (4 * m) ^ 2 = 16 * m ^ 2 by ring, ← hs]; ring
          · rcases hp with hp | hp
            · left; have := pow4_mul hp; rwa [show 4 * (2 * x) = 2 * (4 * x) by ring] at this
            · right; have := pow4_mul hp; rwa [show 4 * (2 * y) = 2 * (4 * y) by ring] at this
          · have := pow4_mul hq
            rwa [show 4 * (2 * (x + 3 * y)) = 2 * (4 * x + 3 * (4 * y)) by ring] at this
      · intro m _ h4 h1m
        exact h3 m h1m h4
    intro n hn
    exact key n (by omega) hn

end OMA.R_oeis_a299537_R1
