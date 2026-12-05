import OMAStatements.S_oeis_a091524
import Mathlib

/-!
# A091524: Kurkov's formula a(n) = sqrt(A028982(n) / A006337(n))

By Rayleigh's theorem (Mathlib `Irrational.beattySeq_symmDiff_beattySeq_pos`) the Beatty
sequences of `1 + √2` and `1 + 1/√2` partition the positive integers, so Cloitre's equations
determine `a`. If `n = ⌊k(1+√2)⌋ = k + ⌊k√2⌋`, then exactly `n - 1` numbers of the form `j²`,
`2j²` lie below `2k²`, so `A028982(n) = 2k²`, and `A006337(n) = 2`. If `n = ⌊k(1+1/√2)⌋`, then
`A028982(n) = k²` and `A006337(n) = 1` (a value 2 would put `n` in the other Beatty sequence).
-/

namespace OMA.A091524H
open OMA.S_oeis_a091524 Real

lemma s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
lemma s2pos : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
lemma s2gt : 1 < √2 := by nlinarith [s2, s2pos]
lemma s2lt : √2 < 2 := by nlinarith [s2, s2pos]

lemma hc : (1 + √2).HolderConjugate (1 + 1 / √2) := by
  rw [Real.holderConjugate_iff_eq_conjExponent (by linarith [s2gt])]
  have h := s2pos.ne'
  field_simp
  ring

lemma hirr : Irrational (1 + √2) := by
  have := irrational_sqrt_two.natCast_add 1
  simpa using this

lemma no_sq (j k : ℕ) (hk : 1 ≤ k) : j ^ 2 ≠ 2 * k ^ 2 := by
  intro h
  apply irrational_sqrt_two
  refine ⟨(j : ℚ) / k, ?_⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : ((j : ℝ) / k) ^ 2 = 2 := by
    have : (j : ℝ) ^ 2 = 2 * (k : ℝ) ^ 2 := by exact_mod_cast h
    rw [div_pow, this]; field_simp
  push_cast
  rw [← hr, Real.sqrt_sq (by positivity)]

lemma mem_iff (x : ℝ) (hx : 0 < x) (n : ℕ) :
    (n : ℤ) ∈ {beattySeq x k | k > 0} ↔ ∃ K : ℕ, 1 ≤ K ∧ n = ⌊(K : ℝ) * x⌋₊ := by
  constructor
  · rintro ⟨k, hk, he⟩
    refine ⟨k.toNat, by omega, ?_⟩
    have hc : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      have : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk.le
      exact_mod_cast this
    rw [hc]
    have h1 := Int.natCast_floor_eq_floor (a := (k : ℝ) * x) (by positivity)
    unfold beattySeq at he
    omega
  · rintro ⟨K, hK, rfl⟩
    refine ⟨K, by omega, ?_⟩
    unfold beattySeq
    have h1 := Int.natCast_floor_eq_floor (a := (K : ℝ) * x) (by positivity)
    push_cast
    omega

lemma hrpos : (0 : ℝ) < 1 + √2 := by linarith [s2pos]
lemma hspos : (0 : ℝ) < 1 + 1 / √2 := by have := s2pos; positivity

lemma part (n : ℕ) (hn : 1 ≤ n) :
    (∃ k : ℕ, 1 ≤ k ∧ n = ⌊(k : ℝ) * (1 + √2)⌋₊) ∨
      (∃ k : ℕ, 1 ≤ k ∧ n = ⌊(k : ℝ) * (1 + 1 / √2)⌋₊) := by
  have H := Irrational.beattySeq_symmDiff_beattySeq_pos hc hirr
  have hmem : (n : ℤ) ∈ {n : ℤ | 0 < n} := by simp; omega
  rw [← H, Set.mem_symmDiff] at hmem
  rcases hmem with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl ((mem_iff _ hrpos n).1 h)
  · exact Or.inr ((mem_iff _ hspos n).1 h)

lemma disj (n j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) (h1 : n = ⌊(j : ℝ) * (1 + √2)⌋₊)
    (h2 : n = ⌊(k : ℝ) * (1 + 1 / √2)⌋₊) : False := by
  have H := Irrational.beattySeq_symmDiff_beattySeq_pos hc hirr
  have hn : 1 ≤ n := by
    rw [h1, Nat.one_le_floor_iff]
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [s2pos]
  have hmem : (n : ℤ) ∈ {n : ℤ | 0 < n} := by simp; omega
  rw [← H, Set.mem_symmDiff] at hmem
  have a1 := (mem_iff _ hrpos n).2 ⟨j, hj, h1⟩
  have a2 := (mem_iff _ hspos n).2 ⟨k, hk, h2⟩
  rcases hmem with ⟨_, h⟩ | ⟨_, h⟩
  · exact h a2
  · exact h a1

open Classical in
lemma count_eq (x J1 J2 : ℕ) (h1 : ∀ j, 1 ≤ j → (j ^ 2 < x ↔ j ≤ J1))
    (h2 : ∀ j, 1 ≤ j → (2 * j ^ 2 < x ↔ j ≤ J2)) :
    Nat.count IsSquareOrTwiceSquare x = J1 + J2 := by
  rw [Nat.count_eq_card_filter_range]
  have hset : (Finset.range x).filter IsSquareOrTwiceSquare =
      (Finset.Icc 1 J1).image (fun j => j ^ 2) ∪ (Finset.Icc 1 J2).image (fun j => 2 * j ^ 2) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image,
      Finset.mem_Icc, IsSquareOrTwiceSquare]
    constructor
    · rintro ⟨hm, j, hj, rfl | rfl⟩
      · exact Or.inl ⟨j, ⟨hj, (h1 j hj).1 hm⟩, rfl⟩
      · exact Or.inr ⟨j, ⟨hj, (h2 j hj).1 hm⟩, rfl⟩
    · rintro (⟨j, ⟨hj, hJ⟩, rfl⟩ | ⟨j, ⟨hj, hJ⟩, rfl⟩)
      · exact ⟨(h1 j hj).2 hJ, j, hj, Or.inl rfl⟩
      · exact ⟨(h2 j hj).2 hJ, j, hj, Or.inr rfl⟩
  rw [hset, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (Nat.pow_left_injective (by norm_num)),
      Finset.card_image_of_injective]
    · simp
    · intro u v huv
      have : u ^ 2 = v ^ 2 := by simpa using huv
      exact Nat.pow_left_injective (by norm_num) this
  · rw [Finset.disjoint_left]
    rintro m hm1 hm2
    simp only [Finset.mem_image, Finset.mem_Icc] at hm1 hm2
    obtain ⟨u, ⟨hu, _⟩, rfl⟩ := hm1
    obtain ⟨v, ⟨hv, _⟩, hv2⟩ := hm2
    exact no_sq u v hv hv2.symm

lemma le_floor_iff_sq (j : ℕ) (y : ℝ) (hy : 0 ≤ y) : j ≤ ⌊√y⌋₊ ↔ (j : ℝ) ^ 2 ≤ y := by
  rw [Nat.le_floor_iff (Real.sqrt_nonneg _), Real.le_sqrt (by positivity)]
  all_goals first | exact hy | positivity

open Classical in
lemma countA (k : ℕ) (hk : 1 ≤ k) :
    Nat.count IsSquareOrTwiceSquare (2 * k ^ 2) = ⌊(k : ℝ) * √2⌋₊ + (k - 1) := by
  have he : (k : ℝ) * √2 = √(2 * (k : ℝ) ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; ring
  apply count_eq
  · intro j hj
    rw [he, le_floor_iff_sq _ _ (by positivity)]
    have hne := no_sq j k hk
    constructor
    · intro h; exact_mod_cast h.le
    · intro h
      have : j ^ 2 ≤ 2 * k ^ 2 := by exact_mod_cast h
      omega
  · intro j hj
    constructor
    · intro h
      have : j ^ 2 < k ^ 2 := by omega
      have := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).1 this
      omega
    · intro h
      have : j < k := by omega
      have := Nat.pow_lt_pow_left this (by norm_num : (2 : ℕ) ≠ 0)
      omega

open Classical in
lemma countB (k : ℕ) (hk : 1 ≤ k) :
    Nat.count IsSquareOrTwiceSquare (k ^ 2) = (k - 1) + ⌊(k : ℝ) / √2⌋₊ := by
  have he : (k : ℝ) / √2 = √((k : ℝ) ^ 2 / 2) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  apply count_eq
  · intro j hj
    constructor
    · intro h
      have := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).1 h
      omega
    · intro h
      have : j < k := by omega
      exact Nat.pow_lt_pow_left this (by norm_num : (2 : ℕ) ≠ 0)
  · intro j hj
    rw [he, le_floor_iff_sq _ _ (by positivity)]
    have hne := no_sq k j hj
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    constructor
    · intro h
      have : (j : ℝ) ^ 2 * 2 < (k : ℝ) ^ 2 := by exact_mod_cast (by omega : j ^ 2 * 2 < k ^ 2)
      linarith
    · intro h
      have : j ^ 2 * 2 ≤ k ^ 2 := by exact_mod_cast h
      omega

lemma floorA (k : ℕ) : ⌊(k : ℝ) * (1 + √2)⌋₊ = ⌊(k : ℝ) * √2⌋₊ + k := by
  rw [show (k : ℝ) * (1 + √2) = (k : ℝ) * √2 + k by ring, Nat.floor_add_natCast (by positivity)]

lemma floorB (k : ℕ) : ⌊(k : ℝ) * (1 + 1 / √2)⌋₊ = ⌊(k : ℝ) / √2⌋₊ + k := by
  rw [show (k : ℝ) * (1 + 1 / √2) = (k : ℝ) / √2 + k by ring, Nat.floor_add_natCast (by positivity)]

lemma irr_mul (m : ℕ) (hm : m ≠ 0) : Irrational ((m : ℝ) * √2) :=
  irrational_sqrt_two.natCast_mul hm

lemma diffA (k : ℕ) (hk : 1 ≤ k) :
    A006337 ⌊(k : ℝ) * (1 + √2)⌋₊ = 2 := by
  set n := ⌊(k : ℝ) * (1 + √2)⌋₊ with hn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : (n : ℝ) ≤ k * (1 + √2) := Nat.floor_le (by positivity)
  have hhi : k * (1 + √2) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hne : (n : ℝ) ≠ k * (1 + √2) := by
    intro h
    have : Irrational ((k : ℝ) * (1 + √2)) := hirr.natCast_mul (by omega)
    exact this.ne_nat n h.symm
  have hlo' : (n : ℝ) < k * (1 + √2) := lt_of_le_of_ne hlo hne
  have e1 : (n : ℝ) * √2 < n + k := by nlinarith [s2, s2gt]
  have e2 : (n : ℝ) + k + 1 < (n + 1) * √2 := by nlinarith [s2, s2gt]
  unfold A006337
  set a := ⌊(n : ℝ) * √2⌋₊
  set b := ⌊((n : ℝ) + 1) * √2⌋₊
  have ha1 : (a : ℝ) ≤ n * √2 := Nat.floor_le (by positivity)
  have ha2 : (n : ℝ) * √2 < a + 1 := Nat.lt_floor_add_one _
  have hb1 : (b : ℝ) ≤ (n + 1) * √2 := Nat.floor_le (by positivity)
  have hb2 : (n + k + 1 : ℕ) ≤ b := Nat.le_floor (by push_cast; linarith)
  have c1 : a < n + k := by exact_mod_cast (show (a : ℝ) < n + k by linarith)
  have c2 : b < a + 3 := by exact_mod_cast (show (b : ℝ) < a + 3 by nlinarith [s2lt])
  omega

lemma diffB (k : ℕ) (hk : 1 ≤ k) :
    A006337 ⌊(k : ℝ) * (1 + 1 / √2)⌋₊ = 1 := by
  set n := ⌊(k : ℝ) * (1 + 1 / √2)⌋₊ with hn
  have hn1 : 1 ≤ n := by
    rw [hn, floorB]; omega
  unfold A006337
  set a := ⌊(n : ℝ) * √2⌋₊ with ha
  set b := ⌊((n : ℝ) + 1) * √2⌋₊ with hb
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have ha1 : (a : ℝ) ≤ n * √2 := Nat.floor_le (by positivity)
  have ha2 : (n : ℝ) * √2 < a + 1 := Nat.lt_floor_add_one _
  have hb1 : (b : ℝ) ≤ (n + 1) * √2 := Nat.floor_le (by positivity)
  have hb2 : ((n : ℝ) + 1) * √2 < b + 1 := Nat.lt_floor_add_one _
  have c0 : n ≤ a := Nat.le_floor (by nlinarith [s2gt])
  have c1 : a + 1 ≤ b := Nat.le_floor (by push_cast; nlinarith [s2gt])
  have c2 : b < a + 3 := by exact_mod_cast (show (b : ℝ) < a + 3 by nlinarith [s2lt])
  by_contra hcon
  have hb : b = a + 2 := by omega
  -- then n lies in the Beatty sequence of 1 + √2, with j = a + 1 - n
  set j := a + 1 - n with hj
  have hj1 : 1 ≤ j := by omega
  have hjr : (j : ℝ) = a + 1 - n := by rw [hj]; push_cast [show n ≤ a + 1 by omega]; ring
  have hirrb : ((n : ℝ) + 1) * √2 ≠ (a : ℝ) + 2 := by
    intro h
    have : Irrational (((n + 1 : ℕ) : ℝ) * √2) := irr_mul (n + 1) (by omega)
    push_cast at this
    exact this.ne_nat (a + 2) (by push_cast; exact h)
  have hb' : (a : ℝ) + 2 < (n + 1) * √2 := by
    have : ((a + 2 : ℕ) : ℝ) ≤ (n + 1) * √2 := by rw [← hb]; exact hb1
    push_cast at this
    exact lt_of_le_of_ne this (Ne.symm hirrb)
  have f1 : (n : ℝ) ≤ j * (1 + √2) := by rw [hjr]; nlinarith [s2, s2gt]
  have f2 : (j : ℝ) * (1 + √2) < n + 1 := by rw [hjr]; nlinarith [s2, s2gt]
  have hfl : n = ⌊(j : ℝ) * (1 + √2)⌋₊ := by
    symm; rw [Nat.floor_eq_iff (by positivity)]; exact ⟨f1, f2⟩
  exact disj n j k hj1 hk hfl hn

end OMA.A091524H

open OMA.S_oeis_a091524 OMA.A091524H in
theorem OMA.solution : type_of% @OMA.S_oeis_a091524.main := by
  classical
  intro a ha n hn
  rcases part n hn with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · rw [(ha k hk).1, diffA k hk]
    have hS : A028982 ⌊(k : ℝ) * (1 + √2)⌋₊ = 2 * k ^ 2 := by
      unfold A028982
      rw [floorA, show ⌊(k : ℝ) * √2⌋₊ + k - 1 = ⌊(k : ℝ) * √2⌋₊ + (k - 1) by omega,
        ← countA k hk]
      exact Nat.nth_count (p := IsSquareOrTwiceSquare) (show IsSquareOrTwiceSquare (2 * k ^ 2) from ⟨k, hk, Or.inr rfl⟩)
    rw [hS]
    push_cast
    rw [show (2 * (k : ℝ) ^ 2) / 2 = (k : ℝ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  · rw [(ha k hk).2, diffB k hk]
    have hS : A028982 ⌊(k : ℝ) * (1 + 1 / √2)⌋₊ = k ^ 2 := by
      unfold A028982
      rw [floorB, show ⌊(k : ℝ) / √2⌋₊ + k - 1 = (k - 1) + ⌊(k : ℝ) / √2⌋₊ by omega,
        ← countB k hk]
      exact Nat.nth_count (p := IsSquareOrTwiceSquare) (show IsSquareOrTwiceSquare (k ^ 2) from ⟨k, hk, Or.inl rfl⟩)
    rw [hS]
    push_cast
    rw [div_one, Real.sqrt_sq (by positivity)]
