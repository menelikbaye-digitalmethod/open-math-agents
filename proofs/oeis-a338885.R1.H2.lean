import OMAReductions.R_oeis_a338885_R1
import Mathlib

-- Step oeis-a338885.R1.H2: the largest number in row n of A338885 is floor(n^2/4) + 1.
-- Credit: @journeyseeker29-dotcom
-- Proof: for a lattice rectangle with corner p and edges u, v inside [0,n] x [0,k] touching all four
-- sides, k is a difference of two vertex heights, so k <= |u.2| + |v.2|, and containment gives
-- |u.1| + |v.1| <= n. Perpendicularity gives |u.1| |v.1| = |u.2| |v.2|, so with b = |u.2|, d = |v.2| >= 1:
-- k <= b + d <= b d + 1 = |u.1| |v.1| + 1 <= n^2/4 + 1. The bound is attained by p = (0,1), u = (a,-1),
-- v = (c, a c) with a = floor(n/2), c = ceil(n/2).

namespace OMA.JsA338885

open OMA.S_oeis_a338885

lemma upper (n k : ℕ) (h : Touches n k) : k ≤ n ^ 2 / 4 + 1 := by
  obtain ⟨p, u, v, hdot, hu2, hv2, hbox, -, -, ⟨q3, hq3, hq3y⟩, ⟨q4, hq4, hq4y⟩⟩ := h
  simp only [verts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    at hbox hq3 hq4
  obtain ⟨⟨b0, b1, -, -⟩, ⟨b2, b3, -, -⟩, ⟨b4, b5, -, -⟩, ⟨b6, b7, -, -⟩⟩ := hbox
  simp only [Prod.fst_add] at b0 b1 b2 b3 b4 b5 b6 b7
  -- height of the box is at most |u.2| + |v.2|
  have hky : (k : ℤ) ≤ |u.2| + |v.2| := by
    have a1 := le_abs_self u.2; have a2 := neg_abs_le u.2
    have a3 := le_abs_self v.2; have a4 := neg_abs_le v.2
    rcases hq3 with rfl | rfl | rfl | rfl <;> rcases hq4 with rfl | rfl | rfl | rfl <;>
      (try simp only [Prod.snd_add] at hq3y) <;> (try simp only [Prod.snd_add] at hq4y) <;> linarith
  -- width of the rectangle is at most n
  have hxn : |u.1| + |v.1| ≤ (n : ℤ) := by
    rcases le_total 0 u.1 with h1 | h1 <;> rcases le_total 0 v.1 with h2 | h2 <;>
      simp only [abs_of_nonneg, abs_of_nonpos, h1, h2] <;> linarith
  have hprod : |u.1| * |v.1| = |u.2| * |v.2| := by
    rw [← abs_mul, ← abs_mul, show u.1 * v.1 = -(u.2 * v.2) by linarith, abs_neg]
  have hB : (1 : ℤ) ≤ |u.2| := Int.one_le_abs hu2
  have hD : (1 : ℤ) ≤ |v.2| := Int.one_le_abs hv2
  have hA : (0 : ℤ) ≤ |u.1| := abs_nonneg _
  have hC : (0 : ℤ) ≤ |v.1| := abs_nonneg _
  have h4 : 4 * (k : ℤ) ≤ (n : ℤ) ^ 2 + 4 := by
    have hsq : (|u.1| + |v.1|) ^ 2 ≤ (n : ℤ) ^ 2 := by
      have := mul_le_mul hxn hxn (by positivity) (by positivity)
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hB) (sub_nonneg.2 hD), sq_nonneg (|u.1| - |v.1|)]
  have h4' : k * 4 ≤ n ^ 2 + 4 := by
    have : (4 * k : ℤ) ≤ ((n ^ 2 + 4 : ℕ) : ℤ) := by push_cast; linarith
    have : 4 * k ≤ n ^ 2 + 4 := by exact_mod_cast this
    omega
  have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mpr h4'
  rwa [Nat.add_div_right _ (by norm_num : 0 < 4)] at this

lemma mem (a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) : Touches (a + c) (a * c + 1) := by
  have hac : (1 : ℤ) ≤ (a : ℤ) * c := by
    have : 1 ≤ a * c := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    exact_mod_cast this
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have hv : verts ((0 : ℤ), (1 : ℤ)) ((a : ℤ), (-1 : ℤ)) ((c : ℤ), (a : ℤ) * c) =
      [((0 : ℤ), (1 : ℤ)), ((a : ℤ), (0 : ℤ)), ((a : ℤ) + c, (a : ℤ) * c), ((c : ℤ), (a : ℤ) * c + 1)] := by
    simp only [verts, Prod.mk_add_mk, List.cons.injEq, Prod.mk.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (try constructor) <;> ring
  refine ⟨((0 : ℤ), (1 : ℤ)), ((a : ℤ), (-1 : ℤ)), ((c : ℤ), (a : ℤ) * c), by dsimp only; ring,
    by norm_num, by dsimp only; linarith, ?_,
    ⟨((0 : ℤ), (1 : ℤ)), by rw [hv]; simp, rfl⟩,
    ⟨((a : ℤ) + c, (a : ℤ) * c), by rw [hv]; simp, by dsimp only; push_cast; ring⟩,
    ⟨((a : ℤ), (0 : ℤ)), by rw [hv]; simp, rfl⟩,
    ⟨((c : ℤ), (a : ℤ) * c + 1), by rw [hv]; simp, by dsimp only; push_cast; ring⟩⟩
  rw [hv]
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> dsimp only <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> nlinarith

theorem greatest (n : ℕ) (hn : 2 ≤ n) : IsGreatest (row n) (n ^ 2 / 4 + 1) := by
  refine ⟨?_, fun k hk => upper n k hk⟩
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have e : (2 * m) ^ 2 / 4 = m * m := by
      rw [show (2 * m) ^ 2 = 4 * (m * m) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [e, show 2 * m = m + m by ring]
    exact mem m m hm hm
  · have hm : 1 ≤ m := by omega
    have e : (2 * m + 1) ^ 2 / 4 = m * (m + 1) := by
      rw [show (2 * m + 1) ^ 2 = 1 + 4 * (m * (m + 1)) by ring,
        Nat.add_mul_div_left _ _ (by norm_num : 0 < 4)]
      norm_num
    rw [e, show 2 * m + 1 = m + (m + 1) by ring]
    exact mem m (m + 1) hm (by omega)

end OMA.JsA338885

theorem OMA.solution : OMA.R_oeis_a338885_R1.H2 := by
  intro n hn
  exact OMA.JsA338885.greatest n hn
