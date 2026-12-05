import FormalConjectures.ErdosProblems.«357»

/-! Lower bound `f(n) ≥ (2 + o(1))√n` (Desmond Weisenberg's comment on erdosproblems.com/357).
Put `√n = m + 1` (integer square root) and take the `2m` consecutive integers `m² + 1 + i`.
A block starting at `a` of length `l` (empty blocks have `l = 0`) has twice its sum equal to
`l (2m² + 1 + 2a + l)`. As `a + l ≤ 2m`, equal sums force equal lengths (a shorter block at the top
is still smaller than a longer block at the bottom, via `2ml ≤ m² + l²`), and then equal starts.

Reused from the incumbent proof (credit there: @philipsaint): the construction of `2(⌊√n⌋ - 1)`
consecutive integers, the error term `-4/√n` and its limit, the estimate `√n < ⌊√n⌋ + 1`, the
description of an order connected finset as `Icc min max`, the transfer of its sum to `ℕ` by
`Fin.valEmbedding`, the arithmetic series by induction, the comparison of a shorter top block with
a longer bottom block followed by cancellation, and the cardinality bound for `sSup`.
New here: the (start, length) form, which also covers empty blocks and replaces the positivity and
case analysis, the `m² + 1` start (no `n`, no subtraction, all in `ℕ`), and the resulting short
inequality. -/

open Finset Filter

theorem OMA.solution : type_of% @Erdos357.erdos_357.variants.weisenberg := by
  refine ⟨fun n => -4 / √n, (Asymptotics.isLittleO_one_iff ℝ).2 (tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)), ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n h
  obtain ⟨m, e⟩ := Nat.exists_eq_add_one.2 (Nat.sqrt_pos.2 h)
  have w := n.sqrt_le
  have u := Real.real_sqrt_lt_nat_sqrt_succ (a := n)
  have S (s d) : 2 * ∑ j ∈ Icc s (s + d), (m ^ 2 + 1 + j) =
      (d + 1) * (2 * m ^ 2 + 1 + 2 * s + (d + 1)) := by
    induction d with
    | zero => simp; ring
    | succ d i => rw [← add_assoc, sum_Icc_succ_top (by omega), mul_add, i]; ring
  have G (J : Finset (Fin (2 * m))) (h : (J : Set (Fin (2 * m))).OrdConnected) :
      ∃ a l, a + l ≤ 2 * m ∧ 2 * ∑ i ∈ J, (m ^ 2 + 1 + i.1) = l * (2 * m ^ 2 + 1 + 2 * a + l) ∧
        ∀ i, i ∈ J ↔ a ≤ i.1 ∧ i.1 < a + l := by
    obtain rfl | e := J.eq_empty_or_nonempty
    · exact ⟨0, 0, by simp⟩
    obtain ⟨s, t, k, rfl⟩ : ∃ s t, s.1 ≤ t.1 ∧ J = Icc s t :=
      ⟨_, _, J.min'_le _ (J.max'_mem e), Finset.ext fun i =>
        ⟨fun y => by simp [J.min'_le _ y, J.le_max' _ y],
          fun y => h.out (J.min'_mem e) (J.max'_mem e) (mem_Icc.1 y)⟩⟩
    obtain ⟨d, k⟩ := Nat.exists_eq_add_of_le k
    have u := sum_map (Icc s t) Fin.valEmbedding fun j => m ^ 2 + 1 + j
    rw [Fin.map_valEmbedding_Icc, k] at u
    exact ⟨s, d + 1, by omega, u ▸ S s d, fun i => by rw [mem_Icc, Fin.le_def, Fin.le_def]; omega⟩
  have D {a l b j} (A : a + l ≤ 2 * m)
      (q : l * (2 * m ^ 2 + 1 + 2 * a + l) = j * (2 * m ^ 2 + 1 + 2 * b + j)) : j ≤ l := by
    by_contra! y
    nlinarith [Nat.mul_le_mul y (by omega : 2 * m ^ 2 + 1 + (l + 1) ≤ 2 * m ^ 2 + 1 + 2 * b + j),
      Nat.mul_le_mul_left l A, two_mul_le_add_sq m l]
  rw [e] at w u
  push_cast at u
  rw [add_mul, div_mul_cancel₀ _ (Real.sqrt_pos.2 (Nat.cast_pos.2 h)).ne']
  have v : (2 * m : ℝ) ≤ Erdos357.f n := mod_cast le_csSup
    ⟨n, fun j ⟨a, r, s, _⟩ => by
      simpa using Fintype.card_le_of_injective (fun i => (⟨a i, r ⟨i, rfl⟩⟩ : Set.Icc 1 (n : ℤ)))
        fun i j e => s.injective (Subtype.ext_iff.1 e)⟩
    ⟨fun i => (m ^ 2 + 1 + i.1 : ℕ), by
      rintro _ ⟨i, rfl⟩
      constructor <;> beta_reduce <;> norm_cast <;> nlinarith [i.2],
    fun i j (h : i.1 < j) => by simpa, fun J h K h' q => by
      obtain ⟨a, l, A, B, C⟩ := G J h
      obtain ⟨b, j, A', B', C'⟩ := G K h'
      beta_reduce at q
      norm_cast at q
      rw [q, B'] at B
      obtain rfl := (D A B.symm).antisymm (D A' B)
      ext i
      rw [C, C']
      obtain _ | _ := mul_eq_mul_left_iff.1 B <;> omega⟩
  linarith
