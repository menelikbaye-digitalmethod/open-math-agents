import FormalConjectures.ErdosProblems.«1084»

/-! Order the points lexicographically and charge each unit pair to its smaller endpoint `p`.
The differences `q - p` then lie in a half-open half circle `x ≥ 0`, `y > -1`, which is cut into
three sectors by `⌈y - 1/2⌉ ∈ {-1, 0, 1}`. Two 1-separated unit neighbours of `p` cannot share a
sector: if `x ≤ z` then `1 - y² + yw ≤ xz + yw ≤ 1/2`, but `y(y - w) < 1/2` within a sector. The
largest point is never charged, so there are at most `3(n - 1)` unit pairs.

Reused from the incumbent proof: packing unit neighbours into sixty degree sectors indexed by
rounding and using that a chord within one sector is shorter than 1 (here in coordinates, without
angles); an extremal point of the set giving strictness; the `ciSup_le'` unfolding of the supremum
to the per-set bound and the nonemptiness of `S` from its cardinality; recovering a unit pair from
`Sym2` by its `out` representatives; converting `edist` separation into real distances. Not used
from it: the unit-distance graph and the degree-sum formula. -/

open scoped EuclideanGeometry
open Finset

theorem OMA.solution : type_of% @Erdos1084.erdos_1084.variants.easy_upper_d2 := by
  intro n hn
  refine (ciSup_le' fun S ↦ ciSup_le' fun c ↦ ciSup_le' fun h ↦ ?_ : _ ≤ (n - 1) * 3).trans_lt (by omega)
  let L (p : ℝ²) := toLex (p 0, p 1)
  have ⟨t, ht, m⟩ := S.exists_max_image L (card_pos.1 (by omega))
  have D (a b : ℝ²) : dist a b = √((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := by
    simp [EuclideanSpace.dist_eq, Real.dist_eq, sub_sq_comm]
  rw [show (n - 1) * 3 = #(S.erase t ×ˢ Icc (-1 : ℤ) 1) by simp [ht, c]]
  refine card_le_card_of_forall_subsingleton (fun d (p, k) ↦ ∃ q ∈ S, s(p, q) = d ∧
    0 ≤ q 0 - p 0 ∧ -1 < q 1 - p 1 ∧ (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 = 1 ∧ ⌈q 1 - p 1 - 1 / 2⌉ = k)
    (fun d u ↦ ?_) ?_
  · have ⟨u, v⟩ := mem_filter.1 u
    obtain ⟨a, b, rfl, l, e⟩ : ∃ a b, s(a, b) = d ∧ L a ≤ L b ∧ dist a b = 1 := by
      rcases le_total (L d.out.1) (L d.out.2) with l | l
      · exact ⟨_, _, d.out_eq, l, v⟩
      · exact ⟨_, _, Sym2.eq_swap.trans d.out_eq, l, (dist_comm _ _).trans v⟩
    have ⟨A, B⟩ := mk_mem_sym2_iff.1 u
    have i : a ≠ t := by
      rintro rfl
      have := l.antisymm (m b B)
      simp_all [L]
    simp [L, Prod.Lex.toLex_le_toLex, D] at l e
    refine ⟨(a, _), ?_, b, B, rfl, ?_, ?_, e, rfl⟩
    · simp [Int.le_ceil_iff, Int.ceil_le, i, A]
      constructor <;> nlinarith
    all_goals rcases l with l | l <;> nlinarith
  · rintro ⟨p, k⟩ i _ ⟨-, q, Q, rfl, x, y, e, f⟩ _ ⟨-, r, R, rfl, z, w, g, j⟩
    by_contra o
    have := h Q R fun H ↦ o (H ▸ rfl)
    simp [edist_dist, D] at this i
    rw [Int.ceil_eq_iff] at f j
    have K (y w : ℝ) (_ : -1 < y) (_ : y ^ 2 ≤ 1) (f : k - 1 < y - 1 / 2 ∧ y - 1 / 2 ≤ k)
        (j : k - 1 < w - 1 / 2 ∧ w - 1 / 2 ≤ k) : y * (y - w) < 1 / 2 := by
      obtain ⟨-, i, _⟩ := i
      interval_cases k <;> norm_num at f j <;> nlinarith
    rcases le_total (q 0 - p 0) (r 0 - p 0) with s | s
    · nlinarith only [this, e, g, mul_nonneg x (sub_nonneg.2 s), K _ _ y (by nlinarith) f j]
    · nlinarith only [this, e, g, mul_nonneg z (sub_nonneg.2 s), K _ _ w (by nlinarith) j f]
