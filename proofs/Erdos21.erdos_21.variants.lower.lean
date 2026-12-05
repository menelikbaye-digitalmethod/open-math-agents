import FormalConjectures.ErdosProblems.«21»

/-!
Erdős Problem 21, lower bound `(8 / 3) * n - 3 ≤ f n`.

For an `(n + 1)`-uniform Erdős–Lovász family `F` we show, by induction on `k`, that a set `S` with
`#S + k ≤ n` misses at least `m` members, where `2k < m`, `6k < 2m + n` and `12k < 3m + 4n + 2`.
In the step take a missed member `A`; by double counting (`sum_card_inter_le`) over the other missed
members, the most popular `v ∈ A` lies in `D` of them with `#others ≤ (n + 1) * D`; insert `v` into
`S` and split on `D = 0, 1, 2, ≥ 3`. Finally use `S = ∅`, `k = n`.

Reused from the incumbent proof: the family of all `(n + 1)`-subsets of `range (2n + 1)` as the witness
that `f` is an infimum over a nonempty set, the greedy strategy (points of degree 4, 3, 2 found by
pigeonhole on one member of an intersecting family) with the three simultaneous linear bounds, the
separate treatment of `n = 0`, and the closing cast from `ℕ` to `ℝ`. New: the induction over point
sets `S` instead of subfamilies, the double counting lemma, and the integer form used with `le_csInf`.
-/

open Finset

theorem OMA.solution : type_of% @Erdos21.erdos_21.variants.lower := by
  intro n
  suffices (8 * n - 7) / 3 ≤ Erdos21.f n by
    have : 8 * n ≤ 3 * Erdos21.f n + 9 := by omega
    rify at this
    linarith
  obtain _ | n := n
  · simp
  refine le_csInf ⟨_, powersetCard (n + 1) (range (2 * n + 1)), ⟨by simp, ?_, fun S h => ?_⟩, rfl⟩
    fun _ ⟨F, ⟨u, i, d⟩, e⟩ => ?_
  · simp
    exact fun A a _ B b _ => inter_nonempty_of_card_lt_card_add_card a b (by simp; omega)
  · obtain ⟨A, _⟩ := exists_subset_card_eq
      (by grind [le_card_sdiff S (range (2 * n + 1))] : n + 1 ≤ #(range (2 * n + 1) \ S))
    exact ⟨A, by simp_all [subset_sdiff, disjoint_comm]⟩
  have g k S (h : #S + k ≤ n) : ∃ m ≤ #{B ∈ F | Disjoint S B},
      2 * k < m ∧ 6 * k < 2 * m + n ∧ 12 * k < 3 * m + 4 * n + 2 := by
    induction k generalizing S with obtain ⟨A, a, b⟩ := d S (by omega)
    | zero => exact ⟨1, card_pos.2 ⟨A, by simp [*]⟩, by omega⟩
    | succ k j =>
      let H := {B ∈ F | Disjoint S B}.erase A
      obtain ⟨v, w, x⟩ := exists_max_image A (fun v => #{B ∈ H | v ∈ B}) (by grind)
      have y := (card_nsmul_le_sum H _ 1 (by grind)).trans (sum_card_inter_le x)
      have c := card_filter_add_card_filter_not (s := H) (v ∈ ·)
      have : #H + 1 = _ := card_erase_add_one (by simp [*])
      obtain ⟨m, l, _⟩ := j (insert v S) (by grind [card_insert_le])
      have := l.trans (card_le_card (t := {B ∈ H | v ∉ B}) (by grind))
      rcases e : #{B ∈ H | v ∈ B} with _ | _ | _ | D <;>
        exact ⟨_, le_rfl, by grind⟩
  have := g n ∅
  grind
