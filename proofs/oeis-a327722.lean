import OMAStatements.S_oeis_a327722

namespace OMA_A327722_Proof

open OMA.S_oeis_a327722 Finset

theorem struct3 (S : Finset ℕ) (h : 3 ≤ S.card) :
    ∃ d0 d1 d2 r, (S.sort (· ≤ ·)).reverse = d0 :: d1 :: d2 :: r ∧ d1 < d0 ∧ d2 < d1 := by
  have hl : ((S.sort (· ≤ ·)).reverse).length = S.card := by simp
  have hp : ((S.sort (· ≤ ·)).reverse).Pairwise (fun a b => b < a) := by
    rw [List.pairwise_reverse]
    exact (Finset.sortedLT_sort S).pairwise
  generalize (S.sort (· ≤ ·)).reverse = l at hl hp
  match l, hl, hp with
  | d0 :: d1 :: d2 :: r, _, hp =>
    refine ⟨d0, d1, d2, r, rfl, ?_, ?_⟩
    · exact List.rel_of_pairwise_cons hp (by simp)
    · exact List.rel_of_pairwise_cons (List.Pairwise.of_cons hp) (by simp)
  | [], hl, _ => simp at hl; omega
  | [_], hl, _ => simp at hl; omega
  | [_, _], hl, _ => simp at hl; omega

theorem blk (n x : ℕ) (hn : 4 ≤ n) (hx : x < n) :
    ∃ d0 d1 d2 r, block n {x} = d1 :: d0 :: d2 :: r ∧ d1 < d0 ∧ d2 < d1 := by
  have hc : 3 ≤ (range n \ {x}).card := by
    rw [card_sdiff_of_subset (by simpa using hx)]; simp; omega
  obtain ⟨d0, d1, d2, r, he, h1, h2⟩ := struct3 _ hc
  exact ⟨d0, d1, d2, r, by simp only [block, descending, he, twist], h1, h2⟩

theorem cross (n x y : ℕ) (hn : 4 ≤ n) (hx : x < n) (hy : y < n) :
    block n {x} ++ [x] ≠ y :: block n {y} := by
  obtain ⟨d0, d1, d2, r, hb, h1, h2⟩ := blk n x hn hx
  obtain ⟨e0, e1, e2, s, hb', k1, k2⟩ := blk n y hn hy
  rw [hb, hb']
  intro h
  simp only [List.cons_append, List.cons.injEq] at h
  omega

theorem gaps_one (x : ℕ) (b : List ℕ) : gaps [x] b = {b ++ [x], x :: b} := by
  ext l
  simp only [gaps, mem_image, mem_range, mem_insert, mem_singleton, List.length_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    interval_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simp⟩

theorem place_one (n x : ℕ) : placements n {x} = {block n {x} ++ [x], x :: block n {x}} := by
  rw [placements, show (({x} : Finset ℕ).sort (· ≤ ·)) = [x] from Finset.sort_singleton _ _,
    show [x].permutations.toFinset = {[x]} by
      ext l; simp [List.mem_permutations, List.perm_singleton]]
  simp [gaps_one]

theorem sol : type_of% @main := by
  intro m
  set n := m + 4 with hn
  have hforb : forbidden m n = (range n).biUnion (fun x => {block n {x} ++ [x], x :: block n {x}}) := by
    simp only [forbidden, show ¬ (n < m + 3) by omega, if_false, show n - (m + 3) = 1 by omega,
      powersetCard_one, map_eq_image, image_biUnion]
    exact biUnion_congr rfl fun x _ => place_one n x
  have hcard : (forbidden m n).card = 2 * n := by
    rw [hforb, card_biUnion]
    · rw [sum_const_nat (m := 2), card_range]; · ring
      intro x hx
      rw [mem_range] at hx
      rw [card_insert_of_notMem (by simpa using cross n x x (by omega) hx hx), card_singleton]
    · intro x hx y hy hxy
      rw [mem_coe, mem_range] at hx hy
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      simp only [mem_insert, mem_singleton] at hl1 hl2
      rcases hl1 with rfl | rfl <;> rcases hl2 with h | h
      · exact hxy (by simpa using congrArg List.getLast? h)
      · exact cross n x y (by omega) hx hy h
      · exact cross n y x (by omega) hy hx h.symm
      · exact hxy (List.cons.inj h).1
  unfold T a242569
  rw [hcard]
  push_cast; ring


end OMA_A327722_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a327722.main := OMA_A327722_Proof.sol
