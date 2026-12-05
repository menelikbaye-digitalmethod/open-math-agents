import OMAStatements.S_mo_167669
import Mathlib

/-!
Proof of mo-167669. Take the complement `C̄₇` of the 7-cycle and blow every vertex up into a
clique `K_{m+1}` (lexicographic product `C̄₇[K_{m+1}]`), on `Fin 7 × Fin (m + 1)`. It is connected
of diameter `2`, regular of degree `m + 4(m+1)`, and from every vertex the layers have sizes
`1, 5m + 4, 2(m + 1)`, so the subdegrees are unimodal with peak at `1`. It is not
distance-regular: for the adjacent pairs `(0,0)-(2,0)` and `(0,0)-(3,0)` the numbers of common
neighbours are `4m + 2` and `3m + 1`.
-/

open OMA.S_mo_167669 Finset

namespace OMA.P_mo_167669

/-- Adjacency in the complement of the 7-cycle. -/
def A (a b : Fin 7) : Bool :=
  decide ((a.val + 7 - b.val) % 7 ≠ 0 ∧ (a.val + 7 - b.val) % 7 ≠ 1 ∧ (a.val + 7 - b.val) % 7 ≠ 6)

theorem A_symm : ∀ a b, A a b = A b a := by decide
theorem A_irrefl : ∀ a, A a a = false := by decide
theorem A_mid : ∀ a b, a ≠ b → A a b = false → ∃ c, A a c = true ∧ A c b = true := by decide

def G (m : ℕ) : SimpleGraph (Fin 7 × Fin (m + 1)) :=
  SimpleGraph.fromRel fun u v => u.1 = v.1 ∨ A u.1 v.1 = true

instance (m : ℕ) : DecidableRel (G m).Adj := fun u v => by
  unfold G; infer_instance

theorem adj_iff (m : ℕ) (u v : Fin 7 × Fin (m + 1)) :
    (G m).Adj u v ↔ u ≠ v ∧ (u.1 = v.1 ∨ A u.1 v.1 = true) := by
  simp only [G, SimpleGraph.fromRel_adj, ne_eq, and_congr_right_iff]
  intro _
  rw [A_symm v.1 u.1]
  constructor
  · rintro (h | h)
    · exact h
    · rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
  · intro h; exact Or.inl h

theorem dist_le_two (m : ℕ) (u v : Fin 7 × Fin (m + 1)) : (G m).dist u v ≤ 2 := by
  by_cases huv : u = v
  · subst huv; simp
  by_cases hadj : (G m).Adj u v
  · exact (SimpleGraph.dist_le hadj.toWalk).trans (by simp)
  · have hab : u.1 ≠ v.1 := fun e => hadj ((adj_iff m u v).2 ⟨huv, Or.inl e⟩)
    have hA : A u.1 v.1 = false := by
      by_contra h; exact hadj ((adj_iff m u v).2 ⟨huv, Or.inr (by simpa using h)⟩)
    obtain ⟨c, h1, h2⟩ := A_mid u.1 v.1 hab hA
    have a1 : (G m).Adj u (c, 0) := (adj_iff m _ _).2 ⟨fun e => by
      have := congrArg Prod.fst e; simp at this; rw [this, A_irrefl] at h1; exact absurd h1 (by simp),
      Or.inr h1⟩
    have a2 : (G m).Adj (c, 0) v := (adj_iff m _ _).2 ⟨fun e => by
      have := congrArg Prod.fst e; simp at this; rw [this, A_irrefl] at h2; exact absurd h2 (by simp),
      Or.inr h2⟩
    exact (SimpleGraph.dist_le (a1.toWalk.append a2.toWalk)).trans (by simp)

theorem reach (m : ℕ) (u v : Fin 7 × Fin (m + 1)) : (G m).Reachable u v := by
  by_contra h
  have := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).2 (Or.inr h)
  by_cases huv : u = v
  · exact h (huv ▸ SimpleGraph.Reachable.refl u)
  · by_cases hadj : (G m).Adj u v
    · exact h hadj.reachable
    · have hab : u.1 ≠ v.1 := fun e => hadj ((adj_iff m u v).2 ⟨huv, Or.inl e⟩)
      have hA : A u.1 v.1 = false := by
        by_contra h'; exact hadj ((adj_iff m u v).2 ⟨huv, Or.inr (by simpa using h')⟩)
      obtain ⟨c, h1, h2⟩ := A_mid u.1 v.1 hab hA
      have a1 : (G m).Adj u (c, 0) := (adj_iff m _ _).2 ⟨fun e => by
        have := congrArg Prod.fst e; simp at this; rw [this, A_irrefl] at h1; exact absurd h1 (by simp),
        Or.inr h1⟩
      have a2 : (G m).Adj (c, 0) v := (adj_iff m _ _).2 ⟨fun e => by
        have := congrArg Prod.fst e; simp at this; rw [this, A_irrefl] at h2; exact absurd h2 (by simp),
        Or.inr h2⟩
      exact h (a1.reachable.trans a2.reachable)

theorem dist_two_iff (m : ℕ) (u v : Fin 7 × Fin (m + 1)) :
    (G m).dist u v = 2 ↔ u ≠ v ∧ ¬ (G m).Adj u v := by
  constructor
  · intro h
    refine ⟨fun e => by subst e; simp at h, fun ha => ?_⟩
    rw [← SimpleGraph.dist_eq_one_iff_adj] at ha; omega
  · rintro ⟨h1, h2⟩
    have hle := dist_le_two m u v
    have h0 : (G m).dist u v ≠ 0 := fun h => h1 (((reach m u v).dist_eq_zero_iff).1 h)
    have h1' : (G m).dist u v ≠ 1 := fun h => h2 (SimpleGraph.dist_eq_one_iff_adj.1 h)
    omega

theorem card_prod (m : ℕ) (Q : Fin 7 → Fin (m + 1) → Prop) [∀ a b, Decidable (Q a b)] :
    Nat.card {v : Fin 7 × Fin (m + 1) // Q v.1 v.2} =
      ∑ b : Fin 7, (univ.filter fun j : Fin (m + 1) => Q b j).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  rw [card_filter]

theorem card_prod2 (m : ℕ) (Q : Fin 7 × Fin (m + 1) → Prop) [DecidablePred Q] :
    Nat.card {v : Fin 7 × Fin (m + 1) // Q v} =
      ∑ b : Fin 7, (univ.filter fun j : Fin (m + 1) => Q (b, j)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  rw [card_filter]

theorem inner_ne (m : ℕ) (i : Fin (m + 1)) :
    (univ.filter fun j : Fin (m + 1) => j ≠ i).card = m := by
  rw [filter_ne' univ i, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; rfl

theorem inner_adj (m : ℕ) (a b : Fin 7) (i : Fin (m + 1)) :
    (univ.filter fun j : Fin (m + 1) => (a, i) ≠ (b, j) ∧ (a = b ∨ A a b = true)).card =
      if b = a then m else if A a b = true then m + 1 else 0 := by
  by_cases hb : b = a
  · subst hb
    rw [if_pos rfl]
    calc _ = (univ.filter fun j : Fin (m + 1) => j ≠ i).card := by
            congr 1; ext j
            simp only [mem_filter, mem_univ, true_and, ne_eq, Prod.mk.injEq, true_or, and_true]
            exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩
      _ = m := inner_ne m i
  · rw [if_neg hb]
    split_ifs with hA
    · rw [filter_true_of_mem (fun j _ => ⟨fun e => hb (congrArg Prod.fst e).symm, Or.inr hA⟩)]
      simp
    · rw [filter_false_of_mem (fun j _ h => by
        rcases h.2 with e | e
        · exact hb e.symm
        · exact hA e)]
      simp

theorem inner_far (m : ℕ) (a b : Fin 7) (i : Fin (m + 1)) :
    (univ.filter fun j : Fin (m + 1) =>
        (a, i) ≠ (b, j) ∧ ¬ ((a, i) ≠ (b, j) ∧ (a = b ∨ A a b = true))).card =
      if b = a then 0 else if A a b = true then 0 else m + 1 := by
  by_cases hb : b = a
  · subst hb
    rw [if_pos rfl, card_eq_zero, filter_eq_empty_iff]
    intro j _ h
    exact h.2 ⟨h.1, Or.inl rfl⟩
  · rw [if_neg hb]
    split_ifs with hA
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro j _ h
      exact h.2 ⟨h.1, Or.inr hA⟩
    · rw [filter_true_of_mem (fun j _ => ⟨fun e => hb (congrArg Prod.fst e).symm, fun h => by
        rcases h.2 with e | e
        · exact hb e.symm
        · exact hA e⟩)]
      simp

end OMA.P_mo_167669

open OMA.P_mo_167669 in
theorem OMA.solution : type_of% @OMA.S_mo_167669.main := by
  intro N
  have hconn : (G N).Connected := ⟨fun u v => reach N u v⟩
  have hl1 : ∀ x : Fin 7 × Fin (N + 1), layerSize (G N) x 1 = 5 * N + 4 := by
    intro x
    unfold layerSize
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun y => SimpleGraph.dist_eq_one_iff_adj.trans
      (adj_iff N x y)))]
    rw [card_prod N (fun b j => x ≠ (b, j) ∧ (x.1 = b ∨ A x.1 b = true))]
    obtain ⟨a, i⟩ := x
    simp only [inner_adj]
    fin_cases a <;> simp [Fin.sum_univ_seven, A] <;> omega
  have hl2 : ∀ x : Fin 7 × Fin (N + 1), layerSize (G N) x 2 = 2 * N + 2 := by
    intro x
    unfold layerSize
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun y => (dist_two_iff N x y).trans
      (and_congr_right' (not_congr (adj_iff N x y)))))]
    rw [card_prod N (fun b j => x ≠ (b, j) ∧ ¬ (x ≠ (b, j) ∧ (x.1 = b ∨ A x.1 b = true)))]
    obtain ⟨a, i⟩ := x
    simp only [inner_far]
    fin_cases a <;> simp [Fin.sum_univ_seven, A] <;> omega
  have hl0 : ∀ x : Fin 7 × Fin (N + 1), layerSize (G N) x 0 = 1 := by
    intro x
    unfold layerSize
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun y => (reach N x y).dist_eq_zero_iff))]
    simp
  have hbig : ∀ x : Fin 7 × Fin (N + 1), ∀ i, 3 ≤ i → layerSize (G N) x i = 0 := by
    intro x i hi
    unfold layerSize
    rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨y, hy⟩
    have := dist_le_two N x y
    omega
  refine ⟨Fin 7 × Fin (N + 1), inferInstance, G N, ?_, hconn, ⟨5 * N + 4, hl1⟩, ?_, ?_⟩
  · simp [Nat.card_eq_fintype_card]
    omega
  · intro x
    have hd : (G N).dist x (x.1 + 3, 0) ≤ (G N).diam :=
      SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.1 hconn)
    have hadj : (G N).Adj x (x.1 + 3, 0) := by
      refine (adj_iff N _ _).2 ⟨fun e => ?_, Or.inr ?_⟩
      · have := congrArg Prod.fst e
        obtain ⟨a, i⟩ := x
        fin_cases a <;> simp at this
      · obtain ⟨a, i⟩ := x
        fin_cases a <;> simp [A]
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj] at hd
    refine ⟨1, hd, ?_, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst this
      rw [hl0, hl1]; omega
    · intro i hi _
      rcases Nat.lt_or_ge i 2 with h | h
      · have : i = 1 := by omega
        subst this
        rw [hl1, hl2]; omega
      · rw [hbig x (i + 1) (by omega)]; omega
  · intro h
    have hd1 : (G N).dist ((0 : Fin 7), (0 : Fin (N + 1))) ((2 : Fin 7), (0 : Fin (N + 1))) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.2 ((adj_iff N _ _).2 ⟨by simp [Prod.ext_iff], Or.inr rfl⟩)
    have hd2 : (G N).dist ((0 : Fin 7), (0 : Fin (N + 1))) ((3 : Fin 7), (0 : Fin (N + 1))) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.2 ((adj_iff N _ _).2 ⟨by simp [Prod.ext_iff], Or.inr rfl⟩)
    have key := h ((0 : Fin 7), (0 : Fin (N + 1))) ((2 : Fin 7), (0 : Fin (N + 1)))
      ((0 : Fin 7), (0 : Fin (N + 1))) ((3 : Fin 7), (0 : Fin (N + 1))) (hd1.trans hd2.symm) 1
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun z => and_congr_right'
        (SimpleGraph.dist_eq_one_iff_adj (G := G N)))),
      Nat.card_congr (Equiv.subtypeEquivRight (fun z => and_congr_right'
        (SimpleGraph.dist_eq_one_iff_adj (G := G N))))] at key
    simp only [adj_iff] at key
    simp only [card_prod2] at key
    simp [Fin.sum_univ_seven, A, Prod.ext_iff, filter_ne'] at key
    try omega
