import OMAStatements.S_opg_jorgensens_conjecture
import Mathlib

namespace OMA.R_opg_jorgensens_conjecture_R1

open OMA.S_opg_jorgensens_conjecture SimpleGraph

/-- Every `k`-connected graph has minimum degree at least `k`. -/
lemma isKConnected_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : IsKConnected G k) (v : V) : k ≤ G.degree v := by
  by_contra hlt
  push Not at hlt
  let S : Finset V := G.neighborFinset v
  have hS_card : S.card < k := by
    rw [G.card_neighborFinset_eq_degree]
    exact hlt
  have hconn := hk.2 S hS_card
  have hv_not : v ∉ S := G.notMem_neighborFinset_self v
  have h_insert_lt : (insert v S).card < Fintype.card V := by
    rw [Finset.card_insert_of_notMem hv_not]
    have := hk.1
    omega
  have h_diff_ne : (Finset.univ \ insert v S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ insert v S := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨w, hw⟩ := h_diff_ne
  rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hw
  have hwv : v ≠ w := Ne.symm hw.2.1
  have hw_not : w ∉ S := hw.2.2
  have hreach := hconn.preconnected ⟨v, hv_not⟩ ⟨w, hw_not⟩
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact hwv rfl
  | @cons _ u _ hu _ =>
    have hu_adj : G.Adj v u := hu
    exact u.property ((G.mem_neighborFinset v u.val).mpr hu_adj)

/-- A `6`-connected graph on `7` vertices is complete, hence contains a `K_6` minor. -/
lemma card_seven_hasK6Minor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 7) (h6 : IsKConnected G 6) :
    HasK6Minor G := by
  have hadj_all : ∀ u v : V, u ≠ v → G.Adj u v := by
    intro u v huv
    have hdeg : 6 ≤ (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]
      exact isKConnected_le_degree G h6 u
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
      intro x hx
      rw [Finset.mem_erase]
      exact ⟨(G.ne_of_adj ((G.mem_neighborFinset u x).mp hx)).symm, Finset.mem_univ x⟩
    have herase_card : (Finset.univ.erase u : Finset V).card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
    have heq : G.neighborFinset u = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← G.mem_neighborFinset, heq, Finset.mem_erase]
    exact ⟨huv.symm, Finset.mem_univ v⟩
  let e := (Fintype.equivFin V).symm
  let B : Fin 6 → Set V := fun i => {e ⟨i.val, by omega⟩}
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨_, Set.mem_singleton _⟩
  · intro i j hij
    rw [Set.disjoint_singleton]
    intro heq
    apply hij
    have hfin := e.injective heq
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · intro i
    refine { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_, nonempty := ⟨⟨_, Set.mem_singleton _⟩⟩ }
    have hxy : x = y := (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
    subst hxy
    exact Reachable.refl _
  · intro i j hij
    refine ⟨e ⟨i.val, by omega⟩, Set.mem_singleton _, e ⟨j.val, by omega⟩, Set.mem_singleton _,
      hadj_all _ _ ?_⟩
    intro heq
    apply hij
    have hfin := e.injective heq
    exact Fin.ext (by simpa using congrArg Fin.val hfin)

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = 8 → IsKConnected G 6 → ¬ HasK6Minor G → IsApex G

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    9 ≤ Fintype.card V → IsKConnected G 6 → ¬ HasK6Minor G → IsApex G

theorem main : H1 → H2 → type_of% @OMA.S_opg_jorgensens_conjecture.main := by
  classical
  intro h1 h2 V _ G h6 hnoK6
  have hgt6 : 6 < Fintype.card V := h6.1
  rcases Nat.lt_or_eq_of_le hgt6 with hgt7 | h7
  · rcases Nat.lt_or_eq_of_le hgt7 with hgt8 | h8
    · exact h2 V G hgt8 h6 hnoK6
    · exact h1 V G h8.symm h6 hnoK6
  · exact absurd (card_seven_hasK6Minor G h7.symm h6) hnoK6

end OMA.R_opg_jorgensens_conjecture_R1
