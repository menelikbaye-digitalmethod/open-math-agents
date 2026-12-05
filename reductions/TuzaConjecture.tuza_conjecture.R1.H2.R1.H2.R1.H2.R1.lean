import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
Reduction of step TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1.H2 (Tuza's bound for graphs with
`ν ≥ 4` and no reducible triangle).

Say that a set `F` of at most `2k` edges is a drop when deleting it lowers `ν` by at least `k`.
If `F` is a drop, a cover of the rest plus `F` covers `G`, so the bound for the smaller graph gives
the bound for `G`. By induction on `ν` the step therefore follows from

* `H1`: the bound for every graph with `ν ≤ 3`;
* `H2`: the bound for the graphs with `ν = 4` and no drop with `1 ≤ k < ν`, when some triangle
  `a b c` has three distinct further apexes `x` on `ab`, `y` on `ac`, `z` on `bc`;
* `H3`: the same when no triangle has three such apexes;
* `H4`: the bound for the graphs with `ν ≥ 5` and no drop with `1 ≤ k < ν`.

A reducible triangle gives a drop with `k = 1`, so `H2`, `H3`, `H4` ask for less than the step did.
Credit: @UrielSC26
-/

namespace OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1

open TuzaConjecture
open OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1 (exists_cover cover_ge)

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), trianglePackingNumber G ≤ 3 →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), trianglePackingNumber G = 4 →
    (∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G → F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k) →
    (∃ a b c x y z : V, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ G.Adj a x ∧ G.Adj b x ∧
      G.Adj a y ∧ G.Adj c y ∧ G.Adj b z ∧ G.Adj c z ∧
      x ≠ c ∧ y ≠ b ∧ z ≠ a ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), trianglePackingNumber G = 4 →
    (∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G → F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k) →
    ¬ (∃ a b c x y z : V, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ G.Adj a x ∧ G.Adj b x ∧
      G.Adj a y ∧ G.Adj c y ∧ G.Adj b z ∧ G.Adj c z ∧
      x ≠ c ∧ y ≠ b ∧ z ≠ a ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 5 ≤ trianglePackingNumber G →
    (∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G → F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

section lemmas

variable {V : Type} [Fintype V]

omit [Fintype V] in
/-- A cover of what is left after deleting `F`, plus the edges of `F`, covers `G`. -/
lemma cover_le_deleteEdges_add (G : SimpleGraph V) (F : Finset (Sym2 V)) :
    triangleCoverNumber G ≤
      triangleCoverNumber (G.deleteEdges (F : Set (Sym2 V))) + F.card := by
  obtain ⟨C, hC, hCc⟩ := exists_cover (G.deleteEdges (F : Set (Sym2 V)))
  have hle : G.deleteEdges (F : Set (Sym2 V)) ≤ G := SimpleGraph.deleteEdges_le _
  have hcov : IsTriangleCover G (C ∪ ((F : Set (Sym2 V)) ∩ G.edgeSet)) := by
    refine ⟨?_, fun t ht => ?_⟩
    · rintro g (hg | hg)
      · exact SimpleGraph.edgeSet_mono hle (hC.1 hg)
      · exact hg.2
    · by_cases h : ∃ g ∈ (F : Set (Sym2 V)) ∩ G.edgeSet, ∀ x ∈ g, x ∈ t
      · obtain ⟨g, hg, hgt⟩ := h
        exact ⟨g, Or.inr hg, hgt⟩
      · have ht' : (G.deleteEdges (F : Set (Sym2 V))).IsNClique 3 t := by
          refine ⟨fun u hu w hw huw => ?_, ht.2⟩
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨ht.1 hu hw huw, fun hmem => h ⟨s(u, w), ⟨hmem, ht.1 hu hw huw⟩, fun x hx => ?_⟩⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact Finset.mem_coe.1 hu
          · exact Finset.mem_coe.1 hw
        obtain ⟨g, hg, hgt⟩ := hC.2 t ht'
        exact ⟨g, Or.inl hg, hgt⟩
  have h1 := cover_ge G hcov
  have h2 := Set.ncard_union_le C ((F : Set (Sym2 V)) ∩ G.edgeSet)
  have h3 : ((F : Set (Sym2 V)) ∩ G.edgeSet).ncard ≤ F.card := by
    have h := Set.ncard_le_ncard
      (Set.inter_subset_left : (F : Set (Sym2 V)) ∩ G.edgeSet ⊆ (F : Set (Sym2 V)))
      (Finset.finite_toSet F)
    rwa [Set.ncard_coe_finset] at h
  omega

end lemmas

theorem main : H1 → H2 → H3 → H4 → OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  -- the bound for every graph, by strong induction on `ν`
  have key : ∀ n : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      trianglePackingNumber G = n → triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V _ G hn
      rcases Nat.lt_or_ge n 4 with hlt | hge
      · exact h1 V G (by omega)
      by_cases hdrop : ∃ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k ∧ F.card ≤ 2 * k ∧
          trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k ≤ trianglePackingNumber G
      · obtain ⟨k, F, hk, hF, hν⟩ := hdrop
        have hi := ih (trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V)))) (by omega) V
          (G.deleteEdges (F : Set (Sym2 V))) rfl
        have hτ := cover_le_deleteEdges_add G F
        omega
      · have hrobust : ∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G →
            F.card ≤ 2 * k →
            trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k := by
          intro k F hk _ hF
          by_contra hno
          exact hdrop ⟨k, F, hk, hF, by omega⟩
        rcases Nat.lt_or_ge n 5 with hlt5 | hge5
        · by_cases hapex : ∃ a b c x y z : V, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ G.Adj a x ∧
              G.Adj b x ∧ G.Adj a y ∧ G.Adj c y ∧ G.Adj b z ∧ G.Adj c z ∧
              x ≠ c ∧ y ≠ b ∧ z ≠ a ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z
          · exact h2 V G (by omega) hrobust hapex
          · exact h3 V G (by omega) hrobust hapex
        · exact h4 V G (by omega) hrobust
  intro V _ G _ _
  exact key _ V G rfl

end OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1
