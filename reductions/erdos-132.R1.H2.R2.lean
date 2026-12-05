import OMAReductions.R_erdos_132_R1
import Mathlib

/-! # Rare distances from a line-covered subset with unrestricted outliers

For L large distances, each covering line contributes at most 2L possible
endpoints from its ordered sample. Each circle around a pin meets a line at
most twice. Thus at each selected distance the core supplies at most 2Lm²
unordered core-core pairs and at most 2mt mixed pairs, for m lines and t
outliers. H1 isolates that geometric estimate in ordered-pair form.

The same outlier pairs cannot be charged repeatedly at different distances.
The theorem below carries out that global accounting. H2 only concerns sets
for which every line-covered subset fails the resulting numerical test.
The k=2, t=0 endpoint method is due to @yhay81 on erdos-132.R1.H1.R2.H2;
the disjoint-fiber argument extends the budget in erdos-132.R1.H2.R1.
-/

namespace OMA.R_erdos_132_R1_H2_R2

open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

/-- At L selected distances bound the pairs incident to the line-covered core.
All ordered pairs entirely among the outliers are retained, distance by distance. -/
def H1 : Prop :=
  ∀ (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (C : Finset (Finset (EuclideanSpace ℝ (Fin 2)))),
    B ⊆ A → C.Nonempty → B ⊆ C.biUnion id →
    (∀ l ∈ C, Collinear ℝ (l : Set (EuclideanSpace ℝ (Fin 2)))) →
    ∀ L ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card,
      ∃ T : Finset ℝ, T ⊆ A.offDiag.image (fun p => dist p.1 p.2) ∧ T.card=L ∧
        ∀ d ∈ T, (A.offDiag.filter (fun p => dist p.1 p.2=d)).card ≤
          4*L*C.card^2 + 4*C.card*(A\B).card +
            ((A\B).offDiag.filter (fun p => dist p.1 p.2=d)).card

/-- A candidate with too few rare distances must defeat the outlier-pair test
for every subset covered by finitely many collinear samples. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ A.card →
    (A.offDiag.image (fun p => dist p.1 p.2)).card+2 ≤ A.card/2+k →
    (∀ (B : Finset (EuclideanSpace ℝ (Fin 2)))
      (C : Finset (Finset (EuclideanSpace ℝ (Fin 2)))),
      B ⊆ A → C.Nonempty → B ⊆ C.biUnion id →
      (∀ l ∈ C, Collinear ℝ (l : Set (EuclideanSpace ℝ (Fin 2)))) →
      ∀ b e : ℕ, k+b ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card →
        2*(k+b)*C.card^2+2*C.card*(A\B).card+e ≤ A.card →
        (b+1)*(2*e+1) ≤ (A\B).offDiag.card) →
    k ≤ (rareDistances A).card

lemma outlier_budget {A O : Finset (EuclideanSpace ℝ (Fin 2))} {T : Finset ℝ}
    {k b e M : ℕ} (sub : T ⊆ A.offDiag.image (fun p => dist p.1 p.2))
    (size : k+b ≤ T.card) (capacity : M + 2*e ≤ 2*A.card)
    (edge : ∀ d ∈ T, (A.offDiag.filter (fun p => dist p.1 p.2=d)).card ≤
      M + (O.offDiag.filter (fun p => dist p.1 p.2=d)).card)
    (total : O.offDiag.card < (b+1)*(2*e+1)) : k ≤ (rareDistances A).card := by
  classical
  let F := T \ rareDistances A
  let f (p : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2)) := dist p q
  have heavy (d : ℝ) (hd : d ∈ F) : 2*e+1 ≤ (O.offDiag.filter (fun p => f p.1 p.2=d)).card := by
    obtain ⟨ht,hr⟩ := mem_sdiff.mp hd
    have real := sub ht
    have pos := OMA.R_erdos_132_R1.multiplicity_pos real
    have big : A.card < pairMultiplicity A d := by
      by_contra! small
      exact hr (mem_filter.mpr ⟨real,pos,small⟩)
    change A.card < (A.offDiag.filter (fun p => dist p.1 p.2=d)).card / 2 at big
    have up := edge d ht
    dsimp [f]
    omega
  have m : F.card*(2*e+1) ≤ O.offDiag.card := calc
    _ = ∑ _d ∈ F, (2*e+1) := by simp
    _ ≤ ∑ d ∈ F, (O.offDiag.filter (fun p => f p.1 p.2=d)).card :=
      sum_le_sum heavy
    _ = (O.offDiag.filter (fun p => f p.1 p.2 ∈ F)).card :=
      sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ O.offDiag.card := card_filter_le _ _
  have fb : F.card ≤ b := by
    by_contra! gt
    exact (not_lt_of_ge ((Nat.mul_le_mul_right (2*e+1) gt).trans m)) total
  have cover : T ⊆ F ∪ rareDistances A := by
    intro d hd
    by_cases hr : d ∈ rareDistances A
    · exact mem_union_right _ hr
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hd,hr⟩)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  omega

theorem main : H1 → H2 → OMA.R_erdos_132_R1.H2 := by
  classical
  intro geom rest k
  obtain ⟨N,hN⟩ := rest k
  refine ⟨N,?_⟩
  intro A large few
  by_contra! bad
  apply (not_le_of_gt bad) (hN A large few ?_)
  intro B C sub nonempty cov col b e width cap
  by_contra! small
  obtain ⟨T,subT,hT,hpairs⟩ := geom A B C sub nonempty cov col (k+b) width
  apply (not_le_of_gt bad) (outlier_budget (O:=A\B) (T:=T) (b:=b) (e:=e) subT hT.ge ?_ hpairs small)
  nlinarith only [cap]

end OMA.R_erdos_132_R1_H2_R2
