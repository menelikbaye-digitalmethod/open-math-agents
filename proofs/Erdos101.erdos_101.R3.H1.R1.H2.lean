import OMAReductions.R_Erdos101_erdos_101_R3_H1_R1

/-!
# Step Erdos101.erdos_101.R3.H1.R1.H2

The ordered-pair proof is adapted from @ChristFollower873461's PR #43786,
head 844799e1a052b3ca2e223ec43f36e6d83ee7f18d. The only mathematical change to
that proof replaces the manual union-inclusion argument with
`Finset.biUnion_subset` and `Finset.offDiag_mono`.

The merged proof credits @SulkBash and @ubuwaits for its counting lemmas;
the parent reduction is credited to @PetrouilFan. Their attribution is retained here.
-/

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H1_R1.H2 := by
  intro S A rich
  let points := fun L : AffineSubspace ℝ ℝ² => S.filter (· ∈ L)
  let pairs := fun L => (points L).offDiag
  have count L (h : L ∈ A) : (pairs L).card = 12 := by
    have coe : (points L : Set ℝ²) = (L : Set ℝ²) ∩ S := by ext; simp [points, and_comm]
    have four : (points L).card = 4 := by rw [← Set.ncard_coe_finset, coe]; exact (rich L h).2
    simp [pairs, offDiag_card, four]
  have unique L (h : L ∈ A) (x : ℝ² × ℝ²) (hx : x ∈ pairs L) :
      line[ℝ,x.1,x.2] = L := by
    obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp hx
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := rich L h
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp' hq' hne
  have disjoint : (A : Set _).PairwiseDisjoint pairs := by
    intro L hL M hM hne
    exact Finset.disjoint_left.mpr fun _ h₁ h₂ => hne ((unique L hL _ h₁).symm.trans (unique M hM _ h₂))
  have sub : A.biUnion pairs ⊆ S.offDiag :=
    biUnion_subset.mpr (fun _ _ => offDiag_mono (filter_subset _ _))
  have bound := card_le_card sub
  rw [card_biUnion disjoint, offDiag_card, sum_congr rfl count] at bound
  simpa [Nat.mul_sub, Nat.mul_comm] using bound
