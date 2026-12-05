import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1
import Mathlib

/-!
# A maximal disjoint subfamily meets every member

Step H2 of reduction R2.H1.R1.H2.R2.H1.R2.H1.R1.H2.R1 of Erdős 142 (reduction by @pmcao): for a
finite family F of nonempty sets of at most three naturals there is a pairwise disjoint
subfamily P whose union has at most 3 |P| points and meets every member of F.

Proof. Take a pairwise disjoint subfamily P of F with the largest number of members. Its union
has at most 3 |P| points because each member has at most three. If some e in F missed the
union, then e would not be in P (members are nonempty) and adding e to P would give a larger
pairwise disjoint subfamily.
-/

namespace OMAMaximalDisjoint

/-- A maximal pairwise disjoint subfamily of a family of nonempty sets of size at most 3 meets
every member of the family, and its union has at most three times as many points as members. -/
theorem maximal (F : Finset (Finset ℕ)) (hF : ∀ e ∈ F, e.Nonempty ∧ e.card ≤ 3) :
    ∃ P ⊆ F, (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
      (P.biUnion id).card ≤ 3 * P.card ∧ ∀ e ∈ F, ∃ x ∈ e, x ∈ P.biUnion id := by
  classical
  have hne : (F.powerset.filter
      (fun P : Finset (Finset ℕ) => (P : Set (Finset ℕ)).PairwiseDisjoint id)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset F, by simp⟩⟩
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  have hPF : P ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
  have hPd : (P : Set (Finset ℕ)).PairwiseDisjoint id := (Finset.mem_filter.mp hP).2
  refine ⟨P, hPF, hPd, ?_, ?_⟩
  · calc (P.biUnion id).card ≤ ∑ e ∈ P, (id e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ P, 3 := Finset.sum_le_sum (fun e he => (hF e (hPF he)).2)
      _ = 3 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro e he
    by_cases heP : e ∈ P
    · obtain ⟨x, hx⟩ := (hF e he).1
      exact ⟨x, hx, Finset.mem_biUnion.mpr ⟨e, heP, hx⟩⟩
    · by_contra hno
      have hno' : ∀ x ∈ e, x ∉ P.biUnion id := fun x hx hxP => hno ⟨x, hx, hxP⟩
      have hdisj : ((insert e P : Finset (Finset ℕ)) : Set (Finset ℕ)).PairwiseDisjoint id := by
        rw [Finset.coe_insert]
        apply Set.PairwiseDisjoint.insert hPd
        intro f hf _
        change Disjoint e f
        rw [Finset.disjoint_left]
        intro x hxe hxf
        exact hno' x hxe (Finset.mem_biUnion.mpr ⟨f, hf, hxf⟩)
      have hmem : insert e P ∈ F.powerset.filter
          (fun P : Finset (Finset ℕ) => (P : Set (Finset ℕ)).PairwiseDisjoint id) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset he hPF), hdisj⟩
      have hle := hmax _ hmem
      rw [Finset.card_insert_of_notMem heP] at hle
      omega

end OMAMaximalDisjoint

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1.H2 :=
  fun F hF => OMAMaximalDisjoint.maximal F hF
