import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R6
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
A maximal packing of disjoint three-term progressions leaves a three-free remainder.
When that remainder contains at least half the host, unit coordinate vectors give a
chart with one squared radius and no exceptions. Otherwise the packing contains at
least a twelfth of the host size in triples of one step parity. The two remaining
chart problems concern even-step and odd-step packings, respectively.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R6_H1_R1

open Finset

-- Maximal-packing argument adapted from @bennybuoy's PR #69130.
private lemma pack_triples (A : Finset ℕ) :
    ∃ M : Finset (Finset ℕ), (∀ T ∈ M, (T : Set ℕ).IsAPOfLength 3) ∧
      (M : Set (Finset ℕ)).PairwiseDisjoint id ∧ M.biUnion id ⊆ A ∧
      ((A \ M.biUnion id : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  let packs := A.powerset.powerset.filter fun (M : Finset (Finset ℕ)) =>
    (∀ T ∈ M, (T : Set ℕ).IsAPOfLength 3) ∧ (M : Set (Finset ℕ)).PairwiseDisjoint id
  have he : ∅ ∈ packs := by simp [packs]
  obtain ⟨M, hM, hmax⟩ := packs.exists_max_image Finset.card ⟨∅, he⟩
  obtain ⟨hsub, htriple, hdis⟩ := Finset.mem_filter.mp hM
  have hunion : M.biUnion id ⊆ A := by
    intro x hx
    obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_powerset.mp (Finset.mem_powerset.mp hsub hT) hxT
  refine ⟨M, htriple, hdis, hunion, ?_⟩
  intro S hS hAP
  have hfin := (A \ M.biUnion id).finite_toSet.subset hS
  let T := hfin.toFinset
  have hcoe : (T : Set ℕ) = S := hfin.coe_toFinset
  have ht : T ⊆ A \ M.biUnion id := by
    intro x hx
    exact hS (hcoe ▸ (show x ∈ (T : Set ℕ) from hx))
  have hd (U) (hU : U ∈ M) : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro x hx hxU
    exact (Finset.mem_sdiff.mp (ht hx)).2 (Finset.mem_biUnion.mpr ⟨U, hU, hxU⟩)
  have hnew : T ∉ M := by
    intro hT
    have hEmpty : T = ∅ := disjoint_self.mp (hd T hT)
    have : S = ∅ := by rw [← hcoe, hEmpty]; simp
    exact Set.not_isAPOfLength_empty (by decide : 0 < (3 : ℕ∞)) (this ▸ hAP)
  have hins : insert T M ∈ packs := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset
      (Finset.mem_powerset.mpr (ht.trans Finset.sdiff_subset)) (Finset.mem_powerset.mp hsub)), ?_, ?_⟩
    · exact (Finset.forall_mem_insert T M _).mpr ⟨hcoe ▸ hAP, htriple⟩
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hnew]
      exact ⟨hdis, hd⟩
  have hle := hmax _ hins
  rw [Finset.card_insert_of_notMem hnew] at hle
  omega

private theorem halfFreeChart {N : ℕ} {A B : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hB : B ⊆ A) (hfree : (B : Set ℕ).IsAPOfLengthFree 3)
    (hne : B.Nonempty) (hhalf : A.card ≤ 2 * B.card) :
    ∃ B' ⊆ A, B'.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
      Set.InjOn φ (B' : Set ℕ) ∧
      (∀ a t : ℕ, 0 < t → a ∈ B' → a + t ∈ B' → a + 2 * t ∈ B' →
        (¬ ∀ i, φ a i + φ (a + 2 * t) i = 2 * φ (a + t) i) → (a,t) ∈ E) ∧
      A.card ^ 3 * ((B'.image (fun x => ∑ i, (φ x i) ^ 2)).card) ^ 2 * (B'.card + E.card)
        ≤ 4 * N * B'.card ^ 3 := by
  classical
  let φ : ℕ → Fin (N + 1) → ℤ := fun x i => if i.val = x then 1 else 0
  have hle (x : ℕ) (hx : x ∈ B) : x < N + 1 :=
    Nat.lt_succ_of_le (mem_Icc.mp (hA (hB hx))).2
  have hinj : Set.InjOn φ (B : Set ℕ) := by
    intro x hx y _ hxy
    have he := congrFun hxy ⟨x, hle x hx⟩
    by_contra hn
    simp [φ, hn] at he
  have hnorm (x : ℕ) (hx : x ∈ B) : ∑ i, (φ x i) ^ 2 = 1 := by
    let j : Fin (N + 1) := ⟨x, hle x hx⟩
    rw [sum_eq_single j]
    · simp [φ, j]
    · intro i _ hi
      have hix : i.val ≠ x := fun e => hi (Fin.ext e)
      simp [φ, hix]
    · simp
  have hradius : (B.image (fun x => ∑ i, (φ x i) ^ 2)).card ≤ 1 := by
    refine (card_le_card ?_).trans (by simp : ({(1 : ℤ)} : Finset ℤ).card ≤ 1)
    rintro _ hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    simpa using hnorm x hx
  refine ⟨B, hB, hne, N + 1, φ, ∅, hinj, ?_, ?_⟩
  · intro a t ht ha hmid hend _
    exfalso
    apply (OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by decide) hfree)
    refine ⟨a, t, ht, fun i hi => ?_⟩
    change i < 3 at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simpa using ha
    · simpa using hmid
    · exact hend
  · have hcard : A.card ≤ N := (card_le_card hA).trans (by simp)
    simp only [card_empty, add_zero]
    calc
      _ ≤ A.card ^ 3 * 1 ^ 2 * B.card := by gcongr
      _ = A.card * A.card ^ 2 * B.card := by ring
      _ ≤ N * (2 * B.card) ^ 2 * B.card := by gcongr
      _ = 4 * N * B.card ^ 3 := by ring

def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Finset.Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 ≤ N*A.card →
    ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card ≤ A.card ^ 2 →
    ∀ M : Finset (Finset ℕ), M.biUnion id ⊆ A →
      (M : Set (Finset ℕ)).PairwiseDisjoint id →
      (∀ T ∈ M, ∃ a d : ℕ, Even d ∧ (T : Set ℕ).IsAPOfLengthWith 3 a d) →
      A.card ≤ 12 * M.card →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ×ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∈B →
        (¬∀ i, φ a i + φ (a+2*t) i = 2*φ (a+t) i) → (a,t)∈E) ∧
      A.card^3 * ((B.image (fun x => ∑ i, (φ x i)^2)).card)^2 * (B.card+E.card)
        ≤ K*N*B.card^3

def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Finset.Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 ≤ N*A.card →
    ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card ≤ A.card ^ 2 →
    ∀ M : Finset (Finset ℕ), M.biUnion id ⊆ A →
      (M : Set (Finset ℕ)).PairwiseDisjoint id →
      (∀ T ∈ M, ∃ a d : ℕ, Odd d ∧ (T : Set ℕ).IsAPOfLengthWith 3 a d) →
      A.card ≤ 12 * M.card →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ×ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∈B →
        (¬∀ i, φ a i + φ (a+2*t) i = 2*φ (a+t) i) → (a,t)∈E) ∧
      A.card^3 * ((B.image (fun x => ∑ i, (φ x i)^2)).card)^2 * (B.card+E.card)
        ≤ K*N*B.card^3

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R6.H1 := by
  classical
  rintro ⟨Ke, he⟩ ⟨Ko, ho⟩
  let K := max 4 (max Ke Ko)
  refine ⟨K, ?_⟩
  intro N A hN hA hfree hflat hT hsum hcap
  obtain ⟨M, htrip, hd, hU, hrem⟩ := pack_triples A
  let B := A \ M.biUnion id
  have hB : B ⊆ A := sdiff_subset
  have hApos : 0 < A.card := by
    by_contra! h
    have hzero : A = ∅ := card_eq_zero.mp (by omega)
    simp [hzero] at hT
  by_cases hhalf : A.card ≤ 2 * B.card
  · have hbpos : B.Nonempty := card_pos.mp (by omega)
    obtain ⟨D, hD, hne, d, φ, E, hinj, hbad, hbound⟩ := halfFreeChart hA hB hrem hbpos hhalf
    exact ⟨D, hD, hne, d, φ, E, hinj, hbad, hbound.trans (by
      gcongr
      exact le_max_left _ _)⟩
  have hcover : B.card + (M.biUnion id).card = A.card := card_sdiff_add_card_eq_card hU
  have hcards (T : Finset ℕ) (hT' : T ∈ M) : T.card = 3 := by
    have h := (htrip T hT').card
    rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  have hm3 : (M.biUnion id).card = 3 * M.card := by
    rw [card_biUnion hd]
    change (∑ T ∈ M, T.card) = _
    rw [sum_congr rfl hcards]
    simp [Nat.mul_comm]
  let p (T : Finset ℕ) := ∃ a d : ℕ, Even d ∧ (T : Set ℕ).IsAPOfLengthWith 3 a d
  let Me := M.filter p
  let Mo := M.filter (fun T => ¬ p T)
  have hpartition : Me.card + Mo.card = M.card :=
    card_filter_add_card_filter_not (s := M) p
  have hMe : Me ⊆ M := filter_subset _ _
  have hMo : Mo ⊆ M := filter_subset _ _
  by_cases helarge : A.card ≤ 12 * Me.card
  · have heb : Me.biUnion id ⊆ A := (biUnion_subset_biUnion_of_subset_left id hMe).trans hU
    have hedis : (Me : Set (Finset ℕ)).PairwiseDisjoint id := hd.subset hMe
    have hpar (T : Finset ℕ) (hT' : T ∈ Me) :
        ∃ a d : ℕ, Even d ∧ (T : Set ℕ).IsAPOfLengthWith 3 a d :=
      (mem_filter.mp hT').2
    obtain ⟨D, hD, hne, d, φ, E, hinj, hbad, hbound⟩ :=
      he N A hN hA hfree hflat hT hsum hcap Me heb hedis hpar helarge
    exact ⟨D, hD, hne, d, φ, E, hinj, hbad, hbound.trans (by
      gcongr
      exact (le_max_left _ _).trans (le_max_right _ _))⟩
  · have holarge : A.card ≤ 12 * Mo.card := by omega
    have hob : Mo.biUnion id ⊆ A := (biUnion_subset_biUnion_of_subset_left id hMo).trans hU
    have hodis : (Mo : Set (Finset ℕ)).PairwiseDisjoint id := hd.subset hMo
    have hpar (T : Finset ℕ) (hT' : T ∈ Mo) :
        ∃ a d : ℕ, Odd d ∧ (T : Set ℕ).IsAPOfLengthWith 3 a d := by
      obtain ⟨a, d, hap⟩ := htrip T (hMo hT')
      rcases Nat.even_or_odd d with h | h
      · exact False.elim ((mem_filter.mp hT').2 ⟨a, d, h, hap⟩)
      · exact ⟨a, d, h, hap⟩
    obtain ⟨D, hD, hne, d, φ, E, hinj, hbad, hbound⟩ :=
      ho N A hN hA hfree hflat hT hsum hcap Mo hob hodis hpar holarge
    exact ⟨D, hD, hne, d, φ, E, hinj, hbad, hbound.trans (by
      gcongr
      exact (le_max_right _ _).trans (le_max_right _ _))⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R6_H1_R1
