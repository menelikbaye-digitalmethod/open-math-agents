import OMAStatements.S_mo_463138
import Mathlib

open Finset Matroid Function
open scoped Matroid

namespace OMA.S_mo_463138

private noncomputable def rankN {α : Type*} (M : Matroid α) (S : Set α) :=
  (M.eRk S).toNat

private theorem rank_finite {α : Type*} (M : Matroid α) {S : Set α} (hS : S.Finite) :
    M.eRk S ≠ ⊤ :=
  ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hS) (M.eRk_le_encard S)

private theorem rank_mono {α : Type*} (M : Matroid α) {S T : Set α}
    (hST : S ⊆ T) (hT : T.Finite) : rankN M S ≤ rankN M T :=
  ENat.toNat_le_toNat (M.eRk_mono hST) (rank_finite M hT)

private theorem rank_basis {α : Type*} {M : Matroid α} {I S : Set α}
    (h : M.IsBasis I S) : rankN M S = I.ncard := by
  simp [rankN, h.eRk_eq_encard, Set.ncard]

private theorem rank_contraction {α : Type*} {M : Matroid α} {I S : Set α}
    (hI : M.Indep I) (hS : S ⊆ (M ／ I).E) (hSf : S.Finite) (hIf : I.Finite) :
    rankN (M ／ I) S + I.ncard = rankN M (S ∪ I) := by
  obtain ⟨B, hB⟩ := (M ／ I).exists_isBasis S hS
  have hBI : Disjoint B I := Set.disjoint_left.mpr fun x hx hxI =>
    (hS (hB.subset hx)).2 hxI
  rw [rank_basis hB, rank_basis (hI.union_isBasis_union_of_contract_isBasis hB)]
  exact ((Set.ncard_union_eq hBI (hSf.subset hB.subset) hIf)).symm

private theorem rank_restrict {α : Type*} {M : Matroid α} {T S : Set α} (h : S ⊆ T) :
    rankN (M ↾ T) S = rankN M S := by
  simp [rankN, restrict_eRk_eq _ h]

private theorem rank_le_card {α : Type*} {M : Matroid α} {S : Set α} (h : S.Finite) :
    rankN M S ≤ S.ncard :=
  ENat.toNat_le_toNat (M.eRk_le_encard S) (Set.encard_ne_top_iff.mpr h)

private theorem basis_of_card {α : Type*} [DecidableEq α] {M : Matroid α} {I S : Finset α}
    (hI : M.Indep (I : Set α)) (hIS : I ⊆ S) (hS : (S : Set α) ⊆ M.E)
    (h : I.card = rankN M (S : Set α)) : M.IsBasis (I : Set α) (S : Set α) := by
  apply (Matroid.isBasis_iff_indep_encard_eq_of_finite I.finite_toSet hS).mpr
  refine ⟨coe_subset.mpr hIS, hI, ?_⟩
  rw [Set.encard_coe_eq_coe_finsetCard, h]
  exact ENat.natCast_toNat_eq_self.mpr (rank_finite _ S.finite_toSet)

/-- A finite family of matroids covers a common ground set by disjoint independent
sets if its rank sum dominates the cardinality of each subset. -/
private theorem cover {α κ : Type*} [DecidableEq α] [Fintype κ] [DecidableEq κ]
    (E : Finset α) (M : κ → Matroid α) (hE : ∀ i, (M i).E = E)
    (hall : ∀ S ⊆ E, S.card ≤ ∑ i, rankN (M i) (S : Set α)) :
    ∃ I : κ → Finset α, univ.biUnion I = E ∧ Pairwise (Disjoint on I) ∧
      ∀ i, (M i).Indep (I i : Set α) := by
  classical
  induction hsize : E.card using Nat.strong_induction_on generalizing E M with
  | h n ih =>
    by_cases h0 : E = ∅
    · subst E
      exact ⟨fun _ => ∅, by ext x; simp, fun _ _ _ => disjoint_empty_left _, fun i => by simp⟩
    have part_subset {K : κ → Finset α} {S : Finset α} (hK : univ.biUnion K = S)
        (i : κ) : K i ⊆ S := by
      intro x hx
      rw [← hK]
      exact mem_biUnion.mpr ⟨i, mem_univ _, hx⟩
    have join (T : Finset α) (hTE : T ⊆ E) (ht : T.Nonempty)
        (D : κ → Finset α) (hD : univ.biUnion D = T) (hDj : Pairwise (Disjoint on D))
        (hDi : ∀ i, (M i).Indep (D i : Set α))
        (hHall : ∀ S ⊆ E \ T, S.card ≤
          ∑ i, rankN ((M i) ／ (D i : Set α)) (S : Set α)) :
        ∃ I : κ → Finset α, univ.biUnion I = E ∧ Pairwise (Disjoint on I) ∧
          ∀ i, (M i).Indep (I i : Set α) := by
      let N (i : κ) := ((M i) ／ (D i : Set α)) ↾ ((E \ T : Finset α) : Set α)
      have hsmall : (E \ T).card < n := by
        have hc := card_sdiff_add_card_eq_card hTE
        have hp := card_pos.mpr ht
        omega
      obtain ⟨J, hJ, hJj, hJi⟩ := ih _ hsmall (E \ T) N (fun _ => rfl)
        (fun S hS => by simpa only [N, rank_restrict (coe_subset.mpr hS)] using hHall S hS) rfl
      refine ⟨fun i => D i ∪ J i, ?_, ?_, ?_⟩
      · ext x
        simp only [mem_biUnion, mem_univ, true_and, mem_union]
        constructor
        · rintro ⟨i, hx | hx⟩
          · exact hTE (part_subset hD i hx)
          · exact sdiff_subset (part_subset hJ i hx)
        · intro hx
          by_cases hxt : x ∈ T
          · rw [← hD] at hxt
            obtain ⟨i, -, hi⟩ := mem_biUnion.mp hxt
            exact ⟨i, Or.inl hi⟩
          · have hx' : x ∈ E \ T := mem_sdiff.mpr ⟨hx, hxt⟩
            rw [← hJ] at hx'
            obtain ⟨i, -, hi⟩ := mem_biUnion.mp hx'
            exact ⟨i, Or.inr hi⟩
      · intro i j hij
        apply Finset.disjoint_left.mpr
        intro x hxi hxj
        rcases mem_union.mp hxi with hi | hi <;> rcases mem_union.mp hxj with hj | hj
        · exact Finset.disjoint_left.mp (hDj hij) hi hj
        · exact (mem_sdiff.mp (part_subset hJ j hj)).2 (part_subset hD i hi)
        · exact (mem_sdiff.mp (part_subset hJ i hi)).2 (part_subset hD j hj)
        · exact Finset.disjoint_left.mp (hJj hij) hi hj
      · intro i
        rw [coe_union, Set.union_comm]
        exact ((hDi i).contract_indep_iff.mp (restrict_indep_iff.mp (hJi i)).1).2
    by_cases htight : ∃ T : Finset α, T.Nonempty ∧ T ⊂ E ∧
        T.card = ∑ i, rankN (M i) (T : Set α)
    · obtain ⟨T, hT, hTE, hEq⟩ := htight
      let R (i : κ) := (M i) ↾ (T : Set α)
      obtain ⟨D, hD, hdj, hdi⟩ :=
        ih T.card (by simpa [← hsize] using card_lt_card hTE) T R (fun _ => rfl)
          (fun S hS => by
            simpa only [R, rank_restrict (coe_subset.mpr hS)] using hall S (hS.trans hTE.le)) rfl
      have hInd (i : κ) := (restrict_indep_iff.mp (hdi i)).1
      have hcard : ∑ i, (D i).card = ∑ i, rankN (M i) (T : Set α) := by
        rw [← card_biUnion (fun i _ j _ hij => hdj hij), hD, hEq]
      have hle (i : κ) : (D i).card ≤ rankN (M i) (T : Set α) := by
        have h := rank_mono (M i) (coe_subset.mpr (part_subset hD i)) T.finite_toSet
        simpa [rank_basis ((hInd i).isBasis_self), Set.ncard_coe_finset] using h
      have hb (i : κ) : (M i).IsBasis (D i : Set α) (T : Set α) := by
        apply basis_of_card (hInd i) (part_subset hD i)
        · rw [hE]; exact coe_subset.mpr hTE.le
        by_contra hc
        have hlt := Finset.sum_lt_sum (fun j _ => hle j)
          ⟨i, mem_univ _, lt_of_le_of_ne (hle i) hc⟩
        omega
      apply join T hTE.le hT D hD hdj hInd
      intro S hS
      have hdis : Disjoint S T := Finset.disjoint_left.mpr fun x hx hxt =>
        (mem_sdiff.mp (hS hx)).2 hxt
      have hbound := hall (S ∪ T) (union_subset
        (hS.trans sdiff_subset) hTE.le)
      rw [card_union_of_disjoint hdis] at hbound
      have hsum : (∑ i, rankN ((M i) ／ (D i : Set α)) (S : Set α)) + T.card =
          ∑ i, rankN (M i) ((S ∪ T : Finset α) : Set α) := by
        rw [hEq, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        have hS' : (S : Set α) ⊆ ((M i) ／ (D i : Set α)).E := by
          rw [contract_ground, hE]
          exact fun x hx => ⟨sdiff_subset (hS hx), fun hd =>
            (mem_sdiff.mp (hS hx)).2 (part_subset hD i hd)⟩
        rw [rank_basis (hb i), rank_contraction (hInd i) hS' S.finite_toSet (D i).finite_toSet]
        unfold rankN
        rw [coe_union, Set.union_comm (S : Set α), Set.union_comm (S : Set α),
          (hb i).eRk_eq_eRk_union]
      omega
    · obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr h0
      have hsing : ({e} : Finset α) ⊆ E := singleton_subset_iff.mpr he
      have h1 := hall {e} hsing
      simp only [card_singleton, coe_singleton] at h1
      obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < rankN (M i) ({e} : Set α) := by
        by_contra! hh
        have hz : (∑ i, rankN (M i) ({e} : Set α)) = 0 :=
          sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hh i)
        omega
      have hnonloop : (M i₀).Indep ({e} : Set α) := by
        apply (Matroid.indep_iff_eRk_eq_encard_of_finite (by simp)).mpr
        rw [Set.encard_singleton]
        apply le_antisymm (eRk_singleton_le _ _)
        by_contra! hh
        have hz : (M i₀).eRk {e} = 0 := Order.lt_one_iff.mp hh
        simp [rankN, hz] at hi₀
      let D (i : κ) : Finset α := if i = i₀ then {e} else ∅
      have hD : univ.biUnion D = {e} := by
        ext x
        simp only [mem_biUnion, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨i, hi⟩
          by_cases h : i = i₀
          · simpa [D, h] using hi
          · simp [D, h] at hi
        · intro hx
          exact ⟨i₀, by simp [D, hx]⟩
      have hDi (i : κ) : (M i).Indep (D i : Set α) := by
        by_cases h : i = i₀ <;> simp [D, h, hnonloop]
      have hDj : Pairwise (Disjoint on D) := by
        intro i j hij
        change Disjoint (D i) (D j)
        by_cases h : i = i₀
        · have hh : j ≠ i₀ := by exact fun hj => hij (h.trans hj.symm)
          simp [D, h, hh]
        · simp [D, h]
      apply join {e} hsing (singleton_nonempty _) D hD hDj hDi
      intro S hS
      by_cases hS0 : S = ∅
      · simp [hS0]
      have hSE : S ⊂ E := by
        apply Finset.ssubset_iff_subset_ne.mpr
        exact ⟨hS.trans sdiff_subset, fun h => (mem_sdiff.mp (hS (h.symm ▸ he))).2 (mem_singleton_self _)⟩
      have hstrict : S.card < ∑ i, rankN (M i) (S : Set α) :=
        lt_of_le_of_ne (hall S hSE.le) (fun h => htight ⟨S, nonempty_iff_ne_empty.mpr hS0, hSE, h⟩)
      have hle (i : κ) : rankN (M i) (S : Set α) ≤
          rankN ((M i) ／ (D i : Set α)) (S : Set α) + (D i).card := by
        have hS' : (S : Set α) ⊆ ((M i) ／ (D i : Set α)).E := by
          rw [contract_ground, hE]
          exact fun x hx => ⟨sdiff_subset (hS hx), fun hd =>
            (mem_sdiff.mp (hS hx)).2 (part_subset hD i hd)⟩
        simpa only [Set.ncard_coe_finset,
          ← rank_contraction (hDi i) hS' S.finite_toSet (D i).finite_toSet]
          using rank_mono (M i) (S := S) (T := (S : Set α) ∪ (D i : Set α))
            Set.subset_union_left (S.finite_toSet.union (D i).finite_toSet)
      have hone : ∑ i, (D i).card = 1 := by
        rw [← card_biUnion (fun i _ j _ hij => hDj hij), hD, card_singleton]
      have hsum := sum_le_sum fun i (_ : i ∈ univ) => hle i
      rw [sum_add_distrib, hone] at hsum
      omega

private noncomputable def truncate {α : Type*} (M : Matroid α) (hE : M.E.Finite) (r : ℕ) :
    Matroid α := by
  refine (IndepMatroid.ofFinite hE (fun I => M.Indep I ∧ I.ncard ≤ r) (by simp) ?_ ?_ ?_).matroid
  · intro I J hJ hIJ
    exact ⟨hJ.1.subset hIJ, (Set.ncard_le_ncard hIJ (hE.subset hJ.1.subset_ground)).trans hJ.2⟩
  · intro I J hI hJ hIJ
    have hIf := hE.subset hI.1.subset_ground
    have hJf := hE.subset hJ.1.subset_ground
    obtain ⟨e, he, h⟩ := hI.1.exists_insert_of_encard_lt hJ.1
      (by exact_mod_cast hIf.cast_ncard_eq ▸ hJf.cast_ncard_eq ▸ (Nat.cast_lt (α := ℕ∞)).mpr hIJ)
    refine ⟨e, he.1, he.2, h, ?_⟩
    rw [Set.ncard_insert_of_notMem he.2 hIf]
    omega
  · exact fun _ hI => hI.1.subset_ground

private theorem truncate_indep {α : Type*} (M : Matroid α) (hE : M.E.Finite) (r : ℕ) (I : Set α) :
    (truncate M hE r).Indep I ↔ M.Indep I ∧ I.ncard ≤ r := Iff.rfl

private theorem truncate_ground {α : Type*} (M : Matroid α) (hE : M.E.Finite) (r : ℕ) :
    (truncate M hE r).E = M.E := rfl

private theorem truncate_rank_bound {α : Type*} (M : Matroid α) (hE : M.E.Finite) (r : ℕ)
    (I : Set α) : rankN (truncate M hE r) I ≤ r := by
  obtain ⟨B, hB⟩ := (truncate M hE r).exists_isBasis' I
  change (Matroid.eRk (truncate M hE r) I).toNat ≤ r
  rw [hB.eRk_eq_encard]
  exact ((truncate_indep M hE r _).mp hB.indep).2

private theorem rank_union_le {α : Type*} (M : Matroid α) {A B W : Set α}
    (hW : W ⊆ A ∩ B) (hfA : A.Finite) (hfB : B.Finite) :
    rankN M W + rankN M (A ∪ B) ≤ rankN M A + rankN M B := by
  have h := ENat.toNat_le_toNat (M.eRk_inter_add_eRk_union_le A B)
    (by simp [rank_finite M hfA, rank_finite M hfB])
  rw [ENat.toNat_add (rank_finite M (hfA.inter_of_left B))
      (rank_finite M (hfA.union hfB)),
    ENat.toNat_add (rank_finite M hfA) (rank_finite M hfB)] at h
  exact (Nat.add_le_add_right (rank_mono M hW (hfA.inter_of_left B)) _).trans h

private theorem union_rank_increments {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (M : Matroid α) (W : Finset α) (X : κ → Finset α) (s : Finset κ) :
    rankN M ((W ∪ s.biUnion X : Finset α) : Set α) ≤
      rankN M (W : Set α) +
        ∑ i ∈ s, (rankN M ((W ∪ X i : Finset α) : Set α) - rankN M (W : Set α)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h := rank_union_le M
      (A := ((W ∪ X i : Finset α) : Set α))
      (B := ((W ∪ s.biUnion X : Finset α) : Set α))
      (W := (W : Set α)) (by simp [coe_union, Set.subset_inter_iff])
      (W ∪ X i).finite_toSet (W ∪ s.biUnion X).finite_toSet
    have hmono := rank_mono M
      (S := (W : Set α)) (T := ((W ∪ X i : Finset α) : Set α))
      (coe_subset.mpr subset_union_left) (W ∪ X i).finite_toSet
    rw [← coe_union, show (W ∪ X i) ∪ (W ∪ s.biUnion X) = W ∪ (X i ∪ s.biUnion X) by
      ext j; simp only [mem_union]; tauto] at h
    omega

private theorem dual_rank_add {α : Type*} [DecidableEq α] (M : Matroid α) {V T : Finset α}
    (hV : M.E = V) (hT : T ⊆ V) :
    rankN M✶ (T : Set α) + rankN M (V : Set α) =
      rankN M ((V \ T : Finset α) : Set α) + T.card := by
  have h := M.eRk_dual_add_eRank (T : Set α) (by rw [hV]; exact coe_subset.mpr hT)
  rw [← eRk_ground, hV, ← coe_sdiff, Set.encard_coe_eq_coe_finsetCard] at h
  have hh := congrArg ENat.toNat h
  rw [ENat.toNat_add (rank_finite _ T.finite_toSet) (rank_finite _ V.finite_toSet),
    ENat.toNat_add (rank_finite _ (V \ T).finite_toSet) (ENat.natCast_ne_top _),
    ENat.toNat_natCast] at hh
  exact hh

/-- Split the deletions into disjoint packets of elements before promoting
the deleted elements to whole pairs. -/
private theorem element_exchange {α κ : Type*} [DecidableEq α] [Fintype κ] [DecidableEq κ]
    (M : Matroid α) (U V : Finset α) (X : κ → Finset α)
    (hU : M.Indep (U : Set α)) (hV : M.Indep (V : Set α))
    (hCard : U.card = V.card) (hUV : Disjoint U V)
    (hX : univ.biUnion X = U) (hXd : Pairwise (Disjoint on X))
    (hcap : ∀ S : Finset α, rankN M (S : Set α) ≤ V.card) :
    ∃ D : κ → Finset α, univ.biUnion D = V ∧ Pairwise (Disjoint on D) ∧
      (∀ i, (D i).card = (X i).card) ∧
      ∀ i, M.Indep (((V \ D i) ∪ X i : Finset α) : Set α) := by
  classical
  have hXu (i : κ) : X i ⊆ U := by
    intro x hx
    rw [← hX]
    exact mem_biUnion.mpr ⟨i, mem_univ _, hx⟩
  have hXi (i : κ) : M.Indep (X i : Set α) := hU.subset (coe_subset.mpr (hXu i))
  let R (i : κ) := (M ／ (X i : Set α)) ↾ (V : Set α)
  let N (i : κ) := (R i)✶
  have hNe (i : κ) : (N i).E = V := rfl
  have rankT (T : Finset α) (hT : T ⊆ V) (i : κ) :
      rankN (N i) (T : Set α) =
        rankN M ((((V \ T) ∪ X i : Finset α)) : Set α) - (V \ T).card := by
    have hDual := dual_rank_add (R i) rfl hT
    have hContract (S : Finset α) (hSV : S ⊆ V) :
        rankN (R i) (S : Set α) + (X i).card =
          rankN M ((S ∪ X i : Finset α) : Set α) := by
      change rankN ((M ／ (X i : Set α)) ↾ (V : Set α)) (S : Set α) + (X i).card = _
      rw [rank_restrict (coe_subset.mpr hSV), coe_union, ← Set.ncard_coe_finset]
      apply rank_contraction (hXi i) _ S.finite_toSet (X i).finite_toSet
      rw [contract_ground]
      exact fun x hx => ⟨hV.subset_ground (hSV hx), fun h => Finset.disjoint_left.mp hUV (hXu i h) (hSV hx)⟩
    have hFull : rankN M ((V ∪ X i : Finset α) : Set α) = V.card := by
      apply le_antisymm (hcap _)
      have hle := rank_mono M (coe_subset.mpr (subset_union_left : V ⊆ V ∪ X i))
        (V ∪ X i).finite_toSet
      simpa [rank_basis hV.isBasis_self, Set.ncard_coe_finset] using hle
    have hV' := hContract V Subset.rfl
    have hW' := hContract (V \ T) sdiff_subset
    have hCV := card_sdiff_add_card_eq_card hT
    change rankN (N i) (T : Set α) + rankN (R i) (V : Set α) =
      rankN (R i) ((V \ T : Finset α) : Set α) + T.card at hDual
    omega
  have hHall (T : Finset α) (hT : T ⊆ V) :
      T.card ≤ ∑ i, rankN (N i) (T : Set α) := by
    let W := V \ T
    have hW := hV.subset (coe_subset.mpr (show W ⊆ V from sdiff_subset))
    have hx := union_rank_increments M W X univ
    rw [hX, rank_basis hW.isBasis_self, Set.ncard_coe_finset] at hx
    have hu := rank_mono M (coe_subset.mpr (subset_union_right : U ⊆ W ∪ U))
      (W ∪ U).finite_toSet
    rw [rank_basis hU.isBasis_self, Set.ncard_coe_finset, hCard] at hu
    have hc : W.card + T.card = V.card := card_sdiff_add_card_eq_card hT
    simp_rw [rankT T hT]
    change T.card ≤ ∑ i, (rankN M ((W ∪ X i : Finset α) : Set α) - W.card)
    omega
  obtain ⟨D, hD, hDd, hDi⟩ := cover V N hNe hHall
  have hDv (i : κ) : D i ⊆ V := by
    intro e he
    rw [← hD]
    exact mem_biUnion.mpr ⟨i, mem_univ _, he⟩
  have hRank (i : κ) : rankN (N i) (V : Set α) = (X i).card := by
    simp [rankT V Subset.rfl, rank_basis (hXi i).isBasis_self, Set.ncard_coe_finset]
  have hLe (i : κ) : (D i).card ≤ (X i).card := by
    have h := rank_mono (N i) (coe_subset.mpr (hDv i)) V.finite_toSet
    simpa [rank_basis (hDi i).isBasis_self, hRank i, Set.ncard_coe_finset] using h
  have hEq : ∑ i, (D i).card = ∑ i, (X i).card := by
    rw [← card_biUnion (fun i _ j _ hij => hDd hij), hD,
      ← card_biUnion (fun i _ j _ hij => hXd hij), hX, hCard]
  have hDc (i : κ) : (D i).card = (X i).card := by
    by_contra h
    have hlt := sum_lt_sum (fun j _ => hLe j)
      ⟨i, mem_univ _, lt_of_le_of_ne (hLe i) h⟩
    omega
  refine ⟨D, hD, hDd, hDc, ?_⟩
  intro i
  have hb := basis_of_card (hDi i) (hDv i) (by rw [hNe]) ((hDc i).trans (hRank i).symm)
  have hbase : (R i)✶.IsBase (D i : Set α) :=
    isBasis_ground_iff.mp (by change (N i).IsBasis (D i : Set α) (N i).E; simpa only [hNe] using hb)
  have hComp := hbase.compl_isBase_of_dual.indep
  change (R i).Indep ((V : Set α) \ (D i : Set α)) at hComp
  rw [coe_union, coe_sdiff]
  exact ((hXi i).contract_indep_iff.mp (restrict_indep_iff.mp hComp).1).2

private theorem choose_groups {α : Type*} [DecidableEq α] (X : Finset α)
    {k : ℕ} (hk : 0 < k) (hkX : k ≤ X.card) :
    ∃ (last : Fin k) (G : Fin k → Finset α),
      (∀ i, (G i).Nonempty) ∧ univ.biUnion G = X ∧ Pairwise (Disjoint on G) ∧
      (∀ i, G i ⊆ X) ∧ ∀ i ≠ last, (G i).card = 1 := by
  let last : Fin k := ⟨0, hk⟩
  let f (i : Fin k) : α := (X.equivFin.symm ⟨i.val, i.isLt.trans_le hkX⟩).val
  have hm (i : Fin k) : f i ∈ X := (X.equivFin.symm _).property
  have hf : Injective f := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun t : Fin X.card => t.val) (X.equivFin.symm.injective (Subtype.ext h))
  let assigned : Finset α := (univ.erase last).image f
  have ha (i : Fin k) (hi : i ≠ last) : f i ∈ assigned :=
    mem_image.mpr ⟨i, mem_erase.mpr ⟨hi, mem_univ _⟩, rfl⟩
  have hlast : f last ∉ assigned := by
    intro h
    obtain ⟨i, hi, he⟩ := mem_image.mp h
    exact (mem_erase.mp hi).1 (hf he)
  let G (i : Fin k) := if i = last then X \ assigned else {f i}
  have hsub (i : Fin k) : G i ⊆ X := by
    by_cases hi : i = last <;> simp [G, hi, hm, sdiff_subset]
  refine ⟨last, G, ?_, ?_, ?_, hsub, ?_⟩
  · intro i
    by_cases hi : i = last
    · exact ⟨f last, by simpa [G, hi, hlast] using hm last⟩
    · simp [G, hi]
  · ext x
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      exact hsub i hi
    · intro hx
      by_cases ha' : x ∈ assigned
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp ha'
        exact ⟨i, by simp [G, (mem_erase.mp hi).1]⟩
      · exact ⟨last, by simp [G, hx, ha']⟩
  · intro i j hij
    change Disjoint (G i) (G j)
    by_cases hi : i = last
    · have hj : j ≠ last := fun h => hij (hi.trans h.symm)
      simpa [G, hi, hj] using fun hh : f j ∈ X \ assigned =>
        (mem_sdiff.mp hh).2 (ha j hj)
    · by_cases hj : j = last
      · simpa [G, hi, hj] using fun hh : f i ∈ X \ assigned =>
          (mem_sdiff.mp hh).2 (ha i hi)
      · simpa [G, hi, hj] using fun h => hij (hf h)
  · intro i hi
    simp [G, hi]

private abbrev flat {α : Type*} [DecidableEq α] (P : Finset (Finset α)) : Finset α :=
  P.biUnion id

private theorem flat_mono {α : Type*} [DecidableEq α] {A B : Finset (Finset α)}
    (h : A ⊆ B) : flat A ⊆ flat B := by
  intro e he
  obtain ⟨p, hp, hep⟩ := mem_biUnion.mp he
  exact mem_biUnion.mpr ⟨p, h hp, hep⟩

private theorem flat_disjoint {α : Type*} [DecidableEq α] {pairs A B : Finset (Finset α)}
    (h : ∀ p ∈ pairs, ∀ q ∈ pairs, p ≠ q → Disjoint p q)
    (hA : A ⊆ pairs) (hB : B ⊆ pairs) (hd : Disjoint A B) :
    Disjoint (flat A) (flat B) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hx
  obtain ⟨q, hq, hxq⟩ := mem_biUnion.mp hy
  have hpq : p ≠ q := fun e => Finset.disjoint_left.mp hd hp (e.symm ▸ hq)
  exact Finset.disjoint_left.mp (h p (hA hp) q (hB hq) hpq) hxp hxq

private theorem flat_card {α : Type*} [DecidableEq α] {pairs A : Finset (Finset α)}
    (hc : ∀ p ∈ pairs, p.card = 2)
    (hd : ∀ p ∈ pairs, ∀ q ∈ pairs, p ≠ q → Disjoint p q) (hA : A ⊆ pairs) :
    (flat A).card = 2 * A.card := by
  change (A.biUnion (fun p => p)).card = 2 * A.card
  rw [card_biUnion (fun p hp q hq hpq => hd p (hA hp) q (hA hq) hpq)]
  calc
    (∑ p ∈ A, p.card) = ∑ _p ∈ A, 2 := sum_congr rfl fun p hp => hc p (hA hp)
    _ = 2 * A.card := by simp [mul_comm]

private theorem flat_partition {α κ : Type*} [DecidableEq α] [Fintype κ]
    (Q : κ → Finset (Finset α)) (Y : Finset (Finset α)) :
    univ.biUnion (fun i => flat (Q i \ Y)) = flat (univ.biUnion Q \ Y) := by
  ext e
  simp only [flat, Finset.mem_biUnion, mem_sdiff, mem_univ, true_and, id_eq]
  constructor
  · rintro ⟨i, p, ⟨hp, hn⟩, he⟩
    exact ⟨p, ⟨⟨i, hp⟩, hn⟩, he⟩
  · rintro ⟨p, ⟨⟨i, hp⟩, hn⟩, he⟩
    exact ⟨i, p, ⟨hp, hn⟩, he⟩

private theorem deleted_pair_card {α : Type*} [DecidableEq α]
    {pairs A : Finset (Finset α)} (hA : A ⊆ pairs)
    (hd : ∀ p ∈ pairs, ∀ q ∈ pairs, p ≠ q → Disjoint p q) (D : Finset α) :
    (A.filter fun p => (p ∩ D).Nonempty).card ≤ D.card := by
  classical
  by_cases hne : Nonempty α
  · let pick (p : Finset α) : α := if h : (p ∩ D).Nonempty then h.choose else hne.some
    have hmem {p : Finset α} (h : (p ∩ D).Nonempty) : pick p ∈ p ∩ D := by
      simpa [pick, dif_pos h] using h.choose_spec
    refine card_le_card_of_injOn pick ?_ ?_
    · intro p hp
      exact (mem_inter.mp (hmem (mem_filter.mp hp).2)).2
    · intro p hp q hq heq
      by_contra hn
      have hp' := (mem_inter.mp (hmem (mem_filter.mp hp).2)).1
      have hq' := (mem_inter.mp (hmem (mem_filter.mp hq).2)).1
      exact Finset.disjoint_left.mp
        (hd p (hA (mem_filter.mp hp).1) q (hA (mem_filter.mp hq).1) hn)
        hp' (heq.symm ▸ hq')
  · have hzero : (A.filter fun p => (p ∩ D).Nonempty) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨x, hx⟩ := (mem_filter.mp hp).2
      exact hne ⟨x⟩
    simp [hzero]

private theorem times_deleted {α κ : Type*} [DecidableEq α] [Fintype κ] [DecidableEq κ]
    (A : Finset (Finset α)) (D : κ → Finset α) (hd : Pairwise (Disjoint on D))
    (p : Finset α) :
    (univ.filter fun i => p ∈ A.filter (fun q => (q ∩ D i).Nonempty)).card ≤ p.card := by
  classical
  by_cases hne : Nonempty α
  · let pick (i : κ) : α := if h : (p ∩ D i).Nonempty then h.choose else hne.some
    have hm {i : κ} (h : (p ∩ D i).Nonempty) : pick i ∈ p ∩ D i := by
      simpa [pick, dif_pos h] using h.choose_spec
    refine card_le_card_of_injOn pick ?_ ?_
    · intro i hi
      exact (mem_inter.mp (hm (mem_filter.mp (mem_filter.mp hi).2).2)).1
    · intro i hi j hj he
      by_contra h
      have hi' := (mem_inter.mp (hm (mem_filter.mp (mem_filter.mp hi).2).2)).2
      have hj' := (mem_inter.mp (hm (mem_filter.mp (mem_filter.mp hj).2).2)).2
      exact Finset.disjoint_left.mp (hd h) hi' (he.symm ▸ hj')
  · have hzero : (univ.filter fun i => p ∈ A.filter (fun q => (q ∩ D i).Nonempty)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨x, hx⟩ := (mem_filter.mp (mem_filter.mp hi).2).2
      exact hne ⟨x⟩
    rw [hzero, card_empty]
    exact Nat.zero_le _

end OMA.S_mo_463138

open OMA.S_mo_463138 in
theorem OMA.solution : type_of% @OMA.S_mo_463138.main := by
  classical
  intro α _ M pairs X Y k hPairs hXP hYP hX hY hXY hYpos hk hkdiv
  have hpairC := hPairs.2.1
  have hpairD := hPairs.2.2
  have hkX : k ≤ X.card := hXY ▸ Nat.le_of_dvd hYpos hkdiv
  obtain ⟨last, groups, hGne, hGcover, hGdisj, hGX, hGsmall⟩ := choose_groups X hk hkX
  let C := flat (X ∩ Y)
  let U := flat (X \ Y)
  let V := flat (Y \ X)
  let S (i : Fin k) := flat (groups i \ Y)
  have hXC : (X ∩ Y) ⊆ X := inter_subset_left
  have hYC : (X ∩ Y) ⊆ Y := inter_subset_right
  have hCI : M.Indep (C : Set α) := hX.subset (coe_subset.mpr (flat_mono hXC))
  have huX : U ⊆ flat X := flat_mono sdiff_subset
  have hvY : V ⊆ flat Y := flat_mono sdiff_subset
  have hUD : Disjoint U C :=
    flat_disjoint hpairD (sdiff_subset.trans hXP) (hXC.trans hXP)
      (Finset.disjoint_left.mpr fun p hp hc => (mem_sdiff.mp hp).2 (mem_inter.mp hc).2)
  have hVD : Disjoint V C :=
    flat_disjoint hpairD (sdiff_subset.trans hYP) (hYC.trans hYP)
      (Finset.disjoint_left.mpr fun p hp hc => (mem_sdiff.mp hp).2 (mem_inter.mp hc).1)
  have hUV : Disjoint U V :=
    flat_disjoint hpairD (sdiff_subset.trans hXP) (sdiff_subset.trans hYP)
      (Finset.disjoint_left.mpr fun p hp hq => (mem_sdiff.mp hp).2 (mem_sdiff.mp hq).1)
  have hu : (M ／ (C : Set α)).Indep (U : Set α) := by
    apply hCI.contract_indep_iff.mpr
    refine ⟨Finset.disjoint_coe.mpr hUD, hX.subset ?_⟩
    rw [← coe_union]
    exact coe_subset.mpr (union_subset huX (flat_mono hXC))
  have hv : (M ／ (C : Set α)).Indep (V : Set α) := by
    apply hCI.contract_indep_iff.mpr
    refine ⟨Finset.disjoint_coe.mpr hVD, hY.subset ?_⟩
    rw [← coe_union]
    exact coe_subset.mpr (union_subset hvY (flat_mono hYC))
  have hCard : U.card = V.card := by
    change (flat (X \ Y)).card = (flat (Y \ X)).card
    rw [flat_card hpairC hpairD (sdiff_subset.trans hXP),
      flat_card hpairC hpairD (sdiff_subset.trans hYP)]
    have hx := card_sdiff_add_card_inter X Y
    have hy := card_sdiff_add_card_inter Y X
    rw [inter_comm Y X] at hy
    omega
  have hScover : univ.biUnion S = U := by
    simpa only [S, U, hGcover] using flat_partition groups Y
  have hSD : Pairwise (Disjoint on S) := by
    intro i j hij
    exact flat_disjoint hpairD ((sdiff_subset.trans (hGX i)).trans hXP)
      ((sdiff_subset.trans (hGX j)).trans hXP)
      ((hGdisj hij).mono sdiff_subset sdiff_subset)
  let M₀ := (M ／ (C : Set α)) ↾ ((U ∪ V : Finset α) : Set α)
  have hFinite : M₀.E.Finite := (U ∪ V).finite_toSet
  let M₁ := truncate M₀ hFinite V.card
  have hu₁ : M₁.Indep (U : Set α) :=
    (truncate_indep M₀ hFinite V.card _).mpr
      ⟨restrict_indep_iff.mpr ⟨hu, coe_subset.mpr subset_union_left⟩,
        by simpa only [Set.ncard_coe_finset] using hCard.le⟩
  have hv₁ : M₁.Indep (V : Set α) :=
    (truncate_indep M₀ hFinite V.card _).mpr
      ⟨restrict_indep_iff.mpr ⟨hv, coe_subset.mpr subset_union_right⟩,
        by simp only [Set.ncard_coe_finset, le_refl]⟩
  obtain ⟨D, hDcover, hDdisj, hDcard, hDindep⟩ :=
    element_exchange M₁ U V S hu₁ hv₁ hCard hUV hScover hSD
      (fun T => truncate_rank_bound M₀ hFinite V.card (T : Set α))
  let removed (i : Fin k) : Finset (Finset α) :=
    (Y \ X).filter fun p => (p ∩ D i).Nonempty
  let reusable : Finset (Finset α) := (univ.erase last).biUnion removed
  have hRm (i : Fin k) : removed i ⊆ Y := (filter_subset _ _).trans sdiff_subset
  refine ⟨groups, removed, reusable, hGne, hGcover, fun _ _ h => hGdisj h, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨hRm i, ?_⟩
    have hc := (truncate_indep M₀ hFinite V.card _).mp (hDindep i)
    have hi := (hCI.contract_indep_iff.mp (restrict_indep_iff.mp hc.1).1).2
    apply hi.subset
    intro e he
    obtain ⟨p, hp, hep⟩ := mem_biUnion.mp he
    change e ∈ p at hep
    rcases mem_union.mp hp with hpY | hpX
    · have hpY' := (mem_sdiff.mp hpY).1
      by_cases h : p ∈ X
      · exact Or.inr (mem_biUnion.mpr ⟨p, mem_inter.mpr ⟨h, hpY'⟩, hep⟩)
      · have hPY : p ∈ Y \ X := mem_sdiff.mpr ⟨hpY', h⟩
        have heV : e ∈ V := mem_biUnion.mpr ⟨p, hPY, hep⟩
        have heD : e ∉ D i := by
          intro hD
          exact (mem_sdiff.mp hpY).2
            (mem_filter.mpr ⟨hPY, ⟨e, mem_inter.mpr ⟨hep, hD⟩⟩⟩)
        exact Or.inl (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨heV, heD⟩)))
    · have hpX' := hGX i hpX
      by_cases h : p ∈ Y
      · exact Or.inr (mem_biUnion.mpr ⟨p, mem_inter.mpr ⟨hpX', h⟩, hep⟩)
      · have heS : e ∈ S i := mem_biUnion.mpr ⟨p, mem_sdiff.mpr ⟨hpX, h⟩, hep⟩
        exact Or.inl (mem_union.mpr (Or.inr heS))
  · intro p hp
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp hp
    exact hRm i hi
  · have hsmall (i : Fin k) (hi : i ≠ last) : (removed i).card ≤ 2 := by
      have h := deleted_pair_card (A := Y \ X) (sdiff_subset.trans hYP) hpairD (D i)
      have h' := card_le_card (sdiff_subset : groups i \ Y ⊆ groups i)
      rw [hGsmall i hi] at h'
      change (removed i).card ≤ (D i).card at h
      rw [hDcard i] at h
      change (removed i).card ≤ (flat (groups i \ Y)).card at h
      rw [flat_card hpairC hpairD (sdiff_subset.trans ((hGX i).trans hXP))] at h
      omega
    calc
      reusable.card ≤ ∑ i ∈ univ.erase last, (removed i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ (univ.erase last : Finset (Fin k)), 2 := sum_le_sum fun i hi =>
        hsmall i (mem_erase.mp hi).1
      _ ≤ 2 * k := by
        have h : (univ.erase last).card ≤ k := by simp
        rw [Finset.sum_const_nat (fun _ _ => rfl)]
        exact (Nat.mul_le_mul_right 2 h).trans_eq (Nat.mul_comm k 2)
  · intro p hp hpn
    change (univ.filter fun i => p ∈ removed i).card ≤ 1
    have h : (univ.filter fun i => p ∈ removed i) ⊆ {last} := by
      intro i hi
      apply mem_singleton.mpr
      by_contra hn
      exact hpn (mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hn, mem_univ _⟩, (mem_filter.mp hi).2⟩)
    simpa using card_le_card h
  · intro p hp
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp hp
    have h := times_deleted (Y \ X) D hDdisj p
    rw [hpairC p (hYP (hRm i hi))] at h
    exact h
