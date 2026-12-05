import OMAReductions.R_Erdos719_erdos_719_R1

/-!
# Packing simplices above the extremal number

Each edge-disjoint simplex saves r parts. When all remaining simplices share
an edge pairwise, H1 bounds the cost of destroying all of them. Peeling off
simplices before this last step proves the desired decomposition throughout
the range of at most r * (⌊r/2⌋ + 1) excess edges. H2 asks for a packing
only above that range.
-/

-- Credit: @saphitv

namespace OMA.R_Erdos719_erdos_719_R1_H2_R1

open Finset

/-- A pairwise edge-intersecting family of simplices is hit by at most
⌊(r+3)/2⌋ faces of size r. -/
def H1 : Prop :=
  ∀ (n r : ℕ), 3 ≤ r → ∀ F : Finset (Finset (Fin n)), F.IsUniform (r+1) →
    (∀ A ∈ F, ∀ B ∈ F, r ≤ (A ∩ B).card) →
    ∃ C : Finset (Finset (Fin n)),
      (∀ S ∈ F, ∃ e ∈ C, e ∈ S.powersetCard r) ∧ 2*C.card ≤ r+3

/-- Above the stated edge surplus, find enough edge-disjoint simplices to
pay for the surplus. No partition of the leftover edges is required. -/
def H2 : Prop :=
  ∀ (n r : ℕ), 3 ≤ r → ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
    Hypergraph.cliqueExtremalNumber n r (r+1) + r*(r/2+1) < H.card →
    ∃ P : Finset (Finset (Fin n)),
      (∀ S ∈ P, S.card = r+1 ∧ S.powersetCard r ⊆ H) ∧
      (P : Set (Finset (Fin n))).PairwiseDisjoint (fun S => S.powersetCard r) ∧
      H.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) + r*P.card

variable {V : Type*} [DecidableEq V]

lemma packing_decomposition (H : Finset (Finset V)) (r : ℕ) (hu : H.IsUniform r)
    (P : Finset (Finset V)) (hP : (∀ S ∈ P, S.card = r+1 ∧ S.powersetCard r ⊆ H) ∧
      (P : Set (Finset V)).PairwiseDisjoint (fun S => S.powersetCard r)) :
    ∃ D, H.IsCompleteHypergraphDecomposition r D ∧ D.card + r*P.card ≤ H.card := by
  classical
  let Z := P.biUnion (fun S => S.powersetCard r)
  let L := H \ Z
  have hZH : Z ⊆ H := by
    intro e he
    obtain ⟨S,hS,heS⟩ := mem_biUnion.mp he
    exact (hP.1 S hS).2 heS
  have hcZ : Z.card = P.card * (r+1) := by
    rw [show Z = _ from rfl, card_biUnion hP.2]
    apply sum_const_nat
    intro S hS
    rw [card_powersetCard, (hP.1 S hS).1, Nat.choose_succ_self_right]
  have hsingle (S : Finset V) (hS : S ∈ L) : S.powersetCard r = {S} := by
    rw [← hu S (mem_sdiff.mp hS).1, powersetCard_self]
  have hcost := card_sdiff_add_card_eq_card hZH
  change L.card + Z.card = H.card at hcost
  have hcross (S T : Finset V) (hS : S ∈ P) (hT : T ∈ L) :
      Disjoint (S.powersetCard r) (T.powersetCard r) := by
    rw [hsingle T hT, disjoint_singleton_right]
    exact fun ht => (mem_sdiff.mp hT).2 (mem_biUnion.mpr ⟨S,hS,ht⟩)
  refine ⟨P ∪ L, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro S hS
    rcases mem_union.mp hS with h | h
    · exact Or.inr (hP.1 S h).1
    · exact Or.inl (hu S (mem_sdiff.mp h).1)
  · ext e
    constructor
    · intro he
      by_cases hh : e ∈ Z
      · obtain ⟨S,hS,hm⟩ := mem_biUnion.mp hh
        exact mem_biUnion.mpr ⟨S,mem_union_left _ hS,hm⟩
      · have hl : e ∈ L := mem_sdiff.mpr ⟨he,hh⟩
        exact mem_biUnion.mpr ⟨e,mem_union_right _ hl,by rw [hsingle e hl]; exact mem_singleton_self _⟩
    · intro he
      obtain ⟨S,hS,hm⟩ := mem_biUnion.mp he
      rcases mem_union.mp hS with h | h
      · exact (hP.1 S h).2 hm
      · rw [hsingle S h, mem_singleton] at hm
        exact hm ▸ (mem_sdiff.mp h).1
  · intro S hS T hT hne
    rcases mem_union.mp hS with h | h <;> rcases mem_union.mp hT with g | g
    · exact hP.2 h g hne
    · exact hcross S T h g
    · exact (hcross T S g h).symm
    · simpa [hsingle S h, hsingle T g] using hne
  · have := card_union_le P L
    rw [hcZ, Nat.mul_succ, Nat.mul_comm P.card r] at hcost
    omega

lemma of_cover_and_packing {n r : ℕ} (H : Finset (Finset (Fin n))) (hu : H.IsUniform r)
    (P C : Finset (Finset (Fin n))) (hp : (∀ S ∈ P, S.card = r+1 ∧ S.powersetCard r ⊆ H) ∧
      (P : Set (Finset (Fin n))).PairwiseDisjoint (fun S => S.powersetCard r))
    (hit : ∀ S : Finset (Fin n), (S.card = r+1 ∧ S.powersetCard r ⊆ H) → ∃ e ∈ C, e ∈ S.powersetCard r)
    (budget : C.card ≤ r*P.card) :
    ∃ D, H.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) := by
  classical
  have free : ¬ (H \ C).ContainsCompleteHypergraph r (r+1) := by
    rintro ⟨S,hS,hin⟩
    obtain ⟨e,he,hes⟩ := hit S ⟨hS, hin.trans sdiff_subset⟩
    exact (mem_sdiff.mp (hin hes)).2 he
  have hext : (H \ C).card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) := by
    unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
    apply le_sup (f := Finset.card)
    simp only [mem_filter, mem_powerset]
    refine ⟨fun e he => ?_, free⟩
    exact mem_powersetCard.mpr ⟨subset_univ _,hu e (mem_sdiff.mp he).1⟩
  obtain ⟨D,hD,hsize⟩ := packing_decomposition H r hu P hp
  have hleft := card_le_card_sdiff_add_card (s := H) (t := C)
  exact ⟨D,hD,by omega⟩

/-- Greedy alternative with a saving on the final family of intersecting simplices. -/
lemma pack_or_hit (local_cover : H1) {n r : ℕ} (hr : 3 ≤ r) (k : ℕ) :
    let simplex (G : Finset (Finset (Fin n))) (S : Finset (Fin n)) :=
      S.card = r+1 ∧ S.powersetCard r ⊆ G
    let packing (G P : Finset (Finset (Fin n))) :=
      (∀ S ∈ P, simplex G S) ∧ (P : Set (Finset (Fin n))).PairwiseDisjoint (fun S => S.powersetCard r)
    ∀ H, (∃ S, simplex H S) → ∃ P, packing H P ∧ (k ≤ P.card ∨
      ∃ C : Finset (Finset (Fin n)), (∀ S, simplex H S → ∃ e ∈ C, e ∈ S.powersetCard r) ∧
        C.card + (r+1) ≤ (r+1)*P.card + (r+3)/2) := by
  classical
  intro simplex packing H hnon
  induction k generalizing H with
  | zero => exact ⟨∅, by simp [packing], Or.inl (Nat.zero_le _)⟩
  | succ k ih =>
    let F : Finset (Finset (Fin n)) := univ.filter (simplex H)
    have memF (S) : S ∈ F ↔ simplex H S := by simp [F]
    by_cases ho : ∀ A ∈ F, ∀ B ∈ F, r ≤ (A ∩ B).card
    · obtain ⟨C, hC, hc⟩ := local_cover n r hr F (fun S hS => ((memF S).mp hS).1) ho
      obtain ⟨S, hS⟩ := hnon
      refine ⟨{S}, ⟨by simpa using hS, by simp⟩, Or.inr ⟨C,fun T hT => hC T ((memF T).2 hT), ?_⟩⟩
      simp only [card_singleton, Nat.mul_one]; omega
    · push Not at ho
      obtain ⟨A, hAF, B, hBF, hinter⟩ := ho
      have hA := (memF A).mp hAF
      have hB := (memF B).mp hBF
      let E := A.powersetCard r
      let G := H \ E
      have dis : Disjoint E (B.powersetCard r) := by
        apply Finset.disjoint_left.mpr
        intro e he hf
        have hs := subset_inter (mem_powersetCard.mp he).1 (mem_powersetCard.mp hf).1
        have hc := (mem_powersetCard.mp he).2
        have := card_le_card hs
        omega
      have hBG : simplex G B :=
        ⟨hB.1,fun e he => mem_sdiff.mpr ⟨hB.2 he,fun hh => disjoint_left.mp dis hh he⟩⟩
      obtain ⟨P,hP,hres⟩ := ih G ⟨B,hBG⟩
      have hsize : E.card = r+1 := by simp [E,card_powersetCard,hA.1]
      have separate (S) (hS : S ∈ P) : Disjoint E (S.powersetCard r) :=
        disjoint_left.mpr (fun e he hs => (mem_sdiff.mp ((hP.1 S hS).2 hs)).2 he)
      have hnot : A ∉ P := by
        intro hh
        have d := separate A hh
        change Disjoint E E at d
        have hz : E = ∅ := disjoint_self.mp d
        simp [hz] at hsize
      have hP' : packing H (insert A P) := by
        constructor
        · intro S hS
          rcases mem_insert.mp hS with rfl | hh
          · exact hA
          · exact ⟨(hP.1 S hh).1, (hP.1 S hh).2.trans sdiff_subset⟩
        · intro S hS T hT hne
          rcases mem_insert.mp hS with rfl | hh <;> rcases mem_insert.mp hT with rfl | ht
          · exact (hne rfl).elim
          · exact separate _ ht
          · exact (separate _ hh).symm
          · exact hP.2 hh ht hne
      refine ⟨insert A P, hP', ?_⟩
      rw [card_insert_of_notMem hnot]
      rcases hres with enough | ⟨C,hC,hc⟩
      · exact Or.inl (by omega)
      · refine Or.inr ⟨C ∪ E, ?_, ?_⟩
        · intro S hS
          by_cases hg : S.powersetCard r ⊆ G
          · obtain ⟨e,he,hs⟩ := hC S ⟨hS.1,hg⟩
            exact ⟨e,mem_union_left _ he,hs⟩
          · obtain ⟨e,he,hn⟩ := not_subset.mp hg
            have hh : e ∈ E := by
              by_contra h
              exact hn (mem_sdiff.mpr ⟨hS.2 he,h⟩)
            exact ⟨e,mem_union_right _ hh,he⟩
        · have := card_union_le C E
          rw [Nat.mul_succ]
          omega

theorem main : H1 → H2 → OMA.R_Erdos719_erdos_719_R1.H2 := by
  classical
  intro local_cover large_packing r hr n H hu
  by_cases excess : Hypergraph.cliqueExtremalNumber n r (r+1) + r*(r/2+1) < H.card
  · obtain ⟨P, hS, hdis, hsave⟩ := large_packing n r hr H hu excess
    obtain ⟨D,hD,hcost⟩ := packing_decomposition H r hu P ⟨hS,hdis⟩
    exact ⟨D,hD,by omega⟩
  by_cases hnon : ∃ S : Finset (Fin n), S.card = r+1 ∧ S.powersetCard r ⊆ H
  · obtain ⟨P,hP,hh⟩ := pack_or_hit local_cover hr (r/2+1) H hnon
    by_cases hbig : r/2+1 ≤ P.card
    · obtain ⟨D,hd,hcost⟩ := packing_decomposition H r hu P hP
      have := Nat.mul_le_mul_left r hbig
      exact ⟨D,hd,by omega⟩
    · obtain ⟨C,hC,hsize⟩ := hh.resolve_left hbig
      apply of_cover_and_packing H hu P C hP hC
      rw [Nat.add_mul, Nat.one_mul] at hsize
      omega
  · apply of_cover_and_packing H hu ∅ ∅ (by simp)
    · intro S hS
      exact (hnon ⟨S,hS⟩).elim
    · simp

end OMA.R_Erdos719_erdos_719_R1_H2_R1
