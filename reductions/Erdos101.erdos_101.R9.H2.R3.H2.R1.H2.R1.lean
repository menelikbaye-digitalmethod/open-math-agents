import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3_H2_R1

namespace OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1

open Finset
open scoped Classical

/-- A uniform family with no small transversal contains a large matching. -/
def H1 : Prop :=
  ∀ {α β : Type} [DecidableEq α] (S : Finset α) (L : Finset β)
    (F : β → Finset α) (r : ℕ) (t : ℝ), 0 < r →
    (∀ l ∈ L, F l ⊆ S ∧ (F l).card = r) →
    (∀ E ⊆ S, (E.card : ℝ) ≤ t → ∃ l ∈ L, Disjoint E (F l)) →
    ∃ M ⊆ L, (M : Set β).PairwiseDisjoint F ∧ t < (r : ℝ) * M.card

lemma matching_bound : H1 := by
  classical
  intro α β _ S L F r t pos uniform avoid
  let P := L.powerset.filter fun (M : Finset β) => (M : Set β).PairwiseDisjoint F
  have init : (∅ : Finset β) ∈ P := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (empty_subset _), by simp⟩
  obtain ⟨M,hM,maximal⟩ := P.exists_max_image Finset.card ⟨_,init⟩
  obtain ⟨sub,dis⟩ := mem_filter.mp hM
  have subL := mem_powerset.mp sub
  refine ⟨M,subL,dis,?_⟩
  let E := M.biUnion F
  have es : E ⊆ S := by
    intro p hp
    obtain ⟨l,hl,hp⟩ := mem_biUnion.mp hp
    exact (uniform l (subL hl)).1 hp
  by_contra! small
  have size : E.card = r*M.card := by
    rw [Finset.card_biUnion dis, sum_congr rfl (fun l hl => (uniform l (subL hl)).2)]
    simp [Nat.mul_comm]
  obtain ⟨l,hl,miss⟩ := avoid E es (by simpa [size] using small)
  have fresh : l ∉ M := by
    intro hm
    have incl : F l ⊆ E := subset_biUnion_of_mem F hm
    have z := (disjoint_self.mp (miss.mono_left incl))
    have := (uniform l hl).2
    simp [z] at this
    omega
  have larger : insert l M ∈ P := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hl subL), ?_⟩
    rw [coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨dis, fun i hi _ => miss.symm.mono_right (subset_biUnion_of_mem F hi)⟩
  have := maximal _ larger
  rw [card_insert_of_notMem fresh] at this
  omega

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 35*(8*ε)^2 < 3 → ∃ B K : ℕ, ∀ (S L : Finset (ℝ × ℝ)) (D : Finset ℝ),
    let onL := fun (l p : ℝ × ℝ) => p.2 = l.1*p.1+l.2
    let F := fun l => S.filter (onL l)
    let t := ε*S.card+K
    (∀ x : ℝ, (S.filter (fun q => q.1=x)).card ≤ 3) →
    (∀ x ∈ D, (S.filter (fun q => q.1=x)).card = 3) →
    (∀ m b : ℝ, (F (m,b)).card ≤ 4) →
    (∀ l ∈ L, (F l).card = 4) →
    (∀ l ∈ L, (S.filter (fun q => q.1 ∈ D ∧ onL l q)).card = 1) →
    (∀ q ∈ S, q.1 ∈ D → t < ((L.filter (fun l => onL l q)).card : ℝ)) →
    (∃ M ⊆ L, (M : Set (ℝ × ℝ)).PairwiseDisjoint F ∧ t < 4*(M.card : ℝ)) →
    (∀ A ⊆ S, 5 ≤ A.card → ∀ M ⊆ L,
      8*(∑ l ∈ M, (A.filter (onL l)).card) ≤ 18*M.card+A.card^2) →
    (∀ u v : ℤ, ((u:ℝ),(v:ℝ)) ∈ S → (u:ℝ) ∈ D → u^3 ≠ v →
      (u^3-v).natAbs ≤ S.card^B → ∀ U : Finset ℤ,
      ∃ l ∈ L, onL l (u,v) ∧ (U.filter (fun (a : ℤ) => onL l ((a:ℝ),(a:ℝ)^3))).card < 3) →
    (D.card : ℝ) ≤ t

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1.H2 := by
  classical
  intro pack geom ε pos small
  obtain ⟨B,K,bound⟩ := geom ε pos small
  refine ⟨B,K,?_⟩
  intro S L D cap full graphs four single rich avoid weight cubic
  apply bound S L D cap full graphs four single rich _ weight cubic
  apply pack S L _ 4 _ (by decide) (fun l hl => ⟨filter_subset .., four l hl⟩)
  intro E sub size
  obtain ⟨l,hl,miss⟩ := avoid E sub size
  exact ⟨l,hl,disjoint_left.mpr fun p hp h => miss p hp (mem_filter.mp h).2⟩

end OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1
