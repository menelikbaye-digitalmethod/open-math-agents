import OMAStatements.S_mo_289791
import Mathlib
open Finset OMA.S_mo_289791
private def allF (k m : ℕ) := ((univ : Finset (V k m)).powersetCard k).powersetCard m
private noncomputable def bad (k m : ℕ) (F : Finset (Finset (V k m))) := by
  classical
  exact univ.filter (fun c => ∀ A ∈ F, ¬mono c A)
private theorem calcCount (k m : ℕ) : count k m = (((allF k m).filter (fun F => (bad k m F).card = 0)).card : ℤ) := by
  classical
  unfold count
  have aux (T : Finset (V k m → Bool)) : (edges k m T).powersetCard m = (allF k m).filter (fun F => T ⊆ bad k m F) := by
    ext F
    simp only [mem_powersetCard, mem_filter, allF, edges, bad, subset_iff, mem_univ, true_and]
    grind
  simp_rw [← card_powersetCard, aux, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]
  rw [sum_comm]
  trans ∑ F ∈ allF k m, (if bad k m F = ∅ then (1:ℤ) else 0)
  · apply sum_congr rfl
    intro F _
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    have h : ((univ : Finset (V k m → Bool)).powerset.filter (fun T => T ⊆ bad k m F)) = (bad k m F).powerset := by ext; simp
    rw [h, sum_powerset_neg_one_pow_card]
  · simp
private def feasible (k m : ℕ) := ∃ n, ∃ F : Finset (Finset (Fin n)), F.card = m ∧ (∀ A ∈ F, A.card = k) ∧ forces F
private theorem compression {k m : ℕ} (hk : 1 ≤ k) (h : feasible k m) : ∃ F ∈ allF k m, forces F := by
  classical
  obtain ⟨n,F,rfl,hu,hf⟩ := h
  let U := F.biUnion id
  have hU : U.card ≤ F.card * k := calc
    _ ≤ ∑ A ∈ F, A.card := card_biUnion_le
    _ = _ := by rw [sum_congr rfl hu]; simp
  let e : U ↪ V k F.card := (Fintype.equivFin U).toEmbedding.trans (Fin.castLEEmb (by simpa using hU))
  obtain ⟨A,hA,_⟩ := hf (fun _ => true)
  have hp := card_pos.mpr (show F.Nonempty from ⟨A,hA⟩)
  let f : Fin n → V k F.card := fun x => if h : x ∈ U then e ⟨x,h⟩ else ⟨0,Nat.mul_pos hp hk⟩
  have inj : Set.InjOn f (U : Set (Fin n)) := by
    intro x hx y hy he
    change x ∈ U at hx
    change y ∈ U at hy
    simpa only [f, dif_pos hx, dif_pos hy, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] using he
  have sub {B} (hb : B ∈ F) : B ⊆ U := fun x hx => mem_biUnion.mpr ⟨B,hb,hx⟩
  have ij : Set.InjOn (image f) (F : Set _) := by
    intro B hB C hC he
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,eq⟩ := mem_image.mp (he ▸ mem_image_of_mem f hx : f x ∈ C.image f)
      rwa [← inj (sub hC hy) (sub hB hx) eq]
    · intro hx
      obtain ⟨y,hy,eq⟩ := mem_image.mp (he.symm ▸ mem_image_of_mem f hx : f x ∈ B.image f)
      rwa [← inj (sub hB hy) (sub hC hx) eq]
  refine ⟨F.image (image f),mem_powersetCard.mpr ⟨?_,card_image_of_injOn ij⟩,?_⟩
  · intro D hD
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hD
    simp [card_image_of_injOn (inj.mono (sub hB)), hu B hB]
  · intro c
    obtain ⟨B,hB,b,hb⟩ := hf (c ∘ f)
    refine ⟨_,mem_image_of_mem _ hB,b,?_⟩
    simpa using hb
private theorem equivCount {k m : ℕ} (hk : 1 ≤ k) : count k m ≠ 0 ↔ feasible k m := by
  classical
  rw [calcCount]
  simp only [ne_eq, Int.natCast_eq_zero, card_eq_zero, ← nonempty_iff_ne_empty, filter_nonempty_iff]
  have hh (F : Finset (Finset (V k m))) : bad k m F = ∅ ↔ forces F := by
    simp [bad, forces, filter_eq_empty_iff]
  simp_rw [hh]
  constructor
  · rintro ⟨F,hF,h⟩
    obtain ⟨hs,hm⟩ := mem_powersetCard.mp hF
    exact ⟨_,F,hm,fun A ha => (mem_powersetCard.mp (hs ha)).2,h⟩
  · exact compression hk

theorem OMA.solution : type_of% @OMA.S_mo_289791.main := by
  classical
  intro k hk
  change IsLeast {m | feasible k m} (sInf {m | count k m ≠ 0})
  simp_rw [equivCount hk]
  refine ⟨Nat.sInf_mem ?_,fun _ h => Nat.sInf_le h⟩
  let F := (univ : Finset (Fin (2*k))).powersetCard k
  refine ⟨F.card,_,F,rfl,fun A ha => (mem_powersetCard.mp ha).2,?_⟩
  intro c
  let S := univ.filter (fun x => c x = true)
  let T := univ.filter (fun x => ¬ c x = true)
  have h : S.card + T.card = 2*k := by simpa [S,T] using card_filter_add_card_filter_not (s := univ) (fun x => c x = true)
  by_cases hs : k ≤ S.card
  · obtain ⟨A,ha,he⟩ := exists_subset_card_eq hs
    exact ⟨A,mem_powersetCard.mpr ⟨subset_univ _,he⟩,true,fun x hx => (mem_filter.mp (ha hx)).2⟩
  · obtain ⟨A,ha,he⟩ := exists_subset_card_eq (show k ≤ T.card by omega)
    refine ⟨A,mem_powersetCard.mpr ⟨subset_univ _,he⟩,false,fun x hx => ?_⟩
    simpa using (mem_filter.mp (ha hx)).2
