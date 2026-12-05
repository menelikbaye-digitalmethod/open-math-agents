import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1

-- Step Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H4.R1.H2.R1.H3.R1.H3.R1.H1
-- Shorter proof of the identical statement: port of the merged proof of Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H3.R1.H1 on main.
-- Submitted by @McCune1 (LeanSolver). Original author credit stays with that proof.

/-!
Normalize the four- and three-label supports in the reduction by @avivorly.
The eight prescribed nontrivial supports cover all fifteen pairs of labels,
so the intersection hypothesis excludes any additional nontrivial support.
The number of singleton supports of each label then follows from its row count.
-/

namespace Projective723Normalization

open Finset

private def U₀ : Finset (Fin 6) := {0,1,2,3}
private def T₀ : Finset (Fin 6) := {0,4,5}
private def P₀ : Finset (Finset (Fin 6)) :=
  ((univ : Finset (Fin 6)).powersetCard 2 \ U₀.powersetCard 2) \ T₀.powersetCard 2

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1,2,3], [0,4,5], [1,4], [1,5], [2,4], [2,5], [3,4], [3,5],
    [0], [0], [0], [1], [1], [2], [2], [3], [3], [4], [5]] : List (List (Fin 6)))[p.val]!).toFinset

private def K (p : Fin 8) : Finset (Fin 6) := D (p.castLE (by decide : 8 ≤ 19))

private def labelRank (U T : Finset (Fin 6)) (a : Fin 6) : ℕ :=
  (if a ∈ U ∩ T then 0 else if a ∈ U then 6 else 12) + a.val

private def row (U T : Finset (Fin 6)) (a : Fin 6) : Fin 6 :=
  ⟨(univ.filter fun b => labelRank U T b < labelRank U T a).card % 6, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private theorem row_certificate : ∀ U T : Finset (Fin 6),
    U.card = 4 → T.card = 3 → (univ \ U) ⊆ T →
    Function.Bijective (row U T) ∧ U.image (row U T) = U₀ ∧ T.image (row U T) = T₀ := by
  decide +kernel

private theorem K_members : ∀ j : Fin 8, K j = U₀ ∨ K j = T₀ ∨ K j ∈ P₀ := by
  decide +kernel

private theorem K_injective : Function.Injective K := by decide +kernel
private theorem K_pair_cover : ∀ s : Finset (Fin 6), s.card = 2 → ∃ j : Fin 8, s ⊆ K j := by
  decide +kernel

private theorem singleton_tally : ∀ a : Fin 6,
    (univ.filter fun p : Fin 19 => D p = {a}).card +
    (univ.filter fun j : Fin 8 => a ∈ K j).card = 5 := by decide +kernel

private theorem D_multifiber : ∀ s : Fin 19, 2 ≤ (D s).card →
    (univ.filter fun p : Fin 19 => D p = D s).card = 1 := by decide +kernel

private theorem D_positive : ∀ p : Fin 19, 0 < (D p).card := by decide +kernel

private theorem perm_of_fiber_le {α : Type} [DecidableEq α] (Y D : Fin 19 → α)
    (h : ∀ s, (univ.filter fun p => D p = s).card ≤ (univ.filter fun p => Y p = s).card) :
    ∃ π : Equiv.Perm (Fin 19), ∀ p, Y (π p) = D p := by
  classical
  let emb (s : α) : {p // D p = s} ↪ {p // Y p = s} :=
    (Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_subtype]
      exact h s)).some
  let embSigma : (Σ a : α, {p // D p = a}) ↪ (Σ a : α, {p // Y p = a}) :=
    Function.Embedding.sigmaMap (β := fun a => {p // D p = a})
      (β' := fun a => {p // Y p = a}) (Function.Embedding.refl α) emb
  let i := (Equiv.sigmaFiberEquiv D).symm.toEmbedding.trans
    (embSigma.trans (Equiv.sigmaFiberEquiv Y).toEmbedding)
  refine ⟨Equiv.ofBijective i ⟨i.injective, Finite.surjective_of_injective i.injective⟩, ?_⟩
  intro p
  exact (emb (D p) ⟨p, rfl⟩).property

set_option maxHeartbeats 1500000 in
private theorem perm_of_supports (Y : Fin 19 → Finset (Fin 6))
    (hi : ∀ p q, p ≠ q → (Y p ∩ Y q).card ≤ 1)
    (hc : ∀ a, (univ.filter fun p => a ∈ Y p).card = 5)
    (hK : ∀ j : Fin 8, ∃ p, Y p = K j) :
    ∃ π : Equiv.Perm (Fin 19), ∀ p, Y (π p) = D p := by
  classical
  choose τ hτ using hK
  have hτinj : Function.Injective τ := fun i j h => K_injective (by rw [← hτ i, ← hτ j, h])
  have cover (p : Fin 19) (hp : 2 ≤ (Y p).card) : ∃ j : Fin 8, τ j = p := by
    obtain ⟨s, hs, hsc⟩ := exists_subset_card_eq hp
    obtain ⟨j, hj⟩ := K_pair_cover s hsc
    refine ⟨j, ?_⟩
    by_contra hne
    have hin : s ⊆ Y (τ j) ∩ Y p := by rw [hτ j]; exact subset_inter hj hs
    have hle := card_le_card hin
    have hbound := hi _ _ hne
    omega
  have multi_incidence (a : Fin 6) :
      (univ.filter fun p => a ∈ Y p ∧ 2 ≤ (Y p).card).card =
        (univ.filter fun j : Fin 8 => a ∈ K j).card := by
    have heq : (univ.filter fun p => a ∈ Y p ∧ 2 ≤ (Y p).card) =
        (univ.filter fun j : Fin 8 => a ∈ K j).image τ := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h
        obtain ⟨j, rfl⟩ := cover p h.2
        exact ⟨j, by simpa only [hτ j] using h.1, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hk : ∀ j : Fin 8, 2 ≤ (K j).card := by decide +kernel
        exact ⟨by simpa only [hτ j] using hj, by simpa only [hτ j] using hk j⟩
    rw [heq, card_image_of_injective _ hτinj]
  have singleton_fiber (a : Fin 6) :
      (univ.filter fun p => D p = {a}).card = (univ.filter fun p => Y p = {a}).card := by
    have hs : ((univ.filter fun p => a ∈ Y p).filter fun p => ¬ 2 ≤ (Y p).card) =
        (univ.filter fun p => Y p = {a}) := by
      ext p
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨ha, hn⟩
        exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr ha) (by simp; omega)).symm
      · rintro h
        simp [h]
    have h := card_filter_add_card_filter_not (s := univ.filter fun p => a ∈ Y p)
      (fun p => 2 ≤ (Y p).card)
    rw [hs, hc] at h
    rw [filter_filter, multi_incidence] at h
    have ht := singleton_tally a
    omega
  have multi_fiber (s : Fin 19) (hDs : 2 ≤ (D s).card) :
      (univ.filter fun p => Y p = D s).card = 1 := by
    have hk : ∀ s : Fin 19, 2 ≤ (D s).card → ∃ j : Fin 8, K j = D s := by decide +kernel
    obtain ⟨j, hj⟩ := hk s hDs
    apply card_eq_one_iff_existsUnique.mpr
    refine ⟨τ j, by simp [hτ j, hj], ?_⟩
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    by_contra hne
    have h := hi p (τ j) hne
    rw [hp, hτ j, hj, inter_self] at h
    omega
  apply perm_of_fiber_le Y D
  intro s
  by_cases h : ∃ p, D p = s
  · obtain ⟨p, rfl⟩ := h
    by_cases hcard : 2 ≤ (D p).card
    · rw [D_multifiber p hcard, multi_fiber p hcard]
    · have hc1 : (D p).card = 1 := by have := D_positive p; omega
      obtain ⟨a, ha⟩ := card_eq_one.mp hc1
      rw [ha, singleton_fiber a]
  · have he : (univ.filter fun p : Fin 19 => D p = s) = ∅ := by
      ext p
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      exact fun he => h ⟨p, he⟩
    simp [he]

end Projective723Normalization

open Projective723Normalization Finset in
theorem OMA.solution :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
  classical
  intro C hi hc _
  dsimp only
  intro U hU hUc T hT hTc hcover hP
  obtain ⟨he, hU₀, hT₀⟩ := row_certificate U T hUc hTc hcover
  let e : Equiv.Perm (Fin 6) := Equiv.ofBijective (row U T) he
  let Y (p : Fin 19) := (C p).map e.toEmbedding
  have hUmap : U.map e.toEmbedding = U₀ := by rw [map_eq_image]; exact hU₀
  have hTmap : T.map e.toEmbedding = T₀ := by rw [map_eq_image]; exact hT₀
  let lift := (Finset.mapEmbedding e.toEmbedding).toEmbedding
  have hpmap := congrArg (Finset.map lift) hP
  rw [Finset.map_sdiff, Finset.map_sdiff] at hpmap
  simp only [lift, ← powersetCard_map, map_univ_equiv, hUmap, hTmap] at hpmap
  have hK (j : Fin 8) : ∃ p, Y p = K j := by
    rcases K_members j with hj | hj | hj
    · obtain ⟨p, _, hp⟩ := mem_image.mp hU
      exact ⟨p, by change (C p).map e.toEmbedding = K j; rw [hp, hUmap, hj]⟩
    · obtain ⟨p, _, hp⟩ := mem_image.mp hT
      exact ⟨p, by change (C p).map e.toEmbedding = K j; rw [hp, hTmap, hj]⟩
    · change K j ∈ _ \ _ at hj
      rw [← hpmap] at hj
      obtain ⟨s, hs, hsj⟩ := mem_map.mp hj
      obtain ⟨p, _, hp⟩ := mem_image.mp (mem_filter.mp hs).1
      exact ⟨p, by change (C p).map e.toEmbedding = K j; rw [hp]; exact hsj⟩
  have hi' (p q : Fin 19) (h : p ≠ q) : (Y p ∩ Y q).card ≤ 1 := by
    simpa only [Y, ← map_inter, card_map] using hi p q h
  have hc' (a : Fin 6) : (univ.filter fun p => a ∈ Y p).card = 5 := by
    convert hc (e.symm a) using 2
    ext p
    simp only [Y, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨b, hb, hba⟩
      have : b = e.symm a := e.injective (by simpa using hba)
      rwa [← this]
    · intro h
      exact ⟨e.symm a, h, e.apply_symm_apply a⟩
  obtain ⟨π, hπ⟩ := perm_of_supports Y hi' hc' hK
  exact ⟨e, π, hπ⟩
