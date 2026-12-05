import OMAReductions.R_Erdos559_erdos_559_variants_draganic_petrova_R2
import Mathlib

/-! The square coloring and cycle-by-cycle embedding scaffold are adapted from the merged Erdos559 Draganic–Petrova R1.H3 proof by @marcusbuffett. The two-layer occupancy estimate implements Theorem 3.11 of Draganić and Petrova, arXiv:2207.05048. -/
open SimpleGraph Finset
namespace Emb559

private theorem greedy {n : ℕ} (B : Fin n → Finset (Fin n))
    (hs : ∀ x y, x ∈ B y → y ∈ B x) (hl : ∀ x, x ∉ B x) (hb : ∀ x, (B x).card ≤ 9) :
    ∃ k : Fin n → Fin 10, ∀ x y, y ∈ B x → k x ≠ k y := by
  classical
  suffices h : ∀ s : Finset (Fin n), ∃ k : Fin n → Fin 10,
      ∀ x ∈ s, ∀ y ∈ s, y ∈ B x → k x ≠ k y by simpa using h univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨k,hk⟩ := ih
    have less : ((B a).image k).card < (univ : Finset (Fin 10)).card := by
      simpa using (lt_of_le_of_lt (card_image_le.trans (hb a)) (by decide : 9 < 10))
    obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card less
    refine ⟨Function.update k a b, ?_⟩
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hx
    · have hya : y ≠ x := fun e => hl x (e ▸ hxy)
      simpa [Function.update, hya] using (show b ≠ k y from fun e => hb (e ▸ mem_image_of_mem k hxy))
    rcases mem_insert.mp hy with rfl | hy
    · have hxa : x ≠ y := fun e => hl y (e ▸ hxy)
      simpa [Function.update, hxa] using (show k x ≠ b from fun e => hb (e ▸ mem_image_of_mem k (hs _ _ hxy)))
    · simpa [Function.update, ne_of_mem_of_not_mem hx ha, ne_of_mem_of_not_mem hy ha] using hk x hx y hy hxy

private theorem squareColors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hm : G.maxDegree ≤ 3) :
    ∃ k : Fin n → Fin 10, (∀ x y, G.Adj x y → k x ≠ k y) ∧
      (∀ x y z, x ≠ z → G.Adj x y → G.Adj y z → k x ≠ k z) := by
  classical
  let B (x : Fin n) := G.neighborFinset x ∪ (G.neighborFinset x).biUnion
    (fun y => (G.neighborFinset y).erase x)
  have memB x z : z ∈ B x ↔ G.Adj x z ∨ (z ≠ x ∧ ∃ y, G.Adj x y ∧ G.Adj y z) := by
    simp only [B,mem_union,mem_biUnion,mem_erase,mem_neighborFinset]
    tauto
  have bound x : (B x).card ≤ 9 := by
    have degree (a : Fin n) := (G.degree_le_maxDegree a).trans hm
    have h := card_biUnion_le_card_mul (G.neighborFinset x) (fun y => (G.neighborFinset y).erase x) 2 (by
      intro y hy
      rw [card_erase_of_mem ((G.mem_neighborFinset y x).mpr ((G.mem_neighborFinset x y).mp hy).symm),G.card_neighborFinset_eq_degree]
      have := degree y
      omega)
    have hh := card_union_le (G.neighborFinset x) ((G.neighborFinset x).biUnion (fun y => (G.neighborFinset y).erase x))
    change _ ≤ _ at h
    rw [G.card_neighborFinset_eq_degree] at h hh
    dsimp [B]
    have := degree x
    omega
  obtain ⟨k,hk⟩ := greedy B (by
    intro x y h
    rcases (memB _ _).mp h with h | ⟨ne,w,hw1,hw2⟩
    · exact (memB _ _).mpr (Or.inl h.symm)
    · exact (memB _ _).mpr (Or.inr ⟨ne.symm,w,hw2.symm,hw1.symm⟩)) (by simp [memB]) bound
  exact ⟨k,fun x y h => hk _ _ ((memB _ _).mpr (Or.inl h)),
    fun x y z ne h1 h2 => hk _ _ ((memB _ _).mpr (Or.inr ⟨ne.symm,y,h1,h2⟩))⟩

private theorem extendStart {n N : ℕ} (A : Finset (Fin n)) (D : Finset (Fin N))
    (e : A ↪ D) (hD : 2*n ≤ D.card) :
    ∃ f : Fin n ↪ Fin N, (∀ x, f x ∈ D) ∧ ∀ x : A, f x = (e x).val := by
  classical
  let T := (univ : Finset A).image fun x => (e x).val
  have hT : T.card ≤ n := by
    have h : T.card ≤ (univ : Finset A).card := card_image_le
    exact (by simpa [T] using h : T.card ≤ A.card) |>.trans (by simpa using A.card_le_univ)
  have room : Fintype.card (Fin n) ≤ Fintype.card ↥(D \ T) := by
    simp only [Fintype.card_fin,Fintype.card_coe]
    have := card_le_card_sdiff_add_card (s := D) (t := T)
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le room
  let f (x : Fin n) : Fin N := if hx : x ∈ A then (e ⟨x,hx⟩).val else (g x).val
  have outside x : (g x).val ∉ T := (mem_sdiff.mp (g x).property).2
  have inside (x : A) : (e x).val ∈ T := mem_image_of_mem _ (mem_univ x)
  have inj : Function.Injective f := by
    intro x y eq
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [f,hx,hy] at eq
    · exact eq
    · exact False.elim (outside y (eq ▸ inside ⟨x,hx⟩))
    · exact False.elim (outside x (eq.symm ▸ inside ⟨y,hy⟩))
    · exact eq
  refine ⟨⟨f,inj⟩,?_,?_⟩
  · intro x
    change f x ∈ D
    by_cases hx : x ∈ A
    · simpa [f,hx] using (e ⟨x,hx⟩).property
    · simpa [f,hx] using (mem_sdiff.mp (g x).property).1
  · intro x
    change f x.val = _
    simp [f,x.property]

private theorem few_bad {N : ℕ} (F : SimpleGraph (Fin N)) [DecidableRel F.Adj] (X : Finset (Fin N))
    (t cap k : ℝ) (hk : 0 < k) (ht : cap < t)
    (upper : ∀ U : Finset (Fin N), k ≤ U.card →
      (((U ×ˢ X).filter fun e => F.Adj e.1 e.2).card : ℝ) ≤ U.card * cap) :
    ((univ.filter fun u => t ≤ ((X.filter (F.Adj u)).card : ℝ)).card : ℝ) < k := by
  classical
  let U := univ.filter fun u => t ≤ ((X.filter (F.Adj u)).card : ℝ)
  change (U.card : ℝ) < k
  by_contra! h
  have pos : 0 < (U.card : ℝ) := hk.trans_le h
  have count : ((U ×ˢ X).filter fun e => F.Adj e.1 e.2).card = ∑ u ∈ U, (X.filter (F.Adj u)).card := by
    rw [card_filter, sum_product]
    simp only [card_filter]
  have low : (U.card : ℝ)*t ≤ ∑ u ∈ U, ((X.filter (F.Adj u)).card : ℝ) := by
    simpa using (sum_le_sum (s := U) (f := fun _ => t) (g := fun u => ((X.filter (F.Adj u)).card : ℝ)) (fun u hu => (mem_filter.mp hu).2))
  have hi := upper U h
  rw [count, Nat.cast_sum] at hi
  exact (lt_of_lt_of_le (mul_lt_mul_of_pos_left ht pos) (low.trans hi)).false

private theorem backup_count {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (degree : G.maxDegree ≤ 3) (f f₀ : Fin n ↪ Fin N) (U : Finset (Fin N)) (B : Finset (Fin n))
    (cert : ∀ x ∈ B, ∃ u ∈ U, u = f₀ x ∨ ∃ y, G.Adj x y ∧ f y = u) : B.card ≤ 4 * U.card := by
  classical
  let Z (g : Fin n ↪ Fin N) := univ.filter fun y => g y ∈ U
  have zcard (g : Fin n ↪ Fin N) : (Z g).card ≤ U.card :=
    card_le_card_of_injOn g (fun _ hx => (mem_filter.mp hx).2) g.injective.injOn
  have sub : B ⊆ Z f₀ ∪ (Z f).biUnion (fun y => G.neighborFinset y) := by
    intro x hx
    rcases cert x hx with ⟨u,hu,e | ⟨y,adj,e⟩⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e ▸ hu⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,e.symm ▸ hu⟩,(G.mem_neighborFinset _ _).mpr adj.symm⟩)
  have bound : ∑ y ∈ Z f, (G.neighborFinset y).card ≤ (Z f).card * 3 := by
    simpa using (sum_le_sum (s := Z f) (f := fun y => (G.neighborFinset y).card) (g := fun _ => 3) (fun y _ => (G.degree_le_maxDegree y).trans degree))
  have h := (card_le_card sub).trans (card_union_le _ _)
  have h' := (card_biUnion_le (s := Z f) (t := fun y => G.neighborFinset y)).trans bound
  have z0 := zcard f₀
  have z1 := zcard f
  omega

end Emb559
open Emb559

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2.H3 := by
  classical
  intro N n ℓ c p d K nt F V D G V₀ parts emb hℓ hn hnN hdeg hc hp hd hK dens scale hunit
    sizeD sizeV disjV nb uniform cycle cover baseDisj apart core rings prior
  obtain ⟨color,c₁,c₂⟩ := squareColors G hdeg
  have sizeDn : 2*n ≤ D.card := by exact_mod_cast (show (2:ℝ)*n ≤ D.card by linarith)
  obtain ⟨f₀,hD,he⟩ := extendStart V₀ D emb sizeDn
  let occ (f : Fin n → Fin N) := (univ.image f) \ D
  let bad (f : Fin n → Fin N) := univ.filter fun u => nt*d/4 ≤ (((occ f).filter (F.Adj u)).card : ℝ)
  have bad_small (f : Fin n → Fin N) : ((bad f).card : ℝ) < K/p := by
    apply few_bad F (occ f) (nt*d/4) (4*(c*N)*p) (K/p) (by positivity) (by linarith)
    intro U hU
    have hX : ((occ f).card : ℝ) ≤ c*N := by
      apply le_trans _ hnN
      exact_mod_cast (card_le_card (sdiff_subset : occ f ⊆ univ.image f)).trans (by simpa using (card_image_le (s := univ) (f := f)))
    have hb := uniform U (occ f) hU hX (by exact disjoint_sdiff_self_left)
    convert hb using 1 <;> ring
  let A (i : ℕ) := univ.filter fun x => x ∈ V₀ ∨ ∃ j : ℕ, ∃ hj : j < parts.length, j < i ∧ x ∈ parts[j]
  have memA i x : x ∈ A i ↔ x ∈ V₀ ∨ ∃ j : ℕ, ∃ hj : j < parts.length, j < i ∧ x ∈ parts[j] := by simp [A]
  let P (i : ℕ) := ∃ f : Fin n ↪ Fin N,
    (∀ x, f x ∈ D ∨ (x ∈ A i ∧ ∃ j, f x ∈ V (color x) j)) ∧
    (∀ x, x ∉ A i → f x = f₀ x) ∧
    (∀ x, f x ∈ V (color x) 1 → ∃ u ∈ bad f, u = f₀ x ∨ ∃ y ∈ A i, G.Adj x y ∧ f y = u) ∧
    (∀ x ∈ A i, ∀ y ∈ A i, G.Adj x y → F.Adj (f x) (f y))
  have start : P 0 := by
    refine ⟨f₀,fun x => Or.inl (hD x),fun _ _ => rfl,?_,?_⟩
    · intro x hV
      exact (disjoint_left.mp (sizeV (color x) 1).2 hV (hD x)).elim
    · intro x hx y hy edge
      have hx' : x ∈ V₀ := by simpa [A] using hx
      have hy' : y ∈ V₀ := by simpa [A] using hy
      rw [he ⟨x,hx'⟩,he ⟨y,hy'⟩]
      exact core ⟨x,hx'⟩ ⟨y,hy'⟩ edge
  have step (i : ℕ) (hi : i < parts.length) (before : P i) : P (i+1) := by
    obtain ⟨f,loc,unplaced,backup,ok⟩ := before
    let C := parts[i]
    have hC : C ∈ parts := List.getElem_mem hi
    have clear x (hx : x ∈ C) : x ∉ A i := by
      intro h
      rcases (memA i x).mp h with h | ⟨j,hj,lt,h⟩
      · exact disjoint_left.mp (baseDisj C hC) h hx
      · exact disjoint_left.mp ((List.pairwise_iff_getElem.mp apart) j i hj hi lt) h hx
    have extendA x : x ∈ A (i+1) ↔ x ∈ A i ∨ x ∈ C := by
      rw [memA,memA]
      constructor
      · rintro (h | ⟨j,hj,lt,h⟩)
        · exact Or.inl (Or.inl h)
        · by_cases e : j = i
          · subst j; exact Or.inr h
          · exact Or.inl (Or.inr ⟨j,hj,by omega,h⟩)
      · rintro ((h | ⟨j,hj,lt,h⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨j,hj,by omega,h⟩
        · exact Or.inr ⟨i,hi,by omega,h⟩
    obtain ⟨long,idx,ringEdges⟩ := rings C hC
    haveI : NeZero C.card := ⟨by omega⟩
    let v (r : Fin C.card) : Fin n := (idx.symm r).val
    have vin r : v r ∈ C := (idx.symm r).property
    have vi : Function.Injective v := fun _ _ h => idx.symm.injective (Subtype.ext h)
    have follows (r : Fin C.card) : G.Adj (v r) (v (r+1)) := by
      apply (ringEdges (idx.symm r) (idx.symm (r+1))).mpr
      left
      simp only [Equiv.apply_symm_apply,Fin.val_add]
      rw [show (1 : Fin C.card).val = 1 by change 1 % C.card = 1; exact Nat.mod_eq_of_lt (by omega)]
    let earlier (r : Fin C.card) (x : Fin n) := x ∈ A i ∧ G.Adj (v r) x
    have unique r x y (hx : earlier r x) (hy : earlier r y) : x = y := by
      apply card_le_one.mp (prior i hi (v r) (vin r))
      all_goals
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
      · refine ⟨hx.2,?_⟩
        rcases (memA _ _).mp hx.1 with h | ⟨j,hj,lt,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨j,lt,h⟩
      · refine ⟨hy.2,?_⟩
        rcases (memA _ _).mp hy.1 with h | ⟨j,hj,lt,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨j,lt,h⟩
    let a (r : Fin C.card) := if h : ∃ x, earlier r x then h.choose else v r
    have anchor r : earlier r (a r) ∨ a r = v r := by
      dsimp [a]; split
      · exact Or.inl (Exists.choose_spec ‹_›)
      · exact Or.inr rfl
    have anchor_eq r x (hx : earlier r x) : a r = x := by
      have hex : ∃ y, earlier r y := ⟨x,hx⟩
      exact (by simpa [a,hex] using unique r _ x hex.choose_spec hx)
    have multiplicity (z : Fin N) : (univ.filter (fun r => f (a r) = z)).card ≤ 3 := by
      by_cases hz : ∃ x, f x = z
      · obtain ⟨x,rfl⟩ := hz
        by_cases hx : x ∈ A i
        · apply le_trans (card_le_card_of_injOn v (t := G.neighborFinset x) ?_ vi.injOn) ((G.degree_le_maxDegree x).trans hdeg)
          intro r hr
          have e := f.injective (mem_filter.mp hr).2
          rcases anchor r with h | h
          · exact (G.mem_neighborFinset _ _).mpr (e ▸ h.2.symm)
          · exact False.elim (clear _ (vin r) ((h.symm.trans e).symm ▸ hx))
        · suffices (univ.filter (fun r => f (a r) = f x)).card ≤ 1 by omega
          apply card_le_one.mpr
          have eqv r (hr : f (a r) = f x) : v r = x := by
            have e := f.injective hr
            rcases anchor r with h | h
            · exact False.elim (hx (e ▸ h.1))
            · exact h.symm.trans e
          intro r hr s hs
          exact vi ((eqv _ (mem_filter.mp hr).2).trans (eqv _ (mem_filter.mp hs).2).symm)
      · have emp : (univ.filter (fun r => f (a r) = z)) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          exact fun r hr => hz ⟨_,(mem_filter.mp hr).2⟩
        simp [emp]
    let col (r : Fin C.card) := color (v r)
    have eligible r : f (a r) ∈ D ∨ ∃ a' b', a' ≠ col r ∧ a' ≠ col (r+1) ∧
        a' ≠ col (r-1) ∧ f (a r) ∈ V a' b' := by
      rcases loc (a r) with h | ⟨inA,j,hpart⟩
      · exact Or.inl h
      right
      have ne (s : Fin C.card) : a r ≠ v s := fun eq => clear _ (vin s) (eq ▸ inA)
      have ear : earlier r (a r) := (anchor r).resolve_right (ne r)
      refine ⟨_,j,c₁ _ _ ear.2.symm,c₂ _ _ _ (ne _) ear.2.symm (follows r),?_,hpart⟩
      apply c₂ _ _ _ (ne _) ear.2.symm
      simpa using (follows (r-1)).symm
    let used := univ.image f
    let W (r : Fin C.card) (j : Fin 2) := (V (col r) j).filter (F.Adj (f (a r)))
    let bit (r : Fin C.card) : Fin 2 := if nt*d/20 ≤ (((W r 0) \ used).card : ℝ) then 0 else 1
    let S (r : Fin C.card) := W r (bit r) \ used
    have lower (r : Fin C.card) (j : Fin 2) : nt*d/2 ≤ ((W r j).card : ℝ) := by
      apply nb
      rcases eligible r with h | ⟨a',b',h,_,_,hV⟩
      · exact Or.inl h
      · exact Or.inr ⟨a',b',h,hV⟩
    have spill (r : Fin C.card) (hb : bit r = 1) : f (a r) ∈ bad f := by
      have small : ¬ nt*d/20 ≤ (((W r 0) \ used).card : ℝ) := by
        intro h
        simp [bit,h] at hb
      have sub : W r 0 ∩ used ⊆ (occ f).filter (F.Adj (f (a r))) := by
        intro x hx
        obtain ⟨hw,hu⟩ := mem_inter.mp hx
        obtain ⟨hv,adj⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,disjoint_left.mp (sizeV _ _).2 hv⟩,adj⟩
      have card := card_sdiff_add_card_inter (W r 0) used
      have realCard : ((((W r 0) \ used).card : ℝ) + ((W r 0 ∩ used).card : ℝ)) = (W r 0).card := by exact_mod_cast card
      have mono : ((W r 0 ∩ used).card : ℝ) ≤ (((occ f).filter (F.Adj (f (a r)))).card : ℝ) := by exact_mod_cast card_le_card sub
      apply mem_filter.mpr
      exact ⟨mem_univ _,by linarith [lower r 0]⟩
    let B := univ.filter fun x => f x ∈ V (color x) 1
    have hbcount : B.card ≤ 4*(bad f).card := by
      apply backup_count G hdeg f f₀ (bad f) B
      intro x hx
      rcases backup x (mem_filter.mp hx).2 with ⟨u,hu,h | ⟨y,_,h,e⟩⟩
      · exact ⟨u,hu,Or.inl h⟩
      · exact ⟨u,hu,Or.inr ⟨y,h,e⟩⟩
    have sizeS r : nt*d/20 ≤ (S r).card := by
      by_cases hs : nt*d/20 ≤ (((W r 0) \ used).card : ℝ)
      · simpa [S,bit,if_pos hs] using hs
      · have hb : bit r = 1 := if_neg hs
        have sub : W r 1 ∩ used ⊆ B.image f := by
          intro z hz
          obtain ⟨hw,hu⟩ := mem_inter.mp hz
          obtain ⟨x,_,rfl⟩ := mem_image.mp hu
          have hV := (mem_filter.mp hw).1
          apply mem_image_of_mem
          apply mem_filter.mpr
          refine ⟨mem_univ _,?_⟩
          rcases loc x with hd' | ⟨_,j,hj⟩
          · exact (disjoint_left.mp (sizeV _ _).2 hV hd').elim
          · have eq : (color x,j) = (col r,1) := by
              by_contra h
              exact disjoint_left.mp (disjV _ _ _ _ h) hj hV
            have jj : j = 1 := congrArg Prod.snd eq
            rwa [← jj]
        have occBound : (W r 1 ∩ used).card ≤ 4*(bad f).card := (card_le_card sub).trans (card_image_le.trans hbcount)
        have occR : ((W r 1 ∩ used).card : ℝ) ≤ 4 * ((bad f).card : ℝ) := by exact_mod_cast occBound
        have count : ((((W r 1) \ used).card : ℝ) + ((W r 1 ∩ used).card : ℝ)) = (W r 1).card := by exact_mod_cast card_sdiff_add_card_inter (W r 1) used
        change nt*d/20 ≤ (((W r (bit r)) \ used).card : ℝ)
        rw [hb]
        have sc : 3 * (K / p) ≤ nt*d/4 := by simpa only [mul_div_assoc] using scale
        linarith only [lower r 1,bad_small f,occR,count,sc,hunit]
    have csize : (C.card:ℝ) ≤ c*N := le_trans (by exact_mod_cast (show C.card ≤ n by simpa using C.card_le_univ)) hnN
    obtain ⟨b,memB,edges⟩ := cycle C.card long csize col bit (fun r => f (a r)) S
      (fun r => c₁ _ _ (follows r)) multiplicity eligible (fun r => ⟨sdiff_subset,sizeS r⟩)
    have fresh r x : b r ≠ f x := fun eq => (mem_sdiff.mp (memB r)).2 (eq ▸ mem_image_of_mem f (mem_univ x))
    have link r : F.Adj (f (a r)) (b r) := (mem_filter.mp (mem_sdiff.mp (memB r)).1).2
    let g (x : Fin n) := if hx : x ∈ C then b (idx ⟨x,hx⟩) else f x
    have stay x (hx : x ∈ A i) : g x = f x := by
      have out : x ∉ C := fun h => clear x h hx
      simp [g,out]
    have onCycle (x : C) : g x.val = b (idx x) := by simp [g,x.property]
    have ginj : Function.Injective g := by
      intro x y eq
      by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> simp only [g,hx,hy,dif_pos,dif_neg] at eq
      · exact congrArg Subtype.val (idx.injective (b.injective eq))
      · exact False.elim (fresh _ _ eq)
      · exact False.elim (fresh _ _ eq.symm)
      · exact f.injective eq
    have across (x : C) (y : Fin n) (hy : y ∈ A i) (edge : G.Adj x.val y) : F.Adj (g x.val) (g y) := by
      have vx : v (idx x) = x.val := by simp [v]
      have ey : earlier (idx x) y := ⟨hy,vx.symm ▸ edge⟩
      rw [onCycle,stay _ hy]
      simpa only [anchor_eq _ _ ey] using (link (idx x)).symm
    have oneval : (1 : Fin C.card).val = 1 := by change 1 % C.card = 1; exact Nat.mod_eq_of_lt (by omega)
    have next (r s : Fin C.card) (h : (r.val+1)%C.card = s.val) : r+1 = s := by
      apply Fin.ext
      simpa only [Fin.val_add,oneval] using h
    let g' : Fin n ↪ Fin N := ⟨g,ginj⟩
    have persist : occ f ⊆ occ g' := by
      intro z hz
      obtain ⟨him,hd'⟩ := mem_sdiff.mp hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp him
      have hx : x ∈ A i := by
        rcases loc x with h | ⟨hx,_⟩
        · exact (hd' h).elim
        · exact hx
      exact mem_sdiff.mpr ⟨mem_image.mpr ⟨x,mem_univ _,stay x hx⟩,hd'⟩
    have persistBad : bad f ⊆ bad g' := by
      intro u hu
      apply mem_filter.mpr
      refine ⟨mem_univ _,(mem_filter.mp hu).2.trans ?_⟩
      exact_mod_cast card_le_card (filter_subset_filter (F.Adj u) persist)
    refine ⟨g',?_,?_,?_,?_⟩
    · intro x
      change g x ∈ D ∨ _
      by_cases hx : x ∈ C
      · let z : C := ⟨x,hx⟩
        refine Or.inr ⟨(extendA x).mpr (Or.inr hx),bit (idx z),?_⟩
        change g z.val ∈ V (color z.val) (bit (idx z))
        rw [onCycle]
        simpa [col,v] using (mem_filter.mp (mem_sdiff.mp (memB (idx z))).1).1
      · have eq : g x = f x := by simp [g,hx]
        rcases loc x with h | ⟨h,j,hv⟩
        · exact Or.inl (eq.symm ▸ h)
        · exact Or.inr ⟨(extendA x).mpr (Or.inl h),j,show g x ∈ V (color x) j by rwa [eq]⟩
    · intro x hx
      have ho : x ∉ C := fun hh => hx ((extendA _).mpr (Or.inr hh))
      have old : x ∉ A i := fun hh => hx ((extendA _).mpr (Or.inl hh))
      simpa [g',g,ho] using unplaced x old
    · intro x hx
      by_cases hC' : x ∈ C
      · let z : C := ⟨x,hC'⟩
        let r := idx z
        have vr : v r = x := by simp [v,r,z]
        have gez : g x = b r := onCycle z
        have inPart : b r ∈ V (col r) (bit r) := (mem_filter.mp (mem_sdiff.mp (memB r)).1).1
        have h1 : b r ∈ V (color x) 1 := by rwa [← gez]
        have eq : (col r,bit r) = (color x,1) := by
          by_contra ne
          exact disjoint_left.mp (disjV _ _ _ _ ne) inPart h1
        have hb : bit r = 1 := congrArg Prod.snd eq
        refine ⟨f (a r),persistBad (spill r hb),?_⟩
        rcases anchor r with h | h
        · exact Or.inr ⟨a r,(extendA _).mpr (Or.inl h.1), vr ▸ h.2,stay _ h.1⟩
        · exact Or.inl (by rw [h,vr,unplaced x (clear x hC')])
      · have geq : g x = f x := by simp [g,hC']
        have h1 : f x ∈ V (color x) 1 := by rwa [← geq]
        rcases backup x h1 with ⟨u,hu,h | ⟨y,hy,adj,eq⟩⟩
        · exact ⟨u,persistBad hu,Or.inl h⟩
        · exact ⟨u,persistBad hu,Or.inr ⟨y,(extendA _).mpr (Or.inl hy),adj,(stay _ hy).trans eq⟩⟩
    · intro x hx y hy edge
      change F.Adj (g x) (g y)
      rcases (extendA x).mp hx with hx | hx <;> rcases (extendA y).mp hy with hy | hy
      · rw [stay _ hx,stay _ hy]
        exact ok _ hx _ hy edge
      · exact (across ⟨y,hy⟩ x hx edge.symm).symm
      · exact across ⟨x,hx⟩ y hy edge
      · let X : C := ⟨x,hx⟩
        let Y : C := ⟨y,hy⟩
        change F.Adj (g X.val) (g Y.val)
        rw [onCycle,onCycle]
        rcases (ringEdges X Y).mp edge with h | h
        · rw [← next _ _ h]; exact edges _
        · rw [← next _ _ h]; exact (edges _).symm
  have allP : ∀ i, i ≤ parts.length → P i := by
    intro i
    induction i with
    | zero => exact fun _ => start
    | succ i ih => exact fun h => step i (by omega) (ih (by omega))
  obtain ⟨f,_,_,_,maps⟩ := allP _ le_rfl
  have mem x : x ∈ A parts.length := by
    apply (memA _ _).mpr
    rcases cover x with h | ⟨C,hC,h⟩
    · exact Or.inl h
    · obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hC
      exact Or.inr ⟨j,hj,hj,he.symm ▸ h⟩
  exact isContained_iff_exists_le_comap.mpr ⟨f,fun {x y} e => maps _ (mem _) _ (mem _) e⟩

