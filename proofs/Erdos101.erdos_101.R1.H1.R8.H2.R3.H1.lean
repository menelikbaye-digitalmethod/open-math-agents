import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R3

/-! Uses the consecutive-bin estimate of @bennybuoy (#82862), and the vertical-fiber argument of the main reduction R1.H1.R2.H2.R1.H2.R4. Extract both coordinate partitions. Fix the correspondence between their slots and the marked rank, and orient the ordinate using one representative transversal. -/
namespace OrderedCore
open scoped Classical

private lemma pair_bound {V I : Type} {A : Finset I} {E : I → Finset V}
    (linear : ∀ i ∈ A, ∀ j ∈ A, ∀ p ∈ E i, ∀ q ∈ E i,
      p ≠ q → p ∈ E j → q ∈ E j → i = j)
    (D : Finset I) (sub : D ⊆ A) (T : Finset (V × V))
    (w : ∀ i ∈ D, ∃ t ∈ T, t.1 ∈ E i ∧ t.2 ∈ E i ∧ t.1 ≠ t.2) :
    D.card ≤ T.card := by
  classical
  choose f hf using fun i : D => w i i.property
  apply Finset.card_le_card_of_injective (f := fun i : D => (⟨f i, (hf i).1⟩ : T))
  intro i j eq
  have h : f i = f j := congrArg Subtype.val eq
  apply Subtype.ext
  exact linear i (sub i.property) j (sub j.property) _ (hf i).2.1 _
    (hf i).2.2.1 (hf i).2.2.2 (h ▸ (hf j).2.1) (h ▸ (hf j).2.2.1)

private lemma block_size {V : Type} (S : Finset V) (x : V → ℝ)
    (cap : ∀ r : ℝ, (S.filter (fun p => x p = r)).card ≤ 4)
    (k b : ℕ) (hk : 0 < k) :
    (S.filter (fun p => (S.filter (fun q => x q < x p)).card / k = b)).card ≤ k + 4 := by
  classical
  let L := fun p : V => S.filter (fun q => x q < x p)
  let B := S.filter (fun p => (L p).card / k = b)
  change B.card ≤ _
  by_cases h : B.Nonempty
  · obtain ⟨u, hu, low⟩ := B.exists_min_image x h
    obtain ⟨v, hv, high⟩ := B.exists_max_image x h
    have small : b * k ≤ (L u).card := by
      rw [← (Finset.mem_filter.mp hu).2]
      exact Nat.div_mul_le_self _ _
    have big : (L v).card < (b+1)*k := (Nat.div_lt_iff_lt_mul hk).mp
      (by have := (Finset.mem_filter.mp hv).2; omega)
    have dis : Disjoint (L u) B := Finset.disjoint_left.mpr (by
      intro q hq hb
      exact (Finset.mem_filter.mp hq).2.not_ge (low q hb))
    have inc : L u ∪ B ⊆ L v ∪ S.filter (fun p => x p = x v) := by
      intro q hq
      rcases Finset.mem_union.mp hq with hl | hb
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2.trans_le (high u hu)⟩)
      · have hs := (Finset.mem_filter.mp hb).1
        rcases (high q hb).lt_or_eq with lt | eq
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, lt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, eq⟩)
    have bound := (Finset.card_le_card inc).trans (Finset.card_union_le ..)
    rw [Finset.card_union_of_disjoint dis] at bound
    have := cap (x v)
    rw [Nat.add_mul, one_mul] at big
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem blocks :
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ,
    ∀ (V I : Type) (S : Finset V) (A : Finset I) (E : I → Finset V) (x : V → ℝ),
      N ≤ S.card → (∀ r : ℝ, (S.filter (fun p => x p = r)).card ≤ 4) →
      (∀ i ∈ A, E i ⊆ S ∧ (E i).card = 4) →
      (∀ i ∈ A, ∀ j ∈ A, ∀ p ∈ E i, ∀ q ∈ E i,
        p ≠ q → p ∈ E j → q ∈ E j → i = j) →
      ρ * (S.card : ℝ) ^ 2 ≤ A.card →
      ∃ B : Fin 4 → Finset V, (∀ i, B i ⊆ S) ∧
        (∀ i j, i < j → ∀ p ∈ B i, ∀ q ∈ B j, x p < x q) ∧
        ∃ F : Finset I, (ρ ^ 5 / 512) * (S.card : ℝ) ^ 2 ≤ F.card ∧
          ∀ e ∈ F, e ∈ A ∧ ∀ i, ∃ p ∈ B i, p ∈ E e := by
  classical
  intro ρ pos
  obtain ⟨N, hN⟩ := exists_nat_gt (30 / ρ)
  refine ⟨N, ?_⟩
  intro V I S A E x size cap edges linear dense
  have scale : 30 < ρ * (S.card : ℝ) := by
    have h := (div_lt_iff₀ pos).mp (hN.trans_le (Nat.cast_le.mpr size))
    linarith
  have npos : 0 < (S.card : ℝ) := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos pos.le h]
  have packing := pair_bound linear A (fun _ h => h) (S ×ˢ S) (by
    intro i hi
    obtain ⟨p,q,hp,hq,ne⟩ := Finset.one_lt_card_iff.mp (by rw [(edges i hi).2]; decide)
    exact ⟨(p,q), Finset.mem_product.mpr ⟨(edges i hi).1 hp, (edges i hi).1 hq⟩, hp,hq,ne⟩)
  rw [Finset.card_product] at packing
  have rho_le : ρ ≤ 1 := by
    have h : ρ * (S.card : ℝ)^2 ≤ (S.card : ℝ)^2 := dense.trans (by exact_mod_cast (by simpa [pow_two] using packing : A.card ≤ S.card^2))
    exact le_of_mul_le_mul_right (by simpa using h : ρ * (S.card : ℝ)^2 ≤ 1 * (S.card : ℝ)^2) (by positivity)
  let k := ⌈ρ * (S.card : ℝ) / 3⌉₊
  have klo : ρ * (S.card : ℝ) / 3 ≤ k := Nat.le_ceil _
  have khi : (k : ℝ) < ρ * (S.card : ℝ) / 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk : 0 < k := by exact_mod_cast (show 0 < (k : ℝ) by linarith)
  let bucket := fun p : V => (S.filter (fun q => x q < x p)).card / k
  let block := fun b => S.filter (fun p => bucket p = b)
  let m := S.card / k + 1
  have within (p : V) : bucket p < m := Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.card_filter_le ..))
  have mBound : (m : ℝ) * ρ ≤ 4 := by
    have mulDiv : ((S.card / k : ℕ) : ℝ) * k ≤ (S.card : ℝ) := by exact_mod_cast Nat.div_mul_le_self S.card k
    have prod := mul_le_mul_of_nonneg_left klo (Nat.cast_nonneg (S.card / k) : (0:ℝ) ≤ _)
    have aux : ((S.card / k : ℕ) : ℝ) * ρ ≤ 3 := by
      apply le_of_mul_le_mul_right (a := (S.card : ℝ)) <;> first | exact npos | nlinarith
    dsimp [m]
    push_cast
    nlinarith
  let pattern := fun i => (E i).image bucket
  let G := A.filter (fun i => (pattern i).card = 4)
  let D := A.filter (fun i => ¬ (pattern i).card = 4)
  let pairs := fun p : V => (block (bucket p)).image (Prod.mk p)
  have bad := pair_bound linear D (Finset.filter_subset ..) (S.biUnion pairs) (by
    intro i hi
    obtain ⟨ha, hn⟩ := Finset.mem_filter.mp hi
    have fail : ¬ Set.InjOn bucket (E i) := fun inj =>
      hn ((Finset.card_image_iff.mpr inj).trans (edges i ha).2)
    simp only [Set.InjOn, Finset.mem_coe, not_forall] at fail
    push Not at fail
    obtain ⟨p,hp,q,hq,eq,ne⟩ := fail
    exact ⟨(p,q), Finset.mem_biUnion.mpr ⟨p,(edges i ha).1 hp, Finset.mem_image.mpr
      ⟨q,Finset.mem_filter.mpr ⟨(edges i ha).1 hq,eq.symm⟩,rfl⟩⟩,hp,hq,ne⟩)
  have count : D.card ≤ S.card * (k+4) := calc
    _ ≤ _ := bad.trans Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ S, (k+4) := Finset.sum_le_sum fun p _ =>
      Finset.card_image_le.trans (block_size S x cap k (bucket p) hk)
    _ = _ := by simp
  have total : G.card + D.card = A.card := Finset.card_filter_add_card_filter_not ..
  have good : ρ * (S.card : ℝ)^2 / 2 ≤ G.card := by
    have h : (D.card : ℝ) ≤ (S.card : ℝ) * ((k : ℝ)+4) := by exact_mod_cast count
    have t : (G.card : ℝ) + D.card = A.card := by exact_mod_cast total
    nlinarith [mul_nonneg npos.le (show 0 ≤ ρ * (S.card : ℝ)/2 - (k+4) by linarith)]
  let T := G.image pattern
  have gn : G.Nonempty := Finset.card_pos.mp (by exact_mod_cast (show (0:ℝ) < G.card from lt_of_lt_of_le (by positivity) good))
  have tc : T.card ≤ m^4 := calc
    _ ≤ ((Finset.range m).powersetCard 4).card := Finset.card_le_card (by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_powersetCard.mpr ⟨by
        intro b hb
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hb
        exact Finset.mem_range.mpr (within p), (Finset.mem_filter.mp hi).2⟩)
    _ ≤ _ := by simpa using Nat.choose_le_pow m 4
  let d := ρ^5 / 512 * (S.card : ℝ)^2
  have avg : T.card • d ≤ (G.card : ℝ) := by
    rw [nsmul_eq_mul]
    have mr := pow_le_pow_left₀ (show 0 ≤ (m : ℝ)*ρ by positivity) mBound 4
    rw [mul_pow] at mr
    have tc' : (T.card : ℝ) ≤ (m : ℝ)^4 := by exact_mod_cast tc
    dsimp [d]
    calc
      _ ≤ (m : ℝ)^4 * (ρ^5 / 512 * (S.card : ℝ)^2) := by gcongr
      _ = ((m : ℝ)^4 * ρ^4) * (ρ * (S.card : ℝ)^2 / 512) := by ring
      _ ≤ (4:ℝ)^4 * (ρ * (S.card : ℝ)^2 / 512) := by gcongr
      _ ≤ _ := by linarith
  obtain ⟨t,ht,many⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (fun i (hi : i ∈ G) => Finset.mem_image_of_mem pattern hi) (gn.image pattern) avg
  obtain ⟨e,he,et⟩ := Finset.mem_image.mp ht
  have four : t.card = 4 := et ▸ (Finset.mem_filter.mp he).2
  let order := t.orderEmbOfFin four
  refine ⟨fun i => block (order i), fun _ => Finset.filter_subset .., ?_, _, many, ?_⟩
  · intro i j ij p hp q hq
    have h := order.strictMono ij
    rw [← (Finset.mem_filter.mp hp).2, ← (Finset.mem_filter.mp hq).2] at h
    by_contra! rev
    exact h.not_ge (Nat.div_le_div_right (Finset.card_le_card (by intro a ha; obtain ⟨hs,lt⟩ := Finset.mem_filter.mp ha; exact Finset.mem_filter.mpr ⟨hs,lt.trans_le rev⟩)))
  · intro i hi
    obtain ⟨hg,eq⟩ := Finset.mem_filter.mp hi
    have ha := (Finset.mem_filter.mp hg).1
    refine ⟨ha, fun j => ?_⟩
    have mem : order j ∈ pattern i := eq ▸ t.orderEmbOfFin_mem four j
    obtain ⟨p,hp,hb⟩ := Finset.mem_image.mp mem
    exact ⟨p,Finset.mem_filter.mpr ⟨(edges i ha).1 hp,hb⟩,hp⟩

open Finset EuclideanGeometry
lemma vertical_cap (S : Finset ℝ²) (hS : NonCollinearFor 5 (S : Set ℝ²)) (x : ℝ) :
    (S.filter (fun p => p 0 = x)).card ≤ 4 := by
  by_contra! h
  obtain ⟨Z,hZ,hn⟩ := exists_subset_card_eq (by omega : 5 ≤ (S.filter (fun p => p 0 = x)).card)
  apply hS (Z : Set ℝ²) (coe_subset.mpr (hZ.trans (filter_subset _ _))) Z.finite_toSet
    (by simpa using hn)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²), EuclideanSpace.single 1 (1 : ℝ), ?_⟩
  intro p hp
  have hx := (mem_filter.mp (hZ hp)).2
  refine ⟨p 1, ?_⟩
  ext i
  fin_cases i <;> simp [hx]


lemma horizontal_cap (S : Finset ℝ²) (hS : NonCollinearFor 5 (S : Set ℝ²)) (x : ℝ) :
    (S.filter (fun p => p 1 = x)).card ≤ 4 := by
  by_contra! h
  obtain ⟨Z,hZ,hn⟩ := exists_subset_card_eq (by omega : 5 ≤ (S.filter (fun p => p 1 = x)).card)
  apply hS (Z : Set ℝ²) (coe_subset.mpr (hZ.trans (filter_subset _ _))) Z.finite_toSet
    (by simpa using hn)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), EuclideanSpace.single 0 (1 : ℝ), ?_⟩
  intro p hp
  have hx := (mem_filter.mp (hZ hp)).2
  refine ⟨p 0, ?_⟩
  ext i
  fin_cases i <;> simp [hx]


end OrderedCore

open Finset EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R1 (four_points line_through)

namespace OrderedBoxes

private lemma trace_order (S : Finset ℝ²) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (z : ℝ² → ℝ) (Q : Fin 4 → Finset ℝ²)
    (hQ : ∀ i, Q i ⊆ S)
    (sep : ∀ i j, i < j → ∀ p ∈ Q i, ∀ q ∈ Q j, z p < z q)
    (hit : ∀ i, ∃ p ∈ Q i, p ∈ L) :
    ∃ u : Fin 4 → ℝ², (∀ i, u i ∈ Q i) ∧ StrictMono (fun i => z (u i)) ∧
      (∀ i, u i ∈ L) ∧ univ.image u = S.filter (fun p => p ∈ L) := by
  classical
  choose u hu hl using hit
  have mono : StrictMono (fun i => z (u i)) := fun i j ij => sep i j ij _ (hu i) _ (hu j)
  have inj : Function.Injective u := fun i j e => mono.injective (congrArg z e)
  refine ⟨u,hu,mono,hl,eq_of_subset_of_card_le ?_ ?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨hQ _ (hu i),hl i⟩
  · rw [card_image_of_injective _ inj,four_points hL]; decide

private lemma orientation {q : Fin 4 → ℝ²} {L : AffineSubspace ℝ ℝ²} {S : Finset ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hl : ∀ i, q i ∈ L)
    (mx : StrictMono (fun i => q i 0)) (hy : q 0 1 ≠ q 1 1) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ StrictMono (fun i => σ * q i 1) := by
  have hx := mx (show (0 : Fin 4) < 1 by decide)
  have ne : q 0 ≠ q 1 := fun e => hx.ne (congrArg (fun p : ℝ² => p 0) e)
  have line := line_through hL (hl 0) (hl 1) ne
  have coords (i) : ∃ t : ℝ, ∀ j : Fin 2, (1-t)*q 0 j + t*q 1 j = q i j := by
    obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (line ▸ hl i)
    refine ⟨t,fun j => ?_⟩
    simpa only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun p : ℝ² => p j) ht
  choose t ht using coords
  have mt : StrictMono t := by
    intro i j ij
    by_contra! h
    have prod := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx.le)
    nlinarith only [ht i 0,ht j 0,mx ij,prod]
  rcases lt_or_gt_of_ne hy with h | h
  · refine ⟨1,Or.inl rfl,?_⟩
    intro i j ij
    have prod := mul_pos (sub_pos.mpr (mt ij)) (sub_pos.mpr h)
    nlinarith only [ht i 1,ht j 1,prod]
  · refine ⟨-1,Or.inr rfl,?_⟩
    intro i j ij
    have prod := mul_pos (sub_pos.mpr (mt ij)) (sub_pos.mpr h)
    nlinarith only [ht i 1,ht j 1,prod]

private lemma largest_fiber {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (f : α → β) :
    ∃ (b : β) (G : Finset α), (∀ a ∈ G, f a = b) ∧ Fintype.card α ≤ Fintype.card β * G.card := by
  classical
  let A (b : β) := univ.filter (fun a => f a = b)
  obtain ⟨b,_,h⟩ := exists_max_image univ (fun b => (A b).card) univ_nonempty
  refine ⟨b,A b,fun a ha => (mem_filter.mp ha).2,?_⟩
  calc
    Fintype.card α = (univ : Finset α).card := card_univ.symm
    _ ≤ (univ.biUnion A).card := card_le_card (by
      intro a _
      exact mem_biUnion.mpr ⟨f a,mem_univ _,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
    _ ≤ (univ : Finset β).card * (A b).card := card_biUnion_le_card_mul _ _ _ h
    _ = _ := by rw [card_univ]

end OrderedBoxes

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R3.H1 := by
  classical
  intro δ pos
  let h := δ^5/512
  have hp : 0 < h := by dsimp [h]; positivity
  obtain ⟨N₁,ex⟩ := OrderedCore.blocks δ pos
  obtain ⟨N₂,ey⟩ := OrderedCore.blocks h hp
  refine ⟨(h^5/512)/1024,by positivity,max 1 (max N₁ N₂),?_⟩
  intro S T A hn _hTS cap dense data
  let E (L : AffineSubspace ℝ ℝ²) := S.filter (fun p => p ∈ L)
  have sets (L) (hl : L ∈ A) : E L ⊆ S ∧ (E L).card = 4 := ⟨filter_subset _ _,four_points (data L hl).1⟩
  have linear {L M} (hl : L ∈ A) (hm : M ∈ A) (p) (hp : p ∈ E L) (q) (hq : q ∈ E L)
      (pq : p ≠ q) (hp' : p ∈ E M) (hq' : q ∈ E M) : L = M :=
    (line_through (data _ hl).1 (mem_filter.mp hp).2 (mem_filter.mp hq).2 pq).symm.trans
      (line_through (data _ hm).1 (mem_filter.mp hp').2 (mem_filter.mp hq').2 pq)
  obtain ⟨X,xS,ox,D,dD,xhit⟩ := ex ℝ² _ S A E (fun p => p 0) (by omega)
    (OrderedCore.vertical_cap S cap) sets (fun _ hi _ hj => linear hi hj) dense
  have dsub : D ⊆ A := fun _ hL => (xhit _ hL).1
  obtain ⟨Y,yS,oy,F,dF,yhit⟩ := ey ℝ² _ S D E (fun p => p 1) (by omega)
    (OrderedCore.horizontal_cap S cap) (fun L hL => sets L (dsub hL))
    (fun _ hi _ hj => linear (dsub hi) (dsub hj)) dD
  have fd : F ⊆ D := fun _ hl => (yhit _ hl).1
  have fa := fd.trans dsub
  have xs (l : F) := OrderedBoxes.trace_order S (data _ (fa l.property)).1 (fun p => p 0) X xS ox (by
    intro i
    obtain ⟨p,hx,he⟩ := (xhit _ (fd l.property)).2 i
    exact ⟨p,hx,(mem_filter.mp he).2⟩)
  have ys (l : F) := OrderedBoxes.trace_order S (data _ (fa l.property)).1 (fun p => p 1) Y yS oy (by
    intro i
    obtain ⟨p,hy,he⟩ := (yhit _ l.property).2 i
    exact ⟨p,hy,(mem_filter.mp he).2⟩)
  choose u ux um ul uf using xs
  choose v vy vm _vl vf using ys
  have corresponding (l : F) (i : Fin 4) : ∃ j, u l i = v l j := by
    have hh : u l i ∈ univ.image (v l) := (vf l) ▸ mem_filter.mpr ⟨xS _ (ux l i),ul l i⟩
    obtain ⟨j,_,e⟩ := mem_image.mp hh
    exact ⟨j,e.symm⟩
  choose rank eq using corresponding
  have marked (l : F) : ∃ i, u l i ∈ T := by
    obtain ⟨z,hT,hz⟩ := (data _ (fa l.property)).2
    obtain ⟨i,_,hi⟩ := mem_image.mp (show z ∈ univ.image (u l) from (uf l) ▸ mem_filter.mpr ⟨_hTS hT,hz⟩)
    exact ⟨i,hi ▸ hT⟩
  choose mark hm using marked
  let label (l : F) := (rank l,mark l)
  obtain ⟨s,G,hG,hs⟩ := OrderedBoxes.largest_fiber (α := ↥F) (β := (Fin 4 → Fin 4) × Fin 4) label
  have count : F.card ≤ 1024 * G.card := by
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hs
    norm_num at hs
    exact hs
  have npos : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have cpos : 0 < (F.card : ℝ) := lt_of_lt_of_le (mul_pos (div_pos (pow_pos hp 5) (by norm_num)) (pow_pos npos 2)) dF
  have fnpos : 0 < F.card := by exact_mod_cast cpos
  have gne : G.Nonempty := card_pos.mp (by omega)
  obtain ⟨l,hl⟩ := gne
  have tag {l : F} (hl : l ∈ G) : rank l = s.1 ∧ mark l = s.2 := by
    have hh : label l = s := hG l hl
    exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  have uy {l : F} (hl : l ∈ G) (i) : u l i ∈ Y (s.1 i) := by
    rw [←(tag hl).1,eq l i]; exact vy _ _
  have yne : u l 0 1 ≠ u l 1 1 := by
    intro e
    rw [eq l 0,eq l 1] at e
    have e' := (vm l).injective e
    have e'' : u l 0 = u l 1 := (eq l 0).trans ((congrArg (v l) e').trans (eq l 1).symm)
    exact (um l (show (0:Fin 4) < 1 by decide)).ne (congrArg (fun z : ℝ² => z 0) e'')
  obtain ⟨σ,sign,mono⟩ := OrderedBoxes.orientation (data _ (fa l.property)).1 (ul l) (um l) yne
  let Z (i : Fin 4) := X i ∩ Y (s.1 i)
  let B (i : Fin 4) := if i = s.2 then Z i ∩ T else Z i
  have bZ (i) : B i ⊆ Z i := by dsimp only [B]; split <;> first | exact inter_subset_left | exact fun _ h => h
  have inB {l : F} (hl : l ∈ G) (i) : u l i ∈ B i := by
    have hz : u l i ∈ Z i := mem_inter.mpr ⟨ux l i,uy hl i⟩
    dsimp only [B]; split
    next ei => exact mem_inter.mpr ⟨hz,by rw [ei,←(tag hl).2]; exact hm l⟩
    next => exact hz
  let A' := G.image Subtype.val
  have ag : A'.card = G.card := card_image_of_injective _ Subtype.val_injective
  refine ⟨B,s.2,σ,A',sign,fun i => ((bZ i).trans inter_subset_left).trans (xS i),by simp [B],?_,?_,?_,?_⟩
  · intro i j ij p pi q qj
    obtain ⟨px,py⟩ := mem_inter.mp (bZ i pi)
    obtain ⟨qx,qy⟩ := mem_inter.mp (bZ j qj)
    refine ⟨ox i j ij _ px _ qx,?_⟩
    have rep := mono ij
    rcases sign with rfl | rfl
    · simp only [one_mul] at rep ⊢
      have ord : s.1 i < s.1 j := by
        rw [eq l i,eq l j] at rep
        rw [←(tag hl).1]
        exact (vm l).lt_iff_lt.mp rep
      exact oy _ _ ord _ py _ qy
    · simp only [neg_one_mul,neg_lt_neg_iff] at rep ⊢
      have ord : s.1 j < s.1 i := by
        rw [eq l i,eq l j] at rep
        rw [←(tag hl).1]
        exact (vm l).lt_iff_lt.mp rep
      exact oy _ _ ord _ qy _ py
  · intro L hL
    obtain ⟨l,_,rfl⟩ := mem_image.mp hL
    exact fa l.property
  · rw [ag]
    have hc : (F.card : ℝ) ≤ 1024 * G.card := by exact_mod_cast count
    linarith only [hc,dF]
  · intro L hA i
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hA
    have one : (B i).filter (fun p => p ∈ l.val) = {u l i} := by
      ext p
      constructor
      · intro hp
        obtain ⟨pb,pl⟩ := mem_filter.mp hp
        have px : p ∈ X i := (mem_inter.mp (bZ i pb)).1
        obtain ⟨j,_,e⟩ := mem_image.mp (show p ∈ univ.image (u l) from (uf l) ▸ mem_filter.mpr ⟨xS _ px,pl⟩)
        have ji : j = i := by
          rcases lt_trichotomy j i with h|h|h
          · exact ((ox j i h _ (ux l j) _ px).ne (congrArg (fun t : ℝ² => t 0) e)).elim
          · exact h
          · exact ((ox i j h _ px _ (ux l j)).ne (congrArg (fun t : ℝ² => t 0) e.symm)).elim
        exact mem_singleton.mpr (ji ▸ e.symm)
      · intro hp
        obtain rfl := mem_singleton.mp hp
        exact mem_filter.mpr ⟨inB hl i,ul l i⟩
    rw [one,card_singleton]
