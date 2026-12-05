import OMAStatements.S_mo_431094

namespace PolyhedralCover
open Set
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def Describes (H : Finset (Set V)) (S : Set V) : Prop :=
  (∀ a ∈ H, Convex ℝ a ∧ Convex ℝ aᶜ) ∧
    ∀ x y : V, (∀ a ∈ H, x ∈ a ↔ y ∈ a) → x ∈ S → y ∈ S

lemma simplex_cuts [FiniteDimensional ℝ V] (s : Finset V) (hs : AffineIndependent ℝ ((↑) : s → V)) :
    ∃ H : Finset (Set V), Describes H (convexHull ℝ (s : Set V)) := by
  classical
  obtain ⟨T,hsub,hi,ht⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  let b : AffineBasis T ℝ V := ⟨Subtype.val, hi, by simpa using ht⟩
  let := b.finite
  let := Fintype.ofFinite T
  let u : Finset T := Finset.univ.filter (fun i => i.val ∈ s)
  let lower (i : T) : Set V := b.coord i ⁻¹' Ici 0
  let upper (i : T) : Set V := b.coord i ⁻¹' Iic 0
  let H := Finset.univ.image lower ∪ Finset.univ.image upper
  have hL (i : T) : lower i ∈ H :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _,rfl⟩)
  have hU (i : T) : upper i ∈ H :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _,rfl⟩)
  refine ⟨H, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨(convex_Ici _).affine_preimage _, by
        simpa only [lower, ← Set.preimage_compl, compl_Ici] using
          (convex_Iio (𝕜 := ℝ) 0).affine_preimage (b.coord i)⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨(convex_Iic _).affine_preimage _, by
        simpa only [upper, ← Set.preimage_compl, compl_Iic] using
          (convex_Ioi (𝕜 := ℝ) 0).affine_preimage (b.coord i)⟩
  · intro x y he hx
    have hfull : (s : Set V) ⊆ Set.range b := by
      intro v hv
      exact ⟨⟨v,hsub hv⟩,rfl⟩
    have hx' := convexHull_mono (𝕜 := ℝ) hfull hx
    rw [b.convexHull_eq_nonneg_coord] at hx'
    have hpos (i : T) : 0 ≤ b.coord i y := (he _ (hL i)).mp (hx' i)
    have hzero (i : T) (hui : i ∉ u) : b.coord i y = 0 := by
      apply le_antisymm _ (hpos i)
      apply (he _ (hU i)).mp
      apply convexHull_min (t := upper i) _ ((convex_Iic 0).affine_preimage (b.coord i)) hx
      intro v hv
      let j : T := ⟨v,hsub hv⟩
      have hij : i ≠ j := fun e => hui (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e ▸ hv⟩)
      change b.coord i (b j) ≤ 0
      rw [b.coord_apply_ne hij]
    have hsum : ∑ i ∈ u, b.coord i y = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ u) (fun i _ hi => hzero i hi),
        b.sum_coord_apply_eq_one]
    have hcomb : ∑ i ∈ u, b.coord i y • b i = y := by
      rw [Finset.sum_subset (Finset.subset_univ u) (fun i _ hi => by rw [hzero i hi,zero_smul]),
        b.linear_combination_coord_eq_self]
    have hm := u.centerMass_mem_convexHull (w := fun i => b.coord i y) (z := b)
      (fun i _ => hpos i) (by rw [hsum]; norm_num)
      (fun i hi => (Finset.mem_filter.mp hi).2 : ∀ i ∈ u, b i ∈ (s : Set V))
    rwa [u.centerMass_eq_of_sum_1 _ hsum, hcomb] at hm

lemma from_cuts (S : Set V) (H : Finset (Set V)) (h : Describes H S) :
    ∃ (K : ℕ) (C : Fin K → Set V),
      (∀ i, (C i).Nonempty ∧ C i ⊆ S ∧ Convex ℝ (C i)) ∧
      (⋃ i, C i) = S ∧ ∀ i j, i ≠ j → Disjoint (C i) (C j) := by
  classical
  let mask (x : V) (a : H) : Bool := decide (x ∈ a.val)
  let cell (σ : H → Bool) : Set V := {x | mask x = σ}
  let active := {σ : H → Bool // ∃ x ∈ S, mask x = σ}
  let := Fintype.ofFinite active
  let e := (Fintype.equivFin active).symm
  have hconv (σ : H → Bool) : Convex ℝ (cell σ) := by
    have hh : cell σ = ⋂ a : H, (if σ a then a.val else a.valᶜ) := by
      ext x
      change (mask x = σ) ↔ _
      rw [funext_iff, Set.mem_iInter]
      apply forall_congr'
      intro a
      cases σ a <;> simp [mask]
    rw [hh]
    apply convex_iInter
    intro a
    split
    · exact (h.1 _ a.property).1
    · exact (h.1 _ a.property).2
  refine ⟨_, fun i => cell (e i).val, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨x,hx,hm⟩ := (e i).property
    refine ⟨⟨x,hm⟩,?_,hconv _⟩
    intro y hy
    apply h.2 x y _ hx
    intro a ha
    have hxy := congrFun (hm.trans (show mask y = _ from hy).symm) ⟨a,ha⟩
    simpa [mask] using hxy
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨y,hy,hm⟩ := (e i).property
      apply h.2 y x _ hy
      intro a ha
      have hxy := congrFun (hm.trans (show mask x = _ from hi).symm) ⟨a,ha⟩
      simpa [mask] using hxy
    · intro hx
      let a : active := ⟨mask x,x,hx,rfl⟩
      exact ⟨e.symm a, by simp [cell,a]⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact hij (e.injective (Subtype.ext ((show mask x = _ from hxi).symm.trans hxj)))

end PolyhedralCover

open PolyhedralCover Set

theorem OMA.solution : type_of% @OMA.S_mo_431094.main := by
  classical
  intro d N hd p r hr
  let V := EuclideanSpace ℝ (Fin d)
  let vertices : Finset V := Finset.univ.image p
  let A := vertices.powerset.filter (fun s : Finset V => AffineIndependent ℝ ((↑) : s → V))
  choose cuts hc using (fun s : A => simplex_cuts s.val (Finset.mem_filter.mp s.property).2)
  let H : Finset (Set V) := Finset.univ.biUnion cuts
  let X : Set V := {x | ∃ I : Finset (Fin N), I.Nonempty ∧
    (∀ i ∈ I, ∀ j ∈ I, dist (p i) (p j) < r) ∧ x ∈ convexHull ℝ (p '' (I : Set (Fin N)))}
  have h : Describes H X := by
    constructor
    · intro a ha
      obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp ha
      exact (hc s).1 _ hs
    · intro x y hxy hx
      obtain ⟨I, hI, hdiam, hmem⟩ := hx
      rw [convexHull_eq_union] at hmem
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨s, hsp, hs, hxin⟩ := hmem
      have hst : s ⊆ vertices := by
        intro v hv
        obtain ⟨i,_,rfl⟩ := hsp hv
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      let a : A := ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hst,hs⟩⟩
      have hy := (hc a).2 x y (fun u hu => hxy _ (Finset.mem_biUnion.mpr
        ⟨a,Finset.mem_univ _,hu⟩)) hxin
      exact ⟨I,hI,hdiam,convexHull_mono hsp hy⟩
  obtain ⟨K,C,hC,hu,hdis⟩ := from_cuts X H h
  refine ⟨K,C,hC,hu,?_⟩
  intro i j hij
  exact (hdis _ _ hij.ne).mono intrinsicInterior_subset intrinsicInterior_subset
