import OMAReductions.R_Erdos101_erdos_101_R7
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
-- uses note #217837
-- uses note #217839
-- uses note #217841
-- uses note #217842

/-! Affine normalization for the four-pencil reduction.
The counting and incidence arguments are from the merged proof. Translating one endpoint
to zero and reflecting its chord onto the vertical axis gives the normalization. -/

namespace Erdos101.FourPencils

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset
open OMA.R_Erdos101_erdos_101_R7

private theorem dense_line {S : Finset ℝ²} {δ : ℝ} (pos : 0<δ) (hn : 0<S.card)
    (density : δ*(S.card:ℝ)^2 ≤ ((linesWithPointsFor 4 (S:Set ℝ²)).ncard:ℝ)) :
    ∃ L ∈ linesWithPointsFor 4 (S:Set ℝ²),
      ∀ p ∈ S, p∈L →
        (δ/2)*(S.card:ℝ) ≤
          (((four_lines_finite S).toFinset.filter (fun A => p∈A)).card:ℝ) := by
  let F := (four_lines_finite S).toFinset
  let d (p : ℝ²) := (F.filter (fun L => p∈L)).card
  let v := (δ/2)*(S.card:ℝ)
  let B := S.filter (fun p => (d p:ℝ)<v)
  change ∃ L ∈ linesWithPointsFor 4 (S:Set ℝ²), ∀ p∈S, p∈L → v ≤ (d p:ℝ)
  by_contra! no
  have cover : F ⊆ B.biUnion (fun p => F.filter (fun A => p∈A)) := by
    intro L hL
    obtain ⟨p,hp,hi,hd⟩ := no L ((four_lines_finite S).mem_toFinset.mp hL)
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hd⟩,
      Finset.mem_filter.mpr ⟨hL,hi⟩⟩
  have hc : F.card ≤ ∑ p∈B, d p :=
    (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have hcr : (F.card:ℝ) ≤ ∑ p∈B, (d p:ℝ) := by exact_mod_cast hc
  have hb : (B.card:ℝ) ≤ (S.card:ℝ) := by
    exact_mod_cast Finset.card_filter_le S (fun p => (d p:ℝ)<v)
  have sums : (∑ p∈B, (d p:ℝ)) ≤ (B.card:ℝ)*v := by
    calc
      _ ≤ ∑ _p∈B, v := Finset.sum_le_sum fun p hp => ((Finset.mem_filter.mp hp).2).le
      _ = _ := by simp
  have hd : δ*(S.card:ℝ)^2 ≤ (F.card:ℝ) := by
    exact_mod_cast (Set.ncard_eq_toFinset_card _ (four_lines_finite S)) ▸ density
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have he := mul_le_mul_of_nonneg_right hb hv
  have hh : 0 < δ*(S.card:ℝ)^2 := by positivity
  dsimp [v] at he sums
  nlinarith only [hcr, sums, he, hd, hh]

private theorem affine_collinear (e : ℝ² ≃ᵃ[ℝ] ℝ²) {A : Set ℝ²} (col : Collinear ℝ A) :
    Collinear ℝ (e '' A) := by
  obtain ⟨p,v,h⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k:=ℝ) A).mp col
  refine (collinear_iff_exists_forall_eq_smul_vadd (k:=ℝ) _).mpr ⟨e p,e.linear v,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨t,ht⟩ := h q hq
  refine ⟨t,?_⟩
  rw [ht,AffineEquiv.map_vadd,map_smul]

private theorem affine_no_five (e : ℝ² ≃ᵃ[ℝ] ℝ²) {S : Finset ℝ²}
    (nc : NonCollinearFor 5 (S:Set ℝ²)) :
    NonCollinearFor 5 (S.image e : Set ℝ²) := by
  intro A hA hf hcard hc
  apply nc (e.symm '' A) ?_ (hf.image _) ?_ (affine_collinear e.symm hc)
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (hA hq)
    simpa
  · rw [Set.ncard_image_of_injective _ e.symm.injective,hcard]

private theorem map_line (e : ℝ² ≃ᵃ[ℝ] ℝ²) (a b : ℝ²) :
    (line[ℝ,a,b]).map e.toAffineMap = line[ℝ,e a,e b] := by
  rw [AffineSubspace.map_span]
  simp only [AffineEquiv.coe_toAffineMap,Set.image_insert_eq,Set.image_singleton]

private theorem affine_four (e : ℝ² ≃ᵃ[ℝ] ℝ²) {S : Finset ℝ²}
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S:Set ℝ²)) :
    L.map e.toAffineMap ∈ linesWithPointsFor 4 (S.image e : Set ℝ²) := by
  obtain ⟨⟨p,hp,q,hq,neq,he⟩,hc⟩ := hL
  refine ⟨⟨e p,Finset.mem_image_of_mem _ hp,e q,Finset.mem_image_of_mem _ hq,e.injective.ne neq,?_⟩,?_⟩
  · rw [← he,map_line]
  · rw [AffineSubspace.coe_map,Finset.coe_image]
    change (e '' (L:Set ℝ²) ∩ e '' (S:Set ℝ²)).ncard=4
    rw [← Set.image_inter e.injective,Set.ncard_image_of_injective _ e.injective]
    exact hc

private theorem map_injective (e : ℝ² ≃ᵃ[ℝ] ℝ²) :
    Function.Injective (fun L : AffineSubspace ℝ ℝ² => L.map e.toAffineMap) := by
  intro L M eq
  change L.map e.toAffineMap = M.map e.toAffineMap at eq
  apply AffineSubspace.ext
  intro p
  rw [← AffineSubspace.mem_map_iff_mem_of_injective (f:=e.toAffineMap) e.injective
    (s:=L),← AffineSubspace.mem_map_iff_mem_of_injective (f:=e.toAffineMap) e.injective
    (s:=M),eq]

/-- Translate the first endpoint to zero. A reflection sends the chord vector to a
vertical vector of the same norm. -/
private theorem normalize_chord (a b : ℝ²) :
    ∃ e : ℝ² ≃ᵃ[ℝ] ℝ², e a 0 = 0 ∧ e b 0 = 0 := by
  let v := b - a
  let w : ℝ² := EuclideanSpace.single (1 : Fin 2) ‖v‖
  let R := (Submodule.span ℝ {v - w}).orthogonal.reflection
  have hw : ‖v‖ = ‖w‖ := by simp [w]
  have hr : R v = w := Submodule.reflection_sub hw
  refine ⟨(AffineEquiv.constVAdd ℝ ℝ² (-a)).trans R.toLinearEquiv.toAffineEquiv, ?_, ?_⟩
  · change R (-a + a) 0 = 0
    simp
  · change R (-a + b) 0 = 0
    have eq : -a + b = v := (add_comm _ _).trans (sub_eq_add_neg b a).symm
    rw [eq, hr]
    exact single_one_apply_zero _

private theorem affine_four_count (e : ℝ² ≃ᵃ[ℝ] ℝ²) (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S:Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 (S.image e : Set ℝ²)).ncard := by
  let f := fun L : AffineSubspace ℝ ℝ² => L.map e.toAffineMap
  rw [← Set.ncard_image_of_injective _ (map_injective e)]
  apply Set.ncard_le_ncard _ (four_lines_finite (S.image e))
  rintro _ ⟨L,hL,rfl⟩
  exact affine_four e hL

/-- The affine normalization hypothesis of the projective four-pencil reduction. -/
theorem affine_normalization : OMA.R_Erdos101_erdos_101_R7.H1 := by
  intro δ hp
  obtain ⟨K,hK⟩ := exists_nat_gt (4/δ)
  refine ⟨δ/4,by positivity,max 1 K,?_⟩
  intro S hlarge nc density
  have hk : K≤S.card := (le_max_right _ _).trans hlarge
  have hn : 0<S.card := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hlarge)
  have scale : 1≤δ/4*(S.card:ℝ) := by
    have h := hK.trans_le (by exact_mod_cast hk : (K:ℝ)≤(S.card:ℝ))
    have h' := (div_lt_iff₀ hp).mp h
    nlinarith
  obtain ⟨L,hL,degrees⟩ := dense_line hp hn density
  let T := S.filter (fun p => p∈L)
  have tCard : T.card=4 := four_points hL
  let f : Fin 4 ≃ {p // p ∈ T} := (Fintype.equivFinOfCardEq (by simpa using tCard)).symm
  let a (k : Fin 4) : ℝ² := (f k).val
  have aInj : Function.Injective a := Subtype.val_injective.comp f.injective
  have aS (k : Fin 4) : a k∈S := (Finset.mem_filter.mp (f k).property).1
  have aL (k : Fin 4) : a k∈L := (Finset.mem_filter.mp (f k).property).2
  have hne : a 0≠a 1 := aInj.ne (by decide)
  obtain ⟨e,e0,e1⟩ := normalize_chord (a 0) (a 1)
  let m (k : Fin 4) := (e (a k)) 1
  have Ax0 (k : Fin 4) (h : e (a k) 0=0) :
      e (a k) = EuclideanSpace.single 1 (m k) :=
    r2_ext (h.trans (single_one_apply_zero _).symm) (single_one_apply_one _).symm
  have m01 : m 0≠m 1 := by
    intro eq
    exact hne (e.injective (r2_ext (e0.trans e1.symm) eq))
  have chord : L.map e.toAffineMap =
      line[ℝ,EuclideanSpace.single 1 (m 0),EuclideanSpace.single 1 (m 1)] := by
    have base := line_through hL (aL 0) (aL 1) hne
    rw [← base,map_line,Ax0 0 e0,Ax0 1 e1]
  have zero_iff (p : ℝ²) : p∈L ↔ e p 0=0 := by
    rw [← AffineSubspace.mem_map_iff_mem_of_injective (f:=e.toAffineMap) e.injective,chord]
    exact x_zero_line_eq m01 (e p)
  have images (k : Fin 4) : e (a k) = EuclideanSpace.single 1 (m k) :=
    Ax0 k ((zero_iff (a k)).mp (aL k))
  have minj : Function.Injective m := by
    intro i j h
    apply aInj
    apply e.injective
    rw [images,images,h]
  have size : (S.image e).card = S.card := Finset.card_image_of_injective S e.injective
  refine ⟨e,m,minj,affine_no_five e nc,?_,?_,?_,?_⟩
  · intro i
    rw [← images]
    exact Finset.mem_image_of_mem _ (aS i)
  · intro p hp hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    have hj : q∈T := Finset.mem_filter.mpr ⟨hq,(zero_iff q).mpr hz⟩
    obtain ⟨i,hi⟩ := f.surjective ⟨q,hj⟩
    exact ⟨i,(congrArg (fun t : {p // p∈T} => e t.val) hi).symm.trans (images i)⟩
  · intro i
    let F := (four_lines_finite S).toFinset
    let P := F.filter (fun A => a i∈A)
    have hmem : L∈P :=
      Finset.mem_filter.mpr ⟨(four_lines_finite S).mem_toFinset.mpr hL,aL i⟩
    let A := (P.erase L).image (fun B => B.map e.toAffineMap)
    refine ⟨A,?_,?_⟩
    · have h := degrees (a i) (aS i) (aL i)
      change δ/2*(S.card:ℝ)≤(P.card:ℝ) at h
      change δ/4*((S.image e).card:ℝ)≤(A.card:ℝ)
      rw [size]
      have ac : A.card=(P.erase L).card := Finset.card_image_of_injective _ (map_injective e)
      have er : (A.card:ℝ)+1=(P.card:ℝ) := by
        exact_mod_cast (show A.card+1=P.card by rw [ac]; exact Finset.card_erase_add_one hmem)
      nlinarith only [h, er, scale]
    · intro B hB
      obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨hCne,hCP⟩ := Finset.mem_erase.mp hC
      obtain ⟨hCF,haC⟩ := Finset.mem_filter.mp hCP
      refine ⟨?_,affine_four e ((four_lines_finite S).mem_toFinset.mp hCF),?_⟩
      · rw [← images]
        exact AffineSubspace.mem_map_of_mem e.toAffineMap haC
      · rw [← chord]
        exact (map_injective e).ne hCne
  · rw [size]
    have le := affine_four_count e S
    have ler : ((linesWithPointsFor 4 (S:Set ℝ²)).ncard:ℝ) ≤
        ((linesWithPointsFor 4 (S.image e : Set ℝ²)).ncard:ℝ) := by exact_mod_cast le
    have hh : 0 ≤ δ *(S.card:ℝ)^2 := mul_nonneg hp.le (sq_nonneg _)
    nlinarith only [ler,density,hh]

end Erdos101.FourPencils

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7.H1 :=
  Erdos101.FourPencils.affine_normalization
