import OMAStatements.S_mo_160194
/-!
Source: https://mathoverflow.net/questions/160194
Credit: @Aryan-Poonacha
I read the unaccepted answer by physicalmaths (2014-03-21) and Michał
Oszmaniec's comments on it. The answer discusses a different tensor-product
question. Here a countable discrete group acts irreducibly on both the
standard plane and its symmetric square, but has countable projective orbits.
-/
open Set Function TensorProduct
open scoped TensorProduct Manifold ContDiff ComplexConjugate
namespace OMA.Cyclic
noncomputable section
open S_mo_160194
private abbrev G := FreeGroup Bool
private abbrev H := EuclideanSpace ℂ (Fin 2)
private abbrev K := H ⊗[ℂ] H
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]

private lemma cycEq (ρ : Representation ℂ G X) (x : X) :
    cyclicSpace ρ x = Submodule.span ℂ (range (fun g => ρ g x)) :=
  (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq

private lemma own (ρ : Representation ℂ G X) (x : X) : x ∈ cyclicSpace ρ x := by
  rw [cycEq]
  exact Submodule.subset_span ⟨1,by simp⟩

private lemma stable (ρ : Representation ℂ G X) (x : X) (g : G) {y : X} (hy : y ∈ cyclicSpace ρ x) :
    ρ g y ∈ cyclicSpace ρ x := by
  rw [cycEq] at hy ⊢
  let T := Submodule.span ℂ (range (fun h => ρ h x))
  apply (show T ≤ T.comap (ρ g) from ?_) hy
  apply Submodule.span_le.mpr
  rintro _ ⟨h,rfl⟩
  exact Submodule.subset_span ⟨g*h,by simp [Module.End.mul_apply]⟩

private lemma smaller (ρ : Representation ℂ G X) {x y : X} (hy : y ∈ cyclicSpace ρ x) :
    cyclicSpace ρ y ≤ cyclicSpace ρ x := by
  rw [cycEq ρ y]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact stable ρ x g hy

-- Applying D minus one eigenvalue eliminates an unwanted summand.
omit [FiniteDimensional ℂ X] in
private lemma isolate {ι : Type} [Fintype ι] (T : Submodule ℂ X) (D : X →ₗ[ℂ] X)
    (hT : ∀ x ∈ T, D x ∈ T) (b : ι → X) (d : ι → ℂ) (hd : Injective d)
    (hD : ∀ i, D (b i) = d i • b i) (c : ι → ℂ) (hc : ∑ i, c i • b i ∈ T)
    (i : ι) (hi : c i ≠ 0) : b i ∈ T := by
  classical
  have aux (s : Finset ι) (hs : i ∉ s) (a : ℂ) (ha : a ≠ 0) (v : ι → ℂ)
      (h : a • b i + ∑ j ∈ s, v j • b j ∈ T) : b i ∈ T := by
    induction s using Finset.induction_on generalizing a v with
    | empty =>
      simp only [Finset.sum_empty,add_zero] at h
      simpa [smul_smul,ha] using T.smul_mem a⁻¹ h
    | @insert j s hj ih =>
      have hij : i ≠ j := fun hij => hs (hij ▸ Finset.mem_insert_self j s)
      let L := D - d j • (LinearMap.id : X →ₗ[ℂ] X)
      have hL (k : ι) : L (b k) = (d k - d j) • b k := by simp [L,hD,sub_smul]
      have hm := T.sub_mem (hT _ h) (T.smul_mem (d j) h)
      change L (a • b i + ∑ k ∈ insert j s, v k • b k) ∈ T at hm
      apply ih (fun h => hs (Finset.mem_insert_of_mem h)) (a * (d i-d j))
        (mul_ne_zero ha (sub_ne_zero.mpr (hd.ne hij))) (fun k => v k * (d k-d j))
      simpa only [Finset.sum_insert hj,map_add,map_sum,map_smul,hL,sub_self,
        smul_smul,mul_zero,zero_smul,smul_zero,zero_add] using hm
  apply aux (Finset.univ.erase i) (Finset.notMem_erase _ _) (c i) hi c
  rwa [Finset.add_sum_erase _ (fun j => c j • b j) (Finset.mem_univ i)]

private lemma reach {ι : Type} [Fintype ι] (ρ : Representation ℂ G X) (b : ι → X)
    (d : ι → ℂ) (hd : Injective d) (D M : G)
    (hD : ∀ i, ρ D (b i) = d i • b i)
    (coeff : ι → ι → ℂ) (hn : ∀ i j, coeff i j ≠ 0)
    (hM : ∀ i, ρ M (b i) = ∑ j, coeff i j • b j)
    {x : X} (hx : x ∈ Submodule.span ℂ (range b)) (hne : x ≠ 0) :
    Submodule.span ℂ (range b) ≤ cyclicSpace ρ x := by
  classical
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! hu
    exact hne (by simpa [hu] using hc.symm)
  let T := cyclicSpace ρ x
  have hstable : ∀ y ∈ T, ρ D y ∈ T := fun _ hy => stable ρ x D hy
  have hb := isolate T _ hstable b d hd hD c (hc ▸ own ρ x) i hi
  have hmb := stable ρ x M hb
  rw [hM] at hmb
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact isolate T _ hstable b d hd hD (coeff i) hmb j (hn i j)

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private def diag : Mat := !![1,0; 0,Complex.I]
private def rot : Mat := !![3/5,-4/5; 4/5,3/5]
private def mat (s : Bool) : Mat := if s then rot else diag
private noncomputable def act (s : Bool) : H →ₗ[ℂ] H := (mat s).toEuclideanLin

private lemma entry (s : Bool) (x : H) (i : Fin 2) :
    act s x i = mat s i 0 * x 0 + mat s i 1 * x 1 := by
  change ∑ j : Fin 2, _ * _ = _
  exact Fin.sum_univ_two _

private lemma innerAct (s : Bool) (x y : H) :
    inner ℂ (act s x) (act s y) = inner ℂ x y := by
  simp only [PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply,entry]
  cases s <;> norm_num [mat,diag,rot,map_div₀,map_ofNat,Complex.conj_I] <;>
    ring_nf <;> norm_num [Complex.I_sq]

private noncomputable def gen (s : Bool) : H ≃ₗᵢ[ℂ] H :=
  ((act s).isometryOfInner (innerAct s)).toLinearIsometryEquiv rfl
private noncomputable def unitary : G →* (H ≃ₗᵢ[ℂ] H) := FreeGroup.lift gen
private noncomputable def rho : Representation ℂ G H where
  toFun g := (unitary g).toLinearEquiv.toLinearMap
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp [Module.End.mul_apply]

private lemma genVal (s : Bool) (x : H) : rho (FreeGroup.of s) x = act s x := by
  change (FreeGroup.lift gen (FreeGroup.of s)) x = _
  rw [FreeGroup.lift_apply_of]
  rfl

private noncomputable abbrev tau := rho.tprod rho
private noncomputable def b (i : Fin 2) : H := EuclideanSpace.single i 1
private def weight : Fin 2 → ℂ := ![1,Complex.I]
private def mc (i j : Fin 2) : ℂ := rot j i
private lemma diagonalBasis (i : Fin 2) : rho (FreeGroup.of false) (b i) = weight i • b i := by
  rw [genVal]
  ext j
  fin_cases i <;> fin_cases j <;> norm_num [entry,mat,diag,weight,b,PiLp.single_apply,PiLp.smul_apply]
private lemma rotateBasis (i : Fin 2) :
    rho (FreeGroup.of true) (b i) = ∑ j, mc i j • b j := by
  rw [genVal,Fin.sum_univ_two]
  ext j
  fin_cases i <;> fin_cases j <;> norm_num [entry,mat,rot,mc,b,PiLp.single_apply,PiLp.smul_apply]
private lemma weightsInj : Injective weight := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [weight,Complex.ext_iff]
private lemma mcn (i j : Fin 2) : mc i j ≠ 0 := by fin_cases i <;> fin_cases j <;> norm_num [mc,rot]

private lemma expand (x : H) : x = x 0 • b 0 + x 1 • b 1 := by
  ext j
  fin_cases j <;> simp [b,PiLp.single_apply,PiLp.smul_apply]
private lemma allPlane (x : H) (hx : x ≠ 0) : cyclicSpace rho x = ⊤ := by
  have hb (y : H) : y ∈ Submodule.span ℂ (range b) :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨fun i => y i,by rw [Fin.sum_univ_two,← expand]⟩
  exact top_unique (fun y _ => reach rho b weight weightsInj _ _ diagonalBasis mc mcn rotateBasis (hb x) hx (hb y))

private lemma tauTensor (g : G) (x y : H) : tau g (x ⊗ₜ[ℂ] y) = (rho g x) ⊗ₜ[ℂ] (rho g y) :=
  TensorProduct.map_tmul ..

-- The symmetric square has three distinct weights for the diagonal generator.
private noncomputable def sb : Fin 3 → K :=
  ![b 0 ⊗ₜ[ℂ] b 0, b 0 ⊗ₜ[ℂ] b 1 + b 1 ⊗ₜ[ℂ] b 0, b 1 ⊗ₜ[ℂ] b 1]
private def dw : Fin 3 → ℂ := ![1,Complex.I,-1]
private def smc : Fin 3 → Fin 3 → ℂ := !![9/25,12/25,16/25; -24/25,-7/25,24/25; 16/25,-12/25,9/25]

private lemma squareEigen (i : Fin 3) : tau (FreeGroup.of false) (sb i) = dw i • sb i := by
  fin_cases i <;> simp [sb,dw,map_add,diagonalBasis,weight,
    ← TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_add,smul_smul,Complex.I_mul_I]

private lemma squareRotate (i : Fin 3) :
    tau (FreeGroup.of true) (sb i) = ∑ j, smc i j • sb j := by
  fin_cases i <;>
    simp [sb,smc,Fin.sum_univ_three,map_add,rotateBasis,Fin.sum_univ_two,
      TensorProduct.add_tmul,TensorProduct.tmul_add,← TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul,
      mc,rot,smul_add] <;> module

private lemma swInj : Injective dw := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [dw,Complex.ext_iff]

private lemma snz (i j : Fin 3) : smc i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [smc]

private lemma inSquare (x : H) : x ⊗ₜ[ℂ] x ∈ Submodule.span ℂ (range sb) := by
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
  refine ⟨![x 0*x 0,x 0*x 1,x 1*x 1],?_⟩
  conv_rhs => rw [expand x]
  simp [Fin.sum_univ_three,sb,TensorProduct.tmul_add,TensorProduct.add_tmul,
    ← TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul,smul_add]
  module

private lemma irredSquare (x : H) (hx : x ≠ 0) : cyclicIrreducible tau (x ⊗ₜ[ℂ] x) := by
  constructor
  · intro h
    have hn := congrArg norm h
    simpa [hx] using hn
  · intro y hy hne
    have hle : cyclicSpace tau (x ⊗ₜ[ℂ] x) ≤ Submodule.span ℂ (range sb) := by
      rw [cycEq]
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      change tau g (x ⊗ₜ[ℂ] x) ∈ _
      rw [tauTensor g x x]
      exact inSquare _
    exact le_antisymm (smaller tau hy) (hle.trans (reach tau sb dw swInj _ _ squareEigen smc snz
      squareRotate (hle hy) hne))

private instance cg : Countable G := by unfold G FreeGroup; infer_instance
private instance tg : TopologicalSpace G := ⊥
private instance dg : DiscreteTopology G := ⟨rfl⟩
private abbrev Z := Fin 0 → ℝ
private instance cG : ChartedSpace Z G := ChartedSpace.ofDiscreteTopology
private instance mG : IsManifold 𝓘(ℝ,Z) ∞ G := IsManifold.of_discreteTopology _
private instance lG : LieGroup 𝓘(ℝ,Z) ∞ G where
  contMDiff_mul := contMDiff_of_discreteTopology
  contMDiff_inv := contMDiff_of_discreteTopology

end
end OMA.Cyclic

open OMA.Cyclic OMA.S_mo_160194 in
theorem OMA.solution : type_of% @OMA.S_mo_160194.main := by
  classical
  intro Hclaim
  have hspan : (Submodule.span ℂ (range (fun p : H × H => p.1 ⊗ₜ[ℂ] p.2))).topologicalClosure = ⊤ := by
    have h : range (fun p : H × H => p.1 ⊗ₜ[ℂ] p.2) = {t : K | ∃ m n : H, m ⊗ₜ[ℂ] n = t} := by
      ext z
      exact ⟨fun ⟨p,h⟩ => ⟨p.1,p.2,h⟩,fun ⟨m,n,h⟩ => ⟨(m,n),h⟩⟩
    rw [h,TensorProduct.span_tmul_eq_top]
    exact top_unique (Submodule.le_topologicalClosure _)
  have hu := Hclaim Z G H K rho tau (TensorProduct.mk ℂ H H) (fun g x => (unitary g).norm_map x)
    (fun _ => continuous_of_discreteTopology) allPlane (fun _ _ _ _ => TensorProduct.inner_tmul ..)
    hspan (fun g w => (TensorProduct.mapIsometry (unitary g).toLinearIsometry
      (unitary g).toLinearIsometry).norm_map w) tauTensor
  haveI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  -- All affine slopes would occur in a single countable projective orbit.
  let slope (g : G) : ℂ := (rho g (b 0)) 1 / (rho g (b 0)) 0
  apply not_surjective_countable_uncountable slope
  intro t
  let y : H := WithLp.toLp 2 ![1,t]
  have hy : y ≠ 0 := by
    intro h
    have hh := congrArg (fun z : H => z 0) h
    change (1 : ℂ) = 0 at hh
    exact one_ne_zero hh
  have hb : b 0 ≠ 0 := by
    intro h
    have hh := congrArg (fun z : H => z 0) h
    simpa [b,PiLp.single_apply] using hh
  obtain ⟨g,c,hc,he⟩ := hu (b 0) y (irredSquare _ hb) (irredSquare _ hy)
  refine ⟨g,?_⟩
  dsimp only [slope]
  rw [he]
  change (c*t)/(c*1) = t
  field_simp
