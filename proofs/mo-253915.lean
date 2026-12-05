import OMAStatements.S_mo_253915

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

universe w

section
variable (K : Type w) [Field K]

private abbrev M := Multiplicative (K × K)
private abbrev A := MonoidAlgebra K (M K)
private abbrev B := TrivSqZeroExt K (K × K)
private abbrev T := B K ⊗[K] B K

/- Send a group-like element indexed by m to 1 + m in the square-zero algebra. -/
private def charB : M K →* B K where
  toFun x := 1 + TrivSqZeroExt.inr x.toAdd
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext <;> simp [mul_add, add_mul]

private noncomputable def q : A K →ₐ[K] B K := MonoidAlgebra.lift K (B K) (M K) (charB K)

private theorem q_surj : Function.Surjective (q K) := by
  intro b
  refine ⟨(MonoidAlgebra.of K (M K) (Multiplicative.ofAdd b.snd) : A K) - 1 +
    algebraMap K (A K) b.fst, ?_⟩
  simp [q, charB]
  ext <;> simp

open WithConv

private lemma groupLike {D : Type w} [CommRing D] [Algebra K D]
    (f g : WithConv (A K →ₐ[K] D)) (m : M K) :
    (f * g).ofConv (MonoidAlgebra.of K (M K) m) =
      f.ofConv (MonoidAlgebra.of K (M K) m) * g.ofConv (MonoidAlgebra.of K (M K) m) := by
  simp [AlgHom.convMul_apply, MonoidAlgebra.of]

private lemma groupLikeOne {D : Type w} [CommRing D] [Algebra K D] (m : M K) :
    (1 : WithConv (A K →ₐ[K] D)).ofConv (MonoidAlgebra.of K (M K) m) = 1 := by
  simp [AlgHom.convOne_apply, MonoidAlgebra.of]

private lemma groupLikePow {D : Type w} [CommRing D] [Algebra K D]
    (f : WithConv (A K →ₐ[K] D)) (m : M K) (n : ℕ) :
    (f ^ n).ofConv (MonoidAlgebra.of K (M K) m) = f.ofConv (MonoidAlgebra.of K (M K) m) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, groupLike, ih, pow_succ]

private theorem torsion [CharP K 3] :
    (toConv (AlgHom.id K (A K)) : WithConv (A K →ₐ[K] A K)) ^ (3 : ℕ) = 1 := by
  apply WithConv.ofConv_injective
  apply (MonoidAlgebra.lift K (A K) (M K)).symm.injective
  apply MonoidHom.ext
  intro m
  change ((toConv (AlgHom.id K (A K)) : WithConv (A K →ₐ[K] A K)) ^ (3 : ℕ)).ofConv
      (MonoidAlgebra.of K (M K) m) =
    (1 : WithConv (A K →ₐ[K] A K)).ofConv (MonoidAlgebra.of K (M K) m)
  rw [groupLikePow, groupLikeOne]
  simp only [AlgHom.id_apply, ← map_pow, ← map_one (MonoidAlgebra.of K (M K))]
  congr 1
  change Multiplicative.ofAdd (3 • m.toAdd) = Multiplicative.ofAdd 0
  congr 1
  apply Prod.ext <;> simp [nsmul_eq_mul]
  all_goals simp [show (3 : K) = 0 from CharP.cast_eq_zero K 3]

private def scale (n : ℕ) : B K →ₐ[K] B K :=
  TrivSqZeroExt.map ((n : K) • LinearMap.id)

private theorem stable (n : ℕ) : (scale K n).comp (q K) = (toConv (q K) ^ n).ofConv := by
  apply (MonoidAlgebra.lift K (B K) (M K)).symm.injective
  apply MonoidHom.ext
  intro m
  change scale K n (q K (MonoidAlgebra.of K (M K) m)) =
    (toConv (q K) ^ n).ofConv (MonoidAlgebra.of K (M K) m)
  rw [groupLikePow]
  simp only [q, MonoidAlgebra.lift_of, ← map_pow]
  ext <;> simp [scale, charB, nsmul_eq_mul]

private def u : B K := TrivSqZeroExt.inr (1, 0)
private def v : B K := TrivSqZeroExt.inr (0, 1)

/- Keep the first infinitesimal direction on the left and the second on the right. -/
private noncomputable def px : B K →ₐ[K] T K :=
  Algebra.TensorProduct.includeLeft.comp
    (TrivSqZeroExt.map ((LinearMap.inl K K K).comp (LinearMap.fst K K K)))
private noncomputable def py : B K →ₐ[K] T K :=
  Algebra.TensorProduct.includeRight.comp
    (TrivSqZeroExt.map ((LinearMap.inr K K K).comp (LinearMap.snd K K K)))

/- Coordinate functionals on the two factors send the mixed tensor to 1. -/
private lemma uv_ne : px K (u K) * py K (v K) ≠ 0 := by
  intro h
  let e₁ : B K →ₗ[K] K :=
    (LinearMap.fst K K K).comp (TrivSqZeroExt.sndHom K (K × K))
  let e₂ : B K →ₗ[K] K :=
    (LinearMap.snd K K K).comp (TrivSqZeroExt.sndHom K (K × K))
  have hh := congrArg (fun b : T K => Algebra.TensorProduct.lid K K
    (TensorProduct.map e₁ e₂ b)) h
  have hx : px K (u K) = u K ⊗ₜ[K] (1 : B K) := by simp [px, u]
  have hy : py K (v K) = (1 : B K) ⊗ₜ[K] v K := by simp [py, v]
  rw [hx, hy] at hh
  simp [e₁, e₂, u, v] at hh

private noncomputable def convolution {D : Type w} [CommRing D] [Algebra K D]
    (f g : A K →ₐ[K] D) : A K →ₐ[K] D :=
  (toConv f * toConv g).ofConv

set_option maxHeartbeats 400000 in
private theorem nonclosed_under_group_law :
    ¬ ∃ h : B K →ₐ[K] T K,
      h.comp (q K) = convolution K (D := T K) ((px K).comp (q K)) ((py K).comp (q K)) := by
  rintro ⟨h, hh⟩
  let x := MonoidAlgebra.of K (M K) (Multiplicative.ofAdd (1, 0))
  let y := MonoidAlgebra.of K (M K) (Multiplicative.ofAdd (0, 1))
  let xy := (x - 1) * (y - 1)
  let f := convolution K (D := T K) ((px K).comp (q K)) ((py K).comp (q K))
  have h_zero : q K xy = 0 := by
    simp [xy, x, y, q, charB]
  have zeroB : (TrivSqZeroExt.inr ((0, 0) : K × K) : B K) = 0 := rfl
  have h_one : f (1 : A K) = 1 := f.map_one
  have h_x : f x = 1 + px K (u K) := by
    dsimp only [f, x, convolution]
    rw [groupLike K (D := T K)]
    simp [q, charB, u, px, py, zeroB, TensorProduct.add_tmul, Algebra.TensorProduct.one_def]
    simp only [← Algebra.TensorProduct.one_def]
    exact mul_one (1 + u K ⊗ₜ[K] (1 : B K) : T K)
  have h_y : f y = 1 + py K (v K) := by
    dsimp only [f, y, convolution]
    rw [groupLike K (D := T K)]
    simp [q, charB, v, px, py, zeroB, TensorProduct.tmul_add, Algebra.TensorProduct.one_def]
    simp only [← Algebra.TensorProduct.one_def]
    exact one_mul (1 + (1 : B K) ⊗ₜ[K] v K : T K)
  have hf : f xy = px K (u K) * py K (v K) := by
    simp only [xy, map_mul, map_sub]
    simp [h_x, h_y, h_one]
  have hc := congrArg (fun g : A K →ₐ[K] T K => g xy) hh
  change h (q K xy) = f xy at hc
  rw [h_zero, map_zero, hf] at hc
  exact uv_ne K hc.symm

private noncomputable abbrev base := Spec (CommRingCat.of K)

private noncomputable abbrev specOver (C : Type w) [CommRing C] [Algebra K C] :
    Over (base K) :=
  (Spec (CommRingCat.of C)).asOver (base K)

private noncomputable def sp {C D : Type w} [CommRing C] [CommRing D]
    [Algebra K C] [Algebra K D] (g : C →ₐ[K] D) : specOver K D ⟶ specOver K C :=
  (Spec.map (CommRingCat.ofHom g.toRingHom)).asOver (base K)

private theorem sp_comp {C D V : Type w} [CommRing C] [CommRing D] [CommRing V]
    [Algebra K C] [Algebra K D] [Algebra K V] (g : C →ₐ[K] D) (h : D →ₐ[K] V) :
    sp K (h.comp g) = sp K h ≫ sp K g := by
  ext1
  change Spec.map (CommRingCat.ofHom (h.comp g).toRingHom) =
    Spec.map (CommRingCat.ofHom h.toRingHom) ≫ Spec.map (CommRingCat.ofHom g.toRingHom)
  rw [← Spec.map_comp]
  rfl

private lemma sp_mul {D : Type w} [CommRing D] [Algebra K D] (f g : A K →ₐ[K] D) :
    sp K (convolution K f g) = sp K f * sp K g :=
  (Spec.mapMulEquiv (R := K) (S := A K) (T := D)).map_mul _ _

private lemma sp_pow {D : Type w} [CommRing D] [Algebra K D] (f : A K →ₐ[K] D) (n : ℕ) :
    sp K ((toConv f ^ n).ofConv) = sp K f ^ n :=
  map_pow (Spec.mapMulEquiv (R := K) (S := A K) (T := D)) _ _

private lemma sp_inj {C D : Type w} [CommRing C] [CommRing D] [Algebra K C] [Algebra K D]
    {f g : C →ₐ[K] D} (h : sp K f = sp K g) : f = g := by
  apply AlgHom.coe_ringHom_injective
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective (congrArg Over.Hom.left h))

private lemma sp_surj {C D : Type w} [CommRing C] [CommRing D] [Algebra K C] [Algebra K D]
    (g : specOver K D ⟶ specOver K C) : ∃ f : C →ₐ[K] D, sp K f = g := by
  let R := CommRingCat.of K
  let X := Opposite.op (CommAlgCat.of K D)
  let Y := Opposite.op (CommAlgCat.of K C)
  let F := algSpec R
  let g' : F.obj X ⟶ F.obj Y := g
  let f' := (algSpec.fullyFaithful (R := R)).preimage g'
  exact ⟨f'.unop.hom, (algSpec.fullyFaithful (R := R)).map_preimage g'⟩

local instance [Finite K] : Module.Finite K (B K) :=
  haveI : Finite (B K) := inferInstanceAs (Finite (K × (K × K)))
  Module.Finite.of_finite (R := K) (M := B K)

private theorem rankB [Finite K] (s : base K) : (specOver K (B K)).hom.finrank s = 3 := by
  change (Spec.map (CommRingCat.ofHom (algebraMap K (B K)))).finrank s = 3
  have hspec := Scheme.Hom.finrank_SpecMap_algebraMap K (B K) (show PrimeSpectrum K from s)
  rw [hspec, Module.rankAtStalk_eq_finrank_of_free]
  change Module.finrank K (K × (K × K)) = 3
  simp [Module.finrank_prod]

set_option maxHeartbeats 400000 in
private theorem disproofOver [Finite K] [CharP K 3] :
    ¬ (type_of% @OMA.S_mo_253915.main.{w}) := by
  intro h
  have : IsClosedImmersion (sp K (q K)).left :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (q K).toRingHom) (q_surj K)
  have h3 : (𝟙 (specOver K (A K))) ^ (3 : ℕ) = 1 := by
    have hh := congrArg (Spec.mapMulEquiv (R := K) (S := A K) (T := A K)) (torsion K)
    rw [map_pow, map_one] at hh
    convert hh using 2
    ext1
    exact (Spec.map_id _).symm
  have hs (m : Fin 3) : ∃ j : specOver K (B K) ⟶ specOver K (B K),
      j ≫ sp K (q K) = sp K (q K) ^ m.val := by
    refine ⟨sp K (scale K m.val), ?_⟩
    rw [← sp_comp, stable, sp_pow]
  have : IsFinite (specOver K (A K)).hom := by
    change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K (A K))))
    rw [IsFinite.SpecMap_iff]
    change (algebraMap K (A K)).Finite
    rw [RingHom.finite_algebraMap]
    infer_instance
  have : Flat (specOver K (A K)).hom := by
    change Flat (Spec.map (CommRingCat.ofHom (algebraMap K (A K))))
    rw [Flat.SpecMap_iff]
    change (algebraMap K (A K)).Flat
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  have : Flat (specOver K (B K)).hom := by
    change Flat (Spec.map (CommRingCat.ofHom (algebraMap K (B K))))
    rw [Flat.SpecMap_iff]
    change (algebraMap K (B K)).Flat
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  have hin : IsNoetherian (base K) := inferInstanceAs (IsNoetherian (Spec (CommRingCat.of K)))
  let hg' : CommGrpObj (specOver K (A K)) :=
    inferInstanceAs (CommGrpObj ((Spec (CommRingCat.of (A K))).asOver (base K)))
  obtain ⟨g, hg⟩ := @h 3 (by decide) (base K) hin (specOver K (A K)) hg'
    (by assumption) (by assumption) (specOver K (B K)) (by assumption)
    (sp K (q K)) (by assumption) (rankB K) h3 hs
  let hX : CommGrpObj (specOver K (B K)) := g
  have : IsMonHom (sp K (q K)) := hg
  let left : specOver K (T K) ⟶ specOver K (B K) := sp K (px K)
  let right : specOver K (T K) ⟶ specOver K (B K) := sp K (py K)
  obtain ⟨f, hf⟩ := sp_surj K (left * right)
  apply nonclosed_under_group_law K
  refine ⟨f, sp_inj K (C := A K) (D := T K) ?_⟩
  rw [sp_comp K, hf, MonObj.mul_comp, sp_mul K, sp_comp K, sp_comp K]

end

/- Lift the three-element field to the universe of the quantified schemes. -/
private theorem disproofAt : ¬ (type_of% @OMA.S_mo_253915.main.{w}) :=
  disproofOver (ULift.{w} (ZMod 3))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253915.main) := disproofAt
