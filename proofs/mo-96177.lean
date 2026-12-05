import OMAStatements.S_mo_96177

open OMA.S_mo_96177
open TrivSqZeroExt

private lemma localLift (k : Type) [Field k] : LocalLift.{0,0} k := by
  intro B _ _ π ι hπ hι hker hmul
  have hz (a : Overlap k) : π (ι a) = 0 := (hker _).2 ⟨a,rfl⟩
  have hnil : IsNilpotent (RingHom.ker π.toRingHom) := by
    refine ⟨2, le_antisymm ?_ bot_le⟩
    rw [pow_two]
    apply Ideal.mul_le.mpr
    intro b hb c hc
    obtain ⟨a,rfl⟩ := (hker c).1 hc
    change b * ι a = 0
    rw [hmul, show π b = 0 from hb, zero_mul, map_zero]
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k (Overlap k)) π hπ hnil
  have hs (a : Overlap k) : π (s a) = a :=
    Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ _
  let F : DualNumber (Overlap k) →ₐ[k] B := TrivSqZeroExt.lift s ι
    (by intro x y; simp [hmul, hz])
    (by intro r x; change ι (r*x) = s r * ι x; rw [hmul, hs])
    (by intro r x; change ι (x*r) = ι x * s r; rw [mul_comm (ι x), hmul, hs, mul_comm])
  have hF (x : DualNumber (Overlap k)) : F x = s x.fst + ι x.snd := rfl
  have hp (x : DualNumber (Overlap k)) : π (F x) = x.fst := by rw [hF, map_add, hs, hz, add_zero]
  have bij : Function.Bijective F := by
    constructor
    · intro x y h
      have hx : x.fst = y.fst := (hp x).symm.trans ((congrArg π h).trans (hp y))
      apply TrivSqZeroExt.ext hx
      rw [hF, hF, hx] at h
      exact hι (add_left_cancel h)
    · intro b
      have hb : π (b-s (π b)) = 0 := by simp [hs]
      obtain ⟨a, ha⟩ := (hker _).1 hb
      refine ⟨(π b, a), ?_⟩
      change s (π b) + ι a = b
      rw [ha]
      abel
  let e := AlgEquiv.ofBijective F bij
  have hu : IsUnit (ratio k) := IsLocalization.Away.algebraMap_isUnit _
  refine ⟨e, hp, ?_, ?_, hp _⟩
  · intro a
    change s 0 + ι a = ι a
    rw [map_zero, zero_add]
  · exact (hu.map (TrivSqZeroExt.inlHom (Overlap k) (Overlap k))).map e.toRingHom

private lemma pairMul {R : Type*} [CommRing R] (a b c d : R) :
    multiplyLifts ((a,b) : DualNumber R) (c,d) = (a*c, a*d+b*c) := rfl

private lemma productValue (k : Type) [Field k] :
    liftingProduct k = (1, mon (-1) (-1)) := by
  unfold liftingProduct chartOne chartTwo TrivSqZeroExt.inl
  rw [pairMul, pairMul]
  apply Prod.ext
  · simp only [mon, AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.one_def] <;> rfl
  · simp [mon, AddMonoidAlgebra.single_mul_single] <;> rfl

private lemma boundaryCoeff (k : Type) [Field k] (c : k) :
    IsCechBoundary (AddMonoidAlgebra.single ((-1 : ℤ),(-1 : ℤ)) c) ↔ c = 0 := by
  constructor
  · rintro ⟨f,g,h,hf,hg,hh,eq⟩
    have hc := congrArg (fun s : Torus k => s.coeff ((-1 : ℤ),(-1 : ℤ))) eq
    change (AddMonoidAlgebra.single _ c).coeff _ = f.coeff _ + g.coeff _ + h.coeff _ at hc
    rw [hf _ _ (by decide), hg _ _ (by decide), hh _ _ (by decide)] at hc
    change (Finsupp.single ((-1 : ℤ),(-1 : ℤ)) c) ((-1 : ℤ),(-1 : ℤ)) = 0 + 0 + 0 at hc
    simpa only [Finsupp.single_eq_same, add_zero] using hc
  · rintro rfl
    refine ⟨0,0,0,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl, ?_⟩
    rw [AddMonoidAlgebra.single_zero, add_zero, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_96177.main := by
  intro k _
  rw [productValue]
  refine ⟨localLift k, rfl, rfl, fun h => one_ne_zero ((boundaryCoeff k 1).1 h), ?_⟩
  intro m
  change IsCechBoundary (m • AddMonoidAlgebra.single ((-1 : ℤ),(-1 : ℤ)) (1 : k)) ↔ _
  simpa [AddMonoidAlgebra.smul_single, zsmul_eq_mul] using boundaryCoeff k (m : k)
