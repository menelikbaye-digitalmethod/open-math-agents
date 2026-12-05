import OMAStatements.S_mo_427737

/-!
Proof for MathOverflow 427737 (Kim): the map `Sym(S^1) → Sym(T^1)` induced by a smooth
injective graded homomorphism `f : S → T` is smooth and injective.

Outline. Write `M = S^1`, `N = T^1`, `i = f_1 : M → N`, and choose a free `A`-module `F` with a
surjection `p : F → N`. Truncation in degrees `≤ 1` gives `A`-algebra maps `S → A ⋉ M` and
`T → A ⋉ N` into trivial square-zero extensions. The map `A ⋉ (M × F) → A ⋉ N` induced by
`(m, v) ↦ i m + p v` is a surjection of `S`-algebras with square-zero kernel, so formal
smoothness of `T` over `S` lifts the truncation of `T` through it. The degree one part of the
lift is an `A`-linear `j : N → M × F` with `j ∘ i = inl` and `(i, p) ∘ j = id`. With `j`, maps
out of `Sym(N)` lift through square-zero quotients (the `F` part lifts by projectivity of `F`),
so `Sym(N)` is formally smooth over `Sym(M)`; the retraction `fst ∘ j` of `i` makes `g`
injective. Finite presentation follows because `Sym(M)` is noetherian (`A` is of finite type over
`ℂ` and `M` is finite) and `Sym(N)` is of finite type over it.
-/

namespace OMA.H_mo_427737

open DirectSum

section Graded

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
  (𝒮 : ℕ → Submodule A S) [GradedAlgebra 𝒮]

lemma decompose_mem (m : S) {i : ℕ} (hm : m ∈ 𝒮 i) (n : ℕ) :
    (decompose 𝒮 m n : S) = if i = n then m else 0 := by
  split_ifs with h
  · subst h; exact decompose_of_mem_same 𝒮 hm
  · exact decompose_of_mem_ne 𝒮 hm h

lemma decompose_mul_zero (s t : S) :
    (decompose 𝒮 (s * t) 0 : S) = decompose 𝒮 s 0 * decompose 𝒮 t 0 := by
  have := (GradedRing.projZeroRingHom 𝒮).map_mul s t
  simpa using this

lemma decompose_mul_one (s t : S) :
    (decompose 𝒮 (s * t) 1 : S) =
      decompose 𝒮 s 0 * decompose 𝒮 t 1 + decompose 𝒮 s 1 * decompose 𝒮 t 0 := by
  induction s using DirectSum.Decomposition.inductionOn 𝒮 with
  | zero => simp
  | homogeneous m =>
    rename_i i
    rw [coe_decompose_mul_of_left_mem 𝒮 1 m.2, decompose_mem 𝒮 _ m.2 0,
      decompose_mem 𝒮 _ m.2 1]
    rcases i with _ | _ | i
    · simp
    · simp
    · have h1 : ¬ (i + 2 ≤ 1) := by omega
      simp [h1]
  | add a b ha hb =>
    rw [add_mul, decompose_add, DirectSum.add_apply, Submodule.coe_add, ha, hb, decompose_add,
      DirectSum.add_apply, DirectSum.add_apply, Submodule.coe_add, Submodule.coe_add]
    ring

end Graded


section Trunc

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
  (𝒮 : ℕ → Submodule A S) [GradedAlgebra 𝒮]
  (hS0 : Set.range (algebraMap A S) = (𝒮 0 : Set S))

include hS0 in
lemma exists_c0 (s : S) : ∃ a : A, algebraMap A S a = (decompose 𝒮 s 0 : S) := by
  have h : (decompose 𝒮 s 0 : S) ∈ (𝒮 0 : Set S) := (decompose 𝒮 s 0).2
  rw [← hS0] at h
  exact h

/-- The degree zero coefficient of `s`, as an element of `A`. -/
noncomputable def c0 (s : S) : A := (exists_c0 𝒮 hS0 s).choose

lemma c0_spec (s : S) : algebraMap A S (c0 𝒮 hS0 s) = (decompose 𝒮 s 0 : S) :=
  (exists_c0 𝒮 hS0 s).choose_spec

variable (hSinj : Function.Injective (algebraMap A S))
variable [Module Aᵐᵒᵖ (𝒮 1)] [IsCentralScalar A (𝒮 1)]
include hSinj

/-- Truncation `S → A ⋉ S^1`, `s ↦ (s_0, s_1)`. -/
noncomputable def trunc : S →ₐ[A] TrivSqZeroExt A (𝒮 1) where
  toFun s := (c0 𝒮 hS0 s, decompose 𝒮 s 1)
  map_one' := by
    refine TrivSqZeroExt.ext ?_ ?_
    · apply hSinj
      change algebraMap A S (c0 𝒮 hS0 1) = algebraMap A S 1
      rw [c0_spec, decompose_of_mem_same 𝒮 SetLike.GradedOne.one_mem, map_one]
    · apply Subtype.ext
      change (decompose 𝒮 (1 : S) 1 : S) = 0
      exact decompose_of_mem_ne 𝒮 SetLike.GradedOne.one_mem (by decide)
  map_mul' s t := by
    refine TrivSqZeroExt.ext ?_ ?_
    · apply hSinj
      change algebraMap A S (c0 𝒮 hS0 (s * t)) = algebraMap A S (c0 𝒮 hS0 s * c0 𝒮 hS0 t)
      rw [map_mul, c0_spec, c0_spec, c0_spec, decompose_mul_zero]
    · apply Subtype.ext
      change (decompose 𝒮 (s * t) 1 : S) = ((c0 𝒮 hS0 s • (decompose 𝒮 t 1) +
        MulOpposite.op (c0 𝒮 hS0 t) • (decompose 𝒮 s 1) : 𝒮 1) : S)
      rw [op_smul_eq_smul, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
        Algebra.smul_def, Algebra.smul_def, c0_spec, c0_spec, decompose_mul_one]
      ring
  map_zero' := by
    refine TrivSqZeroExt.ext ?_ ?_
    · apply hSinj
      change algebraMap A S (c0 𝒮 hS0 0) = algebraMap A S 0
      rw [c0_spec, decompose_zero, map_zero]
      rfl
    · apply Subtype.ext
      change (decompose 𝒮 (0 : S) 1 : S) = 0
      rw [decompose_zero]
      rfl
  map_add' s t := by
    refine TrivSqZeroExt.ext ?_ ?_
    · apply hSinj
      change algebraMap A S (c0 𝒮 hS0 (s + t)) = algebraMap A S (c0 𝒮 hS0 s + c0 𝒮 hS0 t)
      rw [map_add, c0_spec, c0_spec, c0_spec, decompose_add, DirectSum.add_apply,
        Submodule.coe_add]
    · apply Subtype.ext
      change (decompose 𝒮 (s + t) 1 : S) = (decompose 𝒮 s 1 : S) + (decompose 𝒮 t 1 : S)
      rw [decompose_add, DirectSum.add_apply, Submodule.coe_add]
  commutes' a := by
    refine TrivSqZeroExt.ext ?_ ?_
    · apply hSinj
      change algebraMap A S (c0 𝒮 hS0 (algebraMap A S a)) = algebraMap A S a
      rw [c0_spec]
      exact decompose_of_mem_same 𝒮 (SetLike.algebraMap_mem_graded 𝒮 a)
    · apply Subtype.ext
      change (decompose 𝒮 (algebraMap A S a) 1 : S) = 0
      exact decompose_of_mem_ne 𝒮 (SetLike.algebraMap_mem_graded 𝒮 a) (by decide)

lemma trunc_fst (s : S) :
    algebraMap A S (trunc 𝒮 hS0 hSinj s).fst = (decompose 𝒮 s 0 : S) := c0_spec 𝒮 hS0 s

lemma trunc_snd (s : S) :
    ((trunc 𝒮 hS0 hSinj s).snd : S) = (decompose 𝒮 s 1 : S) := rfl

lemma trunc_of_mem_one (m : 𝒮 1) :
    trunc 𝒮 hS0 hSinj (m : S) = TrivSqZeroExt.inr m := by
  refine TrivSqZeroExt.ext ?_ ?_
  · apply hSinj
    rw [trunc_fst, TrivSqZeroExt.fst_inr, map_zero]
    exact decompose_of_mem_ne 𝒮 m.2 (by decide)
  · apply Subtype.ext
    rw [trunc_snd, TrivSqZeroExt.snd_inr]
    exact decompose_of_mem_same 𝒮 m.2

end Trunc


section Split

variable {A S T : Type*} [CommRing A] [CommRing S] [CommRing T] [Algebra A S] [Algebra A T]
  (𝒮 : ℕ → Submodule A S) (𝒯 : ℕ → Submodule A T) [GradedAlgebra 𝒮] [GradedAlgebra 𝒯]

lemma decompose_map (f : S →ₐ[A] T) (hf : ∀ i, ∀ x ∈ 𝒮 i, f x ∈ 𝒯 i) (s : S) (n : ℕ) :
    (decompose 𝒯 (f s) n : T) = f (decompose 𝒮 s n) := by
  induction s using DirectSum.Decomposition.inductionOn 𝒮 with
  | zero => simp
  | homogeneous m =>
    rename_i i
    rw [decompose_mem 𝒯 _ (hf i _ m.2), decompose_mem 𝒮 _ m.2]
    split_ifs <;> simp
  | add a b ha hb =>
    rw [map_add, decompose_add, DirectSum.add_apply, Submodule.coe_add, ha, hb, decompose_add,
      DirectSum.add_apply, Submodule.coe_add, map_add]

theorem exists_split (hS0 : Set.range (algebraMap A S) = (𝒮 0 : Set S))
    (hSinj : Function.Injective (algebraMap A S))
    (hT0 : Set.range (algebraMap A T) = (𝒯 0 : Set T))
    (hTinj : Function.Injective (algebraMap A T))
    (f : S →ₐ[A] T) (hf : ∀ i, ∀ x ∈ 𝒮 i, f x ∈ 𝒯 i)
    (hfs : (f : S →+* T).FormallySmooth)
    {F : Type*} [AddCommGroup F] [Module A F] (p : F →ₗ[A] 𝒯 1) (hp : Function.Surjective p) :
    ∃ j : 𝒯 1 →ₗ[A] (𝒮 1 × F), j ∘ₗ OMA.S_mo_427737.degOne 𝒮 𝒯 f (hf 1) = LinearMap.inl A _ _ ∧
      (OMA.S_mo_427737.degOne 𝒮 𝒯 f (hf 1)).coprod p ∘ₗ j = LinearMap.id := by
  letI : Module Aᵐᵒᵖ (𝒮 1) := Module.compHom _ ((RingHom.id A).fromOpposite mul_comm)
  haveI : IsCentralScalar A (𝒮 1) := ⟨fun r m => rfl⟩
  letI : Module Aᵐᵒᵖ (𝒯 1) := Module.compHom _ ((RingHom.id A).fromOpposite mul_comm)
  haveI : IsCentralScalar A (𝒯 1) := ⟨fun r m => rfl⟩
  letI : Module Aᵐᵒᵖ F := Module.compHom _ ((RingHom.id A).fromOpposite mul_comm)
  haveI : IsCentralScalar A F := ⟨fun r m => rfl⟩
  set i := OMA.S_mo_427737.degOne 𝒮 𝒯 f (hf 1) with hi
  let tS : S →ₐ[A] TrivSqZeroExt A (𝒮 1) := trunc 𝒮 hS0 hSinj
  let tT : T →ₐ[A] TrivSqZeroExt A (𝒯 1) := trunc 𝒯 hT0 hTinj
  let σE : S →+* TrivSqZeroExt A (𝒮 1 × F) :=
    ((TrivSqZeroExt.map (LinearMap.inl A (𝒮 1) F)).comp tS).toRingHom
  let σC : S →+* TrivSqZeroExt A (𝒯 1) := ((TrivSqZeroExt.map i).comp tS).toRingHom
  letI : Algebra S T := f.toRingHom.toAlgebra
  letI : Algebra S (TrivSqZeroExt A (𝒮 1 × F)) := σE.toAlgebra
  letI : Algebra S (TrivSqZeroExt A (𝒯 1)) := σC.toAlgebra
  haveI : Algebra.FormallySmooth S T := hfs
  let φ0 : TrivSqZeroExt A (𝒮 1 × F) →ₐ[A] TrivSqZeroExt A (𝒯 1) := TrivSqZeroExt.map (i.coprod p)
  have hφ0 : ∀ s : S, φ0 (σE s) = σC s := by
    intro s
    change TrivSqZeroExt.map (i.coprod p) (TrivSqZeroExt.map (LinearMap.inl A (𝒮 1) F) (tS s)) =
      TrivSqZeroExt.map i (tS s)
    rw [← AlgHom.comp_apply, ← TrivSqZeroExt.map_comp_map, LinearMap.coprod_inl]
  let φ : TrivSqZeroExt A (𝒮 1 × F) →ₐ[S] TrivSqZeroExt A (𝒯 1) :=
    { φ0 with commutes' := hφ0 }
  have htT : ∀ s : S, tT (f s) = σC s := by
    intro s
    change tT (f s) = TrivSqZeroExt.map i (tS s)
    refine TrivSqZeroExt.ext ?_ ?_
    · apply hTinj
      rw [TrivSqZeroExt.fst_map, trunc_fst, decompose_map 𝒮 𝒯 f hf, ← AlgHom.commutes f,
        trunc_fst]
    · apply Subtype.ext
      rw [TrivSqZeroExt.snd_map, trunc_snd, decompose_map 𝒮 𝒯 f hf]
      rfl
  let tT' : T →ₐ[S] TrivSqZeroExt A (𝒯 1) :=
    { tT with commutes' := fun s => htT s }
  have hφsurj : Function.Surjective φ := by
    intro x
    obtain ⟨v, hv⟩ := hp x.snd
    refine ⟨TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr ((0 : 𝒮 1), v), ?_⟩
    change TrivSqZeroExt.map (i.coprod p)
      (TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr ((0 : 𝒮 1), v)) = x
    rw [map_add, TrivSqZeroExt.map_inl, TrivSqZeroExt.map_inr]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp [hv]
  have hnil : IsNilpotent (RingHom.ker (φ : TrivSqZeroExt A (𝒮 1 × F) →+* TrivSqZeroExt A (𝒯 1))) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    rw [RingHom.mem_ker] at hx hy
    have hx0 : x.fst = 0 := by
      have := congrArg TrivSqZeroExt.fst hx
      change (TrivSqZeroExt.map (i.coprod p) x).fst = 0 at this
      rwa [TrivSqZeroExt.fst_map] at this
    have hy0 : y.fst = 0 := by
      have := congrArg TrivSqZeroExt.fst hy
      change (TrivSqZeroExt.map (i.coprod p) y).fst = 0 at this
      rwa [TrivSqZeroExt.fst_map] at this
    rw [Ideal.mem_bot]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [TrivSqZeroExt.fst_mul, hx0, hy0]
    · simp [TrivSqZeroExt.snd_mul, hx0, hy0]
  let ψ : T →ₐ[S] TrivSqZeroExt A (𝒮 1 × F) :=
    Algebra.FormallySmooth.liftOfSurjective tT' φ hφsurj hnil
  have hψ : ∀ t : T, φ (ψ t) = tT t := fun t =>
    Algebra.FormallySmooth.liftOfSurjective_apply tT' φ hφsurj hnil t
  have hψS : ∀ s : S, ψ (f s) = σE s := fun s => ψ.commutes s
  have h2 : ∀ a : A, ψ (f (algebraMap A S a)) = TrivSqZeroExt.inl a := by
    intro a
    rw [hψS]
    change TrivSqZeroExt.map (LinearMap.inl A (𝒮 1) F) (trunc 𝒮 hS0 hSinj (algebraMap A S a)) = _
    rw [AlgHom.commutes, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.map_inl]
  let j : 𝒯 1 →ₗ[A] (𝒮 1 × F) :=
    { toFun := fun n => (ψ (n : T)).snd
      map_add' := fun n n' => by
        simp only [Submodule.coe_add, map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun a n => by
        simp only [RingHom.id_apply]
        have h1 : ((a • n : 𝒯 1) : T) = f (algebraMap A S a) * (n : T) := by
          rw [Submodule.coe_smul, Algebra.smul_def, AlgHom.commutes]
        rw [h1, map_mul, h2, TrivSqZeroExt.inl_mul_eq_smul, TrivSqZeroExt.snd_smul] }
  refine ⟨j, ?_, ?_⟩
  · apply LinearMap.ext
    intro m
    change (ψ (f m)).snd = ((m, 0) : 𝒮 1 × F)
    rw [hψS]
    change (TrivSqZeroExt.map (LinearMap.inl A (𝒮 1) F) (trunc 𝒮 hS0 hSinj (m : S))).snd = _
    rw [trunc_of_mem_one, TrivSqZeroExt.map_inr, TrivSqZeroExt.snd_inr, LinearMap.inl_apply]
  · apply LinearMap.ext
    intro n
    have := congrArg TrivSqZeroExt.snd (hψ n)
    change (TrivSqZeroExt.map (i.coprod p) (ψ n)).snd = (trunc 𝒯 hT0 hTinj (n : T)).snd at this
    rw [TrivSqZeroExt.snd_map, trunc_of_mem_one, TrivSqZeroExt.snd_inr] at this
    exact this

end Split

section SymSmooth

variable {A M N F : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N]
  [Module A N] [AddCommGroup F] [Module A F]

/-- `Sym(i) : Sym_A(M) → Sym_A(N)`. -/
noncomputable def symMap (i : M →ₗ[A] N) : SymmetricAlgebra A M →ₐ[A] SymmetricAlgebra A N :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι A N).comp i)

lemma symMap_ι (i : M →ₗ[A] N) (m : M) :
    symMap i (SymmetricAlgebra.ι A M m) = SymmetricAlgebra.ι A N (i m) := by
  simp [symMap]

theorem symMap_injective (i : M →ₗ[A] N) (r : N →ₗ[A] M) (hr : r ∘ₗ i = LinearMap.id) :
    Function.Injective (symMap i) := by
  have h : (symMap r).comp (symMap i) = AlgHom.id A _ := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro m
    have hm : r (i m) = m := LinearMap.congr_fun hr m
    simp [symMap_ι, hm]
  intro x y hxy
  have hx := AlgHom.congr_fun h x
  have hy := AlgHom.congr_fun h y
  simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq] at hx hy
  rw [← hx, ← hy, hxy]

theorem symMap_formallySmooth [Module.Projective A F] (i : M →ₗ[A] N) (p : F →ₗ[A] N)
    (j : N →ₗ[A] M × F) (h1 : j ∘ₗ i = LinearMap.inl A M F)
    (h2 : i.coprod p ∘ₗ j = LinearMap.id) :
    (symMap i : SymmetricAlgebra A M →+* SymmetricAlgebra A N).FormallySmooth := by
  letI : Algebra (SymmetricAlgebra A M) (SymmetricAlgebra A N) :=
    (symMap i : SymmetricAlgebra A M →+* SymmetricAlgebra A N).toAlgebra
  haveI : IsScalarTower A (SymmetricAlgebra A M) (SymmetricAlgebra A N) :=
    IsScalarTower.of_algebraMap_eq (fun a => ((symMap i).commutes a).symm)
  show Algebra.FormallySmooth (SymmetricAlgebra A M) (SymmetricAlgebra A N)
  refine Algebra.FormallySmooth.of_comp_surjective ?_
  intro B _ _ I _ u
  letI : Algebra A B :=
    ((algebraMap (SymmetricAlgebra A M) B).comp (algebraMap A (SymmetricAlgebra A M))).toAlgebra
  haveI : IsScalarTower A (SymmetricAlgebra A M) B := IsScalarTower.of_algebraMap_eq (fun a => rfl)
  let u' : SymmetricAlgebra A N →ₐ[A] B ⧸ I := u.restrictScalars A
  obtain ⟨l, hl⟩ := Module.projective_lifting_property (Ideal.Quotient.mkₐ A I).toLinearMap
    (u'.toLinearMap ∘ₗ SymmetricAlgebra.ι A N ∘ₗ p) Ideal.Quotient.mk_surjective
  let β : SymmetricAlgebra A M →ₐ[A] B := IsScalarTower.toAlgHom A (SymmetricAlgebra A M) B
  let ℓ : N →ₗ[A] B := β.toLinearMap ∘ₗ SymmetricAlgebra.ι A M ∘ₗ LinearMap.fst A M F ∘ₗ j +
    l ∘ₗ LinearMap.snd A M F ∘ₗ j
  let w : SymmetricAlgebra A N →ₐ[A] B := SymmetricAlgebra.lift ℓ
  have hw : w.comp (symMap i) = β := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro m
    have hj : j (i m) = (m, 0) := LinearMap.congr_fun h1 m
    simp [w, ℓ, symMap_ι, hj]
  let w' : SymmetricAlgebra A N →ₐ[SymmetricAlgebra A M] B :=
    { w with commutes' := fun x => AlgHom.congr_fun hw x }
  refine ⟨w', ?_⟩
  apply AlgHom.restrictScalars_injective A
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro n
  have hn : i (j n).1 + p (j n).2 = n := by
    have := LinearMap.congr_fun h2 n
    simpa [LinearMap.coprod_apply] using this
  have hl' : Ideal.Quotient.mk I (l (j n).2) = u (SymmetricAlgebra.ι A N (p (j n).2)) :=
    LinearMap.congr_fun hl (j n).2
  have hβ : Ideal.Quotient.mk I (β (SymmetricAlgebra.ι A M (j n).1)) =
      u (SymmetricAlgebra.ι A N (i (j n).1)) := by
    rw [← symMap_ι, ← Ideal.Quotient.algebraMap_eq]
    change algebraMap B (B ⧸ I) (algebraMap (SymmetricAlgebra A M) B _) = u (algebraMap _ _ _)
    rw [← IsScalarTower.algebraMap_apply, u.commutes]
  change Ideal.Quotient.mk I (w (SymmetricAlgebra.ι A N n)) = u (SymmetricAlgebra.ι A N n)
  simp only [w, SymmetricAlgebra.lift_ι_apply, ℓ, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, map_add]
  rw [AlgHom.toLinearMap_apply, hβ, hl', ← map_add, ← map_add, hn]

end SymSmooth


section FP

theorem symAlg_finiteType {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [Module.Finite A M] : Algebra.FiniteType A (SymmetricAlgebra A M) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M)
  refine ⟨⟨s.image (SymmetricAlgebra.ι A M), ?_⟩⟩
  have key : ∀ x : SymmetricAlgebra A M,
      x ∈ Algebra.adjoin A ((s.image (SymmetricAlgebra.ι A M) : Finset _) : Set _) := by
    intro x
    induction x using SymmetricAlgebra.induction with
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | ι m =>
      have hm : m ∈ Submodule.span A (s : Set M) := hs ▸ Submodule.mem_top
      have h : SymmetricAlgebra.ι A M m ∈
          Submodule.span A ((SymmetricAlgebra.ι A M) '' (s : Set M)) := by
        rw [← Submodule.map_span]
        exact Submodule.mem_map_of_mem hm
      rw [Finset.coe_image]
      exact Algebra.span_le_adjoin A _ h
    | mul a b ha hb => exact Subalgebra.mul_mem _ ha hb
    | add a b ha hb => exact Subalgebra.add_mem _ ha hb
  exact eq_top_iff.mpr fun x _ => key x

theorem symMap_finitePresentation {A M N : Type*} [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] [Module.Finite A N] (i : M →ₗ[A] N) :
    (symMap i : SymmetricAlgebra A M →+* SymmetricAlgebra A N).FinitePresentation := by
  letI : Algebra (SymmetricAlgebra A M) (SymmetricAlgebra A N) :=
    (symMap i : SymmetricAlgebra A M →+* SymmetricAlgebra A N).toAlgebra
  haveI : IsScalarTower A (SymmetricAlgebra A M) (SymmetricAlgebra A N) :=
    IsScalarTower.of_algebraMap_eq (fun a => ((symMap i).commutes a).symm)
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  haveI := symAlg_finiteType (A := A) (M := M)
  haveI := symAlg_finiteType (A := A) (M := N)
  haveI : IsNoetherianRing (SymmetricAlgebra A M) := Algebra.FiniteType.isNoetherianRing A _
  haveI : Algebra.FiniteType (SymmetricAlgebra A M) (SymmetricAlgebra A N) :=
    Algebra.FiniteType.of_restrictScalars_finiteType A _ _
  exact Algebra.FinitePresentation.of_finiteType.mp inferInstance

end FP

end OMA.H_mo_427737

theorem OMA.solution : type_of% @OMA.S_mo_427737.main := by
  intro A _ _ _ S T _ _ _ _ 𝒮 𝒯 _ _ hSinj hS0 hTinj hT0 _ _ _ _ f hf _ hfsm
  have hfs : (f : S →+* T).FormallySmooth := RingHom.Smooth.formallySmooth hfsm
  obtain ⟨j, h1, h2⟩ := OMA.H_mo_427737.exists_split 𝒮 𝒯 hS0 hSinj hT0 hTinj f hf hfs
    (Finsupp.linearCombination A (id : 𝒯 1 → 𝒯 1)) (fun n => ⟨Finsupp.single n 1, by simp⟩)
  have heq : OMA.S_mo_427737.inducedSym 𝒮 𝒯 f (hf 1) =
      OMA.H_mo_427737.symMap (OMA.S_mo_427737.degOne 𝒮 𝒯 f (hf 1)) := rfl
  rw [heq]
  refine ⟨OMA.H_mo_427737.symMap_injective _ (LinearMap.fst A _ _ ∘ₗ j) ?_, ?_⟩
  · apply LinearMap.ext
    intro m
    have hm := LinearMap.congr_fun h1 m
    simp only [LinearMap.comp_apply] at hm ⊢
    rw [hm]
    rfl
  · rw [RingHom.smooth_def]
    exact ⟨OMA.H_mo_427737.symMap_formallySmooth _ _ j h1 h2,
      OMA.H_mo_427737.symMap_finitePresentation _⟩
