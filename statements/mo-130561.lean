import Mathlib

/-!
# Extension classes and continuous Galois cohomology

Source: https://mathoverflow.net/questions/130561
Credit: @CydeWeys

MathOverflow #130561 asks whether, for a field `K` with absolute Galois group `G_K` and discrete
abelian groups `A, C` equipped with continuous `G_K`-actions, the isomorphism classes of
`G_K`-module extensions `0 → A → B → C → 0` are isomorphic to `H¹(G_K, Hom(C, A))`.

The answer is negative for every field `K`: the local-to-global `Ext` spectral sequence also has
an `Ext¹_ℤ(C, A)` contribution. Here `theorem main` states this negative answer universally over
every field `K`.

Formalization choices:
* `G_K` is Mathlib's `Field.absoluteGaloisGroup K` equipped with its Krull topology.
* Discrete continuous `G_K`-modules are types `M : Type` with `AddCommGroup M`,
  `DistribMulAction (Field.absoluteGaloisGroup K) M`, and `@ContinuousSMul ... _ _ ⊥`.
* `Ext K A C` bundles a discrete continuous `G_K`-module `B : Type` and `G_K`-equivariant
  homomorphisms `i : A →+ B` (injective) and `p : B →+ C` (surjective) exact at `B`.
  `ExtClasses K A C` is the quotient by `G_K`-equivariant extension equivalence.
* `HomCont K C A` is the `G_K`-module of homomorphisms `C →+ A` with open stabilizer under the
  conjugation action `(g • φ) c = g • φ (g⁻¹ • c)`.
* `H1Cont K M` is the quotient of continuous 1-cocycles `G_K → M` by 1-coboundaries.
-/

namespace OMA.S_mo_130561

noncomputable section

/-- Conjugation action of `Field.absoluteGaloisGroup K` on `C →+ A`. -/
def conjSMul (K C A : Type) [Field K] [AddCommGroup C] [AddCommGroup A]
    [DistribMulAction (Field.absoluteGaloisGroup K) C]
    [DistribMulAction (Field.absoluteGaloisGroup K) A]
    (g : Field.absoluteGaloisGroup K) (φ : C →+ A) : C →+ A where
  toFun c := g • φ (g⁻¹ • c)
  map_zero' := by simp
  map_add' x y := by simp [smul_add]

/-- Additive subgroup of `C →+ A` with open stabilizer under conjugation by `G_K`. -/
def homContSubgroup (K C A : Type) [Field K] [AddCommGroup C] [AddCommGroup A]
    [DistribMulAction (Field.absoluteGaloisGroup K) C]
    [DistribMulAction (Field.absoluteGaloisGroup K) A] : AddSubgroup (C →+ A) where
  carrier := {φ | IsOpen {g : Field.absoluteGaloisGroup K | conjSMul K C A g φ = φ}}
  zero_mem' := by
    change IsOpen {g : Field.absoluteGaloisGroup K | conjSMul K C A g 0 = 0}
    have h0 : {g : Field.absoluteGaloisGroup K | conjSMul K C A g (0 : C →+ A) = 0} = Set.univ := by
      ext g; simp [conjSMul, AddMonoidHom.ext_iff]
    rw [h0]; exact isOpen_univ
  add_mem' {φ ψ} hφ hψ := by
    change IsOpen {g : Field.absoluteGaloisGroup K | conjSMul K C A g (φ + ψ) = φ + ψ}
    change IsOpen {g : Field.absoluteGaloisGroup K | conjSMul K C A g φ = φ} at hφ
    change IsOpen {g : Field.absoluteGaloisGroup K | conjSMul K C A g ψ = ψ} at hψ
    let S := {g : Field.absoluteGaloisGroup K | conjSMul K C A g (φ + ψ) = φ + ψ}
    let U := {g : Field.absoluteGaloisGroup K | conjSMul K C A g φ = φ} ∩
      {g : Field.absoluteGaloisGroup K | conjSMul K C A g ψ = ψ}
    have hU : IsOpen U := hφ.inter hψ
    have hmul : ∀ g h : Field.absoluteGaloisGroup K, ∀ χ : C →+ A,
        conjSMul K C A (g * h) χ = conjSMul K C A g (conjSMul K C A h χ) := fun g h χ => by
      ext c; simp [conjSMul, mul_smul]
    have hadd : ∀ g : Field.absoluteGaloisGroup K,
        conjSMul K C A g (φ + ψ) = conjSMul K C A g φ + conjSMul K C A g ψ := fun g => by
      ext c; simp [conjSMul, smul_add]
    have hUS : U ⊆ S := fun g ⟨hg1, hg2⟩ => by
      change conjSMul K C A g (φ + ψ) = φ + ψ
      rw [hadd, hg1, hg2]
    refine isOpen_iff_forall_mem_open.2 fun s hs => ?_
    refine ⟨(fun g => s⁻¹ * g) ⁻¹' U, fun g hg => ?_,
      hU.preimage (continuous_const.mul continuous_id), ?_⟩
    · change conjSMul K C A g (φ + ψ) = φ + ψ
      have h1 : g = s * (s⁻¹ * g) := (mul_inv_cancel_left s g).symm
      rw [h1, hmul, hUS hg, hs]
    · simp only [Set.mem_preimage, inv_mul_cancel]
      exact ⟨by ext c; simp [conjSMul], by ext c; simp [conjSMul]⟩
  neg_mem' {φ} hφ := by
    change IsOpen {g : Field.absoluteGaloisGroup K | conjSMul K C A g (-φ) = -φ}
    change IsOpen {g : Field.absoluteGaloisGroup K | conjSMul K C A g φ = φ} at hφ
    have hneg : {g : Field.absoluteGaloisGroup K | conjSMul K C A g (-φ) = -φ} =
        {g : Field.absoluteGaloisGroup K | conjSMul K C A g φ = φ} := by
      ext g
      have h1 : conjSMul K C A g (-φ) = -conjSMul K C A g φ := by
        ext c; simp [conjSMul, smul_neg]
      change conjSMul K C A g (-φ) = -φ ↔ conjSMul K C A g φ = φ
      rw [h1, neg_inj]
    rw [hneg]; exact hφ

/-- Continuous-stabilizer homomorphisms `C →+ A` as a `G_K`-module. -/
abbrev HomCont (K C A : Type) [Field K] [AddCommGroup C] [AddCommGroup A]
    [DistribMulAction (Field.absoluteGaloisGroup K) C]
    [DistribMulAction (Field.absoluteGaloisGroup K) A] : Type :=
  ↥(homContSubgroup K C A)

instance (K C A : Type) [Field K] [AddCommGroup C] [AddCommGroup A]
    [DistribMulAction (Field.absoluteGaloisGroup K) C]
    [DistribMulAction (Field.absoluteGaloisGroup K) A] :
    DistribMulAction (Field.absoluteGaloisGroup K) (HomCont K C A) where
  smul g φ := ⟨conjSMul K C A g φ.1, by
    change IsOpen {h : Field.absoluteGaloisGroup K |
      conjSMul K C A h (conjSMul K C A g φ.1) = conjSMul K C A g φ.1}
    have hφ : IsOpen {h : Field.absoluteGaloisGroup K | conjSMul K C A h φ.1 = φ.1} := φ.2
    have hpre : {h : Field.absoluteGaloisGroup K |
        conjSMul K C A h (conjSMul K C A g φ.1) = conjSMul K C A g φ.1} =
        (fun h => g⁻¹ * h * g) ⁻¹'
          {h : Field.absoluteGaloisGroup K | conjSMul K C A h φ.1 = φ.1} := by
      ext h
      change conjSMul K C A h (conjSMul K C A g φ.1) = conjSMul K C A g φ.1 ↔
        conjSMul K C A (g⁻¹ * h * g) φ.1 = φ.1
      simp only [AddMonoidHom.ext_iff, conjSMul, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        mul_smul, mul_inv_rev, inv_inv]
      constructor
      · intro H c
        have := congrArg (g⁻¹ • ·) (H (g • c))
        simpa [inv_smul_smul] using this
      · intro H c
        have := congrArg (g • ·) (H (g⁻¹ • c))
        simpa [smul_inv_smul] using this
    rw [hpre]
    exact hφ.preimage ((continuous_const.mul continuous_id).mul continuous_const)⟩
  one_smul φ := by ext c; change (conjSMul K C A 1 φ.1) c = φ.1 c; simp [conjSMul]
  mul_smul g h φ := by
    ext c; change (conjSMul K C A (g * h) φ.1) c = (conjSMul K C A g (conjSMul K C A h φ.1)) c
    simp [conjSMul, mul_smul]
  smul_zero g := by ext c; change (conjSMul K C A g 0) c = 0; simp [conjSMul]
  smul_add g φ ψ := by
    ext c; change (conjSMul K C A g (φ.1 + ψ.1)) c = (conjSMul K C A g φ.1 + conjSMul K C A g ψ.1) c
    simp [conjSMul, smul_add]

/-- A short exact sequence `0 → A → B → C → 0` of discrete continuous `G_K`-modules. -/
structure Ext (K A C : Type) [Field K] [AddCommGroup A] [AddCommGroup C]
    [DistribMulAction (Field.absoluteGaloisGroup K) A]
    [DistribMulAction (Field.absoluteGaloisGroup K) C] : Type 1 where
  B : Type
  addCommGroupB : AddCommGroup B
  actionB : DistribMulAction (Field.absoluteGaloisGroup K) B
  continuousSMulB : @ContinuousSMul (Field.absoluteGaloisGroup K) B actionB.toSMul _ ⊥
  i : @AddMonoidHom A B _ addCommGroupB.toAddZeroClass.toAddZero
  p : @AddMonoidHom B C addCommGroupB.toAddZeroClass.toAddZero _
  i_smul : ∀ (g : Field.absoluteGaloisGroup K) (a : A),
    @HSMul.hSMul _ _ _ (@instHSMul _ _ actionB.toSMul) g (i a) = i (g • a)
  p_smul : ∀ (g : Field.absoluteGaloisGroup K) (b : B),
    p (@HSMul.hSMul _ _ _ (@instHSMul _ _ actionB.toSMul) g b) = g • p b
  i_inj : Function.Injective i
  p_surj : Function.Surjective p
  exact : ∀ b : B, p b = 0 ↔ ∃ a : A, i a = b

/-- Equivalence of short exact sequences `0 → A → B → C → 0`. -/
def ExtEquiv {K A C : Type} [Field K] [AddCommGroup A] [AddCommGroup C]
    [DistribMulAction (Field.absoluteGaloisGroup K) A]
    [DistribMulAction (Field.absoluteGaloisGroup K) C]
    (e₁ e₂ : Ext K A C) : Prop :=
  letI := e₁.addCommGroupB; letI := e₁.actionB
  letI := e₂.addCommGroupB; letI := e₂.actionB
  ∃ φ : e₁.B ≃+ e₂.B,
    (∀ (g : Field.absoluteGaloisGroup K) (b : e₁.B), φ (g • b) = g • φ b) ∧
    (∀ a : A, φ (e₁.i a) = e₂.i a) ∧
    (∀ b : e₁.B, e₂.p (φ b) = e₁.p b)

/-- Setoid of extensions under `ExtEquiv`. -/
def extSetoid (K A C : Type) [Field K] [AddCommGroup A] [AddCommGroup C]
    [DistribMulAction (Field.absoluteGaloisGroup K) A]
    [DistribMulAction (Field.absoluteGaloisGroup K) C] : Setoid (Ext K A C) where
  r := ExtEquiv
  iseqv :=
    { refl := fun e =>
        letI := e.addCommGroupB; letI := e.actionB
        ⟨AddEquiv.refl e.B, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
      symm := fun {e₁ e₂} ⟨φ, hsmul, hi, hp⟩ =>
        letI := e₁.addCommGroupB; letI := e₁.actionB
        letI := e₂.addCommGroupB; letI := e₂.actionB
        ⟨φ.symm,
          fun g b => φ.injective (by simp [hsmul]),
          fun a => φ.injective (by simp [hi]),
          fun b => (hp (φ.symm b)).symm.trans (by simp)⟩
      trans := fun {e₁ e₂ e₃} ⟨φ₁, hsmul₁, hi₁, hp₁⟩ ⟨φ₂, hsmul₂, hi₂, hp₂⟩ =>
        letI := e₁.addCommGroupB; letI := e₁.actionB
        letI := e₂.addCommGroupB; letI := e₂.actionB
        letI := e₃.addCommGroupB; letI := e₃.actionB
        ⟨φ₁.trans φ₂,
          fun g b => by simp [hsmul₁, hsmul₂],
          fun a => by simp [hi₁, hi₂],
          fun b => by simp [hp₁, hp₂]⟩ }

/-- Isomorphism classes of discrete continuous `G_K`-module extensions `0 → A → B → C → 0`. -/
def ExtClasses (K A C : Type) [Field K] [AddCommGroup A] [AddCommGroup C]
    [DistribMulAction (Field.absoluteGaloisGroup K) A]
    [DistribMulAction (Field.absoluteGaloisGroup K) C] : Type 1 :=
  Quotient (extSetoid K A C)

/-- Continuous 1-cocycles `G_K → M` for a discrete `G_K`-module `M`. -/
structure Cocycle1 (K M : Type) [Field K] [AddCommGroup M]
    [DistribMulAction (Field.absoluteGaloisGroup K) M] : Type where
  toFun : Field.absoluteGaloisGroup K → M
  continuous_toFun : @Continuous (Field.absoluteGaloisGroup K) M _ ⊥ toFun
  cocycle : ∀ g h : Field.absoluteGaloisGroup K, toFun (g * h) = toFun g + g • toFun h

/-- Cohomologous relation on continuous 1-cocycles. -/
def cocycle1Setoid (K M : Type) [Field K] [AddCommGroup M]
    [DistribMulAction (Field.absoluteGaloisGroup K) M] : Setoid (Cocycle1 K M) where
  r f₁ f₂ := ∃ m : M, ∀ g : Field.absoluteGaloisGroup K, f₁.toFun g - f₂.toFun g = g • m - m
  iseqv :=
    { refl := fun _ => ⟨0, fun g => by simp⟩
      symm := fun {f₁ f₂} ⟨m, hm⟩ => ⟨-m, fun g => by
        have h := congrArg Neg.neg (hm g)
        simpa [smul_neg, sub_eq_add_neg, add_comm] using h⟩
      trans := fun {f₁ f₂ f₃} ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ => ⟨m₁ + m₂, fun g => by
        have := congrArg₂ (· + ·) (h₁ g) (h₂ g)
        rw [sub_add_sub_cancel] at this
        rw [this, smul_add]
        abel⟩ }

/-- First continuous Galois cohomology `H¹(G_K, M)`. -/
def H1Cont (K M : Type) [Field K] [AddCommGroup M]
    [DistribMulAction (Field.absoluteGaloisGroup K) M] : Type :=
  Quotient (cocycle1Setoid K M)

/-- For every field `K`, there exist discrete continuous `G_K`-modules `A` and `C`
such that extension classes `Ext(C, A)` are not in bijection with `H¹(G_K, Hom_cont(C, A))`. -/
theorem main :
    ∀ (K : Type) [Field K],
      ∃ (A C : Type) (_ : AddCommGroup A) (_ : AddCommGroup C)
        (_ : DistribMulAction (Field.absoluteGaloisGroup K) A)
        (_ : DistribMulAction (Field.absoluteGaloisGroup K) C),
        @ContinuousSMul (Field.absoluteGaloisGroup K) A _ _ ⊥ ∧
        @ContinuousSMul (Field.absoluteGaloisGroup K) C _ _ ⊥ ∧
        ¬ Nonempty (ExtClasses K A C ≃ H1Cont K (HomCont K C A)) := by
  sorry

end

end OMA.S_mo_130561
