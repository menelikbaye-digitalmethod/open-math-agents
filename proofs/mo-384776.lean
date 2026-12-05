import OMAStatements.S_mo_384776

open scoped TensorProduct

open OMA.S_mo_384776

/-!
Counterexample. `ℤ ⊃ 2ℤ ⊃ 0 ⊃ 0 ⊃ …` and `ℤ/2ℤ ⊃ 0 ⊃ 0 ⊃ …` are exhaustive decreasing
filtrations. Both degree `0` and degree `1` of the tensor product of the associated graded
modules are nontrivial, while `ℤ ⊗[ℤ] ℤ/2ℤ ≃ ℤ/2ℤ` has only the zero submodule and itself, so no
decreasing filtration of the tensor product can drop twice.
-/

namespace Counterexample

abbrev twoSub : Submodule ℤ ℤ :=
  LinearMap.range (LinearMap.toSpanSingleton ℤ ℤ (2 : ℤ))

def FM : ℕ → Submodule ℤ ℤ
  | 0 => ⊤
  | 1 => twoSub
  | _ => ⊥

def FN : ℕ → Submodule ℤ (ZMod 2)
  | 0 => ⊤
  | _ => ⊥

@[simp] lemma FM_zero : FM 0 = ⊤ := rfl
@[simp] lemma FM_one : FM 1 = twoSub := rfl
@[simp] lemma FM_two : FM 2 = ⊥ := rfl
@[simp] lemma FN_zero : FN 0 = ⊤ := rfl
@[simp] lemma FN_one : FN 1 = ⊥ := rfl

lemma FM_succ_le (n : ℕ) : FM (n + 1) ≤ FM n := by
  cases n with
  | zero => exact le_top
  | succ n =>
    cases n with
    | zero => exact bot_le
    | succ _ => exact le_rfl

lemma FM_antitone : Antitone FM := antitone_nat_of_succ_le FM_succ_le

lemma FN_succ_le (n : ℕ) : FN (n + 1) ≤ FN n := by
  cases n with
  | zero => exact bot_le
  | succ _ => exact le_rfl

lemma FN_antitone : Antitone FN := antitone_nat_of_succ_le FN_succ_le

lemma zmod2_dichotomy (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  interval_cases hval : x.val
  · left
    calc
      x = (x.val : ZMod 2) := (ZMod.natCast_zmod_val x).symm
      _ = 0 := by simp [hval]
  · right
    calc
      x = (x.val : ZMod 2) := (ZMod.natCast_zmod_val x).symm
      _ = 1 := by simp [hval]

lemma zmod2_submodule (S : Submodule ℤ (ZMod 2)) : S = ⊥ ∨ S = ⊤ := by
  classical
  by_cases h1 : (1 : ZMod 2) ∈ S
  · refine Or.inr ?_
    ext x
    simp only [Submodule.mem_top, iff_true]
    rcases zmod2_dichotomy x with rfl | rfl
    · exact S.zero_mem
    · exact h1
  · refine Or.inl ?_
    ext x
    simp only [Submodule.mem_bot]
    constructor
    · intro hx
      rcases zmod2_dichotomy x with rfl | rfl
      · rfl
      · exact (h1 hx).elim
    · rintro rfl
      exact S.zero_mem

lemma tensor_submodule (S : Submodule ℤ (ℤ ⊗[ℤ] ZMod 2)) : S = ⊥ ∨ S = ⊤ := by
  let e : ℤ ⊗[ℤ] ZMod 2 ≃ₗ[ℤ] ZMod 2 := TensorProduct.lid ℤ (ZMod 2)
  rcases zmod2_submodule (S.map (e : ℤ ⊗[ℤ] ZMod 2 →ₗ[ℤ] ZMod 2)) with h | h
  · exact Or.inl ((Submodule.map_eq_bot_iff (e := e)).mp h)
  · exact Or.inr ((Submodule.map_eq_top_iff (e := e)).mp h)

lemma zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

lemma not_subsingleton_of_equiv {α β : Type} (e : α ≃ β) (hβ : ¬ Subsingleton β) :
    ¬ Subsingleton α := by
  intro hα
  apply hβ
  refine ⟨fun x y => ?_⟩
  exact e.symm.injective (@Subsingleton.elim _ hα (e.symm x) (e.symm y))

lemma not_subsingleton_of_eq {α β : Type} (h : α = β) (hα : ¬ Subsingleton α) :
    ¬ Subsingleton β :=
  h ▸ hα

lemma directSum_not_subsingleton_of_component {ι : Type} [DecidableEq ι] {β : ι → Type}
    [∀ i, AddCommMonoid (β i)] (i : ι) (h : ¬ Subsingleton (β i)) :
    ¬ Subsingleton (DirectSum ι β) := by
  intro hs
  apply h
  refine ⟨fun x y => ?_⟩
  exact DirectSum.of_injective (β := β) i
    (@Subsingleton.elim _ hs (DirectSum.of β i x) (DirectSum.of β i y))

lemma ne_of_grPiece_not_subsingleton {M : Type} [AddCommGroup M] [Module ℤ M]
    {F : ℕ → Submodule ℤ M} {k : ℕ}
    (h : ¬ Subsingleton (grPiece F k)) : F k ≠ F (k + 1) := by
  intro heq
  let instFk : Module ℤ (↥(F k)) := (F k).module
  apply h
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  exact le_of_eq heq

lemma toSpanTwo_injective : Function.Injective (LinearMap.toSpanSingleton ℤ ℤ (2 : ℤ)) := by
  intro a b hab
  rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul]
    at hab
  exact mul_right_cancel₀ (by decide : (2 : ℤ) ≠ 0) hab

noncomputable def twoEquivInt : twoSub ≃ₗ[ℤ] ℤ :=
  (LinearEquiv.ofInjective (LinearMap.toSpanSingleton ℤ ℤ (2 : ℤ)) toSpanTwo_injective).symm

lemma two_mem_twoSub : (2 : ℤ) ∈ twoSub := by
  rw [twoSub, LinearMap.mem_range]
  refine ⟨1, ?_⟩
  simp [LinearMap.toSpanSingleton_apply]

lemma twoEquivInt_two (h : (2 : ℤ) ∈ twoSub) : twoEquivInt ⟨2, h⟩ = 1 := by
  unfold twoEquivInt
  apply (LinearEquiv.ofInjective (LinearMap.toSpanSingleton ℤ ℤ (2 : ℤ))
    toSpanTwo_injective).injective
  rw [LinearEquiv.apply_symm_apply]
  ext
  simp [LinearEquiv.ofInjective_apply, LinearMap.toSpanSingleton_apply]

def phi0 : (FM 0) →ₗ[ℤ] ZMod 2 :=
  (Algebra.linearMap ℤ (ZMod 2)).comp (FM 0).subtype

lemma algebraMap_two : algebraMap ℤ (ZMod 2) (2 : ℤ) = 0 := by decide

lemma phi0_le_ker : (FM 1).comap (FM 0).subtype ≤ LinearMap.ker phi0 := by
  intro x hx
  rw [LinearMap.mem_ker, phi0, LinearMap.comp_apply, Algebra.linearMap_apply]
  have hx' : (FM 0).subtype x ∈ twoSub := by
    rw [← FM_one]
    exact (Submodule.mem_comap).mp hx
  obtain ⟨k, hk⟩ := LinearMap.mem_range.mp hx'
  rw [← hk, LinearMap.toSpanSingleton_apply, smul_eq_mul, map_mul, algebraMap_two, mul_zero]

def phi0Q : grPiece FM 0 →ₗ[ℤ] ZMod 2 :=
  ((FM 1).comap (FM 0).subtype).liftQ phi0 phi0_le_ker

def genM0 : grPiece FM 0 :=
  Submodule.Quotient.mk ⟨(1 : ℤ), Submodule.mem_top⟩

lemma phi0Q_gen : phi0Q genM0 = 1 := by
  rw [phi0Q, genM0, Submodule.liftQ_apply, phi0, LinearMap.comp_apply, Submodule.subtype_apply,
    Algebra.linearMap_apply]
  simp

def psi0 : (FN 0) →ₗ[ℤ] ZMod 2 :=
  (FN 0).subtype

lemma psi0_le_ker : (FN 1).comap (FN 0).subtype ≤ LinearMap.ker psi0 := by
  rw [FN_one, Submodule.comap_bot, Submodule.ker_subtype]
  exact bot_le

def psi0Q : grPiece FN 0 →ₗ[ℤ] ZMod 2 :=
  ((FN 1).comap (FN 0).subtype).liftQ psi0 psi0_le_ker

def genN0 : grPiece FN 0 :=
  Submodule.Quotient.mk ⟨(1 : ZMod 2), Submodule.mem_top⟩

lemma psi0Q_gen : psi0Q genN0 = 1 := by
  rw [psi0Q, genN0, Submodule.liftQ_apply, psi0, Submodule.subtype_apply]

def pair0 : grPiece FM 0 →+ grPiece FN 0 →+ ZMod 2 where
  toFun a :=
    { toFun := fun b => phi0Q a * psi0Q b
      map_zero' := by simp
      map_add' := fun b b' => by simp [map_add, mul_add] }
  map_zero' := by
    ext b
    simp
  map_add' := fun a a' => by
    ext b
    simp [map_add, add_mul]

lemma pair0_balanced (r : ℤ) (m : grPiece FM 0) (n : grPiece FN 0) :
    pair0 (r • m) n = pair0 m (r • n) := by
  simp [pair0, map_smul]
  ring

def t0Add : grPiece FM 0 ⊗[ℤ] grPiece FN 0 →+ ZMod 2 :=
  TensorProduct.liftAddHom pair0 pair0_balanced

lemma t0_gen : t0Add (genM0 ⊗ₜ[ℤ] genN0) = 1 := by
  rw [t0Add, TensorProduct.liftAddHom_tmul]
  simp [pair0, phi0Q_gen, psi0Q_gen]

lemma tensor0_not_subsingleton : ¬ Subsingleton (grPiece FM 0 ⊗[ℤ] grPiece FN 0) := by
  intro hs
  have h := congrArg t0Add (@Subsingleton.elim _ hs (genM0 ⊗ₜ[ℤ] genN0) 0)
  rw [t0_gen, AddMonoidHom.map_zero] at h
  exact zmod2_one_ne_zero h

noncomputable def deltaToFun (x : FM 1) : ZMod 2 :=
  algebraMap ℤ (ZMod 2) (twoEquivInt ⟨x.1, FM_one ▸ x.2⟩)

lemma deltaToFun_add (x y : FM 1) : deltaToFun (x + y) = deltaToFun x + deltaToFun y := by
  unfold deltaToFun
  have hxy : (⟨(x + y).1, FM_one ▸ (x + y).2⟩ : twoSub) =
      ⟨x.1, FM_one ▸ x.2⟩ + ⟨y.1, FM_one ▸ y.2⟩ := by
    ext
    rfl
  rw [hxy, map_add, map_add]

lemma deltaToFun_smul (r : ℤ) (x : FM 1) : deltaToFun (r • x) = r • deltaToFun x := by
  unfold deltaToFun
  have hx : (⟨(r • x).1, FM_one ▸ (r • x).2⟩ : twoSub) =
      r • (⟨x.1, FM_one ▸ x.2⟩ : twoSub) := by
    ext
    rfl
  rw [hx, map_smul, smul_eq_mul, map_mul]
  simp [Algebra.smul_def]

noncomputable def delta : (FM 1) →ₗ[ℤ] ZMod 2 where
  toFun := deltaToFun
  map_add' := deltaToFun_add
  map_smul' := deltaToFun_smul

lemma deltaToFun_two (h : (2 : ℤ) ∈ FM 1) : deltaToFun ⟨2, h⟩ = 1 := by
  unfold deltaToFun
  rw [twoEquivInt_two]
  simp

lemma delta_le_ker : (FM 2).comap (FM 1).subtype ≤ LinearMap.ker delta := by
  rw [FM_two, Submodule.comap_bot, Submodule.ker_subtype]
  exact bot_le

noncomputable def deltaQ : grPiece FM 1 →ₗ[ℤ] ZMod 2 :=
  ((FM 2).comap (FM 1).subtype).liftQ delta delta_le_ker

noncomputable def genM1 : grPiece FM 1 :=
  Submodule.Quotient.mk ⟨(2 : ℤ), by rw [FM_one]; exact two_mem_twoSub⟩

lemma deltaQ_gen : deltaQ genM1 = 1 := by
  rw [deltaQ, genM1, Submodule.liftQ_apply]
  exact deltaToFun_two _

noncomputable def pair1 : grPiece FM 1 →+ grPiece FN 0 →+ ZMod 2 where
  toFun a :=
    { toFun := fun b => deltaQ a * psi0Q b
      map_zero' := by simp
      map_add' := fun b b' => by simp [map_add, mul_add] }
  map_zero' := by
    ext b
    simp
  map_add' := fun a a' => by
    ext b
    simp [map_add, add_mul]

lemma pair1_balanced (r : ℤ) (m : grPiece FM 1) (n : grPiece FN 0) :
    pair1 (r • m) n = pair1 m (r • n) := by
  simp [pair1, map_smul]
  ring

noncomputable def t1Add : grPiece FM 1 ⊗[ℤ] grPiece FN 0 →+ ZMod 2 :=
  TensorProduct.liftAddHom pair1 pair1_balanced

lemma t1_gen : t1Add (genM1 ⊗ₜ[ℤ] genN0) = 1 := by
  rw [t1Add, TensorProduct.liftAddHom_tmul]
  simp [pair1, deltaQ_gen, psi0Q_gen]

lemma tensor1_not_subsingleton : ¬ Subsingleton (grPiece FM 1 ⊗[ℤ] grPiece FN 0) := by
  intro hs
  have h := congrArg t1Add (@Subsingleton.elim _ hs (genM1 ⊗ₜ[ℤ] genN0) 0)
  rw [t1_gen, AddMonoidHom.map_zero] at h
  exact zmod2_one_ne_zero h

lemma fin10_zero : ((0 : Fin (0 + 1)) : ℕ) = 0 := by decide

lemma fin21_one : ((1 : Fin (1 + 1)) : ℕ) = 1 := by decide

lemma component0_eq :
    (grPiece FM ((0 : Fin (0 + 1)) : ℕ) ⊗[ℤ]
      grPiece FN (0 - ((0 : Fin (0 + 1)) : ℕ))) =
      (grPiece FM 0 ⊗[ℤ] grPiece FN 0) := by
  rw [fin10_zero]

lemma component1_eq :
    (grPiece FM ((1 : Fin (1 + 1)) : ℕ) ⊗[ℤ]
      grPiece FN (1 - ((1 : Fin (1 + 1)) : ℕ))) =
      (grPiece FM 1 ⊗[ℤ] grPiece FN 0) := by
  rw [fin21_one]

lemma rhs0_not_subsingleton : ¬ Subsingleton (gradedSum FM FN 0) := by
  change ¬ Subsingleton
    (DirectSum (Fin (0 + 1)) fun i => grPiece FM (i : ℕ) ⊗[ℤ] grPiece FN (0 - (i : ℕ)))
  refine directSum_not_subsingleton_of_component (0 : Fin (0 + 1)) ?_
  exact not_subsingleton_of_eq component0_eq.symm tensor0_not_subsingleton

lemma rhs1_not_subsingleton : ¬ Subsingleton (gradedSum FM FN 1) := by
  change ¬ Subsingleton
    (DirectSum (Fin (1 + 1)) fun i => grPiece FM (i : ℕ) ⊗[ℤ] grPiece FN (1 - (i : ℕ)))
  refine directSum_not_subsingleton_of_component (1 : Fin (1 + 1)) ?_
  exact not_subsingleton_of_eq component1_eq.symm tensor1_not_subsingleton

end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384776.main) := by
  intro H
  obtain ⟨FT, hAnti, hTop, hIso⟩ :=
    H (R := ℤ) (M := ℤ) (N := ZMod 2) Counterexample.FM Counterexample.FN
      Counterexample.FM_antitone Counterexample.FN_antitone rfl rfl
  have hG0 : ¬ Subsingleton (grPiece FT 0) := by
    obtain ⟨e⟩ := hIso 0
    exact Counterexample.not_subsingleton_of_equiv e.toEquiv Counterexample.rhs0_not_subsingleton
  have hG1 : ¬ Subsingleton (grPiece FT 1) := by
    obtain ⟨e⟩ := hIso 1
    exact Counterexample.not_subsingleton_of_equiv e.toEquiv Counterexample.rhs1_not_subsingleton
  have hne0 : FT 0 ≠ FT 1 := Counterexample.ne_of_grPiece_not_subsingleton hG0
  have hne1 : FT 1 ≠ FT 2 := Counterexample.ne_of_grPiece_not_subsingleton hG1
  have h1bot : FT 1 = ⊥ := by
    rcases Counterexample.tensor_submodule (FT 1) with h | h
    · exact h
    · exact (hne0 (hTop.trans h.symm)).elim
  have h2bot : FT 2 = ⊥ := by
    have hle : FT 2 ≤ FT 1 := hAnti (Nat.le_succ 1)
    exact le_bot_iff.mp (h1bot ▸ hle)
  exact hne1 (h1bot.trans h2bot.symm)
