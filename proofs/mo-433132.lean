import OMAStatements.S_mo_433132

-- Problem: Real forms of complex Lie algebras with specified semisimple part (MathOverflow 433132)
-- Disproof via the 5-dimensional complex Lie algebra g = C^2 ⋊ sl_2(C).

namespace OMA.P433132

noncomputable section

open OMA.S_mo_433132
open scoped TensorProduct

section ComplexificationHelpers

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

def reMap (M : Type*) [AddCommGroup M] [Module ℝ M] : (ℂ ⊗[ℝ] M) →ₗ[ℝ] M :=
  TensorProduct.lift ((LinearMap.lsmul ℝ M).comp Complex.reLm)

def imMap (M : Type*) [AddCommGroup M] [Module ℝ M] : (ℂ ⊗[ℝ] M) →ₗ[ℝ] M :=
  TensorProduct.lift ((LinearMap.lsmul ℝ M).comp Complex.imLm)

@[simp]
lemma reMap_tmul (z : ℂ) (m : M) : reMap M (z ⊗ₜ[ℝ] m) = z.re • m := rfl

@[simp]
lemma imMap_tmul (z : ℂ) (m : M) : imMap M (z ⊗ₜ[ℝ] m) = z.im • m := rfl

lemma tmul_decomp (x : ℂ ⊗[ℝ] M) :
    x = (1 : ℂ) ⊗ₜ[ℝ] reMap M x + Complex.I ⊗ₜ[ℝ] imMap M x := by
  refine x.induction_on (by simp) (fun z m => ?_) (fun u v hu hv => ?_)
  · simp only [reMap_tmul, imMap_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [← TensorProduct.add_tmul]
    congr 1
    apply Complex.ext <;> simp
  · simp only [map_add, TensorProduct.tmul_add]
    rw [add_add_add_comm, ← hu, ← hv]

lemma reMap_smul (c : ℂ) (x : ℂ ⊗[ℝ] M) :
    reMap M (c • x) = c.re • reMap M x - c.im • imMap M x := by
  refine x.induction_on (by simp) (fun z m => ?_) (fun u v hu hv => ?_)
  · rw [TensorProduct.smul_tmul', smul_eq_mul, reMap_tmul, reMap_tmul, imMap_tmul,
      Complex.mul_re, sub_smul, smul_smul, smul_smul]
  · simp only [smul_add, map_add, hu, hv]
    abel

lemma imMap_smul (c : ℂ) (x : ℂ ⊗[ℝ] M) :
    imMap M (c • x) = c.re • imMap M x + c.im • reMap M x := by
  refine x.induction_on (by simp) (fun z m => ?_) (fun u v hu hv => ?_)
  · rw [TensorProduct.smul_tmul', smul_eq_mul, imMap_tmul, imMap_tmul, reMap_tmul,
      Complex.mul_im, add_smul, smul_smul, smul_smul]
  · simp only [smul_add, map_add, hu, hv]
    abel

lemma reMap_imMap_mem_of_mem_baseChange {N : Submodule ℝ M} {w : ℂ ⊗[ℝ] M}
    (hw : w ∈ N.baseChange ℂ) : reMap M w ∈ N ∧ imMap M w ∈ N := by
  rw [Submodule.baseChange_eq_span] at hw
  refine Submodule.span_induction
    (p := fun w _ => reMap M w ∈ N ∧ imMap M w ∈ N) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨m, hm, rfl⟩
    exact ⟨by simpa using hm, by simp⟩
  · simp
  · rintro u v _ _ ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
    exact ⟨by rw [map_add]; exact N.add_mem hu1 hv1, by rw [map_add]; exact N.add_mem hu2 hv2⟩
  · rintro c u _ ⟨hu1, hu2⟩
    refine ⟨?_, ?_⟩
    · rw [reMap_smul]
      exact N.sub_mem (N.smul_mem _ hu1) (N.smul_mem _ hu2)
    · rw [imMap_smul]
      exact N.add_mem (N.smul_mem _ hu2) (N.smul_mem _ hu1)

lemma mem_of_one_tmul_mem_baseChange {N : Submodule ℝ M} {m : M}
    (h : (1 : ℂ) ⊗ₜ[ℝ] m ∈ N.baseChange ℂ) : m ∈ N := by
  have := (reMap_imMap_mem_of_mem_baseChange h).1
  simpa using this

lemma finite_of_finite_complexification [Module.Finite ℂ (ℂ ⊗[ℝ] M)] : Module.Finite ℝ M := by
  let b := Module.Basis.ofVectorSpace ℝ M
  let bc := b.baseChange ℂ
  have : Finite (Module.Basis.ofVectorSpaceIndex ℝ M) :=
    (FiniteDimensional.fintypeBasisIndex bc).finite
  exact Module.Finite.of_basis b

lemma finrank_complexification [Module.Finite ℝ M] :
    Module.finrank ℂ (ℂ ⊗[ℝ] M) = Module.finrank ℝ M := by
  let b := Module.finBasis ℝ M
  rw [Module.finrank_eq_card_basis (b.baseChange ℂ), Fintype.card_fin]

def reSub (N : Submodule ℝ M) : (N.baseChange ℂ) →ₗ[ℝ] N where
  toFun w := ⟨reMap M w.1, (reMap_imMap_mem_of_mem_baseChange w.2).1⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def imSub (N : Submodule ℝ M) : (N.baseChange ℂ) →ₗ[ℝ] N where
  toFun w := ⟨imMap M w.1, (reMap_imMap_mem_of_mem_baseChange w.2).2⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def baseChangeSubmoduleMap (N : Submodule ℝ M) : (ℂ ⊗[ℝ] N) →ₗ[ℂ] N.baseChange ℂ where
  toFun x :=
    ⟨TensorProduct.AlgebraTensorModule.map (LinearMap.id (R := ℂ) (M := ℂ)) N.subtype x, by
      refine x.induction_on (by simp) (fun z n => ?_) (fun u v hu hv => ?_)
      · simpa using N.tmul_mem_baseChange_of_mem z n.2
      · rw [map_add]; exact Submodule.add_mem _ hu hv⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def baseChangeSubmoduleEquiv (N : Submodule ℝ M) : (ℂ ⊗[ℝ] N) ≃ₗ[ℂ] N.baseChange ℂ where
  toFun := baseChangeSubmoduleMap N
  invFun w := (1 : ℂ) ⊗ₜ[ℝ] reSub N w + Complex.I ⊗ₜ[ℝ] imSub N w
  map_add' := (baseChangeSubmoduleMap N).map_add
  map_smul' := (baseChangeSubmoduleMap N).map_smul
  left_inv x := by
    refine x.induction_on (by simp) (fun z n => ?_) (fun u v hu hv => ?_)
    · have h1 : reSub N (baseChangeSubmoduleMap N (z ⊗ₜ[ℝ] n)) = z.re • n := by
        ext; simp [reSub, baseChangeSubmoduleMap]
      have h2 : imSub N (baseChangeSubmoduleMap N (z ⊗ₜ[ℝ] n)) = z.im • n := by
        ext; simp [imSub, baseChangeSubmoduleMap]
      dsimp only
      rw [h1, h2, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
      congr 1
      apply Complex.ext <;> simp
    · dsimp only at hu hv ⊢
      rw [map_add, map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add,
        add_add_add_comm, hu, hv]
  right_inv w := by
    ext
    simp only [baseChangeSubmoduleMap, LinearMap.coe_mk, AddHom.coe_mk, map_add,
      TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply, Submodule.coe_subtype,
      reSub, imSub]
    exact (tmul_decomp w.1).symm

lemma finrank_baseChange_eq [Module.Finite ℝ M] (N : Submodule ℝ M) :
    Module.finrank ℂ (N.baseChange ℂ) = Module.finrank ℝ N := by
  rw [← (baseChangeSubmoduleEquiv N).finrank_eq, finrank_complexification]

def baseChangeLieHom {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (f : L₁ →ₗ⁅ℝ⁆ L₂) :
    (ℂ ⊗[ℝ] L₁) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L₂) :=
  let F := TensorProduct.AlgebraTensorModule.map (LinearMap.id (R := ℂ) (M := ℂ)) f.toLinearMap
  { toFun := F
    map_add' := F.map_add
    map_smul' := F.map_smul
    map_lie' := fun {x y} => by
      refine x.induction_on (by simp) (fun a u => ?_) (fun u v hu hv => ?_)
      · refine y.induction_on (by simp) (fun b w => ?_) (fun w₁ w₂ hw₁ hw₂ => ?_)
        · simp [F]
        · rw [lie_add, map_add, map_add, lie_add, hw₁, hw₂]
      · rw [add_lie, map_add, map_add, add_lie, hu, hv] }

@[simp]
lemma baseChangeLieHom_tmul {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (f : L₁ →ₗ⁅ℝ⁆ L₂) (z : ℂ) (x : L₁) :
    baseChangeLieHom f (z ⊗ₜ[ℝ] x) = z ⊗ₜ[ℝ] f x := rfl

lemma baseChangeLieHom_injective {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] {f : L₁ →ₗ⁅ℝ⁆ L₂} (hf : Function.Injective f) :
    Function.Injective (baseChangeLieHom f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hre : f (reMap L₁ x) = reMap L₂ (baseChangeLieHom f x) := by
    refine x.induction_on (by simp) (fun z u => by simp) (fun u v hu hv => by simp [hu, hv])
  have him : f (imMap L₁ x) = imMap L₂ (baseChangeLieHom f x) := by
    refine x.induction_on (by simp) (fun z u => by simp) (fun u v hu hv => by simp [hu, hv])
  rw [hx, map_zero] at hre him
  have h1 : reMap L₁ x = 0 := hf (hre.trans (map_zero f).symm)
  have h2 : imMap L₁ x = 0 := hf (him.trans (map_zero f).symm)
  rw [tmul_decomp x, h1, h2]
  simp

lemma isSolvable_map_of_surjective {k L₁ L₂ : Type*} [CommRing k] [LieRing L₁] [LieAlgebra k L₁]
    [LieRing L₂] [LieAlgebra k L₂] {f : L₁ →ₗ⁅k⁆ L₂} (hf : Function.Surjective f)
    (I : LieIdeal k L₁) [LieAlgebra.IsSolvable I] :
    LieAlgebra.IsSolvable (LieIdeal.map f I) := by
  let g : I →ₗ⁅k⁆ LieIdeal.map f I :=
    { toFun := fun x => ⟨f x.1, LieIdeal.mem_map x.2⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp
      map_lie' := fun {_ _} => by ext; simp }
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := LieIdeal.mem_map_of_surjective hf hy
    exact ⟨x, rfl⟩
  exact hg.lieAlgebra_isSolvable

end ComplexificationHelpers

section Counterexample

local instance instLieRingMatrix (n : Type*) [DecidableEq n] [Fintype n]
    (k : Type*) [CommRing k] : LieRing (Matrix n n k) :=
  LieRing.ofAssociativeRing

/-- The 5-dimensional Lie algebra `k² ⋊ sl₂(k)` realized as block upper-triangular `3 × 3`
matrices `[[A, v], [0, 0]]` with `trace A = 0`. -/
def affSl2 (k : Type*) [Field k] : LieSubalgebra k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {M | M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 0 ∧ M 0 0 + M 1 1 = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.add_apply, hA.1, hA.2.1, hA.2.2.1,
      hB.1, hB.2.1, hB.2.2.1, add_zero]
    linear_combination hA.2.2.2 + hB.2.2.2
  smul_mem' c {A} hA := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.smul_apply, smul_eq_mul, hA.1, hA.2.1,
      hA.2.2.1, mul_zero]
    linear_combination c * hA.2.2.2
  lie_mem' {A B} hA hB := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_three, hA.1, hA.2.1, hA.2.2.1, hB.1, hB.2.1, hB.2.2.1, zero_mul, mul_zero,
        add_zero, sub_self]
    ring

abbrev G := affSl2 ℂ
abbrev GReal := affSl2 ℝ

def gToFin5 : G ≃ₗ[ℂ] (Fin 5 → ℂ) where
  toFun M := ![M.1 0 0, M.1 0 1, M.1 1 0, M.1 0 2, M.1 1 2]
  invFun v :=
    ⟨!![v 0, v 1, v 3; v 2, -v 0, v 4; 0, 0, 0], by
      refine ⟨rfl, rfl, rfl, ?_⟩
      simp⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv M := by
    ext i j
    have hM := M.2
    have h11 : M.1 1 1 = -M.1 0 0 := eq_neg_of_add_eq_zero_right hM.2.2.2
    fin_cases i <;> fin_cases j <;> simp [hM.1, hM.2.1, hM.2.2.1, h11]
  right_inv _ := by ext i; fin_cases i <;> rfl

instance instFiniteG : Module.Finite ℂ G :=
  Module.Finite.equiv gToFin5.symm

lemma finrank_G : Module.finrank ℂ G = 5 := by
  rw [gToFin5.finrank_eq, Module.finrank_fin_fun]

/-- The 2-dimensional abelian radical `ℂ²` of `G = ℂ² ⋊ sl₂(ℂ)`. -/
def radG : LieIdeal ℂ G where
  carrier := {M : G | M.1 0 0 = 0 ∧ M.1 0 1 = 0 ∧ M.1 1 0 = 0}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1], by simp [hA.2.1, hB.2.1], by simp [hA.2.2, hB.2.2]⟩
  smul_mem' _ {A} hA := ⟨by simp [hA.1], by simp [hA.2.1], by simp [hA.2.2]⟩
  lie_mem {A B} hB := by
    have hA := A.2
    have hB0 := B.2
    have hB11 : B.1 1 1 = 0 := by linear_combination hB0.2.2.2 - hB.1
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_three,
        hA.1, hA.2.1, hB0.1, hB0.2.1, hB.1, hB.2.1, hB.2.2, hB11]

instance instIsLieAbelianRadG : IsLieAbelian radG where
  trivial A B := by
    ext i j
    have hA := A.1.2; have hB := B.1.2
    have hAr := A.2; have hBr := B.2
    have hA11 : A.1.1 1 1 = 0 := by linear_combination hA.2.2.2 - hAr.1
    have hB11 : B.1.1 1 1 = 0 := by linear_combination hB.2.2.2 - hBr.1
    fin_cases i <;> fin_cases j <;>
      simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_three,
        hA.1, hA.2.1, hA.2.2.1, hB.1, hB.2.1, hB.2.2.1,
        hAr.1, hAr.2.1, hAr.2.2, hBr.1, hBr.2.1, hBr.2.2, hA11, hB11]

def radGToFin2 : radG ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun M := ![M.1.1 0 2, M.1.1 1 2]
  invFun v :=
    ⟨⟨!![0, 0, v 0; 0, 0, v 1; 0, 0, 0], ⟨rfl, rfl, rfl, by simp⟩⟩, ⟨rfl, rfl, rfl⟩⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv M := by
    ext i j
    have hM := M.1.2; have hMr := M.2
    have h11 : M.1.1 1 1 = 0 := by linear_combination hM.2.2.2 - hMr.1
    fin_cases i <;> fin_cases j <;>
      simp [hM.1, hM.2.1, hM.2.2.1, hMr.1, hMr.2.1, hMr.2.2, h11]
  right_inv _ := by ext i; fin_cases i <;> rfl

lemma finrank_radG : Module.finrank ℂ radG = 2 := by
  rw [radGToFin2.finrank_eq, Module.finrank_fin_fun]

lemma radG_ne_bot : radG ≠ ⊥ := by
  intro h
  let v0 : G := ⟨!![0, 0, 1; 0, 0, 0; 0, 0, 0], ⟨rfl, rfl, rfl, by simp⟩⟩
  have hv0 : v0 ∈ radG := ⟨rfl, rfl, rfl⟩
  rw [h, LieSubmodule.mem_bot] at hv0
  have : v0.1 0 2 = 0 := by rw [hv0]; rfl
  exact one_ne_zero this

lemma not_isSemisimple_G : ¬ LieAlgebra.IsSemisimple ℂ G := by
  intro _
  exact radG_ne_bot (LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable radG)

lemma centralizer_radG (x : G) (hx : ∀ y ∈ radG, ⁅x, y⁆ = 0) : x ∈ radG := by
  let v0 : G := ⟨!![0, 0, 1; 0, 0, 0; 0, 0, 0], ⟨rfl, rfl, rfl, by simp⟩⟩
  let v1 : G := ⟨!![0, 0, 0; 0, 0, 1; 0, 0, 0], ⟨rfl, rfl, rfl, by simp⟩⟩
  have h0 := hx v0 ⟨rfl, rfl, rfl⟩
  have h1 := hx v1 ⟨rfl, rfl, rfl⟩
  have h00 : (⁅x, v0⁆ : G).1 0 2 = 0 := by rw [h0]; rfl
  have h10 : (⁅x, v0⁆ : G).1 1 2 = 0 := by rw [h0]; rfl
  have h01 : (⁅x, v1⁆ : G).1 0 2 = 0 := by rw [h1]; rfl
  have hx22 : x.1 2 2 = 0 := x.2.2.2.1
  simp [v0, v1, LieRing.of_associative_ring_bracket, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_three, hx22] at h00 h10 h01
  exact ⟨h00, h01, h10⟩

/-- The Levi subalgebra `sl₂(ℂ)` inside `G = ℂ² ⋊ sl₂(ℂ)`. -/
def leviG : LieSubalgebra ℂ G where
  carrier := {M : G | M.1 0 2 = 0 ∧ M.1 1 2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
  smul_mem' _ {A} hA := ⟨by simp [hA.1], by simp [hA.2]⟩
  lie_mem' {A B} hA hB := by
    have hA0 := A.2; have hB0 := B.2
    refine ⟨?_, ?_⟩ <;>
      simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_three,
        hA0.2.2.1, hB0.2.2.1, hA.1, hA.2, hB.1, hB.2]

def leviGToFin3 : leviG ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun M := ![M.1.1 0 0, M.1.1 0 1, M.1.1 1 0]
  invFun v :=
    ⟨⟨!![v 0, v 1, 0; v 2, -v 0, 0; 0, 0, 0], ⟨rfl, rfl, rfl, by simp⟩⟩, ⟨rfl, rfl⟩⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv M := by
    ext i j
    have hM := M.1.2; have hMl := M.2
    have h11 : M.1.1 1 1 = -M.1.1 0 0 := eq_neg_of_add_eq_zero_right hM.2.2.2
    fin_cases i <;> fin_cases j <;>
      simp [hM.1, hM.2.1, hM.2.2.1, hMl.1, hMl.2, h11]
  right_inv _ := by ext i; fin_cases i <;> rfl

lemma finrank_leviG : Module.finrank ℂ leviG = 3 := by
  rw [leviGToFin3.finrank_eq, Module.finrank_fin_fun]

def leviE : leviG := ⟨⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], ⟨rfl, rfl, rfl, by simp⟩⟩, ⟨rfl, rfl⟩⟩
def leviF : leviG := ⟨⟨!![0, 0, 0; 1, 0, 0; 0, 0, 0], ⟨rfl, rfl, rfl, by simp⟩⟩, ⟨rfl, rfl⟩⟩
def leviH : leviG := ⟨⟨!![1, 0, 0; 0, -1, 0; 0, 0, 0], ⟨rfl, rfl, rfl, by simp⟩⟩, ⟨rfl, rfl⟩⟩

lemma levi_decomp (x : leviG) :
    x = (x.1.1 0 0) • leviH + (x.1.1 0 1) • leviE + (x.1.1 1 0) • leviF := by
  ext i j
  have hM := x.1.2; have hMl := x.2
  have h11 : x.1.1 1 1 = -x.1.1 0 0 := eq_neg_of_add_eq_zero_right hM.2.2.2
  fin_cases i <;> fin_cases j <;>
    simp [leviH, leviE, leviF, hM.1, hM.2.1, hM.2.2.1, hMl.1, hMl.2, h11]

lemma levi_bracket_EF : ⁅leviE, leviF⁆ = leviH := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [leviE, leviF, leviH, LieRing.of_associative_ring_bracket]

lemma levi_bracket_FE : ⁅leviF, leviE⁆ = -leviH := by
  rw [← lie_skew, levi_bracket_EF]

lemma levi_bracket_HE : ⁅leviH, leviE⁆ = (2 : ℂ) • leviE := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [leviE, leviH, LieRing.of_associative_ring_bracket]
  norm_num

lemma levi_bracket_EH : ⁅leviE, leviH⁆ = (-2 : ℂ) • leviE := by
  rw [← lie_skew, levi_bracket_HE, neg_smul]

lemma levi_bracket_HF : ⁅leviH, leviF⁆ = (-2 : ℂ) • leviF := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [leviF, leviH, LieRing.of_associative_ring_bracket]
  norm_num

lemma levi_bracket_FH : ⁅leviF, leviH⁆ = (2 : ℂ) • leviF := by
  rw [← lie_skew, levi_bracket_HF, neg_smul, neg_neg]

lemma ideal_eq_top_of_mem_H (I : LieIdeal ℂ leviG) (hH : leviH ∈ I) : I = ⊤ := by
  have hE : leviE ∈ I := by
    have h1 := I.lie_mem (x := leviE) hH
    rw [levi_bracket_EH] at h1
    have h2 := I.smul_mem ((-2 : ℂ)⁻¹) h1
    simpa [smul_smul] using h2
  have hF : leviF ∈ I := by
    have h1 := I.lie_mem (x := leviF) hH
    rw [levi_bracket_FH] at h1
    have h2 := I.smul_mem ((2 : ℂ)⁻¹) h1
    simpa [smul_smul] using h2
  rw [eq_top_iff]
  intro x _
  rw [levi_decomp x]
  exact I.add_mem (I.add_mem (I.smul_mem _ hH) (I.smul_mem _ hE)) (I.smul_mem _ hF)

lemma levi_ad_E_twice (a b c : ℂ) :
    ⁅leviE, ⁅leviE, a • leviH + b • leviE + c • leviF⁆⁆ = (-2 * c) • leviE := by
  simp only [lie_add, lie_smul, lie_self, smul_zero, add_zero, zero_add,
    levi_bracket_EH, levi_bracket_EF, smul_smul, mul_comm c (-2)]

lemma levi_ad_F_twice (a b c : ℂ) :
    ⁅leviF, ⁅leviF, a • leviH + b • leviE + c • leviF⁆⁆ = (-2 * b) • leviF := by
  simp only [lie_add, lie_smul, lie_self, smul_zero, add_zero, zero_add,
    levi_bracket_FH, levi_bracket_FE, lie_neg, smul_neg, smul_smul]
  rw [← neg_smul, show -(b * (2 : ℂ)) = -2 * b by ring]

instance instIsSimpleLeviG : LieAlgebra.IsSimple ℂ leviG where
  non_abelian h := by
    have hEF : ⁅leviE, leviF⁆ = 0 := h.trivial leviE leviF
    rw [levi_bracket_EF] at hEF
    have : leviH.1.1 0 0 = 0 := by rw [hEF]; rfl
    exact one_ne_zero this
  eq_bot_or_eq_top I := by
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      have hne : ∃ x ∈ I, x ≠ 0 := by
        by_contra h
        push Not at h
        apply hI
        ext x
        simp only [LieSubmodule.mem_bot]
        exact ⟨fun hx => h x hx, fun hx => hx ▸ I.zero_mem⟩
      obtain ⟨x, hxI, hx0⟩ := hne
      have hx_eq : x = (x.1.1 0 0) • leviH + (x.1.1 0 1) • leviE + (x.1.1 1 0) • leviF :=
        levi_decomp x
      by_cases hc : x.1.1 1 0 ≠ 0
      · have hmem := I.lie_mem (x := leviE) (I.lie_mem (x := leviE) hxI)
        rw [hx_eq, levi_ad_E_twice] at hmem
        have hE : leviE ∈ I := by
          have hnz : (-2 * x.1.1 1 0 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hc
          have hsm := I.smul_mem ((-2 * x.1.1 1 0)⁻¹) hmem
          rw [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hsm
          exact hsm
        have hH : leviH ∈ I := by
          have hsm := I.lie_mem (x := leviF) hE
          rw [levi_bracket_FE] at hsm
          simpa using I.neg_mem hsm
        exact ideal_eq_top_of_mem_H I hH
      · push Not at hc
        by_cases hb : x.1.1 0 1 ≠ 0
        · have hmem := I.lie_mem (x := leviF) (I.lie_mem (x := leviF) hxI)
          rw [hx_eq, levi_ad_F_twice] at hmem
          have hF : leviF ∈ I := by
            have hnz : (-2 * x.1.1 0 1 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hb
            have hsm := I.smul_mem ((-2 * x.1.1 0 1)⁻¹) hmem
            rw [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hsm
            exact hsm
          have hH : leviH ∈ I := by
            rw [← levi_bracket_EF]
            exact I.lie_mem (x := leviE) hF
          exact ideal_eq_top_of_mem_H I hH
        · push Not at hb
          have ha : x.1.1 0 0 ≠ 0 := by
            intro ha0
            apply hx0
            rw [hx_eq, ha0, hb, hc]
            simp
          rw [hx_eq, hb, hc, zero_smul, add_zero, zero_smul, add_zero] at hxI
          have hH : leviH ∈ I := by
            have hsm := I.smul_mem (x.1.1 0 0)⁻¹ hxI
            rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at hsm
            exact hsm
          exact ideal_eq_top_of_mem_H I hH

def projLevi : G →ₗ⁅ℂ⁆ leviG where
  toFun M :=
    ⟨⟨!![M.1 0 0, M.1 0 1, 0; M.1 1 0, M.1 1 1, 0; 0, 0, 0],
      ⟨rfl, rfl, rfl, M.2.2.2.2⟩⟩, ⟨rfl, rfl⟩⟩
  map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_lie' {A B} := by
    ext i j
    have hA := A.2; have hB := B.2
    fin_cases i <;> fin_cases j <;>
      simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_three,
        hA.1, hA.2.1, hB.1, hB.2.1]

lemma projLevi_surjective : Function.Surjective projLevi := by
  intro y
  refine ⟨y.1, ?_⟩
  ext i j
  have hy := y.1.2; have hyl := y.2
  fin_cases i <;> fin_cases j <;> simp [projLevi, hy.1, hy.2.1, hy.2.2.1, hyl.1, hyl.2]

lemma projLevi_ker_eq_radG : projLevi.ker = radG := by
  ext M
  simp only [LieHom.mem_ker, radG, LieSubmodule.mem_mk_iff', Submodule.mem_mk,
    AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h00 : (projLevi M).1.1 0 0 = 0 := by rw [h]; rfl
    have h01 : (projLevi M).1.1 0 1 = 0 := by rw [h]; rfl
    have h10 : (projLevi M).1.1 1 0 = 0 := by rw [h]; rfl
    exact ⟨h00, h01, h10⟩
  · rintro ⟨h00, h01, h10⟩
    ext i j
    have h11 : M.1 1 1 = 0 := by linear_combination M.2.2.2.2 - h00
    fin_cases i <;> fin_cases j <;> simp [projLevi, h00, h01, h10, h11]

lemma radical_G_eq : LieAlgebra.radical ℂ G = radG := by
  apply le_antisymm
  · let J : LieIdeal ℂ leviG := LieIdeal.map projLevi (LieAlgebra.radical ℂ G)
    have : LieAlgebra.IsSolvable J :=
      isSolvable_map_of_surjective projLevi_surjective (LieAlgebra.radical ℂ G)
    have hJ_bot : J = ⊥ := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable J
    intro x hx
    rw [← projLevi_ker_eq_radG, LieHom.mem_ker]
    have : projLevi x ∈ J := LieIdeal.mem_map hx
    rwa [hJ_bot, LieSubmodule.mem_bot] at this
  · exact le_sSup (inferInstance : LieAlgebra.IsSolvable radG)

lemma isCompl_radG_leviG : IsCompl radG.toSubmodule leviG.toSubmodule := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    rintro M ⟨hMr, hMl⟩
    rw [Submodule.mem_bot]
    ext i j
    have hM := M.2
    have h11 : M.1 1 1 = 0 := by linear_combination hM.2.2.2 - hMr.1
    fin_cases i <;> fin_cases j <;>
      simp [hM.1, hM.2.1, hM.2.2.1, hMr.1, hMr.2.1, hMr.2.2, hMl.1, hMl.2, h11]
  · rw [codisjoint_iff, eq_top_iff]
    intro M _
    rw [Submodule.mem_sup]
    let mRad : G := ⟨!![0, 0, M.1 0 2; 0, 0, M.1 1 2; 0, 0, 0], ⟨rfl, rfl, rfl, by simp⟩⟩
    let mLevi : G := (projLevi M).1
    refine ⟨mRad, ⟨rfl, rfl, rfl⟩, mLevi, (projLevi M).2, ?_⟩
    ext i j
    have hM := M.2
    fin_cases i <;> fin_cases j <;>
      simp [mRad, mLevi, projLevi, hM.1, hM.2.1, hM.2.2.1]

lemma isLevi_G : IsLeviSubalgebra ℂ G leviG := by
  refine ⟨inferInstance, ?_⟩
  rw [radical_G_eq]
  exact isCompl_radG_leviG

/-- `GReal = ℝ² ⋊ sl₂(ℝ)` is a real form of `G = ℂ² ⋊ sl₂(ℂ)`. -/
def gRealIncl (A : GReal) : G :=
  ⟨A.1.map Complex.ofReal, by
    refine ⟨by simp [A.2.1], by simp [A.2.2.1], by simp [A.2.2.2.1], ?_⟩
    simp only [Matrix.map_apply]
    exact_mod_cast A.2.2.2.2⟩

lemma gRealIncl_add (A B : GReal) : gRealIncl (A + B) = gRealIncl A + gRealIncl B := by
  ext i j; simp [gRealIncl]

lemma gRealIncl_smul (r : ℝ) (A : GReal) :
    gRealIncl (r • A) = (r : ℂ) • gRealIncl A := by
  ext i j; simp [gRealIncl]

lemma gRealIncl_lie (A B : GReal) : gRealIncl ⁅A, B⁆ = ⁅gRealIncl A, gRealIncl B⁆ := by
  ext i j
  simp [gRealIncl, LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_three]

def gRe : G →ₗ[ℝ] GReal where
  toFun M := ⟨M.1.map Complex.re, by
    refine ⟨by simp [M.2.1], by simp [M.2.2.1], by simp [M.2.2.2.1], ?_⟩
    simpa using congr_arg Complex.re M.2.2.2.2⟩
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp

def gIm : G →ₗ[ℝ] GReal where
  toFun M := ⟨M.1.map Complex.im, by
    refine ⟨by simp [M.2.1], by simp [M.2.2.1], by simp [M.2.2.2.1], ?_⟩
    simpa using congr_arg Complex.im M.2.2.2.2⟩
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp

def gRealLift : (ℂ ⊗[ℝ] GReal) →ₗ[ℝ] G :=
  TensorProduct.lift
    { toFun := fun z =>
        { toFun := fun A => z • gRealIncl A
          map_add' := fun A B => by rw [gRealIncl_add, smul_add]
          map_smul' := fun r A => by
            rw [gRealIncl_smul, RingHom.id_apply]
            change z • ((r : ℂ) • gRealIncl A) = (r : ℂ) • (z • gRealIncl A)
            rw [smul_smul, smul_smul, mul_comm] }
      map_add' := fun _ _ => by ext A : 1; exact add_smul _ _ _
      map_smul' := fun r z => by
        ext A : 1
        change ((r : ℂ) * z) • gRealIncl A = (r : ℂ) • (z • gRealIncl A)
        rw [mul_smul] }

@[simp]
lemma gRealLift_tmul (z : ℂ) (A : GReal) : gRealLift (z ⊗ₜ[ℝ] A) = z • gRealIncl A := rfl

def gRealEquiv : (ℂ ⊗[ℝ] GReal) ≃ₗ⁅ℂ⁆ G where
  toFun := gRealLift
  invFun M := (1 : ℂ) ⊗ₜ[ℝ] gRe M + Complex.I ⊗ₜ[ℝ] gIm M
  map_add' := gRealLift.map_add
  map_smul' c x := by
    refine x.induction_on (by simp) (fun z A => ?_) (fun u v hu hv => ?_)
    · simp [TensorProduct.smul_tmul', smul_smul]
    · simp only [smul_add, map_add, hu, hv]
  map_lie' {x y} := by
    refine x.induction_on (by simp) (fun a u => ?_) (fun u v hu hv => ?_)
    · refine y.induction_on (by simp) (fun b w => ?_) (fun w₁ w₂ hw₁ hw₂ => ?_)
      · simp only [LieAlgebra.ExtendScalars.bracket_tmul, gRealLift_tmul, gRealIncl_lie,
          smul_lie, lie_smul, smul_smul, mul_comm a b]
      · rw [lie_add, map_add, map_add, lie_add, hw₁, hw₂]
    · rw [add_lie, map_add, map_add, add_lie, hu, hv]
  left_inv x := by
    refine x.induction_on (by simp) (fun z A => ?_) (fun u v hu hv => ?_)
    · have h1 : gRe (z • gRealIncl A) = z.re • A := by ext i j; simp [gRe, gRealIncl]
      have h2 : gIm (z • gRealIncl A) = z.im • A := by ext i j; simp [gIm, gRealIncl]
      dsimp only
      rw [gRealLift_tmul, h1, h2, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
      congr 1
      apply Complex.ext <;> simp
    · dsimp only at hu hv ⊢
      rw [map_add, map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add,
        add_add_add_comm, hu, hv]
  right_inv M := by
    ext i j
    change ((1 : ℂ) * ((M.1 i j).re : ℂ) + Complex.I * ((M.1 i j).im : ℂ)) = M.1 i j
    rw [one_mul, mul_comm Complex.I, Complex.re_add_im]

lemma hasRealForm_G :
    ∃ (g₀ : Type) (_ : LieRing g₀) (_ : LieAlgebra ℝ g₀), IsRealForm g₀ G :=
  ⟨GReal, inferInstance, inferInstance, ⟨gRealEquiv⟩⟩

end Counterexample

section Sl2Real

local instance instLieRingMatrix2 : LieRing (Matrix (Fin 2) (Fin 2) ℝ) :=
  LieRing.ofAssociativeRing

abbrev Sl2R := LieAlgebra.SpecialLinear.sl (Fin 2) ℝ

def slE : Sl2R := LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 (by decide) (1 : ℝ)
def slF : Sl2R := LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 (by decide) (1 : ℝ)
def slH : Sl2R := LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℝ)

lemma slH_ne_zero : slH ≠ 0 := by
  intro h
  have : slH.1 0 0 = 0 := by rw [h]; rfl
  simp [slH] at this

lemma sl2_bracket_HE : ⁅slH, slE⁆ = (2 : ℝ) • slE := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slH, slE, LieRing.of_associative_ring_bracket, Matrix.mul_apply, Matrix.single_apply]
  norm_num

lemma sl2_bracket_HF : ⁅slH, slF⁆ = (-2 : ℝ) • slF := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slH, slF, LieRing.of_associative_ring_bracket, Matrix.mul_apply, Matrix.single_apply]
  norm_num

def sl2Equiv : Sl2R ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![A.1 0 1, A.1 1 0, A.1 0 0]
  invFun v := v 0 • slE + v 1 • slF + v 2 • slH
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv A := by
    ext i j
    have htr : A.1 0 0 + A.1 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using LinearMap.mem_ker.mp A.2
    have h11 : A.1 1 1 = -A.1 0 0 := eq_neg_of_add_eq_zero_right htr
    fin_cases i <;> fin_cases j <;> simp [slE, slF, slH, h11]
  right_inv _ := by
    ext i; fin_cases i <;> simp [slE, slF, slH]

def sl2Basis : Module.Basis (Fin 3) ℝ Sl2R :=
  Module.Basis.ofEquivFun sl2Equiv

lemma finrank_Sl2R : Module.finrank ℝ Sl2R = 3 := by
  rw [sl2Equiv.finrank_eq, Module.finrank_fin_fun]

lemma sl2Basis_zero : sl2Basis 0 = slE := by
  apply sl2Equiv.injective
  ext i; fin_cases i <;> simp [sl2Basis, sl2Equiv, slE]

lemma sl2Basis_one : sl2Basis 1 = slF := by
  apply sl2Equiv.injective
  ext i; fin_cases i <;> simp [sl2Basis, sl2Equiv, slF]

lemma sl2Basis_two : sl2Basis 2 = slH := by
  apply sl2Equiv.injective
  ext i; fin_cases i <;> simp [sl2Basis, sl2Equiv, slH]

lemma killingForm_slH : killingForm ℝ Sl2R slH slH = 8 := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℝ sl2Basis,
    Matrix.trace, Fin.sum_univ_three]
  have h0 : LinearMap.toMatrix sl2Basis sl2Basis
      (LieAlgebra.ad ℝ Sl2R slH ∘ₗ LieAlgebra.ad ℝ Sl2R slH) 0 0 = 4 := by
    rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
      sl2Basis_zero, sl2_bracket_HE, lie_smul, sl2_bracket_HE, smul_smul, map_smul,
      ← sl2Basis_zero, sl2Basis.repr_self]
    norm_num
  have h1 : LinearMap.toMatrix sl2Basis sl2Basis
      (LieAlgebra.ad ℝ Sl2R slH ∘ₗ LieAlgebra.ad ℝ Sl2R slH) 1 1 = 4 := by
    rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
      sl2Basis_one, sl2_bracket_HF, lie_smul, sl2_bracket_HF, smul_smul, map_smul,
      ← sl2Basis_one, sl2Basis.repr_self]
    norm_num
  have h2 : LinearMap.toMatrix sl2Basis sl2Basis
      (LieAlgebra.ad ℝ Sl2R slH ∘ₗ LieAlgebra.ad ℝ Sl2R slH) 2 2 = 0 := by
    rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
      sl2Basis_two, lie_self, lie_zero, map_zero]
    rfl
  change LinearMap.toMatrix sl2Basis sl2Basis
      (LieAlgebra.ad ℝ Sl2R slH ∘ₗ LieAlgebra.ad ℝ Sl2R slH) 0 0 +
    LinearMap.toMatrix sl2Basis sl2Basis
      (LieAlgebra.ad ℝ Sl2R slH ∘ₗ LieAlgebra.ad ℝ Sl2R slH) 1 1 +
    LinearMap.toMatrix sl2Basis sl2Basis
      (LieAlgebra.ad ℝ Sl2R slH ∘ₗ LieAlgebra.ad ℝ Sl2R slH) 2 2 = 8
  rw [h0, h1, h2]
  norm_num

end Sl2Real

section MainDisproof

local instance instLieRingMatrix2' : LieRing (Matrix (Fin 2) (Fin 2) ℝ) :=
  LieRing.ofAssociativeRing

local instance instLieRingEnd' (M : Type*) [AddCommGroup M] [Module ℝ M] :
    LieRing (Module.End ℝ M) :=
  LieRing.ofAssociativeRing

lemma isKilling_of_neg_def {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (hneg : ∀ x : L, x ≠ 0 → killingForm ℝ L x x < 0) :
    LieAlgebra.IsKilling ℝ L where
  killingCompl_top_eq_bot := by
    rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_bot]
    by_contra hx0
    have h0 : killingForm ℝ L x x = 0 :=
      (LieIdeal.mem_killingCompl ℝ L ⊤).mp hx x (LieSubmodule.mem_top x)
    linarith [hneg x hx0]

lemma derivedSeries_one_eq_top_of_isKilling {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [Module.Finite ℝ L] [LieAlgebra.IsKilling ℝ L] :
    LieAlgebra.derivedSeries ℝ L 1 = ⊤ := by
  let I := LieAlgebra.derivedSeries ℝ L 1
  have hcompl : IsCompl I I.killingCompl := I.isCompl_killingCompl
  have : IsLieAbelian I.killingCompl := by
    constructor
    intro x y
    ext
    have h1 : ⁅(x : L), (y : L)⁆ ∈ I :=
      LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    have h2 : ⁅(x : L), (y : L)⁆ ∈ I.killingCompl := I.killingCompl.lie_mem y.2
    have h3 : ⁅(x : L), (y : L)⁆ ∈ I ⊓ I.killingCompl := ⟨h1, h2⟩
    rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at h3
    exact h3
  have hbot : I.killingCompl = ⊥ := LieAlgebra.IsKilling.ideal_eq_bot_of_isLieAbelian _
  rw [hbot] at hcompl
  have htop : I ⊔ ⊥ = ⊤ := hcompl.codisjoint.eq_top
  simpa [I] using htop

lemma isKilling_complexification_of_neg_def {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [Module.Finite ℝ L] (hneg : ∀ x : L, x ≠ 0 → killingForm ℝ L x x < 0) :
    LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] L) where
  killingCompl_top_eq_bot := by
    rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_bot]
    set u := reMap L x
    set v := imMap L x
    have hdecomp : x = (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v := tmul_decomp x
    have hpair : ∀ w : L, killingForm ℝ L w u = 0 ∧ killingForm ℝ L w v = 0 := by
      intro w
      have h0 : killingForm ℂ (ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] w) x = 0 :=
        (LieIdeal.mem_killingCompl ℂ (ℂ ⊗[ℝ] L) ⊤).mp hx _ (LieSubmodule.mem_top _)
      rw [hdecomp, map_add] at h0
      simp only [killingForm, LieModule.traceForm_baseChange,
        LinearMap.BilinForm.baseChange_tmul, one_mul, Complex.real_smul] at h0
      have hre := congr_arg Complex.re h0
      have him := congr_arg Complex.im h0
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.zero_re, Complex.zero_im, mul_one, mul_zero, sub_zero, add_zero, zero_add] at hre him
      exact ⟨hre, him⟩
    have hu : u = 0 := by
      by_contra hu0
      linarith [hneg u hu0, (hpair u).1]
    have hv : v = 0 := by
      by_contra hv0
      linarith [hneg v hv0, (hpair v).2]
    rw [hdecomp, hu, hv]
    simp

lemma no_compact_levi_real_form
    (g₀ : Type) [LieRing g₀] [LieAlgebra ℝ g₀] (s₀ : LieSubalgebra ℝ g₀)
    (e : (ℂ ⊗[ℝ] g₀) ≃ₗ⁅ℂ⁆ G)
    (hlevi : IsLeviSubalgebra ℝ g₀ s₀)
    (hneg : ∀ x : s₀, x ≠ 0 → killingForm ℝ s₀ x x < 0) : False := by
  have : Module.Finite ℂ (ℂ ⊗[ℝ] g₀) := Module.Finite.equiv e.toLinearEquiv.symm
  have : Module.Finite ℝ g₀ := finite_of_finite_complexification
  have hg₀_dim : Module.finrank ℝ g₀ = 5 := by
    rw [← finrank_complexification, e.toLinearEquiv.finrank_eq, finrank_G]
  set r₀ : LieIdeal ℝ g₀ := LieAlgebra.radical ℝ g₀
  have : Module.Finite ℝ r₀ := inferInstance
  have : Module.Finite ℝ s₀ := inferInstance
  have : LieAlgebra.IsKilling ℝ s₀ := isKilling_of_neg_def hneg
  have : LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] s₀) := isKilling_complexification_of_neg_def hneg
  have : LieAlgebra.HasTrivialRadical ℂ (ℂ ⊗[ℝ] s₀) := inferInstance
  -- Step 1: e(r₀.baseChange ℂ) ≤ radG, so finrank ℝ r₀ ≤ 2.
  have hr₀_bc_solv : LieAlgebra.IsSolvable (r₀.baseChange ℂ) := by
    obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable ℝ r₀
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
    refine LieAlgebra.IsSolvable.mk (R := ℂ) (k := k) ?_
    rw [LieIdeal.derivedSeries_eq_bot_iff, LieAlgebra.derivedSeriesOfIdeal_baseChange, hk,
      LieSubmodule.baseChange_bot]
  let I_map : LieIdeal ℂ G := LieIdeal.map e.toLieHom (r₀.baseChange ℂ)
  have hr₀_map_le : I_map ≤ radG := by
    rw [← radical_G_eq]
    have : LieAlgebra.IsSolvable (r₀.baseChange ℂ) := hr₀_bc_solv
    exact le_sSup (isSolvable_map_of_surjective e.surjective (r₀.baseChange ℂ))
  have hI_map_sub : I_map.toSubmodule =
      (r₀.baseChange ℂ).toSubmodule.map e.toLinearEquiv.toLinearMap :=
    LieIdeal.coe_map_of_surjective e.surjective
  have hr₀_map_finrank : Module.finrank ℂ I_map = Module.finrank ℝ r₀ := by
    change Module.finrank ℂ I_map.toSubmodule = Module.finrank ℝ r₀.toSubmodule
    rw [hI_map_sub, LinearEquiv.finrank_map_eq, ← finrank_baseChange_eq r₀.toSubmodule]
    rfl
  have hr₀_le : Module.finrank ℝ r₀ ≤ 2 := by
    rw [← hr₀_map_finrank, ← finrank_radG]
    exact Submodule.finrank_mono hr₀_map_le
  -- Step 2: q : ℂ ⊗[ℝ] s₀ →ₗ⁅ℂ⁆ leviG is injective, so finrank ℝ s₀ ≤ 3.
  let incl_s : (ℂ ⊗[ℝ] s₀) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g₀) := baseChangeLieHom s₀.incl
  have hincl_inj : Function.Injective incl_s :=
    baseChangeLieHom_injective Subtype.val_injective
  let q : (ℂ ⊗[ℝ] s₀) →ₗ⁅ℂ⁆ leviG := projLevi.comp (e.toLieHom.comp incl_s)
  have hq_ker_bot : q.ker = ⊥ := by
    have : LieAlgebra.IsSolvable q.ker := by
      let intoRad : q.ker →ₗ⁅ℂ⁆ radG :=
        { toFun := fun x =>
            ⟨e (incl_s x.1), by
              rw [← projLevi_ker_eq_radG, LieHom.mem_ker]
              exact x.2⟩
          map_add' := fun _ _ => by ext : 1; simp
          map_smul' := fun _ _ => by ext : 1; simp
          map_lie' := fun {_ _} => by
            apply Subtype.ext
            change e (incl_s ⁅_, _⁆) = ⁅e (incl_s _), e (incl_s _)⁆
            rw [LieHom.map_lie, LieEquiv.map_lie] }
      have hintoRad_inj : Function.Injective intoRad := by
        intro x y hxy
        ext1
        exact hincl_inj (e.injective (congr_arg Subtype.val hxy))
      exact hintoRad_inj.lieAlgebra_isSolvable
    exact LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable q.ker
  have hq_inj : Function.Injective q := by
    rwa [← LieHom.ker_eq_bot]
  have hs₀_le : Module.finrank ℝ s₀ ≤ 3 := by
    rw [← finrank_complexification, ← finrank_leviG]
    exact LinearMap.finrank_le_finrank_of_injective (f := q.toLinearMap) hq_inj
  -- Step 3: Dimension count gives finrank ℝ r₀ = 2, finrank ℝ s₀ = 3, and I_map = radG.
  have hsum : Module.finrank ℝ r₀ + Module.finrank ℝ s₀ = 5 := by
    rw [← hg₀_dim]
    exact Submodule.finrank_add_eq_of_isCompl hlevi.2
  have hr₀_dim : Module.finrank ℝ r₀ = 2 := by omega
  have hs₀_dim : Module.finrank ℝ s₀ = 3 := by omega
  have hr₀_map_eq : I_map = radG := by
    apply LieSubmodule.toSubmodule_injective
    apply Submodule.eq_of_le_of_finrank_eq hr₀_map_le
    change Module.finrank ℂ I_map = Module.finrank ℂ radG
    rw [hr₀_map_finrank, hr₀_dim, finrank_radG]
  -- Step 4: Adjoint representation φ : s₀ →ₗ⁅ℝ⁆ End ℝ r₀ is faithful and trace-free.
  let φ : s₀ →ₗ⁅ℝ⁆ Module.End ℝ r₀ := LieModule.toEnd ℝ s₀ r₀
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hcomm_r₀ : ∀ y : r₀, ⁅(x : g₀), (y : g₀)⁆ = 0 := by
      intro y
      have hxy := LinearMap.congr_fun hx y
      exact congr_arg Subtype.val hxy
    have hcomm_bc : ∀ w ∈ r₀.baseChange ℂ, ⁅(1 : ℂ) ⊗ₜ[ℝ] (x : g₀), w⁆ = 0 := by
      intro w hw
      rw [tmul_decomp w, LieRing.lie_add]
      have hre := (reMap_imMap_mem_of_mem_baseChange hw).1
      have him := (reMap_imMap_mem_of_mem_baseChange hw).2
      simp [hcomm_r₀ ⟨reMap g₀ w, hre⟩, hcomm_r₀ ⟨imMap g₀ w, him⟩]
    have hcomm_radG : ∀ z ∈ radG, ⁅e ((1 : ℂ) ⊗ₜ[ℝ] (x : g₀)), z⁆ = 0 := by
      intro z hz
      rw [← hr₀_map_eq] at hz
      obtain ⟨w, rfl⟩ := LieIdeal.mem_map_of_surjective e.surjective hz
      change ⁅e ((1 : ℂ) ⊗ₜ[ℝ] (x : g₀)), e w.1⁆ = 0
      rw [← e.map_lie, hcomm_bc w.1 w.2, map_zero]
    have hx_in_radG : e ((1 : ℂ) ⊗ₜ[ℝ] (x : g₀)) ∈ radG :=
      centralizer_radG _ hcomm_radG
    rw [← hr₀_map_eq] at hx_in_radG
    obtain ⟨w, hwe⟩ := LieIdeal.mem_map_of_surjective e.surjective hx_in_radG
    have h1x : (1 : ℂ) ⊗ₜ[ℝ] (x : g₀) ∈ (r₀.toSubmodule).baseChange ℂ := by
      have : w.1 = (1 : ℂ) ⊗ₜ[ℝ] (x : g₀) := e.injective hwe
      rw [← this]
      exact w.2
    have hx_in_r₀ : (x : g₀) ∈ r₀.toSubmodule := mem_of_one_tmul_mem_baseChange h1x
    have hx_zero : (x : g₀) = 0 := by
      have hmem : (x : g₀) ∈ r₀.toSubmodule ⊓ s₀.toSubmodule := ⟨hx_in_r₀, x.2⟩
      rwa [hlevi.2.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hx_zero
  have hφ_trace : ∀ x : s₀, LinearMap.trace ℝ r₀ (φ x) = 0 := by
    intro x
    have hx_lcs : x ∈ LieModule.lowerCentralSeries ℝ s₀ s₀ 1 := by
      have htop : LieAlgebra.derivedSeries ℝ s₀ 1 = ⊤ := derivedSeries_one_eq_top_of_isKilling
      have heq : LieModule.lowerCentralSeries ℝ s₀ s₀ 1 = LieAlgebra.derivedSeries ℝ s₀ 1 := by
        simp [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
      rw [heq, htop]
      exact LieSubmodule.mem_top x
    exact LieModule.trace_toEnd_eq_zero_of_mem_lcs ℝ s₀ r₀ (le_refl 1) hx_lcs
  -- Step 5: Promote φ to a Lie isomorphism e_sl : s₀ ≃ₗ⁅ℝ⁆ Sl2R.
  let br : Module.Basis (Fin 2) ℝ r₀ := Module.finBasisOfFinrankEq ℝ r₀ hr₀_dim
  let toMat : Module.End ℝ r₀ ≃ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℝ :=
    br.equivFun.lieConj.trans lieEquivMatrix'
  let ψ : s₀ →ₗ⁅ℝ⁆ Sl2R :=
    { toFun := fun x =>
        ⟨toMat (φ x), by
          change Matrix.trace (toMat (φ x)) = 0
          have htr : Matrix.trace (toMat (φ x)) = LinearMap.trace ℝ r₀ (φ x) := by
            change Matrix.trace (LinearMap.toMatrix' (br.equivFun.conj (φ x))) = _
            rw [← LinearMap.toMatrix_eq_toMatrix',
              ← LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 2)),
              LinearMap.trace_conj']
          rw [htr, hφ_trace x]⟩
      map_add' := fun _ _ => by ext : 1; simp
      map_smul' := fun _ _ => by ext : 1; simp
      map_lie' := fun {x y} => by
        apply Subtype.ext
        change toMat (φ ⁅x, y⁆) = ⁅toMat (φ x), toMat (φ y)⁆
        rw [LieHom.map_lie, LieEquiv.map_lie] }
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    exact hφ_inj (toMat.injective (congr_arg Subtype.val hxy))
  have hψ_surj : Function.Surjective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hs₀_dim.trans finrank_Sl2R.symm)).mp hψ_inj
  let e_sl : s₀ ≃ₗ⁅ℝ⁆ Sl2R := LieEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  -- Step 6: Contradict negative definiteness of the Killing form using slH.
  let x : s₀ := e_sl.symm slH
  have hx0 : x ≠ 0 := by
    intro hx
    apply slH_ne_zero
    have := congr_arg e_sl hx
    simpa [x] using this
  have hkf : killingForm ℝ s₀ x x = 8 := by
    rw [← LieAlgebra.killingForm_of_equiv_apply e_sl x x]
    simp [x, killingForm_slH]
  linarith [hneg x hx0]

end MainDisproof

end

end OMA.P433132

open OMA.P433132 OMA.S_mo_433132 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433132.main) := by
  intro h
  obtain ⟨g₀, hring, halg, s₀, ⟨e⟩, hlevi, ⟨_, hneg⟩⟩ :=
    h G leviG not_isSemisimple_G isLevi_G hasRealForm_G
  let _ := hring
  let _ := halg
  exact no_compact_levi_real_form g₀ s₀ e hlevi hneg
