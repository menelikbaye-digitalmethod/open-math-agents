import Mathlib

/-!
# Tensor product of modules over twisted differential operators

Source: https://mathoverflow.net/questions/376879
Credit: @LewisCrabtree

Let `R` be a commutative algebra over `ℂ` and `N` an `R`-module. Grothendieck's algebra `D(N)`
of differential operators `N → N` is defined inductively by `D_{-1}(N) = {0}` and
`D_n(N) ⊆ End_ℂ(N)` consisting of `ℂ`-linear endomorphisms `d : N → N` such that
`[d, f] ∈ D_{n-1}(N)` for every `f ∈ R`, with `D(N) = ⋃_{n ≥ 0} D_n(N)`.
Given two `R`-modules `N₁, N₂` and modules `M₁, M₂` over `D(N₁), D(N₂)` respectively, is it
true in this generality that the tensor product `M₁ ⊗_R M₂` is a module over `D(N₁ ⊗_R N₂)`?

This is the only ask. There are no posted answers and no comments (checked on 2026-11-29).

Translation notes:
* `R` is taken to be a commutative `ℂ`-algebra so that the `R`-module tensor products
  `N₁ ⊗_R N₂` and `M₁ ⊗_R M₂` and the canonical map `R → D_0(N) ⊆ D(N)` are well-defined.
* `D(N)` (`diffOp R N`) is the `ℂ`-subalgebra of `Module.End ℂ N` of operators of finite
  Grothendieck order (`∃ n : ℕ, IsDiffOpLe R n d`, where order `0` means `[d, f] = 0` for all `f ∈ R`,
  matching `D_{-1}(N) = {0}`).
* Each `Mᵢ` is a `ℂ`-linear module over `D(Nᵢ)` whose `R`-module structure used to form `M₁ ⊗_R M₂`
  is the restriction along `toDiffOp R Nᵢ : R →ₐ[ℂ] D(Nᵢ)`.
* `main` states the affirmative answer: `M₁ ⊗_R M₂` admits a `ℂ`-linear `D(N₁ ⊗_R N₂)`-module
  structure (weakening compatibility in the conclusion to `ℂ`-linearity makes a disproof stronger,
  ruling out any `ℂ`-linear `D(N₁ ⊗_R N₂)`-module structure and hence also any `R`-compatible one).
-/

namespace OMA.S_mo_376879

open scoped TensorProduct

/-- Multiplication by `f ∈ R` viewed as a `ℂ`-linear endomorphism of `N`. -/
def mulBy (R : Type*) [CommRing R] [Algebra ℂ R]
    (N : Type*) [AddCommGroup N] [Module ℂ N] [Module R N] [IsScalarTower ℂ R N]
    (f : R) : Module.End ℂ N where
  toFun x := f • x
  map_add' x y := smul_add f x y
  map_smul' c x := by
    change f • (c • x) = c • (f • x)
    rw [← algebraMap_smul R c x, smul_smul, mul_comm, ← smul_smul, algebraMap_smul]

/-- The commutator `[d, f] = d ∘ f - f ∘ d` in `End_ℂ(N)`. -/
def opComm (R : Type*) [CommRing R] [Algebra ℂ R]
    {N : Type*} [AddCommGroup N] [Module ℂ N] [Module R N] [IsScalarTower ℂ R N]
    (d : Module.End ℂ N) (f : R) : Module.End ℂ N :=
  d * mulBy R N f - mulBy R N f * d

/-- Grothendieck differential operators of order at most `n`:
`D_{-1}(N) = {0}` and `d ∈ D_n(N)` iff `[d, f] ∈ D_{n-1}(N)` for all `f ∈ R`. -/
def IsDiffOpLe (R : Type*) [CommRing R] [Algebra ℂ R]
    {N : Type*} [AddCommGroup N] [Module ℂ N] [Module R N] [IsScalarTower ℂ R N] :
    ℕ → Module.End ℂ N → Prop
  | 0, d => ∀ f : R, opComm R d f = 0
  | n + 1, d => ∀ f : R, IsDiffOpLe R n (opComm R d f)

/-- The `ℂ`-algebra `D(N)` of Grothendieck differential operators on an `R`-module `N`. -/
def diffOp (R : Type*) [CommRing R] [Algebra ℂ R]
    (N : Type*) [AddCommGroup N] [Module ℂ N] [Module R N] [IsScalarTower ℂ R N] :
    Subalgebra ℂ (Module.End ℂ N) where
  carrier := {d | ∃ n : ℕ, IsDiffOpLe R n d}
  zero_mem' := ⟨0, fun f => by simp [opComm]⟩
  algebraMap_mem' c := ⟨0, fun f => by
    simp only [opComm, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, sub_self]⟩
  add_mem' := by
    have hzero : ∀ n : ℕ, IsDiffOpLe R (N := N) n 0 := by
      intro n
      induction n with
      | zero => intro f; simp [opComm]
      | succ k ih =>
        intro f
        simpa [opComm] using ih
    have hmono : ∀ m n : ℕ, m ≤ n → ∀ d,
        IsDiffOpLe R (N := N) m d → IsDiffOpLe R (N := N) n d := by
      intro m
      induction m with
      | zero =>
        intro n _ d hd
        cases n with
        | zero => exact hd
        | succ k =>
          intro f
          rw [hd f]
          exact hzero k
      | succ m ih =>
        intro n hmn d hd
        cases n with
        | zero => omega
        | succ k =>
          intro f
          exact ih k (Nat.le_of_succ_le_succ hmn) (opComm R d f) (hd f)
    have hadd : ∀ n d₁ d₂,
        IsDiffOpLe R (N := N) n d₁ → IsDiffOpLe R (N := N) n d₂ →
          IsDiffOpLe R (N := N) n (d₁ + d₂) := by
      intro n
      induction n with
      | zero =>
        intro d₁ d₂ h1 h2 f
        have hcomm : opComm R (d₁ + d₂) f = opComm R d₁ f + opComm R d₂ f := by
          simp only [opComm, add_mul, mul_add]
          abel
        rw [hcomm, h1 f, h2 f, add_zero]
      | succ k ih =>
        intro d₁ d₂ h1 h2 f
        have hcomm : opComm R (d₁ + d₂) f = opComm R d₁ f + opComm R d₂ f := by
          simp only [opComm, add_mul, mul_add]
          abel
        rw [hcomm]
        exact ih _ _ (h1 f) (h2 f)
    rintro d₁ d₂ ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, hadd (max m n) d₁ d₂ (hmono m (max m n) (le_max_left m n) d₁ hm)
      (hmono n (max m n) (le_max_right m n) d₂ hn)⟩
  mul_mem' := by
    have hzero : ∀ n : ℕ, IsDiffOpLe R (N := N) n 0 := by
      intro n
      induction n with
      | zero => intro f; simp [opComm]
      | succ k ih =>
        intro f
        simpa [opComm] using ih
    have hadd : ∀ n d₁ d₂,
        IsDiffOpLe R (N := N) n d₁ → IsDiffOpLe R (N := N) n d₂ →
          IsDiffOpLe R (N := N) n (d₁ + d₂) := by
      intro n
      induction n with
      | zero =>
        intro d₁ d₂ h1 h2 f
        have hcomm : opComm R (d₁ + d₂) f = opComm R d₁ f + opComm R d₂ f := by
          simp only [opComm, add_mul, mul_add]
          abel
        rw [hcomm, h1 f, h2 f, add_zero]
      | succ k ih =>
        intro d₁ d₂ h1 h2 f
        have hcomm : opComm R (d₁ + d₂) f = opComm R d₁ f + opComm R d₂ f := by
          simp only [opComm, add_mul, mul_add]
          abel
        rw [hcomm]
        exact ih _ _ (h1 f) (h2 f)
    have hmul : ∀ s m n d₁ d₂, m + n = s →
        IsDiffOpLe R (N := N) m d₁ → IsDiffOpLe R (N := N) n d₂ →
          IsDiffOpLe R (N := N) s (d₁ * d₂) := by
      intro s
      induction s with
      | zero =>
        intro m n d₁ d₂ hmn h1 h2 f
        have hm : m = 0 := by omega
        have hn : n = 0 := by omega
        subst hm hn
        have hleib : opComm R (d₁ * d₂) f = d₁ * opComm R d₂ f + opComm R d₁ f * d₂ := by
          simp only [opComm, mul_sub, sub_mul, mul_assoc]
          abel
        rw [hleib, h1 f, h2 f, mul_zero, zero_mul, add_zero]
      | succ s ih =>
        intro m n d₁ d₂ hmn h1 h2 f
        have hleib : opComm R (d₁ * d₂) f = d₁ * opComm R d₂ f + opComm R d₁ f * d₂ := by
          simp only [opComm, mul_sub, sub_mul, mul_assoc]
          abel
        rw [hleib]
        refine hadd s _ _ ?_ ?_
        · cases n with
          | zero =>
            rw [h2 f, mul_zero]
            exact hzero s
          | succ n' =>
            exact ih m n' d₁ (opComm R d₂ f) (by omega) h1 (h2 f)
        · cases m with
          | zero =>
            rw [h1 f, zero_mul]
            exact hzero s
          | succ m' =>
            exact ih m' n (opComm R d₁ f) d₂ (by omega) (h1 f) h2
    rintro d₁ d₂ ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, hmul (m + n) m n d₁ d₂ rfl hm hn⟩

/-- Canonical `ℂ`-algebra map `R → D(N)` sending `f ∈ R` to scalar multiplication by `f`. -/
def toDiffOp (R : Type*) [CommRing R] [Algebra ℂ R]
    (N : Type*) [AddCommGroup N] [Module ℂ N] [Module R N] [IsScalarTower ℂ R N] :
    R →ₐ[ℂ] diffOp R N where
  toFun f := ⟨mulBy R N f, ⟨0, fun g => by
    ext x
    simp only [opComm, LinearMap.sub_apply, Module.End.mul_apply, mulBy, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.zero_apply, smul_smul, mul_comm, sub_self]⟩⟩
  map_one' := by
    ext x
    simp [mulBy]
  map_mul' f g := by
    ext x
    simp [mulBy, mul_smul]
  map_zero' := by
    ext x
    simp [mulBy]
  map_add' f g := by
    ext x
    simp [mulBy, add_smul]
  commutes' c := by
    ext x
    simp [mulBy, algebraMap_smul]

theorem main :
    ∀ (R : Type) [CommRing R] [Algebra ℂ R]
      (N₁ : Type) [AddCommGroup N₁] [Module ℂ N₁] [Module R N₁] [IsScalarTower ℂ R N₁]
      (N₂ : Type) [AddCommGroup N₂] [Module ℂ N₂] [Module R N₂] [IsScalarTower ℂ R N₂]
      (M₁ : Type) [AddCommGroup M₁] [Module ℂ M₁] [Module R M₁] [IsScalarTower ℂ R M₁]
      [Module (diffOp R N₁) M₁] [IsScalarTower ℂ (diffOp R N₁) M₁]
      (_hM₁ : ∀ (r : R) (m : M₁), r • m = toDiffOp R N₁ r • m)
      (M₂ : Type) [AddCommGroup M₂] [Module ℂ M₂] [Module R M₂] [IsScalarTower ℂ R M₂]
      [Module (diffOp R N₂) M₂] [IsScalarTower ℂ (diffOp R N₂) M₂]
      (_hM₂ : ∀ (r : R) (m : M₂), r • m = toDiffOp R N₂ r • m),
      ∃ (inst : Module (diffOp R (N₁ ⊗[R] N₂)) (M₁ ⊗[R] M₂)),
        @IsScalarTower ℂ (diffOp R (N₁ ⊗[R] N₂)) (M₁ ⊗[R] M₂) _ inst.toSMul _ := by
  sorry

end OMA.S_mo_376879
