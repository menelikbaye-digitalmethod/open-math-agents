import Mathlib

/-!
# Noncommutative Fredholm operators

Source: https://mathoverflow.net/questions/324372

Let `A` be a unital C*-algebra and `F : H_A → H_A` a Fredholm operator on the standard Hilbert
`A`-module `H_A := l^2(A)`. Is it true that `ker(F)` and `coker(F)` are finitely generated Hilbert
`A`-modules?

## Formalization

* `StdHilbertModule A` is the standard right Hilbert `A`-module `H_A = l^2(A)` of sequences
  `x : ℕ → A` such that `∑' n, star (x n) * x n` converges unconditionally in norm in `A`,
  equipped with `stdInner x y = ∑' n, star (x n) * y n` and norm `stdNorm x = √‖stdInner x x‖`.
* `AdjointableOp A` is a bounded `ℂ`-linear and right `A`-linear operator `F : H_A → H_A`
  admitting an adjoint `G : H_A → H_A` with `stdInner (F x) y = stdInner x (G y)`.
* `IsCompactOp T` states that `T` lies in the operator-norm closure of the finite-rank
  operators `x ↦ ∑ i, u_i • stdInner v_i x`.
* `IsFredholmOp F` is the Mishchenko-Fomenko condition that `F` is invertible modulo compact
  operators, i.e., there exists `G : AdjointableOp A` with `G ∘ F - id` and `F ∘ G - id` compact.
* `IsFinGenHilbertModule A M` asserts that a right `A`-module `M` (with compatible `ℂ`-module
  structure) is finitely generated over `A` and admits a complete `A`-valued inner product
  compatible with its `ℂ`-linear and right `A`-linear structure.
-/

namespace OMA.S_mo_324372

section
variable (A : Type) [CStarAlgebra A]

/-- The standard Hilbert `A`-module `l^2(A)` as a `ℂ`-submodule of `ℕ → A`. -/
noncomputable def stdHilbertSubmodule : Submodule ℂ (ℕ → A) where
  carrier := { x | Summable (fun n : ℕ => star (x n) * x n) }
  zero_mem' := by simp
  smul_mem' c x hx := by
    change Summable (fun n : ℕ => star ((c • x) n) * (c • x) n)
    have h : (fun n : ℕ => star ((c • x) n) * (c • x) n) =
        fun n => (star c * c) • (star (x n) * x n) := by
      ext n
      simp [star_smul, smul_smul, mul_comm]
    rw [h]
    exact hx.const_smul (star c * c)
  add_mem' {x y} hx hy := by
    change Summable (fun n : ℕ => star (x n) * x n) at hx
    change Summable (fun n : ℕ => star (y n) * y n) at hy
    change Summable (fun n : ℕ => star (x n + y n) * (x n + y n))
    let : PartialOrder A := CStarAlgebra.spectralOrder A
    have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_vanishing_norm] at hx hy ⊢
    intro ε hε
    obtain ⟨sx, hsx⟩ := hx (ε / 4) (by linarith)
    obtain ⟨sy, hsy⟩ := hy (ε / 4) (by linarith)
    refine ⟨sx ∪ sy, fun t ht => ?_⟩
    have htx : Disjoint t sx := (Finset.disjoint_union_right.mp ht).1
    have hty : Disjoint t sy := (Finset.disjoint_union_right.mp ht).2
    have hbound : ∀ n : ℕ,
        star (x n + y n) * (x n + y n) ≤ 2 • (star (x n) * x n + star (y n) * y n) := by
      intro n
      have h0 : 0 ≤ star (x n - y n) * (x n - y n) := star_mul_self_nonneg _
      have h1 : star (x n - y n) * (x n - y n) =
          star (x n) * x n - star (x n) * y n - star (y n) * x n + star (y n) * y n := by
        simp only [star_sub, sub_mul, mul_sub]
        abel
      have h2 : star (x n + y n) * (x n + y n) =
          star (x n) * x n + star (x n) * y n + star (y n) * x n + star (y n) * y n := by
        simp only [star_add, add_mul, mul_add]
        abel
      have hsum : star (x n + y n) * (x n + y n) + star (x n - y n) * (x n - y n) =
          2 • (star (x n) * x n + star (y n) * y n) := by
        rw [h1, h2, two_smul]
        abel
      rw [← hsum]
      exact le_add_of_nonneg_right h0
    have hnonneg : 0 ≤ ∑ n ∈ t, star (x n + y n) * (x n + y n) :=
      Finset.sum_nonneg (fun n _ => star_mul_self_nonneg _)
    have hle : ∑ n ∈ t, star (x n + y n) * (x n + y n) ≤
        2 • (∑ n ∈ t, star (x n) * x n + ∑ n ∈ t, star (y n) * y n) := by
      calc ∑ n ∈ t, star (x n + y n) * (x n + y n)
          ≤ ∑ n ∈ t, (2 : ℕ) • (star (x n) * x n + star (y n) * y n) :=
            Finset.sum_le_sum (fun n _ => hbound n)
        _ = 2 • (∑ n ∈ t, star (x n) * x n + ∑ n ∈ t, star (y n) * y n) := by
            rw [← Finset.smul_sum, Finset.sum_add_distrib]
    have hnorm := CStarAlgebra.norm_le_norm_of_nonneg_of_le hnonneg hle
    have h2 : ‖(2 : ℕ) • (∑ n ∈ t, star (x n) * x n + ∑ n ∈ t, star (y n) * y n)‖ =
        2 * ‖∑ n ∈ t, star (x n) * x n + ∑ n ∈ t, star (y n) * y n‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ 2, norm_smul]
      norm_num
    have hx' := hsx t htx
    have hy' := hsy t hty
    calc ‖∑ n ∈ t, star (x n + y n) * (x n + y n)‖
        ≤ 2 * ‖∑ n ∈ t, star (x n) * x n + ∑ n ∈ t, star (y n) * y n‖ := hnorm.trans_eq h2
      _ ≤ 2 * (‖∑ n ∈ t, star (x n) * x n‖ + ‖∑ n ∈ t, star (y n) * y n‖) := by
          gcongr; exact norm_add_le _ _
      _ < 2 * (ε / 4 + ε / 4) := by gcongr
      _ = ε := by ring

/-- The standard right Hilbert `A`-module `H_A = l^2(A)`. -/
noncomputable abbrev StdHilbertModule := stdHilbertSubmodule A

end

section Instances
variable {A : Type} [CStarAlgebra A]

noncomputable instance : SMul Aᵐᵒᵖ (StdHilbertModule A) where
  smul a x :=
    ⟨fun n => x.1 n * MulOpposite.unop a, by
      change Summable (fun n : ℕ => star (x.1 n * MulOpposite.unop a) * (x.1 n * MulOpposite.unop a))
      have h : (fun n : ℕ => star (x.1 n * MulOpposite.unop a) * (x.1 n * MulOpposite.unop a)) =
          fun n => star (MulOpposite.unop a) * (star (x.1 n) * x.1 n) * MulOpposite.unop a := by
        ext n
        simp [mul_assoc]
      rw [h]
      exact ((x.2.mul_left (star (MulOpposite.unop a))).mul_right (MulOpposite.unop a))⟩

noncomputable instance : Module Aᵐᵒᵖ (StdHilbertModule A) where
  one_smul x := Subtype.ext (by funext n; change x.1 n * 1 = x.1 n; simp)
  mul_smul a b x := Subtype.ext (by
    funext n
    change x.1 n * MulOpposite.unop (a * b) = (x.1 n * MulOpposite.unop b) * MulOpposite.unop a
    simp [mul_assoc])
  smul_zero a := Subtype.ext (by funext n; change (0 : A) * MulOpposite.unop a = 0; simp)
  smul_add a x y := Subtype.ext (by
    funext n
    change (x.1 n + y.1 n) * MulOpposite.unop a =
      x.1 n * MulOpposite.unop a + y.1 n * MulOpposite.unop a
    simp [add_mul])
  add_smul a b x := Subtype.ext (by
    funext n
    change x.1 n * MulOpposite.unop (a + b) =
      x.1 n * MulOpposite.unop a + x.1 n * MulOpposite.unop b
    simp [mul_add])
  zero_smul x := Subtype.ext (by funext n; change x.1 n * 0 = 0; simp)

instance : SMulCommClass ℂ Aᵐᵒᵖ (StdHilbertModule A) where
  smul_comm c a x := Subtype.ext (by
    funext n
    change c • (x.1 n * MulOpposite.unop a) = (c • x.1 n) * MulOpposite.unop a
    simp)

instance : IsScalarTower ℂ Aᵐᵒᵖ (StdHilbertModule A) where
  smul_assoc c a x := Subtype.ext (by
    funext n
    change x.1 n * MulOpposite.unop (c • a) = c • (x.1 n * MulOpposite.unop a)
    simp)

/-- The `A`-valued inner product on `StdHilbertModule A`. -/
noncomputable def stdInner (x y : StdHilbertModule A) : A :=
  ∑' n : ℕ, star (x.1 n) * y.1 n

/-- The Hilbert `A`-module norm on `StdHilbertModule A`. -/
noncomputable def stdNorm (x : StdHilbertModule A) : ℝ :=
  √‖stdInner x x‖

/-- An adjointable bounded `A`-linear operator on `StdHilbertModule A`. -/
structure AdjointableOp (A : Type) [CStarAlgebra A] where
  toFun : StdHilbertModule A → StdHilbertModule A
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul_complex' : ∀ (c : ℂ) x, toFun (c • x) = c • toFun x
  map_smul_alg' : ∀ (a : Aᵐᵒᵖ) x, toFun (a • x) = a • toFun x
  bounded' : ∃ C : ℝ, ∀ x, stdNorm (toFun x) ≤ C * stdNorm x
  adjoint' : ∃ G : StdHilbertModule A → StdHilbertModule A,
    ∀ x y, stdInner (toFun x) y = stdInner x (G y)

instance : CoeFun (AdjointableOp A) (fun _ => StdHilbertModule A → StdHilbertModule A) where
  coe := AdjointableOp.toFun

/-- The right `A`-linear map underlying an `AdjointableOp`. -/
noncomputable def AdjointableOp.toAlgLinearMap (F : AdjointableOp A) :
    StdHilbertModule A →ₗ[Aᵐᵒᵖ] StdHilbertModule A where
  toFun := F
  map_add' := F.map_add'
  map_smul' := F.map_smul_alg'

/-- An operator on `StdHilbertModule A` is compact if it lies in the operator-norm closure of
finite sums of rank-one operators `x ↦ u • ⟪v, x⟫`. -/
def IsCompactOp (T : StdHilbertModule A → StdHilbertModule A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (u v : Fin k → StdHilbertModule A),
    ∀ x : StdHilbertModule A,
      stdNorm (T x - ∑ i : Fin k, MulOpposite.op (stdInner (v i) x) • u i) ≤ ε * stdNorm x

/-- A Mishchenko-Fomenko Fredholm operator on `StdHilbertModule A`: an adjointable operator
that is invertible modulo compact operators. -/
def IsFredholmOp (F : AdjointableOp A) : Prop :=
  ∃ G : AdjointableOp A,
    IsCompactOp (fun x => G (F x) - x) ∧ IsCompactOp (fun x => F (G x) - x)

/-- The kernel of `F` as a right `A`-submodule of `StdHilbertModule A`. -/
noncomputable def kerSubmodule (F : AdjointableOp A) : Submodule Aᵐᵒᵖ (StdHilbertModule A) :=
  LinearMap.ker F.toAlgLinearMap

/-- The range of `F` as a right `A`-submodule of `StdHilbertModule A`. -/
noncomputable def rangeSubmodule (F : AdjointableOp A) : Submodule Aᵐᵒᵖ (StdHilbertModule A) :=
  LinearMap.range F.toAlgLinearMap

/-- The cokernel `H_A / ran(F)` as a right `A`-module. -/
abbrev cokerModule (F : AdjointableOp A) :=
  StdHilbertModule A ⧸ rangeSubmodule F

noncomputable instance (F : AdjointableOp A) : Module ℂ (kerSubmodule F) where
  smul c x := ⟨c • x.1, by
    change F (c • x.1) = 0
    rw [F.map_smul_complex']
    have hx : F x.1 = 0 := x.2
    rw [hx, smul_zero]⟩
  one_smul x := Subtype.ext (one_smul ℂ x.1)
  mul_smul c d x := Subtype.ext (mul_smul c d x.1)
  smul_zero c := Subtype.ext (smul_zero c)
  smul_add c x y := Subtype.ext (smul_add c x.1 y.1)
  add_smul c d x := Subtype.ext (add_smul c d x.1)
  zero_smul x := Subtype.ext (zero_smul ℂ x.1)

/-- A complete `A`-valued inner product structure making a right `A`-module `M` (with compatible
`ℂ`-vector space structure) into a Hilbert `A`-module. -/
structure HilbertModuleStruct (A M : Type) [CStarAlgebra A]
    [AddCommGroup M] [Module ℂ M] [Module Aᵐᵒᵖ M] where
  inner : M → M → A
  inner_add_right : ∀ x y z, inner x (y + z) = inner x y + inner x z
  inner_smul_right_complex : ∀ (c : ℂ) x y, inner x (c • y) = c • inner x y
  inner_smul_right_alg : ∀ (a : A) x y, inner x (MulOpposite.op a • y) = inner x y * a
  star_inner : ∀ x y, star (inner x y) = inner y x
  inner_self_nonneg : ∀ x, @LE.le A (CStarAlgebra.spectralOrder A).toLE 0 (inner x x)
  inner_self_eq_zero : ∀ x, inner x x = 0 → x = 0
  complete : ∀ s : ℕ → M,
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, √‖inner (s m - s n) (s m - s n)‖ < ε) →
    ∃ l : M, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, √‖inner (s n - l) (s n - l)‖ < ε

/-- `M` is a finitely generated Hilbert `A`-module. -/
def IsFinGenHilbertModule (A M : Type) [CStarAlgebra A]
    [AddCommGroup M] [Module ℂ M] [Module Aᵐᵒᵖ M] : Prop :=
  Module.Finite Aᵐᵒᵖ M ∧ Nonempty (HilbertModuleStruct A M)

end Instances

/-- **MathOverflow #324372**: Is it true that for every unital C*-algebra `A` and every
Fredholm operator `F : H_A → H_A` on `H_A = l^2(A)`, `ker(F)` and `coker(F)` are finitely
generated Hilbert `A`-modules? -/
theorem main : ∀ (A : Type) [CStarAlgebra A] (F : AdjointableOp A),
    IsFredholmOp F →
    IsFinGenHilbertModule A (kerSubmodule F) ∧ IsFinGenHilbertModule A (cokerModule F) := by
  sorry

end OMA.S_mo_324372
