import Mathlib

/-!
# Amenability of the multiplicative monoid of a group ring over F_2

Source: https://mathoverflow.net/questions/386507

Question 1 asks whether there exists a finitely generated, torsion-free,
virtually abelian, non-abelian group `G` such that the multiplicative monoid
`R \ {0}` of the group ring `R = F_2[G]` is amenable (either left-amenable or
right-amenable).

Here `F_2` is `ZMod 2`, `R = MonoidAlgebra (ZMod 2) G`, and amenability of a
multiplicative monoid `M` means the existence of a left- or right-translation-
invariant mean on the space of bounded real-valued functions on `M`, i.e., a
positive, normalized, linear functional on `l^infty(M)` invariant under left
or right translations by elements of `M`. Every positive normalized linear
functional on `l^infty(M)` is bounded of norm one, hence lies in the continuous
dual of `l^infty(M)`.
-/

namespace OMA.S_mo_386507

/-- `G` is torsion-free: no non-identity element has finite positive order. -/
def IsTorsionFree (G : Type) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∀ n : ℕ, 0 < n → g ^ n ≠ 1

/-- `G` has an abelian subgroup of finite index. -/
def IsVirtuallyAbelian (G : Type) [Group G] : Prop :=
  ∃ A : Subgroup G, A.FiniteIndex ∧ ∀ x y : A, x * y = y * x

/-- A real-valued function on `M` is bounded (belongs to `l^infty(M)`). -/
def IsBounded {M : Type} (f : M → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : M, |f x| ≤ C

/-- A mean on `l^infty(M)`: a linear, positive, normalized functional on bounded functions. -/
def IsMean {M : Type} (μ : (M → ℝ) → ℝ) : Prop :=
  (∀ f g : M → ℝ, IsBounded f → IsBounded g → ∀ a b : ℝ,
    μ (fun x => a * f x + b * g x) = a * μ f + b * μ g) ∧
  (∀ f : M → ℝ, IsBounded f → (∀ x : M, 0 ≤ f x) → 0 ≤ μ f) ∧
  μ (fun _ => 1) = 1

/-- `μ` is invariant under left translations `x ↦ m * x` on bounded functions. -/
def IsLeftInvariant {M : Type} (mul : M → M → M) (μ : (M → ℝ) → ℝ) : Prop :=
  ∀ (m : M) (f : M → ℝ), IsBounded f → μ (fun x => f (mul m x)) = μ f

/-- `μ` is invariant under right translations `x ↦ x * m` on bounded functions. -/
def IsRightInvariant {M : Type} (mul : M → M → M) (μ : (M → ℝ) → ℝ) : Prop :=
  ∀ (m : M) (f : M → ℝ), IsBounded f → μ (fun x => f (mul x m)) = μ f

/-- Left- or right-amenability of the multiplicative monoid `R \ {0}` of a ring `R`
without zero divisors. -/
def IsAmenableNonzeroMul (R : Type) [Ring R]
    (hnd : ∀ a b : R, a ≠ 0 → b ≠ 0 → a * b ≠ 0) : Prop :=
  let mul : {x : R // x ≠ 0} → {x : R // x ≠ 0} → {x : R // x ≠ 0} :=
    fun a b => ⟨a.1 * b.1, hnd a.1 b.1 a.2 b.2⟩
  ∃ μ : ({x : R // x ≠ 0} → ℝ) → ℝ,
    IsMean μ ∧ (IsLeftInvariant mul μ ∨ IsRightInvariant mul μ)

/-- MathOverflow 386507 (Question 1): existence of a finitely generated, torsion-free,
virtually abelian, non-abelian group `G` whose group ring `F_2[G]` has amenable
multiplicative monoid `F_2[G] \ {0}` (left- or right-amenable). -/
theorem main :
    ∃ (G : Type) (_ : Group G),
      Group.FG G ∧
      IsTorsionFree G ∧
      IsVirtuallyAbelian G ∧
      (¬ ∀ x y : G, x * y = y * x) ∧
      ∃ hnd : ∀ a b : MonoidAlgebra (ZMod 2) G, a ≠ 0 → b ≠ 0 → a * b ≠ 0,
        IsAmenableNonzeroMul (MonoidAlgebra (ZMod 2) G) hnd := by
  sorry

end OMA.S_mo_386507
