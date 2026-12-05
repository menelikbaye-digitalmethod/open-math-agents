import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Algebra.Exact.Basic
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Is there a composite-order generalization of the homomorphism on Rep(Z/p) giving total dimension of Tate cohomology?

Source: https://mathoverflow.net/questions/291118

For every prime \(p\) and positive exponent \(n\), take the cyclic group of order \(p^n\).
An action on a finite free \(\mathbb Z_p\)-module is specified by the endomorphism \(T\) of a
chosen generator, with \(T^{p^n}=1\). The cyclic Tate complex alternates between \(T-1\)
and the sum of the powers of \(T\) from \(0\) through \(p^n-1\). Its cohomology in degrees
zero and one is finite and \(p\)-primary. The number of elementary cyclic factors of such
a group \(A\) is \(\log_p |A[p]|\), since each nonzero cyclic summand contributes one copy
of \(\mathbb Z/p\mathbb Z\) to the subgroup killed by \(p\).

The question asks whether the sum and the difference of these two counts are unital
Green ring characters, and whether the difference also descends to the Grothendieck ring.
The Green ring laws are expressed on representations by isomorphism invariance, direct
sum additivity, tensor multiplicativity and the value on the trivial rank-one module.
Descent is expressed by additivity on all short exact sequences of these representations.
-/

namespace OMA.S_mo_291118

open scoped TensorProduct

noncomputable section

/-- The norm in the cyclic Tate complex for a chosen generator. -/
def cyclicNorm {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (order : ℕ) (T : Module.End R V) : Module.End R V :=
  ∑ i ∈ Finset.range order, T ^ i

/-- Cohomology at the middle term when the incoming and outgoing maps compose to zero. -/
abbrev middleCohomology {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (incoming outgoing : Module.End R V) :=
  (LinearMap.ker outgoing) ⧸ (LinearMap.range incoming).comap (LinearMap.ker outgoing).subtype

/-- The number of elementary cyclic factors of a finite abelian \(p\)-group. -/
def elementaryFactors (p : ℕ) (A : Type) [AddCommGroup A] : ℕ :=
  Nat.log p (Nat.card { x : A // p • x = 0 })

/-- With the Boolean flag set, use total dimension. Otherwise use super-dimension. -/
def tateDimension (p order : ℕ) [Fact p.Prime] (total : Bool)
    {V : Type} [AddCommGroup V] [Module ℤ_[p] V] (T : Module.End ℤ_[p] V) : ℤ :=
  let even := (elementaryFactors p (middleCohomology (cyclicNorm order T) (T - 1)) : ℤ)
  let odd := (elementaryFactors p (middleCohomology (T - 1) (cyclicNorm order T)) : ℤ)
  if total then even + odd else even - odd

/-- The unital character laws on the split Grothendieck ring of finite free cyclic lattices. -/
def greenRingLaws (p order : ℕ) [Fact p.Prime] (total : Bool) : Prop :=
  tateDimension p order total (1 : Module.End ℤ_[p] ℤ_[p]) = 1 ∧
  (∀ {V W : Type} [AddCommGroup V] [Module ℤ_[p] V] [Module.Free ℤ_[p] V]
      [Module.Finite ℤ_[p] V] [AddCommGroup W] [Module ℤ_[p] W]
      [Module.Free ℤ_[p] W] [Module.Finite ℤ_[p] W]
      (T : Module.End ℤ_[p] V) (S : Module.End ℤ_[p] W),
      T ^ order = 1 → S ^ order = 1 →
      (∀ e : V ≃ₗ[ℤ_[p]] W, e.toLinearMap.comp T = S.comp e.toLinearMap →
        tateDimension p order total T = tateDimension p order total S) ∧
      tateDimension p order total (T.prodMap S) =
        tateDimension p order total T + tateDimension p order total S ∧
      tateDimension p order total (TensorProduct.map T S) =
        tateDimension p order total T * tateDimension p order total S)

/-- Additivity of the super-dimension on exact sequences, without an equivariant splitting. -/
def exactAdditivity (p order : ℕ) [Fact p.Prime] : Prop :=
  ∀ {U V W : Type}
    [AddCommGroup U] [Module ℤ_[p] U] [Module.Free ℤ_[p] U] [Module.Finite ℤ_[p] U]
    [AddCommGroup V] [Module ℤ_[p] V] [Module.Free ℤ_[p] V] [Module.Finite ℤ_[p] V]
    [AddCommGroup W] [Module ℤ_[p] W] [Module.Free ℤ_[p] W] [Module.Finite ℤ_[p] W]
    (T : Module.End ℤ_[p] U) (S : Module.End ℤ_[p] V) (L : Module.End ℤ_[p] W),
    T ^ order = 1 → S ^ order = 1 → L ^ order = 1 →
    ∀ (f : U →ₗ[ℤ_[p]] V) (g : V →ₗ[ℤ_[p]] W),
      f.comp T = S.comp f → g.comp S = L.comp g →
      Function.Injective f → Function.Exact f g → Function.Surjective g →
      tateDimension p order false S =
        tateDimension p order false T + tateDimension p order false L

theorem main : ∀ (p n : ℕ) [Fact p.Prime], 0 < n →
    greenRingLaws p (p ^ n) true ∧ greenRingLaws p (p ^ n) false ∧
      exactAdditivity p (p ^ n) := by sorry

end

end OMA.S_mo_291118
