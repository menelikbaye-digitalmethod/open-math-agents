import Mathlib

/-!
# Elliptic curves over finite fields and 2x2 matrices

Source: https://mathoverflow.net/questions/66802
Credit: @t1c1

For a k-isogeny class C of elliptic curves over a finite field k of order q, with Weil number of
degree > 1 (all classes except f = x ± p^a' for q = p^(2a')), the asker gives a candidate answer:
R(f), the number of k-isomorphism classes of curves in C, equals S(f), the number of SL_2(Z)
conjugacy orbits of integer 2x2 matrices with characteristic polynomial f and positive bottom-left
entry. The asker says explicitly that this range is wider than the ordinary classes. `main` states
that candidate answer for every finite field and every such class.
Encoding: by Tate, an isogeny class is fixed by the characteristic polynomial X^2 - t X + q of
Frobenius, so C is the set of curves with q + 1 - t points. Its minimal polynomial has degree > 1
exactly when t^2 ≠ 4q, and then it equals X^2 - t X + q. Curves are Weierstrass curves with unit
discriminant. Two curves are k-isomorphic when a Mathlib change of variables over k (with u a unit)
takes one to the other.
-/

namespace OMA.S_mo_66802

open Polynomial

/-- Number of `k`-points of `W`: affine solutions of its Weierstrass equation plus the point at
infinity. -/
noncomputable def numPoints {k : Type} [Field k] (W : WeierstrassCurve k) : ℕ :=
  Nat.card {p : k × k // W.toAffine.Equation p.1 p.2} + 1

/-- `W` is an elliptic curve over `k` (unit discriminant) in the isogeny class whose Frobenius has
characteristic polynomial `X ^ 2 - t X + q`, `q = #k`, that is `#W(k) = q + 1 - t`. -/
def InClass (k : Type) [Field k] (t : ℤ) (W : WeierstrassCurve k) : Prop :=
  IsUnit W.Δ ∧ (numPoints W : ℤ) = (Nat.card k : ℤ) + 1 - t

/-- `k`-isomorphism: some change of variables over `k` carries `W` to `W'`. -/
def KIso {k : Type} [Field k] (W W' : WeierstrassCurve k) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange k, C • W = W'

/-- `R(f)`: the number of `k`-isomorphism classes of curves in the isogeny class of trace `t`. -/
noncomputable def R (k : Type) [Field k] (t : ℤ) : ℕ :=
  Nat.card (Quot (fun W W' : {W : WeierstrassCurve k // InClass k t W} => KIso W.1 W'.1))

/-- `S(f)`: the number of `SL_2(ℤ)`-conjugacy orbits of integer `2 × 2` matrices with
characteristic polynomial `X ^ 2 - t X + q` and positive bottom-left entry. -/
noncomputable def S (q t : ℤ) : ℕ :=
  Nat.card (Quot (fun m m' : {m : Matrix (Fin 2) (Fin 2) ℤ //
      m.charpoly = X ^ 2 - C t * X + C q ∧ 0 < m 1 0} =>
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (g : Matrix (Fin 2) (Fin 2) ℤ) * m.1 * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) = m'.1))

theorem main : ∀ (k : Type) [Field k] [Finite k] (t : ℤ), t ^ 2 ≠ 4 * (Nat.card k : ℤ) →
    (∃ W : WeierstrassCurve k, InClass k t W) → R k t = S (Nat.card k) t := by
  sorry

end OMA.S_mo_66802
