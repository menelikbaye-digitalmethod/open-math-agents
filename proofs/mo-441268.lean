import OMAStatements.S_mo_441268
import Mathlib

namespace OMA.S_mo_441268

private theorem fullyConcrete_allConstant {K : Type} [Field K] [Derivative K]
    (h : FullyConcrete K) (a : K) : Derivative.apply a = 0 := by
  obtain ⟨p, hc, _, ⟨_, hu, _, _⟩, ha, hm⟩ := h
  have hzero : Derivative.apply (0 : K) = 0 := by
    have h := Derivative.map_add (0 : K) 0
    exact (add_left_cancel (by simpa only [zero_add, add_zero] using h) :
      (0 : K) = Derivative.apply 0).symm
  have hone : Derivative.apply (1 : K) = 0 := by
    have h := Derivative.leibniz (1 : K) 1
    exact (add_left_cancel (by simpa only [one_mul, add_zero] using h) :
      (0 : K) = Derivative.apply 1).symm
  let zero : Constants K := ⟨0, hzero⟩
  let one : Constants K := ⟨1, hone⟩
  have total (b : K) (c : Constants K) : ∃ d, p b c = some d := by
    cases hp : p b c with
    | some d => exact ⟨d, rfl⟩
    | none =>
      obtain ⟨w, _, hw⟩ := hu b c.val
      have agrees (z : K) : Agree (p z) (fun x => (p c.val x).bind (p b)) := by
        intro x d e _ he
        simp [hc, hp] at he
      exact False.elim (zero_ne_one ((hw 0 (agrees 0)).trans (hw 1 (agrees 1)).symm))
  let value (b : K) : Constants K := Classical.choose (total b zero)
  have hv (b : K) : p b zero = some (value b) := Classical.choose_spec (total b zero)
  let ev : K →+* K :=
    { toFun := fun b => (value b).val
      map_zero' := by
        have he : some (value 0) = some zero := (hv 0).symm.trans (hc zero zero)
        exact congrArg Subtype.val (Option.some.inj he)
      map_one' := by
        have he : some (value 1) = some one := (hv 1).symm.trans (hc one zero)
        exact congrArg Subtype.val (Option.some.inj he)
      map_add' := by
        intro x y
        let sum : Constants K := ⟨(value x).val + (value y).val, by
          simp [Derivative.map_add, (value x).property, (value y).property]⟩
        have he := ha x y zero (value (x + y)) sum (hv (x + y)) (by
          simp only [hv, Option.bind_some, Option.map_some]
          rfl)
        exact congrArg Subtype.val he
      map_mul' := by
        intro x y
        let product : Constants K := ⟨(value x).val * (value y).val, by
          simp [Derivative.leibniz, (value x).property, (value y).property]⟩
        have he := hm x y zero (value (x * y)) product (hv (x * y)) (by
          simp only [hv, Option.bind_some, Option.map_some]
          rfl)
        exact congrArg Subtype.val he }
  have hfix : ev (value a).val = ev a := by
    change (value (value a).val).val = (value a).val
    exact congrArg Subtype.val (Option.some.inj
      ((hv (value a).val).symm.trans (hc (value a) zero)))
  have he : (value a).val = a := ev.injective hfix
  exact he ▸ (value a).property

private theorem concrete_allConstant {K : Type} [Field K] [Derivative K]
    (h : Concrete K) (a : K) : Derivative.apply a = 0 := by
  obtain ⟨L, _, _, i, hL, hi, _⟩ := h
  apply i.injective
  rw [map_zero, ← hi]
  exact fullyConcrete_allConstant hL (i a)

open Polynomial in
private noncomputable abbrev polynomialImage := algebraMap ℚ[X] (RatFunc ℚ)

open Polynomial in
private noncomputable def quotientDerivative (p q : ℚ[X]) : RatFunc ℚ :=
  (polynomialImage p.derivative * polynomialImage q -
    polynomialImage p * polynomialImage q.derivative) / polynomialImage q ^ 2

open Polynomial in
private theorem quotientDerivative_scale {p q a : ℚ[X]} (_ : q ≠ 0) (ha : a ≠ 0) :
    quotientDerivative (a * p) (a * q) = quotientDerivative p q := by
  have ha' : polynomialImage a ≠ 0 := RatFunc.algebraMap_ne_zero ha
  simp only [quotientDerivative, derivative_mul, map_add, map_mul]
  rw [show
    (polynomialImage a.derivative * polynomialImage p + polynomialImage a * polynomialImage p.derivative) *
        (polynomialImage a * polynomialImage q) -
      polynomialImage a * polynomialImage p *
        (polynomialImage a.derivative * polynomialImage q + polynomialImage a * polynomialImage q.derivative) =
    polynomialImage a ^ 2 * (polynomialImage p.derivative * polynomialImage q -
      polynomialImage p * polynomialImage q.derivative) by ring]
  rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ ha')]

private noncomputable def derivRat (x : RatFunc ℚ) : RatFunc ℚ :=
  x.liftOn' quotientDerivative @quotientDerivative_scale

open Polynomial in
private theorem derivRat_div (p q : ℚ[X]) :
    derivRat (polynomialImage p / polynomialImage q) = quotientDerivative p q := by
  unfold derivRat
  apply RatFunc.liftOn'_div
  intro r
  simp [quotientDerivative]

open Polynomial in
private theorem derivRat_add (x y : RatFunc ℚ) :
    derivRat (x + y) = derivRat x + derivRat y := by
  induction x using RatFunc.induction_on with
  | f p q hq =>
    induction y using RatFunc.induction_on with
    | f r s hs =>
      have hq' : polynomialImage q ≠ 0 := RatFunc.algebraMap_ne_zero hq
      have hs' : polynomialImage s ≠ 0 := RatFunc.algebraMap_ne_zero hs
      have hsum : polynomialImage p / polynomialImage q + polynomialImage r / polynomialImage s =
          polynomialImage (p * s + q * r) / polynomialImage (q * s) := by
        simpa only [map_mul, map_add] using
          div_add_div (polynomialImage p) (polynomialImage r) hq' hs'
      rw [hsum, derivRat_div (p * s + q * r) (q * s), derivRat_div p q, derivRat_div r s]
      simp only [quotientDerivative, derivative_mul, map_add, map_mul]
      field_simp
      ring

open Polynomial in
private theorem derivRat_mul (x y : RatFunc ℚ) :
    derivRat (x * y) = x * derivRat y + y * derivRat x := by
  induction x using RatFunc.induction_on with
  | f p q hq =>
    induction y using RatFunc.induction_on with
    | f r s hs =>
      have hq' : polynomialImage q ≠ 0 := RatFunc.algebraMap_ne_zero hq
      have hs' : polynomialImage s ≠ 0 := RatFunc.algebraMap_ne_zero hs
      have hmul : (polynomialImage p / polynomialImage q) * (polynomialImage r / polynomialImage s) =
          polynomialImage (p * r) / polynomialImage (q * s) := by
        simpa only [map_mul] using
          div_mul_div_comm (polynomialImage p) (polynomialImage q) (polynomialImage r) (polynomialImage s)
      rw [hmul, derivRat_div (p * r) (q * s), derivRat_div p q, derivRat_div r s]
      simp only [quotientDerivative, derivative_mul, map_add, map_mul]
      field_simp
      ring

private noncomputable instance ratDifferential : Derivative (RatFunc ℚ) :=
  ⟨derivRat, derivRat_add, derivRat_mul⟩

open Polynomial in
private theorem ratFuncCountable : Countable (RatFunc ℚ) := by
  let : Countable ℚ[X] :=
    (AddMonoidAlgebra.coeff_injective.comp Polynomial.toFinsupp_injective).countable
  exact Function.Surjective.countable
    (f := fun p : ℚ[X] × ℚ[X] => RatFunc.mk p.1 p.2)
    (fun x => x.induction_on' (fun p q _ => ⟨(p, q), rfl⟩))

end OMA.S_mo_441268

open OMA.S_mo_441268 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441268.main) := by
  intro h
  let : Countable (RatFunc ℚ) := ratFuncCountable
  let : Infinite (RatFunc ℚ) :=
    Infinite.of_injective (fun n : ℕ => (n : RatFunc ℚ)) Nat.cast_injective
  have hn (n : ℕ) : Derivative.apply (n : RatFunc ℚ) = 0 := by
    change derivRat (n : RatFunc ℚ) = 0
    simpa [quotientDerivative] using derivRat_div (n : ℚ[X]) 1
  let : Infinite (Constants (RatFunc ℚ)) :=
    Infinite.of_injective (fun n : ℕ =>
      (⟨(n : RatFunc ℚ), hn n⟩ : Constants (RatFunc ℚ)))
      (fun _ _ h => Nat.cast_injective (congrArg Subtype.val h))
  have hzero := concrete_allConstant
    (h (RatFunc ℚ) inferInstance inferInstance nonempty_equiv_of_countable)
    (polynomialImage (X : ℚ[X]))
  change derivRat (polynomialImage (X : ℚ[X])) = 0 at hzero
  have hone : derivRat (polynomialImage (X : ℚ[X])) = 1 := by
    simpa [quotientDerivative] using derivRat_div (X : ℚ[X]) 1
  exact one_ne_zero (hone.symm.trans hzero)
