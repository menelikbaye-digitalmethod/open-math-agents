import Mathlib

/-!
# Restriction of a power structure to a pre-power structure

Dori Bejleri and Stephen McKean, *Symmetric powers of null motivic Euler
characteristic*, Proposition 7.2. https://arxiv.org/abs/2406.19506

A power structure restricts to a pre-power structure on the series 1 - X^i
for positive i. This gives the geometric series at exponent -1, the prescribed
linear coefficient, additivity in the exponent, and compatibility with substitution.
-/

namespace OMA.S_arxiv_2406_19506

open PowerSeries

abbrev UnitSeries (R : Type*) [Ring R] :=
  { A : PowerSeries R // constantCoeff A = 1 }

noncomputable def oneAddX {R : Type*} [Ring R] : UnitSeries R :=
  ⟨1 + X, by simp⟩

noncomputable def oneSubXPow {R : Type*} [Ring R] (i : ℕ) (hi : i ≠ 0) :
    UnitSeries R :=
  ⟨1 - X ^ i, by simp [hi]⟩

noncomputable def expandSeries {R : Type*} [Ring R] (i : ℕ) (A : PowerSeries R) :
    PowerSeries R :=
  mk fun n => if i ∣ n then coeff (n / i) A else 0

structure PowerStructure (R : Type*) [Ring R] where
  pow : UnitSeries R → R → UnitSeries R
  pow_zero (A) : (pow A 0).val = 1
  pow_one (A) : (pow A 1).val = A.val
  mul_pow (A B : UnitSeries R) (r) :
    (pow ⟨A.val * B.val, by simp [A.property, B.property]⟩ r).val =
      (pow A r).val * (pow B r).val
  pow_add (A) (r s) : (pow A (r + s)).val = (pow A r).val * (pow A s).val
  pow_mul (A) (r s) : (pow A (r * s)).val = (pow (pow A r) s).val
  coeff_one_add_X (r) : coeff 1 (pow oneAddX r).val = r
  pow_expand (A : UnitSeries R) (i : ℕ) (_hi : i ≠ 0) (r) :
    (pow ⟨expandSeries i A.val,
      by simp [expandSeries, coeff_zero_eq_constantCoeff, A.property]⟩ r).val =
        expandSeries i (pow A r).val

theorem main : ∀ {R : Type*} [Ring R] (P : PowerStructure R),
    let F := fun (i : ℕ) (hi : i ≠ 0) (r : R) => (P.pow (oneSubXPow i hi) r).val
    F 1 one_ne_zero (-1) = mk (fun _ => 1) ∧
    (∀ a, coeff 1 (F 1 one_ne_zero (-a)) = a) ∧
    (∀ a b, F 1 one_ne_zero (-(a + b)) = F 1 one_ne_zero (-a) * F 1 one_ne_zero (-b)) ∧
    (∀ i hi a, F i hi a = expandSeries i (F 1 one_ne_zero a)) := by
  sorry

end OMA.S_arxiv_2406_19506
