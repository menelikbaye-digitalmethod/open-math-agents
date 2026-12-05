import OMAReductions.R_OeisA179524_conjecture2_R1
import Mathlib

/-! A square-zero Newton criterion for the common degree-five Frobenius lift.
H1 isolates divisibility of the first error and its invertible derivative.
H2 is the remaining compatibility identity between the two branch errors.
The generic simultaneous Newton bridge is proved below. -/

namespace OMA.R_OeisA179524_conjecture2_R1_H1_R1

open Polynomial
open scoped BigOperators


theorem simultaneous_square_zero_newton {R : Type*} [CommRing R]
    (P Q : R[X]) (x s : R) (hs : s ^ 2 = 0)
    (hdiv : ∃ c : R, P.eval x = s * c)
    (hu : IsUnit (P.derivative.eval x))
    (hcompat : Q.eval x * P.derivative.eval x = P.eval x * Q.derivative.eval x) :
    ∃ e : R, P.eval (x + s * e) = 0 ∧ Q.eval (x + s * e) = 0 := by
  obtain ⟨c, hc⟩ := hdiv
  obtain ⟨u, hu⟩ := hu
  have hi : P.derivative.eval x * (↑(u⁻¹) : R) = 1 := by
    rw [← hu]
    simp
  let e : R := -c * ↑(u⁻¹)
  have ht : (s * e) ^ 2 = 0 := by rw [mul_pow, hs, zero_mul]
  refine ⟨e, ?_, ?_⟩
  · rw [P.eval_add_of_sq_eq_zero x (s * e) ht, hc]
    calc
      s * c + P.derivative.eval x * (s * e) =
          s * c - (P.derivative.eval x * ↑(u⁻¹)) * (s * c) := by dsimp [e]; ring
      _ = 0 := by rw [hi]; ring
  · have hz : P.derivative.eval x * Q.eval (x + s * e) = 0 := by
      rw [Q.eval_add_of_sq_eq_zero x (s * e) ht]
      calc
        P.derivative.eval x * (Q.eval x + Q.derivative.eval x * (s * e)) =
            Q.eval x * P.derivative.eval x -
              (P.eval x * Q.derivative.eval x) * (P.derivative.eval x * ↑(u⁻¹)) := by
                rw [hc]; dsimp [e]; ring
        _ = 0 := by rw [← hcompat, hi]; ring
    calc
      Q.eval (x + s * e) =
          (P.derivative.eval x * ↑(u⁻¹)) * Q.eval (x + s * e) := by rw [hi, one_mul]
      _ = ↑(u⁻¹) * (P.derivative.eval x * Q.eval (x + s * e)) := by ring
      _ = 0 := by rw [hz, mul_zero]

theorem algebra_prime_square_zero (p : ℕ) (R : Type*) [CommRing R]
    [Algebra (ZMod (p ^ 2)) R] : (p : R) ^ 2 = 0 := by
  have h : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (p ^ 2)
  have hm := congrArg (algebraMap (ZMod (p ^ 2)) R) h
  simpa only [map_pow, map_natCast, map_zero] using hm


/-- First-order data for the first branch; no corrected point is assumed. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → 5 < p →
    ∀ (R : Type) [CommRing R] [Algebra (ZMod (p ^ 2)) R] (r a b : R),
  let rise := fun (v : ZMod (p ^ 2)) (j : ℕ) =>
    ∏ i ∈ Finset.range j, ((i : ZMod (p ^ 2)) + 1 + v)
  let per := fun (v : ZMod (p ^ 2)) (z : R) =>
    ∑ j ∈ Finset.range p,
      algebraMap (ZMod (p ^ 2)) R (rise (4 * v) (4 * j) * (rise v j)⁻¹ ^ 4) * z ^ j
  let br := fun (first : Bool) (t : R) =>
    let nd := if first then (t * (t + 4) ^ 5, t + 5) else (t ^ 5 * (t + 4), (t + 5) ^ 5)
    (nd.1 * nd.2, (nd.1 + 64 * nd.2) ^ 2)
  let jac := fun (t : R) =>
    (5 * (t + 4) ^ 4 * (t ^ 2 + 6 * t + 4)) *
      (t * (t + 4) ^ 5 + 64 * (t + 5)) * (64 * (t + 5) - t * (t + 4) ^ 5)
  let P : Polynomial R :=
    (X * (X + 4) ^ 5 * (X + 5)) * C (per 0 a) -
      (X * (X + 4) ^ 5 + 64 * (X + 5)) ^ 2 * C (a ^ p * per (p : ZMod (p ^ 2)) a)
  let Q : Polynomial R :=
    (X ^ 5 * (X + 4) * (X + 5) ^ 5) * C (per 0 b) -
      (X ^ 5 * (X + 4) + 64 * (X + 5) ^ 5) ^ 2 * C (b ^ p * per (p : ZMod (p ^ 2)) b)
  IsUnit (jac r) → IsUnit (br true r).2 → IsUnit (br false r).2 →
  (br true r).1 = a * (br true r).2 → (br false r).1 = b * (br false r).2 →
  IsUnit (per 0 a) → IsUnit (per 0 b) →
  (∃ c : R, P.eval (r ^ p) = (p : R) * c) ∧ IsUnit (P.derivative.eval (r ^ p))

/-- The two uncorrected errors have the same Newton correction. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → 5 < p →
    ∀ (R : Type) [CommRing R] [Algebra (ZMod (p ^ 2)) R] (r a b : R),
  let rise := fun (v : ZMod (p ^ 2)) (j : ℕ) =>
    ∏ i ∈ Finset.range j, ((i : ZMod (p ^ 2)) + 1 + v)
  let per := fun (v : ZMod (p ^ 2)) (z : R) =>
    ∑ j ∈ Finset.range p,
      algebraMap (ZMod (p ^ 2)) R (rise (4 * v) (4 * j) * (rise v j)⁻¹ ^ 4) * z ^ j
  let br := fun (first : Bool) (t : R) =>
    let nd := if first then (t * (t + 4) ^ 5, t + 5) else (t ^ 5 * (t + 4), (t + 5) ^ 5)
    (nd.1 * nd.2, (nd.1 + 64 * nd.2) ^ 2)
  let jac := fun (t : R) =>
    (5 * (t + 4) ^ 4 * (t ^ 2 + 6 * t + 4)) *
      (t * (t + 4) ^ 5 + 64 * (t + 5)) * (64 * (t + 5) - t * (t + 4) ^ 5)
  let P : Polynomial R :=
    (X * (X + 4) ^ 5 * (X + 5)) * C (per 0 a) -
      (X * (X + 4) ^ 5 + 64 * (X + 5)) ^ 2 * C (a ^ p * per (p : ZMod (p ^ 2)) a)
  let Q : Polynomial R :=
    (X ^ 5 * (X + 4) * (X + 5) ^ 5) * C (per 0 b) -
      (X ^ 5 * (X + 4) + 64 * (X + 5) ^ 5) ^ 2 * C (b ^ p * per (p : ZMod (p ^ 2)) b)
  IsUnit (jac r) → IsUnit (br true r).2 → IsUnit (br false r).2 →
  (br true r).1 = a * (br true r).2 → (br false r).1 = b * (br false r).2 →
  IsUnit (per 0 a) → IsUnit (per 0 b) →
  Q.eval (r ^ p) * P.derivative.eval (r ^ p) =
    P.eval (r ^ p) * Q.derivative.eval (r ^ p)

theorem main : H1 → H2 → OMA.R_OeisA179524_conjecture2_R1.H1 := by
  intro h1 h2
  unfold OMA.R_OeisA179524_conjecture2_R1.H1
  intro p hp hp5 R _ _ r a b hj hda hdb ha hb hsa hsb
  let rise := fun (v : ZMod (p ^ 2)) (j : ℕ) =>
    ∏ i ∈ Finset.range j, ((i : ZMod (p ^ 2)) + 1 + v)
  let per := fun (v : ZMod (p ^ 2)) (z : R) =>
    ∑ j ∈ Finset.range p,
      algebraMap (ZMod (p ^ 2)) R (rise (4 * v) (4 * j) * (rise v j)⁻¹ ^ 4) * z ^ j
  let br := fun (first : Bool) (t : R) =>
    let nd := if first then (t * (t + 4) ^ 5, t + 5) else (t ^ 5 * (t + 4), (t + 5) ^ 5)
    (nd.1 * nd.2, (nd.1 + 64 * nd.2) ^ 2)
  let jac := fun (t : R) =>
    (5 * (t + 4) ^ 4 * (t ^ 2 + 6 * t + 4)) *
      (t * (t + 4) ^ 5 + 64 * (t + 5)) * (64 * (t + 5) - t * (t + 4) ^ 5)
  let P : Polynomial R :=
    (X * (X + 4) ^ 5 * (X + 5)) * C (per 0 a) -
      (X * (X + 4) ^ 5 + 64 * (X + 5)) ^ 2 * C (a ^ p * per (p : ZMod (p ^ 2)) a)
  let Q : Polynomial R :=
    (X ^ 5 * (X + 4) * (X + 5) ^ 5) * C (per 0 b) -
      (X ^ 5 * (X + 4) + 64 * (X + 5) ^ 5) ^ 2 * C (b ^ p * per (p : ZMod (p ^ 2)) b)
  have hd : (∃ c : R, P.eval (r ^ p) = (p : R) * c) ∧
      IsUnit (P.derivative.eval (r ^ p)) :=
    h1 p hp hp5 R r a b hj hda hdb ha hb hsa hsb
  have hc : Q.eval (r ^ p) * P.derivative.eval (r ^ p) =
      P.eval (r ^ p) * Q.derivative.eval (r ^ p) :=
    h2 p hp hp5 R r a b hj hda hdb ha hb hsa hsb
  obtain ⟨e, heP, heQ⟩ := simultaneous_square_zero_newton P Q (r ^ p) (p : R)
    (algebra_prime_square_zero p R) hd.1 hd.2 hc
  refine ⟨e, ?_, ?_⟩
  · change (br true (r ^ p + (p : R) * e)).1 * per 0 a =
      (br true (r ^ p + (p : R) * e)).2 * a ^ p * per (p : ZMod (p ^ 2)) a
    have hz : (br true (r ^ p + (p : R) * e)).1 * per 0 a -
        (br true (r ^ p + (p : R) * e)).2 * (a ^ p * per (p : ZMod (p ^ 2)) a) = 0 := by
      simpa [P, br] using heP
    simpa only [mul_assoc] using sub_eq_zero.mp hz
  · change (br false (r ^ p + (p : R) * e)).1 * per 0 b =
      (br false (r ^ p + (p : R) * e)).2 * b ^ p * per (p : ZMod (p ^ 2)) b
    have hz : (br false (r ^ p + (p : R) * e)).1 * per 0 b -
        (br false (r ^ p + (p : R) * e)).2 * (b ^ p * per (p : ZMod (p ^ 2)) b) = 0 := by
      simpa [Q, br] using heQ
    simpa only [mul_assoc] using sub_eq_zero.mp hz

end OMA.R_OeisA179524_conjecture2_R1_H1_R1
