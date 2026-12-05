import Mathlib

/-!
# Certifying a conjectured rank for a sparse integer matrix

Source: https://mathoverflow.net/questions/342016 (Adrien, CC BY-SA 4.0).
License: https://creativecommons.org/licenses/by-sa/4.0/
Formalization: @thomasharvey94

The source gives a proven upper bound r on the rational rank and asks how
to certify equality when n-r is small. A diagonal weighting and exactly n-r
extra columns turn this into a modular nonsingularity test. The second test
uses scalar moments of the completed operator; its entries can be streamed
using only matrix-vector products. A certificate is one-sided and exact.
-/

namespace OMA.S_mo_342016

open Matrix

def completion {R : Type*} [CommRing R] {n m k : ℕ}
    (A : Matrix (Fin n) (Fin m) R) (d : Fin m → R)
    (U : Matrix (Fin n) (Fin k) R) : Matrix (Fin n) (Fin n) R :=
  A * diagonal d * A.transpose + U * U.transpose

def moment {K : Type*} [Field K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) (i : ℕ) :=
  dotProduct u ((B^i).mulVec v)

def shiftedHankel {K : Type*} [Field K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => moment B u v (i.val+j.val+1)

theorem main : ∀ {n m r : ℕ} (A : Matrix (Fin n) (Fin m) ℤ),
    r ≤ n → (A.map (Int.castRingHom ℚ)).rank ≤ r →
    ((A.map (Int.castRingHom ℚ)).rank = r ↔
      ∃ (U : Matrix (Fin n) (Fin (n-r)) ℤ) (d : Fin m → ℤ) (p : ℕ),
        p.Prime ∧ ((completion A d U).det : ZMod p) ≠ 0) ∧
    (∀ (U : Matrix (Fin n) (Fin (n-r)) ℤ) (d : Fin m → ℤ)
       (p : ℕ) [Fact p.Prime] (T : Matrix (Fin n) (Fin n) (ZMod p)) (u v : Fin n → ZMod p),
      (shiftedHankel (T * ((completion A d U).map (Int.castRingHom (ZMod p)))) u v).det ≠ 0 →
        (A.map (Int.castRingHom ℚ)).rank = r) := by
  sorry

end OMA.S_mo_342016
