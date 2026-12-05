import Mathlib

/-!
# Polynomial matrices preserving interlacing

Source: https://mathoverflow.net/questions/68365
Credit: @romechenko

Brändén's criterion (arXiv:1410.6601, Theorem 8.5) uses the
pairwise ordered interlacing convention for sequences. For
polynomials with nonnegative coefficients the two-parameter
real-rootedness test in Lemma 8.4 defines this relation. The
criterion is stated for rectangular matrices and for iteration
in the square case.
-/

open Polynomial

namespace OMA.S_mo_68365

def RealRooted (p : ℝ[X]) : Prop :=
  p = 0 ∨ ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0

def Nonnegative (p : ℝ[X]) : Prop :=
  ∀ j : ℕ, 0 ≤ p.coeff j

def Interleaves (p q : ℝ[X]) : Prop :=
  RealRooted p ∧ RealRooted q ∧
    ∀ a b : ℝ, 0 < a → 0 < b → RealRooted ((C a * X + C b) * p + q)

def Interlacing {n : ℕ} (v : Fin n → ℝ[X]) : Prop :=
  (∀ i, Nonnegative (v i) ∧ RealRooted (v i)) ∧
    ∀ i j, i < j → Interleaves (v i) (v j)

def Criterion {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ[X]) : Prop :=
  (∀ k i, Nonnegative (G k i)) ∧
    ∀ (k l : Fin m) (i j : Fin n), k < l → i < j →
      ∀ a b : ℝ, 0 < a → 0 < b →
        Interleaves ((C a * X + C b) * G k j + G l j)
          ((C a * X + C b) * G k i + G l i)

theorem main :
    (∀ (m n : ℕ) (G : Matrix (Fin m) (Fin n) ℝ[X]), 2 ≤ m → 2 ≤ n →
      (∀ v : Fin n → ℝ[X], Interlacing v → Interlacing (G.mulVec v)) ↔ Criterion G) ∧
    (∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ[X]), 2 ≤ n →
      (∀ (j : ℕ) (v : Fin n → ℝ[X]), Interlacing v → Interlacing ((G ^ j).mulVec v)) ↔
        Criterion G) ∧
    (∀ G : Matrix (Fin 1) (Fin 1) ℝ[X],
      (∀ (j : ℕ) (v : Fin 1 → ℝ[X]), Interlacing v → Interlacing ((G ^ j).mulVec v)) ↔
        Nonnegative (G 0 0) ∧ RealRooted (G 0 0)) := by
  sorry

end OMA.S_mo_68365
