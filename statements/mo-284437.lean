import Mathlib

/-!
# Existence and uniqueness of fixed point in generalized condition of triangular norm

Source: https://mathoverflow.net/questions/284437
Credit: @pankajarm

What is stated: the question asks whether the fixed point theorem of Sehgal and
Bharucha-Reid (a probabilistic contraction on a complete Menger space has a unique fixed
point when the t-norm T is continuous and satisfies T(x,x) >= x) still holds when the
hypothesis (A1) T(x,x) >= x is dropped. The answer is no: `main` says there are a set S,
a function T that is a t-norm in the sense (Delta 1)-(Delta 4) and is continuous on the unit
square (hypothesis (A2)), a family F making (S, F, T) a Menger space that is complete in the
sense of Definitions 2 and 3, and a probabilistic contraction G (Definition 4, with a constant
k in (0,1)) that has no fixed point at all.
Reading choices: the question only says that F is a collection of distribution functions; the
standard Schweizer-Sklar axioms are used: each F p q is nondecreasing, left-continuous, tends
to 0 at minus infinity and to 1 at plus infinity, F p q 0 = 0, F p q x = 1 for all x > 0
exactly when p = q, F p q = F q p, and F p r (x + y) >= T (F p q x) (F q r y) for x, y >= 0.
T is a function on the reals whose t-norm axioms are only required on [0,1]. Convergence of a
sequence u to p means: for all eps, lam > 0, eventually F (u n) p eps > 1 - lam. The
contraction constant k is required to satisfy 0 < k < 1.
Asks left out: none (no positive replacement condition on T is proposed).
How it is settled: refuted by an explicit counterexample in the proof file (in the spirit of
Sherwood, 1971): S the natural numbers, T the product t-norm, G the successor map, k = 1/2 and
F p q x = (min p q + l x) / (max p q + l x) for x > 0, with l x = 1 + log (1 + x).
-/

namespace OMA.S_mo_284437

open Filter Topology

/-- (Delta 1)-(Delta 4): a triangular norm on the unit interval. -/
def IsTNorm (T : ℝ → ℝ → ℝ) : Prop :=
  (∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, T a b ∈ Set.Icc (0:ℝ) 1) ∧
  (∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, T a b = T b a) ∧
  (∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ Set.Icc (0:ℝ) 1,
      ∀ d ∈ Set.Icc (0:ℝ) 1, a ≤ c → b ≤ d → T a b ≤ T c d) ∧
  (∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ Set.Icc (0:ℝ) 1,
      T a (T b c) = T (T a b) c) ∧
  (∀ a ∈ Set.Icc (0:ℝ) 1, T a 1 = a)

/-- A distribution function: nondecreasing, left-continuous, with limits 0 and 1. -/
def IsDistFun (f : ℝ → ℝ) : Prop :=
  Monotone f ∧ (∀ x, ContinuousWithinAt f (Set.Iio x) x) ∧
  Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 1)

/-- A Menger space on `S` with distribution functions `F p q` and t-norm `T`. -/
def IsMenger {S : Type} (F : S → S → ℝ → ℝ) (T : ℝ → ℝ → ℝ) : Prop :=
  (∀ p q, IsDistFun (F p q)) ∧
  (∀ p q, F p q 0 = 0) ∧
  (∀ p q, (∀ x, 0 < x → F p q x = 1) ↔ p = q) ∧
  (∀ p q, F p q = F q p) ∧
  (∀ p q r x y, 0 ≤ x → 0 ≤ y → T (F p q x) (F q r y) ≤ F p r (x + y))

/-- Definition 2: probabilistic fundamental (Cauchy) sequence. -/
def IsFundamental {S : Type} (F : S → S → ℝ → ℝ) (u : ℕ → S) : Prop :=
  ∀ ε > 0, ∀ lam > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ m ≥ M, F (u n) (u m) ε > 1 - lam

/-- Convergence of a sequence to a point. -/
def ConvergesTo {S : Type} (F : S → S → ℝ → ℝ) (u : ℕ → S) (p : S) : Prop :=
  ∀ ε > 0, ∀ lam > 0, ∃ M : ℕ, ∀ n ≥ M, F (u n) p ε > 1 - lam

/-- Definition 3: completeness. -/
def IsComplete {S : Type} (F : S → S → ℝ → ℝ) : Prop :=
  ∀ u : ℕ → S, IsFundamental F u → ∃ p, ConvergesTo F u p

/-- Definition 4: probabilistic contraction with constant `k` in `(0,1)`. -/
def IsContraction {S : Type} (F : S → S → ℝ → ℝ) (G : S → S) : Prop :=
  ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∀ p q x, 0 < x → F p q x ≤ F (G p) (G q) (k * x)

theorem main : ∃ (S : Type) (T : ℝ → ℝ → ℝ) (F : S → S → ℝ → ℝ) (G : S → S),
    IsTNorm T ∧
    ContinuousOn (fun z : ℝ × ℝ => T z.1 z.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
    IsMenger F T ∧ IsComplete F ∧ IsContraction F G ∧ ∀ p, G p ≠ p := by sorry

end OMA.S_mo_284437
