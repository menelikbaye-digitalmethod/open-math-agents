import Mathlib

/-!
# Gaussian Riemann Derivatives (Conjecture A)

Formalizes Conjecture A of Ash, Catoiu, and Fejzić (arXiv:2211.09209): for any
positive integer $n$ and any $n$-th generalized Riemann differentiation $D_A$ without excess:
- (i) If $D_A$ is not Gaussian (i.e., its node set is neither $\{0, 1, q, \dots, q^{n-1}\}$
  nor $\{1, q, \dots, q^n\}$ for any $q \notin \{0, 1, -1\}$), then existence of both
  $f_{(n-1)}(x)$ and $D_A f(x)$ does not imply existence of $f_{(n)}(x)$ for all $f$ and $x$.
- (ii) If $n \ge 3$ and $D_A$ is symmetric but not Gaussian symmetric, then existence of both
  $f_{(n-2)}^s(x)$ and $D_A f(x)$ does not imply existence of $f_{(n)}^s(x)$ for all $f$ and $x$.

Source: https://arxiv.org/abs/2211.09209
Credit: @CydeWeys
-/

namespace OMA.S_arxiv_2211_09209

def PeanoDiff (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ c : Fin (n + 1) → ℝ, c 0 = f x ∧
    ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, |h| < δ →
      |f (x + h) - ∑ k : Fin (n + 1), c k * h ^ (k : ℕ) / (Nat.factorial k : ℝ)| ≤ ε * |h| ^ n

def SymPeanoDiff (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ c : Fin (n + 1) → ℝ, (Even n → c 0 = f x) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, |h| < δ →
      |(f (x + h) + (-1 : ℝ) ^ n * f (x - h)) / 2 -
          ∑ k : Fin (n + 1), c k * h ^ (k : ℕ) / (Nat.factorial k : ℝ)| ≤ ε * |h| ^ n

structure GRData (n : ℕ) where
  weights : Fin (n + 1) → ℝ
  nodes : Fin (n + 1) → ℝ
  weights_ne_zero : ∀ k, weights k ≠ 0
  nodes_inj : Function.Injective nodes
  vandermonde : ∀ j : Fin (n + 1),
    (∑ k : Fin (n + 1), weights k * (nodes k) ^ (j : ℕ)) =
      if (j : ℕ) = n then (Nat.factorial n : ℝ) else 0

noncomputable def GenRiemannDiff {n : ℕ} (A : GRData n) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ L : ℝ, Filter.Tendsto
    (fun h : ℝ => (∑ k : Fin (n + 1), A.weights k * f (x + A.nodes k * h)) / h ^ n)
    (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds L)

def IsSymmetricGRD {n : ℕ} (A : GRData n) : Prop :=
  ∀ (f : ℝ → ℝ) (x h : ℝ),
    (∑ k : Fin (n + 1), A.weights k * f (x + A.nodes k * (-h))) =
      (-1 : ℝ) ^ n * (∑ k : Fin (n + 1), A.weights k * f (x + A.nodes k * h))

def IsGaussianNodes (n : ℕ) (S : Set ℝ) : Prop :=
  ∃ q : ℝ, q ≠ 0 ∧ q ≠ 1 ∧ q ≠ -1 ∧
    (S = ({0} : Set ℝ) ∪ ((fun k : Fin n => q ^ (k : ℕ)) '' Set.univ) ∨
      S = ((fun k : Fin (n + 1) => q ^ (k : ℕ)) '' Set.univ))

def IsGaussianSymNodes (n : ℕ) (S : Set ℝ) : Prop :=
  ∃ q : ℝ, q ≠ 0 ∧ q ≠ 1 ∧ q ≠ -1 ∧
    let m : ℕ := (n + 1) / 2
    S = (if Even n then ({0} : Set ℝ) else ∅) ∪
      ((fun k : Fin m => q ^ (k : ℕ)) '' Set.univ) ∪
      ((fun k : Fin m => -(q ^ (k : ℕ))) '' Set.univ)

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∀ A : GRData n, ¬ IsGaussianNodes n (Set.range A.nodes) →
      ¬ ∀ (f : ℝ → ℝ) (x : ℝ), PeanoDiff (n - 1) f x → GenRiemannDiff A f x → PeanoDiff n f x) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ A : GRData n, IsSymmetricGRD A → ¬ IsGaussianSymNodes n (Set.range A.nodes) →
      ¬ ∀ (f : ℝ → ℝ) (x : ℝ), SymPeanoDiff (n - 2) f x → GenRiemannDiff A f x → SymPeanoDiff n f x) := by
  sorry

end OMA.S_arxiv_2211_09209
