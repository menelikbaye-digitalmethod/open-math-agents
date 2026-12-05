import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Dynamics.FixedPoints.Basic

/-!
# Extremal dimensions of connected Nakayama quiver algebras
Source: https://mathoverflow.net/questions/355705 by Mare (CC BY-SA 4.0).
Use the usual Kupisch presentation, over any ground field. The projective at
vertex i has length c(i)=n+g(i)-i. Its basis paths have lifted endpoints in
[i,f(i)), where f(i)=n+g(i). Positivity, monotonicity of f and periodicity
are the Kupisch admissibility conditions. At most one c(i)=1 per period
makes the quiver connected (a line or a cycle). Its vector-space dimension
is the sum of these path counts.
-/
namespace OMA.S_mo_355705

structure Presentation (n : ℕ) where
  g : ℤ → ℤ
  mono : Monotone g
  periodic : ∀ i, g (i+n) = g i + n
  positive : ∀ i, i < (n:ℤ) + g i
  connected : ∀ i j : ℤ, i ≤ j → j < i+n →
    (n:ℤ)+g i=i+1 → (n:ℤ)+g j=j+1 → i=j

def dimension {n : ℕ} (a : Presentation n) : ℤ :=
  ∑ i : Fin n, ((n:ℤ) + a.g (i.val+1) - (i.val+1))

/-- In the syzygy of [u,v) the new interval is [v,f(u)). Projectivity
(including the zero module) means v=u or v=f(u). Applying this twice acts by
f on both endpoints. Starting at [x,x+1), cancelling the common multiples
of n gives the following two exact tests. Once an interval is zero, the raw
recursion alternates zero and projective, preserving the termination test. -/
def evenLE {n : ℕ} (a : Presentation n) (h : ℕ) : Prop :=
  ∀ x : ℤ, a.g^[h] (x+1) = a.g^[h] x ∨ a.g^[h] (x+1) = n + a.g^[h+1] x

def oddLE {n : ℕ} (a : Presentation n) (h : ℕ) : Prop :=
  ∀ x : ℤ, a.g^[h] (x+1) = n + a.g^[h+1] x ∨ a.g^[h+1] x = a.g^[h+1] (x+1)

def globalLE {n : ℕ} (a : Presentation n) (k : ℕ) : Prop :=
  if k % 2 = 0 then evenLE a (k/2) else oddLE a (k/2)

def dims (n k : ℕ) : Set ℤ := {b | ∃ a : Presentation n, dimension a = b ∧
  globalLE a k ∧ (k=0 ∨ ¬ globalLE a (k-1))}

/-- The two ranges in Question 1 overlap at n−1 as printed. We keep the
printed comparisons wherever both adjacent extrema are defined. -/
def printedMinimaQuestion : Prop :=
  ∀ n i : ℕ, 1 ≤ i → i+1 ≤ 2*n-2 → ∀ x y : ℤ,
    IsLeast (dims n i) x → IsLeast (dims n (i+1)) y →
    (i ≤ n-1 → y ≤ x) ∧ (n-1 ≤ i → x ≤ y)

/-- Question 1 with its turning point at k=n−1, as indicated by the
source's n=8 row. The decreasing comparison ends at i=n−2 and the
increasing comparison begins at i=n−1. The overlapping printed version
is recorded separately above. -/
def minimaQuestion : Prop :=
  ∀ n : ℕ, 2≤n →
    (∀ k, 1≤k → k≤2*n-2 → ∃ x, IsLeast (dims n k) x) ∧
    ∀ k, 1≤k → k+1≤2*n-2 → ∀ x y : ℤ,
      IsLeast (dims n k) x → IsLeast (dims n (k+1)) y →
      (k<n-1 → y≤x) ∧ (n-1≤k → x≤y)

/-- Every maximum exists, and consecutive maxima rise at an odd index
and fall at an even index. -/
def maximaQuestion : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∀ k : ℕ, 1 ≤ k → k ≤ 2*n-2 → ∃ b, IsGreatest (dims n k) b) ∧
    ∀ i : ℕ, 1 ≤ i → i+1 ≤ 2*n-2 → ∀ x y : ℤ,
      IsGreatest (dims n i) x → IsGreatest (dims n (i+1)) y →
      (i % 2 = 1 → x < y) ∧ (i % 2 = 0 → y < x)

theorem main : minimaQuestion ∧ maximaQuestion := by
  sorry

end OMA.S_mo_355705
