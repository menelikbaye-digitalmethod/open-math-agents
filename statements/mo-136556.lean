import Mathlib
/-!
# How to use Galerkin method to obtain existence with spaces V ⊂ H not compactly embedded
Source: https://mathoverflow.net/questions/136556

Counterexample in weighted sequence coordinates. H is ℓ² of real pairs;
V has squared norm Σ(a_i² + 4^(2i)b_i²), and its pivot dual has squared
norm Σ(a_i² + (b_i/4^i)²). Finite sequences are dense in both spaces;
the first-coordinate unit vectors obstruct compactness of V → H.
The orthonormal system is ordered blockwise as (e_i+g_i)/√2,
(e_i-g_i)/√2. `trial n` is exactly the span ending at the first vector
of block n. `test` is the dual pairing with this finite-dimensional space.
With A=0, initial data zero and T=1, u_n(t)=t*d_n satisfies the Galerkin
equations precisely when the displayed test identities hold. The last
clause says that its derivative's squared L²(0,1;V') norm is unbounded,
although the fixed time-independent forcing belongs to V'.
-/
namespace OMA.S_mo_136556
noncomputable section
abbrev Seq := ℕ → ℝ × ℝ
def dualTerm (x : Seq) (i : ℕ) : ℝ := (x i).1^2 + ((x i).2 / (4:ℝ)^i)^2
def trial (n : ℕ) (x : Seq) : Prop := (∀ i, n < i → x i = 0) ∧ (x n).1 = (x n).2
def test (n : ℕ) (x v : Seq) := ∑ i ∈ Finset.range (n+1), ((x i).1 * (v i).1 + (x i).2 * (v i).2)
theorem main : ∃ f : Seq, Summable (dualTerm f) ∧ ∃ d : ℕ → Seq,
  (∀ n, trial n (d n) ∧ ∀ v, trial n v → test n (d n) v = test n f v) ∧
  ∀ C : ℝ, ∃ n, C < ∑' i, dualTerm (d n) i := by sorry
end
end OMA.S_mo_136556
