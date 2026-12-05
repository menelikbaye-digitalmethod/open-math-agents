import Mathlib
open Filter Asymptotics
/-!
Asymptotic size of total variation epsilon-nets of finite probability simplices
Source: https://mathoverflow.net/questions/424553
Credit: @jaredwilder

READING CHOICES:
- Distributions are functions from Fin n to nonnegative reals summing to one.
- Total variation is precisely (1/2) times the sum of absolute differences.
- An epsilon-net consists of finitely many distributions and covers every
  distribution with tv distance at most epsilon.
- The requested epsilon is 1-(log n)^(-alpha) for any fixed alpha>0.
- Superpolynomial means for every fixed d, all sufficiently large n require
  at least n^d centers, matching the author's clarification n^omega(1).
- There is no exponential c^n claim, which was only a preference in comments.
- The statement quantifies all positive alpha and every natural exponent d.
-/
namespace OMA.S_mo_424553

abbrev Dist (n : ℕ) := stdSimplex ℝ (Fin n)

noncomputable def tv (n : ℕ) (p q : Dist n) : ℝ :=
  (∑ i : Fin n, |p i - q i|) / 2

def Cover (n : ℕ) (ε : ℝ) (C : Finset (Dist n)) : Prop :=
  ∀ p : Dist n, ∃ q ∈ C, tv n p q ≤ ε

noncomputable def overlap (n : ℕ) (p q : Dist n) : ℝ :=
  ∑ i : Fin n, min (p i) (q i)

theorem main : ∀ (α : ℝ), 0 < α → ∀ d : ℕ, ∃ N : ℕ,
   ∀ n ≥ N, ∀ C : Finset (Dist n),
     Cover n (1 - (Real.log (n : ℝ)) ^ (-α)) C → n^d ≤ C.card := by
  sorry
end OMA.S_mo_424553
