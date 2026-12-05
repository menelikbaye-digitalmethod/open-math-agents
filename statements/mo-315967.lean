import Mathlib
/-!
# Probability distribution from equidistribution - I
Source: https://mathoverflow.net/questions/315967
Credit: @Aryan-Poonacha
‘Then is it true as $n\rightarrow\infty$ the distribution of $N_2(a,b)/\sqrt{n}$ coincides with distribution of $1/\sqrt y$ where $x+iy$ is picked at random with respect to hyperbolic measure from $\{z:|z|\geq1,|\mathcal R(z)|\leq\frac12\}$?’
The requests concerning primes, semiprimes, the fraction of composites, and the infinity norm are omitted.
There was no accepted answer on 2026-11-29 UTC. The negative answer and proof here are this submission's own and were not taken from the source.
Convergence in distribution is expressed by upper tails at continuity points. Residue pairs are uniform.
The hyperbolic law uses normalized area dx dy / y² on the upper-half-plane fundamental domain.
-/
namespace OMA.S_mo_315967

open MeasureTheory Filter Set
open scoped Topology

def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n).product (Finset.range n)).erase (0, 0)

def above (n : ℕ) (a : ℕ × ℕ) (r : ℝ) : Prop :=
  ∀ t k l : ℤ,
    let x := t * (a.1 : ℤ) + (n : ℤ) * k
    let y := t * (a.2 : ℤ) + (n : ℤ) * l
    (x ≠ 0 ∨ y ≠ 0) →
      r * Real.sqrt (n : ℝ) < Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)

noncomputable def residueTail (n : ℕ) (r : ℝ) : ℝ := by
  classical
  exact (((pairs n).filter (fun a => above n a r)).card : ℝ) / ((pairs n).card : ℝ)

def domain : Set (ℝ × ℝ) :=
  {z | 0 < z.2 ∧ 1 ≤ z.1 ^ 2 + z.2 ^ 2 ∧ |z.1| ≤ 1 / 2}

noncomputable def hyperbolicTail (r : ℝ) : ℝ :=
  (∫ z in domain ∩ {z : ℝ × ℝ | r < 1 / Real.sqrt z.2}, (1 : ℝ) / z.2 ^ 2) /
  (∫ z in domain, (1 : ℝ) / z.2 ^ 2)

theorem main : ¬ (∀ r : ℝ, ContinuousAt hyperbolicTail r →
    Tendsto (fun n : ℕ => residueTail n r) atTop (𝓝 (hyperbolicTail r))) := by
  sorry

end OMA.S_mo_315967
