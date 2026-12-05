import Mathlib

/-!
The fixed-column asymptotic conjectured by Vaclav Kotesovec for Dyck paths
with exactly k occurrences of UDUUDU, including overlapping occurrences.
Source: https://oeis.org/A243366 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a243366

open Filter Topology

def height (w : List Bool) : ℤ :=
  (w.map (fun b => if b then (1 : ℤ) else -1)).sum

def occurrences (w : List Bool) : ℕ :=
  ((Finset.range (w.length - 5)).filter
    (fun i => (w.drop i).take 6 = [true, false, true, true, false, true])).card

noncomputable def T (n k : ℕ) : ℕ := by
  classical
  exact Fintype.card {w : Fin (2*n) → Bool //
    let p := List.ofFn w
    height p = 0 ∧ (∀ i : ℕ, 0 ≤ height (p.take i)) ∧ occurrences p = k}

theorem main : ∃ d : ℝ, 3.88 < d ∧ d < 3.89 ∧
    d^8 - 2*d^7 - 10*d^6 + 12*d^5 - 5*d^4 - 2*d^3 - 5*d^2 - 8*d - 3 = 0 ∧
    ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (T n k : ℝ) / (c * d^n * (n : ℝ)^((k : ℝ) - 3/2)))
        atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a243366
