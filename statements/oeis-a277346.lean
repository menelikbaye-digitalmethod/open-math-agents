import Mathlib

/-!
Largest coefficient among the squares of the Gaussian binomials in row n. The Gaussian Pascal recurrence defines each polynomial independently.

Source: https://oeis.org/A277346 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a277346

open Filter Topology
open scoped Classical

open Polynomial

noncomputable def gaussian : ℕ → ℕ → Polynomial ℕ
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => gaussian n (k+1) + X^(n-k)*gaussian n k

noncomputable def peak (n : ℕ) : ℕ := (Finset.range (n+1)).sup fun k =>
  let p := (gaussian n k)^2
  p.support.sup p.coeff

theorem main : Asymptotics.IsEquivalent atTop (fun n : ℕ => (peak n : ℝ))
    (fun n : ℕ => Real.sqrt 3 * 2^(2*n+2) /
      (Real.rpow Real.pi (3/2) * Real.rpow (n:ℝ) (5/2))) := by sorry

end OMA.S_oeis_a277346
