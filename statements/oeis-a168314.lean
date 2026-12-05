import Mathlib

/-!
# A168314: Eigensequence of triangle A168313

Source: https://oeis.org/A168314
Author of the entry: Gary W. Adamson, Nov 22 2009.

Conjecture (from the entry): "Conjectured convergent of a(n)/a(n-1) = (1+sqrt(2)).
E.g.: a(19)/a(18) = 2653699/1099137 = 2.4143478..."

Formalization notes.
* Offset 1: a(1) = 1, a(2) = 1, a(3) = 3, a(4) = 5, a(5) = 13, ...
* The terms are defined by the entry's Python program (Andrei Zabolotskii, Aug 28 2024),
  which reproduces all listed data:
  a = [1]; then repeatedly a.append(2*sum(a[n//2:-1]) + a[-1]) for n = 0, 1, 2, ...
  `L i` is the i-th element (0-based) of that list, so
  L 0 = 1 and L (n+1) = L n + 2 * (L (n/2) + ... + L (n-1)), and a(n) = L (n - 1).
* The conjecture is that a(n)/a(n-1) tends to 1 + sqrt 2, stated with real division.
-/

namespace OMA.S_oeis_a168314

open Filter Topology

/-- The 0-based list produced by the entry's Python program. -/
def L : ℕ → ℕ
  | 0 => 1
  | n + 1 => L n + 2 * ∑ i ∈ (Finset.Ico (n / 2) n).attach, L i.1
decreasing_by
  · omega
  · have := (Finset.mem_Ico.mp i.2).2
    omega

/-- A168314(n), offset 1. -/
def a (n : ℕ) : ℕ := L (n - 1)

theorem main :
    Tendsto (fun n : ℕ => (a n : ℝ) / (a (n - 1) : ℝ)) atTop (𝓝 (1 + Real.sqrt 2)) := by
  sorry

end OMA.S_oeis_a168314
