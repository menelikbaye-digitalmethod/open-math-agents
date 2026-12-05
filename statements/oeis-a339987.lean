import Mathlib

/-!
The recurrence of Kauers and Koutschan, and Kotesovec's proposed asymptotic,
for labeled simple graphs whose degree multiset consists of n-1 threes and
n+1 ones. Chyzak, Huang and Kauers proved the recurrence in arXiv:2607.20299.
Source: https://oeis.org/A339987 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a339987

open Filter Topology

noncomputable def deg {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m) : ℕ := by
  classical
  exact (Finset.univ.filter (G.Adj v)).card

noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact Set.ncard {G : SimpleGraph (Fin (2*n)) |
    (Finset.univ.filter (fun v => deg G v = 3)).card = n-1 ∧
    (Finset.univ.filter (fun v => deg G v = 1)).card = n+1}

def recurrence (k : ℕ) : Prop :=
  let n : ℤ := k
  32*(1+n)*(2+n)*(1+2*n)*(3+2*n)*(5+2*n)*(7+2*n)*(9+2*n)*
      (11589+10844*n+3300*n^2+328*n^3)*a k -
    8*(2+n)*(3+2*n)*(5+2*n)*(7+2*n)*(9+2*n)*
      (148119+232328*n+129460*n^2+30664*n^3+2624*n^4)*a (k+1) -
    16*(3+n)*(5+2*n)*(7+2*n)*(9+2*n)*
      (341634+712135*n+569267*n^2+219308*n^3+40852*n^4+2952*n^5)*a (k+2) +
    8*(4+n)*(7+2*n)*(9+2*n)*
      (527520+1057879*n+818282*n^2+306380*n^3+55672*n^4+3936*n^5)*a (k+3) -
    2*(5+n)*(9+2*n)*
      (601452+1117119*n+786236*n^2+264028*n^3+42472*n^4+2624*n^5)*a (k+4) +
    3*(4+n)*(6+n)*(3717+5228*n+2316*n^2+328*n^3)*a (k+5) = 0

noncomputable def estimate (n : ℕ) : ℝ :=
  (2 : ℝ)^(5*(n : ℝ)-1/2) * (n : ℝ)^(2*(n : ℝ)-3/2) /
    (Real.sqrt Real.pi * (3 : ℝ)^(n-1) * Real.exp (2*(n : ℝ)+21/16))

theorem main : (∀ n : ℕ, 1 ≤ n → recurrence n) ∧
    Tendsto (fun n : ℕ => (a n : ℝ)/estimate n) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a339987
