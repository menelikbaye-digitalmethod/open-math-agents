import Mathlib

/-!
# Three-color lower triangular arrays with at most one unequal neighbor

Source: https://oeis.org/A194772. R. H. Hardin (2011) defined the arrays
and gave the empirical recurrence. Colin Barker (2018) conjectured the
generating function and the two parity formulas.
-/

namespace OMA.S_oeis_a194772

abbrev Cell (m : ℕ) := {p : Fin m × Fin m // p.2 ≤ p.1}

def neighbors {m : ℕ} (u v : Cell m) : Prop :=
  Nat.dist u.val.1.val v.val.1.val + Nat.dist u.val.2.val v.val.2.val = 1

def valid {m : ℕ} (w : Cell m → Fin 3) : Prop :=
  (∀ u, Nat.card {v : Cell m // neighbors u v ∧ w u ≠ w v} ≤ 1) ∧
  ∀ u c, c < w u → ∃ v : Cell m,
    m*v.val.1.val+v.val.2.val < m*u.val.1.val+u.val.2.val ∧ w v = c

noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.card {w : Cell (n+2) → Fin 3 // valid w}

open PowerSeries in
theorem main :
    (∀ n : ℕ, 6 ≤ n →
      (a n : ℤ) = 3*a (n-1)+a (n-2)-7*a (n-3)+4*a (n-5)) ∧
    ((1-X)*(1+X)^2*(1-2*X)^2 * PowerSeries.mk (fun n => (a n : ℤ)) =
        X*(7-4*X-17*X^2+4*X^3+12*X^4)) ∧
    (∀ n : ℕ, 1 ≤ n → n%2 = 0 →
      27*(a n : ℤ) = -3*(n:ℤ)+(2:ℤ)^(n+3)*(3*(n:ℤ)+8)+17) ∧
    (∀ n : ℕ, 1 ≤ n → n%2 = 1 →
      27*(a n : ℤ) = 3*(n:ℤ)+(2:ℤ)^(n+3)*(3*(n:ℤ)+8)+10) := by
  sorry

end OMA.S_oeis_a194772
