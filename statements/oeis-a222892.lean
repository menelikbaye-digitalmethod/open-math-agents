import Mathlib

/-!
# Hardin's eight-color three-column arrays at exact distance two

Source: https://oeis.org/A222892. R. H. Hardin posed the counting problem
and supplied the empirical recurrence. The generating function and explicit
formula are conjectures of Colin Barker (2018).
-/

namespace OMA.S_oeis_a222892

abbrev Cell (n : ℕ) := Fin n × Fin 3

def valid {n : ℕ} (w : Cell n → Fin 8) : Prop :=
  (∀ u v, Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 2 → w u ≠ w v) ∧
  ∀ u c, c < w u → ∃ v, 3*v.1.val+v.2.val < 3*u.1.val+u.2.val ∧ w v = c

noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.card {w : Cell n → Fin 8 // valid w}

open PowerSeries in
theorem main :
    (∀ n : ℕ, 6 < n → (a n : ℤ) =
        211*a (n-1)-9385*a (n-2)+110913*a (n-3)-253890*a (n-4)) ∧
    ((1-3*X)*(1-14*X)*(1-39*X)*(1-155*X) * PowerSeries.mk (fun n => (a n : ℤ)) =
      X*(3-599*X+21972*X^2-138229*X^3-495045*X^4+558558*X^5)) ∧
    (∀ n : ℕ, 2 < n →
      a n = 3^n+5*2^(n-1)*7^(n-2)+14*5^(n-3)*31^(n-2)+10*39^(n-2)) := by
  sorry

end OMA.S_oeis_a222892
