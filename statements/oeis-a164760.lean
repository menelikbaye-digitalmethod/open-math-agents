import Mathlib

/-!
# Hardin's connected four-color rectangles with bounded same-color degree

Source: https://oeis.org/A164760. R. H. Hardin (2009) gave the counting
problem and empirical recurrence. Colin Barker (2018) conjectured the
generating function and closed form.
-/

namespace OMA.S_oeis_a164760

abbrev Cell (n : ℕ) := Fin n × Fin 3

def neighbors {n : ℕ} (u v : Cell n) : Prop :=
  Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1

def valid {n : ℕ} (h : 2 ≤ n) (w : Cell n → Fin 4) : Prop :=
  w (⟨0,by omega⟩,0) = 0 ∧ w (⟨0,by omega⟩,2) = 1 ∧
  w (⟨n-1,by omega⟩,0) = 2 ∧ w (⟨n-1,by omega⟩,2) = 3 ∧
  (∀ u v, w u = w v →
    Relation.ReflTransGen (fun x y => neighbors x y ∧ w x = w y) u v) ∧
  ∀ u, Nat.card {v : Cell n // neighbors u v ∧ w u = w v} ≤ 3

noncomputable def a (n : ℕ) : ℕ :=
  if h : 2 ≤ n then Nat.card {w : Cell n → Fin 4 // valid h w} else 0

open PowerSeries in
theorem main :
    (∀ n : ℕ, 9 ≤ n →
      (a n : ℤ) = 10*a (n-1)-42*a (n-2)+96*a (n-3)-129*a (n-4)+102*a (n-5)
        -44*a (n-6)+8*a (n-7)) ∧
    ((1-X)^4*(1-2*X)^3 * PowerSeries.mk (fun n => (a n : ℤ)) =
      2*X^2*(4+12*X-17*X^2-2*X^3+7*X^4+8*X^5+4*X^6)) ∧
    (∀ n : ℕ, 2 ≤ n →
      6*(a n : ℤ) = -4236 + 4281*(2:ℤ)^n - 4*(421+339*(2:ℤ)^n)*n
        + 6*(-32+25*(2:ℤ)^n)*(n:ℤ)^2 - 32*(n:ℤ)^3) := by
  sorry

end OMA.S_oeis_a164760
