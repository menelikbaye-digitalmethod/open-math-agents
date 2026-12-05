import Mathlib

namespace OMA.S_mo_203588

open scoped BigOperators

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Diagonal (n : ℕ) := Fin (2 * n - 1)

def anti {n : ℕ} (p : Cell n) : Diagonal n :=
  ⟨p.1.val + p.2.val, by omega⟩

def diag {n : ℕ} (p : Cell n) : Diagonal n :=
  ⟨p.1.val + (n - 1 - p.2.val), by omega⟩

def Feasible {n : ℕ} (a b : Diagonal n → ℝ) (w : Cell n → ℝ) : Prop :=
  (∀ p, w p ∈ Set.Icc 0 1) ∧ (∑ p, w p) = 1 ∧
    (∀ i, (∑ p with anti p = i, w p) = a i) ∧
    (∀ i, (∑ p with diag p = i, w p) = b i)

/-- Feasibility is characterized by the dual inequalities for the transportation
problem whose allowed edges are the intersections of diagonals and antidiagonals. -/
theorem main :
    ∀ (n : ℕ) (a b : Diagonal n → ℝ),
      (∃ w, Feasible a b w) ↔
      ∀ (u v : Diagonal n → ℝ) (c : ℝ),
        (∀ p : Cell n, u (anti p) + v (diag p) ≤ c) →
        (∑ i, u i * a i) + (∑ i, v i * b i) ≤ c := by
  sorry

end OMA.S_mo_203588
