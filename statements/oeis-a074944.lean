import Mathlib
namespace OMA.S_oeis_a074944

def eligible (n : ℕ) :=
  (Finset.Icc 1 n).filter fun k => n.gcd k = k.divisors.card

def a (n : ℕ) := (eligible n).card

def total (N : ℕ) := ∑ n ∈ Finset.Icc 1 N, a n

open Filter in
def Statement : Prop :=
  (∀ᶠ N : ℕ in atTop, (Real.log 2 / 8192) * (N:ℝ)^2 / Real.log N ≤ total N) ∧
  Tendsto (fun N : ℕ => (total N:ℝ) / (N*Real.log N)) atTop atTop ∧
  ¬ ∃ c : ℝ, 1/2 < c ∧ c < 3/5 ∧
    Tendsto (fun N : ℕ => (total N:ℝ) / (c*N*Real.log N)) atTop (nhds 1)

theorem main : Statement := by sorry
end OMA.S_oeis_a074944
