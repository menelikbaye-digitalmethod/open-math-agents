import Mathlib
namespace OMA.S_oeis_a229118

def tri (n : ℕ) := n*(n+1)/2
def lowerRoot (n : ℕ) := (tri n).sqrt
def below (n : ℕ) := tri n-(lowerRoot n)^2
def above (n : ℕ) := (lowerRoot n+1)^2-tri n
def distance (n : ℕ) := min (below n) (above n)
def nearestRoot (n : ℕ) := if below n ≤ above n then lowerRoot n else lowerRoot n+1
def nearestSquare (n : ℕ) := (nearestRoot n)^2
noncomputable def average (N : ℕ) : ℝ := (∑ j ∈ Finset.range N, (distance (j+1):ℝ))/N

noncomputable def runningMax (N : ℕ) : ℝ :=
  (Finset.range (N+1)).sup' (⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩) (fun n => (distance n:ℝ)/n)

open Filter in
def Statement : Prop :=
  Tendsto (fun n : ℕ=>average n/n) atTop (nhds (1/(4*Real.sqrt 2))) ∧
  Tendsto (fun n : ℕ=>average n/Real.sqrt (nearestSquare n)) atTop (nhds (1/4)) ∧
  ¬Tendsto (fun n : ℕ=>average n/(Real.sqrt (nearestSquare n)/2)) atTop (nhds 1) ∧
  Tendsto runningMax atTop (nhds (1/Real.sqrt 2)) ∧
  (∀ n : ℕ, (distance n:ℝ) ≤ n/Real.sqrt 2) ∧
  (∀ ε : ℝ, 0<ε → ∀ N : ℕ, ∃ n : ℕ, N≤n ∧ 0<n ∧ 1/Real.sqrt 2-ε < (distance n:ℝ)/n)

theorem main : Statement := by sorry
end OMA.S_oeis_a229118
