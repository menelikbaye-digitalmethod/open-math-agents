import Mathlib

/-! # Hitting time of the first quadrant for a 2-d random walk
Source: https://mathoverflow.net/questions/184381 -/
namespace OMA.S_mo_184381
noncomputable section
abbrev Point := ℝ × ℝ

def quadrant (x : Point) : Bool := decide (0 ≤ x.1 ∧ 0 ≤ x.2)

def step (x : Point) (s : Fin 4) : Point :=
  if s = 0 then (x.1+1,x.2) else if s = 1 then (x.1-1,x.2) else if s = 2 then (x.1,x.2+1) else (x.1,x.2-1)

def words : ℕ → List (List (Fin 4))
  | 0 => [[]]
  | n + 1 => (List.finRange 4).flatMap (fun s => (words n).map (List.cons s))

/-- No visit to the quadrant at any of the times 0,...,n. -/
def safe : Point → List (Fin 4) → Bool
  | x, [] => !quadrant x
  | x, s :: w => !quadrant x && safe (step x s) w

/-- The first visit to the quadrant occurs at the final time of this word. -/
def hitAt : Point → List (Fin 4) → Bool
  | x, [] => quadrant x
  | x, s :: w => !quadrant x && hitAt (step x s) w

def C : ℕ → Point → ℕ
  | 0, x => if quadrant x then 0 else 1
  | n + 1, x => if quadrant x then 0 else
      C n (step x 0) + C n (step x 1) + C n (step x 2) + C n (step x 3)

/-- Uniform finite-word probability of the event that the hitting time is greater than n. -/
def survivalProbability (n : ℕ) (x : Point) : ℚ :=
  ((words n).countP (safe x) : ℚ) / (words n).length

/-- Uniform finite-word probability of a first hit exactly at time n. -/
def hittingProbability (n : ℕ) (x : Point) : ℚ :=
  ((words n).countP (hitAt x) : ℚ) / (words n).length

theorem main : ∀ (n : ℕ) (x : Point),
    survivalProbability n x = (C n x : ℚ) / (4 : ℚ)^n ∧
    hittingProbability 0 x = (if quadrant x then 1 else 0) ∧
    hittingProbability (n + 1) x =
      (C n x : ℚ) / 4^n - (C (n+1) x : ℚ) / 4^(n+1) := by sorry

end
end OMA.S_mo_184381
