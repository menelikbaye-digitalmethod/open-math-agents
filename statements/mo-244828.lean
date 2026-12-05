import Mathlib

/-!
# Annihilating and exploding multiparticle walks
Source: https://mathoverflow.net/questions/244828/multi-particle-random-walks.
In dimension one each child has at most two occupied parents. Two arrivals
annihilate, so propagation for fixed arrows is linear over the two-element field.
At time horizon t the cycle of length 2t+3 contains an injective copy of the
whole light cone [-t,t] reached from the seed. A return in three dimensions
means a visit at a strictly positive time.
-/
namespace OMA.S_mo_244828

noncomputable section
open Classical Filter
open scoped Matrix Topology

abbrev Bit := ZMod 2
abbrev Site (t : ℕ) := ZMod (2*t+3)
abbrev History (t : ℕ) := Fin t → Site t → Fin 3

/-- Arrows 0,1,2 send a child left, right, and both ways, respectively. -/
def weight (p : ℝ) (a : Fin 3) : ℝ := if a = 2 then p else (1-p)/2

def historyWeight {t : ℕ} (p : ℝ) (h : History t) : ℝ :=
  ∏ k, ∏ x, weight p (h k x)

def layer {t : ℕ} (a : Site t → Fin 3) : Matrix (Site t) (Site t) Bit :=
  fun x y =>
    (if y = x-1 ∧ a x ≠ 1 then 1 else 0) +
    (if y = x+1 ∧ a x ≠ 0 then 1 else 0)

def transfer {t : ℕ} (h : History t) : Matrix (Site t) (Site t) Bit :=
  (List.ofFn (fun k => layer (h k))).prod

def extinctBy (p : ℝ) (t : ℕ) : ℝ :=
  ∑ h : History t, historyWeight p h * (if transfer h 0 = 0 then 1 else 0)

def signBit (x : Bit) : ℝ := if x = 0 then 1 else -1

/-- Run random terminal fair marks backwards through the same arrows. -/
def dualMean (p : ℝ) (t : ℕ) : ℝ :=
  ∑ h : History t, historyWeight p h *
    ((∑ b : Site t → Bit, signBit ((transfer h *ᵥ b) 0)) /
      Fintype.card (Site t → Bit))

def backwardBit (a : Fin 3) (l r : Bit) : Bit :=
  (if a ≠ 1 then l else 0) + (if a ≠ 0 then r else 0)

abbrev Box (n : ℕ) := Fin 3 → ZMod (2*n+1)
abbrev Walk (n : ℕ) := Fin n → Fin 6

/-- Adding the six possible unit steps. The side length 2n+1 distinguishes
all unwrapped endpoint coordinates attained by n steps. -/
def endpoint {n : ℕ} (a : Walk n) : Box n := fun j =>
  ∑ k, if (a k).val = 2*j.val then 1 else if (a k).val = 2*j.val+1 then -1 else 0

def endpointMass {n : ℕ} (x : Box n) : ℝ :=
  ((Finset.univ.filter (fun a : Walk n => endpoint a = x)).card : ℝ) / Fintype.card (Walk n)

/-- Expected number of descendants at the starting site after 2n steps in the
exploding model, using time reversal at the midpoint and the offspring mean. -/
def returnMean (p : ℝ) (n : ℕ) : ℝ :=
  (1+p)^(2*n) * ∑ x : Box n, (endpointMass x)^2

abbrev Point := Fin 3 → ℤ

/-- Probability of avoiding the origin for the next n generations in the
exploding model starting from one particle. Sibling displacements at a split
are opposite; after this split their subtrees evolve independently. -/
def avoid (p : ℝ) : ℕ → Point → ℝ
  | 0, _ => 1
  | n+1, x =>
    let q := fun y : Point => if y = 0 then 0 else avoid p n y
    (∑ k : Fin 3,
      let a := q (x + Pi.single k 1)
      let b := q (x - Pi.single k 1)
      (1-p)/2 * (a+b) + p*a*b) / 3

/-- The first equality holds at each finite horizon and hence determines the
eventual extinction probability by taking the supremum. The next equality
identifies the one-site dual transition probabilities. -/
theorem main : ∀ p : ℝ, 0 < p → p < 1 →
    (∀ t, extinctBy p t = dualMean p t) ∧
    (∀ l r : Bit, (∑ a : Fin 3, weight p a * (if backwardBit a l r = 1 then 1 else 0)) =
      if l = 0 ∧ r = 0 then 0 else if l = r then 1-p else (1+p)/2) ∧
    Tendsto (fun n => avoid p n 0) atTop (𝓝 0) := by
  sorry

end
end OMA.S_mo_244828
