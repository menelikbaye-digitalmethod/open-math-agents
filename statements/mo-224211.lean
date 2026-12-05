import Mathlib

/-!
# Comparison of Constrained Optimization Methods

Source: https://mathoverflow.net/questions/224211
Credit: @pq321

Compare the basic SQP filter in Fletcher and Leyffer, Algorithm 1, with the
general filter in Periçaro, Ribeiro and Karas, Algorithm 2.1 of the linked
preprint. The question asks about stored entries and use of the violation
coordinate. The same accepted first step separates the permanent filters,
and a test point separates their acceptance regions at the next iteration.
-/

namespace OMA.S_mo_224211

abbrev Entry := ℝ × ℝ

def dominates (p q : Entry) : Prop := p.1 ≤ q.1 ∧ p.2 ≤ q.2

def allowed (F : Set Entry) (q : Entry) : Prop := ∀ p ∈ F, ¬ dominates p q

/-- Called on an accepted step of the basic SQP algorithm. -/
def basicUpdate (F : Set Entry) (q : Entry) : Set Entry :=
  insert q {p ∈ F | ¬ dominates q p}

inductive Rule where
  | rectangle
  | slant

/-- Equations (3) and (4), in objective and violation coordinates. -/
def forbidden (r : Rule) (α : ℝ) (p q : Entry) : Prop :=
  (match r with
   | .rectangle => p.1 - α * p.2 ≤ q.1
   | .slant => p.1 ≤ q.1 + α * q.2) ∧ (1 - α) * p.2 ≤ q.2

def generalAllowed (r : Rule) (α : ℝ) (F : Set Entry) (p q : Entry) : Prop :=
  ∀ e ∈ insert p F, ¬ forbidden r α e q

/-- The old iterate is the temporary entry. Subsumption of forbidden regions
is tested on realizable points, as in the preprint. -/
def generalUpdate (eval : ℝ → Entry) (r : Rule) (α : ℝ)
    (F : Set Entry) (p q : Entry) : Set Entry :=
  if q.1 < p.1 then F else
    insert p {e ∈ F | ¬ ∀ x, forbidden r α e (eval x) → forbidden r α p (eval x)}

/-- Minimize (x-2)² subject to x² ≤ 1/4. -/
noncomputable def values (x : ℝ) : Entry := ((x - 2)^2, max 0 (x^2 - 1/4))

/-- At zero with multiplier zero, the QP objective omitting its constant. -/
def model (d : ℝ) : ℝ := d^2 - 4*d

theorem main :
    (∀ d ∈ Set.Icc (-1 : ℝ) 1, d ≠ 1 → model 1 < model d) ∧
    ∀ r : Rule, ∃ x₁ z : ℝ,
      x₁ = 1 ∧ allowed ∅ (values x₁) ∧
      generalAllowed r (1/2) ∅ (values 0) (values x₁) ∧
      basicUpdate ∅ (values x₁) ≠
        generalUpdate values r (1/2) ∅ (values 0) (values x₁) ∧
      allowed (basicUpdate ∅ (values x₁)) (values z) ∧
      ¬ generalAllowed r (1/2)
        (generalUpdate values r (1/2) ∅ (values 0) (values x₁)) (values x₁) (values z) := by
  sorry

end OMA.S_mo_224211
