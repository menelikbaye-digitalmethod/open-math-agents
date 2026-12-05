import Mathlib

namespace OMA.S_oeis_a163801

inductive Kind where
  | D | C | X
  deriving Inhabited, DecidableEq

/-- X is the right-hand intermediate node in Platt's D template. -/
def rule : Kind → List Kind
  | .D => [.D,.C,.X]
  | .C => [.C]
  | .X => [.D]

def level : ℕ → List Kind
  | 0 => [.D]
  | n+1 => (level n).flatMap rule

/-- Position of the first child of the i-th label in the infinite block word. -/
def boundary (w : ℕ → Kind) : ℕ → ℕ
  | 0 => 0
  | i+1 => boundary w i + (rule (w i)).length

def IsPlatt (a : ℕ → ℕ) : Prop :=
  a 0=0 ∧ a 1=1 ∧ ∀ n, a (n+2) = n+2-a (a n)

/-- All finite substitutions from D are prefixes of the infinite word. -/
def Generated (w : ℕ → Kind) : Prop :=
  ∀ t i, (h : i < (level t).length) → w i=(level t)[i]

def Ordered (a : ℕ → ℕ) (w : ℕ → Kind) : Prop :=
  (∀ i j, a (j+2)=i+2 ↔ boundary w i ≤ j ∧ j < boundary w (i+1)) ∧
  ∀ i j, (h : j < (rule (w i)).length) → w (boundary w i+j)=(rule (w i))[j]

/-- Platt's nested recurrence uniquely defines a sequence whose ordered
preimages from label 2 onwards have the iterated D and C template. The root
label 2 is its own first preimage. The initial labels 0 and 1 are fixed. -/
def Statement : Prop :=
  ∃ (a : ℕ → ℕ) (w : ℕ → Kind), IsPlatt a ∧ (∀ b, IsPlatt b → b=a) ∧
    a 2=2 ∧ Generated w ∧ Ordered a w

theorem main : Statement := by sorry

end OMA.S_oeis_a163801

