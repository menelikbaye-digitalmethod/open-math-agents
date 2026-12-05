import Mathlib
/-!
# The naive quaternionic Veronese formula is not well defined
The equivalent projective pairs (j,1) and (ji,i) give incompatible
quadratic triples (z²,zw,w²): no single right quaternionic scalar takes
the first triple to the second. This makes explicit the noncommutativity
obstruction mentioned in the question.
Source: https://mathoverflow.net/questions/57501
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_57501

open Quaternion

def qi : Quaternion ℚ := ⟨0,1,0,0⟩
def qj : Quaternion ℚ := ⟨0,0,1,0⟩

theorem main : ¬ ∃ q : Quaternion ℚ,
  (qj*qj)*q = (qj*qi)*(qj*qi) ∧
  (qj*1)*q = (qj*qi)*(1*qi) ∧
  (1*1)*q = (1*qi)*(1*qi) := by sorry
end OMA.S_mo_57501