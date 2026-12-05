import Mathlib

namespace OMA.S_arxiv_2211_14482

open Filter
open scoped Topology

private abbrev Grid (s : ℕ) := Fin s × Fin s

private def adjacent {s : ℕ} (a b : Grid s) : Prop :=
  ((a.1.val : ℤ) - (b.1.val : ℤ)).natAbs +
    ((a.2.val : ℤ) - (b.2.val : ℤ)).natAbs = 1

private def rookConnected {s : ℕ} (A : Set (Grid s)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A,
    Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ adjacent x y) a b

/-- The piece containing the lower-left cell is chosen as the
representative of an unordered pair of pieces. -/
private noncomputable def gerrymanderCount (l : ℕ) : ℕ :=
  if l = 0 then 1 else
    {A : Set (Grid (2 * l)) | A.ncard = 2 * l ^ 2 ∧
      (∃ a ∈ A, a.1.val = 0 ∧ a.2.val = 0) ∧
      rookConnected A ∧ rookConnected Aᶜ}.ncard

private noncomputable def crossingWalkCount (l : ℕ) : ℕ :=
  {p : List (Grid (l + 1)) | p.Nodup ∧ p.IsChain adjacent ∧
    p.head? = some (0, 0) ∧ p.getLast? = some (Fin.last l, Fin.last l)}.ncard

/-- Guttmann and Jensen, arXiv:2211.14482
(https://arxiv.org/html/2211.14482), equal-area case in the introduction.
The `2*l` square has the same area growth constant as the corner-to-corner
walks in (2). The conjectured subleading growth has an exponential factor
in `l` and the exact power `3/4`. The constant factor absorbs `2^(3/4)`. -/
theorem main :
    ∃ growth linear amplitude : ℝ, 1 < growth ∧ 0 < linear ∧ 0 < amplitude ∧
      Tendsto (fun l : ℕ => (crossingWalkCount l : ℝ) ^ (1 / (l : ℝ) ^ 2))
        atTop (𝓝 growth) ∧
      Tendsto (fun l : ℕ => (gerrymanderCount l : ℝ) /
        (growth ^ (4 * l ^ 2) * linear ^ l * (l : ℝ) ^ (3 / 4 : ℝ)))
        atTop (𝓝 amplitude) := by
  sorry

end OMA.S_arxiv_2211_14482
