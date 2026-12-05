import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi

/-!
# The extremal size of a uniform multiply intersecting family

Source: https://mathoverflow.net/questions/21520, specifically the proposed
sharp general bound in Conjecture 1 of Tokushige (2007) cited in the question.
See also Frankl–Wang, "On r-wise t-intersecting uniform families" (2025),
Conjecture 1.2, equation (1.2), https://doi.org/10.1007/s00493-025-00166-y.

An r-tuple of members may repeat sets, as in Definition 1.1 of Frankl–Wang.
On the zero-based ground set Fin n, the canonical i-th Frankl family contains
the k-sets that miss at most i of the first t+r*i elements. These families
are themselves r-wise t-intersecting since r members together miss at most
r*i points of that block. The universal upper bound below is therefore exactly
the proposed maximum, not a conjecture about uniqueness of extremizers.
-/

namespace OMA.S_mo_21520

def frankl (n k r t i : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter
    (fun A => t + (r - 1) * i ≤ (A.filter fun x => x.val < t + r * i).card)

def multiInter {n : ℕ} (r t : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ a : Fin r → Finset (Fin n), (∀ j, a j ∈ F) →
    t ≤ (Finset.univ.filter (fun x : Fin n => ∀ j, x ∈ a j)).card

theorem main : ∀ (n k r t : ℕ), 2 ≤ r → 1 ≤ t → t ≤ k → k ≤ n →
    ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → multiInter r t F →
    ∃ i : ℕ, t + r * i ≤ n ∧ F.card ≤ (frankl n k r t i).card := by
  sorry

end OMA.S_mo_21520
