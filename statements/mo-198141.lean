import Mathlib

/-!
# Fair group tickets and uniformly random positions in a linear order

Source: https://mathoverflow.net/questions/198141
Credit: @strickvl

For a group of size s, its starting-position distribution W has coefficients
which are probabilities, with positions numbered from zero. Uniform individual
positions give W*(1+X+...+X^(s-1))=(s/N)*(1+X+...+X^(N-1)). Complexifying
the coefficients allows evaluation at roots of unity. This pins the starting
distribution and forces s to divide N.

The two proposed formulations differ already for six people grouped 3,2,1.
Three tickets can be allocated exactly and fairly, but no distribution over
the six orders of these contiguous groups gives all members uniform positions.
Randomizing the labels within each group is possible independently.
-/

namespace OMA.S_mo_198141

open Polynomial

noncomputable def block (q : ℂ[X]) (m : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range m, q^i

def sizes : Fin 3 → ℕ := ![3, 2, 1]

/-- Rows are the six orders 012, 021, 102, 120, 201, 210; columns
are the three groups. Entries give each group's zero-based start. -/
def starts : Fin 6 → Fin 3 → ℕ :=
  ![![0,3,5], ![0,4,3], ![2,0,5], ![3,0,2], ![1,4,0], ![3,1,0]]

def exactFair : Prop :=
  ∃ w : Finset (Fin 3) → ℝ, (∀ S, 0 ≤ w S) ∧ (∑ S, w S) = 1 ∧
    (∀ S, 0 < w S → (∑ i ∈ S, sizes i) = 3) ∧
    ∀ i : Fin 3, (∑ S : Finset (Fin 3), if i ∈ S then w S else 0) = 1/2

def fairOrder : Prop :=
  ∃ w : Fin 6 → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
    ∀ i : Fin 3, ∀ k : Fin 6,
      (∑ j : Fin 6, if starts j i ≤ k.val ∧ k.val < starts j i + sizes i then w j else 0) =
        (sizes i : ℝ)/6

theorem main :
    (∀ s N : ℕ, 0 < s → s ≤ N → ∀ W : ℂ[X],
      W * block X s = C ((s : ℂ)/N) * block X N ↔
        s ∣ N ∧ W = C ((s : ℂ)/N) * block (X^s) (N/s)) ∧
    exactFair ∧ ¬ fairOrder := by
  sorry

end OMA.S_mo_198141
