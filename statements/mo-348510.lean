import Mathlib

/-!
# Corners in a directed percolation path

Source: https://mathoverflow.net/questions/348510
Credit: @strickvl

Every east or north bond in the square is independently open with probability p.
A corner is a change of direction between consecutive steps. The event Many
also requires every straight segment to have length at most two. The last
inequality is the conditional probability given that a directed path exists.
-/

namespace OMA.S_mo_348510
open Finset


namespace CornerEmbedding

abbrev Vertex := ℕ × ℕ

abbrev Edge := Vertex × Bool

def step (v : Vertex) (b : Bool) : Vertex :=
  if b then (v.1 + 1, v.2) else (v.1, v.2 + 1)

def trace (v : Vertex) : List Bool → List Edge
  | [] => []
  | b :: l => (v,b) :: trace (step v b) l

def finish (v : Vertex) : List Bool → Vertex
  | [] => v
  | b :: l => finish (step v b) l

def Open (w : Edge → Prop) (v : Vertex) (l : List Bool) : Prop :=
  ∀ e ∈ trace v l, w e

def corners : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a::b::l => (if a = b then 0 else 1) + corners (b::l)

def shortRuns : List Bool → Prop
  | a::b::c::l => (a ≠ b ∨ b ≠ c) ∧ shortRuns (b::c::l)
  | _ => True

end CornerEmbedding

namespace BondTransfer
noncomputable section
variable {E : Type*} [Fintype E]

def weight (p : ℝ) (D : Finset E) : ℝ := by
  classical exact ∏ e, if e ∈ D then p else 1-p

def prob (p : ℝ) (G : Finset E → Prop) : ℝ := by
  classical exact ∑ D, if G D then weight p D else 0

end
end BondTransfer

namespace CornerModel
open Finset CornerEmbedding

def box (n : ℕ) : Finset Edge :=
  (((range (n+1)) ×ˢ (range (n+1))) ×ˢ (univ : Finset Bool)).filter fun e =>
    (step e.1 e.2).1 ≤ n ∧ (step e.1 e.2).2 ≤ n

abbrev E (n : ℕ) := ↥(box n)

def isOpen {n : ℕ} (D : Finset (E n)) (e : Edge) : Prop :=
  ∃ x ∈ D, (x : Edge) = e

def Connect (n : ℕ) (D : Finset (E n)) : Prop :=
  ∃ w : List Bool, finish (0,0) w = (n,n) ∧ Open (isOpen D) (0,0) w

def Many (n : ℕ) (turns : ℝ) (D : Finset (E n)) : Prop :=
  ∃ w : List Bool, finish (0,0) w = (n,n) ∧ Open (isOpen D) (0,0) w ∧
    turns ≤ (corners w : ℝ) ∧ shortRuns w

end CornerModel

open BondTransfer CornerModel

theorem main : ∀ ε : ℝ, 0 < ε → ε < 2 →
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧ ∃ N : ℕ,
      ∀ (p : ℝ) (n : ℕ), p₀ ≤ p → p ≤ 1 → N ≤ n →
        0 < prob p (Connect n) ∧
        1/4 ≤ prob p (Many n (ε*n)) ∧
        1/4 ≤ prob p (Many n (ε*n)) / prob p (Connect n) := by
  sorry

end OMA.S_mo_348510
