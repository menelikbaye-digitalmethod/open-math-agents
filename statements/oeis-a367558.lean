import Mathlib

/-!
# The consecutive-term ratio conjecture for OEIS A367558

Source: https://oeis.org/A367558. The sequence was submitted by
Alexander Kuleshov, and the limit was conjectured by Václav Kotešovec.
On a board with side length n=m+1 the coordinates run from 0 through m.
The four listed knight moves are precisely the ones that decrease
Manhattan distance to the target among moves staying in this square.
Each raises the coordinate sum by at least one, so the path length is
at most 2*m. The Lean index n is the board side length.
-/

namespace OMA.S_oeis_a367558

open Finset Filter
open scoped Topology

abbrev Step := Fin 4
abbrev Point := ℤ × ℤ
abbrev Word (t : ℕ) := Fin t → Step

def vector : Step → Point := ![(-1,2), (2,-1), (1,2), (2,1)]

def endpoint {t : ℕ} (word : Word t) : Point := ∑ i, vector (word i)

def diagonal (m : ℕ) : Point := (m,m)

def takeWord {t : ℕ} (word : Word t) (k : ℕ) (hk : k ≤ t) : Word k :=
  fun i => word ⟨i, i.isLt.trans_le hk⟩

def inBoard (m : ℕ) (z : Point) : Prop :=
  0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 ≤ m ∧ z.2 ≤ m

instance (m : ℕ) (z : Point) : Decidable (inBoard m z) := by
  unfold inBoard
  infer_instance

def onBoard {t : ℕ} (m : ℕ) (word : Word t) : Prop :=
  ∀ k : Fin (t+1), inBoard m (endpoint (takeWord word k.val (by omega)))

instance {t m : ℕ} (word : Word t) : Decidable (onBoard m word) := by
  unfold onBoard
  infer_instance

def fixedBoardPaths (m t : ℕ) : Finset (Word t) :=
  univ.filter fun word => endpoint word = diagonal m ∧ onBoard m word

def count (m : ℕ) : ℕ := ∑ t ∈ range (2*m+1), (fixedBoardPaths m t).card

def a (n : ℕ) : ℕ := count (n-1)

theorem main :
    ∃ d : ℝ, d^3-4*d^2-8*d-4=0 ∧
      (∀ x : ℝ, x^3-4*x^2-8*x-4=0 → x=d) ∧
      Tendsto (fun n : ℕ => (a (n+1):ℝ)/a n) atTop (𝓝 d) := by
  sorry

end OMA.S_oeis_a367558
