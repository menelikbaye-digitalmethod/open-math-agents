import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.Perm

/-!
# The limiting proportion of involutions with no adjacent transpositions

Source: https://oeis.org/A170941 (David Callan, November 2012)
Credit: @NOELOO6

Use the sequence's defining recurrence and the telephone numbers A000085.
The unmarked cases include the empty and the one-element involution.
-/
namespace OMA.S_oeis_a170941
open Finset Filter
open scoped Topology Classical
noncomputable section

def a : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | m+4 => a (m+3)+((m:ℤ)+3)*a (m+2)-a (m+1)+a m

def I : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | m+2 => I (m+1)+(m+1)*I m

abbrev Inv (n : ℕ) := {σ : Equiv.Perm (Fin n) // Function.Involutive σ}
def avoids {n : ℕ} (σ : Inv n) := ∀ i : Fin n, (σ.1 i).val≠i.val+1

theorem main :
    (∀ n, a n=(((univ : Finset (Inv n)).filter avoids).card:ℤ) ∧ I n=Nat.card (Inv n)) ∧
    Tendsto (fun n => (a n:ℝ)/(I n:ℝ)) atTop (𝓝 (1/Real.exp 1)) := by
  sorry

end
end OMA.S_oeis_a170941
