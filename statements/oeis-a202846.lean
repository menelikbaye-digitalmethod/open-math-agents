import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic

/-!
# Odd stacks in secondary structures
Emeric Deutsch's A202846 and R. J. Mathar's conjecture of July 26, 2022.
Source: https://oeis.org/A202846. A stack is a maximal consecutive nested chain.
-/
namespace OMA.S_oeis_a202846

def valid (s : Finset (ℕ × ℕ)) : Prop :=
  (∀ e ∈ s, e.1+1 < e.2) ∧
    ∀ e ∈ s, ∀ f ∈ s, e ≠ f →
      e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 ∧
      ¬ (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2)

noncomputable def oddStacks (n : ℕ) (s : Finset (ℕ × ℕ)) : ℕ := by
  classical
  exact (s.filter (fun e =>
    (¬ ∃ f ∈ s, f.1+1 = e.1 ∧ e.2+1 = f.2) ∧
    ((Finset.range n).filter (fun k =>
      ∀ t ∈ Finset.range (k+1), (e.1+t,e.2-t) ∈ s)).card % 2 = 1)).card

noncomputable def a (n : ℕ) : ℤ := by
  classical
  exact ∑ s ∈ (((Finset.range n).product (Finset.range n)).powerset.filter valid),
    (oddStacks n s : ℤ)

def p (j : ℕ) (n : ℤ) : ℤ :=
  match j with
  | 0 => (n+2)*(13230*n^2-96611*n+147133)
  | 1 => -44206*n^3+292903*n^2-261197*n-341332
  | 2 => 2*(17746*n^3-141629*n^2+231187*n+123600)
  | 3 => 2*(-26460*n^3+157889*n^2-64195*n-381418)
  | 4 => 2*(35492*n^3-320849*n^2+745453*n-240088)
  | 5 => 2*(-13230*n^3+98869*n^2-160610*n-79637)
  | 6 => 48722*n^3-428591*n^2+982443*n-433110
  | 7 => -(n-6)*(17746*n^2-68387*n+43705)
  | _ => 0

theorem main : ∀ n : ℕ, 7 ≤ n → ∑ j ∈ Finset.range 8, p j n * a (n-j) = 0 := by
  sorry

end OMA.S_oeis_a202846

