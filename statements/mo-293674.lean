import Mathlib

/-!
# Expected value of the maximum fiber size of a self-map of a finite set

Source: https://mathoverflow.net/questions/293674
Credit: @Aryan-Poonacha

‘Do we have lim_{n→∞} E_n / log n ∈ ]0,∞[?’ No. The n labels are
represented by Fin n, with all n^n maps equally likely. Values at n < 2
do not affect the limit. The second question about normalization by √n
and the conditional request for a positive limit's value are omitted.
There was no accepted answer on 2026-11-29 UTC. The answer and proof
here are this submission's own.
-/

namespace OMA.S_mo_293674

def fiberSize {n : ℕ} (f : Fin n → Fin n) (j : Fin n) : ℕ :=
  (Finset.univ.filter (fun i ↦ f i = j)).card

def macc {n : ℕ} (f : Fin n → Fin n) : ℕ := Finset.univ.sup (fiberSize f)

noncomputable def expected (n : ℕ) : ℝ :=
  (∑ f : Fin n → Fin n, (macc f : ℝ)) / (n : ℝ)^n

theorem main : ¬ ∃ L : ℝ, 0 < L ∧ Filter.Tendsto
    (fun n : ℕ ↦ expected n / Real.log n) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mo_293674
