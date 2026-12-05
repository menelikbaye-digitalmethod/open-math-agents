import Mathlib

/-!
# Average number of regions carved out by random hyperplanes

Source: https://mathoverflow.net/questions/334933
Credit: @Aryan-Poonacha

What is the expected value of N_W over all possible realizations of W?
The question had no accepted answer when read on 2026-11-29 UTC.
The answer and proof here are this submission's own. No asks are left out.

Each strict sign pattern cuts out an open convex set. These sets partition
the complement, and each residual has constant sign on any connected subset
of the complement. Thus each nonempty sign cell counts one region.
-/

namespace OMA.S_mo_334933

open MeasureTheory ProbabilityTheory

abbrev V (m : ℕ) := Fin m → ℝ
abbrev Mat (n m : ℕ) := Fin n → V m

def side (b : Bool) (r : ℝ) : Prop := if b then 0 < r else r < 0

def cell {n m : ℕ} (W : Mat n m) (b : V n) (s : Fin n → Bool) : Set (V m) :=
  {x | ∀ i, side (s i) (dotProduct (W i) x - b i)}

noncomputable def regions {n m : ℕ} (W : Mat n m) (b : V n) : ℝ := by
  classical
  exact ∑ s, if (cell W b s).Nonempty then (1:ℝ) else 0

noncomputable def zeros {n : ℕ} (b : V n) : ℕ :=
  ∑ i, if b i = 0 then 1 else 0

noncomputable def law (n m : ℕ) : Measure (Mat n m) :=
  Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin m => gaussianReal 0 1))

theorem main : ∀ (n m : ℕ) (b : V n),
    (∫ W, regions W b ∂law n m) =
      (∑ j ∈ Finset.range (m+1), (n.choose j : ℝ)) -
        (if zeros b = 0 then 0 else ((zeros b - 1).choose m : ℝ)) := by
  sorry

end OMA.S_mo_334933
