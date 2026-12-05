import Mathlib

/-!
# Pre-cosheaf of connected components

Source: https://mathoverflow.net/questions/233317
Credit: @Aryan-Poonacha
Ask: In case that Y is not locally-connected: Why can $\mathcal{F}$ fail to be cosheaf?
No asks omitted. There was no accepted answer on 2026-11-29 UTC.
The answer and the example below are my own.
I take X = Y and f to be the identity, so inverse images of opens are the
opens themselves. The cosheaf axiom requires the global component set to be
the pushout for each two-open cover. The two maps to Bool below agree on
overlap components (tested on representatives) but have no global extension.
-/
namespace OMA.S_mo_233317

theorem main :
    ∃ (Y : Type) (t : TopologicalSpace Y), letI := t
      ¬ LocallyConnectedSpace Y ∧ ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧
        ∃ (a : ConnectedComponents U → Bool) (b : ConnectedComponents V → Bool),
          (∀ (y : Y) (hu : y ∈ U) (hv : y ∈ V),
            a (.mk ⟨y,hu⟩) = b (.mk ⟨y,hv⟩)) ∧
          ¬ ∃ h : ConnectedComponents Y → Bool,
            (∀ u : U, h (.mk u.val) = a (.mk u)) ∧
            (∀ v : V, h (.mk v.val) = b (.mk v)) := by
  sorry

end OMA.S_mo_233317
