import Mathlib
/-! # What is the expected Cheeger constant of a random graph?
https://mathoverflow.net/questions/139304

Alternative random graph model on `2*m` vertices: start with the fixed perfect matching pairing `(i,false)` with `(i,true)`, and with probability `p` add all remaining edges. Thus `avg` is expectation under the two-point law. Graphs are represented by neighbor sets; `vol` sums degrees and `cut` counts edges leaving a set. Empty-volume sets are excluded from the Cheeger infimum. This gives an answer for an alternative model, not for independent-edge random graphs. -/
namespace OMA.S_mo_139304
abbrev V (m : ℕ) := Fin m × Bool
def matching (m : ℕ) (v : V m) : Finset (V m) := {(v.1, !v.2)}
def complete (m : ℕ) (v : V m) : Finset (V m) := Finset.univ.erase v
def vol {m} (g : V m → Finset (V m)) (s : Finset (V m)) := ∑ v ∈ s, (g v).card
def cut {m} (g : V m → Finset (V m)) (s : Finset (V m)) := ∑ v ∈ s, (g v \ s).card
noncomputable def h {m} (g : V m → Finset (V m)) : ℝ := sInf {x | ∃ s, 0 < vol g s ∧ 2 * vol g s ≤ vol g Finset.univ ∧ x = (cut g s : ℝ) / vol g s}
noncomputable def avg (m : ℕ) (p : ℝ) (f : (V m → Finset (V m)) → ℝ) := (1-p)*f (matching m) + p*f (complete m)
theorem main : ∀ (m : ℕ), 2 ≤ m → ∀ p : ℝ, 0 ≤ p → p ≤ 1 → let c : ℝ := m / (2*m-1); avg m p (@h m) = p*c ∧ avg m p (fun g => (h g - avg m p (@h m))^2) = p*(1-p)*c^2 := by sorry
end OMA.S_mo_139304
