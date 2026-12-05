import Mathlib

/-!
# OEIS A151987: Asymptotic count of legal glass-worm configurations

Source: https://oeis.org/A151987

If the first of n glasses contains k units with 0<k<n, add those
units to the glass k places to its right and move the emptied first
glass to the end. If k=0, move the empty glass to the end. A legal
configuration keeps all amounts below n throughout the iteration.
The conjecture gives the asymptotic count (n+1)^(n+1)/exp(n).
-/

namespace OMA.S_oeis_a151987

def step {n : ℕ} (c : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : ℕ :=
  if h : i.val < n then
    let j : Fin (n + 1) := ⟨i.val + 1, by omega⟩
    c j + if j.val = c 0 then c 0 else 0
  else 0

def Legal {n : ℕ} (c : Fin (n + 1) → Fin (n + 1)) : Prop :=
  ∀ t : ℕ, ∀ i : Fin (n + 1), (step^[t]) (fun j => (c j).val) i < n + 1

noncomputable def count : ℕ → ℕ
  | 0 => 1
  | n + 1 => by
    classical
    exact ((Finset.univ : Finset (Fin (n + 1) → Fin (n + 1))).filter Legal).card

theorem main : Filter.Tendsto (fun n : ℕ =>
    (count n : ℝ) / (((n : ℝ) + 1) ^ (n + 1) / Real.exp n))
    Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a151987
