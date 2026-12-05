import Mathlib

/-!
# Joint law of the top order statistics and the last observations

Source: https://mathoverflow.net/questions/236434
Credit: @romechenko

There are m unobserved positions and k specified positions at the end
of the sample. The observed suffix and the nondecreasing top k order
statistics are specified separately. Counts below and at each proposed
order statistic account for ties. The joint probability is the
multinomial count divided by P to the power m+k.
-/

open scoped BigOperators

namespace OMA.S_mo_236434

def countAt {P n : ℕ} (x : Fin n → Fin P) (p : Fin P) : ℕ :=
  (Finset.univ.filter fun i => x i = p).card

def HasTop {P m k : ℕ} (counts : Fin P → ℕ) (top : Fin k → Fin P) : Prop :=
  ∀ j : Fin k,
    (∑ p ∈ Finset.univ.filter (fun p : Fin P => p < top j), counts p) ≤ m + j.val ∧
    m + j.val < ∑ p ∈ Finset.univ.filter (fun p : Fin P => p ≤ top j), counts p

noncomputable def jointCount {P m k : ℕ} (last top : Fin k → Fin P) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : Fin (m + k) → Fin P =>
    (∀ j : Fin k, x (j.natAdd m) = last j) ∧
      HasTop (m := m) (countAt x) top).card

noncomputable def possibleHistograms {P k : ℕ} (m : ℕ) (last : Fin k → Fin P)
    (top : Fin k → Fin P) : Finset (Fin P → Fin (m + 1)) := by
  classical
  exact Finset.univ.filter fun h =>
    (∑ p, (h p).val) = m ∧
      HasTop (m := m) (fun p => (h p).val + countAt last p) top

theorem main :
    ∀ (P m k : ℕ), 0 < P → ∀ last top : Fin k → Fin P,
      (jointCount (m := m) last top : ℚ) / (P : ℚ) ^ (m + k) =
        (∑ h ∈ possibleHistograms m last top,
          ((m.factorial / ∏ p, (h p).val.factorial : ℕ) : ℚ)) / (P : ℚ) ^ (m + k) := by
  sorry

end OMA.S_mo_236434
