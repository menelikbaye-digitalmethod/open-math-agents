import Mathlib

/-!
# On sets of coprime numbers

Source: https://mathoverflow.net/questions/221963
Credit: @ECqwq

The pairwise overlap condition applies to a family. Since many different families satisfy
it, read its requested size in the usual extremal sense, the largest possible cardinality.
Use the strict endpoints in the question and interpret coprimality within each block pairwise.
The positive parameter k is real; integer overlaps at most p/k are thus at most its floor.

The first formula evaluates the extremum by inclusion-exclusion over forbidden pairs of
blocks. The second gives the exact range of k from a finite integer calculation. If the
first feasible overlap is positive and at most p, the sharp upper endpoint is p divided by
that overlap, with equality allowed. Overlap zero gives all positive k; the sentinel p+1
gives none. The formulas apply even when the interval contains no prime.
-/

namespace OMA.S_mo_221963

def window (n : ℕ) : Finset ℕ := Finset.Ioo (n / 2) n

noncomputable def blocks (c n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((window n).powersetCard c).filter fun s => (s : Set ℕ).Pairwise Nat.Coprime

noncomputable def extremum (c n d : ℕ) : ℕ := by
  classical
  exact ((blocks c n).powerset.filter fun a : Finset (Finset ℕ) =>
    (a : Set (Finset ℕ)).Pairwise fun s t => (s ∩ t).card ≤ d).sup Finset.card

noncomputable def conflicts (c n d : ℕ) : Finset (Finset (Finset ℕ)) := by
  classical
  exact ((blocks c n).powersetCard 2).filter fun e =>
    ∃ s ∈ e, ∃ t ∈ e, s ≠ t ∧ d < (s ∩ t).card

/-- For a collection of forbidden pairs, all their endpoints must occur in a family
counted in that intersection term. Choose the remaining blocks freely. -/
noncomputable def coefficient (c n d j : ℕ) : ℤ := by
  classical
  exact ∑ e ∈ (conflicts c n d).powerset,
    let t := (e.biUnion id).card
    if t ≤ j then (-1 : ℤ) ^ e.card * (((blocks c n).card - t).choose (j - t) : ℤ) else 0

def primeCount (n : ℕ) : ℕ := ((window n).filter Nat.Prime).card

noncomputable def firstOverlap (n : ℕ) : ℕ := by
  classical
  let p := primeCount n
  let candidates := (Finset.range (p + 1)).filter fun d => 0 < coefficient p n d (p + 1)
  exact (insert (p + 1) candidates).min' (Finset.insert_nonempty _ _)

theorem main :
    (∀ c n d : ℕ, extremum c n d =
      ((Finset.Icc 1 (blocks c n).card).filter fun j => 0 < coefficient c n d j).card) ∧
    (∀ (n : ℕ) (k : ℝ), 0 < k →
      (primeCount n < extremum (primeCount n) n ⌊(primeCount n : ℝ) / k⌋₊ ↔
        firstOverlap n ≤ primeCount n ∧ (firstOverlap n : ℝ) * k ≤ (primeCount n : ℝ))) := by
  sorry

end OMA.S_mo_221963

