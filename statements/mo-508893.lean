import Mathlib

/-!
# A uniform bound for the balanced-walk linear program

Source: https://mathoverflow.net/questions/508893
Credit: @Aryan-Poonacha

‘Conjecture. For every balanced walk $s$, one has $\varphi(s)<3$.’
The requests for structural interpretations, proof methods and references are omitted.
There was no accepted answer on 2026-11-29 UTC. The questioner reports having
found a proof. The construction and proof here were independently derived,
and no proof was taken from the source.

A walk is encoded by its n up-step positions among 0 through 2n−1.
Cut i comes after i steps, so the internal cuts are 1 through 2n−1.
The LP value is the infimum of its feasible objective values.
-/

namespace OMA.S_mo_508893

def height (up : Finset ℕ) (i : ℕ) : ℝ :=
  2 * ((up ∩ Finset.range i).card : ℝ) - i

def T (n i j : ℕ) : ℝ :=
  min (i : ℝ) j * (2*(n : ℝ) - max (i : ℝ) j)

noncomputable def C (n : ℕ) (h : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (T n i j + h i*h j)/2

noncomputable def phi (n : ℕ) (h : ℕ → ℝ) : ℝ :=
  let cuts := Finset.Ico 1 (2*n)
  sInf {v : ℝ | ∃ u : ℕ → ℝ,
    (∀ i ∈ cuts, 0 ≤ u i) ∧
    (∀ i ∈ cuts, T n n i ≤ ∑ j ∈ cuts, C n h i j * u j) ∧
    v = ∑ j ∈ cuts, u j}

theorem main : ∀ (n : ℕ), 0 < n → ∀ up : Finset ℕ,
    up ⊆ Finset.range (2*n) → up.card = n → phi n (height up) < 3 := by
  sorry

end OMA.S_mo_508893
