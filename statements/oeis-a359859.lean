import Mathlib

/-!
# Circles on a two-row square grid

Source: https://oeis.org/A359859 (Scott R. Shannon, 2023).

The count in the conjecture concerns distinct circles, represented by their
center and squared radius. The two Boolean values encode the two grid rows.
-/

namespace OMA.S_oeis_a359859

abbrev Center (n : ℕ) := Bool × Fin n

def horizontal {n : ℕ} (i j : Fin n) : ℕ :=
  (i.val - j.val) + (j.val - i.val)

def squaredRadius {n : ℕ} (c p : Center n) : ℕ :=
  horizontal c.2 p.2 ^ 2 + if c.1 = p.1 then 0 else 1

def centerRadii {n : ℕ} (c : Center n) : Finset ℕ :=
  ((Finset.univ : Finset (Center n)).erase c).image (squaredRadius c)

def circles (n : ℕ) : Finset (Σ _ : Center n, ℕ) :=
  Finset.univ.sigma centerRadii

def a001859 (n : ℕ) : ℕ := n * (n + 1) / 2 + (n + 1)^2 / 4

/-- The formula as stated, at the positive indices of OEIS A359859. -/
def Conjecture : Prop := ∀ n : ℕ, 0 < n → (circles n).card = 4 * a001859 (n - 1)

theorem main : Conjecture := by
  sorry

end OMA.S_oeis_a359859
