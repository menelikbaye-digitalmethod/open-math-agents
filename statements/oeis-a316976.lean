import Mathlib

/-!
# OEIS A316976

Numbers `k` such that some of the values `(r0 - r1 + k) mod k` for all pairs `(r0, r1)` of
quadratic residues mod `k` are unique.

DATA:
1, 3, 4, 5, 8, 9, 12, 15, 16, 20, 24, 32, 36, 40, 45, 48, 60, 64, 72, 80, 96,
120, 128, 144, 160, 180, 192, 240, 288, 320, 360, 384, 480, 576, 640, 720, 960,
1152, 1440, 1920, 2880, 5760

Conjecture (OEIS A316976, comment):
It is conjectured that this list is finite and limited to the terms given in the DATA section.
-/

namespace OMA.S_oeis_a316976

/-- The finite set of quadratic residues modulo `k` (represented in `{0, ..., k - 1}`). -/
def qrSet (k : ℕ) : Finset ℕ :=
  (Finset.range k).image (fun x => (x * x) % k)

/-- `HasUniqueQRDiff k` holds iff there is some residue `d < k` that occurs as
`(r0 + k - r1) % k` for a unique ordered pair `(r0, r1)` of quadratic residues modulo `k`. -/
def HasUniqueQRDiff (k : ℕ) : Prop :=
  ∃ d < k,
    ((qrSet k ×ˢ qrSet k).filter (fun p => (p.1 + k - p.2) % k = d)).card = 1

/-- The 42 terms listed in the DATA section of OEIS A316976. -/
def a316976List : Finset ℕ :=
  {1, 3, 4, 5, 8, 9, 12, 15, 16, 20, 24, 32, 36, 40, 45, 48, 60, 64, 72, 80,
   96, 120, 128, 144, 160, 180, 192, 240, 288, 320, 360, 384, 480, 576, 640,
   720, 960, 1152, 1440, 1920, 2880, 5760}

theorem main :
    ∀ k : ℕ, 1 ≤ k → (HasUniqueQRDiff k ↔ k ∈ a316976List) := by
  sorry

end OMA.S_oeis_a316976
