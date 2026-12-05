import Mathlib

/-!
# Shortest interval over which there are more quadratic residues than nonresidues

Source: https://mathoverflow.net/questions/79355
Credit: @zarnab222-dev

The question derives from a Dirichlet-type class number formula that, quoting it,
there are more quadratic residues than nonresidues in (0,q/3) for primes q = 3 mod 4.
This states that claim for the primes 3 < q < 500 only (a finite range, not the full claim).
The prime q = 3 is left out: the interval (0,1) then holds no integer and the formula degenerates.
An integer m with 0 < m < q/3 (written 3 * m < q) is a residue when its class in ZMod q is a
square, and a nonresidue otherwise; such m is never divisible by q.
-/

namespace OMA.S_mo_79355

open Classical in
/-- The number of quadratic residues m modulo q with 0 < m < q / 3. -/
noncomputable def resCount (q : ℕ) : ℕ :=
  ((Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ IsSquare ((m : ℕ) : ZMod q))).card

open Classical in
/-- The number of quadratic nonresidues m modulo q with 0 < m < q / 3. -/
noncomputable def nonresCount (q : ℕ) : ℕ :=
  ((Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ ¬ IsSquare ((m : ℕ) : ZMod q))).card

theorem main : ∀ q : ℕ, q.Prime → q % 4 = 3 → 3 < q → q < 500 →
    nonresCount q < resCount q := by
  sorry

end OMA.S_mo_79355
