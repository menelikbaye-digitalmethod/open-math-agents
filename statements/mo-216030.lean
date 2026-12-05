import Mathlib

/-!
# Odds of small modular inverse residues

Source: https://mathoverflow.net/questions/216030
Credit: @jaredwilder

READING CHOICES:
- This formalizes the exact uniform-distribution formula in the answer
  for the explicitly asked case WITHOUT the restriction A,B < alpha < AB.
- The modulus alpha is held fixed when probabilities are calculated.
- A and B are chosen independently and uniformly among invertible residues;
  the answer itself assumes both are coprime to alpha.
- A finite cutoff N represents the small-residue threshold in the answer.
- The inverse of AB and the residue A inverse times B are both treated.
- Multiplying by the number of pairs shows an exact counting identity.
- No claim is made about the conditional alpha < AB case, or the separate
  condition gcd(A,B)=1, which needs a further distributional analysis.
-/

namespace OMA.S_mo_216030

noncomputable def smallResidueUnits (α N : ℕ) [NeZero α] :
    Finset ((ZMod α)ˣ) := by
  classical
  exact Finset.univ.filter (fun u : (ZMod α)ˣ => u.val.val < N)


theorem main : ∀ (α N : ℕ) [NeZero α],
    Fintype.card {ab : ((ZMod α)ˣ) × ((ZMod α)ˣ) //
       (ab.1 * ab.2)⁻¹ ∈ smallResidueUnits α N} =
        Fintype.card ((ZMod α)ˣ) * (smallResidueUnits α N).card
    ∧
    Fintype.card {ab : ((ZMod α)ˣ) × ((ZMod α)ˣ) //
       ab.1⁻¹ * ab.2 ∈ smallResidueUnits α N} =
        Fintype.card ((ZMod α)ˣ) * (smallResidueUnits α N).card := by
  sorry

end OMA.S_mo_216030
