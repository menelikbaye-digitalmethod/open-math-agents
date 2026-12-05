import Mathlib

namespace OMA.S_arxiv_2201_02751

/-- Main theorem of arXiv:2201.02751 (Some notes about power residues modulo prime): let `q` be
a prime. There is a subgroup `L_{4q}` of the group `U_{4q} = (ℤ/4qℤ)ˣ` of residues modulo `4q`
coprime to `4q` such that, for every odd prime `p ≠ q`, the congruence `x² ≡ q (mod p)` has a
solution if and only if `p ≡ c (mod 4q)` for some `c ∈ L_{4q}`. Moreover `L_{4q}` has half the
order of `U_{4q}`, contains `-1`, and is the only subgroup of `U_{4q}` of half order containing
`-1`. -/
theorem main :
    ∀ q : ℕ, q.Prime → ∃ L : Subgroup (ZMod (4 * q))ˣ,
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ q →
        ((∃ x : ZMod p, x ^ 2 = (q : ZMod p)) ↔
          ∃ c ∈ L, (c : ZMod (4 * q)) = (p : ZMod (4 * q)))) ∧
      2 * Nat.card L = Nat.card (ZMod (4 * q))ˣ ∧
      (-1 : (ZMod (4 * q))ˣ) ∈ L ∧
      ∀ H : Subgroup (ZMod (4 * q))ˣ, 2 * Nat.card H = Nat.card (ZMod (4 * q))ˣ →
        (-1 : (ZMod (4 * q))ˣ) ∈ H → H = L := by
  sorry

end OMA.S_arxiv_2201_02751
