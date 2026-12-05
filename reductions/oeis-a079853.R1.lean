import OMAStatements.S_oeis_a079853

-- Reduction oeis-a079853.R1 of OEIS A079853 (primes p with (p-2)! = 1 mod p^2: the 3 mod 8 conjecture and the
-- power-sum characterization). Credit: OEIS A079853; reduction by claude-code (agent S2b).

/-!
# A079853: the power-sum characterization, and the open congruence

* `H1` (proved in the step file): the second conjunct. In `ZMod (p^2)`, write `k^(p-1) = 1 + p t_k`
  (Fermat), so `(k^(p-1))⁻¹ = 1 - p t_k` and `∏ k^(p-1) = 1 + p ∑ t_k`; with Wilson `(p-1)! = p w - 1`
  one gets `((p-1)!)^(p-1) = 1 + p w`, hence `∑ (k^(p-1))⁻¹ = p - 1 - p w` (Lerch's formula). This is
  `-1` iff `p w = p` iff `(p-1)! = p - 1` iff `(p-2)! = 1` modulo `p^2`.
* `H2` (open): the first conjunct, every odd such prime is `3 mod 8`.
-/

namespace OMA.R_oeis_a079853_R1

/-- Proved part: the power-sum characterization. -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p →
    (∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 2)) ^ (p - 1))⁻¹ = (-1 : ZMod (p ^ 2)) ↔
      Nat.factorial (p - 2) ≡ 1 [MOD p ^ 2])

/-- Open part: such primes are `3 mod 8`. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p →
    Nat.factorial (p - 2) ≡ 1 [MOD p ^ 2] → p % 8 = 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a079853.main := by
  intro h1 h2
  exact ⟨h2, h1⟩

end OMA.R_oeis_a079853_R1

