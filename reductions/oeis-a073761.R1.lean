import OMAStatements.S_oeis_a073761

-- Reduction oeis-a073761.R1 of OEIS A073761 (Jianing Song's Conjecture 1: for a prime p with
-- 10 | ord(10, p), the digits of 1/p are equidistributed iff 10 is a primitive root mod p).
-- Credit: OEIS A073761 (Jianing Song); reduction by claude-code (agent S2b).

/-!
# A073761: the primitive-root direction, and the open converse

* `H1` (proved in the step file): if `ord(10, p) = p - 1` then the block is equidistributed.
  The `k`-th digit is `⌊10 r / p⌋` with `r = 10^(k-1) mod p`; when 10 is a primitive root, `r` runs
  over `1, …, p - 1` exactly once, and with `p = 10 t + 1` each digit `d` takes exactly the `t`
  values `r ∈ [d t + 1, (d + 1) t]`.
* `H2` (open): an equidistributed block forces 10 to be a primitive root.
-/

namespace OMA.R_oeis_a073761_R1

open OMA.S_oeis_a073761

/-- Proved part: a primitive root 10 gives an equidistributed block. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Nat.Coprime p 10 → 10 ∣ per p → per p = p - 1 → Equi p

/-- Open part: an equidistributed block forces 10 to be a primitive root. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Nat.Coprime p 10 → 10 ∣ per p → Equi p → per p = p - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073761.main := by
  intro h1 h2 p hp hc hd
  exact ⟨h2 p hp hc hd, h1 p hp hc hd⟩

end OMA.R_oeis_a073761_R1

