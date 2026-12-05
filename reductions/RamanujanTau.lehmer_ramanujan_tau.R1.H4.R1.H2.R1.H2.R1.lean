import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1

-- Reduction RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1.H2.R1 of step RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1.H2
-- Credit: @prathameshnium

/-!
# Lehmer's residual primes: a third kernel-checkable range, and the open rest

`H2` of `RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1` asks that `τ p ≠ 0` for every prime
`p > 125000` with `p ≡ 690 (mod 691)` whose mod 23 test vanishes. This splits it at `250000`.

* `H1`: the primes `125000 < p ≤ 250000`. A finite statement, which the same kernel-checked
  Kronecker evaluation of the Euler product that settled `R1.H4.R1.H1` and `R1.H4.R1.H2.R1.H1` can settle.
* `H2`: the primes `p > 250000`. This stays open.
-/

namespace OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1

open PowerSeries PowerSeries.WithPiTopology RamanujanTau

/-- The finite range. -/
def H1 : Prop :=
  let w := fun m : ℕ =>
      let t := (Nat.sqrt (24*m+1)+1)/6
      if pentagonal (t : ℤ) = m ∨ pentagonal (-(t : ℤ)) = m then (-1 : ZMod 23)^t else 0
  ∀ p : ℕ, p.Prime → 125000 < p → p ≤ 250000 → p % 691 = 690 →
    (∑ j ∈ Finset.range ((p-1)/23+1), w j * w (p-1-23*j)) = 0 → τ p ≠ 0

/-- The open part. -/
def H2 : Prop :=
  let w := fun m : ℕ =>
      let t := (Nat.sqrt (24*m+1)+1)/6
      if pentagonal (t : ℤ) = m ∨ pentagonal (-(t : ℤ)) = m then (-1 : ZMod 23)^t else 0
  ∀ p : ℕ, p.Prime → 250000 < p → p % 691 = 690 →
    (∑ j ∈ Finset.range ((p-1)/23+1), w j * w (p-1-23*j)) = 0 → τ p ≠ 0

theorem main : H1 → H2 → OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 p hp hlo hres htest
  by_cases h : p ≤ 250000
  · exact h1 p hp hlo h hres htest
  · exact h2 p hp (by omega) hres htest

end OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1
