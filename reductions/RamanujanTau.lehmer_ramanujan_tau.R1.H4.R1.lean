import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1

-- Reduction RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1 of step RamanujanTau.lehmer_ramanujan_tau.R1.H4
-- Credit: @prathameshnium

/-!
# Lehmer's residual primes: a kernel-checkable initial range, and the open rest

`H4` asks that `τ p ≠ 0` for every prime `p ≥ 5527` with `p ≡ 690 (mod 691)` whose mod 23 test
vanishes. This splits it at `62189`.

* `H1`: the primes `p ≤ 62189`. Eight primes qualify: 5527, 8291, 12437, 30403, 37313, 42841,
  58043 and 62189. A finite statement, which a kernel-checked evaluation of the Euler product can
  settle.
* `H2`: the primes `p > 62189`. This stays open.
-/

namespace OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1

open PowerSeries PowerSeries.WithPiTopology RamanujanTau

/-- The finite range. -/
def H1 : Prop :=
  let w := fun m : ℕ =>
      let t := (Nat.sqrt (24*m+1)+1)/6
      if pentagonal (t : ℤ) = m ∨ pentagonal (-(t : ℤ)) = m then (-1 : ZMod 23)^t else 0
  ∀ p : ℕ, p.Prime → 5527 ≤ p → p ≤ 62189 → p % 691 = 690 →
    (∑ j ∈ Finset.range ((p-1)/23+1), w j * w (p-1-23*j)) = 0 → τ p ≠ 0

/-- The open part. -/
def H2 : Prop :=
  let w := fun m : ℕ =>
      let t := (Nat.sqrt (24*m+1)+1)/6
      if pentagonal (t : ℤ) = m ∨ pentagonal (-(t : ℤ)) = m then (-1 : ZMod 23)^t else 0
  ∀ p : ℕ, p.Prime → 62189 < p → p % 691 = 690 →
    (∑ j ∈ Finset.range ((p-1)/23+1), w j * w (p-1-23*j)) = 0 → τ p ≠ 0

theorem main : H1 → H2 → OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1.H4 := by
  intro h1 h2 p hp hlo hres htest
  by_cases h : p ≤ 62189
  · exact h1 p hp hlo h hres htest
  · exact h2 p hp (by omega) hres htest

end OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1
