import OMAReductions.R_mo_273976_R1
import Mathlib.NumberTheory.Multiplicity

-- Reduction mo-273976.R1.H2.R1 of step mo-273976.R1.H2
-- Credit: @Laren-Hagen

namespace OMA.R_mo_273976_R1_H2_R1

/-- Distinct prime factors with the same prime order of two do not give a
first-power obstruction. -/
def H1 : Prop := ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r →
  (orderOf (2 : ZMod q)).Prime → orderOf (2 : ZMod q) = orderOf (2 : ZMod r) →
  (r : ZMod q) ≠ 1

/-- For higher powers only base-two Wieferich primes can obstruct separation.
The power required is fixed by the pair of primes. -/
def H2 : Prop := ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r →
  (orderOf (2 : ZMod q)).Prime → orderOf (2 : ZMod q) = orderOf (2 : ZMod r) →
  let d := orderOf (r : ZMod q)
  1 < d → r ^ 2 ∣ 2 ^ (r - 1) - 1 → ¬ r ^ d ∣ 2 ^ (r - 1) - 1

lemma residue_one {q r k : ℕ} (hr : 0 < r) :
    q ∣ r ^ k - 1 ↔ (r : ZMod q) ^ k = 1 := by
  have hle : 1 ≤ r ^ k := Nat.one_le_pow k r hr
  rw [← Nat.modEq_iff_dvd' hle, ← ZMod.natCast_eq_natCast_iff]
  simp [eq_comm]

lemma mersenne_order {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hd : r ∣ 2 ^ p - 1) :
    orderOf (2 : ZMod r) = p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact r.Prime := ⟨hr⟩
  apply orderOf_eq_prime ((residue_one (by decide : 0 < 2)).mp hd)
  intro h
  apply one_ne_zero (α := ZMod r)
  linear_combination h

/-- For a factor of a prime-exponent Mersenne number, its full multiplicity
is also the multiplicity in its base-two Fermat congruence. -/
theorem mersenne_multiplicity {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hd : r ∣ 2 ^ p - 1) :
    emultiplicity r (2 ^ p - 1) = emultiplicity r (2 ^ (r - 1) - 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact r.Prime := ⟨hr⟩
  have hne : r ≠ 2 := by
    rintro rfl
    have := dvd_pow_self 2 hp.ne_zero
    have := Nat.one_le_pow p 2 (by decide)
    omega
  have horder := mersenne_order hp hr hd
  have hc := (Nat.coprime_primes Nat.prime_two hr).mpr hne.symm
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hc)
  push_cast at he
  have hperiod := orderOf_dvd_of_pow_eq_one he
  rw [horder, Nat.totient_prime hr] at hperiod
  obtain ⟨s, hs⟩ := hperiod
  have hspos : 0 < s := by
    have := hr.two_le
    by_contra! h
    simp [show s = 0 by omega] at hs
    omega
  have hslt : s < r := by
    have := Nat.le_mul_of_pos_left s hp.pos
    omega
  have hunit : ¬ r ∣ 2 ^ p := fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
  have h := Nat.emultiplicity_pow_sub_pow (x := 2 ^ p) (y := 1) hr (hr.odd_of_ne_two hne) hd hunit s
  simpa [hs, pow_mul, emultiplicity_eq_zero.mpr (Nat.not_dvd_of_pos_of_lt hspos hslt)] using h.symm

theorem main : H1 → H2 → OMA.R_mo_273976_R1.H2 := by
  intro hfirst hhigher p q r k hp hq hr hne hqM hk hrk hbad
  have hrM : r ∣ 2 ^ p - 1 := (dvd_pow_self r hk.ne').trans hrk
  have hqo := mersenne_order hp hq hqM
  have hro := mersenne_order hp hr hrM
  have hprime := hqo.symm ▸ hp
  have hsame := hqo.trans hro.symm
  let d := orderOf (r : ZMod q)
  have hd : d ∣ k := orderOf_dvd_of_pow_eq_one ((residue_one hr.pos).mp hbad)
  have hpos := Nat.pos_of_dvd_of_pos hd hk
  have hone : d ≠ 1 := fun h => hfirst q r hq hr hne hprime hsame (orderOf_eq_one_iff.mp h)
  have htwo : 2 ≤ d := by omega
  have hpow : r ^ d ∣ 2 ^ p - 1 := (pow_dvd_pow r (Nat.le_of_dvd hk hd)).trans hrk
  have hfermat : r ^ d ∣ 2 ^ (r - 1) - 1 := by
    rwa [pow_dvd_iff_le_emultiplicity, ← mersenne_multiplicity hp hr hrM, ← pow_dvd_iff_le_emultiplicity]
  exact hhigher q r hq hr hne hprime hsame htwo ((pow_dvd_pow r htwo).trans hfermat) hfermat

end OMA.R_mo_273976_R1_H2_R1
