import OMAReductions.R_OeisA2326_conjecture2_R1_H2_R1

-- Reduction OeisA2326.conjecture2.R1.H2.R1.H2.R1 of step OeisA2326.conjecture2.R1.H2.R1.H2
-- Credit: @Alewawa

/-! Separate the cyclotomic factors according to whether 2 has full order modulo p. -/

namespace OMA.R_OeisA2326_conjecture2_R1_H2_R1_H2_R1

open Polynomial

/-- The cyclotomic value at 2 for primes at which 2 is a primitive root. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 1000000 ≤ p → IsPrimitiveRoot (2 : ZMod p) (p - 1) →
    ¬ (p : ℤ) ^ 3 ∣ (cyclotomic (p - 1) ℤ).eval 2

/-- The cyclotomic value at 2 for each proper order of 2 modulo a prime. -/
def H2 : Prop :=
  ∀ p d : ℕ, p.Prime → 1000000 ≤ p → d ∣ p - 1 → d < p - 1 →
    IsPrimitiveRoot (2 : ZMod p) d → ¬ (p : ℤ) ^ 3 ∣ (cyclotomic d ℤ).eval 2

private lemma primitiveRoot_of_dvd_cyclotomicEval {p d : ℕ} [Fact p.Prime]
    (hd : 0 < d) (hlt : d < p) (h : (p : ℤ) ∣ (cyclotomic d ℤ).eval 2) :
    IsPrimitiveRoot (2 : ZMod p) d := by
  let : NeZero (d : ZMod p) :=
    ⟨fun hz => (Nat.not_dvd_of_pos_of_lt hd hlt) ((ZMod.natCast_eq_zero_iff d p).mp hz)⟩
  apply isRoot_cyclotomic_iff.mp
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((cyclotomic d ℤ).eval 2) p).mpr h
  rw [IsRoot.def, ← map_cyclotomic d (Int.castRingHom (ZMod p))]
  have hmap := eval_intCast_map (Int.castRingHom (ZMod p)) (cyclotomic d ℤ) 2
  simpa using hmap.trans hz

theorem main : H1 → H2 → OMA.R_OeisA2326_conjecture2_R1_H2_R1.H2 := by
  intro hfull hproper p hp hbound _ hcube
  let : Fact p.Prime := ⟨hp⟩
  have hpInt : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hn : 0 < p - 1 := by omega
  let f (d : ℕ) : ℤ := (cyclotomic d ℤ).eval 2
  have hprod : (∏ d ∈ (p - 1).divisors, f d) = (2 : ℤ) ^ (p - 1) - 1 := by
    simpa [f] using congrArg (evalRingHom (2 : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  have hcubeProd : (p : ℤ) ^ 3 ∣ ∏ d ∈ (p - 1).divisors, f d := by
    rw [hprod]
    have hz := Int.natCast_dvd_natCast.mpr hcube
    simpa only [Nat.cast_pow, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_ofNat, Nat.cast_one] using hz
  have hdvdProd : (p : ℤ) ∣ ∏ d ∈ (p - 1).divisors, f d :=
    dvd_trans (dvd_pow_self _ (by decide : 3 ≠ 0)) hcubeProd
  obtain ⟨d, hdmem, hdvd⟩ := (hpInt.dvd_finsetProd_iff f).mp hdvdProd
  have hroot (e : ℕ) (hemem : e ∈ (p - 1).divisors) (he : (p : ℤ) ∣ f e) :
      IsPrimitiveRoot (2 : ZMod p) e := by
    have hel := Nat.le_of_dvd hn (Nat.mem_divisors.mp hemem).1
    exact primitiveRoot_of_dvd_cyclotomicEval (Nat.pos_of_mem_divisors hemem) (by omega) he
  have hdroot := hroot d hdmem hdvd
  have hrest : ¬ (p : ℤ) ∣ ∏ e ∈ (p - 1).divisors.erase d, f e := by
    intro h
    obtain ⟨e, hemem, he⟩ := (hpInt.dvd_finsetProd_iff f).mp h
    obtain ⟨hne, hemem⟩ := Finset.mem_erase.mp hemem
    exact hne ((hroot e hemem he).eq_orderOf.trans hdroot.eq_orderOf.symm)
  rw [← Finset.prod_erase_mul _ f hdmem] at hcubeProd
  have hcubeD := hpInt.pow_dvd_of_dvd_mul_left 3 hrest hcubeProd
  have hddvd := (Nat.mem_divisors.mp hdmem).1
  rcases lt_or_eq_of_le (Nat.le_of_dvd hn hddvd) with hlt | heq
  · exact hproper p d hp hbound hddvd hlt hdroot hcubeD
  · subst d
    exact hfull p hp hbound hdroot hcubeD

end OMA.R_OeisA2326_conjecture2_R1_H2_R1_H2_R1
