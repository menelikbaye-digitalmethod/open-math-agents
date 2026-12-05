import OMAReductions.R_WieferichPrime_infinite_isWieferichPrimeBase_R1
import Mathlib

/-!
# Reduction of Wieferich prime counts to bases that are not proper powers

For positive a and d, a prime is Wieferich to base a^d precisely when it
was Wieferich to base a or it divides d and does not divide a. The
successive-power identity modulo p² gives the exact finite exceptional set.

Starting from the power-transfer approach in desk note 973504, this
reduces the unbounded-count claim to prime bases and composite bases
that are not proper powers. Bases zero and one use the library convention
and ordinary prime infinitude.
-/

-- Credit: @pRizz

namespace OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1

private theorem principal_power (p t d : ℕ) :
    (1+p*t)^d ≡ 1+d*p*t [MOD p^2] := by
  induction d with
  | zero => simp; exact Nat.ModEq.refl _
  | succ d ih =>
    rw [pow_succ]
    apply (ih.mul_right (1+p*t)).trans
    have hz : p^2*(d*t^2) ≡ 0 [MOD p^2] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have hh := (Nat.ModEq.refl (1+(d+1)*p*t)).add hz
    rw [add_zero] at hh
    convert hh using 1
    ring

private theorem principal_power_iff {p : ℕ} (hp : 0 < p) (t d : ℕ) :
    (1+p*t)^d ≡ 1 [MOD p^2] ↔ p ∣ d*t := by
  have h := principal_power p t d
  calc
    _ ↔ 1+d*p*t ≡ 1 [MOD p^2] := ⟨fun x => h.symm.trans x, h.trans⟩
    _ ↔ p^2 ∣ d*p*t := by
      rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (by omega : 1 ≤ 1+d*p*t)]
      simp
    _ ↔ _ := by
      rw [pow_two, show d*p*t = p*(d*t) by ring, Nat.mul_dvd_mul_iff_left hp]

private theorem pow_congruence_iff {a p : ℕ} (hp : p.Prime) (hna : ¬ p ∣ a) (d : ℕ) :
    (a^d)^(p-1) ≡ 1 [MOD p^2] ↔ (a^(p-1) ≡ 1 [MOD p^2]) ∨ p ∣ d := by
  have hF := Nat.ModEq.pow_card_sub_one_eq_one hp
    ((hp.coprime_iff_not_dvd.mpr hna).symm)
  obtain ⟨t, ht⟩ := hF.symm.dvd'
  have ha : 0 < a := Nat.pos_of_ne_zero (fun h => hna (h ▸ dvd_zero p))
  have hx : 1 ≤ a^(p-1) := Nat.one_le_pow _ _ ha
  have he : a^(p-1) = 1+p*t := by omega
  have hb : (1+p*t ≡ 1 [MOD p^2]) ↔ p ∣ t := by
    simpa using (principal_power_iff hp.pos t 1)
  rw [← pow_mul, Nat.mul_comm d (p-1), pow_mul, he, principal_power_iff hp.pos, hb,
    hp.dvd_mul, or_comm]

private theorem prime_not_dvd_base {a p : ℕ} (ha : a ≠ 0) (h : IsWieferichPrimeBase a p) :
    ¬ p ∣ a := by
  intro hdiv
  have hn : p-1 ≠ 0 := Nat.sub_ne_zero_of_lt h.prime.one_lt
  have hzero := (Nat.modEq_zero_iff_dvd.mpr hdiv).pow (p-1)
  rw [zero_pow hn] at hzero
  have hone := (h.pow_modEq ha).of_dvd (show p ∣ p^2 from dvd_pow_self _ (by decide))
  have h01 := hzero.symm.trans hone
  exact h.prime.not_dvd_one (Nat.modEq_zero_iff_dvd.mp h01.symm)

/-- Passing to a power adds exactly the prime divisors of the exponent that do not divide the base. -/
theorem wieferich_power_iff {a d p : ℕ} (ha : 0 < a) (hd : 0 < d) :
    IsWieferichPrimeBase (a^d) p ↔
      IsWieferichPrimeBase a p ∨ (p.Prime ∧ p ∣ d ∧ ¬ p ∣ a) := by
  have hpow : a^d ≠ 0 := pow_ne_zero _ ha.ne'
  constructor
  · intro h
    have hna : ¬ p ∣ a := fun hpa =>
      prime_not_dvd_base hpow h (hpa.trans (dvd_pow_self a hd.ne'))
    rcases (pow_congruence_iff h.prime hna d).mp (h.pow_modEq hpow) with hbase | hdiv
    · exact Or.inl (IsWieferichPrimeBase.of_pow_modEq h.prime hbase)
    · exact Or.inr ⟨h.prime,hdiv,hna⟩
  · rintro (h | ⟨hp,hpd,hpa⟩)
    · exact IsWieferichPrimeBase.of_pow_modEq h.prime
        ((pow_congruence_iff h.prime (prime_not_dvd_base ha.ne' h) d).mpr
          (Or.inl (h.pow_modEq ha.ne')))
    · exact IsWieferichPrimeBase.of_pow_modEq hp
        ((pow_congruence_iff hp hpa d).mpr (Or.inr hpd))

theorem infinite_power_iff {a d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    {p : ℕ | IsWieferichPrimeBase (a^d) p}.Infinite ↔ {p : ℕ | IsWieferichPrimeBase a p}.Infinite := by
  have he : {p : ℕ | IsWieferichPrimeBase (a^d) p} =
      {p : ℕ | IsWieferichPrimeBase a p} ∪ {p : ℕ | p.Prime ∧ p ∣ d ∧ ¬ p ∣ a} := by
    ext p
    exact wieferich_power_iff ha hd
  rw [he]
  have hf : {p : ℕ | p.Prime ∧ p ∣ d ∧ ¬ p ∣ a}.Finite :=
    (Set.finite_Iic d).subset (fun p hp => Nat.le_of_dvd hd hp.2.1)
  constructor
  · intro h hi
    exact h (hi.union hf)
  · exact fun h => h.mono Set.subset_union_left

theorem infinite_iff_ncard_unbounded (S : Set ℕ) :
    S.Infinite ↔ ∀ m : ℕ, ∃ N : ℕ, m ≤ (S ∩ Set.Iio N).ncard := by
  classical
  constructor
  · intro hi m
    obtain ⟨T,hTS,hc⟩ := hi.exists_subset_card_eq m
    refine ⟨T.sup id + 1,?_⟩
    have hsub : (T : Set ℕ) ⊆ S ∩ Set.Iio (T.sup id + 1) := by
      intro p hp
      refine ⟨hTS hp, ?_⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_coe.mp hp))
    have hf : (S ∩ Set.Iio (T.sup id + 1)).Finite :=
      (Set.finite_Iio _).subset Set.inter_subset_right
    simpa [Set.ncard_coe_finset,hc] using Set.ncard_le_ncard hsub hf
  · intro hu hf
    obtain ⟨N,hN⟩ := hu (S.ncard+1)
    exact Nat.not_succ_le_self _ (hN.trans (Set.ncard_le_ncard Set.inter_subset_left hf))

/-- Unbounded counts for prime bases. -/
def H1 : Prop :=
  ∀ a : ℕ, a.Prime → ∀ m : ℕ, ∃ N : ℕ,
    m ≤ ({p : ℕ | IsWieferichPrimeBase a p} ∩ Set.Iio N).ncard

/-- Unbounded counts for composite bases that are not proper powers. -/
def H2 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ¬ a.Prime →
    (∀ b d : ℕ, 2 ≤ b → 2 ≤ d → a ≠ b^d) → ∀ m : ℕ, ∃ N : ℕ,
    m ≤ ({p : ℕ | IsWieferichPrimeBase a p} ∩ Set.Iio N).ncard

theorem main : H1 → H2 → OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1.H2 := by
  intro h1 h2 a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : a < 2
    · interval_cases a <;>
        apply (infinite_iff_ncard_unbounded _).mp <;>
        simpa only [isWieferichPrimeBase_zero_iff, isWieferichPrimeBase_one_iff] using
          Nat.infinite_setOfPred_prime
    by_cases hp : a.Prime
    · exact h1 a hp
    by_cases hpow : ∃ b d : ℕ, 2 ≤ b ∧ 2 ≤ d ∧ a = b^d
    · obtain ⟨b,d,hb,hd,rfl⟩ := hpow
      have hlt : b < b^d := by
        have hh : b^1 < b^d := Nat.pow_lt_pow_right (by omega) (by omega)
        simpa using hh
      have hi := (infinite_iff_ncard_unbounded _).mpr (ih b hlt)
      exact (infinite_iff_ncard_unbounded _).mp
        ((infinite_power_iff (by omega : 0 < b) (by omega : 0 < d)).mpr hi)
    · exact h2 a (by omega) hp (fun b d hb hd he => hpow ⟨b,d,hb,hd,he⟩)

end OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1
