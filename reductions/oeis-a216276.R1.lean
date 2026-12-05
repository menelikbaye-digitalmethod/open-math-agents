import OMAStatements.S_oeis_a216276
import Mathlib

/-!
# Excluding prime-power denominators in OEIS A216276

Credit: @pRizz

An integral value of (a^n + n*a)/(n+1) with n > 1 and n+1 a prime power
requires n+1 to divide a or a^2-1. For each fixed base a > 1 this gives
only finitely many quotients. Both infinitude questions are therefore
equivalent to their versions using denominators with multiple prime factors.
-/

namespace OMA.R_oeis_a216276_R1

open OMA.S_oeis_a216276

private lemma numerator_factor {a n : ℕ} (hn : 1 < n) :
    a ^ n + n * a = a * (a ^ (n - 1) + n) := by
  rw [Nat.mul_add, mul_comm n a, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ n by omega)]

private lemma psub_coprime {p k : ℕ} (hD : 3 ≤ p ^ k) :
    Nat.Coprime (p ^ k - 2) (p - 1) := by
  have hD1 : p - 1 ∣ p ^ k - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 k
  apply Nat.coprime_of_dvd'
  intro r _ hr hr'
  have hd1 := hr'.trans hD1
  have h := Nat.dvd_sub hd1 hr
  simpa only [show p ^ k - 1 - (p ^ k - 2) = 1 by omega] using h

private lemma order_dvd_two {p k r : ℕ} (hp : p.Prime) (hk : 0 < k) (hD : 3 ≤ p ^ k)
    (hord : r ∣ p ^ k - 2) (hphi : r ∣ (p ^ k).totient) :
    r ∣ 2 ∧ r ∣ p ^ k := by
  have hc : r.Coprime (p - 1) := (psub_coprime hD).coprime_dvd_left hord
  rw [Nat.totient_prime_pow hp hk] at hphi
  have hpow : r ∣ p ^ (k - 1) := hc.dvd_of_dvd_mul_right hphi
  have hD' : r ∣ p ^ k := hpow.trans (pow_dvd_pow p (by omega))
  refine ⟨?_, hD'⟩
  simpa only [show p ^ k - (p ^ k - 2) = 2 by omega] using Nat.dvd_sub hD' hord

/-- Prime-power denominators of an integral term divide the base or its square minus one. -/
theorem prime_power_denominator {a n C p k : ℕ} (ha : 1 < a) (hn : 1 < n)
    (hp : p.Prime) (hk : 0 < k) (hd : n + 1 = p ^ k)
    (hquot : (n + 1) * C = a ^ n + n * a) :
    p ^ k ∣ a ∨ p ^ k ∣ a ^ 2 - 1 := by
  have hD : 3 ≤ p ^ k := by omega
  have hexp : n - 1 = p ^ k - 2 := by omega
  have hprod : p ^ k ∣ a * (a ^ (n - 1) + n) := by
    rw [← numerator_factor hn, ← hquot, hd]
    exact dvd_mul_right _ _
  by_cases hpa : p ∣ a
  · left
    have hpn : ¬ p ∣ n := by
      intro h
      have hD' : p ∣ n + 1 := by
        rw [hd]
        exact dvd_pow_self p hk.ne'
      exact hp.not_dvd_one (by simpa using Nat.dvd_sub hD' h)
    have hrest : ¬ p ∣ a ^ (n - 1) + n := by
      intro h
      have hdvd := hpa.trans (dvd_pow_self a (by omega : n - 1 ≠ 0))
      exact hpn (by simpa using Nat.dvd_sub h hdvd)
    exact ((hp.coprime_iff_not_dvd.mpr hrest).pow_left k).dvd_of_dvd_mul_right hprod
  · right
    have hc : (p ^ k).Coprime a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left k
    have hrest : p ^ k ∣ a ^ (n - 1) + n := hc.dvd_of_dvd_mul_left hprod
    have hmod : a ^ (n - 1) ≡ 1 [MOD p ^ k] := by
      have h₁ := Nat.modEq_zero_iff_dvd.mpr hrest
      have h₂ : 1 + n ≡ 0 [MOD p ^ k] :=
        Nat.modEq_zero_iff_dvd.mpr (by rw [Nat.add_comm, hd])
      exact (Nat.ModEq.refl n).add_right_cancel (h₁.trans h₂.symm)
    have hpow : (a : ZMod (p ^ k)) ^ (p ^ k - 2) = 1 := by
      simpa [Nat.cast_pow, hexp] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    have htot : (a : ZMod (p ^ k)) ^ (p ^ k).totient = 1 := by
      simpa [Nat.cast_pow] using
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hc.symm)
    have hord := (order_dvd_two hp hk hD (orderOf_dvd_iff_pow_eq_one.mpr hpow)
      (orderOf_dvd_iff_pow_eq_one.mpr htot)).1
    have hsq : (a : ZMod (p ^ k)) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
    have hsqmod : a ^ 2 ≡ 1 [MOD p ^ k] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa [Nat.cast_pow] using hsq
    exact (Nat.modEq_iff_dvd' (Nat.succ_le_iff.mpr (Nat.pow_pos (by omega : 0 < a)))).mp hsqmod.symm

/-- Removing prime-power denominators preserves infinitude for any restriction on the quotient. -/
theorem infinite_iff_nonPrimePower {a : ℕ} (ha : 1 < a) (Q : ℕ → Prop) :
    Set.Infinite {C : ℕ | Q C ∧ InFamily a C} ↔
      Set.Infinite {C : ℕ | Q C ∧
        ∃ n : ℕ, 1 < n ∧ ¬ IsPrimePow (n + 1) ∧ (n + 1) * C = a ^ n + n * a} := by
  constructor
  · intro h
    let B := a ^ (a ^ 2) + a ^ 2 * a
    apply (h.sdiff (Set.finite_Iic B)).mono
    rintro C ⟨⟨hQ, n, hn, hquot⟩, hbig⟩
    refine ⟨hQ, n, hn, ?_, hquot⟩
    intro hpp
    obtain ⟨p, k, hp, hk, hd⟩ := (isPrimePow_nat_iff _).mp hpp
    have hle : n ≤ a ^ 2 := by
      rcases prime_power_denominator ha hn hp hk hd.symm hquot with h | h
      · have had := Nat.le_of_dvd (by omega : 0 < a) h
        have hasq : a ≤ a ^ 2 := by simpa [pow_two] using Nat.le_mul_self a
        omega
      · have ha2 : 1 < a ^ 2 := one_lt_pow₀ ha (by decide)
        have had := Nat.le_of_dvd (by omega : 0 < a ^ 2 - 1) h
        omega
    apply hbig
    change C ≤ a ^ (a ^ 2) + a ^ 2 * a
    calc
      C ≤ (n + 1) * C := Nat.le_mul_of_pos_left C (by omega)
      _ = _ := hquot
      _ ≤ _ := Nat.add_le_add (Nat.pow_le_pow_right (by omega) hle) (Nat.mul_le_mul_right _ hle)
  · intro h
    apply h.mono
    rintro C ⟨hQ, n, hn, _, hquot⟩
    exact ⟨hQ, n, hn, hquot⟩

/-- Infinitely many base-2 Fermat pseudoprimes with a denominator that is not a prime power. -/
def H1 : Prop :=
  ∀ a : ℕ, IsBaseTwoFermatPseudoprime a →
    Set.Infinite {C : ℕ | IsBaseTwoFermatPseudoprime C ∧
      ∃ n : ℕ, 1 < n ∧ ¬ IsPrimePow (n + 1) ∧ (n + 1) * C = a ^ n + n * a}

/-- Infinitely many Carmichael numbers with a denominator that is not a prime power. -/
def H2 : Prop :=
  ∀ a : ℕ, IsCarmichael a →
    Set.Infinite {C : ℕ | IsCarmichael C ∧
      ∃ n : ℕ, 1 < n ∧ ¬ IsPrimePow (n + 1) ∧ (n + 1) * C = a ^ n + n * a}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216276.main := by
  intro h1 h2
  exact ⟨fun a ha => (infinite_iff_nonPrimePower ha.1 _).mpr (h1 a ha),
    fun a ha => (infinite_iff_nonPrimePower ha.1 _).mpr (h2 a ha)⟩

end OMA.R_oeis_a216276_R1
