import OMAReductions.R_oeis_a376338_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! A composite term must be an odd prime power or twice one. -/
namespace OMA.R_oeis_a376338_R1_H2_R1
open OMA.S_oeis_a376338

private theorem not_four_dvd_totient {k : ℕ} (hk : 2 < k) (h : IsTerm k) :
    ¬ 4 ∣ k.totient := by
  have he := Nat.even_iff.mp (Nat.totient_even (n := k + 1) (by omega))
  have hh := h.2
  have hcast : ((k.totient : ℕ) : ℚ) = 2 * ((k + 1).totient : ℚ) + 2 := by linarith
  have hnat : k.totient = 2 * (k + 1).totient + 2 := by exact_mod_cast hcast
  omega

private theorem unique_odd_prime {k p q : ℕ} (h : ¬ 4 ∣ k.totient)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpk : p ∣ k)
    (hqk : q ∣ k) : p = q := by
  by_contra hn
  have co := (Nat.coprime_primes hp hq).mpr hn
  have ht := Nat.totient_dvd_of_dvd (co.mul_dvd_of_dvd_of_dvd hpk hqk)
  rw [Nat.totient_mul co, Nat.totient_prime hp, Nat.totient_prime hq] at ht
  have hpa := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hqa := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have h4 : 4 ∣ (p - 1) * (q - 1) := by
    have ep : p - 1 = 2 * (p / 2) := by omega
    have eq : q - 1 = 2 * (q / 2) := by omega
    refine ⟨(p / 2) * (q / 2), ?_⟩
    rw [ep, eq]
    ring
  exact h (h4.trans ht)

private theorem prime_three {k p : ℕ} (h : ¬ 4 ∣ k.totient)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ k) : p % 4 = 3 := by
  have ht := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime hp] at ht
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hn : ¬ 4 ∣ p - 1 := fun d => h (d.trans ht)
  omega

private theorem no_four {k : ℕ} (hk : 2 < k) (ht : IsTerm k) : ¬ 4 ∣ k := by
  intro h4k
  have hh := not_four_dvd_totient hk ht
  have only_two : ∀ p : ℕ, p.Prime → p ∣ k → p = 2 := by
    intro p hp hpk
    by_contra hp2
    have co : Nat.Coprime p 4 := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide]
      exact ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right _
    have hd := Nat.totient_dvd_of_dvd (co.mul_dvd_of_dvd_of_dvd hpk h4k)
    rw [Nat.totient_mul co, Nat.totient_prime hp, show Nat.totient 4 = 2 by decide] at hd
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    exact hh (show 4 ∣ (p - 1) * 2 by omega |>.trans hd)
  let e := k.primeFactorsList.length
  have he : k = 2 ^ e := Nat.eq_prime_pow_of_unique_prime_dvd (p := 2) (show k ≠ 0 by omega)
    (fun {q} hq hqk => only_two q hq hqk)
  have h8 : ¬ 8 ∣ k := by
    intro h8k
    exact hh ((show 4 ∣ Nat.totient 8 by decide).trans (Nat.totient_dvd_of_dvd h8k))
  have he2 : e ≤ 2 := by
    by_contra hn
    apply h8
    rw [he]
    exact Nat.pow_dvd_pow 2 (by omega : 3 ≤ e)
  have hle : k ≤ 4 := by
    calc
      k = 2 ^ e := he
      _ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) he2
  have h4 : k = 4 := by omega
  have ht4 : IsTerm 4 := by rw [← h4]; exact ht
  norm_num [IsTerm, show Nat.totient 4 = 2 by decide, show Nat.totient 5 = 4 by decide] at ht4

private theorem odd_part_power {k m : ℕ} (h : ¬ 4 ∣ k.totient)
    (hm : 1 < m) (hm2 : ¬ 2 ∣ m) (hmk : m ∣ k) :
    ∃ p e : ℕ, p.Prime ∧ p % 4 = 3 ∧ 0 < e ∧ m = p ^ e := by
  obtain ⟨p, hp, hpdm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hp2 : p ≠ 2 := fun e => hm2 (e ▸ hpdm)
  have hpk := hpdm.trans hmk
  let e := m.primeFactorsList.length
  have he : m = p ^ e := Nat.eq_prime_pow_of_unique_prime_dvd (p := p) (show m ≠ 0 by omega)
    (fun {q} hq hqdm => unique_odd_prime h hq hp (fun eq => hm2 (eq ▸ hqdm)) hp2
      (hqdm.trans hmk) hpk)
  have he0 : 0 < e := by
    by_contra hn
    have : e = 0 := by omega
    simp [this] at he
    omega
  exact ⟨p,e,hp,prime_three h hp hp2 hpk,he0,he⟩

/-- The remaining odd composite case, for powers of a prime congruent to 3 modulo 4. -/
def H1 : Prop := ∀ p e : ℕ, p.Prime → p % 4 = 3 → 2 ≤ e →
    IsTerm (p ^ e) → p ^ e = 49

/-- The remaining even composite case, for twice a power of such a prime. -/
def H2 : Prop := ∀ p e : ℕ, p.Prime → p % 4 = 3 → 0 < e →
    IsTerm (2 * p ^ e) → 2 * p ^ e = 49

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1.H2 := by
  intro ho he k hn ht
  have hk : 2 < k := by
    by_contra h
    have hle : k ≤ 2 := by omega
    interval_cases k <;> norm_num [IsTerm, show Nat.totient 3 = 2 by decide] at ht
  have hphi := not_four_dvd_totient hk ht
  by_cases hd : 2 ∣ k
  · obtain ⟨m, rfl⟩ := hd
    have hm2 : ¬ 2 ∣ m := by
      intro h
      apply no_four hk ht
      obtain ⟨v,rfl⟩ := h
      exact ⟨v, by ring⟩
    obtain ⟨p,e,hp,hmod,hE,rfl⟩ :=
      odd_part_power hphi (by omega) hm2 (dvd_mul_left _ _)
    exact he p e hp hmod hE ht
  · obtain ⟨p,e,hp,hmod,hE,rfl⟩ := odd_part_power hphi (by omega) hd (dvd_refl _)
    have he2 : 2 ≤ e := by
      by_contra hh
      have : e = 1 := by omega
      subst e
      exact hn (by simpa using hp)
    exact ho p e hp hmod he2 ht

end OMA.R_oeis_a376338_R1_H2_R1


