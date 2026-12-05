import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2
import Mathlib.NumberTheory.Multiplicity

/-! Two additional primes must divide any surviving exponent. On those
exponents, separate uniform control of prime divisors from exclusion with
a fixed finite prime support. -/
open Filter

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H2_R1


private lemma forced {p d n : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hd : d ∣ n) (hq : Odd (n / d))
    (h1 : p ∣ 2^d+1) (h2 : ¬ p^2 ∣ 2^d+1)
    (h : (2^n+1 : ℕ).Powerful) : p ∣ n := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he := Nat.mul_div_cancel' hd
  by_contra hnp
  have hq' : ¬ p ∣ n / d := fun hv => hnp (he ▸ dvd_mul_of_dvd_right hv d)
  have hx : ¬ p ∣ 2^d := by
    intro hv
    exact hp.not_dvd_one (by simpa using Nat.dvd_sub h1 hv)
  have eqv := padicValNat.pow_add_pow (p := p) (x := 2^d) (y := 1) hodd h1 hx hq
  simp only [one_pow, ← pow_mul, he, padicValNat.eq_zero_of_not_dvd hq', add_zero] at eqv
  have hd' : 2^d+1 ∣ 2^n+1 := by
    simpa only [one_pow, ← pow_mul, he] using hq.nat_add_dvd_pow_add_pow (2^d) 1
  have sq := h p (hp.mem_primeFactors (h1.trans hd') (Nat.succ_ne_zero _))
  exact h2 ((Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.succ_ne_zero _)).mpr
    (eqv ▸ (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.succ_ne_zero _)).mp sq))

private lemma oddQuot {n d : ℕ} (hn : n%4=2) (hd : d∣n) (h : d%4=2) : Odd (n/d) := by
  have eqn := Nat.mul_div_cancel' hd
  have hh : (d*(n/d))%4=2 := by rw [eqn]; exact hn
  rw [Nat.mul_mod,h] at hh
  exact Nat.odd_iff.mpr (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem extra {n : ℕ} (hn : n%4=2) (h5 : 5∣n) (h41 : 41∣n) (h10169 : 10169∣n)
    (h : (2^n+1 : ℕ).Powerful) : 821∣n ∧ 81353∣n := by
  have h2 : 2∣n := by omega
  have h10 : 10∣n := (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd h2 h5
  have ha : 410∣n := (show Nat.Coprime 10 41 by decide).mul_dvd_of_dvd_of_dvd h10 h41
  have hb : 20338∣n := (show Nat.Coprime 2 10169 by decide).mul_dvd_of_dvd_of_dvd h2 h10169
  constructor
  · exact forced (by norm_num) (by decide) ha (oddQuot hn ha (by decide)) (by decide +kernel) (by decide +kernel) h
  · exact forced (by norm_num) (by decide) hb (oddQuot hn hb (by decide)) (by decide +kernel) (by decide +kernel) h


/-- Any surviving powerful values eventually have uniformly smooth exponents. -/
def H1 : Prop := ∃ B : ℕ, ∀ᶠ n : ℕ in atTop,
    n % 4 = 2 → 5 ∣ n → 41 ∣ n → 10169 ∣ n → 821 ∣ n → 81353 ∣ n →
    (2^n + 1 : ℕ).Powerful → ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B

/-- Exclude the surviving exponents supported on any fixed finite set of primes. -/
def H2 : Prop := ∀ B : ℕ, ∀ᶠ n : ℕ in atTop,
    n % 4 = 2 → 5 ∣ n → 41 ∣ n → 10169 ∣ n → 821 ∣ n → 81353 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≤ B) → ¬ (2^n + 1 : ℕ).Powerful

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2.H2 := by
  rintro ⟨B, bound⟩ exclude
  filter_upwards [bound, exclude B] with n hb he
  rintro hn ⟨h5, h41, h10169⟩ hp
  obtain ⟨ha, hc⟩ := extra hn h5 h41 h10169 hp
  exact he hn h5 h41 h10169 ha hc (hb hn h5 h41 h10169 ha hc hp) hp

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H2_R1
