import OMAReductions.R_oeis_a064708_R1

namespace OMA.R_oeis_a064708_R1_H2_R1

private theorem prime_power_part {q k v : ℕ} (hq : q.Prime) (hk : k ≠ 0)
    (hv : 1 < v) (hqv : ¬ q ∣ v) (hc : (q ^ k * v).primeFactors.card = 2) :
    ∃ p e : ℕ, p.Prime ∧ v = p ^ e := by
  obtain ⟨p, hp, hpv⟩ := Nat.exists_prime_and_dvd (by omega : v ≠ 1)
  have hqp : q ≠ p := by rintro rfl; exact hqv hpv
  have hv0 : v ≠ 0 := by omega
  have hn : q ^ k * v ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ hq.ne_zero) hv0
  have hqm : q ∈ (q ^ k * v).primeFactors :=
    hq.mem_primeFactors ((dvd_pow_self _ hk).trans (dvd_mul_right _ _)) hn
  have hpm : p ∈ (q ^ k * v).primeFactors :=
    hp.mem_primeFactors (hpv.trans (dvd_mul_left _ _)) hn
  have hs : ({q, p} : Finset ℕ) = (q ^ k * v).primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption
    · rw [hc, Finset.card_pair hqp]
  have hvs : v.primeFactors = {p} := by
    ext r
    simp only [Finset.mem_singleton]
    constructor
    · intro hr
      have hm := Nat.primeFactors_mono (dvd_mul_left v (q ^ k)) hn hr
      rw [← hs, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | he
      · exact False.elim (hqv (Nat.dvd_of_mem_primeFactors hr))
      · exact he
    · rintro rfl
      exact hp.mem_primeFactors hpv hv0
  refine ⟨p, v.factorization p, hp, ?_⟩
  simpa only [hvs, Finset.prod_singleton] using Nat.prod_primeFactors_pow_factorization hv0

/-- A power congruent to −1 modulo 24 must have odd exponent and base congruent to −1. -/
private theorem power_residue {p e : ℕ} (h : p ^ e % 24 = 23) :
    p % 24 = 23 ∧ e % 2 = 1 := by
  have he : e ≠ 0 := by rintro rfl; simp at h
  have hd {m : ℕ} (h24 : m ∣ 24) (hm : 23 % m ≠ 0) : p % m ≠ 0 := by
    intro hz
    have hm' := Nat.mod_mod_of_dvd (p ^ e) h24
    rw [h] at hm'
    exact hm (hm'.trans (Nat.mod_eq_zero_of_dvd
      ((Nat.dvd_of_mod_eq_zero hz).trans (dvd_pow_self p he))))
  have h2 : (p % 24) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 24)]
    have := hd (by decide : 2 ∣ 24) (by decide)
    omega
  have h3 : (p % 24) % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 24)]
    exact hd (by decide : 3 ∣ 24) (by decide)
  have hsq : p ^ 2 % 24 = 1 := by
    rw [Nat.pow_mod]
    have residues : ∀ r : Fin 24, r.val % 2 = 1 → r.val % 3 ≠ 0 → r.val ^ 2 % 24 = 1 := by
      decide
    exact residues ⟨p % 24, Nat.mod_lt p (by decide)⟩ h2 h3
  rw [OMA.R_oeis_a064708_R1.pow_mod_period p 2 24 e hsq] at h
  have he' : e % 2 = 1 := by
    by_contra hne
    rw [show e % 2 = 0 by omega] at h
    norm_num at h
  rw [he', pow_one] at h
  exact ⟨h, he'⟩

private theorem constrained_part {q k v : ℕ} (hq : q.Prime) (hk : k ≠ 0)
    (hv : v % 24 = 23) (hqv : ¬ q ∣ v) (hc : (q ^ k * v).primeFactors.card = 2) :
    ∃ p e : ℕ, p.Prime ∧ p % 24 = 23 ∧ e % 2 = 1 ∧ v = p ^ e := by
  obtain ⟨p, e, hp, hvp⟩ := prime_power_part hq hk (by omega : 1 < v) hqv hc
  rw [hvp] at hv
  obtain ⟨hr, he⟩ := power_residue hv
  exact ⟨p, e, hp, hr, he, hvp⟩

/-- The odd parts of the three entries immediately below the smooth number. -/
private theorem three_parts (a b : ℕ) (ha : a % 12 = 7) (hb : b % 12 = 7)
    (hr : ∀ i < 9, (2 ^ a * 3 ^ b - 5 + i).primeFactors.card = 2) :
    ∃ p q r e f g : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p % 24 = 23 ∧ q % 24 = 23 ∧ r % 24 = 23 ∧ e % 2 = 1 ∧ f % 2 = 1 ∧ g % 2 = 1 ∧
      2 ^ a * 3 ^ b = 2 * p ^ e + 2 ∧ 2 ^ a * 3 ^ b = 3 * q ^ f + 3 ∧
      2 ^ a * 3 ^ b = 4 * r ^ g + 4 := by
  have hdiv : 288 ∣ 2 ^ a * 3 ^ b := by
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 (by omega : 5 ≤ a))
      (pow_dvd_pow 3 (by omega : 2 ≤ b))
  obtain ⟨t, ht⟩ := hdiv
  have hn : 0 < 2 ^ a * 3 ^ b := by positivity
  have ht0 : 0 < t := by omega
  let u := 144 * t - 1
  let v := 96 * t - 1
  let w := 72 * t - 1
  have hu : u % 24 = 23 := by dsimp [u]; omega
  have hv : v % 24 = 23 := by dsimp [v]; omega
  have hw : w % 24 = 23 := by dsimp [w]; omega
  have eu : 2 * u + 2 = 2 ^ a * 3 ^ b := by dsimp [u]; omega
  have ev : 3 * v + 3 = 2 ^ a * 3 ^ b := by dsimp [v]; omega
  have ew : 4 * w + 4 = 2 ^ a * 3 ^ b := by dsimp [w]; omega
  have cu : (2 ^ 1 * u).primeFactors.card = 2 := by
    rw [show 2 ^ 1 * u = 2 ^ a * 3 ^ b - 5 + 3 by omega]
    exact hr 3 (by decide)
  have cv : (3 ^ 1 * v).primeFactors.card = 2 := by
    rw [show 3 ^ 1 * v = 2 ^ a * 3 ^ b - 5 + 2 by omega]
    exact hr 2 (by decide)
  have cw : (2 ^ 2 * w).primeFactors.card = 2 := by
    rw [show 2 ^ 2 * w = 2 ^ a * 3 ^ b - 5 + 1 by omega]
    exact hr 1 (by decide)
  obtain ⟨p, e, hp, hpr, he, hup⟩ :=
    constrained_part (by decide : Nat.Prime 2) (by decide) hu (by omega) cu
  obtain ⟨q, f, hq, hqr, hf, hvq⟩ :=
    constrained_part (by decide : Nat.Prime 3) (by decide) hv (by omega) cv
  obtain ⟨r, g, hp', hrr, hg, hwr⟩ :=
    constrained_part (by decide : Nat.Prime 2) (by decide) hw (by omega) cw
  exact ⟨p, q, r, e, f, g, hp, hq, hp', hpr, hqr, hrr, he, hf, hg,
    by simpa only [hup] using eu.symm, by simpa only [hvq] using ev.symm,
    by simpa only [hwr] using ew.symm⟩

/-- The case where all three odd parts are prime. -/
def H1 : Prop := ∀ a b p q r : ℕ, a % 12 = 7 → b % 12 = 7 →
  p.Prime → q.Prime → r.Prime → p % 24 = 23 → q % 24 = 23 → r % 24 = 23 →
  2 ^ a * 3 ^ b = 2 * p + 2 → 2 ^ a * 3 ^ b = 3 * q + 3 → 2 ^ a * 3 ^ b = 4 * r + 4 →
  ¬ ∀ i < 9, (2 ^ a * 3 ^ b - 5 + i).primeFactors.card = 2

/-- The case where at least one odd part is a proper prime power with odd exponent. -/
def H2 : Prop := ∀ a b p q r e f g : ℕ, a % 12 = 7 → b % 12 = 7 →
  p.Prime → q.Prime → r.Prime → p % 24 = 23 → q % 24 = 23 → r % 24 = 23 →
  e % 2 = 1 → f % 2 = 1 → g % 2 = 1 → (3 ≤ e ∨ 3 ≤ f ∨ 3 ≤ g) →
  2 ^ a * 3 ^ b = 2 * p ^ e + 2 → 2 ^ a * 3 ^ b = 3 * q ^ f + 3 →
  2 ^ a * 3 ^ b = 4 * r ^ g + 4 → ¬ ∀ i < 9, (2 ^ a * 3 ^ b - 5 + i).primeFactors.card = 2

theorem main : H1 → H2 → OMA.R_oeis_a064708_R1.H2 := by
  intro h1 h2 a b ha hb hr
  obtain ⟨p, q, r, e, f, g, hp, hq, hrp, hpr, hqr, hrr, he, hf, hg, eu, ev, ew⟩ :=
    three_parts a b ha hb hr
  by_cases h : 3 ≤ e ∨ 3 ≤ f ∨ 3 ≤ g
  · exact h2 a b p q r e f g ha hb hp hq hrp hpr hqr hrr he hf hg h eu ev ew hr
  · rw [show e = 1 by omega, pow_one] at eu
    rw [show f = 1 by omega, pow_one] at ev
    rw [show g = 1 by omega, pow_one] at ew
    exact h1 a b p q r ha hb hp hq hrp hpr hqr hrr eu ev ew hr

end OMA.R_oeis_a064708_R1_H2_R1
