import OMAReductions.R_OeisA81091_conjectureA81091_R1

-- Reduction OeisA81091.conjectureA81091.R1.H2.R1 of step OeisA81091.conjectureA81091.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA81091_conjectureA81091_R1_H2_R1

/-- Arbitrarily far out, a block has more than `√n` three-bit candidates
with no prime divisor at most half their square root. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ s : Finset ℕ, n.sqrt < s.card ∧
    ∀ p ∈ s, 2 ^ n ≤ p ∧ p < 2 ^ (2 * n) ∧ p.bits.count true = 3 ∧
      ∀ q : ℕ, q.Prime → q ∣ p → p < 4 * q ^ 2

/-- In every sufficiently late block, at most `√n` three-bit numbers are
products of two primes whose ratio is less than four. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s : Finset ℕ,
    (∀ p ∈ s, 2 ^ n ≤ p ∧ p < 2 ^ (2 * n) ∧ p.bits.count true = 3 ∧
      ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ b < 4 * a ∧ p = a * b) →
    s.card ≤ n.sqrt

private theorem balanced_factors {p : ℕ} (hp : 64 ≤ p) (hnp : ¬p.Prime)
    (hrough : ∀ q : ℕ, q.Prime → q ∣ p → p < 4 * q ^ 2) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ b < 4 * a ∧ p = a * b := by
  let a := p.minFac
  have ha : a.Prime := Nat.minFac_prime (by omega)
  obtain ⟨b, heq⟩ := Nat.minFac_dvd p
  change p = a * b at heq
  have hab : a ≤ b := by
    have hs : a ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    exact Nat.le_of_mul_le_mul_left (by simpa only [pow_two, heq] using hs) ha.pos
  have hpa : p < 4 * a ^ 2 := hrough a ha (Nat.minFac_dvd p)
  have hb_lt : b < 4 * a := by
    apply Nat.lt_of_mul_lt_mul_left (a := a)
    simpa only [pow_two, heq, mul_left_comm 4 a a] using hpa
  have hb : b.Prime := by
    by_contra hnb
    have hb2 : 2 ≤ b := ha.two_le.trans hab
    have hc : b.minFac.Prime := Nat.minFac_prime (by omega)
    have hbp : b ∣ p := ⟨a, by simpa only [Nat.mul_comm b a] using heq⟩
    have hac : a ≤ b.minFac :=
      Nat.minFac_le_of_dvd hc.two_le ((Nat.minFac_dvd b).trans hbp)
    have ha_sq : a ^ 2 ≤ b :=
      (Nat.pow_le_pow_left hac 2).trans (Nat.minFac_sq_le_self (by omega) hnb)
    have ha_lt : a < 4 := by
      apply Nat.lt_of_mul_lt_mul_left (a := a)
      simpa only [pow_two, Nat.mul_comm a 4] using
        (ha_sq.trans_lt hb_lt : a ^ 2 < 4 * a)
    have hsmall : p < 64 := hpa.trans_le (by
      have hs := Nat.pow_le_pow_left (Nat.le_of_lt ha_lt) 2
      omega)
    omega
  exact ⟨a, b, ha, hb, hab, hb_lt, heq⟩

theorem main : H1 → H2 → OMA.R_OeisA81091_conjectureA81091_R1.H2 := by
  intro h₁ h₂ M _
  obtain ⟨N, hbound⟩ := h₂
  obtain ⟨n, hn, s, hs, hmem⟩ := h₁ (max N (max M 6))
  have hp_exists : ∃ p ∈ s, p.Prime := by
    by_contra hnone
    have hcard : s.card ≤ n.sqrt := hbound n (by omega) s (by
      intro p hp
      obtain ⟨hlow, hhigh, hbits, hrough⟩ := hmem p hp
      have hp64 : 64 ≤ p :=
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 6 ≤ n)).trans hlow
      exact ⟨hlow, hhigh, hbits,
        balanced_factors hp64 (fun hprime => hnone ⟨p, hp, hprime⟩) hrough⟩)
    exact (not_lt_of_ge hcard) hs
  obtain ⟨p, hp, hprime⟩ := hp_exists
  obtain ⟨hlow, _, hbits, _⟩ := hmem p hp
  have hMp : M < p := (show M ≤ n by omega).trans_lt (Nat.lt_two_pow_self.trans_le hlow)
  exact ⟨p, hMp, hprime, hbits⟩

end OMA.R_OeisA81091_conjectureA81091_R1_H2_R1
