import OMAReductions.R_OeisA110835_conjecture_R1

-- Reduction OeisA110835.conjecture.R1.H2.R1 of step OeisA110835.conjecture.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA110835_conjecture_R1_H2_R1

/-- Both halves of Oppermann's conjecture from index seven onward. -/
def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k →
    (∃ p : ℕ, p.Prime ∧ k * (k - 1) < p ∧ p < k * k) ∧
    (∃ p : ℕ, p.Prime ∧ k * k < p ∧ p < k * (k + 1))

/-- A bound on consecutive prime gaps in terms of the residue of the lower prime. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬r.Prime) →
    ∀ n : ℕ, 9 ≤ n → p < n * (n - 3) → n * 7 < q →
      q - p + p % n ≤ 2 * n

theorem main : H1 → H2 → OMA.R_OeisA110835_conjecture_R1.H2 := by
  intro hoppermann hgaps n m hm hmn
  by_cases hleft : m + 1 = n
  · subst n
    obtain ⟨p, hp, hlo, hhi⟩ := (hoppermann (m + 1) (by omega)).1
    exact ⟨p, hp, by simpa using hlo.le, hhi.le⟩
  by_cases hright : m + 2 = n
  · subst n
    obtain ⟨p, hp, hlo, hhi⟩ := (hoppermann (m + 1) (by omega)).2
    have hstart : (m + 2) * m ≤ (m + 1) * (m + 1) := by nlinarith
    exact ⟨p, hp, hstart.trans hlo.le, by simpa [Nat.mul_comm] using hhi.le⟩
  have hoff : m + 2 < n := by omega
  by_contra hnone
  let p := Nat.findGreatest Nat.Prime (n * m - 1)
  have hsmall : 2 ≤ n * m - 1 := by
    have := Nat.mul_le_mul_left n hm
    omega
  have hp : p.Prime := Nat.findGreatest_spec hsmall Nat.prime_two
  have hp_lt : p < n * m := by
    have hp_le : p ≤ n * m - 1 := Nat.findGreatest_le (P := Nat.Prime) _
    omega
  have hex : ∃ r : ℕ, n * m ≤ r ∧ r.Prime := Nat.exists_infinite_primes _
  let q := Nat.find hex
  have hq_spec : n * m ≤ q ∧ q.Prime := Nat.find_spec hex
  have hq_gt : n * (m + 1) < q := by
    by_contra! hq_le
    exact hnone ⟨q, hq_spec.2, hq_spec.1, hq_le⟩
  have hconsecutive : ∀ r : ℕ, p < r → r < q → ¬r.Prime := by
    intro r hpr hrq hr
    by_cases hrlo : r < n * m
    · exact Nat.findGreatest_is_greatest hpr (by omega) hr
    · exact Nat.find_min hex hrq ⟨Nat.le_of_not_gt hrlo, hr⟩
  have hpq : p < q := hp_lt.trans_le hq_spec.1
  have hgap := hgaps p q hp hq_spec.2 hpq hconsecutive n (by omega)
    (hp_lt.trans_le (Nat.mul_le_mul_left n (by omega)))
    ((Nat.mul_le_mul_left n (show 7 ≤ m + 1 by omega)).trans_lt hq_gt)
  have hquot : p / n < m := (Nat.div_lt_iff_lt_mul (by omega)).2
    (by simpa [Nat.mul_comm] using hp_lt)
  have hstep : n * (p / n + 2) ≤ n * (m + 1) :=
    Nat.mul_le_mul_left n (by omega)
  rw [Nat.mul_add] at hstep
  have hmod := Nat.div_add_mod p n
  omega

end OMA.R_OeisA110835_conjecture_R1_H2_R1
