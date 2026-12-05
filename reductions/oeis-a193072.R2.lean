import OMAStatements.S_oeis_a193072

namespace OMA.R_oeis_a193072_R2
open OMA.S_oeis_a193072 Finset ArithmeticFunction

/-- A prime-power input cannot simultaneously have composite divisor sum and prime reduced numerator. -/
def H1 : Prop := ∀ N : ℕ, IsTerm N → 1 < N ∧ ¬ IsPrimePow N

/-- The remaining question is whether the divisor sum has at least one prime not dividing the input square. -/
def H2 : Prop := ∀ N : ℕ, IsTerm N → ∃ p : ℕ, p.Prime ∧ p ∣ sigma 1 (N ^ 2) ∧ ¬ p ∣ N ^ 2

private theorem outside_dvd_quot {m n p : ℕ} (hp : p.Prime) (hm : p ∣ m) (hn : ¬ p ∣ n) :
    p ∣ m / m.gcd n := by
  have hc : p.Coprime (m.gcd n) := hp.coprime_iff_not_dvd.mpr
    (fun h => hn (h.trans (Nat.gcd_dvd_right m n)))
  apply hc.dvd_of_dvd_mul_right
  simpa only [Nat.div_mul_cancel (Nat.gcd_dvd_left m n)] using hm

private theorem part_of_exists {m n p : ℕ} (hm : m ≠ 0)
    (hq : (m / m.gcd n).Prime) (hp : p.Prime) (hpm : p ∣ m) (hpn : ¬ p ∣ n) :
    IsPrimePow (coprimePart m n) := by
  have eqp : p = m / m.gcd n :=
    (hq.eq_one_or_self_of_dvd p (outside_dvd_quot hp hpm hpn)).resolve_left hp.ne_one
  have eqset : m.primeFactors.filter (fun q => ¬ q ∣ n) = {p} := by
    ext q
    simp only [mem_filter, Nat.mem_primeFactors, mem_singleton]
    constructor
    · rintro ⟨⟨hq', hqm, _⟩, hqn⟩
      exact ((hq.eq_one_or_self_of_dvd q (outside_dvd_quot hq' hqm hqn)).resolve_left
        hq'.ne_one).trans eqp.symm
    · rintro rfl
      exact ⟨⟨hp, hpm, hm⟩, hpn⟩
  rw [coprimePart, eqset, prod_singleton, isPrimePow_nat_iff]
  exact ⟨p, m.factorization p, hp,
    (hp.pow_dvd_iff_le_factorization hm).mp (by simpa using hpm), rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a193072.main := by
  intro h1 h2 N hN
  obtain ⟨hN1, hNpow⟩ := h1 N hN
  obtain ⟨p, hp, hpm, hpn⟩ := h2 N hN
  exact ⟨hN1, hNpow, part_of_exists (by have := hN.2.2.1; omega)
    hN.2.1 hp hpm hpn⟩

end OMA.R_oeis_a193072_R2
