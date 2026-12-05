import OMAStatements.S_oeis_a129515

/-!
# Reduction of A129515
A single large pair gives every bound in H1. The tail replaces equality of
prime supports by equality of the existence of base-prime carries.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a129515_R1

open OMA.S_oeis_a129515

def H1 : Prop :=
  ∀ N : ℕ, N ≤ (2 ^ 209 - 2) → ∃ m : ℕ, N < m ∧ isTerm m

def H2 : Prop :=
  ∀ N : ℕ, (2 ^ 209 - 2) < N → ∃ m k : ℕ, N < m ∧ m < k ∧
    ∀ p : ℕ, p.Prime →
      ((∃ i : ℕ, 0 < i ∧ p ^ i ≤ 2 * (m % p ^ i)) ↔
       (∃ i : ℕ, 0 < i ∧ p ^ i ≤ 2 * (k % p ^ i)))

theorem dvd_centralBinom_iff_carry {n p : ℕ} (hp : p.Prime) :
    p ∣ n.centralBinom ↔ ∃ i : ℕ, 0 < i ∧ p ^ i ≤ 2 * (n % p ^ i) := by
  have hf := Nat.factorization_choose (b := Nat.log p (2 * n) + 1) hp
    (show n ≤ 2 * n by omega) (Nat.lt_succ_self _)
  rw [show 2 * n - n = n by omega] at hf
  simp only [← two_mul] at hf
  change n.centralBinom.factorization p =
    ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
      (fun i => p ^ i ≤ 2 * (n % p ^ i))).card at hf
  constructor
  · intro hd
    have hpos := hp.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne' hd
    rw [hf] at hpos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    obtain ⟨hrange, hcarry⟩ := Finset.mem_filter.mp hi
    exact ⟨i, (Finset.mem_Ico.mp hrange).1, hcarry⟩
  · rintro ⟨i, hi, hcarry⟩
    have hpow : p ^ i ≤ 2 * n := hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
    have hlog := Nat.le_log_of_pow_le hp.one_lt hpow
    have hcard : 0 < ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
        (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨hi, Nat.lt_succ_of_le hlog⟩, hcarry⟩⟩
    apply Nat.dvd_of_factorization_pos
    rw [hf]
    exact hcard.ne'

theorem prime_mem_iff {a p : ℕ} (ha : 0 < a) :
    p ∈ OMA.S_oeis_a129515.primeFactors a ↔ p.Prime ∧ p ∣ a := by
  simp only [OMA.S_oeis_a129515.primeFactors, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨And.right, fun h => ⟨⟨h.1.two_le, Nat.le_of_dvd ha h.2⟩, h⟩⟩

theorem samePrimeFactors_of_dvd_iff {m k : ℕ}
    (h : ∀ p : ℕ, p.Prime → (p ∣ m.centralBinom ↔ p ∣ k.centralBinom)) :
    samePrimeFactors m k := by
  unfold samePrimeFactors
  ext p
  change p ∈ OMA.S_oeis_a129515.primeFactors m.centralBinom ↔
    p ∈ OMA.S_oeis_a129515.primeFactors k.centralBinom
  rw [prime_mem_iff (Nat.centralBinom_pos m), prime_mem_iff (Nat.centralBinom_pos k)]
  exact ⟨fun ⟨hp, hd⟩ => ⟨hp, (h p hp).mp hd⟩,
    fun ⟨hp, hd⟩ => ⟨hp, (h p hp).mpr hd⟩⟩

theorem samePrimeFactors_succ_of_dvd {n : ℕ}
    (hleft : ∀ p : ℕ, p.Prime → p ∣ n + 1 → p ∣ (n + 1).centralBinom)
    (hright : ∀ p : ℕ, p.Prime → p ∣ 2 * (2 * n + 1) → p ∣ n.centralBinom) :
    samePrimeFactors n (n + 1) := by
  apply samePrimeFactors_of_dvd_iff
  intro p hp
  have heq := Nat.succ_mul_centralBinom_succ n
  constructor
  · intro hd
    have h : p ∣ (n + 1) * (n + 1).centralBinom := by
      rw [heq]
      exact dvd_mul_of_dvd_right hd _
    exact (hp.dvd_mul.mp h).elim (hleft p hp) id
  · intro hd
    have h : p ∣ (2 * (2 * n + 1)) * n.centralBinom := by
      rw [← heq]
      exact dvd_mul_of_dvd_right hd _
    exact (hp.dvd_mul.mp h).elim (hright p hp) id

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a129515.main := by
  intro h1 h2 N
  by_cases hsmall : N ≤ (2 ^ 209 - 2)
  · exact h1 N hsmall
  obtain ⟨m, k, hm, hmk, hcarry⟩ := h2 N (by omega)
  refine ⟨m, hm, k, hmk, samePrimeFactors_of_dvd_iff ?_⟩
  intro p hp
  exact (dvd_centralBinom_iff_carry hp).trans
    ((hcarry p hp).trans (dvd_centralBinom_iff_carry hp).symm)

end OMA.R_oeis_a129515_R1
