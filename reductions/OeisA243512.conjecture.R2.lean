import FormalConjectures.OEIS.«243512»

/-!
# Prime-power factorization of witnesses for OEIS A243512

Credit: @julianibarz
-/

namespace OMA.R_OeisA243512_conjecture_R2

open Finset OeisA243512
open scoped ArithmeticFunction.sigma

private lemma a_ne_zero_of_witness {n i : ℕ} (hi : 0 < i) (h : abundancyDiff i = n) :
    a n ≠ 0 := by
  unfold a
  have hne : {j : ℕ | 0 < j ∧ abundancyDiff j = n}.Nonempty := ⟨i, hi, h⟩
  exact (Nat.sInf_mem hne).1.ne'

private lemma eq_of_scaled_eq {a b d k t : ℕ} (hd : 0 < d)
    (ha : a * d + k = t) (hb : b * d + k = t) : a = b :=
  Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel (ha.trans hb.symm))

/-- The gcd in the abundancy fraction splits across a coprime cofactor and prime power.
The divisor-sum input is Mathlib's `ArithmeticFunction.isMultiplicative_sigma` and
`ArithmeticFunction.sigma_one_apply_prime_pow`. -/
def H1 : Prop :=
  ∀ m p e : ℕ, 0 < m → p.Prime → ¬ p ∣ m →
    let s := σ 1 m
    let u := ∑ j ∈ range (e + 1), p ^ j
    abundancyDiff (m * p ^ e) * (m.gcd (s * u) * (p ^ e).gcd s) + m * p ^ e = s * u

/-- Beyond pure prime powers and the linear case, find a cofactor and its largest prime
power extension. For each cofactor `m`, the bound leaves finitely many prime powers. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∀ p e : ℕ, p.Prime → 0 < e → (∑ j ∈ range e, p ^ j) ≠ n) →
    (∀ m p : ℕ, 1 < m → p.Prime → ¬ p ∣ m → ¬ p ∣ σ 1 m →
      n * m.gcd (σ 1 m * (p + 1)) + m * p ≠ σ 1 m * (p + 1)) →
    ∃ m p e : ℕ, 1 < m ∧ p.Prime ∧ ¬ p ∣ m ∧ 0 < e ∧
      (∀ q : ℕ, q.Prime → q ∣ m → q < p) ∧
      (1 < e ∨ p ∣ σ 1 m) ∧ p ^ e ≤ n * m * σ 1 m ∧
      let s := σ 1 m
      let u := ∑ j ∈ range (e + 1), p ^ j
      n * (m.gcd (s * u) * (p ^ e).gcd s) + m * p ^ e = s * u

theorem main : H1 → H2 → type_of% @OeisA243512.conjecture := by
  intro h1 h2 n
  by_cases hn : 2 ≤ n
  · by_cases hpow : ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ (∑ j ∈ range e, p ^ j) = n
    · obtain ⟨p, e, hp, _, hsum⟩ := hpow
      apply a_ne_zero_of_witness (pow_pos hp.pos e)
      have h := h1 1 p e Nat.one_pos hp hp.not_dvd_one
      dsimp only at h
      simpa [sum_range_succ, hsum] using h
    by_cases hlin : ∃ m p : ℕ, 1 < m ∧ p.Prime ∧ ¬ p ∣ m ∧ ¬ p ∣ σ 1 m ∧
        n * m.gcd (σ 1 m * (p + 1)) + m * p = σ 1 m * (p + 1)
    · obtain ⟨m, p, hm, hp, hpm, hps, hlin⟩ := hlin
      have hm0 : 0 < m := by omega
      apply a_ne_zero_of_witness (Nat.mul_pos hm0 hp.pos)
      have hgcd : p.gcd (σ 1 m) = 1 := hp.coprime_iff_not_dvd.mpr hps
      have h := h1 m p 1 hm0 hp hpm
      dsimp only at h
      rw [sum_range_succ, sum_range_one, pow_zero, pow_one, Nat.add_comm 1 p, hgcd, mul_one] at h
      exact eq_of_scaled_eq (Nat.gcd_pos_of_pos_left _ hm0) h hlin
    obtain ⟨m, p, e, hm, hp, hpm, _, _, _, _, heq⟩ :=
      h2 n hn (fun p e hp he heq => hpow ⟨p, e, hp, he, heq⟩)
        (fun m p hm hp hpm hps heq => hlin ⟨m, p, hm, hp, hpm, hps, heq⟩)
    have hm0 : 0 < m := by omega
    have hpe : 0 < p ^ e := pow_pos hp.pos e
    apply a_ne_zero_of_witness (Nat.mul_pos hm0 hpe)
    exact eq_of_scaled_eq
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hm0) (Nat.gcd_pos_of_pos_left _ hpe))
      (h1 m p e hm0 hp hpm) heq
  · interval_cases n
    · simp [a_0]
    · simp [a_1]

end OMA.R_OeisA243512_conjecture_R2
