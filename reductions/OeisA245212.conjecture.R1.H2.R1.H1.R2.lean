import OMAReductions.R_OeisA245212_conjecture_R1_H2_R1

-- Reduction OeisA245212.conjecture.R1.H2.R1.H1.R2 of step OeisA245212.conjecture.R1.H2.R1.H1
-- Credit: @xJayyman

/-! Split by the number of odd prime factors of the cofactor `m`.

With `P = m τ(m) - σ(m)` and `Q = f(m) - m τ(m)`, where `f(m) = ∑_{d ∣ m} d τ(d)`, the equation
`a(2^k m) = σ(2^k m)` is equivalent to `P (2^(k+1) - 1) = Q (k 2^(k+1) + 1)`. For a prime power
`m = p^e` one has the identity `P = (p - 1) Q`, so the equation becomes `2^(k+1) (p - 1 - k) = p`,
impossible for odd `p`. This case is proved below (`prime_power_case`), with no hypothesis.
The remaining cofactors have two, or at least three, distinct odd prime factors. -/

namespace OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Cofactors with exactly two distinct prime factors. -/
def H1 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → Odd m → 1 < m → m.primeFactors.card = 2 →
    m.primeFactors.card ≤ (∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p+2)) →
    (¬ ∃ p b : ℕ, p.Prime ∧ Odd p ∧ p.Coprime b ∧ 2^k*m = p*b) →
    OeisA245212.a (2^k*m) ≠ (σ 1 (2^k*m) : ℤ)

/-- Cofactors with at least three distinct prime factors. -/
def H2 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → Odd m → 1 < m → 3 ≤ m.primeFactors.card →
    m.primeFactors.card ≤ (∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p+2)) →
    (¬ ∃ p b : ℕ, p.Prime ∧ Odd p ∧ p.Coprime b ∧ 2^k*m = p*b) →
    OeisA245212.a (2^k*m) ≠ (σ 1 (2^k*m) : ℤ)

/-- The weighted divisor sum `∑_{d ∣ n} d τ(d)` as a multiplicative arithmetic function. -/
lemma moment_spec : ∃ F : ArithmeticFunction ℕ, F.IsMultiplicative ∧
    ∀ n, F n = ∑ d ∈ n.divisors, d * d.divisors.card := by
  refine ⟨(pmul ArithmeticFunction.id (σ 0)) * ArithmeticFunction.zeta, ?_, ?_⟩
  · exact (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta
  · intro n
    rw [← natCoe_nat ArithmeticFunction.zeta, coe_mul_zeta_apply]
    refine sum_congr rfl fun d _ => ?_
    simp [pmul_apply, sigma_zero_apply]

lemma moment_prime_pow (p e : ℕ) (hp : p.Prime) :
    (∑ d ∈ (p^e).divisors, d * d.divisors.card) = ∑ i ∈ range (e+1), p^i * (i+1) := by
  rw [Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.divisors_prime_pow hp, card_map, card_range]

lemma moment_mul {u v : ℕ} (hc : u.Coprime v) :
    (∑ d ∈ (u*v).divisors, d * d.divisors.card) =
      (∑ d ∈ u.divisors, d * d.divisors.card) * (∑ d ∈ v.divisors, d * d.divisors.card) := by
  obtain ⟨F, hF, h⟩ := moment_spec
  rw [← h, ← h, ← h, hF.map_mul_of_coprime hc]

lemma two_moment (k : ℕ) :
    ((∑ i ∈ range (k+1), 2^i * (i+1) : ℕ) : ℤ) = k * 2^(k+1) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    rw [ih]
    ring

lemma two_geom (k : ℕ) : ((∑ i ∈ range (k+1), 2^i : ℕ) : ℤ) = 2^(k+1) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    rw [ih]
    ring

/-- The prime-power identity `(e+1) p^e = σ(p^e) + (p-1) Q`. -/
lemma odd_identity (p e : ℕ) :
    ((e:ℤ)+1) * (p:ℤ)^e = ((∑ i ∈ range (e+1), p^i : ℕ) : ℤ) +
      ((p:ℤ)-1) * ((∑ i ∈ range e, p^i * (i+1) : ℕ) : ℤ) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, sum_range_succ (fun i => p^i * (i+1))]
    push_cast at ih ⊢
    linear_combination ih

lemma prime_power_case (k p e : ℕ) (hp : p.Prime) (hodd : Odd p) (he : 1 ≤ e) :
    OeisA245212.a (2^k * p^e) ≠ (σ 1 (2^k * p^e) : ℤ) := by
  intro h
  have hc : (2^k).Coprime (p^e) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two hp).mpr (by
      rintro rfl; exact (Nat.not_even_iff_odd.mpr hodd) even_two))
  have hn : 2^k * p^e ≠ 0 := Nat.mul_ne_zero (by positivity) (pow_ne_zero _ hp.ne_zero)
  -- the equation in the form F(n) + σ(n) = 2 n τ(n)
  have hs : (∑ d ∈ (2^k*p^e).divisors, d*d.divisors.card) =
      (2^k*p^e)*(2^k*p^e).divisors.card +
        ∑ d ∈ (2^k*p^e).properDivisors, d*d.divisors.card := by
    calc
      _ = ∑ d ∈ insert (2^k*p^e) (2^k*p^e).properDivisors, d*d.divisors.card := by
          rw [Nat.insert_self_properDivisors hn]
      _ = _ := sum_insert Nat.self_notMem_properDivisors
  unfold OeisA245212.a at h
  have heq : ((∑ d ∈ (2^k*p^e).divisors, d*d.divisors.card : ℕ) : ℤ) + (σ 1 (2^k*p^e) : ℤ) =
      2 * ((2^k*p^e : ℕ) : ℤ) * (((2^k*p^e).divisors.card : ℕ) : ℤ) := by
    rw [hs]; push_cast; push_cast at h; linarith
  rw [moment_mul hc, moment_prime_pow 2 k Nat.prime_two, moment_prime_pow p e hp,
    isMultiplicative_sigma.map_mul_of_coprime hc, Nat.Coprime.card_divisors_mul hc,
    Nat.divisors_prime_pow Nat.prime_two, Nat.divisors_prime_pow hp,
    sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow hp] at heq
  simp only [card_map, card_range] at heq
  push_cast at heq
  have hA := two_moment k
  have hS := two_geom k
  have hI := odd_identity p e
  push_cast at hA hS hI
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [sum_range_succ (fun i => (p:ℤ)^i * ((i:ℤ)+1))] at heq
  set Q : ℤ := ∑ i ∈ range (e'+1), (p:ℤ)^i * ((i:ℤ)+1) with hQ
  have hQpos : 0 < Q := by
    rw [hQ, sum_range_succ']
    have : 0 ≤ ∑ i ∈ range e', (p:ℤ)^(i+1) * (((i+1:ℕ):ℤ)+1) :=
      sum_nonneg fun i _ => by positivity
    push_cast at this ⊢
    linarith
  -- reduce to Q * ((p-1)(X-1) - (kX+1)) = 0 with X = 2^(k+1)
  have key : Q * (((p:ℤ)-1) * (2^(k+1) - 1) - (k * 2^(k+1) + 1)) = 0 := by
    rw [hA, hS] at heq
    linear_combination (-1 : ℤ) * heq - (2^(k+1) - 1 : ℤ) * hI
  have hlin : ((p:ℤ)-1) * (2^(k+1) - 1) = k * 2^(k+1) + 1 := by
    have := (mul_eq_zero.mp key).resolve_left hQpos.ne'
    linarith
  have hp2 : (p:ℤ) = 2 * (2^k * ((p:ℤ) - 1 - k)) := by
    linear_combination (-1 : ℤ) * hlin
  have : Even p := by
    have : Even (p:ℤ) := ⟨2^k * ((p:ℤ) - 1 - k), by linear_combination hp2⟩
    exact_mod_cast this
  exact (Nat.not_even_iff_odd.mpr hodd) this

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 k m hk hm hm1 hcount hnone
  have hpos : 0 < m.primeFactors.card := by
    rw [card_pos, Nat.nonempty_primeFactors]; exact hm1
  rcases (show m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 ∨
      3 ≤ m.primeFactors.card by omega) with h | h | h
  · obtain ⟨p, hp⟩ := card_eq_one.mp h
    have hpm : p ∈ m.primeFactors := by rw [hp]; exact mem_singleton_self p
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hm' : m = p ^ m.factorization p := by
      conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hm.pos.ne']
      rw [Finsupp.prod, Nat.support_factorization, hp, prod_singleton]
    have he : 1 ≤ m.factorization p :=
      (hpp.dvd_iff_one_le_factorization hm.pos.ne').mp (Nat.dvd_of_mem_primeFactors hpm)
    have hodd : Odd p := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpm)
    rw [hm']
    exact prime_power_case k p _ hpp hodd he
  · exact h1 k m hk hm hm1 h hcount hnone
  · exact h2 k m hk hm hm1 h hcount hnone

end OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2
