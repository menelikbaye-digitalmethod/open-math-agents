import OMAStatements.S_mse_3534503

/-!
# Bounded prime lengths for the odd divisor-sum problem

A counterexample would give a finite set of odd primes closed under the prime
divisors of a geometric sum for each prime in the set. Let P be its largest prime.
The prime length r can be chosen below P: a divisor of the sum exceeds r. Thus
the second step amounts to checking a finite elimination problem for each P.
A prime can be deleted once each admissible length has a factor outside the
initial set or one already deleted. Its rank records its deletion round.

Credit: @perturbedmuffin
-/
namespace OMA.R_mse_3534503_R2

/-- A prime-length geometric sum has a prime divisor larger than its length.
A primitive divisor of p^r-1 has order r and hence is 1 modulo r. -/
def H1 : Prop :=
  ∀ p r : ℕ, p.Prime → 2 < p → r.Prime → 2 < r →
    ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧ r < q

/-- Every finite bound admits an elimination order for its odd primes.
There are only finitely many bases and prime lengths to test at any fixed P. -/
def H2 : Prop :=
  ∀ P : ℕ, ∃ rank : ℕ → ℕ, ∀ p : ℕ, p.Prime → 2 < p → p ≤ P →
    ∀ r : ℕ, r.Prime → 2 < r → r < P →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧ (P < q ∨ rank q < rank p)


open scoped ArithmeticFunction.sigma
open Finset ArithmeticFunction

lemma sigma_primepart_dvd {b p : ℕ} (hp : p ∈ b.primeFactors) :
    σ 1 (p^(2*b.factorization p)) ∣ σ 1 (b^2) := by
  obtain ⟨hpp, _, hb⟩ := Nat.mem_primeFactors.mp hp
  rw [sigma_one_apply_prime_pow hpp,
    sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 hb)]
  simpa [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul,
    Nat.primeFactors_pow b (by decide : 2 ≠ 0)] using
      (Finset.dvd_prod_of_mem (fun q : ℕ => ∑ i ∈ Finset.range (2*b.factorization q+1), q^i) hp)

lemma geom_sum_dvd_of_dvd_length (p : ℕ) {a b : ℕ} (h : a ∣ b) :
    (∑ i ∈ Finset.range a, p^i) ∣ (∑ i ∈ Finset.range b, p^i) := by
  obtain ⟨k,rfl⟩ := h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add]
    apply dvd_add ih
    simp_rw [pow_add]
    rw [← Finset.mul_sum]
    exact dvd_mul_left _ _

lemma prime_length_factor {b p : ℕ} (hp : p ∈ b.primeFactors) :
    ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ 2*b.factorization p+1 ∧
      (∑ i ∈ Finset.range r, p^i) ∣ σ 1 (b^2) := by
  obtain ⟨hpp, hpb, hb⟩ := Nat.mem_primeFactors.mp hp
  have he := hpp.factorization_pos_of_dvd hb hpb
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (by omega : 2*b.factorization p+1 ≠ 1)
  have hodd : Odd r := hr.odd_of_ne_two (by rintro rfl; omega)
  have hdiv := sigma_primepart_dvd hp
  rw [sigma_one_apply_prime_pow hpp] at hdiv
  exact ⟨r,hr,hodd,hrd,(geom_sum_dvd_of_dvd_length p hrd).trans hdiv⟩

lemma odd_length_sigma_dvd {b p : ℕ} (hp : p ∈ b.primeFactors) :
    ∃ r : ℕ, r.Prime ∧ 2 < r ∧ (∑ i ∈ Finset.range r, p^i) ∣ σ 1 (b^2) := by
  obtain ⟨r,hr,⟨k,hk⟩,_,hd⟩ := prime_length_factor hp
  exact ⟨r,hr,by have := hr.two_le; omega,hd⟩

theorem main : H1 → H2 → type_of% @OMA.S_mse_3534503.main := by
  intro h1 h2 k hk m hd
  let b := 2*k+1
  have hb : 1 < b := by dsimp [b]; omega
  have hn := Nat.nonempty_primeFactors.mpr hb
  let P := b.primeFactors.max' hn
  have upper (p : ℕ) (h : p ∈ b.primeFactors) : p ≤ P := Finset.le_max' _ _ h
  obtain ⟨rank, horder⟩ := h2 P
  obtain ⟨p, hpin, hmin⟩ := b.primeFactors.exists_min_image rank hn
  have hp := (Nat.mem_primeFactors.mp hpin).1
  have hpodd : 2 < p := by
    have hpb := (Nat.mem_primeFactors.mp hpin).2.1
    change p ∣ 2*k+1 at hpb
    have := hp.two_le
    by_contra! h
    have : p = 2 := by omega
    subst p
    omega
  obtain ⟨r, hr, hr2, hsum⟩ := odd_length_sigma_dvd hpin
  have closed (q : ℕ) (hq : q.Prime) (hdiv : q ∣ ∑ i ∈ Finset.range r, p^i) :
      q ∈ b.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    exact ⟨hq, hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow (hdiv.trans (hsum.trans hd))), by omega⟩
  obtain ⟨q, hq, hdiv, hrq⟩ := h1 p r hp hpodd hr hr2
  have hrP : r < P := hrq.trans_le (upper q (closed q hq hdiv))
  obtain ⟨t, ht, htdvd, hbad⟩ := horder p hp hpodd (upper p hpin) r hr hr2 hrP
  have htS := closed t ht htdvd
  exact hbad.elim (not_lt_of_ge (upper t htS)) (not_lt_of_ge (hmin t htS))

end OMA.R_mse_3534503_R2
