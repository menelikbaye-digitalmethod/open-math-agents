import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1

-- Reduction Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H2.R1 of step Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H2
-- Credit: @Jane-zhou-code

namespace OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R1

open Finset
open scoped ArithmeticFunction.sigma

/- The parity-of-divisor-sum and lower-bound arguments below follow the parent reduction. -/
private theorem geometric_odd {p : ℕ} (hp : Odd p) (e : ℕ) :
    Odd (∑ k ∈ range (e+1), p^k) ↔ Even e := by
  rw [odd_sum_iff_odd_card_odd]
  simpa [hp.pow] using (Nat.odd_add_one : Odd (e + 1) ↔ ¬ Odd e) |>.trans Nat.not_odd_iff_even

private theorem exponents_even {n : ℕ} (hn : n ≠ 0) (hs : Odd (σ 1 n)) :
    ∀ p ∈ n.primeFactors, p ≠ 2 → Even (n.factorization p) := by
  intro p hp htwo
  have prime := Nat.prime_of_mem_primeFactors hp
  have odd := prime.odd_of_ne_two htwo
  have hprod : Odd (∏ q ∈ n.primeFactors, ∑ j ∈ range (n.factorization q + 1), q^j) := by
    rwa [← Nat.sum_divisors hn, ← ArithmeticFunction.sigma_one_apply]
  have dvd : (∑ j ∈ range (n.factorization p + 1), p^j) ∣
      ∏ q ∈ n.primeFactors, ∑ j ∈ range (n.factorization q + 1), q^j :=
    dvd_prod_of_mem _ hp
  obtain ⟨t, ht⟩ := dvd
  rw [ht] at hprod
  exact (geometric_odd odd _).mp (Nat.odd_mul.mp hprod).1

private theorem step_ge (n : ℕ) (hn : 1 < n) : n ≤ σ 1 n - 1 := by
  have members : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with h | h
    · rw [h]
      exact Nat.one_mem_divisors.mpr (by omega)
    · rw [h]
      exact Nat.mem_divisors_self n (by omega)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => d) members (by intros; omega)
  rw [sum_pair (by omega : (1 : ℕ) ≠ n), ← ArithmeticFunction.sigma_one_apply] at hsum
  omega




private theorem square_of_even_exponents {n : ℕ} (hn : n ≠ 0)
    (he : ∀ p : ℕ, p.Prime → Even (n.factorization p)) : IsSquare n := by
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_add]
      obtain ⟨k,hk⟩ := he p (Nat.prime_of_mem_primeFactors hp)
      exact congrArg (fun e : ℕ => p^e) (by omega)

private theorem square_shape {n : ℕ} (hn : n ≠ 0) (h : Odd (σ 1 n)) :
    IsSquare n ∨ IsSquare (2*n) := by
  have he {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : Even (n.factorization p) := by
    by_cases hd : p ∣ n
    · exact exponents_even hn h p (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩) h2
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  by_cases h2 : Even (n.factorization 2)
  · left
    apply square_of_even_exponents hn
    intro p hp
    by_cases eq : p = 2
    · simpa [eq] using h2
    · exact he hp eq
  · right
    apply square_of_even_exponents (Nat.mul_ne_zero (by decide) hn)
    intro p hp
    rw [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn, Finsupp.add_apply,
      Nat.prime_two.factorization]
    by_cases eq : p = 2
    · subst p
      simp only [Finsupp.single_eq_same]
      have odd := Nat.not_even_iff_odd.mp h2
      obtain ⟨k,hk⟩ := odd
      exact ⟨k+1, by omega⟩
    · simpa [Finsupp.single_apply, eq, Ne.symm eq] using he hp eq

private theorem geom_two (e : ℕ) :
    (∑ i ∈ range (e+1), (2:ℕ)^i) + 1 = 2^(e+1) := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [sum_range_succ, pow_succ (2:ℕ) (e+1)]
    omega

private theorem modulus_divides_sum {n c k : ℕ} (hn : n ≠ 0) (ev : Even n)
    (poweq : Nat.ModEq c (2^k) 1) (index : k ∣ n.factorization 2 + 1) :
    c ∣ σ 1 n := by
  have mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp ev, hn⟩
  have contains : (∑ i ∈ range (n.factorization 2+1), (2:ℕ)^i) ∣ σ 1 n := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hn]
    exact dvd_prod_of_mem _ mem
  refine dvd_trans ?_ contains
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_right_cancel' 1
  rw [geom_two, zero_add]
  obtain ⟨t, ht⟩ := index
  rw [ht, pow_mul]
  simpa only [one_pow] using poweq.pow t

private theorem forbids {m k r : ℕ} (hk : 0 < k) (hm : m % k = r)
    (test : ∀ z : Fin k, (z.val*z.val)%k ≠ r ∧ (z.val*z.val)%k ≠ (2*r)%k)
    (shape : IsSquare m ∨ IsSquare (2*m)) : False := by
  rcases shape with ⟨t, ht⟩ | ⟨t, ht⟩
  · apply (test ⟨t%k, Nat.mod_lt _ hk⟩).1
    change ((t%k)*(t%k))%k = r
    rw [← Nat.mul_mod, ← ht, hm]
  · apply (test ⟨t%k, Nat.mod_lt _ hk⟩).2
    change ((t%k)*(t%k))%k = (2*r)%k
    rw [← Nat.mul_mod, ← ht]
    simpa only [Nat.ModEq] using (show Nat.ModEq k m r from by
      change m % k = r % k
      rw [← hm, Nat.mod_mod]).mul_left 2

theorem residue_obstruction {n : ℕ} (hn : 1 < n)
    (shape : IsSquare ((σ 1 n - 1)) ∨ IsSquare (2*(σ 1 n - 1))) :
    ¬ 7 ∣ σ 1 n ∧ ¬ 15 ∣ σ 1 n := by
  have grows := step_ge n hn
  constructor
  · intro hd
    have hm : (σ 1 n - 1) % 7 = 6 := by omega
    exact forbids (by decide : 0 < 7) hm (by decide +kernel) shape
  · intro hd
    have hm : (σ 1 n - 1) % 15 = 14 := by omega
    exact forbids (by decide : 0 < 15) hm (by decide +kernel) shape

/-- Each discarded exponent class reaches an odd integer on the first or second step. -/
theorem two_jump_escape {n : ℕ} (hn : 1 < n) (ev : Even n)
    (bad : 3 ∣ n.factorization 2 + 1 ∨ 4 ∣ n.factorization 2 + 1) :
    Odd ((σ 1 n - 1)) ∨ Odd ((σ 1 (σ 1 n - 1) - 1)) := by
  by_contra missing
  have noSecond : ¬ Odd ((σ 1 (σ 1 n - 1) - 1)) := fun h => missing (Or.inr h)
  have grows : n ≤ (σ 1 n - 1) := step_ge n hn
  have grows2 := step_ge ((σ 1 n - 1)) (by omega)
  have oddSum : Odd (σ 1 ((σ 1 n - 1))) := by
    have h := Nat.not_odd_iff_even.mp noSecond
    change Even (σ 1 ((σ 1 n - 1)) - 1) at h
    obtain ⟨v,hv⟩ := h
    exact ⟨v, by omega⟩
  have obs := residue_obstruction hn (square_shape (by omega) oddSum)
  rcases bad with h | h
  · exact obs.1 (modulus_divides_sum (by omega) ev (by decide : Nat.ModEq 7 (2^3) 1) h)
  · exact obs.2 (modulus_divides_sum (by omega) ev (by decide : Nat.ModEq 15 (2^4) 1) h)

/-- Only actual odd exit values from a large even predecessor are needed. -/
def H1 : Prop := ∀ m : ℕ, 300 < m → Even m → Odd ((σ 1 m - 1)) →
    ∃ i : ℕ, ((fun m : ℕ => ArithmeticFunction.sigma 1 m - 1)^[i] ((σ 1 m - 1))).Prime

/-- Exclude infinite walks confined to the surviving two-adic exponent classes. -/
def H2 : Prop := ¬ ∃ f : ℕ → ℕ, ∀ i, 300 < f i ∧ Even (f i) ∧
    (IsSquare (f i) ∨ IsSquare (2*f i)) ∧
    (¬ 3 ∣ (f i).factorization 2 + 1) ∧ (¬ 4 ∣ (f i).factorization 2 + 1) ∧
    (¬ 7 ∣ σ 1 (f i)) ∧ (¬ 15 ∣ σ 1 (f i)) ∧ f (i+1) = (σ 1 (f i) - 1)

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1.H2 := by
  intro exits confined n hn ev _
  change ∃ i : ℕ, ((fun m : ℕ => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime
  by_contra noPrime
  let f : ℕ → ℕ := fun i => (fun m : ℕ => ArithmeticFunction.sigma 1 m - 1)^[i] n
  have step (i : ℕ) : f (i+1) = (σ 1 (f i) - 1) := Function.iterate_succ_apply' _ _ _
  have large (i : ℕ) : 300 < f i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step]; exact lt_of_lt_of_le ih (step_ge _ (by omega))
  have evenAt (i : ℕ) : Even (f i) := by
    induction i with
    | zero => exact ev
    | succ i ih =>
      apply Nat.not_odd_iff_even.mp
      intro odd
      obtain ⟨j,hj⟩ := exits (f i) (large i) ih (by rwa [← step i])
      apply noPrime
      refine ⟨j + (i+1), ?_⟩
      rw [Function.iterate_add_apply]
      change ((fun m : ℕ => ArithmeticFunction.sigma 1 m - 1)^[j] (f (i+1))).Prime
      rwa [step]
  have shapes (i : ℕ) : IsSquare (f i) ∨ IsSquare (2*f i) := by
    have evNext := evenAt (i+1)
    rw [step] at evNext
    obtain ⟨v,hv⟩ := evNext
    change σ 1 (f i) - 1 = _ at hv
    have hlarge := large i
    have grows := step_ge (f i) (by omega)
    exact square_shape (by have := large i; omega) ⟨v, by omega⟩
  apply confined
  refine ⟨f, fun i => ?_⟩
  have hi : 1 < f i := by have := large i; omega
  have sh := shapes (i+1)
  rw [step] at sh
  have obs := residue_obstruction hi sh
  have nz : f i ≠ 0 := by omega
  exact ⟨large i, evenAt i, shapes i,
    fun h => obs.1 (modulus_divides_sum nz (evenAt i) (by decide : Nat.ModEq 7 (2^3) 1) h),
    fun h => obs.2 (modulus_divides_sum nz (evenAt i) (by decide : Nat.ModEq 15 (2^4) 1) h),
    obs.1, obs.2, step i⟩

end OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R1
