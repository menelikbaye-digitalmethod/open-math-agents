import OMAReductions.R_oeis_a066919_R1
-- Step oeis-a066919.R1.H2: hypothesis H2 of reduction oeis-a066919.R1
-- Credit: @ehsanmok

namespace OMA.A066919H2

open ArithmeticFunction

theorem geom_odd {p : ℕ} (hp : Odd p) (e : ℕ) :
    Odd (∑ k ∈ Finset.range (e + 1), p ^ k) ↔ Even e := by
  rw [Finset.odd_sum_iff_odd_card_odd]
  have : (Finset.range (e + 1)).filter (fun k => Odd (p ^ k)) = Finset.range (e + 1) := by
    apply Finset.filter_true_of_mem
    intro k _
    exact hp.pow
  rw [this, Finset.card_range, Nat.odd_add_one, Nat.not_odd_iff_even]

theorem prod_odd {s : Finset ℕ} (f : ℕ → ℕ) :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.odd_mul, ih, Finset.forall_mem_insert]

theorem sq_iff {n : ℕ} (hn : n ≠ 0) :
    IsSquare n ↔ ∀ p, Even (n.factorization p) := by
  constructor
  · rintro ⟨r, rfl⟩ p
    have hr : r ≠ 0 := by rintro rfl; simp at hn
    rw [Nat.factorization_mul hr hr]
    simp
  · intro h
    refine ⟨n.factorization.prod (fun p e => p ^ (e / 2)), ?_⟩
    rw [← Finsupp.prod_mul]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    apply Finsupp.prod_congr
    intro p _
    rw [← pow_add]
    congr 1
    obtain ⟨k, hk⟩ := h p
    omega

theorem H2' : ∀ n : ℕ, Odd n → (Odd (∑ d ∈ n.divisors, d) ↔ IsSquare n) := by
  intro n hn
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  rw [← sigma_one_apply, isMultiplicative_sigma.multiplicative_factorization _ hn0,
    sq_iff hn0, Finsupp.prod, prod_odd]
  constructor
  · intro h p
    by_cases hp : p ∈ n.factorization.support
    · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpo : Odd p := Odd.of_dvd_nat hn (Nat.dvd_of_mem_primeFactors hp)
      have := h p hp
      rwa [sigma_one_apply_prime_pow hpp, geom_odd hpo] at this
    · rw [Finsupp.notMem_support_iff.mp hp]; exact ⟨0, rfl⟩
  · intro h p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpo : Odd p := Odd.of_dvd_nat hn (Nat.dvd_of_mem_primeFactors hp)
    rw [sigma_one_apply_prime_pow hpp, geom_odd hpo]
    exact h p

end OMA.A066919H2

theorem OMA.solution : OMA.R_oeis_a066919_R1.H2 := by
  intro n hn
  exact OMA.A066919H2.H2' n hn
