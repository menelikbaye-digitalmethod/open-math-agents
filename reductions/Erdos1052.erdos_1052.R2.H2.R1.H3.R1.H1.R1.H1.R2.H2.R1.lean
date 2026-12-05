import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R2

-- Credit: @AmfixXx (Granica)
-- Compress exact doubling strings into single rational factors.
-- H1 is the structural width-versus-length problem, only for long strings.
-- H2 is the bounded-factor arithmetic gap, independent of prime closure.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R2_H2_R1

open Finset

-- The valuation argument uses the standard factorization-product calculation
-- used in the merged Erdos1052.R1.H2.R3.H2.R1.H2 proof.
private theorem card_bound {a d k : ℕ} {T : Finset ℕ}
    (ha : 0 < a) (hd : 0 < d) (ho : Odd d)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (eqn : (2^a+1) * (∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p)) :
    T.card ≤ a+1-k := by
  have hseed : (2^a+1).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, a = t+1 := ⟨a-1, by omega⟩
    rw [pow_succ]
    omega
  have hdf : d.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat
  have hN : (∏ p ∈ T, (1+p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by omega
  have hD : (∏ p ∈ T, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  have hDf : (∏ p ∈ T, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod_apply (fun p hp => (hT p hp).1.ne_zero)]
    exact Finset.sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd
      ((hT p hp).1.odd_of_ne_two (hT p hp).2).not_two_dvd_nat
  have hf := congrArg (fun z : ℕ => z.factorization 2) eqn
  rw [Nat.factorization_mul (by positivity) hN, Finsupp.add_apply,
    hseed, Nat.factorization_prod_apply (fun p hp => by omega),
    Nat.factorization_mul (by positivity) hD, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hd.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same, hdf, hDf] at hf
  have hsum : T.card ≤ ∑ p ∈ T, (1+p).factorization 2 := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨t, ht⟩ := (hT p hp).1.odd_of_ne_two (hT p hp).2
    exact Nat.prime_two.factorization_pos_of_dvd (by positivity) ⟨t+1, by omega⟩
  omega

private theorem chain_card {T : Finset ℕ} {x n : ℕ} (hx : 1 < x)
    (seq : ∀ i ≤ n, 2^i*(x-1)+1 ∈ T) : n+1 ≤ T.card := by
  let f : ℕ → ℕ := fun i => 2^i*(x-1)+1
  have hsub : (Finset.range (n+1)).image f ⊆ T := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact seq i (by have := Finset.mem_range.mp hi; omega)
  have hinj : Function.Injective f := by
    apply StrictMono.injective
    intro i j hij
    dsimp [f]
    exact Nat.add_lt_add_right
      (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hij)
        (by omega : 0 < x-1)) 1
  have h := Finset.card_le_card hsub
  have hI : Set.InjOn f (↑(Finset.range (n+1)) : Set ℕ) :=
    fun _ _ _ _ he => hinj he
  rw [Finset.card_image_of_injOn hI, Finset.card_range] at h
  exact h

-- A long string can be handled if its entire abundance admits a bounded
-- number of compressed factors. This only asks for such a representation
-- when n is already large; it does not demand bounded width for all T.
def H1 : Prop :=
  ∀ d k : ℕ, (Odd d ∧ 1 < d ∧ d < 2^k ∧ 2^k < 2*d ∧ d.primeFactors.card = 1 ∧
    ¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2^k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q+1))) →
  ∃ B M : ℕ, ∀ (a : ℕ) (T : Finset ℕ),
    (max 5 k ≤ a ∧ (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
      (2^a+1) * (∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p)) →
    ∀ x n : ℕ, 1 < x → x % 5 = 1 → n < x-1 →
      (∀ i ≤ n, 2^i*(x-1)+1 ∈ T ∧ (2^i*(x-1)+1)%3 = 1) → B < n →
      ∃ (m : ℕ) (u l : Fin m → ℕ), m ≤ M ∧ (∀ i, 3 ≤ u i ∧ l i < u i - 1) ∧
        (2^a+1) * (∏ i : Fin m, (u i+1)*2^(l i)) =
          2^(a+1-k)*d * (∏ i : Fin m, 2^(l i)*(u i-1)+1)

-- Boundedly many rational atoms (u+1)/(u-1+2^(-l)) have a positive
-- one-sided gap below a fixed target. The constraint l<u-1 makes each
-- bounded starting interval finite. No primality assumption is needed.
def H2 : Prop :=
  ∀ d k M : ℕ, 1 < d → d < 2^k → 2^k < 2*d →
    ∃ A : ℕ, ∀ (a m : ℕ) (u l : Fin m → ℕ), k ≤ a → m ≤ M →
      (∀ i, 3 ≤ u i ∧ l i < u i - 1) →
      (2^a+1) * (∏ i : Fin m, (u i+1)*2^(l i)) =
        2^(a+1-k)*d * (∏ i : Fin m, 2^(l i)*(u i-1)+1) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R2.H2 := by
  intro width gap d k core
  obtain ⟨B, M, hw⟩ := width d k core
  obtain ⟨A, hA⟩ := gap d k M core.2.1 core.2.2.1 core.2.2.2.1
  refine ⟨max B A, ?_⟩
  intro a T sol x n hx hx5 hn seq
  by_cases hb : n ≤ B
  · exact hb.trans (le_max_left B A)
  · obtain ⟨m, u, l, hm, hul, eqn⟩ := hw a T sol x n hx hx5 hn seq (by omega)
    have ha := hA a m u l ((le_max_right 5 k).trans sol.1) hm hul eqn
    have hcard := card_bound (by have := sol.1; omega : 0 < a)
      (by have := core.2.1; omega : 0 < d) core.1
      (fun p hp => ⟨(sol.2.1 p hp).1, (sol.2.1 p hp).2.1⟩) sol.2.2
    have hchain := chain_card hx (fun i hi => (seq i hi).1)
    exact (show n ≤ a by omega).trans (ha.trans (le_max_right B A))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R2_H2_R1
