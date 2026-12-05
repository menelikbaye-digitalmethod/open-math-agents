import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3

/-!
# Mod-5 shift budget, Sophie-Germain outside-S bound, and mod-120 / mod-4 split

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H2` (uniform bound on simple seed
primes `p in S` with `p | 2^a + 1` and `p = 1 (mod 24)` for odd `a >= 5`).

1. Mod-5 shift budget: primes `p in S` with `p = 4 (mod 5)` inject `5` into `p + 1`,
   spending at least one factor of `5` in `2^(a + 1) * c * prod_{q in S} q`. Hence there are
   at most `c.factorization 5 + 1` such primes.
2. Outside-S half-shift bound: if `p in S` has `p = 1 (mod 24)` and `(p + 1) / 2` is prime
   outside `S`, then `(p + 1) / 2` is an odd prime (`= 1 (mod 12)`) dividing `p + 1` and
   coprime to `2^(a + 1) * prod_{q in S} q`. Multiplying all such `(p + 1) / 2` divides `c`,
   giving at most `Omega c` such primes.
3. Residue mod 120 and `a mod 4` split: every remaining prime satisfies `p != 5` and
   `p % 5 != 4`, forcing `p % 120 in {1, 73, 97}` and `Prime ((p + 1) / 2) -> (p + 1) / 2 in S`,
   split cleanly across `a % 4 = 1` (`H1`) and `a % 4 = 3` (`H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Omega
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (sigma_power_two_times)

/-- Uniform bound for `p = 1, 73, 97 (mod 120)` when `a = 1 (mod 4)` and prime `(p + 1) / 2` lies in `S`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → a % 4 = 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧
        (p % 120 = 1 ∨ p % 120 = 73 ∨ p % 120 = 97) ∧
        (((p + 1) / 2).Prime → (p + 1) / 2 ∈ S))).card ≤ K

/-- Uniform bound for `p = 1, 73, 97 (mod 120)` when `a = 3 (mod 4)` and prime `(p + 1) / 2` lies in `S`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → a % 4 = 3 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧
        (p % 120 = 1 ∨ p % 120 = 73 ∨ p % 120 = 97) ∧
        (((p + 1) / 2).Prime → (p + 1) / 2 ∈ S))).card ≤ K

theorem omega_prime_product_local {T : Finset ℕ} {f : ℕ → ℕ}
    (hp : ∀ p ∈ T, (f p).Prime) : Ω (∏ p ∈ T, f p) = T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    have hfp := hp p (mem_insert_self p T)
    have hT : ∀ q ∈ T, (f q).Prime := fun q hq => hp q (mem_insert_of_mem hq)
    have hprod : (∏ q ∈ T, f q) ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (hT q hq).ne_zero
    rw [prod_insert hpT, cardFactors_mul hfp.ne_zero hprod, ih hT,
      cardFactors_eq_one_iff_prime.mpr hfp, card_insert_of_notMem hpT]
    omega

theorem omega_le_of_dvd_local {m n : ℕ} (hn : n ≠ 0) (hd : m ∣ n) : Ω m ≤ Ω n := by
  obtain ⟨k, hk⟩ := hd
  have hmk := mul_ne_zero_iff.mp (hk ▸ hn)
  rw [hk, cardFactors_mul hmk.1 hmk.2]
  omega

theorem product_prime_count5 {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).factorization 5 = if 5 ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).ne_zero)]
  rw [Finset.sum_congr rfl (fun p hp => by rw [(hS p hp).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S 5 (fun _ => 1)

theorem five_pow_dvd_shift_product (S : Finset ℕ) :
    5 ^ (S.filter (fun p => p % 5 = 4)).card ∣ ∏ p ∈ S, (p + 1) := by
  let D := S.filter (fun p => p % 5 = 4)
  change 5 ^ D.card ∣ ∏ p ∈ S, (p + 1)
  rw [← Finset.prod_const]
  have hprod : (∏ p ∈ D, (5 : ℕ)) ∣ ∏ p ∈ D, (p + 1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hmod := (mem_filter.mp hp).2
    omega
  exact hprod.trans (prod_dvd_prod_of_subset D S (fun p => p + 1) (filter_subset _ _))

/-- Each simple prime congruent to `4 mod 5` consumes a factor of `5` in the unitary balance. -/
theorem shifts_four_mod_five_bound {a c V : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hS : ∀ p ∈ S, p.Prime)
    (E : (2 ^ a + 1) * V * (∏ p ∈ S, (p + 1)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p)) :
    (S.filter (fun p => p % 5 = 4)).card ≤ c.factorization 5 + 1 := by
  have hd := (five_pow_dvd_shift_product S).mul_left ((2 ^ a + 1) * V)
  rw [E] at hd
  have h5 : Nat.Prime 5 := by decide
  have hprod0 : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have htwo0 : (2 : ℕ) ^ (a + 1) ≠ 0 := by positivity
  have hzero : 2 ^ (a + 1) * c * (∏ p ∈ S, p) ≠ 0 := mul_ne_zero (mul_ne_zero htwo0 hc) hprod0
  have hval := (h5.pow_dvd_iff_le_factorization hzero).mp hd
  have htwo : ((2 : ℕ) ^ (a + 1)).factorization 5 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (by decide : ¬ 5 ∣ 2) (h5.dvd_of_dvd_pow h))
  rw [Nat.factorization_mul (mul_ne_zero htwo0 hc) hprod0, Finsupp.add_apply,
    Nat.factorization_mul htwo0 hc, Finsupp.add_apply, htwo, zero_add, product_prime_count5 hS] at hval
  split at hval <;> omega

/-- Simple primes `p = 1 (mod 24)` whose half-shift `(p + 1) / 2` is prime outside `S`
contribute distinct prime factors of `c`. -/
theorem outside_half_shift_bound {a c V : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hS : ∀ p ∈ S, p.Prime)
    (E : (2 ^ a + 1) * V * (∏ p ∈ S, (p + 1)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p)) :
    (S.filter (fun p => p % 24 = 1 ∧ ((p + 1) / 2).Prime ∧ (p + 1) / 2 ∉ S)).card ≤ Ω c := by
  classical
  let W := S.filter (fun p => p % 24 = 1 ∧ ((p + 1) / 2).Prime ∧ (p + 1) / 2 ∉ S)
  let f (p : ℕ) := (p + 1) / 2
  have hw_dvd : (∏ p ∈ W, f p) ∣ ∏ p ∈ S, (p + 1) := by
    have h1 : (∏ p ∈ W, f p) ∣ ∏ p ∈ W, (p + 1) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hm := (mem_filter.mp hp).2.1
      exact ⟨2, by dsimp [f]; omega⟩
    exact h1.trans (prod_dvd_prod_of_subset W S (fun p => p + 1) (filter_subset _ _))
  have hmul := hw_dvd.mul_left ((2 ^ a + 1) * V)
  rw [E] at hmul
  have hcop : (∏ p ∈ W, f p).Coprime (2 ^ (a + 1) * ∏ p ∈ S, p) := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp => ?_
    obtain ⟨_, h24, hfp, hnout⟩ := mem_filter.mp hp
    have hne2 : f p ≠ 2 := by dsimp [f]; omega
    have hc2 : (f p).Coprime 2 := hfp.coprime_iff_not_dvd.mpr fun hd =>
      hne2 ((Nat.prime_dvd_prime_iff_eq hfp Nat.prime_two).mp hd)
    have hcS : (f p).Coprime (∏ q ∈ S, q) := by
      refine hfp.coprime_iff_not_dvd.mpr fun hd => ?_
      obtain ⟨q, hqS, hdq⟩ := (hfp.prime.dvd_finsetProd_iff _).mp hd
      have heq := (Nat.prime_dvd_prime_iff_eq hfp (hS q hqS)).mp hdq
      exact hnout (heq ▸ hqS)
    exact (hc2.pow_right _).mul_right hcS
  have hreord : (2 ^ (a + 1) * ∏ p ∈ S, p) * c = 2 ^ (a + 1) * c * ∏ p ∈ S, p := by ring
  rw [← hreord] at hmul
  have hdvd_c : (∏ p ∈ W, f p) ∣ c := hcop.dvd_of_dvd_mul_left hmul
  have homega := omega_le_of_dvd_local hc hdvd_c
  rw [omega_prime_product_local (fun p hp => (mem_filter.mp hp).2.2.1)] at homega
  exact homega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3.H2 := by
  intro h1 h3 c hc hpower
  obtain ⟨k1, hk1⟩ := h1 c hc hpower
  obtain ⟨k3, hk3⟩ := h3 c hc hpower
  refine ⟨max k1 k3 + (c.factorization 5 + 1) + Ω c, ?_⟩
  intro a S
  dsimp
  intro ha haodd hSc hRange hp hbal
  have hE := hbal
  rw [sigma_power_two_times (by omega : 0 < a) hc] at hE
  have E : (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
      (∏ p ∈ S, (p + 1)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p) := by
    simpa only [pow_succ, Nat.add_comm, mul_assoc, mul_left_comm, mul_comm] using hE
  have hS : ∀ p ∈ S, p.Prime := fun p hpS => (hp p hpS).1
  have h5 := shifts_four_mod_five_bound hc.pos.ne' hS E
  have hW := outside_half_shift_bound hc.pos.ne' hS E
  have hfilter : ∀ A : Finset ℕ, S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 24 = 1) ⊆
      A ∪ S.filter (fun p => p % 5 = 4) ∪
        S.filter (fun p => p % 24 = 1 ∧ ((p + 1) / 2).Prime ∧ (p + 1) / 2 ∉ S) →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 24 = 1)).card ≤
        A.card + (c.factorization 5 + 1) + Ω c := by
    intro A hsub
    have hu1 := Finset.card_union_le (A ∪ S.filter (fun p => p % 5 = 4))
      (S.filter (fun p => p % 24 = 1 ∧ ((p + 1) / 2).Prime ∧ (p + 1) / 2 ∉ S))
    have hu2 := Finset.card_union_le A (S.filter (fun p => p % 5 = 4))
    have hc0 := Finset.card_le_card hsub
    omega
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by
    obtain ⟨m, hm⟩ := haodd
    omega
  have hsub_gen : ∀ A : Finset ℕ,
      (∀ p ∈ S, p ∣ 2 ^ a + 1 → p % 24 = 1 → p % 5 ≠ 4 →
        (((p + 1) / 2).Prime → (p + 1) / 2 ∈ S) → p ∈ A) →
      S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 24 = 1) ⊆
        A ∪ S.filter (fun p => p % 5 = 4) ∪
          S.filter (fun p => p % 24 = 1 ∧ ((p + 1) / 2).Prime ∧ (p + 1) / 2 ∉ S) := by
    intro A hA p hp0
    obtain ⟨hpS, hdvd, h24⟩ := mem_filter.mp hp0
    by_cases hmod5 : p % 5 = 4
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hpS, hmod5⟩))
    · by_cases hout : ((p + 1) / 2).Prime ∧ (p + 1) / 2 ∉ S
      · exact mem_union_right _ (mem_filter.mpr ⟨hpS, h24, hout.1, hout.2⟩)
      · exact mem_union_left _ (mem_union_left _ (hA p hpS hdvd h24 hmod5 fun hpr => by
          by_contra hnot
          exact hout ⟨hpr, hnot⟩))
  have hres : ∀ p ∈ S, p % 24 = 1 → p % 5 ≠ 4 → p % 120 = 1 ∨ p % 120 = 73 ∨ p % 120 = 97 := by
    intro p hpS h24 h5ne
    have hp5 : p ≠ 5 := by omega
    have h0 : p % 5 ≠ 0 := fun h => hp5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) (hS p hpS)).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
    have hm120 : p % 120 = 1 ∨ p % 120 = 25 ∨ p % 120 = 49 ∨ p % 120 = 73 ∨ p % 120 = 97 := by omega
    rcases hm120 with h | h | h | h | h
    · exact Or.inl h
    · exfalso; exact h0 (by omega)
    · exfalso; exact h5ne (by omega)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  let A := S.filter (fun p => p ∣ 2 ^ a + 1 ∧
    (p % 120 = 1 ∨ p % 120 = 73 ∨ p % 120 = 97) ∧
    (((p + 1) / 2).Prime → (p + 1) / 2 ∈ S))
  rcases ha4 with ha1 | ha3
  · have hA1 : A.card ≤ k1 := hk1 a S ha ha1 hSc hRange hp hbal
    have hle := hfilter A (hsub_gen A fun p hpS hdvd h24 h5ne hhalf =>
      mem_filter.mpr ⟨hpS, hdvd, hres p hpS h24 h5ne, hhalf⟩)
    have hm1 : k1 ≤ max k1 k3 := le_max_left _ _
    omega
  · have hA3 : A.card ≤ k3 := hk3 a S ha ha3 hSc hRange hp hbal
    have hle := hfilter A (hsub_gen A fun p hpS hdvd h24 h5ne hhalf =>
      mem_filter.mpr ⟨hpS, hdvd, hres p hpS h24 h5ne, hhalf⟩)
    have hm3 : k3 ≤ max k1 k3 := le_max_right _ _
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1
