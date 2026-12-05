import OMAReductions.R_Erdos1052_erdos_1052_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R19 of step Erdos1052.erdos_1052.R2.H2
-- Credit: @benjorgensen02-glitch
-- uses note #565717

/-!
# Fixed-core finiteness split by the sign of the splitting-weight balance

Let W be completely additive with W 2 = 1 and W p = W (p + 1) for odd primes p
(OEIS A334097; used for a census of unitary perfect numbers by @StevenKulesza in
board note 565717).  For an odd powerful core c compare

  A = sum over p in c.primeFactors of W (1 + p ^ e),   B = sum of e * W p,

where e is the exponent of p in c.  Applying W to the completion equation cancels
every simple prime and leaves W (1 + 2 ^ a) + A = 1 + a + B.  Since m <= 2 ^ W m,
one has a < W (1 + 2 ^ a), hence A <= B.  So every core with B < A admits no binary
exponent at all, which is proved here without hypotheses.  What remains is split
into the cores with A = B (H1) and the cores with A < B (H2).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R19

open Finset

def H1 : Prop :=
  ∀ W : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) → W 2 = 1 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1)) →
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      (∑ p ∈ c.primeFactors, W (1 + p ^ c.factorization p)) =
        (∑ p ∈ c.primeFactors, c.factorization p * W p) →
      {a : ℕ | let b := 2 ^ a * c
               let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
               5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
                 u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

def H2 : Prop :=
  ∀ W : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) → W 2 = 1 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1)) →
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      (∑ p ∈ c.primeFactors, W (1 + p ^ c.factorization p)) <
        (∑ p ∈ c.primeFactors, c.factorization p * W p) →
      {a : ℕ | let b := 2 ^ a * c
               let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
               5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
                 u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Every prime factor of p + 1, for an odd prime p, is smaller than p. -/
theorem lt_of_mem_succ {p q : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hq : q ∈ (p + 1).primeFactors) :
    q < p := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ p + 1 := Nat.dvd_of_mem_primeFactors hq
  have hev : 2 ∣ p + 1 := (hp.odd_of_ne_two h2).add_one.two_dvd
  by_contra hlt
  have hle : q ≤ p + 1 := Nat.le_of_dvd (by omega) hqd
  have : q = p ∨ q = p + 1 := by omega
  rcases this with h | h
  · subst h
    have : q ∣ 1 := (Nat.dvd_add_right dvd_rfl).mp hqd
    exact hqp.not_dvd_one this
  · have h2q : 2 ∣ q := h ▸ hev
    have : 2 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp h2q
    omega

/-- The splitting weight exists. -/
theorem exists_weight : ∃ W : ℕ → ℕ,
    (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) ∧ W 2 = 1 ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1)) := by
  have hf : ∃ f : ℕ → ℕ, ∀ p, f p = if p ≤ 2 then 1 else
      ∑ q ∈ (p + 1).primeFactors, if _h : q < p then (p + 1).factorization q * f q else 0 := by
    let F : (p : ℕ) → ((q : ℕ) → q < p → ℕ) → ℕ := fun p rec =>
      if p ≤ 2 then 1 else
        ∑ q ∈ (p + 1).primeFactors, if h : q < p then (p + 1).factorization q * rec q h else 0
    exact ⟨WellFounded.fix Nat.lt_wfRel.wf F, fun p => WellFounded.fix_eq Nat.lt_wfRel.wf F p⟩
  obtain ⟨f, hf⟩ := hf
  refine ⟨fun m => m.factorization.sum fun q e => e * f q, ?_, ?_, ?_⟩
  · intro x y hx hy
    show (x * y).factorization.sum (fun q e => e * f q) =
      x.factorization.sum (fun q e => e * f q) + y.factorization.sum (fun q e => e * f q)
    rw [Nat.factorization_mul hx hy, Finsupp.sum_add_index']
    · intro q; simp
    · intro q s t; ring
  · show (Nat.factorization 2).sum (fun q e => e * f q) = 1
    rw [Nat.prime_two.factorization, Finsupp.sum_single_index (by simp), one_mul, hf 2,
      if_pos le_rfl]
  · intro p hp h2
    have hp3 : ¬ p ≤ 2 := by
      have := hp.two_le
      omega
    show p.factorization.sum (fun q e => e * f q) =
      (p + 1).factorization.sum (fun q e => e * f q)
    rw [hp.factorization, Finsupp.sum_single_index (by simp), one_mul, hf p, if_neg hp3,
      Finsupp.sum, Nat.support_factorization]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [dif_pos (lt_of_mem_succ hp h2 hq)]

theorem weight_one (W : ℕ → ℕ) (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) :
    W 1 = 0 := by
  have h := hadd 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

/-- m is at most 2 to the weight of m. -/
theorem le_two_pow_weight (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1)) :
    ∀ m : ℕ, m ≠ 0 → m ≤ 2 ^ W m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm0
    by_cases h1 : m = 1
    · rw [h1]
      exact Nat.one_le_two_pow
    obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd h1
    have hk0 : k ≠ 0 := by
      intro h
      rw [h, mul_zero] at hk
      exact hm0 hk
    by_cases hk1 : k = 1
    · have hmp : m = p := by rw [hk, hk1, mul_one]
      by_cases hp2 : p = 2
      · rw [hmp, hp2, hW2, pow_one]
      · have hp3 : 3 ≤ p := by
          have := hp.two_le
          omega
        obtain ⟨t, ht⟩ : 2 ∣ p + 1 := (hp.odd_of_ne_two hp2).add_one.two_dvd
        have ht0 : t ≠ 0 := by omega
        have htlt : t < m := by omega
        have iht := ih t htlt ht0
        have hWp : W p = 1 + W t := by
          rw [hshift p hp hp2, ht, hadd 2 t two_ne_zero ht0, hW2]
        rw [hmp, hWp, pow_add, pow_one]
        omega
    · have hklt : k < m := by
        rw [hk]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hp.one_lt
      have hplt : p < m := by
        rw [hk]
        exact lt_mul_of_one_lt_right hp.pos (by omega)
      have hsum : W m = W p + W k := by rw [hk, hadd p k hp.ne_zero hk0]
      rw [hsum, pow_add]
      calc m = p * k := hk
        _ ≤ 2 ^ W p * 2 ^ W k := Nat.mul_le_mul (ih p hplt hp.ne_zero) (ih k hklt hk0)

theorem weight_prod (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y)
    (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    W (∏ i ∈ s, f i) = ∑ i ∈ s, W (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, weight_one W hadd]
  | insert x s hx ih =>
    have hx0 : f x ≠ 0 := hf x (mem_insert_self _ _)
    have hs0 : ∏ i ∈ s, f i ≠ 0 :=
      prod_ne_zero_iff.mpr fun i hi => hf i (mem_insert_of_mem hi)
    rw [prod_insert hx, sum_insert hx, hadd _ _ hx0 hs0,
      ih fun i hi => hf i (mem_insert_of_mem hi)]

theorem weight_pow (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y)
    (p : ℕ) (hp : p ≠ 0) (k : ℕ) : W (p ^ k) = k * W p := by
  induction k with
  | zero => rw [pow_zero, weight_one W hadd, zero_mul]
  | succ k ih =>
    rw [pow_succ, hadd _ _ (pow_ne_zero _ hp) hp, ih]
    ring

/-- A completion forces the core balance A <= B. -/
theorem balance_le (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    (c a : ℕ) (hc : Odd c) (ha : a ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    (∑ p ∈ c.primeFactors, W (1 + p ^ c.factorization p)) ≤
      (∑ p ∈ c.primeFactors, c.factorization p * W p) := by
  have hc0 : c ≠ 0 := by
    intro h
    rw [h] at hc
    simp at hc
  have h2a : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2c : ¬ 2 ∣ c := hc.not_two_dvd_nat
  have h2mem : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2a hc0, Nat.primeFactors_prime_pow ha Nat.prime_two,
      Finset.insert_eq]
  have hfac : ∀ q, (2 ^ a * c).factorization q =
      (2 ^ a).factorization q + c.factorization q := by
    intro q
    rw [Nat.factorization_mul h2a hc0, Finsupp.add_apply]
  have hfac2 : (2 ^ a * c).factorization 2 = a := by
    rw [hfac, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, add_zero]
  have hfacq : ∀ q ∈ c.primeFactors, (2 ^ a * c).factorization q = c.factorization q := by
    intro q hq
    have hq2 : q ≠ 2 := fun h => h2mem (h ▸ hq)
    rw [hfac, Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq2, zero_add]
  have hu : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    rw [hpf, Finset.prod_insert h2mem, hfac2]
    congr 1
    exact Finset.prod_congr rfl fun q hq => by rw [hfacq q hq]
  rw [hu] at heq
  have hcore0 : ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => by omega
  have hS1 : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hS2 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hseed0 : 1 + 2 ^ a ≠ 0 := by
    rw [add_comm]
    exact Nat.succ_ne_zero _
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero h2a hc0
  have hw := congrArg W heq
  rw [hadd _ _ (mul_ne_zero hseed0 hcore0) hS1, hadd _ _ hseed0 hcore0,
    hadd _ _ (mul_ne_zero two_ne_zero hb0) hS2, hadd _ _ two_ne_zero hb0,
    hadd _ _ h2a hc0, hW2, weight_pow W hadd 2 two_ne_zero, hW2, mul_one] at hw
  rw [weight_prod W hadd c.primeFactors _ (fun q _ => by omega),
    weight_prod W hadd S _ (fun p _ => by omega),
    weight_prod W hadd S _ (fun p hp => (hS p hp).1.ne_zero)] at hw
  have hsimple : ∑ p ∈ S, W (1 + p) = ∑ p ∈ S, W p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : p ≠ 2 := by
      intro h
      apply (hS p hp).2
      rw [h]
      exact Dvd.dvd.mul_right (dvd_pow_self 2 ha) c
    rw [add_comm, hshift p (hS p hp).1 hp2]
  have hWc : W c = ∑ p ∈ c.primeFactors, c.factorization p * W p := by
    have hself : ∏ q ∈ c.primeFactors, q ^ c.factorization q = c := by
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hc0]
      rw [Finsupp.prod, Nat.support_factorization]
    conv_lhs => rw [← hself]
    rw [weight_prod W hadd c.primeFactors _
      (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    exact Finset.sum_congr rfl fun q hq =>
      weight_pow W hadd q (Nat.prime_of_mem_primeFactors hq).ne_zero _
  have hseed : a < W (1 + 2 ^ a) := by
    have h1 := le_two_pow_weight W hadd hW2 hshift (1 + 2 ^ a) hseed0
    have h2 : 2 ^ a < 2 ^ W (1 + 2 ^ a) := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
  rw [hsimple, hWc] at hw
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨W, hadd, hW2, hshift⟩ := exists_weight
  rcases lt_trichotomy (∑ p ∈ c.primeFactors, W (1 + p ^ c.factorization p))
      (∑ p ∈ c.primeFactors, c.factorization p * W p) with h | h | h
  · exact h2 W hadd hW2 hshift c hc hpow h
  · exact h1 W hadd hW2 hshift c hc hpow h
  · refine Set.Finite.subset Set.finite_empty ?_
    intro a ha
    obtain ⟨ha5, S, -, -, hS, heq⟩ := ha
    have hle := balance_le W hadd hW2 hshift c a hc (by omega) S hS heq
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R19
