import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R4.H2.R3.H1

We construct the completely additive Pratt-tree weight function `W : ℕ → ℕ → ℕ`:
1. On primes `p`, `wp r p` is defined by well-founded recursion on `p`, using the fact that for
   every odd prime `p ≥ 3`, every prime factor `q` of `1 + p` satisfies `q < p` (since `1 + p` is
   even, so `q = 2 < p` or `2 * q ≤ 1 + p`).
2. For general `n`, `W r n := n.factorization.sum (fun q e => e * wp r q)` extends `wp r`
   additively across positive integer products, satisfies `W r 1 = 0`, `W r 2 = [r = 2]`, and
   `W r p = [p = r] + W r (1 + p)` for odd primes `p`, with `n ≤ 2 ^ W 2 n` by strong induction.
-/

namespace OMA.P_Erdos1052_R2_H2_R4_H2_R3_H1

open scoped BigOperators

private lemma primeFactor_add_one_lt {p q : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hq : q ∈ (1 + p).primeFactors) : q < p := by
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ 1 + p := Nat.dvd_of_mem_primeFactors hq
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  by_cases hq2 : q = 2
  · omega
  · have hp_odd : Odd p := hp.odd_of_ne_two h2
    have h2d : 2 ∣ 1 + p := by
      obtain ⟨k, hk⟩ := hp_odd
      exact ⟨k + 1, by omega⟩
    have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hqP).mpr (Ne.symm hq2)
    have h2q : 2 * q ≤ 1 + p := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2d hqd)
    have := hqP.two_le
    omega

private noncomputable def wp (r : ℕ) : ℕ → ℕ :=
  WellFounded.fix wellFounded_lt fun p rec =>
    if h2 : p = 2 then (if r = 2 then 1 else 0)
    else if hp : p.Prime then
      (if p = r then 1 else 0) +
        ∑ q ∈ (1 + p).primeFactors.attach,
          ((1 + p).factorization q.1) * rec q.1 (primeFactor_add_one_lt hp h2 q.2)
    else 0

private noncomputable def W (r n : ℕ) : ℕ :=
  n.factorization.sum (fun q e => e * wp r q)

private lemma W_one (r : ℕ) : W r 1 = 0 := by
  simp [W]

private lemma W_mul (r a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    W r (a * b) = W r a + W r b := by
  unfold W
  rw [Nat.factorization_mul ha.ne' hb.ne',
    Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]

private lemma W_prime (r p : ℕ) (hp : p.Prime) : W r p = wp r p := by
  unfold W
  rw [hp.factorization, Finsupp.sum_single_index (zero_mul _), one_mul]

private lemma W_eq_sum_primeFactors (r n : ℕ) :
    W r n = ∑ q ∈ n.primeFactors, (n.factorization q) * wp r q := by
  unfold W
  rw [Finsupp.sum, Nat.support_factorization]

private lemma W_two (r : ℕ) : W r 2 = if r = 2 then 1 else 0 := by
  rw [W_prime r 2 Nat.prime_two]
  unfold wp
  rw [WellFounded.fix_eq]
  simp

private lemma W_odd_prime (r p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    W r p = (if p = r then 1 else 0) + W r (1 + p) := by
  have h2 : p ≠ 2 := by omega
  rw [W_prime r p hp]
  conv_lhs =>
    unfold wp
    rw [WellFounded.fix_eq]
  rw [dif_neg h2, dif_pos hp]
  congr 1
  rw [W_eq_sum_primeFactors]
  exact Finset.sum_attach (1 + p).primeFactors (fun q => ((1 + p).factorization q) * wp r q)

private lemma expansion_dominates (f : ℕ →* ℕ) (h2 : f 2 = 2)
    (hs : ∀ q : ℕ, q.Prime → 3 ≤ q → f q = f (1 + q)) (n : ℕ) : n ≤ f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 2
    · interval_cases n <;> simp [h2]
    by_cases hp : n.Prime
    · obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
      have he : 1 + n = 2 * (t + 1) := by omega
      rw [hs n hp (by omega), he, map_mul, h2]
      have := ih (t + 1) (by omega)
      omega
    · obtain ⟨d, hd, hd2, hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
      have he := Nat.mul_div_cancel' hd
      have hq := Nat.div_lt_self (show 0 < n by omega) (show 1 < d by omega)
      calc
        n = d * (n / d) := he.symm
        _ ≤ f d * f (n / d) := Nat.mul_le_mul (ih _ hdn) (ih _ hq)
        _ = f n := by rw [← map_mul, he]

private lemma dom_W_two (n : ℕ) : n ≤ 2 ^ W 2 n := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨f, hf⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3.weight_map (W 2) (W_one 2) (W_mul 2)
  have hf2 : f 2 = 2 := by
    rw [hf 2, if_neg (by decide), W_two 2]
    norm_num
  have hfs : ∀ q : ℕ, q.Prime → 3 ≤ q → f q = f (1 + q) := by
    intro q hq hq3
    rw [hf q, if_neg hq.ne_zero, hf (1 + q), if_neg (by omega),
      W_odd_prime 2 q hq hq3, if_neg (by omega : q ≠ 2), zero_add]
  have hle := expansion_dominates f hf2 hfs n
  rwa [hf n, if_neg hn] at hle

theorem main_h1 : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3.H1 :=
  ⟨W, W_one, W_mul, W_two, W_odd_prime, dom_W_two⟩

end OMA.P_Erdos1052_R2_H2_R4_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3.H1 :=
  OMA.P_Erdos1052_R2_H2_R4_H2_R3_H1.main_h1
