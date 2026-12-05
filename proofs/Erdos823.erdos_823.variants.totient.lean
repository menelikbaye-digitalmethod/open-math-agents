import FormalConjectures.ErdosProblems.«823»

/-! For each `K` we find `P` with `α (K+1)/(K+2) ≤ P/φ(P) ≤ α`, and then, by Dirichlet, a prime
`q = φ(P) P t + 1` with `t` coprime to `P`. With `n = (P t)²`, `m = t q` both totients equal
`P t φ(P) φ(t)`, because `φ(a²) = a φ(a)`, and `n/m = (P/φ(P)) (1 - 1/q)`. No radical or extra
squarefree factor is needed. `P` exists: otherwise adjoining primes `p ≥ K+2` one at a time
would keep `P/φ(P) ≤ α` forever, while `∑ 1/p ≤ P/φ(P)`, contradicting divergence of `∑ 1/p`.

Reused from the incumbent proof: approximating `α` by `P/φ(P)` with `P` a product of large
primes added greedily in increasing order, with step factor `p/(p-1)` close to 1; comparing with
the divergent sum of prime reciprocals (`not_summable_one_div_on_primes`) to get unboundedness;
a large Dirichlet prime `q ≡ 1 (mod φ(P))` with `q - 1 = φ(P) t`, so that the ratio is
`(P/φ(P)) (1 - 1/q)`, with numerator and denominator multiplied by a common cofactor to
equalise totients; `modEq_iff_dvd'` to extract `t`; and choosing one pair per index to get the
sequences. The incumbent credits no author by name. -/

open Finset Nat Filter

theorem OMA.solution : type_of% @Erdos823.erdos_823.variants.totient := by
  intro α hα
  have H (K : ℕ) : ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ n.totient = m.totient ∧ α * (K / (K + 2)) ≤ (n : ℝ) / m ∧ (n : ℝ) / m ≤ α := by
    obtain ⟨P, h0, hl, hu⟩ : ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ α * P.totient ∧ α * P.totient * (K + 1) ≤ P * (K + 2) := by
      by_contra! h
      refine not_summable_one_div_on_primes ((summable_nat_add_iff (K + 2)).1 (summable_of_sum_range_le (c := α) (fun n => Set.indicator_nonneg (by intros; positivity) _) fun n => ?_))
      obtain ⟨P, h0, -, hl, hu⟩ : ∃ P : ℕ, 0 < P ∧ (∀ p, p.Prime → n + K + 1 < p → p.Coprime P) ∧ (P : ℝ) ≤ α * P.totient ∧ (∑ i ∈ range n, {p : ℕ | p.Prime}.indicator (fun n : ℕ => (1 : ℝ) / n) (i + (K + 2))) * P.totient ≤ P := by
        induction n with
        | zero => exact ⟨1, by simpa⟩
        | succ n ih =>
          obtain ⟨P, h0, hC, hl, hu⟩ := ih
          rw [sum_range_succ]
          by_cases hp : (n + (K + 2)).Prime
          · refine ⟨P * (n + (K + 2)), by positivity, fun p h i => (hC p h (by omega)).mul_right ((coprime_primes h hp).2 (by omega)), ?_⟩
            rw [totient_mul (hC _ hp (by omega)).symm, totient_prime hp, Set.indicator_of_mem (s := {p : ℕ | p.Prime}) hp, show n + (K + 2) - 1 = n + K + 1 from rfl]
            push_cast
            have := h P h0 hl
            have a : (P.totient : ℝ) ≤ P := mod_cast totient_le P
            constructor
            · nlinarith [mul_nonneg n.cast_nonneg (sub_nonneg.2 hl)]
            · have : 1 / (n + (K + 2) : ℝ) * (P.totient * (n + K + 1)) ≤ P := by
                rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
                nlinarith
              nlinarith [mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℝ) ≤ n + K + 1)]
          · exact ⟨P, h0, fun p h i => hC p h (by omega), hl, by simpa [hp] using hu⟩
      exact le_of_mul_le_mul_right (hu.trans hl) (mod_cast totient_pos.2 h0)
    have f0 := totient_pos.2 h0
    obtain ⟨q, hq, hp, hm⟩ := forall_exists_prime_gt_and_modEq (P.totient * P + 1 + K) (q := (P.totient * P) ^ 2) (a := P.totient * P + 1) (by positivity) (.pow_right 2 (by simp))
    obtain ⟨j, hj⟩ := (modEq_iff_dvd' (by omega)).1 hm.symm
    obtain ⟨s, hs, rfl⟩ : ∃ s, P.Coprime (s + 1) ∧ q = P.totient * P * (s + 1) + 1 :=
      ⟨P * (P.totient * j), by simp, by zify [show P.totient * P + 1 ≤ q by omega] at hj ⊢; linarith⟩
    refine ⟨P * (s + 1) * (P * (s + 1)), (s + 1) * (P.totient * P * (s + 1) + 1), by positivity, by positivity, mul_left_cancel₀ (totient_pos.2 (by positivity : 0 < P * (s + 1))).ne' ?_, ?_⟩
    · have h := totient_gcd_mul_totient_mul (P * (s + 1)) (P * (s + 1))
      rw [gcd_self] at h
      rw [h, totient_mul (m := s + 1) (by simp), totient_prime hp, totient_mul hs, Nat.add_sub_cancel]
      ring
    have hq : (K + 1 : ℝ) ≤ P.totient * P * (s + 1) + 1 := by norm_cast; omega
    push_cast
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
    have x : (0 : ℝ) ≤ P * (s + 1) ^ 2 := by positivity
    have y : 0 ≤ α * (s + 1) := by positivity
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hu x, mul_le_mul_of_nonneg_left hl x, mul_nonneg y (sub_nonneg.2 hq)]
  choose n m hn hm h a b using H
  exact ⟨n, m, hn, hm, h, tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using (tendsto_natCast_div_add_atTop (2 : ℝ)).const_mul α) tendsto_const_nhds a b⟩
