import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R4

/-!
An odd-order Bonferroni sieve for the large-prime cutoff. For a window of h=k+1 rows it uses exactly
the moments through order 32h+1, uniformly in the progression and cutoff.
The comparison asks only for a lower bound on even moments and an upper bound
on odd moments at that finite order, along arbitrarily large scales.

For the independent reference, Ford--Konyagin's positive density for n
dividing its central binomial coefficient supplies positive clean mass in a
single row. Write w(z) = 2^(1-floor(1/z)) for the probability that a marked
divisor of exponent z misses the carry. In the one-row limiting prime-divisor
model, the r-th binomial moment integrates the product of w(z) dz/z over the
simplex sum(z) <= 1, divided by r!. Dropping the simplex bounds it by
lambda^r/r!, with lambda the finite integral of w(z) dz/z on (0,1].
Independence of the reference rows changes this bound to
(h*lambda)^r/r!, with lambda <= 2 log 2 < 2.

An explicit clean-mass lower bound fixes the truncation. In the stick-breaking
representation of Ford and Konyagin's Theorem 1, put the first seven uniforms
in [1/5,1/4]. This event has probability 20^(-7). Every fragment is then at
most 1/4, since the remaining stick has length at most (4/5)^7. On the band
1/(j+1)<z<=1/j with j>=4, w(z)/z <= (j+1)2^(1-j) <= 5/8. The conditional
clean mass is at least 1 minus the sum of the w(z), hence at least 3/8. Thus
the one-row clean mass is at least c = 3/(8*20^7). The next binomial moment
bounds the odd Bonferroni deficit. At r=32h+2 its limiting reference bound
is at most (2*e*h/r)^r < 4^(-32h) < (c/2)^h. The reference has positive
remaining mass uniformly in D. See Ford and Konyagin, *Divisibility of the
central binomial coefficient*, Theorem 1 and Sections 3--5,
https://arxiv.org/abs/1909.03903.

At D=2 there is at most one tagged prime per row. Up to the prime band
(sqrt(X),sqrt(2X)], of vanishing reciprocal mass, it is exactly a prime above
sqrt(X) dividing the row. Thus this case already asks for large-prime
correlations of different shifted integers. For fixed D and M, primes above
the cutoff eventually exceed both M and k, so distinct shifts cannot share a
tagged prime. The higher-order multishift comparisons remain open.

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R4_H1_R2

open Finset
open scoped Classical

/-- One-site data. The odd Bonferroni sum through order 32(k+1)+1 of the independent
samples retains positive mass, uniformly in the prime cutoff. -/
def H1 : Prop :=
  let failures (X D n : ℕ) : ℕ := (n.primeFactors.filter fun p => X < p ^ D ∧
    ¬ ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n / p % p ^ j)).card
  let referenceMoment (k D T j : ℕ) : ℚ :=
    (∑ u ∈ Fintype.piFinset (fun _ : Fin (k+1) => range T),
      ((∑ i : Fin (k+1), failures T D (u i + 1)).choose j : ℚ)) / (T : ℚ)^(k+1)
  ∀ k : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ D : ℕ, ∃ T₀ : ℕ, ∀ T ≥ T₀,
    1 / (C : ℚ) ≤ ∑ j ∈ range (32*(k+1)+2), (-1 : ℚ)^j * referenceMoment k D T j

/-- One-sided finite moment comparisons on the actual progression.
The same order works for all cutoff exponents and progression multipliers. -/
def H2 : Prop :=
  let failures (X D n : ℕ) : ℕ := (n.primeFactors.filter fun p => X < p ^ D ∧
    ¬ ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n / p % p ^ j)).card
  let window (k M D T t : ℕ) : ℕ :=
    ∑ i ∈ range (k+1), failures (M*T) D (M*(t+1)-1-i)
  let actualMoment (k M D T j : ℕ) : ℚ :=
    (∑ t ∈ range T, ((window k M D T t).choose j : ℚ)) / T
  let referenceMoment (k D T j : ℕ) : ℚ :=
    (∑ u ∈ Fintype.piFinset (fun _ : Fin (k+1) => range T),
      ((∑ i : Fin (k+1), failures T D (u i + 1)).choose j : ℚ)) / (T : ℚ)^(k+1)
  ∀ k M : ℕ, k+1 < M → ∀ D A E : ℕ, 0 < E →
    ∃ T ≥ A, ∀ j < 32*(k+1)+2,
      (-1 : ℚ)^j * referenceMoment k D T j ≤
        (-1 : ℚ)^j * actualMoment k M D T j + 1 / (E : ℚ)

private lemma odd_bonferroni (n J : ℕ) :
    (∑ j ∈ range (2*J+2), (-1 : ℚ)^j * n.choose j) ≤ if n = 0 then 1 else 0 := by
  have hint : (∑ j ∈ range (2*J+2), (-1 : ℤ)^j * n.choose j) ≤
      if n = 0 then 1 else 0 := by
    cases n with
    | zero =>
      rw [show 2*J+2 = (2*J+1)+1 by omega, Finset.sum_range_succ']
      simp [Nat.choose]
    | succ n =>
      rw [show 2*J+2 = (2*J+1)+1 by omega, Int.alternating_sum_range_choose_eq_choose]
      simp [pow_add, pow_mul]
  by_cases hn : n = 0 <;> simp only [hn, if_true, if_false] at hint ⊢ <;> exact_mod_cast hint

private lemma sieve (f : ℕ → ℕ) (T J : ℕ) (hT : 0 < T) :
    (∑ j ∈ range (2*J+2), (-1 : ℚ)^j * ((∑ t ∈ range T, ((f t).choose j : ℚ))/T)) ≤
      (((range T).filter (fun t => f t = 0)).card : ℚ) / T := by
  simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sum_comm]
  calc
    _ ≤ ∑ t ∈ range T, (if f t = 0 then (1 : ℚ) else 0) :=
      sum_le_sum fun t _ => odd_bonferroni _ _
    _ = _ := by simp

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R4.H1 := by
  let failures (X D n : ℕ) : ℕ := (n.primeFactors.filter fun p => X < p ^ D ∧
    ¬ ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n / p % p ^ j)).card
  let window (k M D T t : ℕ) : ℕ :=
    ∑ i ∈ range (k+1), failures (M*T) D (M*(t+1)-1-i)
  let actualMoment (k M D T j : ℕ) : ℚ :=
    (∑ t ∈ range T, ((window k M D T t).choose j : ℚ)) / T
  let referenceMoment (k D T j : ℕ) : ℚ :=
    (∑ u ∈ Fintype.piFinset (fun _ : Fin (k+1) => range T),
      ((∑ i : Fin (k+1), failures T D (u i + 1)).choose j : ℚ)) / (T : ℚ)^(k+1)
  intro reference compare k
  obtain ⟨C, hC, href⟩ := reference k
  let J := 16*(k+1)
  have order : 2*J+2 = 32*(k+1)+2 := by dsimp [J]; omega
  refine ⟨2*C, by omega, fun M hM D A => ?_⟩
  obtain ⟨T₀, hbase⟩ := href D
  let E := (2*J+2)*(2*C)
  obtain ⟨T, hT, hcmp⟩ := compare k M hM D (max (max A T₀) 1) E (by dsimp [E]; positivity)
  rw [← order] at hcmp hbase
  have ht : 0 < T := by omega
  let G := (range T).filter fun t => window k M D T t = 0
  refine ⟨T, by omega, G, filter_subset _ _, ?_, ?_⟩
  · have hsum := sum_le_sum (s := range (2*J+2)) (fun j hj => hcmp j (mem_range.mp hj))
    rw [sum_add_distrib] at hsum
    have herr : (∑ _j ∈ range (2*J+2), 1 / (E : ℚ)) = 1 / (2*(C : ℚ)) := by
      simp only [sum_const, card_range, nsmul_eq_mul, E, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      field_simp
    rw [herr] at hsum
    have hb := hbase T (by omega)
    have hs := sieve (window k M D T) T J ht
    change (∑ j ∈ range (2*J+2), (-1 : ℚ)^j * actualMoment k M D T j) ≤ (G.card : ℚ) / T at hs
    change 1 / (C : ℚ) ≤ ∑ j ∈ range (2*J+2), (-1 : ℚ)^j * referenceMoment k D T j at hb
    change (∑ j ∈ range (2*J+2), (-1 : ℚ)^j * referenceMoment k D T j) ≤
      (∑ j ∈ range (2*J+2), (-1 : ℚ)^j * actualMoment k M D T j) + _ at hsum
    have hcq : 0 < (C : ℚ) := by positivity
    have htq : 0 < (T : ℚ) := by positivity
    have hg : 1 / (2*(C:ℚ)) ≤ (G.card : ℚ) / T := by
      have heq : 1 / (C : ℚ) = 1/(2*C) + 1/(2*C) := by field_simp; ring
      rw [heq] at hb
      linarith
    have hnat := (div_le_div_iff₀ (by positivity : 0 < 2*(C:ℚ)) htq).mp hg
    exact_mod_cast (show (T:ℚ) ≤ 2*C*(G.card:ℚ) by linarith)
  · intro t htg i hi p hp hlarge hd
    have htzero := (mem_filter.mp htg).2
    have hz : failures (M*T) D (M*(t+1)-1-i) = 0 :=
      (Finset.sum_eq_zero_iff.mp htzero) i (mem_range.mpr (by omega))
    have hpositive : 0 < M*(t+1)-1-i := by
      have hmul := Nat.le_mul_of_pos_right M (by omega : 0 < t+1)
      omega
    by_contra hnone
    unfold failures at hz
    apply (Nat.ne_of_gt ?_) hz
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hpositive.ne'⟩, hlarge, hnone⟩⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R4_H1_R2
