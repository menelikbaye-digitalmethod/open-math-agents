import OMAStatements.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

-- Reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1 of Minimal graphs with a prescribed number of spanning trees
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

private theorem small_prime_block (B : ℕ) (m : ℕ → ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (∀ p : ℕ, p.Prime → p ∣ n → p ≤ B) →
      ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ p ^ m p ∣ n ∧ 3 ≤ n / p ^ m p := by
  classical
  let U := ∏ p ∈ B.primesLE, p ^ m p
  refine ⟨3*(U+1), ?_⟩
  intro n hn hsmooth
  have hn0 : n ≠ 0 := by omega
  have hsub : n.primeFactors ⊆ B.primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨hsmooth p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp), Nat.prime_of_mem_primeFactors hp⟩
  have hpos : ∀ p ∈ B.primesLE, 1 ≤ p ^ m p :=
    fun p hp => Nat.one_le_pow _ _ (Nat.prime_of_mem_primesLE hp).pos
  have hex : ∃ p ∈ n.primeFactors, m p ≤ n.factorization p := by
    by_contra! h
    have hle : n ≤ U := calc
      n = _ := Nat.prod_primeFactors_pow_factorization hn0
      _ ≤ ∏ p ∈ n.primeFactors, p ^ m p := Finset.prod_le_prod' fun p hp =>
        Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (h p hp).le
      _ ≤ U := Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => hpos p hp
    omega
  obtain ⟨p, hp, hpow⟩ := hex
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hUB : p ^ m p ≤ U := Finset.single_le_prod' hpos (hsub hp)
  refine ⟨p, hprime, (Nat.mem_primesLE.mp (hsub hp)).1,
    (hprime.pow_dvd_iff_le_factorization hn0).mpr hpow, ?_⟩
  apply (Nat.le_div_iff_mul_le (pow_pos hprime.pos _)).mpr
  omega

private theorem cheap_prime_power_of_clique (a : ℕ → ℕ)
    (hcayley : ∀ k : ℕ, 3 ≤ k → a (k ^ (k - 2)) ≤ k)
    (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : p.Prime) :
    ∃ m : ℕ, 3 ≤ p ^ m ∧ (a (p ^ m) : ℝ) ≤ ε * Real.log (p ^ m : ℕ) := by
  have hlog : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨u, hu⟩ := exists_nat_gt (3 / (ε * Real.log p))
  let j := u+2
  let k := p^j
  have hj : 2 ≤ j := by dsimp [j]; omega
  have hk4 : 4 ≤ k := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
  have h3 : 3 ≤ ε*(j:ℝ)*Real.log p := by
    have h : 3 < (u:ℝ) * (ε * Real.log p) := (div_lt_iff₀ (mul_pos hε hlog)).mp hu
    have hle : (u:ℝ) ≤ j := by exact_mod_cast (show u ≤ j by dsimp [j]; omega)
    have hmul := mul_le_mul_of_nonneg_right hle (mul_pos hε hlog).le
    linarith only [h, hmul]
  let m := j*(k-2)
  have hpow : p^m = k^(k-2) := by dsimp [m,k]; rw [pow_mul]
  refine ⟨m, ?_, ?_⟩
  · rw [hpow]
    calc
      3 ≤ k := by omega
      _ = k^1 := by simp
      _ ≤ k^(k-2) := Nat.pow_le_pow_right (by omega) (by omega)
  · have hab : (a (p^m):ℝ) ≤ k := by exact_mod_cast (hpow ▸ hcayley k (by omega) : a (p^m) ≤ k)
    have hk : (k:ℝ) ≤ 3*((k-2:ℕ):ℝ) := by exact_mod_cast (show k ≤ 3*(k-2) by omega)
    have hprod := mul_le_mul_of_nonneg_right h3 (show 0 ≤ ((k-2:ℕ):ℝ) by positivity)
    push_cast [Real.log_pow]
    dsimp only [m]
    push_cast only [Nat.cast_mul]
    linarith only [hab, hk, hprod]

private lemma bound_from_factor_removal (a : ℕ → ℕ)
    (hmul : ∀ d q : ℕ, 3 ≤ d → 3 ≤ q → a (d*q) ≤ a d + a q)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ)
    (hstep : ∀ n : ℕ, N ≤ n → (a n : ℝ) ≤ ε * Real.log n ∨
      ∃ d q : ℕ, 3 ≤ d ∧ 3 ≤ q ∧ n = d*q ∧ (a d : ℝ) ≤ ε * Real.log d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (a n : ℝ) ≤ ε * Real.log n + C := by
  let C : ℕ := ∑ i ∈ Finset.range N, a i
  refine ⟨C, by positivity, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n < N
    · have hcap : a n ≤ C := Finset.single_le_sum (fun i _ => Nat.zero_le (a i))
        (Finset.mem_range.mpr hsmall)
      have hcap' : (a n:ℝ) ≤ C := by exact_mod_cast hcap
      have hlog := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
      linarith [mul_nonneg hε.le hlog]
    · rcases hstep n (Nat.le_of_not_gt hsmall) with hu | ⟨d,q,hd,hq,rfl,hgood⟩
      · exact hu.trans (le_add_of_nonneg_right (by positivity))
      · have hlt : q < d*q := by nlinarith [Nat.mul_le_mul_right q hd]
        have hind := ih q hlt (by omega)
        have hprod : (a (d*q):ℝ) ≤ (a d:ℝ) + a q := by exact_mod_cast hmul d q hd hq
        rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : d ≠ 0))
          (by exact_mod_cast (by omega : q ≠ 0))]
        linarith

open Filter Asymptotics

private lemma spanning_split (a : ℕ → ℕ) (ε : ℝ)
    (hprime : ∃ B : ℕ, ∀ p ≥ B, Nat.Prime p → (a p : ℝ) ≤ ε * Real.log p)
    (htwice : ∃ B : ℕ, ∀ p ≥ B, Nat.Prime p → (a (2*p) : ℝ) ≤ ε * Real.log (2*p : ℕ))
    (hpow : ∀ p : ℕ, p.Prime → ∃ m : ℕ, 3 ≤ p^m ∧ (a (p^m) : ℝ) ≤ ε * Real.log (p^m : ℕ))
    (hsmooth : ∀ (B : ℕ) (m : ℕ → ℕ), ∃ N : ℕ, ∀ n ≥ N,
      (∀ p : ℕ, p.Prime → p ∣ n → p ≤ B) →
      ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ p^(m p) ∣ n ∧ 3 ≤ n / p^(m p)) :
    ∃ N : ℕ, ∀ n ≥ N, (a n : ℝ) ≤ ε * Real.log n ∨
      ∃ d q : ℕ, 3 ≤ d ∧ 3 ≤ q ∧ n = d*q ∧ (a d : ℝ) ≤ ε * Real.log d := by
  classical
  obtain ⟨B₁, h₁⟩ := hprime
  obtain ⟨B₂, h₂⟩ := htwice
  let B := max 3 (max B₁ B₂)
  have hex (p : ℕ) : ∃ m : ℕ, p.Prime →
      3 ≤ p^m ∧ (a (p^m) : ℝ) ≤ ε * Real.log (p^m : ℕ) := by
    by_cases h : p.Prime
    · obtain ⟨m, hm⟩ := hpow p h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun hp => (h hp).elim⟩
  choose m hm using hex
  obtain ⟨N, hN⟩ := hsmooth B m
  refine ⟨max N 3, fun n hn => ?_⟩
  by_cases hall : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B
  · obtain ⟨p, hp, _, hd, hq⟩ := hN n (by omega) hall
    exact Or.inr ⟨p^(m p), n / p^(m p), (hm p hp).1, hq,
      (Nat.mul_div_cancel' hd).symm, (hm p hp).2⟩
  · push Not at hall
    obtain ⟨p, hp, hdiv, hB⟩ := hall
    have hB₁ : B₁ ≤ p := by dsimp [B] at hB; omega
    have hB₂ : B₂ ≤ p := by dsimp [B] at hB; omega
    have hp3 : 3 ≤ p := by dsimp [B] at hB; omega
    obtain ⟨q, hq⟩ := hdiv
    have hn3 : 3 ≤ n := by omega
    rcases q with _ | _ | _ | q
    · simp [hq] at hn3
    · left
      simpa [hq] using h₁ p hB₁ hp
    · left
      simpa [hq, Nat.mul_comm] using h₂ p hB₂ hp
    · exact Or.inr ⟨p, q+3, hp3, by omega, hq, h₁ p hB₁ hp⟩

private lemma spanning_absorb (a : ℕ → ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (a n : ℝ) ≤ ε * Real.log n + C) :
    (fun n : ℕ => (a n : ℝ)) =o[atTop] (fun n : ℕ => Real.log n) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨C, _, hC⟩ := h (c / 2) (by positivity)
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlog.eventually_ge_atTop (C / (c/2))] with n hn hL
  have hC' : C ≤ Real.log n * (c/2) := (div_le_iff₀ (by positivity : 0 < c/2)).mp hL
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (a n : ℝ) by positivity),
    abs_of_nonneg (Real.log_nonneg hn')]
  nlinarith only [hC n hn, hC']

/-- Identification of one vertex in each of two graphs multiplies their spanning-tree counts. -/
def H1 : Prop := ∀ d q : ℕ, 3 ≤ d → 3 ≤ q → α (d*q) ≤ α d + α q

/-- Cayley's formula for the spanning-tree count used in the statement. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k →
  numSpanningTrees (⊤ : SimpleGraph (Fin k)) = k ^ (k - 2)

/-- Realize sufficiently large prime counts using at most ε log p vertices. -/
def H3 : Prop := ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ p ≥ B, Nat.Prime p →
  (α p : ℝ) ≤ ε * Real.log p

/-- Realize double-prime counts. The single factor 2 has no simple-graph realization. -/
def H4 : Prop := ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ p ≥ B, Nat.Prime p →
  (α (2*p) : ℝ) ≤ ε * Real.log (2*p : ℕ)

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.main := by
  intro hmul hclique hprime htwice
  apply spanning_absorb
  intro ε hε
  have hc (k : ℕ) (hk : 3 ≤ k) : α (k ^ (k - 2)) ≤ k := by
    apply Nat.sInf_le
    exact ⟨⊤, hclique k hk⟩
  obtain ⟨N, hN⟩ := spanning_split α ε (hprime ε hε) (htwice ε hε)
    (cheap_prime_power_of_clique α hc ε hε) small_prime_block
  exact bound_from_factor_removal α hmul hε N hN

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1
