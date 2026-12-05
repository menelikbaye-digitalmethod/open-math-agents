import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1

/-!
A finite form of the Bonferroni transfer used by Banks, Ford and Tao in
"Large prime gaps and probabilistic models", Theorem 1.6 and Section 8.
The three inputs separate the model's empty-interval count, the error from
truncating inclusion-exclusion, and the comparison with actual prime counts.
The interval starts range from x to 2x-1. Each comparison spends at most
x^(1/20) of the model's lower bound. The transfer is one-sided and only
needs to hold at unbounded scales.
-/

open scoped BigOperators

namespace OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H2_R1

private theorem odd_sum_eq (k n : ℕ) (hk : Odd k) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ)) =
      (if n = 0 then 1 else 0) - (if n = 0 then 0 else ((n - 1).choose k : ℝ)) := by
  cases n with
  | zero =>
    rw [Finset.sum_range_succ']
    simp
  | succ n =>
    have h := Int.alternating_sum_range_choose_eq_choose (n := n) (m := k)
    have h' :
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ)) =
          (-1 : ℝ) ^ k * (n.choose k : ℝ) := by
      exact_mod_cast h
    rw [h', hk.neg_one_pow]
    simp

private theorem empty_interval_of_positive_sum {x w k : ℕ} (hk : Odd k)
    (h : 0 < ∑ i ∈ Finset.range x, ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j *
      (((Finset.range w).filter (fun a => (x + i + a + 1).Prime)).card.choose j : ℝ)) :
    ∃ i < x, ∀ j < w, ¬(x + i + j + 1).Prime := by
  by_contra! hnone
  refine (not_lt_of_ge ?_) h
  rw [← Finset.sum_const_zero]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨j, hj, hp⟩ := hnone i (Finset.mem_range.mp hi)
  have hcount : ((Finset.range w).filter (fun a => (x + i + a + 1).Prime)).card ≠ 0 := by
    apply Finset.card_ne_zero.mpr
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hp⟩⟩
  rw [odd_sum_eq _ _ hk]
  simp [hcount]

private theorem gap_from_interval {N m w : ℕ} (hstart : Nat.nth Nat.Prime N ≤ m)
    (hfree : ∀ j < w, ¬(m + j + 1).Prime) :
    ∃ n : ℕ, N ≤ n ∧ Nat.nth Nat.Prime n ≤ m ∧ w ≤ primeGap n := by
  have hex : ∃ k : ℕ, m < Nat.nth Nat.Prime k :=
    ⟨m, by have h := Nat.add_two_le_nth_prime m; omega⟩
  let k := Nat.find hex
  have hk : m < Nat.nth Nat.Prime k := Nat.find_spec hex
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hNk : N < k := by
    by_contra! h
    exact (not_lt_of_ge ((hmono.monotone h).trans hstart)) hk
  let n := k - 1
  have hs : n + 1 = k := by dsimp [n]; omega
  have hleft : Nat.nth Nat.Prime n ≤ m := by
    exact le_of_not_gt (Nat.find_min hex (by omega : n < k))
  have hright : m + w < Nat.nth Nat.Prime k := by
    by_contra! h
    let j := Nat.nth Nat.Prime k - m - 1
    have hj : j < w := by dsimp [j]; omega
    have heq : m + j + 1 = Nat.nth Nat.Prime k := by dsimp [j]; omega
    exact hfree j hj (heq ▸ Nat.prime_nth_prime k)
  refine ⟨n, by omega, hleft, ?_⟩
  unfold primeGap
  rw [hs]
  omega

/-- The model has a large expected number of empty intervals at all sufficiently large scales.
At each start, average over the largest primorial sieve period whose inverse
density does not exceed the logarithm of that start. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ N : ℕ, ∀ x ≥ N,
    let w := ⌈c * Real.log (2 * x : ℝ) ^ 2⌉₊
    2 * Real.exp (Real.log x / 20) < (∑ i ∈ Finset.range x,
      let q := primorial (Nat.findGreatest
        (fun z => (primorial z : ℝ) ≤ (Nat.totient (primorial z) : ℝ) * Real.log (x + i)) (x + i))
      (∑ a ∈ Finset.range q,
        let n := ((Finset.range w).filter (fun j => q.Coprime (a + j + 1))).card
        (if n = 0 then 1 else 0 : ℝ)) / q)

/-- At logarithmic truncation order, the model's odd Bonferroni remainder is small. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ C₀ : ℕ, ∀ C ≥ C₀, ∃ N : ℕ, ∀ x ≥ N,
    let w := ⌈c * Real.log (2 * x : ℝ) ^ 2⌉₊
    let k := 2 * ⌈(C : ℝ) * Real.log (2 * x : ℝ)⌉₊ + 1
    (∑ i ∈ Finset.range x,
      let q := primorial (Nat.findGreatest
        (fun z => (primorial z : ℝ) ≤ (Nat.totient (primorial z) : ℝ) * Real.log (x + i)) (x + i))
      (∑ a ∈ Finset.range q,
        let n := ((Finset.range w).filter (fun j => q.Coprime (a + j + 1))).card
        (if n = 0 then 0 else ((n - 1).choose k : ℝ))) / q) ≤ Real.exp (Real.log x / 20)

/-- The primes satisfy a one-sided transfer bound for the signed combination of
factorial moments of the calibrated sieve model. -/
def H3 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∀ C₀ : ℕ, ∃ C ≥ C₀, ∀ N : ℕ, ∃ x ≥ N,
    let w := ⌈c * Real.log (2 * x : ℝ) ^ 2⌉₊
    let k := 2 * ⌈(C : ℝ) * Real.log (2 * x : ℝ)⌉₊ + 1
    (∑ i ∈ Finset.range x,
      let q := primorial (Nat.findGreatest
        (fun z => (primorial z : ℝ) ≤ (Nat.totient (primorial z) : ℝ) * Real.log (x + i)) (x + i))
      (∑ a ∈ Finset.range q,
        let n := ((Finset.range w).filter (fun j => q.Coprime (a + j + 1))).card
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ))) / q) ≤
      (∑ i ∈ Finset.range x,
        let n := ((Finset.range w).filter (fun a => (x + i + a + 1).Prime)).card
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ))) + Real.exp (Real.log x / 20)

theorem main : H1 → H2 → H3 →
    OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1.H2 := by
  intro hmodel htrunc htransfer ε hε
  rw [Filter.frequently_atTop]
  intro N
  by_cases hsmall : ε < 1
  · let c : ℝ := 1 - ε
    have hc : 0 < c := by dsimp [c]; linarith
    have hc1 : c < 1 := by dsimp [c]; linarith
    obtain ⟨N₁, hlarge⟩ := hmodel c hc hc1
    obtain ⟨C₀, htail⟩ := htrunc c hc hc1
    obtain ⟨C, hC, hcompare⟩ := htransfer c hc hc1 C₀
    obtain ⟨N₂, hsmallerr⟩ := htail C hC
    obtain ⟨x, hx, hclose⟩ := hcompare (max (Nat.nth Nat.Prime N) (max N₁ N₂))
    let w := ⌈c * Real.log (2 * x : ℝ) ^ 2⌉₊
    let k := 2 * ⌈(C : ℝ) * Real.log (2 * x : ℝ)⌉₊ + 1
    have hk : Odd k := ⟨⌈(C : ℝ) * Real.log (2 * x : ℝ)⌉₊, rfl⟩
    let model (stat : ℕ → ℝ) := (∑ i ∈ Finset.range x,
      let q := primorial (Nat.findGreatest
        (fun z => (primorial z : ℝ) ≤ (Nat.totient (primorial z) : ℝ) * Real.log (x + i)) (x + i))
      (∑ a ∈ Finset.range q,
        let n := ((Finset.range w).filter (fun j => q.Coprime (a + j + 1))).card
        stat n) / q)
    let zeros (n : ℕ) : ℝ := (if n = 0 then 1 else 0 : ℝ)
    let remainder (n : ℕ) : ℝ := (if n = 0 then 0 else ((n - 1).choose k : ℝ))
    let truncated (n : ℕ) : ℝ := (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ))
    let primeSum := ∑ i ∈ Finset.range x,
      truncated (((Finset.range w).filter (fun a => (x + i + a + 1).Prime)).card)
    let allowance := Real.exp (Real.log x / 20)
    have hdecomp : model truncated = model zeros - model remainder := by
      simp only [model, truncated, zeros, remainder, odd_sum_eq k _ hk,
        Finset.sum_sub_distrib, sub_div]
    have hsmallerr : model remainder ≤ allowance := hsmallerr x (by omega)
    change model truncated ≤ primeSum + allowance at hclose
    have hlarge : 2 * allowance < model zeros := hlarge x (by omega)
    rw [hdecomp] at hclose
    have hpositive : 0 < primeSum := by linarith
    obtain ⟨i, hi, hfree⟩ := empty_interval_of_positive_sum hk hpositive
    obtain ⟨n, hn, hleft, hgap⟩ := gap_from_interval (by omega : Nat.nth Nat.Prime N ≤ x + i) hfree
    have hlogpos : 0 < Real.log (Nat.nth Nat.Prime n) :=
      Real.log_pos (by exact_mod_cast (Nat.prime_nth_prime n).one_lt)
    have hlog : Real.log (Nat.nth Nat.Prime n) ≤ Real.log (2 * x : ℝ) :=
      Real.log_le_log (by exact_mod_cast (Nat.prime_nth_prime n).pos)
        (by exact_mod_cast (show Nat.nth Nat.Prime n ≤ 2 * x by omega))
    refine ⟨n, hn, ?_⟩
    rw [CramerConjecture.cramerRatio, le_div_iff₀ (sq_pos_of_pos hlogpos)]
    change c * Real.log (Nat.nth Nat.Prime n) ^ 2 ≤ (primeGap n : ℝ)
    calc
      _ ≤ c * Real.log (2 * x : ℝ) ^ 2 := by gcongr
      _ ≤ (w : ℝ) := Nat.le_ceil _
      _ ≤ _ := by exact_mod_cast hgap
  · exact ⟨N, le_rfl, (by linarith : 1 - ε ≤ 0).trans (by
      unfold CramerConjecture.cramerRatio
      positivity)⟩

end OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H2_R1
