import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `TwinPrimes.twin_primes.R2.H2.R1.H1`

We prove that any eventual bound `∑_{p ∈ T(X)} log p / p ≤ c * log (log X)` with `c < 1 / 2`
over explicit mod-6 ordered prime triples `p ≥ 59049` implies `TwinPrimes.twin_primes.R2.H2`:
1. Every `p ∈ S3` with `p ≥ 59049 = 3 ^ 10` has `3 ∤ p + 2` (since `p < q ^ 10` for all prime
   factors `q` of `p + 2`), forcing `p % 6 = 5` and an ordered prime triple `p + 2 = q₁ * q₂ * q₃`
   with `5 ≤ q₁ < q₂ ≤ q₃`, `p < q₁ ^ 10`, and `q₁ ^ 5 ≤ p ^ 2 < q₂ ^ 5`.
2. The finite prefix `32 ≤ p ≤ 59048` contributes a fixed constant `M`, and since
   `log (log X) → ∞`, `M + c * log (log X) ≤ (1 / 2) * log (log X)` eventually.
-/

private lemma mem_triple_of_mem_S3 {p : ℕ} (hp_ge : 59049 ≤ p) (hp : p.Prime)
    (hrough : ∀ q ∈ (p + 2).primeFactorsList, p < q ^ 10)
    (hlen : (p + 2).primeFactorsList.length = 3)
    (hfilt : ((p + 2).primeFactorsList.filter (fun q => decide (q ^ 5 ≤ p ^ 2))).length = 1) :
    p % 6 = 5 ∧
    ∃ q₁ ∈ Finset.Icc 5 (p + 2), ∃ q₂ ∈ Finset.Icc (q₁ + 1) (p + 2),
      ∃ q₃ ∈ Finset.Icc q₂ (p + 2),
        q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ p + 2 = q₁ * q₂ * q₃ ∧
        p < q₁ ^ 10 ∧ q₁ ^ 5 ≤ p ^ 2 ∧ p ^ 2 < q₂ ^ 5 := by
  have hmod6 : p % 6 = 5 := by
    have hp2 : ¬ 2 ∣ p := by
      intro hd
      have hpeq : 2 = p := (hp.eq_one_or_self_of_dvd 2 hd).resolve_left (by norm_num)
      omega
    have hp3 : ¬ 3 ∣ p := by
      intro hd
      have hpeq : 3 = p := (hp.eq_one_or_self_of_dvd 3 hd).resolve_left (by norm_num)
      omega
    have hp2_3 : ¬ 3 ∣ p + 2 := by
      intro hd
      have hmem : 3 ∈ (p + 2).primeFactorsList :=
        (Nat.mem_primeFactorsList (by omega)).mpr ⟨by norm_num, hd⟩
      have hlt : p < 3 ^ 10 := hrough 3 hmem
      omega
    have h26 : (p % 6) % 2 ≠ 0 := fun h => hp2 ⟨3 * (p / 6) + (p % 6) / 2, by omega⟩
    have h36 : (p % 6) % 3 ≠ 0 := fun h => hp3 ⟨2 * (p / 6) + (p % 6) / 3, by omega⟩
    have h36' : (p % 6 + 2) % 3 ≠ 0 := fun h => hp2_3 ⟨2 * (p / 6) + (p % 6 + 2) / 3, by omega⟩
    have hlt6 : p % 6 < 6 := Nat.mod_lt p (by decide)
    generalize p % 6 = r at h26 h36 h36' hlt6 ⊢
    interval_cases r <;> omega
  refine ⟨hmod6, ?_⟩
  rcases hL : (p + 2).primeFactorsList with _ | ⟨q₁, _ | ⟨q₂, _ | ⟨q₃, _ | _⟩⟩⟩
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · have hq₁p : q₁.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hL]; simp)
    have hq₂p : q₂.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hL]; simp)
    have hq₃p : q₃.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hL]; simp)
    have hprod_raw : [q₁, q₂, q₃].prod = p + 2 := by
      rw [← hL]
      exact Nat.prod_primeFactorsList (by omega)
    have hprod : p + 2 = q₁ * q₂ * q₃ := by
      simp only [List.prod_cons, List.prod_nil, mul_one] at hprod_raw
      rw [← hprod_raw]
      ring
    have hsort : ([q₁, q₂, q₃] : List ℕ).SortedLE := by
      rw [← hL]
      exact Nat.primeFactorsList_sorted (p + 2)
    have hq₁₂ : q₁ ≤ q₂ := hsort (show (⟨0, by decide⟩ : Fin 3) ≤ ⟨1, by decide⟩ by decide)
    have hq₂₃ : q₂ ≤ q₃ := hsort (show (⟨1, by decide⟩ : Fin 3) ≤ ⟨2, by decide⟩ by decide)
    have hq₁_rough : p < q₁ ^ 10 := hrough q₁ (by rw [hL]; simp)
    have hq₁_ge5 : 5 ≤ q₁ := by
      have hq₁2 : 2 ≤ q₁ := hq₁p.two_le
      by_contra hlt5
      have hle4 : q₁ ≤ 4 := by omega
      interval_cases q₁
      · omega
      · omega
      · norm_num at hq₁p
    have hfilt' : ([q₁, q₂, q₃].filter (fun q => decide (q ^ 5 ≤ p ^ 2))).length = 1 := by
      rwa [hL] at hfilt
    have hpow12 : q₁ ^ 5 ≤ q₂ ^ 5 := Nat.pow_le_pow_left hq₁₂ 5
    have hpow23 : q₂ ^ 5 ≤ q₃ ^ 5 := Nat.pow_le_pow_left hq₂₃ 5
    have hq₁_le : q₁ ^ 5 ≤ p ^ 2 := by
      by_contra h1
      have h2 : ¬ q₂ ^ 5 ≤ p ^ 2 := by omega
      have h3 : ¬ q₃ ^ 5 ≤ p ^ 2 := by omega
      simp [h1, h2, h3] at hfilt'
    have hq₂_gt : p ^ 2 < q₂ ^ 5 := by
      by_contra h2'
      have h2 : q₂ ^ 5 ≤ p ^ 2 := by omega
      by_cases h3 : q₃ ^ 5 ≤ p ^ 2
      · simp [hq₁_le, h2, h3] at hfilt'
      · simp [hq₁_le, h2, h3] at hfilt'
    have hq₁_lt_q₂ : q₁ + 1 ≤ q₂ := by
      by_contra hge
      have heq : q₁ = q₂ := by omega
      subst heq
      omega
    have hq₁_pos : 0 < q₁ := hq₁p.pos
    have hq₂_pos : 0 < q₂ := hq₂p.pos
    have hq₃_pos : 0 < q₃ := hq₃p.pos
    have hq₁_ub : q₁ ≤ p + 2 := by
      rw [hprod]
      calc q₁ ≤ q₁ * (q₂ * q₃) := Nat.le_mul_of_pos_right q₁ (Nat.mul_pos hq₂_pos hq₃_pos)
        _ = q₁ * q₂ * q₃ := by ring
    have hq₂_ub : q₂ ≤ p + 2 := by
      rw [hprod]
      calc q₂ ≤ q₂ * (q₁ * q₃) := Nat.le_mul_of_pos_right q₂ (Nat.mul_pos hq₁_pos hq₃_pos)
        _ = q₁ * q₂ * q₃ := by ring
    have hq₃_ub : q₃ ≤ p + 2 := by
      rw [hprod]
      calc q₃ ≤ q₃ * (q₁ * q₂) := Nat.le_mul_of_pos_right q₃ (Nat.mul_pos hq₁_pos hq₂_pos)
        _ = q₁ * q₂ * q₃ := by ring
    refine ⟨q₁, Finset.mem_Icc.mpr ⟨hq₁_ge5, hq₁_ub⟩,
      q₂, Finset.mem_Icc.mpr ⟨hq₁_lt_q₂, hq₂_ub⟩,
      q₃, Finset.mem_Icc.mpr ⟨hq₂₃, hq₃_ub⟩,
      hq₁p, hq₂p, hq₃p, hprod, hq₁_rough, hq₁_le, hq₂_gt⟩
  · simp [hL] at hlen

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R1.H1 := by
  classical
  intro c hc hT
  let M : ℝ := ∑ p ∈ Finset.Icc (32 : ℕ) 59048, Real.log (p : ℝ) / (p : ℝ)
  have hll : Filter.Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hM : ∀ᶠ X : ℕ in Filter.atTop,
      M / (1 / 2 - c) ≤ Real.log (Real.log (X : ℝ)) :=
    hll.eventually_ge_atTop (M / (1 / 2 - c))
  filter_upwards [hT, hM] with X hTX hMX
  dsimp only at hTX ⊢
  let P : Finset ℕ := Finset.Icc 32 59048
  let T : Finset ℕ := (Finset.Icc 59049 X).filter (fun p =>
    p.Prime ∧ p % 6 = 5 ∧
    ∃ q₁ ∈ Finset.Icc 5 (p + 2), ∃ q₂ ∈ Finset.Icc (q₁ + 1) (p + 2),
      ∃ q₃ ∈ Finset.Icc q₂ (p + 2),
        q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ p + 2 = q₁ * q₂ * q₃ ∧
        p < q₁ ^ 10 ∧ q₁ ^ 5 ≤ p ^ 2 ∧ p ^ 2 < q₂ ^ 5)
  let S3 : Finset ℕ := (Finset.Icc 32 X).filter (fun p =>
    p.Prime ∧ (∀ q ∈ (p + 2).primeFactorsList, p < q ^ 10) ∧
    (p + 2).primeFactorsList.length = 3 ∧
    ((p + 2).primeFactorsList.filter (fun q => decide (q ^ 5 ≤ p ^ 2))).length = 1)
  have hsub : S3 ⊆ P ∪ T := by
    intro p hpS
    simp only [S3, Finset.mem_filter, Finset.mem_Icc] at hpS
    rcases hpS with ⟨⟨hp32, hpX⟩, hpp, hrough, hlen, hfilt⟩
    rw [Finset.mem_union]
    by_cases hsmall : p ≤ 59048
    · left
      exact Finset.mem_Icc.mpr ⟨hp32, hsmall⟩
    · right
      have hp59 : 59049 ≤ p := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp59, hpX⟩, hpp,
        mem_triple_of_mem_S3 hp59 hpp hrough hlen hfilt⟩
  have hdisj : Disjoint P T := by
    rw [Finset.disjoint_left]
    intro p hpP hpT
    have h1 : p ≤ 59048 := (Finset.mem_Icc.mp hpP).2
    have h2 : 59049 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpT).1).1
    omega
  have hnonneg : ∀ p ∈ P ∪ T, 0 ≤ Real.log (p : ℝ) / (p : ℝ) := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      rw [Finset.mem_union] at hp
      rcases hp with hpP | hpT
      · have h32 : 32 ≤ p := (Finset.mem_Icc.mp hpP).1
        exact_mod_cast (by omega : 1 ≤ p)
      · have h59 : 59049 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpT).1).1
        exact_mod_cast (by omega : 1 ≤ p)
    exact div_nonneg (Real.log_nonneg hp1) (by linarith)
  have hsum_le : (∑ p ∈ S3, Real.log (p : ℝ) / (p : ℝ)) ≤
      M + ∑ p ∈ T, Real.log (p : ℝ) / (p : ℝ) := by
    calc (∑ p ∈ S3, Real.log (p : ℝ) / (p : ℝ))
        ≤ ∑ p ∈ P ∪ T, Real.log (p : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnonneg p hp)
      _ = M + ∑ p ∈ T, Real.log (p : ℝ) / (p : ℝ) := Finset.sum_union hdisj
  have hdiff_pos : 0 < 1 / 2 - c := by linarith
  have hM_le : M ≤ (1 / 2 - c) * Real.log (Real.log (X : ℝ)) := by
    have h1 := (div_le_iff₀ hdiff_pos).mp hMX
    linarith
  have hhalf : (∑ p ∈ S3, (Real.log (p : ℝ) / (p : ℝ)) * (1 / 2 : ℝ)) =
      (∑ p ∈ S3, Real.log (p : ℝ) / (p : ℝ)) * (1 / 2 : ℝ) :=
    (Finset.sum_mul S3 (fun p => Real.log (p : ℝ) / (p : ℝ)) (1 / 2 : ℝ)).symm
  change (∑ p ∈ S3, (Real.log (p : ℝ) / (p : ℝ)) * (1 / 2 : ℝ)) ≤
    (1 / 4 : ℝ) * Real.log (Real.log (X : ℝ))
  rw [hhalf]
  linarith
