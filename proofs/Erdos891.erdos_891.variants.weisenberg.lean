import FormalConjectures.ErdosProblems.«891»

/-! Shorter proof of Weisenberg's conditional bound for Erdős Problem 891. -/

open Nat Finset Polynomial

theorem OMA.solution : type_of% @Erdos891.erdos_891.variants.weisenberg := by
  classical
  intro k _ hd
  set P := ∏ i ∈ range k, i.nth Nat.Prime
  set L := (P - 1).factorial
  have hL : 0 < L := factorial_pos _
  have hdiv {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ P - 1) : t ∣ L := dvd_factorial h1 h2
  have hlt {t : ℕ} (ht0 : t ≠ 0) (ht : t < P) : t.primeFactors.card < k := by
    by_contra hk
    let e := t.primeFactors.orderEmbOfFin rfl
    have he (i : Fin t.primeFactors.card) : i.1.nth Nat.Prime ≤ e i := by
      have hc : i.1 < count Nat.Prime (e i + 1) := by
        rw [count_eq_card_filter_range]
        have hsub : (Iic i).image e ⊆ (range (e i + 1)).filter Nat.Prime := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
          exact mem_filter.2 ⟨mem_range.2 (lt_succ_of_le (e.monotone (mem_Iic.1 hj))),
            prime_of_mem_primeFactors (orderEmbOfFin_mem _ rfl j)⟩
        have hle : i.1 + 1 ≤ ((range (e i + 1)).filter Nat.Prime).card := by
          simpa [card_image_of_injective _ e.injective, Fin.card_Iic] using card_le_card hsub
        convert lt_of_lt_of_le (lt_succ_self i.1) hle using 2
      exact Nat.lt_succ_iff.1 (nth_lt_of_lt_count hc)
    have hP : P ≤ ∏ q ∈ t.primeFactors, q := by
      let g : Fin k → ℕ := fun i => e ⟨i.1, by omega⟩
      have hg : ∀ i ∈ (univ : Finset (Fin k)), ∀ j ∈ univ, g i = g j → i = j :=
        fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin t.primeFactors.card → ℕ) (e.injective h))
      calc P = ∏ i : Fin k, i.1.nth Nat.Prime := (Fin.prod_univ_eq_prod_range ..).symm
        _ ≤ ∏ i : Fin k, g i := prod_le_prod' fun i _ => he ⟨i.1, by omega⟩
        _ = ∏ q ∈ univ.image g, q := (prod_image (f := id) hg).symm
        _ ≤ ∏ q ∈ t.primeFactors, q := prod_le_prod_of_subset_of_one_le'
            (image_subset_iff.2 fun i _ => orderEmbOfFin_mem _ rfl _)
            fun q hq _ => (prime_of_mem_primeFactors hq).one_le
    exact absurd (hP.trans (le_of_dvd (pos_of_ne_zero ht0) (prod_primeFactors_dvd t))) (not_le.2 ht)
  let fs : Finset ℤ[X] := (Icc 1 (P - 1)).image fun t => C ((L / t : ℕ) : ℤ) * X + C 1
  have hinf := Set.infinite_coe_iff.1 (hd fs (fun f hf => by
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hf
    obtain ⟨h1, h2⟩ := mem_Icc.1 ht
    have hpos : (0 : ℤ) < ((L / t : ℕ) : ℤ) := by
      exact_mod_cast Nat.div_pos (le_of_dvd hL (hdiv h1 h2)) h1
    have hdeg : (C ((L / t : ℕ) : ℤ) * X + C 1 : ℤ[X]).degree = 1 := degree_linear hpos.ne'
    refine ⟨hdeg, by rw [hdeg], ?_, by rw [leadingCoeff_linear hpos.ne']; exact hpos⟩
    rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (isPrimitive_iff_isUnit_of_C_dvd.2 fun r hr =>
        isUnit_of_dvd_one (by simpa using (C_dvd_iff_dvd_coeff ..).1 hr 0))]
    exact irreducible_of_degree_eq_one (by
      simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X] using
        degree_linear (by simpa using hpos.ne' : (Int.castRingHom ℚ) ((L / t : ℕ) : ℤ) ≠ 0)))
    (fun p hp => ⟨0, fun f hf => by
      obtain ⟨t, -, rfl⟩ := mem_image.1 hf
      simpa using fun h => hp.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h))⟩))
  rw [frequently_atTop_iff_infinite]
  refine Set.infinite_of_injOn_mapsTo (f := fun n' => L * n' + 1)
    (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hL (by dsimp at h; omega)) (fun n' hn' m hm => ?_) hinf
  have ⟨hm1, hm2⟩ : L * n' + 1 ≤ m ∧ m < L * n' + 1 + P - 1 := mem_Ico.1 hm
  set t := m - L * n'
  have ht1 : 1 ≤ t := by omega
  have ht2 : t ≤ P - 1 := by omega
  have hp : (L / t * n' + 1).Prime := by
    have h := hn' _ (mem_image.2 ⟨t, mem_Icc.2 ⟨ht1, ht2⟩, rfl⟩)
    simp only [eval_add, eval_mul, eval_C, eval_X] at h
    rwa [show ((L / t : ℕ) : ℤ) * (n' : ℤ) + 1 = ((L / t * n' + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.natAbs_natCast] at h
  have hfact : m = t * (L / t * n' + 1) := by
    rw [mul_add, mul_one, ← mul_assoc, Nat.mul_div_cancel' (hdiv ht1 ht2)]; omega
  have hω : ArithmeticFunction.cardDistinctFactors m = m.primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, primeFactors, List.card_toFinset]
  rw [hω, hfact, primeFactors_mul (by omega) hp.ne_zero, hp.primeFactors]
  have hlt' := hlt (t := t) (by omega) (by omega)
  have hunion := card_union_le t.primeFactors {L / t * n' + 1}
  rw [card_singleton] at hunion
  omega
