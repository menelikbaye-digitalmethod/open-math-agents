import OMAStatements.S_oeis_a191997
import Mathlib

/-! Disproof. Let `g p = 1 - (1/(p-1))²` for odd primes `p` and `g 2 = 1`, so that
`twinPrimeConstant = T := ∏' p, g p` (the factor `2` of the Hardy–Littlewood constant is missing).
Since `∑ (1/(p-1))² < ∞`, the logs of the factors are summable, so the product is multipliable and
`T = exp (∑' log g) > 0`. All factors lie in `(0, 1]`, hence `T` is at most every finite partial
product, and `partialProduct n = 2 ∏_{p ∈ S n} g p` for the finite set `S n` of the 2nd to `n`th
primes. Thus `partialProduct n ≥ 2 T` for every `n`; a limit equal to `T` would give `2 T ≤ T`,
contradicting `T > 0`. -/

open OMA.S_oeis_a191997 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a191997.main) := by
  intro hlim
  set g : Nat.Primes → ℝ := fun p =>
    if (p : ℕ) = 2 then 1 else 1 - (1 / (((p : ℕ) : ℝ) - 1)) ^ 2 with hg
  have hx : ∀ p : Nat.Primes, (p : ℕ) ≠ 2 →
      (1 / (((p : ℕ) : ℝ) - 1)) ^ 2 ≤ 1 / 4 := by
    intro p hp
    have h3 : (3 : ℝ) ≤ ((p : ℕ) : ℝ) := by
      have := p.2.two_le
      have : 3 ≤ (p : ℕ) := by omega
      exact_mod_cast this
    rw [div_pow, one_pow, div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  have gpos : ∀ p, 0 < g p := by
    intro p
    simp only [hg]
    split_ifs with h
    · norm_num
    · have := hx p h; linarith
  have gle : ∀ p, g p ≤ 1 := by
    intro p
    simp only [hg]
    split_ifs with h
    · exact le_rfl
    · have : 0 ≤ (1 / (((p : ℕ) : ℝ) - 1)) ^ 2 := sq_nonneg _
      linarith
  -- summability of the defects
  have hsum0 : Summable (fun n : ℕ => (1 / ((n : ℝ) - 1)) ^ 2) := by
    rw [← summable_nat_add_iff 2]
    have := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    refine this.congr (fun n => ?_)
    push_cast
    have e : (n : ℝ) + 2 - 1 = n + 1 := by ring
    rw [e, div_pow, one_pow]
  have hsumP : Summable (fun p : Nat.Primes => (1 / (((p : ℕ) : ℝ) - 1)) ^ 2) :=
    hsum0.comp_injective Subtype.val_injective
  have hs2 : Summable (fun p : Nat.Primes =>
      if (p : ℕ) = 2 then (0 : ℝ) else (1 / (((p : ℕ) : ℝ) - 1)) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hsumP
    · split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    · split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  have hlog : Summable (fun p => Real.log (g p)) := by
    have := Real.summable_log_one_add_of_summable hs2.neg
    refine this.congr (fun p => ?_)
    simp only [hg]
    split_ifs
    · norm_num
    · congr 1
  have hmult : Multipliable g := Real.multipliable_of_summable_log gpos hlog
  have Tpos : 0 < ∏' p, g p := by
    rw [← Real.rexp_tsum_eq_tprod gpos hlog]
    exact Real.exp_pos _
  -- the infinite product is below every finite partial product
  have Tle : ∀ s : Finset Nat.Primes, ∏' p, g p ≤ ∏ p ∈ s, g p := by
    intro s
    have ht : Tendsto (fun t : Finset Nat.Primes => ∏ b ∈ t, g b) atTop (𝓝 (∏' p, g p)) :=
      hmult.hasProd
    refine le_of_tendsto ht ?_
    filter_upwards [Filter.eventually_ge_atTop s] with t hst
    rw [← Finset.prod_sdiff hst]
    have h1 : ∏ p ∈ t \ s, g p ≤ 1 :=
      Finset.prod_le_one (fun p _ => (gpos p).le) (fun p _ => gle p)
    have h2 : 0 ≤ ∏ p ∈ s, g p := Finset.prod_nonneg (fun p _ => (gpos p).le)
    nlinarith
  -- the partial products of the statement
  let P : ℕ → Nat.Primes := fun j => ⟨prime j, Nat.prime_nth_prime _⟩
  have hPP : ∀ n, partialProduct n = 2 * ∏ p ∈ (Finset.Icc 2 n).image P, g p := by
    intro n
    unfold partialProduct
    rw [Finset.prod_image]
    · congr 1
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hne : prime j ≠ 2 := by
        unfold prime
        rw [← Nat.nth_prime_zero_eq_two]
        intro h
        have := Nat.nth_injective Nat.infinite_setOfPred_prime h
        omega
      simp [hg, P, hne]
    · intro x hx y hy hxy
      have hx2 : 2 ≤ x := (Finset.mem_Icc.mp hx).1
      have hy2 : 2 ≤ y := (Finset.mem_Icc.mp hy).1
      have h : prime x = prime y := congrArg Subtype.val hxy
      unfold prime at h
      have := Nat.nth_injective Nat.infinite_setOfPred_prime h
      omega
  have hbound : ∀ n, 2 * ∏' p, g p ≤ partialProduct n := by
    intro n
    rw [hPP n]
    have := Tle ((Finset.Icc 2 n).image P)
    linarith
  have hlim' : Tendsto partialProduct atTop (𝓝 (∏' p, g p)) := hlim
  have := ge_of_tendsto' hlim' hbound
  linarith
