import OMAStatements.S_oeis_a122380

/-!
Call `k` *bad* if `P(k)! ≤ k ^ 2`. We show that there are at most a constant times `N ^ (3/4)` bad
`k ≤ N`, so the bad numbers have density `0`.

Let `Y` be the largest `m` with `m ! ≤ N ^ 2`. A bad `k ≤ N` has `P(k)! ≤ N ^ 2`, hence all its
prime factors are at most `Y`. Write `k = b ^ 2 * a` with `a` squarefree; `a` is determined by its
set of prime factors, a subset of `{0, …, Y}`, and `b ≤ √N`. So there are at most
`2 ^ (Y + 1) * (√N + 1)` bad numbers up to `N`.

Finally `Y ! ≤ N ^ 2` forces `(2 ^ Y) ^ 4 ≤ (2 ^ 256) ^ 4 * N`: for `Y ≥ 256` this follows from
`256 ^ (Y - 256) ≤ Y !`. Therefore the fourth power of the number of bad `k ≤ N` is at most
`256 * (2 ^ 256) ^ 4 * N ^ 3`.
-/

namespace OEISA122380

open OMA.S_oeis_a122380

theorem pow_bound (y N : ℕ) (hN : 1 ≤ N) (h : y.factorial ≤ N ^ 2) :
    (2 ^ y) ^ 4 ≤ (2 ^ 256) ^ 4 * N := by
  rcases Nat.lt_or_ge y 256 with hy | hy
  · calc (2 ^ y) ^ 4 ≤ (2 ^ 256) ^ 4 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hy.le) 4
      _ ≤ (2 ^ 256) ^ 4 * N := Nat.le_mul_of_pos_right _ hN
  · obtain ⟨n, rfl⟩ : ∃ n, y = 256 + n := ⟨y - 256, by omega⟩
    have h1 : (256 : ℕ).factorial * 257 ^ n ≤ (256 + n).factorial :=
      Nat.factorial_mul_pow_le_factorial
    have h2 : 256 ^ n ≤ (256 + n).factorial :=
      calc 256 ^ n ≤ 257 ^ n := Nat.pow_le_pow_left (by norm_num) n
        _ ≤ (256 : ℕ).factorial * 257 ^ n := Nat.le_mul_of_pos_left _ (Nat.factorial_pos 256)
        _ ≤ (256 + n).factorial := h1
    have e : (2 ^ (n * 4)) ^ 2 = 256 ^ n := by
      rw [← pow_mul, show n * 4 * 2 = 8 * n by ring, pow_mul]
      norm_num
    have h3 : (2 ^ (n * 4)) ^ 2 ≤ N ^ 2 := by
      rw [e]
      exact le_trans h2 h
    have h4 : 2 ^ (n * 4) ≤ N := (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp h3
    calc (2 ^ (256 + n)) ^ 4 = (2 ^ 256) ^ 4 * 2 ^ (n * 4) := by
          rw [pow_add, mul_pow, ← pow_mul 2 n 4]
      _ ≤ (2 ^ 256) ^ 4 * N := Nat.mul_le_mul_left _ h4

theorem card_bad (N : ℕ) (hN : 1 ≤ N) :
    (((Finset.Icc 1 N).filter (fun k => ¬ k ^ 2 < (P k).factorial)).card) ^ 4
      ≤ 256 * (2 ^ 256) ^ 4 * N ^ 3 := by
  classical
  choose a b hab hsq using Nat.sq_mul_squarefree
  have hY1 : (Nat.findGreatest (fun m => m.factorial ≤ N ^ 2) (N ^ 2 + 1)).factorial ≤ N ^ 2 :=
    Nat.findGreatest_spec (P := fun m => m.factorial ≤ N ^ 2) (m := 0) (Nat.zero_le _)
      (by
        show Nat.factorial 0 ≤ N ^ 2
        rw [Nat.factorial_zero]
        exact Nat.one_le_pow _ _ hN)
  have hmaps : ∀ k ∈ (Finset.Icc 1 N).filter (fun k => ¬ k ^ 2 < (P k).factorial),
      ((a k).primeFactors, b k) ∈
        (Finset.range (Nat.findGreatest (fun m => m.factorial ≤ N ^ 2) (N ^ 2 + 1) + 1)).powerset
          ×ˢ Finset.range (Nat.sqrt N + 1) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkN⟩, hbad⟩ := hk
    have hfact : (P k).factorial ≤ N ^ 2 :=
      le_trans (not_lt.mp hbad) (Nat.pow_le_pow_left hkN 2)
    have hPk : P k ≤ N ^ 2 + 1 := by
      have h1 : P k ≤ k :=
        Finset.sup_le fun p hp => Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      have h2 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
      omega
    have hPY : P k ≤ Nat.findGreatest (fun m => m.factorial ≤ N ^ 2) (N ^ 2 + 1) :=
      Nat.le_findGreatest hPk hfact
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_range]
    constructor
    · intro p hp
      rw [Finset.mem_range]
      have hak : a k ∣ k := ⟨b k ^ 2, by rw [mul_comm]; exact (hab k).symm⟩
      have hpk : p ∣ k := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hak
      have hpmem : p ∈ k.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpk, by omega⟩
      have hle : p ≤ P k := Finset.le_sup (f := id) hpmem
      omega
    · have ha0 : 0 < a k := Nat.pos_of_ne_zero (hsq k).ne_zero
      have hb2 : b k ^ 2 ≤ N :=
        calc b k ^ 2 ≤ b k ^ 2 * a k := Nat.le_mul_of_pos_right _ ha0
          _ = k := hab k
          _ ≤ N := hkN
      have hb := Nat.le_sqrt'.mpr hb2
      omega
  have hinj : Set.InjOn (fun k => ((a k).primeFactors, b k))
      (↑((Finset.Icc 1 N).filter (fun k => ¬ k ^ 2 < (P k).factorial)) : Set ℕ) := by
    intro k _ k' _ h
    have h1 : (a k).primeFactors = (a k').primeFactors := congrArg Prod.fst h
    have h2 : b k = b k' := congrArg Prod.snd h
    have ha : a k = a k' := by
      rw [← Nat.prod_primeFactors_of_squarefree (hsq k),
        ← Nat.prod_primeFactors_of_squarefree (hsq k'), h1]
    rw [← hab k, ← hab k', ha, h2]
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product, Finset.card_powerset, Finset.card_range, Finset.card_range] at hcard
  have hpb := pow_bound _ N hN hY1
  have hs : (Nat.sqrt N + 1) ^ 4 ≤ 16 * N ^ 2 := by
    have h1 : Nat.sqrt N ^ 2 ≤ N := Nat.sqrt_le' N
    have h2 : 1 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr (by omega)
    calc (Nat.sqrt N + 1) ^ 4 ≤ (2 * Nat.sqrt N) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ = 16 * (Nat.sqrt N ^ 2) ^ 2 := by ring
      _ ≤ 16 * N ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
  calc (((Finset.Icc 1 N).filter (fun k => ¬ k ^ 2 < (P k).factorial)).card) ^ 4
      ≤ (2 ^ (Nat.findGreatest (fun m => m.factorial ≤ N ^ 2) (N ^ 2 + 1) + 1)
          * (Nat.sqrt N + 1)) ^ 4 := Nat.pow_le_pow_left hcard 4
    _ = 16 * (2 ^ Nat.findGreatest (fun m => m.factorial ≤ N ^ 2) (N ^ 2 + 1)) ^ 4
          * (Nat.sqrt N + 1) ^ 4 := by ring
    _ ≤ 16 * ((2 ^ 256) ^ 4 * N) * (16 * N ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hpb) hs
    _ = 256 * (2 ^ 256) ^ 4 * N ^ 3 := by ring

end OEISA122380

open OMA.S_oeis_a122380 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a122380.main := by
  have hgood : ∀ N : ℕ,
      (((Finset.Icc 1 N).filter (fun k => k ^ 2 < (P k).factorial)).card : ℝ)
        = N - (((Finset.Icc 1 N).filter (fun k => ¬ k ^ 2 < (P k).factorial)).card : ℝ) := by
    intro N
    have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N)
      (fun k => k ^ 2 < (P k).factorial)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    have h2 : (((Finset.Icc 1 N).filter (fun k => k ^ 2 < (P k).factorial)).card : ℝ)
        + (((Finset.Icc 1 N).filter (fun k => ¬ k ^ 2 < (P k).factorial)).card : ℝ) = N := by
      exact_mod_cast h
    linarith
  have hbad : Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun k => ¬ k ^ 2 < (P k).factorial)).card : ℝ) / N)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := exists_nat_gt (256 * ((2 : ℝ) ^ 256) ^ 4 / ε ^ 4)
    refine ⟨max N0 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    have hc := OEISA122380.card_bad N hN1
    have hcR : (((Finset.Icc 1 N).filter (fun k => ¬ k ^ 2 < (P k).factorial)).card : ℝ) ^ 4
        ≤ 256 * ((2 : ℝ) ^ 256) ^ 4 * (N : ℝ) ^ 3 := by exact_mod_cast hc
    have hN0' : 256 * ((2 : ℝ) ^ 256) ^ 4 / ε ^ 4 < N :=
      lt_of_lt_of_le hN0 (by exact_mod_cast le_trans (le_max_left _ _) hN)
    rw [div_lt_iff₀ (by positivity)] at hN0'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hx4 : ((((Finset.Icc 1 N).filter (fun k => ¬ k ^ 2 < (P k).factorial)).card : ℝ) / N) ^ 4
        < ε ^ 4 := by
      rw [div_pow]
      calc (((Finset.Icc 1 N).filter (fun k => ¬ k ^ 2 < (P k).factorial)).card : ℝ) ^ 4
            / (N : ℝ) ^ 4
          ≤ 256 * ((2 : ℝ) ^ 256) ^ 4 * (N : ℝ) ^ 3 / (N : ℝ) ^ 4 :=
            div_le_div_of_nonneg_right hcR (by positivity)
        _ = 256 * ((2 : ℝ) ^ 256) ^ 4 / (N : ℝ) := by
            field_simp
        _ < ε ^ 4 := by
            rw [div_lt_iff₀ hNpos]
            linarith
    exact lt_of_pow_lt_pow_left₀ 4 hε.le hx4
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hbad
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNne : (N : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < N := by exact_mod_cast hN
    exact hpos.ne'
  rw [hgood N, sub_div, div_self hNne]
