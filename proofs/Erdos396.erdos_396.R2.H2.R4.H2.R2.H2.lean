import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R2

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R4.H2.R2.H2`

Elementary rational proof of the small-prime digit-count tail bound using
Erdős's central-binomial dyadic prime bound `j * #{p ∈ (2^j, 2^(j+1)]} ≤ 2 * 2^j`,
splitting dyadic shells at `√(log₂ T)`, and summing the geometric tail `(2/3)^(u - 2)`.
-/

open Finset
open scoped BigOperators

namespace OMA.Proof_Erdos396_R2_H2_R4_H2_R2_H2

/-- Erdős's elementary dyadic Chebyshev bound: `j * #{p prime ∈ (2^j, 2^(j+1)]} ≤ 2 * 2^j`. -/
private lemma dyadic_prime_count (j : ℕ) :
    j * ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ 2 * 2 ^ j := by
  set n := 2 ^ j
  set S := (Ioc n (2 ^ (j + 1))).filter Nat.Prime
  have h2n : 2 ^ (j + 1) = 2 * n := by
    simp only [n, pow_succ]
    ring
  have hdvd_choose : ∀ p ∈ S, p ∣ (2 * n).choose n := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hI, hpp⟩
    rcases mem_Ioc.mp hI with ⟨hgt, hle⟩
    rw [h2n] at hle
    have hfac : p ∣ (2 * n).factorial := hpp.dvd_factorial.mpr hle
    have hnot : ¬ p ∣ n.factorial := mt hpp.dvd_factorial.mp (not_le.mpr hgt)
    have hcm : (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      simpa [show 2 * n - n = n by omega] using h
    rw [← hcm] at hfac
    rcases hpp.dvd_mul.mp hfac with h1 | h2
    · rcases hpp.dvd_mul.mp h1 with h3 | h4
      · exact h3
      · exact absurd h4 hnot
    · exact absurd h2 hnot
  have hprod_dvd : (∏ p ∈ S, p) ∣ (2 * n).choose n :=
    Finset.prod_primes_dvd _ (fun p hp => (mem_filter.mp hp).2.prime) hdvd_choose
  have hchoose_pos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  have hprod_le_choose : (∏ p ∈ S, p) ≤ (2 * n).choose n :=
    Nat.le_of_dvd hchoose_pos hprod_dvd
  have hchoose_le_pow : (2 * n).choose n ≤ 2 ^ (2 * n) := by
    calc (2 * n).choose n
        ≤ ∑ i ∈ range (2 * n + 1), (2 * n).choose i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
      _ = 2 ^ (2 * n) := Nat.sum_range_choose (2 * n)
  have hpow_le_prod : (2 ^ j) ^ S.card ≤ ∏ p ∈ S, p := by
    calc (2 ^ j) ^ S.card
        = ∏ _p ∈ S, (2 ^ j) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' (fun p hp => le_of_lt (mem_Ioc.mp (mem_filter.mp hp).1).1)
  have hpow_le : 2 ^ (j * S.card) ≤ 2 ^ (2 * 2 ^ j) := by
    rw [pow_mul]
    exact hpow_le_prod.trans (hprod_le_choose.trans hchoose_le_pow)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le

private lemma dyadic_prime_count_rat {j : ℕ} (hj : 1 ≤ j) :
    (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℚ) / (2 ^ j : ℚ) ≤ 2 / (j : ℚ) := by
  have hnat : (j : ℚ) * (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℚ) ≤
      2 * (2 ^ j : ℚ) := by
    exact_mod_cast dyadic_prime_count j
  have hjpos : (0 : ℚ) < j := by exact_mod_cast hj
  have h2pos : (0 : ℚ) < (2 ^ j : ℚ) := by positivity
  rw [div_le_div_iff₀ h2pos hjpos]
  linarith

/-- Single-prime term bound in `ℚ`. -/
private lemma term_le_rat {k T p : ℕ} (hp3 : 3 ≤ p) (hT : p ^ 2 ≤ T) :
    let r := Nat.log p T
    (((T / p ^ r + 1) * (k + 1) * ((p + 1) / 2) ^ (r - 1) : ℕ) : ℚ) ≤
      2 * ((k + 1 : ℕ) : ℚ) * (T : ℚ) * ((2 / 3 : ℚ) ^ (r - 1) / (p : ℚ)) := by
  intro r
  have hp1 : 1 < p := by omega
  have hppos : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hTpos : 0 < T := (pow_pos (show 0 < p by omega) 2).trans_le hT
  have hr2 : 2 ≤ r := Nat.le_log_of_pow_le hp1 hT
  have hpr_le : p ^ r ≤ T := Nat.pow_log_le_self p hTpos.ne'
  have hq_ge1 : 1 ≤ T / p ^ r := Nat.div_pos hpr_le (pow_pos (show 0 < p by omega) r)
  have hq_le : ((T / p ^ r + 1 : ℕ) : ℚ) ≤ 2 * (T : ℚ) / (p : ℚ) ^ r := by
    have h1 : T / p ^ r + 1 ≤ 2 * (T / p ^ r) := by omega
    have h2 : ((T / p ^ r : ℕ) : ℚ) * (p : ℚ) ^ r ≤ (T : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self T (p ^ r)
    have h1q : ((T / p ^ r + 1 : ℕ) : ℚ) ≤ 2 * ((T / p ^ r : ℕ) : ℚ) := by exact_mod_cast h1
    have hpr_pos : (0 : ℚ) < (p : ℚ) ^ r := by positivity
    rw [le_div_iff₀ hpr_pos]
    nlinarith
  have hhalf : (((p + 1) / 2 : ℕ) : ℚ) ≤ (2 / 3 : ℚ) * (p : ℚ) := by
    have hnat : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
    have hq : (3 : ℚ) * (((p + 1) / 2 : ℕ) : ℚ) ≤ 2 * (p : ℚ) := by exact_mod_cast hnat
    linarith
  have hpow : (((p + 1) / 2 : ℕ) : ℚ) ^ (r - 1) ≤ (2 / 3 : ℚ) ^ (r - 1) * (p : ℚ) ^ (r - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hhalf (r - 1)
  have hpr_split : (p : ℚ) ^ r = (p : ℚ) ^ (r - 1) * (p : ℚ) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
  have hmul : ((T / p ^ r + 1 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) * (((p + 1) / 2 : ℕ) : ℚ) ^ (r - 1) ≤
      (2 * (T : ℚ) / (p : ℚ) ^ r) * ((k + 1 : ℕ) : ℚ) * ((2 / 3 : ℚ) ^ (r - 1) * (p : ℚ) ^ (r - 1)) := by
    gcongr
  have hcast : (((T / p ^ r + 1) * (k + 1) * ((p + 1) / 2) ^ (r - 1) : ℕ) : ℚ) =
      ((T / p ^ r + 1 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) * (((p + 1) / 2 : ℕ) : ℚ) ^ (r - 1) := by
    push_cast
    rfl
  rw [hcast]
  refine hmul.trans_eq ?_
  rw [hpr_split]
  have hpr1_ne : (p : ℚ) ^ (r - 1) ≠ 0 := by positivity
  field_simp [hppos.ne', hpr1_ne]

/-- Exponential growth dominates linear growth: `4 * (t + 1) ≤ (3 / 2)^t` for `t ≥ 12`. -/
private lemma linear_le_pow_three_halves : ∀ t : ℕ, 12 ≤ t → (4 * (t + 1) : ℚ) ≤ (3 / 2 : ℚ) ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm1 : (12 : ℚ) ≤ m := by exact_mod_cast hm
    have hstep : (4 * ((m + 1 : ℕ) + 1) : ℚ) ≤ (3 / 2 : ℚ) * (4 * (m + 1) : ℚ) := by
      push_cast
      linarith
    calc (4 * ((m + 1 : ℕ) + 1) : ℚ)
        ≤ (3 / 2 : ℚ) * (4 * (m + 1) : ℚ) := hstep
      _ ≤ (3 / 2 : ℚ) * (3 / 2 : ℚ) ^ m := by gcongr
      _ = (3 / 2 : ℚ) ^ (m + 1) := by rw [pow_succ']

/-- `m ≤ (3 / 2)^(2 * m)` for all `m : ℕ`. -/
private lemma nat_le_pow_three_halves_two (m : ℕ) : (m : ℚ) ≤ (3 / 2 : ℚ) ^ (2 * m) := by
  have h1 : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have h2 : (m : ℚ) ≤ (2 : ℚ) ^ m := by exact_mod_cast h1
  have h3 : (2 : ℚ) ^ m ≤ (9 / 4 : ℚ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have h4 : (9 / 4 : ℚ) ^ m = (3 / 2 : ℚ) ^ (2 * m) := by
    rw [pow_mul]
    norm_num
  linarith

/-- Finite geometric tail sum bound for `(2 / 3)^(u - 2)`. -/
private lemma sum_Icc_two_thirds_le (D M : ℕ) (hD : 2 ≤ D) :
    ∑ u ∈ Icc D M, (2 / 3 : ℚ) ^ (u - 2) ≤ 3 * (2 / 3 : ℚ) ^ (D - 2) := by
  by_cases hDM : D ≤ M
  · have hbij : ∑ u ∈ Icc D M, (2 / 3 : ℚ) ^ (u - 2) =
        ∑ i ∈ range (M + 1 - D), (2 / 3 : ℚ) ^ (D - 2) * (2 / 3 : ℚ) ^ i := by
      refine Finset.sum_nbij' (fun u => u - D) (fun i => D + i) ?_ ?_ ?_ ?_ ?_
      · intro u hu
        rcases mem_Icc.mp hu with ⟨_, h2⟩
        exact mem_range.mpr (by omega)
      · intro i hi
        have := mem_range.mp hi
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro u hu
        have := (mem_Icc.mp hu).1
        omega
      · intro i _
        omega
      · intro u hu
        have := (mem_Icc.mp hu).1
        rw [← pow_add, show (D - 2) + (u - D) = u - 2 by omega]
    rw [hbij, ← Finset.mul_sum, geom_sum_eq (by norm_num : (2 / 3 : ℚ) ≠ 1)]
    have hnn : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ (M + 1 - D) := by positivity
    have hcoeff_eq : ((2 / 3 : ℚ) ^ (M + 1 - D) - 1) / (2 / 3 - 1) =
        3 * (1 - (2 / 3 : ℚ) ^ (M + 1 - D)) := by ring
    have hcoeff : ((2 / 3 : ℚ) ^ (M + 1 - D) - 1) / (2 / 3 - 1) ≤ 3 := by
      linarith
    have hpow_nn : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ (D - 2) := by positivity
    nlinarith
  · have hemp : Icc D M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

/-- Core dyadic shell sum bound over `j ∈ Icc 1 (K / D)`. -/
private lemma dyadic_shell_sum_le {D K : ℕ} (hD : 2 ≤ D) (hK : (8 * D + 48) ^ 2 ≤ K) :
    ∑ j ∈ Icc 1 (K / D), (2 / (j : ℚ)) * (2 / 3 : ℚ) ^ (max D (K / (j + 1)) - 1) ≤
      14 * (2 / 3 : ℚ) ^ (D - 2) := by
  set M := Nat.sqrt K
  have hM_ge : 8 * D + 48 ≤ M := Nat.le_sqrt.mpr (by simpa [sq] using hK)
  have hM2_le : M ^ 2 ≤ K := by simpa [sq] using Nat.sqrt_le K
  have hK_lt : K < (M + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt K
  have hM_le_KD : M ≤ K / D := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hK_pos : (0 : ℚ) < K := by
    have : 0 < K := by nlinarith
    exact_mod_cast this
  have hsplit : Icc 1 (K / D) = Icc 1 M ∪ Ioc M (K / D) := by
    ext j
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have hdisj : Disjoint (Icc 1 M) (Ioc M (K / D)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    have := (mem_Icc.mp h1).2
    have := (mem_Ioc.mp h2).1
    omega
  rw [hsplit, Finset.sum_union hdisj]
  -- Part 1: small j ∈ Icc 1 M
  have hsmall : ∑ j ∈ Icc 1 M, (2 / (j : ℚ)) * (2 / 3 : ℚ) ^ (max D (K / (j + 1)) - 1) ≤
      2 * (2 / 3 : ℚ) ^ (D - 2) := by
    set t := M / 4
    have ht12 : 12 ≤ t := by omega
    have hDt : D + t ≤ M / 2 - 1 := by omega
    have hterm : ∀ j ∈ Icc 1 M,
        (2 / (j : ℚ)) * (2 / 3 : ℚ) ^ (max D (K / (j + 1)) - 1) ≤
          2 * (2 / 3 : ℚ) ^ (D + t) := by
      intro j hj
      rcases mem_Icc.mp hj with ⟨hj1, hjM⟩
      have hj_ge1 : (1 : ℚ) ≤ j := by exact_mod_cast hj1
      have hdiv_le : (2 : ℚ) / (j : ℚ) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hKdiv : M / 2 ≤ K / (j + 1) := by
        apply (Nat.le_div_iff_mul_le (by omega)).mpr
        have h1 : (M / 2) * (j + 1) ≤ (M / 2) * (2 * M) := Nat.mul_le_mul_left _ (by omega)
        have h2 : (M / 2) * (2 * M) ≤ M ^ 2 := by
          have : 2 * (M / 2) ≤ M := Nat.mul_div_le M 2
          nlinarith
        exact h1.trans (h2.trans hM2_le)
      have hexp : D + t ≤ max D (K / (j + 1)) - 1 := by
        have := le_max_right D (K / (j + 1))
        omega
      have hpow_le : (2 / 3 : ℚ) ^ (max D (K / (j + 1)) - 1) ≤ (2 / 3 : ℚ) ^ (D + t) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
      exact mul_le_mul hdiv_le hpow_le (by positivity) (by norm_num)
    have hcard : (Icc 1 M).card = M := by simp
    have hM_le_lin : (M : ℚ) ≤ (3 / 2 : ℚ) ^ t := by
      have h1 : (M : ℚ) ≤ (4 * (t + 1) : ℚ) := by
        exact_mod_cast (show M ≤ 4 * (t + 1) by omega)
      exact h1.trans (linear_le_pow_three_halves t ht12)
    have hcancel : (M : ℚ) * (2 / 3 : ℚ) ^ t ≤ 1 := by
      calc (M : ℚ) * (2 / 3 : ℚ) ^ t
          ≤ (3 / 2 : ℚ) ^ t * (2 / 3 : ℚ) ^ t := by gcongr
        _ = ((3 / 2 : ℚ) * (2 / 3 : ℚ)) ^ t := by rw [← mul_pow]
        _ = 1 := by norm_num
    have hD_le : (2 / 3 : ℚ) ^ D ≤ (2 / 3 : ℚ) ^ (D - 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc ∑ j ∈ Icc 1 M, (2 / (j : ℚ)) * (2 / 3 : ℚ) ^ (max D (K / (j + 1)) - 1)
        ≤ ∑ _j ∈ Icc 1 M, (2 * (2 / 3 : ℚ) ^ (D + t)) := Finset.sum_le_sum hterm
      _ = (M : ℚ) * (2 * (2 / 3 : ℚ) ^ (D + t)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = 2 * ((M : ℚ) * (2 / 3 : ℚ) ^ t) * (2 / 3 : ℚ) ^ D := by
          rw [pow_add]
          ring
      _ ≤ 2 * 1 * (2 / 3 : ℚ) ^ D := by gcongr
      _ ≤ 2 * (2 / 3 : ℚ) ^ (D - 2) := by linarith
  -- Part 2: large j ∈ Ioc M (K / D), grouped by u = K / j ∈ Icc D M
  have hlarge : ∑ j ∈ Ioc M (K / D), (2 / (j : ℚ)) * (2 / 3 : ℚ) ^ (max D (K / (j + 1)) - 1) ≤
      12 * (2 / 3 : ℚ) ^ (D - 2) := by
    have hmap : ∀ j ∈ Ioc M (K / D), K / j ∈ Icc D M := by
      intro j hj
      rcases mem_Ioc.mp hj with ⟨hjM, hjKD⟩
      refine mem_Icc.mpr ⟨?_, ?_⟩
      · have h1 : D * j ≤ K := by
          have := (Nat.le_div_iff_mul_le (by omega)).mp hjKD
          linarith
        exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
      · have h1 : K < (M + 1) * j := by nlinarith
        have h2 : K / j < M + 1 := Nat.div_lt_of_lt_mul (by linarith)
        omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    have hfiber : ∀ u ∈ Icc D M,
        ∑ j ∈ (Ioc M (K / D)).filter (fun j => K / j = u),
          (2 / (j : ℚ)) * (2 / 3 : ℚ) ^ (max D (K / (j + 1)) - 1) ≤
          4 * (2 / 3 : ℚ) ^ (u - 2) := by
      intro u hu
      rcases mem_Icc.mp hu with ⟨huD, huM⟩
      set F := (Ioc M (K / D)).filter (fun j => K / j = u)
      have hF_sub : F ⊆ Ioc (K / (u + 1)) (K / u) := by
        intro j hj
        rcases mem_filter.mp hj with ⟨hI, hdiv⟩
        have hjpos : 0 < j := by have := (mem_Ioc.mp hI).1; omega
        have hmul_le : u * j ≤ K := by
          rw [← hdiv]
          exact Nat.div_mul_le_self K j
        have hlt_mul : K < (u + 1) * j := by
          have := Nat.lt_div_mul_add (a := K) hjpos
          rw [hdiv] at this
          linarith
        refine mem_Ioc.mpr ⟨?_, ?_⟩
        · exact Nat.div_lt_of_lt_mul (by linarith)
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      have hF_card : F.card ≤ K / u - K / (u + 1) := by
        have h1 := Finset.card_le_card hF_sub
        simpa [Nat.card_Ioc] using h1
      have hF_term : ∀ j ∈ F,
          (2 / (j : ℚ)) * (2 / 3 : ℚ) ^ (max D (K / (j + 1)) - 1) ≤
            (2 * ((u + 1 : ℕ) : ℚ) / (K : ℚ)) * (2 / 3 : ℚ) ^ (u - 2) := by
        intro j hj
        rcases mem_filter.mp hj with ⟨hI, hdiv⟩
        have hjM : M < j := (mem_Ioc.mp hI).1
        have hjpos_nat : 0 < j := by omega
        have hjpos : (0 : ℚ) < j := by exact_mod_cast hjpos_nat
        have hlt_mul : K < (u + 1) * j := by
          have := Nat.lt_div_mul_add (a := K) hjpos_nat
          rw [hdiv] at this
          linarith
        have hinv : (2 : ℚ) / (j : ℚ) ≤ 2 * ((u + 1 : ℕ) : ℚ) / (K : ℚ) := by
          rw [div_le_div_iff₀ hjpos hK_pos]
          have hq : (K : ℚ) ≤ ((u + 1 : ℕ) : ℚ) * (j : ℚ) := by exact_mod_cast hlt_mul.le
          linarith
        have hKdiv_j1 : u - 1 ≤ K / (j + 1) := by
          apply (Nat.le_div_iff_mul_le (by omega)).mpr
          have hmul_le : u * j ≤ K := by
            rw [← hdiv]
            exact Nat.div_mul_le_self K j
          have hu_le_j : u ≤ j := by omega
          have h1 : (u - 1) * (j + 1) ≤ u * j := by
            have : (u - 1) * (j + 1) + (j + 1 - u) = u * j := by
              zify [show 1 ≤ u by omega, show u ≤ j + 1 by omega]
              ring
            omega
          exact h1.trans hmul_le
        have hexp : u - 2 ≤ max D (K / (j + 1)) - 1 := by
          have := le_max_right D (K / (j + 1))
          omega
        have hpow_le : (2 / 3 : ℚ) ^ (max D (K / (j + 1)) - 1) ≤ (2 / 3 : ℚ) ^ (u - 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
        exact mul_le_mul hinv hpow_le (by positivity) (by positivity)
      have hcard_bound : (F.card : ℚ) * (2 * ((u + 1 : ℕ) : ℚ) / (K : ℚ)) ≤ 4 := by
        have hupos : (0 : ℚ) < (u : ℚ) := by exact_mod_cast (show 0 < u by omega)
        have hu1pos : (0 : ℚ) < ((u + 1 : ℕ) : ℚ) := by positivity
        have hKu_le : ((K / u : ℕ) : ℚ) ≤ (K : ℚ) / (u : ℚ) := by
          rw [le_div_iff₀ hupos]
          exact_mod_cast Nat.div_mul_le_self K u
        have hKu1_ge : (K : ℚ) / ((u + 1 : ℕ) : ℚ) - 1 ≤ ((K / (u + 1) : ℕ) : ℚ) := by
          have hlt : K < (K / (u + 1) + 1) * (u + 1) := by
            have := Nat.lt_div_mul_add (a := K) (show 0 < u + 1 by omega)
            linarith
          have hq : (K : ℚ) ≤ (((K / (u + 1) : ℕ) : ℚ) + 1) * ((u + 1 : ℕ) : ℚ) := by
            exact_mod_cast hlt.le
          rw [sub_le_iff_le_add, div_le_iff₀ hu1pos]
          linarith
        have hdiff_le : ((K / u - K / (u + 1) : ℕ) : ℚ) ≤
            (K : ℚ) / (u : ℚ) - (K : ℚ) / ((u + 1 : ℕ) : ℚ) + 1 := by
          by_cases hle : K / (u + 1) ≤ K / u
          · rw [Nat.cast_sub hle]
            linarith
          · have hz : K / u - K / (u + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
            rw [hz, Nat.cast_zero]
            have : (K : ℚ) / ((u + 1 : ℕ) : ℚ) ≤ (K : ℚ) / (u : ℚ) := by
              apply div_le_div_of_nonneg_left (by positivity) hupos
              exact_mod_cast (show u ≤ u + 1 by omega)
            linarith
        have hFc_q : (F.card : ℚ) ≤ (K : ℚ) / (u : ℚ) - (K : ℚ) / ((u + 1 : ℕ) : ℚ) + 1 :=
          (Nat.cast_le.mpr hF_card).trans hdiff_le
        have hprod_eq : ((K : ℚ) / (u : ℚ) - (K : ℚ) / ((u + 1 : ℕ) : ℚ) + 1) *
            (2 * ((u + 1 : ℕ) : ℚ) / (K : ℚ)) =
            2 / (u : ℚ) + 2 * ((u + 1 : ℕ) : ℚ) / (K : ℚ) := by
          have hu_ne : (u : ℚ) ≠ 0 := hupos.ne'
          have hu1_ne : ((u + 1 : ℕ) : ℚ) ≠ 0 := hu1pos.ne'
          have hK_ne : (K : ℚ) ≠ 0 := hK_pos.ne'
          push_cast
          field_simp [hu_ne, hu1_ne, hK_ne]
          ring
        have h1 : (2 : ℚ) / (u : ℚ) ≤ 2 := by
          rw [div_le_iff₀ hupos]
          have : (1 : ℚ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
          linarith
        have h2 : 2 * ((u + 1 : ℕ) : ℚ) / (K : ℚ) ≤ 2 := by
          rw [div_le_iff₀ hK_pos]
          have : u + 1 ≤ K := by nlinarith
          have hq : ((u + 1 : ℕ) : ℚ) ≤ (K : ℚ) := by exact_mod_cast this
          linarith
        calc (F.card : ℚ) * (2 * ((u + 1 : ℕ) : ℚ) / (K : ℚ))
            ≤ ((K : ℚ) / (u : ℚ) - (K : ℚ) / ((u + 1 : ℕ) : ℚ) + 1) *
                (2 * ((u + 1 : ℕ) : ℚ) / (K : ℚ)) := by gcongr
          _ = 2 / (u : ℚ) + 2 * ((u + 1 : ℕ) : ℚ) / (K : ℚ) := hprod_eq
          _ ≤ 4 := by linarith
      calc ∑ j ∈ F, (2 / (j : ℚ)) * (2 / 3 : ℚ) ^ (max D (K / (j + 1)) - 1)
          ≤ ∑ _j ∈ F, ((2 * ((u + 1 : ℕ) : ℚ) / (K : ℚ)) * (2 / 3 : ℚ) ^ (u - 2)) :=
            Finset.sum_le_sum hF_term
        _ = ((F.card : ℚ) * (2 * ((u + 1 : ℕ) : ℚ) / (K : ℚ))) * (2 / 3 : ℚ) ^ (u - 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ 4 * (2 / 3 : ℚ) ^ (u - 2) := by gcongr
    calc ∑ u ∈ Icc D M, ∑ j ∈ (Ioc M (K / D)).filter (fun j => K / j = u),
            (2 / (j : ℚ)) * (2 / 3 : ℚ) ^ (max D (K / (j + 1)) - 1)
        ≤ ∑ u ∈ Icc D M, 4 * (2 / 3 : ℚ) ^ (u - 2) := Finset.sum_le_sum hfiber
      _ = 4 * ∑ u ∈ Icc D M, (2 / 3 : ℚ) ^ (u - 2) := by rw [← Finset.mul_sum]
      _ ≤ 4 * (3 * (2 / 3 : ℚ) ^ (D - 2)) := by
          gcongr
          exact sum_Icc_two_thirds_le D M hD
      _ = 12 * (2 / 3 : ℚ) ^ (D - 2) := by ring
  linarith

end OMA.Proof_Erdos396_R2_H2_R4_H2_R2_H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R2.H2 := by
  intro k B L hB hL
  set m := 56 * (k + 1) * L
  set D := 2 + 2 * m
  set N := max (2 * L) (2 ^ ((8 * D + 48) ^ 2))
  have hD : 2 ≤ D := by omega
  refine ⟨D, N, hD, ?_⟩
  intro T hT
  have hTL : 2 * L ≤ T := (le_max_left _ _).trans hT
  have hTK : 2 ^ ((8 * D + 48) ^ 2) ≤ T := (le_max_right _ _).trans hT
  set K := Nat.log 2 T
  have hK : (8 * D + 48) ^ 2 ≤ K := Nat.le_log_of_pow_le (by decide : 1 < 2) hTK
  have hTpos : 0 < T := by omega
  set P := (Ioc B T).filter (fun p => p.Prime ∧ p ^ D ≤ T)
  -- Move inequality to ℚ
  suffices hrat : ((∑ p ∈ P,
      let r := Nat.log p T
      (T / p ^ r + 1) * (k + 1) * ((p + 1) / 2) ^ (r - 1) : ℕ) : ℚ) ≤ ((T / L : ℕ) : ℚ) by
    exact Nat.cast_le.mp hrat
  -- Bound the sum of terms via term_le_rat
  have hsum_terms : ((∑ p ∈ P,
      let r := Nat.log p T
      (T / p ^ r + 1) * (k + 1) * ((p + 1) / 2) ^ (r - 1) : ℕ) : ℚ) ≤
      2 * ((k + 1 : ℕ) : ℚ) * (T : ℚ) *
        ∑ p ∈ P, (2 / 3 : ℚ) ^ (Nat.log p T - 1) / (p : ℚ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    rcases mem_filter.mp hp with ⟨hI, hpp, hpD⟩
    have hp3 : 3 ≤ p := by have := (mem_Ioc.mp hI).1; omega
    have hp2T : p ^ 2 ≤ T := (Nat.pow_le_pow_right hpp.pos hD).trans hpD
    exact OMA.Proof_Erdos396_R2_H2_R4_H2_R2_H2.term_le_rat hp3 hp2T
  -- Group P by dyadic shell j = Nat.log 2 p ∈ Icc 1 (K / D)
  have hmap : ∀ p ∈ P, Nat.log 2 p ∈ Icc 1 (K / D) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hI, hpp, hpD⟩
    have hp3 : 3 ≤ p := by have := (mem_Ioc.mp hI).1; omega
    have hj1 : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
    have hpow_le : 2 ^ (Nat.log 2 p * D) ≤ T := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) D).trans hpD
    have hlt : 2 ^ (Nat.log 2 p * D) < 2 ^ (K + 1) :=
      hpow_le.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) T)
    have hmul : Nat.log 2 p * D ≤ K := by
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
      omega
    exact mem_Icc.mpr ⟨hj1, (Nat.le_div_iff_mul_le (by omega)).mpr hmul⟩
  have hprime_sum : ∑ p ∈ P, (2 / 3 : ℚ) ^ (Nat.log p T - 1) / (p : ℚ) ≤
      ∑ j ∈ Icc 1 (K / D), (2 / (j : ℚ)) * (2 / 3 : ℚ) ^ (max D (K / (j + 1)) - 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    apply Finset.sum_le_sum
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    set Q := P.filter (fun p => Nat.log 2 p = j)
    have hQ_sub : Q ⊆ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpP, hlog⟩
      rcases mem_filter.mp hpP with ⟨hI, hpp, _⟩
      have hp3 : 3 ≤ p := by have := (mem_Ioc.mp hI).1; omega
      have hge : 2 ^ j ≤ p := hlog ▸ Nat.pow_log_le_self 2 (by omega)
      have hlt : p < 2 ^ (j + 1) := hlog ▸ Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
      have hne : p ≠ 2 ^ j := by
        intro heq
        have h2dvd : 2 ∣ p := heq ▸ dvd_pow_self 2 (by omega)
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp h2dvd
        omega
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_le_of_ne hge hne.symm, hlt.le⟩, hpp⟩
    have hQ_term : ∀ p ∈ Q,
        (2 / 3 : ℚ) ^ (Nat.log p T - 1) / (p : ℚ) ≤
          (2 / 3 : ℚ) ^ (max D (K / (j + 1)) - 1) / (2 ^ j : ℚ) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpP, hlog⟩
      rcases mem_filter.mp hpP with ⟨hI, hpp, hpD⟩
      have hp3 : 3 ≤ p := by have := (mem_Ioc.mp hI).1; omega
      have hge : 2 ^ j ≤ p := hlog ▸ Nat.pow_log_le_self 2 (by omega)
      have hlt : p < 2 ^ (j + 1) := hlog ▸ Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
      have hrD : D ≤ Nat.log p T := Nat.le_log_of_pow_le hpp.one_lt hpD
      have hrK : K / (j + 1) ≤ Nat.log p T := by
        apply Nat.le_log_of_pow_le hpp.one_lt
        calc p ^ (K / (j + 1))
            ≤ (2 ^ (j + 1)) ^ (K / (j + 1)) := Nat.pow_le_pow_left hlt.le _
          _ = 2 ^ ((j + 1) * (K / (j + 1))) := by rw [← pow_mul]
          _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le K (j + 1))
          _ ≤ T := Nat.pow_log_le_self 2 hTpos.ne'
      have hmax_le : max D (K / (j + 1)) ≤ Nat.log p T := max_le hrD hrK
      have hpow_le : (2 / 3 : ℚ) ^ (Nat.log p T - 1) ≤
          (2 / 3 : ℚ) ^ (max D (K / (j + 1)) - 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h2j_pos : (0 : ℚ) < (2 ^ j : ℚ) := by positivity
      have h2j_le : (2 ^ j : ℚ) ≤ (p : ℚ) := by exact_mod_cast hge
      exact div_le_div₀ (by positivity) hpow_le h2j_pos h2j_le
    calc ∑ p ∈ Q, (2 / 3 : ℚ) ^ (Nat.log p T - 1) / (p : ℚ)
        ≤ ∑ _p ∈ Q, ((2 / 3 : ℚ) ^ (max D (K / (j + 1)) - 1) / (2 ^ j : ℚ)) :=
          Finset.sum_le_sum hQ_term
      _ = ((Q.card : ℚ) / (2 ^ j : ℚ)) * (2 / 3 : ℚ) ^ (max D (K / (j + 1)) - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ((((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℚ) / (2 ^ j : ℚ)) *
            (2 / 3 : ℚ) ^ (max D (K / (j + 1)) - 1) := by
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hQ_sub)) (by positivity))
            (by positivity)
      _ ≤ (2 / (j : ℚ)) * (2 / 3 : ℚ) ^ (max D (K / (j + 1)) - 1) := by
          exact mul_le_mul_of_nonneg_right
            (OMA.Proof_Erdos396_R2_H2_R4_H2_R2_H2.dyadic_prime_count_rat hj1)
            (by positivity)
  have hshell : ∑ j ∈ Icc 1 (K / D), (2 / (j : ℚ)) * (2 / 3 : ℚ) ^ (max D (K / (j + 1)) - 1) ≤
      14 * (2 / 3 : ℚ) ^ (D - 2) :=
    OMA.Proof_Erdos396_R2_H2_R4_H2_R2_H2.dyadic_shell_sum_le hD hK
  -- Finish arithmetic: 28 * (k + 1) * (2 / 3)^(D - 2) ≤ 1 / (2 * L) and T / (2 * L) ≤ T / L
  have hcoeff : 28 * ((k + 1 : ℕ) : ℚ) * (2 / 3 : ℚ) ^ (D - 2) ≤ 1 / (2 * (L : ℚ)) := by
    have hm_le : (m : ℚ) ≤ (3 / 2 : ℚ) ^ (2 * m) :=
      OMA.Proof_Erdos396_R2_H2_R4_H2_R2_H2.nat_le_pow_three_halves_two m
    have hD2 : D - 2 = 2 * m := by omega
    rw [hD2]
    have h2L_pos : (0 : ℚ) < 2 * (L : ℚ) := by positivity
    rw [le_div_iff₀ h2L_pos]
    have hmul : 28 * ((k + 1 : ℕ) : ℚ) * (2 / 3 : ℚ) ^ (2 * m) * (2 * (L : ℚ)) =
        (m : ℚ) * (2 / 3 : ℚ) ^ (2 * m) := by
      simp only [m]
      push_cast
      ring
    rw [hmul]
    calc (m : ℚ) * (2 / 3 : ℚ) ^ (2 * m)
        ≤ (3 / 2 : ℚ) ^ (2 * m) * (2 / 3 : ℚ) ^ (2 * m) := by gcongr
      _ = ((3 / 2 : ℚ) * (2 / 3 : ℚ)) ^ (2 * m) := by rw [← mul_pow]
      _ = 1 := by norm_num
  have hdiv_nat : (T : ℚ) / (2 * (L : ℚ)) ≤ ((T / L : ℕ) : ℚ) := by
    have hq_pos : 1 ≤ T / L := Nat.div_pos (by omega) hL
    have hlt : T < L * (T / L) + L := by
      have := Nat.div_add_mod T L
      have := Nat.mod_lt T hL
      omega
    have hle : T ≤ 2 * L * (T / L) := by nlinarith
    have h2L_pos : (0 : ℚ) < 2 * (L : ℚ) := by positivity
    rw [div_le_iff₀ h2L_pos]
    have hq : (T : ℚ) ≤ (2 * (L : ℚ)) * ((T / L : ℕ) : ℚ) := by exact_mod_cast hle
    linarith
  calc ((∑ p ∈ P,
        let r := Nat.log p T
        (T / p ^ r + 1) * (k + 1) * ((p + 1) / 2) ^ (r - 1) : ℕ) : ℚ)
      ≤ 2 * ((k + 1 : ℕ) : ℚ) * (T : ℚ) *
          ∑ p ∈ P, (2 / 3 : ℚ) ^ (Nat.log p T - 1) / (p : ℚ) := hsum_terms
    _ ≤ 2 * ((k + 1 : ℕ) : ℚ) * (T : ℚ) * (14 * (2 / 3 : ℚ) ^ (D - 2)) := by
        gcongr
        exact hprime_sum.trans hshell
    _ = (28 * ((k + 1 : ℕ) : ℚ) * (2 / 3 : ℚ) ^ (D - 2)) * (T : ℚ) := by ring
    _ ≤ (1 / (2 * (L : ℚ))) * (T : ℚ) := by gcongr
    _ = (T : ℚ) / (2 * (L : ℚ)) := by ring
    _ ≤ ((T / L : ℕ) : ℚ) := hdiv_nat
