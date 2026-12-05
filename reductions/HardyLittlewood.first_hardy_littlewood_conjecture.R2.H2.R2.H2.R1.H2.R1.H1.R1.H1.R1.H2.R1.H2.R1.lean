import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1: Selberg Quadratic-Form Sieve Reduction

This reduction reduces the Selberg sieve upper bound on shifted prime pairs `parent.H2` into two
clean ingredients using the Selberg quadratic form at level `z = Nat.sqrt (Nat.sqrt N)`:
- `H1`: Existence of bounded Selberg sieve weights (`lam 1 = 1`, `∀ d, |lam d| ≤ 1`) whose main
  quadratic form is `O(1 / (log (N + 2)) ^ 2)`.
- `H2`: Uniform remainder-term bound for the Selberg quadratic form over `1 ≤ d₁, d₂ ≤ z`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open HardyLittlewood Filter Finset
open scoped Topology

/-- Existence of bounded Selberg sieve weights (`lam 1 = 1`, `|lam d| ≤ 1`) whose main quadratic
form at level `z = Nat.sqrt (Nat.sqrt N)` is `O(1 / (log (N + 2)) ^ 2)`. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∃ lam : ℕ → ℝ, lam 1 = 1 ∧ (∀ d, |lam d| ≤ 1) ∧
        (Real.log ((N : ℝ) + 2)) ^ 2 *
          ∑ d₁ ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt N)),
            ∑ d₂ ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt N)),
              lam d₁ * lam d₂ *
                ((((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                  (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ) /
                  ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) ≤ C

/-- Uniform Selberg remainder-term bound at level `z = Nat.sqrt (Nat.sqrt N)`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 *
        ∑ d₁ ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt N)),
          ∑ d₂ ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt N)),
            |((((Finset.Ioc 0 N).filter (fun n : ℕ =>
                (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) -
              ((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
                (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                  (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ))| ≤ C

lemma divisors_mul_prime_filter_le {p q z : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hz1 : 1 ≤ z) (hzp : z < p) (hzq : z < q) :
    (p * q).divisors.filter (· ≤ z) = {1} := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hd, _⟩, hdz⟩
    rcases Nat.dvd_mul.mp hd with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
    rcases hp.eq_one_or_self_of_dvd d₁ hd₁ with rfl | h1
    · rcases hq.eq_one_or_self_of_dvd d₂ hd₂ with rfl | h2
      · rfl
      · omega
    · rcases hq.eq_one_or_self_of_dvd d₂ hd₂ with rfl | h2
      · omega
      · have hq1 : 1 ≤ q := hq.one_lt.le
        have hle : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
        rw [h1, h2] at hdz
        omega
  · rintro rfl
    exact ⟨⟨one_dvd _, mul_ne_zero hp.ne_zero hq.ne_zero⟩, hz1⟩

lemma card_prime_pairs_le_small_add_selberg {N z a b : ℕ} {S : Finset ℕ} {lam : ℕ → ℝ}
    (hS : S ⊆ Finset.Ioc 0 N) (hz1 : 1 ≤ z) (hlam1 : lam 1 = 1) :
    ((S.filter (fun n => (n + a).Prime ∧ (n + b).Prime)).card : ℝ) ≤
      (z : ℝ) + ∑ n ∈ S, (∑ d ∈ ((n + a) * (n + b)).divisors.filter (· ≤ z), lam d) ^ 2 := by
  set P := S.filter (fun n => (n + a).Prime ∧ (n + b).Prime)
  set P_small := P.filter (fun n => n + a ≤ z ∨ n + b ≤ z)
  set P_large := P.filter (fun n => ¬ (n + a ≤ z ∨ n + b ≤ z))
  have hcard : P.card = P_small.card + P_large.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext n
      simp only [P_small, P_large, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [P_small, P_large, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
  have hsmall : P_small.card ≤ z := by
    have hsub : P_small ⊆ Finset.Ioc 0 z := by
      intro n hn
      have hnP : n ∈ P := (Finset.mem_filter.mp hn).1
      have hcond : n + a ≤ z ∨ n + b ≤ z := (Finset.mem_filter.mp hn).2
      have hnS : n ∈ S := (Finset.mem_filter.mp hnP).1
      have hn0 : 0 < n := (Finset.mem_Ioc.mp (hS hnS)).1
      exact Finset.mem_Ioc.mpr ⟨hn0, by omega⟩
    calc
      P_small.card ≤ (Finset.Ioc 0 z).card := Finset.card_le_card hsub
      _ = z := by simp
  have hlarge :
      (P_large.card : ℝ) ≤
        ∑ n ∈ S, (∑ d ∈ ((n + a) * (n + b)).divisors.filter (· ≤ z), lam d) ^ 2 := by
    have heq :
        (P_large.card : ℝ) =
          ∑ n ∈ P_large, (∑ d ∈ ((n + a) * (n + b)).divisors.filter (· ≤ z), lam d) ^ 2 := by
      calc
        (P_large.card : ℝ) = ∑ _n ∈ P_large, (1 : ℝ) := by simp
        _ = ∑ n ∈ P_large, (∑ d ∈ ((n + a) * (n + b)).divisors.filter (· ≤ z), lam d) ^ 2 := by
          apply Finset.sum_congr rfl
          intro n hn
          have hnP : n ∈ P := (Finset.mem_filter.mp hn).1
          have hcond : ¬ (n + a ≤ z ∨ n + b ≤ z) := (Finset.mem_filter.mp hn).2
          have hpr : (n + a).Prime ∧ (n + b).Prime := (Finset.mem_filter.mp hnP).2
          have hdiv := divisors_mul_prime_filter_le hpr.1 hpr.2 hz1 (by omega) (by omega)
          rw [hdiv, Finset.sum_singleton, hlam1]
          norm_num
    rw [heq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    · intro n _ _
      exact sq_nonneg _
  have hcardR : (P.card : ℝ) = (P_small.card : ℝ) + (P_large.card : ℝ) := by
    exact_mod_cast hcard
  have hsmallR : (P_small.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hsmall
  linarith

lemma selberg_quadratic_expansion {z a b : ℕ} {S : Finset ℕ} {lam : ℕ → ℝ}
    (hpos : ∀ n ∈ S, 0 < (n + a) * (n + b)) :
    ∑ n ∈ S, (∑ d ∈ ((n + a) * (n + b)).divisors.filter (· ≤ z), lam d) ^ 2 =
      ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        lam d₁ * lam d₂ * ((S.filter (fun n => Nat.lcm d₁ d₂ ∣ (n + a) * (n + b))).card : ℝ) := by
  have hterm : ∀ n ∈ S,
      (∑ d ∈ ((n + a) * (n + b)).divisors.filter (· ≤ z), lam d) ^ 2 =
        ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          if Nat.lcm d₁ d₂ ∣ (n + a) * (n + b) then lam d₁ * lam d₂ else 0 := by
    intro n hn
    set M := (n + a) * (n + b)
    have hM0 : M ≠ 0 := (hpos n hn).ne'
    have hdiv_eq : M.divisors.filter (· ≤ z) = (Finset.Icc 1 z).filter (fun d => d ∣ M) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hd, _⟩, hdz⟩
        have hd0 : d ≠ 0 := fun h0 => hM0 (zero_dvd_iff.mp (h0 ▸ hd))
        exact ⟨⟨Nat.pos_of_ne_zero hd0, hdz⟩, hd⟩
      · rintro ⟨⟨_, hdz⟩, hd⟩
        exact ⟨⟨hd, hM0⟩, hdz⟩
    rw [hdiv_eq, sq, Finset.sum_mul_sum]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d₁ _
    by_cases h1 : d₁ ∣ M
    · rw [if_pos h1, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d₂ _
      by_cases h2 : d₂ ∣ M
      · rw [if_pos h2, if_pos (Nat.lcm_dvd_iff.mpr ⟨h1, h2⟩)]
      · rw [if_neg h2, if_neg (fun h => h2 (Nat.lcm_dvd_iff.mp h).2)]
    · rw [if_neg h1]
      symm
      apply Finset.sum_eq_zero
      intro d₂ _
      rw [if_neg (fun h => h1 (Nat.lcm_dvd_iff.mp h).1)]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d₂ _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma small_term_le_one {W N : ℕ} (hN : max 2 (2 * (64 * W) ^ 4) ≤ N) :
    (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 * (Nat.sqrt (Nat.sqrt N) : ℝ) ≤ 1 := by
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNW : 2 * (64 * W) ^ 4 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set u : ℝ := Real.sqrt (Real.sqrt (Real.sqrt ((N : ℝ) + 2)))
  have hu_pos : 0 < u := by
    dsimp only [u]
    positivity
  have hu8 : u ^ 8 = (N : ℝ) + 2 := by
    dsimp only [u]
    have h1 : 0 ≤ (N : ℝ) + 2 := by linarith
    have h2 : 0 ≤ Real.sqrt ((N : ℝ) + 2) := Real.sqrt_nonneg _
    have h3 : 0 ≤ Real.sqrt (Real.sqrt ((N : ℝ) + 2)) := Real.sqrt_nonneg _
    calc
      (Real.sqrt (Real.sqrt (Real.sqrt ((N : ℝ) + 2)))) ^ 8
          = (((Real.sqrt (Real.sqrt (Real.sqrt ((N : ℝ) + 2)))) ^ 2) ^ 2) ^ 2 := by ring
      _ = ((Real.sqrt (Real.sqrt ((N : ℝ) + 2))) ^ 2) ^ 2 := by rw [Real.sq_sqrt h3]
      _ = (Real.sqrt ((N : ℝ) + 2)) ^ 2 := by rw [Real.sq_sqrt h2]
      _ = (N : ℝ) + 2 := Real.sq_sqrt h1
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hlog_le : Real.log ((N : ℝ) + 2) ≤ 8 * u := by
    have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    calc
      Real.log ((N : ℝ) + 2) = Real.log (u ^ 8) := by rw [hu8]
      _ = 8 * Real.log u := by rw [Real.log_pow]; norm_num
      _ ≤ 8 * u := by linarith
  have hlog_sq : (Real.log ((N : ℝ) + 2)) ^ 2 ≤ 64 * u ^ 2 := by
    calc
      (Real.log ((N : ℝ) + 2)) ^ 2 ≤ (8 * u) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_le 2
      _ = 64 * u ^ 2 := by ring
  set z : ℕ := Nat.sqrt (Nat.sqrt N)
  have hz4_nat : z ^ 4 ≤ N := by
    have h1 : z * z ≤ Nat.sqrt N := Nat.sqrt_le (Nat.sqrt N)
    have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    calc
      z ^ 4 = (z * z) * (z * z) := by ring
      _ ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul h1 h1
      _ ≤ N := h2
  have hz4 : (z : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hz4_nat
  have hNW_real : 2 * (64 * (W : ℝ)) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hNW
  have hN2_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hpow4 : ((W : ℝ) * (64 * u ^ 2) * (z : ℝ)) ^ 4 ≤ (N : ℝ) ^ 4 := by
    have h_eq :
        ((W : ℝ) * (64 * u ^ 2) * (z : ℝ)) ^ 4 =
          (64 * (W : ℝ)) ^ 4 * u ^ 8 * (z : ℝ) ^ 4 := by ring
    rw [h_eq, hu8]
    have hfac1 : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by linarith
    have hfac2 : 2 * (64 * (W : ℝ)) ^ 4 ≤ (N : ℝ) ^ 2 := by nlinarith
    have hnonneg : 0 ≤ (64 * (W : ℝ)) ^ 4 := by positivity
    calc
      (64 * (W : ℝ)) ^ 4 * ((N : ℝ) + 2) * (z : ℝ) ^ 4
          ≤ (64 * (W : ℝ)) ^ 4 * (2 * (N : ℝ)) * (N : ℝ) := by
            have h1 : (64 * (W : ℝ)) ^ 4 * ((N : ℝ) + 2) ≤ (64 * (W : ℝ)) ^ 4 * (2 * (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hfac1 hnonneg
            exact mul_le_mul h1 hz4 (by positivity) (by positivity)
      _ = (2 * (64 * (W : ℝ)) ^ 4) * (N : ℝ) ^ 2 := by ring
      _ ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hfac2 (by positivity)
      _ = (N : ℝ) ^ 4 := by ring
  have hleN : (W : ℝ) * (64 * u ^ 2) * (z : ℝ) ≤ (N : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hNpos.le hpow4
  have hstep :
      (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 * (z : ℝ) ≤
        (W : ℝ) / (N : ℝ) * (64 * u ^ 2) * (z : ℝ) := by
    have h1 : (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 ≤
        (W : ℝ) / (N : ℝ) * (64 * u ^ 2) :=
      mul_le_mul_of_nonneg_left hlog_sq (by positivity)
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg z)
  calc
    (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 * (z : ℝ)
        ≤ (W : ℝ) / (N : ℝ) * (64 * u ^ 2) * (z : ℝ) := hstep
    _ = ((W : ℝ) * (64 * u ^ 2) * (z : ℝ)) / (N : ℝ) := by ring
    _ ≤ (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hleN hNpos.le
    _ = 1 := div_self hNpos.ne'

theorem main :
    H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ h12
  have h1 := hH1 m hzero heven hinj hlocal i₁ i₂ h12
  have h2 := hH2 m hzero heven hinj hlocal i₁ i₂ h12
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  have hWpos : 0 < W :=
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.wheel_pos s
  obtain ⟨C₁, hC₁, hN₁⟩ := hs1 r hr
  obtain ⟨C₂, hC₂, hN₂⟩ := hs2 r hr
  refine ⟨C₁ + C₂ + 1, by linarith, ?_⟩
  filter_upwards [hN₁, hN₂, eventually_ge_atTop (max 2 (2 * (64 * W) ^ 4))] with N h1N h2N hNbig
  obtain ⟨lam, hlam1, hlam_bd, hmain_bd⟩ := h1N
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hNbig
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hWposR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hWpos
  set z : ℕ := Nat.sqrt (Nat.sqrt N)
  have hz1 : 1 ≤ z := by
    dsimp only [z]
    have hsq1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  set S : Finset ℕ := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  have hSsub : S ⊆ Finset.Ioc 0 N := Finset.filter_subset _ _
  have hSpos : ∀ n ∈ S, 0 < (n + m i₁) * (n + m i₂) := by
    intro n hn
    have hn0 : 0 < n := (Finset.mem_Ioc.mp (hSsub hn)).1
    exact Nat.mul_pos (by omega) (by omega)
  have hfilt_pr :
      (Finset.Ioc 0 N).filter (fun n : ℕ =>
        (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime) =
      S.filter (fun n => (n + m i₁).Prime ∧ (n + m i₂).Prime) := by
    dsimp only [S]
    rw [Finset.filter_filter]
  have hcard_le :
      (((Finset.Ioc 0 N).filter (fun n : ℕ =>
        (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ) ≤
      (z : ℝ) + ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        lam d₁ * lam d₂ *
          (((Finset.Ioc 0 N).filter (fun n : ℕ =>
            (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) := by
    rw [hfilt_pr]
    calc
      ((S.filter (fun n => (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ)
          ≤ (z : ℝ) + ∑ n ∈ S,
              (∑ d ∈ ((n + m i₁) * (n + m i₂)).divisors.filter (· ≤ z), lam d) ^ 2 :=
            card_prime_pairs_le_small_add_selberg hSsub hz1 hlam1
      _ = (z : ℝ) + ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
            lam d₁ * lam d₂ *
              ((S.filter (fun n => Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) := by
            rw [selberg_quadratic_expansion hSpos]
      _ = (z : ℝ) + ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
            lam d₁ * lam d₂ *
              (((Finset.Ioc 0 N).filter (fun n : ℕ =>
                (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) := by
            congr 1
            apply Finset.sum_congr rfl
            intro d₁ _
            apply Finset.sum_congr rfl
            intro d₂ _
            congr 2
            dsimp only [S]
            rw [Finset.filter_filter]
  set cN : ℝ := (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2
  have hcN0 : 0 ≤ cN := by positivity
  have hsmall : cN * (z : ℝ) ≤ 1 := small_term_le_one hNbig
  have hquad_split :
      cN * ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        lam d₁ * lam d₂ *
          (((Finset.Ioc 0 N).filter (fun n : ℕ =>
            (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) ≤
      C₁ + C₂ := by
    have hsum_le :
        ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          lam d₁ * lam d₂ *
            (((Finset.Ioc 0 N).filter (fun n : ℕ =>
              (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) ≤
        (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          lam d₁ * lam d₂ *
            (((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
              (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ))) +
        (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          |((((Finset.Ioc 0 N).filter (fun n : ℕ =>
              (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) -
            ((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
              (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ))|) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro d₁ _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro d₂ _
      set A := (((Finset.Ioc 0 N).filter (fun n : ℕ =>
        (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ)
      set B := ((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
        (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
          (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ)
      have hlam_prod : |lam d₁ * lam d₂| ≤ 1 := by
        rw [abs_mul]
        calc
          |lam d₁| * |lam d₂| ≤ 1 * 1 :=
            mul_le_mul (hlam_bd d₁) (hlam_bd d₂) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hrem : lam d₁ * lam d₂ * (A - B) ≤ |A - B| := by
        calc
          lam d₁ * lam d₂ * (A - B) ≤ |lam d₁ * lam d₂ * (A - B)| := le_abs_self _
          _ = |lam d₁ * lam d₂| * |A - B| := abs_mul _ _
          _ ≤ 1 * |A - B| := mul_le_mul_of_nonneg_right hlam_prod (abs_nonneg _)
          _ = |A - B| := one_mul _
      linarith
    have hmain_eq :
        cN * ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          lam d₁ * lam d₂ *
            (((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
              (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ)) =
        (Real.log ((N : ℝ) + 2)) ^ 2 *
          ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
            lam d₁ * lam d₂ *
              ((((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ) /
                ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) := by
      dsimp only [cN]
      rw [mul_comm ((W : ℝ) / (N : ℝ)), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d₂ _
      have hWne : (W : ℝ) ≠ 0 := hWposR.ne'
      have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
      field_simp [hWne, hNne]
    calc
      cN * ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          lam d₁ * lam d₂ *
            (((Finset.Ioc 0 N).filter (fun n : ℕ =>
              (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ)
          ≤ cN * ((∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
              lam d₁ * lam d₂ *
                (((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
                  (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                    (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ))) +
            (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
              |((((Finset.Ioc 0 N).filter (fun n : ℕ =>
                  (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) -
                ((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
                  (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                    (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ))|)) :=
            mul_le_mul_of_nonneg_left hsum_le hcN0
      _ = cN * (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
              lam d₁ * lam d₂ *
                (((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
                  (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                    (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ))) +
          cN * (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
              |((((Finset.Ioc 0 N).filter (fun n : ℕ =>
                  (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) -
                ((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
                  (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                    (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ))|) :=
            mul_add _ _ _
      _ ≤ C₁ + C₂ := by
            rw [hmain_eq]
            exact add_le_add hmain_bd h2N
  have htotal :
      cN * (((Finset.Ioc 0 N).filter (fun n : ℕ =>
        (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ) ≤
      cN * (z : ℝ) + cN * ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        lam d₁ * lam d₂ *
          (((Finset.Ioc 0 N).filter (fun n : ℕ =>
            (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hcard_le hcN0
  linarith

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
