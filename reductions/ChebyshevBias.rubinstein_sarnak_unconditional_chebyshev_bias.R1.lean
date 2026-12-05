import FormalConjectures.Wikipedia.ChebyshevBias

/-!
# Substantive Reduction of `ChebyshevBias.rubinstein_sarnak_unconditional_chebyshev_bias`

Credit: @Cameron-Lyons (adapting prime-power race and discrete Abel-summation techniques from
Apache-2.0 reductions in `open-math-agents` by @zarnab222-dev and @tkaiman)

Following Rubinstein and Sarnak (1994), this file proves four unconditional structural results in
Lean 4 and reduces the unconditional modulo-$4$ Chebyshev bias conjecture to four clean inputs
(`H1`–`H4`) about the prime counting function and the centered prime-power character sum
$X(n) = -\frac{\log n}{\sqrt{n}} \sum_{p^a \le n} \frac{\chi_4(p)^a}{a}$:

1. **Foundational calculus of `Set.HasLogDensity` (including `hasLogDensity_of_hasDensity`)**:
   proves exact harmonic/logarithm asymptotics $(\sum_{1 \le k \le N} k^{-1}) / \log N \to 1$,
   eventual-congruence invariance, complementation $d \mapsto 1 - d$, eventual-inclusion
   monotonicity, and discrete Abel summation establishing that natural density $d$ implies
   logarithmic density $d$ (the `proof_wanted` implication in
   `FormalConjecturesForMathlib.Data.Set.Density`).
2. **Logarithmic Slutsky transfer and Markov tail bounds (`hasLogDensity_pos_of_shift_tendsto`,
   `logDensity_tail_le_of_second_moment`, `logDensity_pos_of_upper_excursion`)**:
   proves unconditionally that if $E(n) - X(n) \to \mu$ and $\{n : t < X(n)\}$ admits a continuous
   logarithmic tail-density profile $G(t)$, then $\{n : 0 < E(n)\}$ has logarithmic density
   $G(-\mu)$; moreover, a logarithmic second moment $\sigma^2 < 1/2$ forces $G(1) \le \sigma^2 < 1/2$
   via Markov's inequality, while positive upper logarithmic density of $\{n : 1 < X(n)\}$ forces
   $0 < G(1)$.
3. **Exact prime-power race decomposition and unconditional Chebyshev shift window
   (`weighted_prime_power_race`, `unconditional_shift_bounds`)**:
   separates ordinary primes $\pi(n; 4, 1) - \pi(n; 4, 3)$, odd prime squares $p^2 \le n$, and
   higher prime powers $p^a \le n$ ($a \ge 3$), and uses Mathlib's unconditional Chebyshev bounds
   (`Chebyshev.pi_ge` and `Chebyshev.eventually_primeCounting_le`) to prove unconditionally—without
   PNT, GRH, or LI—that the prime-square bias shift $E(n) - X(n)$ eventually lies inside the
   strictly positive interval $[(\log 2)/4, 4]$.
4. **Exact $+1$ prime-square shift under PNT (`shift_tendsto_one_of_pnt`)**:
   proves unconditionally from the Prime Number Theorem (`H1`, known unconditionally since
   Hadamard and de la Vallée Poussin, 1896) that $E(n) - X(n) \to 1$ as $n \to \infty$, so
   `chebyshevModFourLeadSet` has logarithmic density $\delta = G(-1) = 1 - G(1) \in (1/2, 1)$.
-/

-- Reduction ChebyshevBias.rubinstein_sarnak_unconditional_chebyshev_bias.R1 of Chebyshev's bias — rubinstein sarnak unconditional chebyshev bias
-- Credit: @Cameron-Lyons
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open Filter Finset Set
open scoped Topology Classical

namespace OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R1

/- ### Section 1: Foundational calculus of `Set.HasLogDensity` -/

lemma sum_inv_Icc_two_le_log (N : ℕ) :
    ∑ k ∈ Finset.Icc 2 N, (k : ℝ)⁻¹ ≤ Real.log N := by
  induction N with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hsub : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp)]
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hlog : Real.log (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ≤
          ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hm1 hm2)
      rw [Real.log_div hm1.ne' hm2.ne'] at hlog
      have hstep : (((m + 2 : ℕ) : ℝ))⁻¹ ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have h1 : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 =
            -(((m + 2 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp; ring
        linarith
      linarith

lemma log_add_one_le_sum_inv_Icc_one (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hsub : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsub, Finset.sum_insert (by simp)]
    have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlog : Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤
        ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at hlog
    have h1 : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = (((n + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast; field_simp; ring
    have h2 : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
    rw [h2]
    linarith

lemma sum_inv_Icc_one_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ ≤ 1 + Real.log N := by
  have hsub : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsub, Finset.sum_insert (by simp)]
  simp only [Nat.cast_one, inv_one]
  linarith [sum_inv_Icc_two_le_log N]

theorem harmonic_div_log_tendsto_one :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹) / Real.log N) atTop (𝓝 1) := by
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun N : ℕ => 1 + 1 / Real.log (N : ℝ)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog_top).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hN_pos : (0 : ℝ) < N := by positivity
    have hle1 : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) :=
      Real.log_le_log hN_pos (by linarith)
    have hle2 := log_add_one_le_sum_inv_Icc_one N
    exact (one_le_div hlog_pos).mpr (hle1.trans hle2)
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hle := sum_inv_Icc_one_le_one_add_log (show 1 ≤ N by omega)
    calc
      (∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹) / Real.log (N : ℝ)
          ≤ (1 + Real.log (N : ℝ)) / Real.log (N : ℝ) :=
            div_le_div_of_nonneg_right hle hlog_pos.le
      _ = 1 + 1 / Real.log (N : ℝ) := by
            rw [add_div, div_self hlog_pos.ne', add_comm]

lemma sum_Iic_filter_inv_div_eq_Icc_one (A : Set ℕ) (n : ℕ) :
    (∑ k ≤ n with k ∈ A, (k : ℝ)⁻¹ / Real.log n) =
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ∈ A), (k : ℝ)⁻¹) / Real.log n := by
  rw [← Finset.sum_div]
  congr 1
  symm
  refine Finset.sum_subset (fun k hk => ?_) (fun k hk hnot => ?_)
  · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic] at hk ⊢
    exact ⟨hk.1.2, hk.2⟩
  · simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc] at hk hnot
    have hk1 : ¬ 1 ≤ k := fun h1 => hnot ⟨⟨h1, hk.1⟩, hk.2⟩
    have hk0 : k = 0 := by omega
    subst hk0
    simp

theorem hasLogDensity_iff_Icc_one (A : Set ℕ) (d : ℝ) :
    A.HasLogDensity d ↔
      Tendsto (fun n : ℕ =>
        (∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ∈ A), (k : ℝ)⁻¹) / Real.log n)
        atTop (𝓝 d) := by
  unfold Set.HasLogDensity
  exact tendsto_congr (sum_Iic_filter_inv_div_eq_Icc_one A)

theorem hasLogDensity_univ : (Set.univ : Set ℕ).HasLogDensity 1 := by
  rw [hasLogDensity_iff_Icc_one]
  refine harmonic_div_log_tendsto_one.congr fun n => ?_
  simp

theorem hasLogDensity_empty : (∅ : Set ℕ).HasLogDensity 0 := by
  rw [hasLogDensity_iff_Icc_one]
  simp

lemma filter_sum_sub_le_prefix (S T : Set ℕ) (K₀ n : ℕ)
    (hST : ∀ k : ℕ, K₀ ≤ k → k ∈ S → k ∈ T) :
    (∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ∈ S), (k : ℝ)⁻¹) -
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ∈ T), (k : ℝ)⁻¹) ≤
      ∑ k ∈ Finset.Icc 1 K₀, (k : ℝ)⁻¹ := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  calc
    (∑ k ∈ Finset.Icc 1 n,
        ((if k ∈ S then (k : ℝ)⁻¹ else 0) - (if k ∈ T then (k : ℝ)⁻¹ else 0)))
        ≤ ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ≤ K₀), (k : ℝ)⁻¹ := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun k _ => ?_
            have hnn : (0 : ℝ) ≤ (k : ℝ)⁻¹ := by positivity
            by_cases hkK : k ≤ K₀
            · simp only [hkK, ↓reduceIte]
              by_cases hS : k ∈ S <;> by_cases hT : k ∈ T <;>
                simp only [hS, hT, ↓reduceIte] <;> linarith
            · simp only [hkK, ↓reduceIte]
              have hk_ge : K₀ ≤ k := by omega
              by_cases hS : k ∈ S
              · have hT : k ∈ T := hST k hk_ge hS
                simp only [hS, hT, ↓reduceIte]
                linarith
              · by_cases hT : k ∈ T <;> simp only [hS, hT, ↓reduceIte] <;> linarith
    _ ≤ ∑ k ∈ Finset.Icc 1 K₀, (k : ℝ)⁻¹ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => by positivity)
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          exact ⟨hk.1.1, hk.2⟩

theorem hasLogDensity_congr_eventually {A B : Set ℕ} {d : ℝ}
    (h : ∀ᶠ k : ℕ in atTop, k ∈ A ↔ k ∈ B) :
    A.HasLogDensity d ↔ B.HasLogDensity d := by
  suffices ∀ {S T : Set ℕ}, (∀ᶠ k : ℕ in atTop, k ∈ S ↔ k ∈ T) →
      S.HasLogDensity d → T.HasLogDensity d from
    ⟨this h, this (h.mono fun _ hk => hk.symm)⟩
  intro S T hST hS
  rw [hasLogDensity_iff_Icc_one] at hS ⊢
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hST
  let C₀ : ℝ := ∑ k ∈ Finset.Icc 1 K₀, (k : ℝ)⁻¹
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun n : ℕ => C₀ / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hlo : Tendsto (fun n : ℕ =>
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ∈ S), (k : ℝ)⁻¹) / Real.log n -
        C₀ / Real.log n) atTop (𝓝 d) := by
    simpa using hS.sub herr
  have hhi : Tendsto (fun n : ℕ =>
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ∈ S), (k : ℝ)⁻¹) / Real.log n +
        C₀ / Real.log n) atTop (𝓝 d) := by
    simpa using hS.add herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [← sub_div, div_le_div_iff_of_pos_right hlog_pos]
    have hsub := filter_sum_sub_le_prefix S T K₀ n (fun k hk hkS => (hK₀ k hk).mp hkS)
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [← add_div, div_le_div_iff_of_pos_right hlog_pos]
    have hsub := filter_sum_sub_le_prefix T S K₀ n (fun k hk hkT => (hK₀ k hk).mpr hkT)
    linarith

theorem hasLogDensity_compl {A : Set ℕ} {d : ℝ} (h : A.HasLogDensity d) :
    Aᶜ.HasLogDensity (1 - d) := by
  rw [hasLogDensity_iff_Icc_one] at h ⊢
  have hsub := harmonic_div_log_tendsto_one.sub h
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hpart :
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ∈ A), (k : ℝ)⁻¹) +
        (∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ∈ Aᶜ), (k : ℝ)⁻¹) =
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ A <;> simp [hk]
  rw [← sub_div, ← hpart, add_sub_cancel_left]
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ A <;> simp [hk]

theorem hasLogDensity_mono_eventually {A B : Set ℕ} {d₁ d₂ : ℝ}
    (hAB : ∀ᶠ k : ℕ in atTop, k ∈ A → k ∈ B)
    (hA : A.HasLogDensity d₁) (hB : B.HasLogDensity d₂) : d₁ ≤ d₂ := by
  rw [hasLogDensity_iff_Icc_one] at hA hB
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hAB
  let C₀ : ℝ := ∑ k ∈ Finset.Icc 1 K₀, (k : ℝ)⁻¹
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun n : ℕ => C₀ / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hB' : Tendsto (fun n : ℕ =>
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ∈ B), (k : ℝ)⁻¹) / Real.log n +
        C₀ / Real.log n) atTop (𝓝 d₂) := by
    simpa using hB.add herr
  refine le_of_tendsto_of_tendsto hA hB' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [← add_div, div_le_div_iff_of_pos_right hlog_pos]
  have hsub := filter_sum_sub_le_prefix A B K₀ n hK₀
  linarith

lemma sum_by_parts_Icc_two (c : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) :
    ∑ j ∈ Finset.Icc 2 N, c j / (j : ℝ) =
      (∑ j ∈ Finset.range (N + 1), c j) / (N : ℝ) -
      (∑ j ∈ Finset.range 2, c j) / 2 +
      ∑ j ∈ Finset.Icc 2 (N - 1),
        (∑ k ∈ Finset.range (j + 1), c k) / ((j : ℝ) * ((j : ℝ) + 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [Finset.sum_range_succ]
    ring
  | succ n hn ih =>
    have hIcc1 : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc2 : Finset.Icc 2 n = insert n (Finset.Icc 2 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc1, Finset.sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]
    rw [hIcc2, Finset.sum_insert (by simp; omega)]
    rw [Finset.sum_range_succ (n := n + 1)]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Proves the `proof_wanted` implication `Set.HasDensity.hasLogDensity`: natural density `d`
implies logarithmic density `d` via discrete Abel summation of the centered indicator sequence. -/
theorem hasLogDensity_of_hasDensity {S : Set ℕ} {d : ℝ} (hS : S.HasDensity d) :
    S.HasLogDensity d := by
  let c : ℕ → ℝ := fun j => (if j ∈ S then (1 : ℝ) else 0) - d
  let C : ℕ → ℝ := fun m => ∑ j ∈ Finset.range m, c j
  have hCt : Tendsto (fun m : ℕ => C m / (m : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => S.partialDensity Set.univ m - d) atTop (𝓝 0) := by
      simpa using hS.sub (tendsto_const_nhds (x := d))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hIio : (Set.Iio m : Set ℕ) = ↑(Finset.range m) := by
      ext k; simp [Set.mem_Iio]
    have hden : ((Set.univ ∩ Set.Iio m).ncard : ℝ) = (m : ℝ) := by
      rw [Set.univ_inter, hIio, Set.ncard_coe_finset, Finset.card_range]
    have hnum : (((S ∩ Set.univ) ∩ Set.Iio m).ncard : ℝ) =
        ∑ j ∈ Finset.range m, (if j ∈ S then (1 : ℝ) else 0) := by
      rw [Set.inter_univ, hIio]
      have hset : S ∩ ↑(Finset.range m) = ↑((Finset.range m).filter (fun j => j ∈ S)) := by
        ext k; simp [and_comm]
      rw [hset, Set.ncard_coe_finset, Finset.card_filter]
      push_cast
      rfl
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    dsimp only [C, c]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [Set.partialDensity, hden, hnum]
    field_simp [hm0]
  have hAbel_zero :
      Tendsto (fun N : ℕ => (∑ j ∈ Finset.Icc 2 N, c j / (j : ℝ)) / Real.log N) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hCt) (ε / 4) (by positivity)
    let M : ℕ := max M₀ 2
    have hM2 : 2 ≤ M := le_max_right _ _
    have hCM : ∀ m ≥ M, |C m| ≤ (ε / 4) * (m : ℝ) := by
      intro m hm
      have hdist := hM₀ m (le_trans (le_max_left _ _) hm)
      have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hmpos] at hdist
      exact (div_le_iff₀ hmpos).mp hdist.le
    let K₀ : ℝ := |C 2| / 2 +
      ∑ j ∈ Finset.Icc 2 (M - 1), |C (j + 1)| / ((j : ℝ) * ((j : ℝ) + 1))
    have hlogTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      ((Filter.tendsto_atTop.mp hlogTop) (max 1 ((ε / 2 + K₀) / (ε / 2) + 1)))
    refine ⟨max M (max N₀ 3), fun N hN => ?_⟩
    have hNM : M ≤ N := le_trans (le_max_left _ _) hN
    have hN2 : 2 ≤ N := le_trans hM2 hNM
    have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
    have hlogN : max 1 ((ε / 2 + K₀) / (ε / 2) + 1) ≤ Real.log (N : ℝ) := hN₀ N hN0
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hlogN)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hlog_pos]
    have hparts := sum_by_parts_Icc_two c N hN2
    have hlead : |C (N + 1)| / (N : ℝ) ≤ ε / 2 := by
      have h1 := hCM (N + 1) (by omega)
      have hNpos : (0 : ℝ) < N := by positivity
      rw [div_le_iff₀ hNpos]
      have h2 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        push_cast
        have : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
        linarith
      nlinarith
    have hsplit : Finset.Icc 2 (N - 1) = Finset.Icc 2 (M - 1) ∪ Finset.Icc M (N - 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 2 (M - 1)) (Finset.Icc M (N - 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
    have htail : ∑ j ∈ Finset.Icc M (N - 1), |C (j + 1)| / ((j : ℝ) * ((j : ℝ) + 1)) ≤
        (ε / 4) * Real.log (N : ℝ) := by
      calc
        ∑ j ∈ Finset.Icc M (N - 1), |C (j + 1)| / ((j : ℝ) * ((j : ℝ) + 1))
            ≤ ∑ j ∈ Finset.Icc M (N - 1), (ε / 4) * (j : ℝ)⁻¹ := by
                refine Finset.sum_le_sum fun j hj => ?_
                simp only [Finset.mem_Icc] at hj
                have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
                have hj1pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
                have hCj := hCM (j + 1) (by omega)
                rw [div_le_iff₀ (mul_pos hjpos hj1pos)]
                have : (ε / 4) * (j : ℝ)⁻¹ * ((j : ℝ) * ((j : ℝ) + 1)) =
                    (ε / 4) * ((j + 1 : ℕ) : ℝ) := by
                  push_cast; field_simp
                linarith
        _ = (ε / 4) * ∑ j ∈ Finset.Icc M (N - 1), (j : ℝ)⁻¹ := by rw [← Finset.mul_sum]
        _ ≤ (ε / 4) * ∑ j ∈ Finset.Icc 2 N, (j : ℝ)⁻¹ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => by positivity
              intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        _ ≤ (ε / 4) * Real.log (N : ℝ) :=
              mul_le_mul_of_nonneg_left (sum_inv_Icc_two_le_log N) (by positivity)
    have habs_ub : |∑ j ∈ Finset.Icc 2 N, c j / (j : ℝ)| ≤
        ε / 2 + K₀ + (ε / 4) * Real.log (N : ℝ) := by
      rw [hparts]
      change |C (N + 1) / (N : ℝ) - C 2 / 2 +
        ∑ j ∈ Finset.Icc 2 (N - 1), C (j + 1) / ((j : ℝ) * ((j : ℝ) + 1))| ≤ _
      have tri1 := abs_add_le (C (N + 1) / (N : ℝ) - C 2 / 2)
        (∑ j ∈ Finset.Icc 2 (N - 1), C (j + 1) / ((j : ℝ) * ((j : ℝ) + 1)))
      have tri2 := abs_sub (C (N + 1) / (N : ℝ)) (C 2 / 2)
      have tri3 := Finset.abs_sum_le_sum_abs
        (fun j : ℕ => C (j + 1) / ((j : ℝ) * ((j : ℝ) + 1))) (Finset.Icc 2 (N - 1))
      have habs_sum :
          ∑ j ∈ Finset.Icc 2 (N - 1), |C (j + 1) / ((j : ℝ) * ((j : ℝ) + 1))| =
            ∑ j ∈ Finset.Icc 2 (M - 1), |C (j + 1)| / ((j : ℝ) * ((j : ℝ) + 1)) +
              ∑ j ∈ Finset.Icc M (N - 1), |C (j + 1)| / ((j : ℝ) * ((j : ℝ) + 1)) := by
        have hcongr : ∑ j ∈ Finset.Icc 2 (N - 1), |C (j + 1) / ((j : ℝ) * ((j : ℝ) + 1))| =
            ∑ j ∈ Finset.Icc 2 (N - 1), |C (j + 1)| / ((j : ℝ) * ((j : ℝ) + 1)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          obtain ⟨hj2, _⟩ := Finset.mem_Icc.mp hj
          have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
          have hjpos : (0 : ℝ) < (j : ℝ) * ((j : ℝ) + 1) := by positivity
          rw [abs_div, abs_of_pos hjpos]
        rw [hcongr, hsplit, Finset.sum_union hdisj]
      have hNpos : (0 : ℝ) < N := by positivity
      rw [abs_div, abs_of_pos hNpos, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at tri2
      dsimp only [K₀]
      linarith
    have hconst : (ε / 2 + K₀) / Real.log (N : ℝ) < ε / 2 := by
      have hbound : (ε / 2 + K₀) / (ε / 2) + 1 ≤ Real.log (N : ℝ) :=
        le_trans (le_max_right _ _) hlogN
      have hstrict : (ε / 2 + K₀) / (ε / 2) < Real.log (N : ℝ) := by linarith
      rw [div_lt_iff₀ hlog_pos]
      have := (div_lt_iff₀ (show 0 < ε / 2 by positivity)).mp hstrict
      linarith
    have hdiv : |∑ j ∈ Finset.Icc 2 N, c j / (j : ℝ)| / Real.log (N : ℝ) ≤
        (ε / 2 + K₀) / Real.log (N : ℝ) + ε / 4 := by
      rw [div_le_iff₀ hlog_pos]
      have : ((ε / 2 + K₀) / Real.log (N : ℝ) + ε / 4) * Real.log (N : ℝ) =
          ε / 2 + K₀ + (ε / 4) * Real.log (N : ℝ) := by field_simp
      linarith
    linarith
  rw [hasLogDensity_iff_Icc_one]
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc1 : Tendsto (fun N : ℕ => c 1 / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hcomb : Tendsto (fun N : ℕ =>
      c 1 / Real.log (N : ℝ) +
        (∑ j ∈ Finset.Icc 2 N, c j / (j : ℝ)) / Real.log (N : ℝ) +
        d * ((∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹) / Real.log (N : ℝ)))
      atTop (𝓝 (0 + 0 + d * 1)) :=
    (hc1.add hAbel_zero).add (harmonic_div_log_tendsto_one.const_mul d)
  rw [zero_add, zero_add, mul_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum_c : c 1 + ∑ j ∈ Finset.Icc 2 N, c j / (j : ℝ) +
      d * ∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹ =
      ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j ∈ S), (j : ℝ)⁻¹ := by
    have h1 : c 1 + ∑ j ∈ Finset.Icc 2 N, c j / (j : ℝ) =
        ∑ j ∈ Finset.Icc 1 N, c j / (j : ℝ) := by
      rw [hIcc, Finset.sum_insert (by simp)]
      simp
    rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [c]
    by_cases hj : j ∈ S
    · simp [hj, div_eq_mul_inv]; ring
    · simp [hj, div_eq_mul_inv]
  rw [← add_div, mul_div_assoc', ← add_div, hsum_c]

/- ### Section 2: Logarithmic Slutsky transfer and Markov tail bounds -/

/-- **Logarithmic Slutsky / continuity transfer theorem**: if `E n - X n → μ` as `n → ∞` and the
tail sets `{n | t < X n}` admit logarithmic densities `G t` continuous at `-μ`, then `{n | 0 < E n}`
has logarithmic density `G (-μ)`. -/
theorem hasLogDensity_pos_of_shift_tendsto
    {E X : ℕ → ℝ} {G : ℝ → ℝ} {μ : ℝ}
    (hShift : Tendsto (fun n : ℕ => E n - X n) atTop (𝓝 μ))
    (hCont : ContinuousAt G (-μ))
    (hTail : ∀ t : ℝ, Set.HasLogDensity {n : ℕ | t < X n} (G t)) :
    Set.HasLogDensity {n : ℕ | 0 < E n} (G (-μ)) := by
  rw [hasLogDensity_iff_Icc_one, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hG_δ⟩ := (Metric.continuousAt_iff.mp hCont) (ε / 2) (by positivity)
  let η : ℝ := δ / 2
  have hη_pos : 0 < η := by positivity
  have hG_plus : |G (-μ + η) - G (-μ)| < ε / 2 := by
    have hd : dist (-μ + η) (-μ) < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]
      dsimp only [η]; linarith
    simpa [Real.dist_eq] using hG_δ hd
  have hG_minus : |G (-μ - η) - G (-μ)| < ε / 2 := by
    have hd : dist (-μ - η) (-μ) < δ := by
      rw [Real.dist_eq, show -μ - η - (-μ) = -η by ring, abs_neg, abs_of_pos hη_pos]
      dsimp only [η]; linarith
    simpa [Real.dist_eq] using hG_δ hd
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hShift) η hη_pos
  have hincl_lo : ∀ k : ℕ, K₀ ≤ k → k ∈ {n : ℕ | -μ + η < X n} → k ∈ {n : ℕ | 0 < E n} := by
    intro k hk hkX
    have hdist := hK₀ k hk
    rw [Real.dist_eq] at hdist
    have hlo := (abs_lt.mp hdist).1
    change -μ + η < X k at hkX
    change 0 < E k
    linarith
  have hincl_hi : ∀ k : ℕ, K₀ ≤ k → k ∈ {n : ℕ | 0 < E n} → k ∈ {n : ℕ | -μ - η < X n} := by
    intro k hk hkE
    have hdist := hK₀ k hk
    rw [Real.dist_eq] at hdist
    have hhi := (abs_lt.mp hdist).2
    change 0 < E k at hkE
    change -μ - η < X k
    linarith
  let C₀ : ℝ := ∑ k ∈ Finset.Icc 1 K₀, (k : ℝ)⁻¹
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun n : ℕ => C₀ / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp herr) (ε / 4) (by positivity)
  have hTail_plus := (hasLogDensity_iff_Icc_one _ _).mp (hTail (-μ + η))
  have hTail_minus := (hasLogDensity_iff_Icc_one _ _).mp (hTail (-μ - η))
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hTail_plus) (ε / 4) (by positivity)
  obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp hTail_minus) (ε / 4) (by positivity)
  refine ⟨max 2 (max N₁ (max N₂ N₃)), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnN1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnN2 : N₂ ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hnN3 : N₃ ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hC0_nn : 0 ≤ C₀ := Finset.sum_nonneg fun k _ => by positivity
  have herr_n := hN₁ n hnN1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC0_nn hlog_pos.le)] at herr_n
  have hp_n := hN₂ n hnN2
  have hm_n := hN₃ n hnN3
  rw [Real.dist_eq] at hp_n hm_n ⊢
  have hsub_lo := div_le_div_of_nonneg_right
    (filter_sum_sub_le_prefix {m : ℕ | -μ + η < X m} {m : ℕ | 0 < E m} K₀ n hincl_lo) hlog_pos.le
  have hsub_hi := div_le_div_of_nonneg_right
    (filter_sum_sub_le_prefix {m : ℕ | 0 < E m} {m : ℕ | -μ - η < X m} K₀ n hincl_hi) hlog_pos.le
  rw [sub_div] at hsub_lo hsub_hi
  have hp_bounds := abs_lt.mp hp_n
  have hm_bounds := abs_lt.mp hm_n
  have hGp_bounds := abs_lt.mp hG_plus
  have hGm_bounds := abs_lt.mp hG_minus
  rw [abs_lt]
  constructor <;> linarith

/-- **Logarithmic Markov second-moment tail bound**: if `(1 / log N) ∑_{2 ≤ k ≤ N} X(k)^2 / k ≤ σsq`
eventually, then the logarithmic density `g` of `{n | 1 < X n}` satisfies `g ≤ σsq`. -/
theorem logDensity_tail_le_of_second_moment
    {X : ℕ → ℝ} {g σsq : ℝ}
    (hDens : Set.HasLogDensity {n : ℕ | 1 < X n} g)
    (hMom : ∀ᶠ N : ℕ in atTop,
      ∑ k ∈ Finset.Icc 2 N, (k : ℝ)⁻¹ * (X k) ^ 2 ≤ σsq * Real.log N) :
    g ≤ σsq := by
  rw [hasLogDensity_iff_Icc_one] at hDens
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun N : ℕ => 1 / Real.log (N : ℝ) + σsq) atTop (𝓝 σsq) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog_top).add_const σsq
  refine le_of_tendsto_of_tendsto hDens hupper ?_
  filter_upwards [hMom, eventually_ge_atTop 2] with N hMN hN2
  have hlog_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hterm1 :
      ∑ k ∈ (Finset.Icc 1 N).filter (fun k => 1 < X k), (k : ℝ)⁻¹ ≤
        1 + ∑ k ∈ (Finset.Icc 2 N).filter (fun k => 1 < X k), (k : ℝ)⁻¹ := by
    rw [hIcc, Finset.filter_insert]
    split_ifs
    · rw [Finset.sum_insert (by simp)]
      simp
    · linarith [Finset.sum_nonneg (s := (Finset.Icc 2 N).filter (fun k => 1 < X k))
        (f := fun k : ℕ => (k : ℝ)⁻¹) (fun k _ => by positivity)]
  have hmarkov :
      ∑ k ∈ (Finset.Icc 2 N).filter (fun k => 1 < X k), (k : ℝ)⁻¹ ≤
        ∑ k ∈ Finset.Icc 2 N, (k : ℝ)⁻¹ * (X k) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hkX
    · have hsq : (1 : ℝ) ≤ (X k) ^ 2 := by nlinarith
      calc
        (k : ℝ)⁻¹ = (k : ℝ)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (k : ℝ)⁻¹ * (X k) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    · positivity
  have htot : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => 1 < X k), (k : ℝ)⁻¹ ≤
      1 + σsq * Real.log (N : ℝ) := by
    linarith
  calc
    (∑ k ∈ (Finset.Icc 1 N).filter (fun k => 1 < X k), (k : ℝ)⁻¹) / Real.log (N : ℝ)
        ≤ (1 + σsq * Real.log (N : ℝ)) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right htot hlog_pos.le
    _ = 1 / Real.log (N : ℝ) + σsq := by
          rw [add_div, mul_div_cancel_right₀ σsq hlog_pos.ne']

/-- If `{n | 1 < X n}` has logarithmic density `g` and reaches weighted harmonic mass at least
`η * log N` along arbitrarily large scales `N`, then `η ≤ g` (so `0 < g` whenever `0 < η`). -/
theorem logDensity_pos_of_upper_excursion
    {X : ℕ → ℝ} {g η : ℝ}
    (hDens : Set.HasLogDensity {n : ℕ | 1 < X n} g)
    (hη : 0 < η)
    (hEx : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
      η * Real.log N ≤ ∑ k ∈ (Finset.Icc 2 N).filter (fun k => 1 < X k), (k : ℝ)⁻¹) :
    0 < g := by
  suffices η ≤ g by linarith
  by_contra! hlt
  rw [hasLogDensity_iff_Icc_one] at hDens
  have hev := hDens.eventually (gt_mem_nhds hlt)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨N, hNM, hN_ex⟩ := hEx (max M₀ 2)
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hNM
  have hNM0 : M₀ ≤ N := le_trans (le_max_left _ _) hNM
  have hlog_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hstrict := hM₀ N hNM0
  have hsub : ∑ k ∈ (Finset.Icc 2 N).filter (fun k => 1 < X k), (k : ℝ)⁻¹ ≤
      ∑ k ∈ (Finset.Icc 1 N).filter (fun k => 1 < X k), (k : ℝ)⁻¹ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => by positivity)
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    exact ⟨⟨by omega, hk.1.2⟩, hk.2⟩
  have h1 : (∑ k ∈ (Finset.Icc 1 N).filter (fun k => 1 < X k), (k : ℝ)⁻¹) <
      η * Real.log (N : ℝ) := (div_lt_iff₀ hlog_pos).mp hstrict
  linarith

/- ### Section 3: Prime-power race decomposition and unconditional Chebyshev shift window -/

lemma leadSet_eventually_iff_pos :
    ∀ᶠ n : ℕ in atTop,
      n ∈ ChebyshevBias.chebyshevModFourLeadSet ↔
        0 < (Real.log n / Real.sqrt n) *
          ((n.primeCountingMod 4 3 : ℝ) - n.primeCountingMod 4 1) := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hscale_pos : 0 < Real.log (n : ℝ) / Real.sqrt (n : ℝ) :=
    div_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
      (Real.sqrt_pos.mpr (by positivity))
  rw [mul_pos_iff_of_pos_left hscale_pos, sub_pos]
  change n.primeCountingMod 4 1 < n.primeCountingMod 4 3 ↔
    (n.primeCountingMod 4 1 : ℝ) < (n.primeCountingMod 4 3 : ℝ)
  exact Nat.cast_lt.symm

/-- Exact prime-power decomposition modulo `4`: separates ordinary primes (`a = 1`), odd prime
squares (`a = 2`), and higher prime powers (`a ≥ 3`). -/
theorem weighted_prime_power_race (n : ℕ) :
    let layer (a : ℕ) := ∑ p ∈ (Nat.primesLE n).filter (fun p => p ^ a ≤ n),
      (ZMod.χ₄ (p : ZMod 4) : ℝ) ^ a / (a : ℝ)
    let J := ∑ j ∈ Finset.range (Nat.log 2 n), layer (j + 1)
    let oddSquares := (Nat.primesLE n.sqrt).filter (fun p => p % 2 = 1)
    |J - ((n.primeCountingMod 4 1 : ℝ) - n.primeCountingMod 4 3) - (oddSquares.card : ℝ) / 2| ≤
      (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * (Nat.log 2 n : ℝ) := by
  let S (a : ℕ) := (Nat.primesLE n).filter fun p => p ^ a ≤ n
  let w (a : ℕ) := ∑ p ∈ S a, (ZMod.χ₄ (p : ZMod 4) : ℝ) ^ a / (a : ℝ)
  let L := Nat.log 2 n
  let U := (Nat.primesLE n.sqrt).filter fun p => p % 2 = 1
  let R := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  change |(∑ j ∈ Finset.range L, w (j + 1)) -
    ((n.primeCountingMod 4 1 : ℝ) - n.primeCountingMod 4 3) - (U.card : ℝ) / 2| ≤ (R : ℝ) * L
  have hχ (p : ℕ) : (ZMod.χ₄ (p : ZMod 4) : ℝ) =
      (if p % 4 = 1 then 1 else 0) - (if p % 4 = 3 then 1 else 0) := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> norm_num <;> omega
  have hcount (r : ℕ) : (n.primeCountingMod 4 (r : ZMod 4) : ℝ) =
      ∑ p ∈ Nat.primesLE n, if p % 4 = r % 4 then (1 : ℝ) else 0 := by
    rw [Nat.primeCountingMod_natCast_eq_card_filter_mod,
      Nat.primesLE_eq_filter_Icc_one, Finset.sum_boole, Finset.filter_filter]
  have h₁ : w 1 = (n.primeCountingMod 4 1 : ℝ) - n.primeCountingMod 4 3 := by
    have hs : S 1 = Nat.primesLE n := by
      ext p; simp [S, Nat.mem_primesLE]; tauto
    have hc₁ := hcount 1
    have hc₃ := hcount 3
    norm_num at hc₁ hc₃
    simp only [w, hs, pow_one, Nat.cast_one, div_one, hχ, Finset.sum_sub_distrib]
    rw [hc₁, hc₃]
    simp
  have h₂ : w 2 = (U.card : ℝ) / 2 := by
    have hs : S 2 = Nat.primesLE n.sqrt := by
      ext p
      simp only [S, Finset.mem_filter, Nat.mem_primesLE, Nat.le_sqrt']
      constructor
      · rintro ⟨⟨_, hprime⟩, hpow⟩; exact ⟨hpow, hprime⟩
      · rintro ⟨hpow, hprime⟩
        exact ⟨⟨(Nat.le_sqrt'.mpr hpow).trans (Nat.sqrt_le_self n), hprime⟩, hpow⟩
    dsimp only [w, U]
    rw [hs, ← Finset.sum_div]
    congr 1
    rw [← Finset.sum_boole (R := ℝ)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hχ]
    split_ifs <;> norm_num <;> omega
  have vanish (a : ℕ) (ha : L < a) : w a = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hp, hpow⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hprime⟩ := Nat.mem_primesLE.mp hp
    have hh := Nat.le_log_of_pow_le (by decide : 1 < 2)
      ((Nat.pow_le_pow_left hprime.two_le a).trans hpow)
    exact (not_lt_of_ge hh ha).elim
  have splitSum : (∑ j ∈ Finset.range L, w (j + 1)) =
      w 1 + w 2 + ∑ j ∈ Finset.range L, w (2 + j + 1) := by
    calc
      _ = ∑ j ∈ Finset.range (L + 2), w (j + 1) := by
        rw [Finset.sum_range_add]
        have hz : ∑ j ∈ Finset.range 2, w (L + j + 1) = 0 :=
          Finset.sum_eq_zero fun j _ => vanish _ (by omega)
        rw [hz, add_zero]
      _ = _ := by
        rw [Nat.add_comm L 2, Finset.sum_range_add]
        simp [Finset.sum_range_succ]
  have tail (a : ℕ) (ha : 3 ≤ a) : |w a| ≤ (R : ℝ) := by
    have hsize : (S a).card ≤ R := by
      calc
        (S a).card ≤ (Finset.Icc 1 R).card := by
          apply Finset.card_le_card
          intro p hp
          obtain ⟨hp, hpow⟩ := Finset.mem_filter.mp hp
          obtain ⟨_, prime⟩ := Nat.mem_primesLE.mp hp
          have cube : p ^ 3 ≤ n := (Nat.pow_le_pow_right prime.pos ha).trans hpow
          have hc : (p : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast cube
          have hc' := Real.rpow_le_rpow (by positivity) hc (by norm_num : 0 ≤ (1 / 3 : ℝ))
          rw [← Real.rpow_natCast_mul (by positivity)] at hc'
          norm_num at hc'
          exact Finset.mem_Icc.mpr ⟨prime.one_le, (Nat.le_floor_iff (by positivity)).2 hc'⟩
        _ = R := by simp
    calc
      |w a| ≤ ∑ p ∈ S a, |(ZMod.χ₄ (p : ZMod 4) : ℝ) ^ a / (a : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S a, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hz : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
        rw [abs_div, abs_pow, abs_of_pos hz, div_le_iff₀ hz, one_mul]
        have hh : |(ZMod.χ₄ (p : ZMod 4) : ℝ)| ≤ 1 := by
          rw [hχ]; split_ifs <;> norm_num
        have ht := pow_le_pow_left₀ (abs_nonneg _) hh a
        simpa using ht.trans
          (by simpa using (show (1 : ℝ) ≤ a by exact_mod_cast (show 1 ≤ a by omega)))
      _ ≤ (R : ℝ) := by simpa using (show ((S a).card : ℝ) ≤ R by exact_mod_cast hsize)
  rw [splitSum, ← h₁, ← h₂]
  have he : w 1 + w 2 + ∑ j ∈ Finset.range L, w (2 + j + 1) - w 1 - w 2 =
      ∑ j ∈ Finset.range L, w (2 + j + 1) := by abel
  rw [he]
  calc
    _ ≤ ∑ j ∈ Finset.range L, |w (2 + j + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range L, (R : ℝ) := Finset.sum_le_sum fun j _ => tail _ (by omega)
    _ = (R : ℝ) * L := by simp [mul_comm]

lemma odd_primes_sqrt_card_eq {n : ℕ} (hn : 4 ≤ n) :
    (((Nat.primesLE n.sqrt).filter (fun p => p % 2 = 1)).card : ℝ) =
      (n.sqrt.primeCounting : ℝ) - 1 := by
  have h2_le : 2 ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
  have h2_mem : 2 ∈ Nat.primesLE n.sqrt := Nat.mem_primesLE.mpr ⟨h2_le, Nat.prime_two⟩
  have hfilter_eq :
      (Nat.primesLE n.sqrt).filter (fun p => p % 2 = 1) = (Nat.primesLE n.sqrt).erase 2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hp_le, hp_pr⟩, hp_odd⟩
      exact ⟨by omega, hp_le, hp_pr⟩
    · rintro ⟨hp_ne2, hp_le, hp_pr⟩
      refine ⟨⟨hp_le, hp_pr⟩, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
      · exfalso
        rcases (Nat.dvd_prime hp_pr).mp (Nat.dvd_of_mod_eq_zero h0) with h21 | h2p
        · omega
        · exact hp_ne2 h2p.symm
      · exact h1
  have hcard : ((Nat.primesLE n.sqrt).filter (fun p => p % 2 = 1)).card + 1 =
      n.sqrt.primeCounting := by
    rw [hfilter_eq, Finset.card_erase_add_one h2_mem, Nat.primesLE_card_eq_primeCounting]
  have hcast : (((Nat.primesLE n.sqrt).filter (fun p => p % 2 = 1)).card : ℝ) + 1 =
      (n.sqrt.primeCounting : ℝ) := by exact_mod_cast hcard
  linarith

theorem higher_power_tail_tendsto_zero :
    Tendsto (fun n : ℕ =>
      (Real.log n / Real.sqrt n) * ((⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * (Nat.log 2 n : ℝ)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 6)).bound
      (mul_pos (half_pos hε) hl2))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ht
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hbn := hN₀ n hn0
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hp3 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have h16 : 0 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by positivity
  change ‖Real.log (n : ℝ) ^ (2 : ℝ)‖ ≤ (ε / 2 * Real.log 2) * ‖(n : ℝ) ^ (1 / 6 : ℝ)‖ at hbn
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg h16] at hbn
  have hlog := Real.natLog_le_logb n 2
  rw [Real.logb] at hlog
  push_cast at hlog
  rw [le_div_iff₀ hl2] at hlog
  have hprod : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = Real.sqrt (n : ℝ) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < n),
      show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hf : (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le hp3
  have hbound1 :
      (n : ℝ) ^ (1 / 3 : ℝ) * (Nat.log 2 n : ℝ) ≤ (ε / 2) * (Real.sqrt (n : ℝ) / Real.log (n : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hl]
    apply (mul_le_mul_iff_left₀ hl2).mp
    nlinarith [mul_le_mul_of_nonneg_right hbn hp3,
      mul_le_mul_of_nonneg_right hlog (mul_nonneg hp3 hl.le), hprod,
      congrArg (fun x : ℝ => (ε / 2) * Real.log 2 * x) hprod]
  have hbound2 :
      (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * (Nat.log 2 n : ℝ) ≤
        (ε / 2) * (Real.sqrt (n : ℝ) / Real.log (n : ℝ)) :=
    (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)).trans hbound1
  have hnn : 0 ≤ (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
      ((⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * (Nat.log 2 n : ℝ)) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hmul := mul_le_mul_of_nonneg_left hbound2 (div_nonneg hl.le hs.le)
  have hsimp : (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
      ((ε / 2) * (Real.sqrt (n : ℝ) / Real.log (n : ℝ))) = ε / 2 := by
    field_simp [hl.ne', hs.ne']
  linarith

lemma tendsto_nat_sqrt_atTop : Tendsto Nat.sqrt atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  filter_upwards [eventually_ge_atTop (M ^ 2)] with n hn
  exact Nat.le_sqrt'.mpr hn

lemma log_div_sqrt_tendsto_zero :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ht := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1 / 2)).bound hε)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ht
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hbn := hN₀ n hn0
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  change ‖Real.log (n : ℝ) ^ (1 : ℝ)‖ ≤ ε * ‖(n : ℝ) ^ (1 / 2 : ℝ)‖ at hbn
  rw [Real.rpow_one, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg hl.le,
    Real.norm_of_nonneg hs.le] at hbn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hdiv : Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ)) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

lemma nat_sqrt_bounds {n : ℕ} :
    (n.sqrt : ℝ) ≤ Real.sqrt (n : ℝ) ∧ Real.sqrt (n : ℝ) < (n.sqrt : ℝ) + 1 := by
  have hlo_nat : n.sqrt ^ 2 ≤ n := Nat.le_sqrt'.mp le_rfl
  have hhi_nat : n < (n.sqrt + 1) ^ 2 := by
    by_contra! hge
    have := Nat.le_sqrt'.mpr hge
    omega
  have hlo_r : ((n.sqrt : ℝ)) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hlo_nat
  have hhi_r : (n : ℝ) < ((n.sqrt : ℝ) + 1) ^ 2 := by exact_mod_cast hhi_nat
  have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hs_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg (n : ℝ)
  have hns_nn : 0 ≤ (n.sqrt : ℝ) := Nat.cast_nonneg n.sqrt
  constructor <;> nlinarith

/-- **Unconditional Chebyshev shift window**: without assuming PNT, GRH, or LI, Mathlib's
unconditional Chebyshev bounds (`Chebyshev.pi_ge` and `Chebyshev.eventually_primeCounting_le`)
prove that the prime-square shift `E(n) - X(n)` eventually lies inside `[(log 2) / 4, 4]`. -/
theorem unconditional_shift_bounds :
    let P4 : ℕ → ℝ := fun n =>
      ∑ j ∈ Finset.range (Nat.log 2 n),
        ∑ p ∈ (Nat.primesLE n).filter (fun p => p ^ (j + 1) ≤ n),
          (ZMod.χ₄ (p : ZMod 4) : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)
    let E : ℕ → ℝ := fun n =>
      (Real.log n / Real.sqrt n) * ((n.primeCountingMod 4 3 : ℝ) - n.primeCountingMod 4 1)
    let X : ℕ → ℝ := fun n => -(Real.log n / Real.sqrt n) * P4 n
    ∀ᶠ n : ℕ in atTop, Real.log 2 / 4 ≤ E n - X n ∧ E n - X n ≤ 4 := by
  intro P4 E X
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4_le : Real.log 4 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hr : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hp_ub := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  have hsucc_top : Tendsto (fun n : ℕ => ((n.sqrt + 1 : ℕ) : ℝ)) atTop atTop := by
    refine ((tendsto_natCast_atTop_atTop.comp tendsto_nat_sqrt_atTop).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).congr fun n => ?_
    push_cast
    rfl
  have hlog_succ := hsucc_top.eventually
    ((isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1)).bound
      (show 0 < Real.log 2 / 4 by positivity))
  have hR_small := higher_power_tail_tendsto_zero.eventually
    (gt_mem_nhds (show 0 < min (Real.log 2 / 16) (1 / 2) by positivity))
  have hone_small := log_div_sqrt_tendsto_zero.eventually
    (gt_mem_nhds (show 0 < Real.log 2 / 16 by positivity))
  filter_upwards [hp_ub, hlog_succ, hR_small, hone_small, eventually_ge_atTop 16] with
    n hp hls hR h1s hn16
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hs4 : 4 ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hs_real4 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hlo := (nat_sqrt_bounds (n := n)).1
    have : (4 : ℝ) ≤ (n.sqrt : ℝ) := by exact_mod_cast hs4
    linarith
  have hns_ge_34 : (3 / 4 : ℝ) * Real.sqrt (n : ℝ) ≤ (n.sqrt : ℝ) := by
    have hhi := (nat_sqrt_bounds (n := n)).2
    linarith
  have hrace := weighted_prime_power_race n
  let Q := (Nat.primesLE n.sqrt).filter (fun p => p % 2 = 1)
  change |P4 n - ((n.primeCountingMod 4 1 : ℝ) - n.primeCountingMod 4 3) - (Q.card : ℝ) / 2| ≤
    (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * (Nat.log 2 n : ℝ) at hrace
  have hdiff_id : E n - X n =
      (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
        (P4 n - ((n.primeCountingMod 4 1 : ℝ) - n.primeCountingMod 4 3)) := by
    dsimp only [E, X]
    ring
  have herr_abs :
      |(E n - X n) - (Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ))) * (Q.card : ℝ)| ≤
        (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
          ((⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * (Nat.log 2 n : ℝ)) := by
    have hrew : (E n - X n) - (Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ))) * (Q.card : ℝ) =
        (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
          (P4 n - ((n.primeCountingMod 4 1 : ℝ) - n.primeCountingMod 4 3) - (Q.card : ℝ) / 2) := by
      rw [hdiff_id]; ring
    rw [hrew, abs_mul, abs_of_pos (div_pos hl hs)]
    exact mul_le_mul_of_nonneg_left hrace (by positivity)
  have hQ_eq : (Q.card : ℝ) = (n.sqrt.primeCounting : ℝ) - 1 :=
    odd_primes_sqrt_card_eq (by omega)
  -- Upper bound `E n - X n ≤ 4`:
  have hub_Q : (Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ))) * (Q.card : ℝ) ≤ 3 := by
    change (Nat.primeCounting ⌊Real.sqrt (n : ℝ)⌋₊ : ℝ) ≤
      (Real.log 4 + 1) * Real.sqrt (n : ℝ) / Real.log (Real.sqrt (n : ℝ)) at hp
    rw [Real.nat_floor_real_sqrt_eq_nat_sqrt, Real.log_sqrt (Nat.cast_nonneg n)] at hp
    have hh := (le_div_iff₀ (half_pos hl)).mp hp
    have hpc_ub : (Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ))) * (n.sqrt.primeCounting : ℝ) ≤ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hQ_le : (Q.card : ℝ) ≤ (n.sqrt.primeCounting : ℝ) := by linarith
    exact (mul_le_mul_of_nonneg_left hQ_le (by positivity)).trans hpc_ub
  -- Lower bound `Real.log 2 / 4 ≤ E n - X n` via `Chebyshev.pi_ge`:
  have hlb_Q : (3 / 8 : ℝ) * Real.log 2 - Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ)) ≤
      (Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ))) * (Q.card : ℝ) := by
    have hpi_ge := Chebyshev.pi_ge n.sqrt
    have hls_pos : 0 < Real.log ((n.sqrt + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n.sqrt + 1 by omega))
    change ‖Real.log ((n.sqrt + 1 : ℕ) : ℝ) ^ (1 : ℝ)‖ ≤
      (Real.log 2 / 4) * ‖((n.sqrt + 1 : ℕ) : ℝ) ^ (1 : ℝ)‖ at hls
    rw [Real.rpow_one, Real.rpow_one, Real.norm_of_nonneg hls_pos.le,
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at hls
    have hcast_s1 : ((n.sqrt + 1 : ℕ) : ℝ) = (n.sqrt : ℝ) + 1 := by push_cast; ring
    rw [hcast_s1] at hls
    have hs1_le_2s : (n.sqrt : ℝ) + 1 ≤ 2 * (n.sqrt : ℝ) := by
      have : (4 : ℝ) ≤ (n.sqrt : ℝ) := by exact_mod_cast hs4
      linarith
    have hnum_ge : (Real.log 2 / 2) * (n.sqrt : ℝ) ≤
        (n.sqrt : ℝ) * Real.log 2 - Real.log ((n.sqrt : ℝ) + 1) := by
      nlinarith
    have hlog_s_pos : 0 < Real.log (n.sqrt : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n.sqrt by omega))
    have hlog_s_le : Real.log (n.sqrt : ℝ) ≤ Real.log (n : ℝ) / 2 := by
      have h1 : Real.log (n.sqrt : ℝ) ≤ Real.log (Real.sqrt (n : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (show 0 < n.sqrt by omega)) (nat_sqrt_bounds (n := n)).1
      rwa [Real.log_sqrt (Nat.cast_nonneg n)] at h1
    have hpi_ge2 : Real.log 2 * ((n.sqrt : ℝ) / Real.log (n : ℝ)) ≤ (n.sqrt.primeCounting : ℝ) := by
      have hstep1 : ((Real.log 2 / 2) * (n.sqrt : ℝ)) / (Real.log (n : ℝ) / 2) ≤
          ((n.sqrt : ℝ) * Real.log 2 - Real.log ((n.sqrt : ℝ) + 1)) / Real.log (n.sqrt : ℝ) := by
        calc
          ((Real.log 2 / 2) * (n.sqrt : ℝ)) / (Real.log (n : ℝ) / 2)
              ≤ ((Real.log 2 / 2) * (n.sqrt : ℝ)) / Real.log (n.sqrt : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hlog_s_pos hlog_s_le
          _ ≤ ((n.sqrt : ℝ) * Real.log 2 - Real.log ((n.sqrt : ℝ) + 1)) / Real.log (n.sqrt : ℝ) :=
                div_le_div_of_nonneg_right hnum_ge hlog_s_pos.le
      have hsimp : ((Real.log 2 / 2) * (n.sqrt : ℝ)) / (Real.log (n : ℝ) / 2) =
          Real.log 2 * ((n.sqrt : ℝ) / Real.log (n : ℝ)) := by
        field_simp [hl.ne']
      linarith
    have hpc_lb : (3 / 8 : ℝ) * Real.log 2 ≤
        (Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ))) * (n.sqrt.primeCounting : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hpi_ge2
        (show 0 ≤ Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ)) by positivity)
      have hsimp : (Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ))) *
          (Real.log 2 * ((n.sqrt : ℝ) / Real.log (n : ℝ))) =
          (Real.log 2 / (2 * Real.sqrt (n : ℝ))) * (n.sqrt : ℝ) := by
        field_simp [hl.ne', hs.ne']
      rw [hsimp] at hm
      have hm2 : (3 / 8 : ℝ) * Real.log 2 ≤
          (Real.log 2 / (2 * Real.sqrt (n : ℝ))) * (n.sqrt : ℝ) := by
        have := mul_le_mul_of_nonneg_left hns_ge_34
          (show 0 ≤ Real.log 2 / (2 * Real.sqrt (n : ℝ)) by positivity)
        have hs2 : (Real.log 2 / (2 * Real.sqrt (n : ℝ))) * ((3 / 4 : ℝ) * Real.sqrt (n : ℝ)) =
            (3 / 8 : ℝ) * Real.log 2 := by
          field_simp [hs.ne']
          ring
        linarith
      linarith
    rw [hQ_eq, mul_sub, mul_one]
    linarith
  have herr_bounds := abs_le.mp herr_abs
  have hR1 : (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
      ((⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * (Nat.log 2 n : ℝ)) < Real.log 2 / 16 :=
    lt_of_lt_of_le hR (min_le_left _ _)
  have hR2 : (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
      ((⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * (Nat.log 2 n : ℝ)) < 1 / 2 :=
    lt_of_lt_of_le hR (min_le_right _ _)
  constructor <;> linarith

/- ### Section 4: Exact `+1` prime-square shift from the Prime Number Theorem -/

lemma nat_sqrt_div_real_sqrt_tendsto_one :
    Tendsto (fun n : ℕ => (n.sqrt : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => 1 - 1 / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
    have hs_top : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hs_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hhi := (nat_sqrt_bounds (n := n)).2
    rw [one_sub_div hs.ne', div_le_div_iff_of_pos_right hs]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    exact (div_le_one hs).mpr (nat_sqrt_bounds (n := n)).1

lemma log_nat_sqrt_div_half_log_tendsto_one :
    Tendsto (fun n : ℕ => Real.log (n.sqrt : ℝ) / (Real.log (n : ℝ) / 2)) atTop (𝓝 1) := by
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ) / 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have hlo : Tendsto (fun n : ℕ => 1 + Real.log (1 / 2) / (Real.log (n : ℝ) / 2)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := Real.log (1 / 2))).div_atTop hlog_top).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 16] with n hn
    have hl : 0 < Real.log (n : ℝ) / 2 := by
      have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      linarith
    have hs4 : 4 ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
    have hs_real4 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have h1 := (nat_sqrt_bounds (n := n)).1
      have : (4 : ℝ) ≤ (n.sqrt : ℝ) := by exact_mod_cast hs4
      linarith
    have hhalf_le : (1 / 2 : ℝ) * Real.sqrt (n : ℝ) ≤ (n.sqrt : ℝ) := by
      have hhi := (nat_sqrt_bounds (n := n)).2
      linarith
    have hlog_le : Real.log ((1 / 2 : ℝ) * Real.sqrt (n : ℝ)) ≤ Real.log (n.sqrt : ℝ) :=
      Real.log_le_log (by positivity) hhalf_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_sqrt (Nat.cast_nonneg n),
      add_comm] at hlog_le
    calc
      1 + Real.log (1 / 2) / (Real.log (n : ℝ) / 2)
          = (Real.log (n : ℝ) / 2 + Real.log (1 / 2)) / (Real.log (n : ℝ) / 2) := by
            rw [add_div, div_self hl.ne']
      _ ≤ Real.log (n.sqrt : ℝ) / (Real.log (n : ℝ) / 2) :=
            div_le_div_of_nonneg_right hlog_le hl.le
  · filter_upwards [eventually_ge_atTop 16] with n hn
    have hl : 0 < Real.log (n : ℝ) / 2 := by
      have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      linarith
    have hs4 : 4 ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
    have hlog_le : Real.log (n.sqrt : ℝ) ≤ Real.log (n : ℝ) / 2 := by
      have h1 : Real.log (n.sqrt : ℝ) ≤ Real.log (Real.sqrt (n : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (show 0 < n.sqrt by omega)) (nat_sqrt_bounds (n := n)).1
      rwa [Real.log_sqrt (Nat.cast_nonneg n)] at h1
    exact (div_le_one hl).mpr hlog_le

/-- Assuming the Prime Number Theorem `π(m) / (m / log m) → 1`, the prime-square contribution in the
modulo-`4` race converges to `+1`, so `E(n) - X(n) → 1` as `n → ∞`. -/
theorem shift_tendsto_one_of_pnt
    (hPNT : Tendsto (fun m : ℕ => (m.primeCounting : ℝ) / ((m : ℝ) / Real.log m)) atTop (𝓝 1)) :
    let P4 : ℕ → ℝ := fun n =>
      ∑ j ∈ Finset.range (Nat.log 2 n),
        ∑ p ∈ (Nat.primesLE n).filter (fun p => p ^ (j + 1) ≤ n),
          (ZMod.χ₄ (p : ZMod 4) : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)
    let E : ℕ → ℝ := fun n =>
      (Real.log n / Real.sqrt n) * ((n.primeCountingMod 4 3 : ℝ) - n.primeCountingMod 4 1)
    let X : ℕ → ℝ := fun n => -(Real.log n / Real.sqrt n) * P4 n
    Tendsto (fun n : ℕ => E n - X n) atTop (𝓝 1) := by
  intro P4 E X
  have hA : Tendsto (fun n : ℕ =>
      (n.sqrt.primeCounting : ℝ) / ((n.sqrt : ℝ) / Real.log (n.sqrt : ℝ))) atTop (𝓝 1) :=
    hPNT.comp tendsto_nat_sqrt_atTop
  have hBC : Tendsto (fun n : ℕ =>
      ((n.sqrt : ℝ) / Real.sqrt (n : ℝ)) /
        (Real.log (n.sqrt : ℝ) / (Real.log (n : ℝ) / 2))) atTop (𝓝 1) := by
    have hdiv := nat_sqrt_div_real_sqrt_tendsto_one.div
      log_nat_sqrt_div_half_log_tendsto_one one_ne_zero
    rwa [div_self one_ne_zero] at hdiv
  have hpc_one : Tendsto (fun n : ℕ =>
      (Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ))) * (n.sqrt.primeCounting : ℝ)) atTop (𝓝 1) := by
    have hprod : Tendsto (fun n : ℕ =>
        ((n.sqrt.primeCounting : ℝ) / ((n.sqrt : ℝ) / Real.log (n.sqrt : ℝ))) *
          (((n.sqrt : ℝ) / Real.sqrt (n : ℝ)) /
            (Real.log (n.sqrt : ℝ) / (Real.log (n : ℝ) / 2)))) atTop (𝓝 1) := by
      have hm := hA.mul hBC
      rwa [mul_one] at hm
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 16] with n hn
    have hs4 : 4 ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
    have hns_pos : (0 : ℝ) < (n.sqrt : ℝ) := by exact_mod_cast (show 0 < n.sqrt by omega)
    have hlogs_pos : 0 < Real.log (n.sqrt : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n.sqrt by omega))
    have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hl_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    field_simp [hns_pos.ne', hlogs_pos.ne', hs_pos.ne', hl_pos.ne']
  have hQ_one : Tendsto (fun n : ℕ =>
      (Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ))) *
        (((Nat.primesLE n.sqrt).filter (fun p => p % 2 = 1)).card : ℝ)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ =>
        (Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ))) * (n.sqrt.primeCounting : ℝ) -
          Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ))) atTop (𝓝 1) := by
      simpa using hpc_one.sub log_div_sqrt_tendsto_zero
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [odd_primes_sqrt_card_eq hn, mul_sub, mul_one]
  have hlo : Tendsto (fun n : ℕ =>
      (Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ))) *
        (((Nat.primesLE n.sqrt).filter (fun p => p % 2 = 1)).card : ℝ) -
        (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
          ((⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * (Nat.log 2 n : ℝ))) atTop (𝓝 1) := by
    simpa using hQ_one.sub higher_power_tail_tendsto_zero
  have hhi : Tendsto (fun n : ℕ =>
      (Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ))) *
        (((Nat.primesLE n.sqrt).filter (fun p => p % 2 = 1)).card : ℝ) +
        (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
          ((⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * (Nat.log 2 n : ℝ))) atTop (𝓝 1) := by
    simpa using hQ_one.add higher_power_tail_tendsto_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hrace := weighted_prime_power_race n
    let Q := (Nat.primesLE n.sqrt).filter (fun p => p % 2 = 1)
    change |P4 n - ((n.primeCountingMod 4 1 : ℝ) - n.primeCountingMod 4 3) - (Q.card : ℝ) / 2| ≤
      (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * (Nat.log 2 n : ℝ) at hrace
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hrace).1 (div_nonneg hl.le hs.le)
    have h2 : E n - X n =
        (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
          (P4 n - ((n.primeCountingMod 4 1 : ℝ) - n.primeCountingMod 4 3)) := by
      dsimp only [E, X]; ring
    have h3 : (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
        (P4 n - ((n.primeCountingMod 4 1 : ℝ) - n.primeCountingMod 4 3) - (Q.card : ℝ) / 2) =
        (E n - X n) - (Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ))) * (Q.card : ℝ) := by
      rw [h2]; ring
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hrace := weighted_prime_power_race n
    let Q := (Nat.primesLE n.sqrt).filter (fun p => p % 2 = 1)
    change |P4 n - ((n.primeCountingMod 4 1 : ℝ) - n.primeCountingMod 4 3) - (Q.card : ℝ) / 2| ≤
      (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * (Nat.log 2 n : ℝ) at hrace
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hrace).2 (div_nonneg hl.le hs.le)
    have h2 : E n - X n =
        (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
          (P4 n - ((n.primeCountingMod 4 1 : ℝ) - n.primeCountingMod 4 3)) := by
      dsimp only [E, X]; ring
    have h3 : (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
        (P4 n - ((n.primeCountingMod 4 1 : ℝ) - n.primeCountingMod 4 3) - (Q.card : ℝ) / 2) =
        (E n - X n) - (Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ))) * (Q.card : ℝ) := by
      rw [h2]; ring
    linarith

/- ### Section 5: Four-way decomposition (`H1`–`H4`) and `main` -/

/-- **Prime Number Theorem (`H1`, Hadamard and de la Vallée Poussin, 1896 — known unconditionally)**:
$\pi(m) / (m / \log m) \to 1$ as $m \to \infty$. -/
def H1 : Prop :=
  Tendsto (fun m : ℕ => (m.primeCounting : ℝ) / ((m : ℝ) / Real.log m)) atTop (𝓝 1)

/-- **Continuous symmetric limiting logarithmic distribution of the centered prime-power race (`H2`,
open research core; proved conditionally under GRH + LI by Rubinstein–Sarnak 1994, Theorem 1.1)**:
the centered prime-power character sum $X(n) = -\frac{\log n}{\sqrt{n}} \sum_{p^a \le n} \chi_4(p)^a / a$
admits a continuous logarithmic tail-density function $G : \mathbb{R} \to \mathbb{R}$ symmetric
around $0$ in the sense $G(t) + G(-t) = 1$. -/
def H2 : Prop :=
  let P4 : ℕ → ℝ := fun n =>
    ∑ j ∈ Finset.range (Nat.log 2 n),
      ∑ p ∈ (Nat.primesLE n).filter (fun p => p ^ (j + 1) ≤ n),
        (ZMod.χ₄ (p : ZMod 4) : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)
  let X : ℕ → ℝ := fun n => -(Real.log n / Real.sqrt n) * P4 n
  ∃ G : ℝ → ℝ, Continuous G ∧ (∀ t : ℝ, G t + G (-t) = 1) ∧
    ∀ t : ℝ, Set.HasLogDensity {n : ℕ | t < X n} (G t)

/-- **Sub-half logarithmic second moment of the centered prime-power race (`H3`; proved
conditionally under GRH by Rubinstein–Sarnak 1994, Lemma 2.1, with explicit variance
$2 \sum_{\gamma > 0} |\rho|^{-2} \approx 0.170 < 1/2$)**:
eventually $\sum_{2 \le k \le N} X(k)^2 / k \le \sigma^2 \log N$ for some $\sigma^2 \in (0, 1/2)$. -/
def H3 : Prop :=
  let P4 : ℕ → ℝ := fun n =>
    ∑ j ∈ Finset.range (Nat.log 2 n),
      ∑ p ∈ (Nat.primesLE n).filter (fun p => p ^ (j + 1) ≤ n),
        (ZMod.χ₄ (p : ZMod 4) : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)
  let X : ℕ → ℝ := fun n => -(Real.log n / Real.sqrt n) * P4 n
  ∃ σsq : ℝ, 0 < σsq ∧ σsq < 1 / 2 ∧ ∀ᶠ N : ℕ in atTop,
    ∑ k ∈ Finset.Icc 2 N, (k : ℝ)⁻¹ * (X k) ^ 2 ≤ σsq * Real.log N

/-- **Positive upper logarithmic density of prime-power excursions above `1` (`H4`; proved
conditionally under GRH by Kaczorowski 1995 and Rubinstein–Sarnak 1994)**:
there exists $\eta > 0$ such that $\sum_{2 \le k \le N,\, 1 < X(k)} k^{-1} \ge \eta \log N$ along
arbitrarily large scales $N$. -/
def H4 : Prop :=
  let P4 : ℕ → ℝ := fun n =>
    ∑ j ∈ Finset.range (Nat.log 2 n),
      ∑ p ∈ (Nat.primesLE n).filter (fun p => p ^ (j + 1) ≤ n),
        (ZMod.χ₄ (p : ZMod 4) : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)
  let X : ℕ → ℝ := fun n => -(Real.log n / Real.sqrt n) * P4 n
  ∃ η : ℝ, 0 < η ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
    η * Real.log N ≤ ∑ k ∈ (Finset.Icc 2 N).filter (fun k => 1 < X k), (k : ℝ)⁻¹

theorem main :
    H1 → H2 → H3 → H4 →
      type_of% @ChebyshevBias.rubinstein_sarnak_unconditional_chebyshev_bias := by
  intro hPNT hDist hVar hExc
  let P4 : ℕ → ℝ := fun n =>
    ∑ j ∈ Finset.range (Nat.log 2 n),
      ∑ p ∈ (Nat.primesLE n).filter (fun p => p ^ (j + 1) ≤ n),
        (ZMod.χ₄ (p : ZMod 4) : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)
  let E : ℕ → ℝ := fun n =>
    (Real.log n / Real.sqrt n) * ((n.primeCountingMod 4 3 : ℝ) - n.primeCountingMod 4 1)
  let X : ℕ → ℝ := fun n => -(Real.log n / Real.sqrt n) * P4 n
  obtain ⟨G, hG_cont, hG_symm, hG_dens⟩ := hDist
  obtain ⟨σsq, _, hσ_lt, hMom⟩ := hVar
  obtain ⟨η, hη_pos, hEx⟩ := hExc
  have hShift : Tendsto (fun n : ℕ => E n - X n) atTop (𝓝 1) :=
    shift_tendsto_one_of_pnt hPNT
  have hPosDens : Set.HasLogDensity {n : ℕ | 0 < E n} (G (-1)) :=
    hasLogDensity_pos_of_shift_tendsto hShift hG_cont.continuousAt hG_dens
  have hLeadDens : Set.HasLogDensity ChebyshevBias.chebyshevModFourLeadSet (G (-1)) :=
    (hasLogDensity_congr_eventually leadSet_eventually_iff_pos).mpr hPosDens
  have hG1_le : G 1 ≤ σsq :=
    logDensity_tail_le_of_second_moment (hG_dens 1) hMom
  have hG1_pos : 0 < G 1 :=
    logDensity_pos_of_upper_excursion (hG_dens 1) hη_pos hEx
  have hsymm1 : G 1 + G (-1) = 1 := hG_symm 1
  refine ⟨G (-1), ?_, ?_, hLeadDens⟩
  · linarith
  · linarith

end OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R1
