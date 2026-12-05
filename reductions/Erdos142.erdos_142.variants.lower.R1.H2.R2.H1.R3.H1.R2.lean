import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3

/-!
# Three-progression multiplicity dichotomy and floor-scale Ramsey bridge for 4-APs

Reduction `R2` of `Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R3.H1` (asymptotic
quasipolynomial multicolor van der Waerden bound for `4`-term arithmetic progressions).

Orthogonal to cyclic `ZMod p` Fourier reductions (`R1`), we work directly on dyadic-square
integer intervals `[1, 4 ^ m]` and split `4`-AP-free sets `S ⊆ [1, 4 ^ m]` according to the
ordered `3`-AP count
  `T₃(S) = #{(a, d) ∈ S × [1, 4 ^ m] : a + d ∈ S ∧ a + 2 * d ∈ S}`:
1. `H1` (`3`-AP-poor regime `2 * T₃(S) ≤ |S|`): deleting one endpoint from each `3`-AP
   leaves a `3`-AP-free subset of size at least `|S| / 2`, so this regime reduces directly
   to Kelley-Meka stretched-exponential `3`-AP bounds on `[1, 4 ^ m]`.
2. `H2` (`3`-AP-rich `4`-AP-free regime `|S| < 2 * T₃(S)`): isolates `4`-AP-free sets with
   strictly positive `3`-AP multiplicity per element on `[1, 4 ^ m]`.

In `main`, we prove extremizer attainment for `r 4 (4 ^ m)`, combine `H1` and `H2` into a
uniform stretched-exponential bound on `r 4 (4 ^ m)`, choose `C = log 4`, `A = 2 / ε`, and
`m = ⌊(log q) ^ (2 / ε)⌋₊` so `4 ^ m ≤ ⌈exp (C * (log q) ^ A)⌉₊` and `q * r 4 (4 ^ m) < 4 ^ m`
eventually, and deduce monochromatic `4`-APs via fiberwise pigeonhole.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R2

open Erdos142 Filter Real
open scoped BigOperators

/-- Stretched-exponential bound on `[1, 4 ^ m]` for `4`-AP-free sets with `2 * T₃(S) ≤ |S|`. -/
def H1 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ m : ℕ in atTop,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 ^ m) → (S : Set ℕ).IsAPOfLengthFree 4 →
      2 * ((S ×ˢ Finset.Icc 1 (4 ^ m)).filter
        (fun p : ℕ × ℕ => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card ≤ S.card →
      (S.card : ℝ) ≤ C * ((4 ^ m : ℕ) : ℝ) * Real.exp (-c * (m : ℝ) ^ ε)

/-- Stretched-exponential bound on `[1, 4 ^ m]` for `3`-AP-rich `4`-AP-free sets (`|S| < 2 * T₃(S)`). -/
def H2 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ m : ℕ in atTop,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 ^ m) → (S : Set ℕ).IsAPOfLengthFree 4 →
      S.card < 2 * ((S ×ˢ Finset.Icc 1 (4 ^ m)).filter
        (fun p : ℕ × ℕ => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card →
      (S.card : ℝ) ≤ C * ((4 ^ m : ℕ) : ℝ) * Real.exp (-c * (m : ℝ) ^ ε)

lemma card_le_maxCard_four {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree 4) :
    S.card ≤ r 4 N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

lemma isAPOfLengthFree_four_iff {A : Set ℕ} :
    A.IsAPOfLengthFree 4 ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ A := by
  constructor
  · intro hA ⟨a, d, hd, hterms⟩
    let f := fun i : ℕ => a + i * d
    let T : Finset ℕ := (Finset.range 4).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (4 : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = 4 := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    have hle := hA _ hsub ⟨a, d, by simp [hcard], hT⟩
    exact absurd hle (by decide)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < 4) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by decide)
      rw [hs] at hcard
      simp at hcard
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma extremizer_four (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree 4 ∧ S.card = r 4 N := by
  let c : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree 4)}
  have hnon : c.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprog
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    exact (Set.not_isAPOfLength_empty (by decide : (0 : ℕ∞) < 4) (ht' ▸ hprog)).elim
  have hbound : BddAbove c := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩

lemma monochromatic_four_ap_of_r_lt {N q : ℕ} (hr : q * r 4 N < N) (col : ℕ → Fin q) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ Finset.Icc 1 N ∧ col (a + i * d) = col a := by
  by_contra hno
  let F : Fin q → Finset ℕ := fun t => (Finset.Icc 1 N).filter (fun x => col x = t)
  have hF_le : ∀ t : Fin q, (F t).card ≤ r 4 N := by
    intro t
    apply card_le_maxCard_four (Finset.filter_subset _ _)
    rw [isAPOfLengthFree_four_iff]
    rintro ⟨a, d, hd, hmem⟩
    have ha0 := Finset.mem_filter.mp (hmem 0 (by decide))
    simp only [zero_mul, add_zero] at ha0
    refine hno ⟨a, d, hd, fun i hi => ?_⟩
    have hiF := Finset.mem_filter.mp (hmem i hi)
    exact ⟨hiF.1, hiF.2.trans ha0.2.symm⟩
  have hpart : (Finset.Icc 1 N).card = ∑ t : Fin q, (F t).card := by
    simpa [F] using
      (Finset.card_eq_sum_card_fiberwise
        (f := col) (s := Finset.Icc 1 N) (t := Finset.univ)
        (fun x _ => Finset.mem_univ (col x)))
  have hsum : ∑ t : Fin q, (F t).card ≤ q * r 4 N := by
    calc
      ∑ t : Fin q, (F t).card ≤ ∑ _t : Fin q, r 4 N := Finset.sum_le_sum fun t _ => hF_le t
      _ = q * r 4 N := by simp
  have hcard : (Finset.Icc 1 N).card = N := Nat.card_Icc 1 N
  omega

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3.H1 := by
  intro h1 h2
  obtain ⟨C₁, c₁, ε₁, hC₁, hc₁, hε₁, hm₁⟩ := h1
  obtain ⟨C₂, c₂, ε₂, hC₂, hc₂, hε₂, hm₂⟩ := h2
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hm₁
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp hm₂
  set C : ℝ := max C₁ C₂
  set c : ℝ := min c₁ c₂
  set ε : ℝ := min (min ε₁ ε₂) (1 / 2)
  have hC : 0 < C := lt_max_of_lt_left hC₁
  have hc : 0 < c := lt_min hc₁ hc₂
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (by norm_num)
  have hε_le1 : ε ≤ ε₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le2 : ε ≤ ε₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have h2ε_pos : 0 < 2 / ε := div_pos (by norm_num) hε
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨Real.log 4, 2 / ε, hlog4, h2ε_pos, ?_⟩
  have hr4_bound : ∀ m : ℕ, max (max M₁ M₂) 1 ≤ m →
      (r 4 (4 ^ m) : ℝ) ≤ C * ((4 ^ m : ℕ) : ℝ) * Real.exp (-c * (m : ℝ) ^ ε) := by
    intro m hm
    have hm1 : M₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
    have hm2 : M₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (le_trans (le_max_right _ _) hm)
    obtain ⟨S, hS, hfree, hScard⟩ := extremizer_four (4 ^ m)
    rw [← hScard]
    let cnt := ((S ×ˢ Finset.Icc 1 (4 ^ m)).filter
      (fun p : ℕ × ℕ => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card
    by_cases hcnt : 2 * cnt ≤ S.card
    · have hb := hM₁ m hm1 S hS hfree hcnt
      have hpow : (m : ℝ) ^ ε ≤ (m : ℝ) ^ ε₁ :=
        Real.rpow_le_rpow_of_exponent_le hm_ge1 hε_le1
      have hc_le : c ≤ c₁ := min_le_left _ _
      have hexp : Real.exp (-c₁ * (m : ℝ) ^ ε₁) ≤ Real.exp (-c * (m : ℝ) ^ ε) := by
        apply Real.exp_le_exp.mpr
        have : c * (m : ℝ) ^ ε ≤ c₁ * (m : ℝ) ^ ε₁ :=
          mul_le_mul hc_le hpow (Real.rpow_nonneg (by positivity) _) hc₁.le
        linarith
      calc
        (S.card : ℝ) ≤ C₁ * ((4 ^ m : ℕ) : ℝ) * Real.exp (-c₁ * (m : ℝ) ^ ε₁) := hb
        _ ≤ C * ((4 ^ m : ℕ) : ℝ) * Real.exp (-c * (m : ℝ) ^ ε) := by
          have hC_le : C₁ ≤ C := le_max_left _ _
          exact mul_le_mul (mul_le_mul_of_nonneg_right hC_le (by positivity))
            hexp (by positivity) (by positivity)
    · have hb := hM₂ m hm2 S hS hfree (by omega)
      have hpow : (m : ℝ) ^ ε ≤ (m : ℝ) ^ ε₂ :=
        Real.rpow_le_rpow_of_exponent_le hm_ge1 hε_le2
      have hc_le : c ≤ c₂ := min_le_right _ _
      have hexp : Real.exp (-c₂ * (m : ℝ) ^ ε₂) ≤ Real.exp (-c * (m : ℝ) ^ ε) := by
        apply Real.exp_le_exp.mpr
        have : c * (m : ℝ) ^ ε ≤ c₂ * (m : ℝ) ^ ε₂ :=
          mul_le_mul hc_le hpow (Real.rpow_nonneg (by positivity) _) hc₂.le
        linarith
      calc
        (S.card : ℝ) ≤ C₂ * ((4 ^ m : ℕ) : ℝ) * Real.exp (-c₂ * (m : ℝ) ^ ε₂) := hb
        _ ≤ C * ((4 ^ m : ℕ) : ℝ) * Real.exp (-c * (m : ℝ) ^ ε) := by
          have hC_le : C₂ ≤ C := le_max_right _ _
          exact mul_le_mul (mul_le_mul_of_nonneg_right hC_le (by positivity))
            hexp (by positivity) (by positivity)
  set M₀ : ℕ := max (max M₁ M₂) 2
  set K₀ : ℝ := max ((M₀ : ℝ) + 2) (((2 : ℝ) ^ ε / c) * (1 + max 0 (Real.log (C + 1))) + 2)
  have hlogq : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, hlogq.eventually_ge_atTop K₀] with q hq3 hqK col
  set L : ℝ := Real.log (q : ℝ)
  have hL_ge_K : K₀ ≤ L := hqK
  have hM0_ge2 : (2 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (le_max_right _ _)
  have hL_ge2 : 2 ≤ L := by
    have : (M₀ : ℝ) + 2 ≤ K₀ := le_max_left _ _
    linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have h2ε_ge1 : 1 ≤ 2 / ε := by
    have hε_half : ε ≤ 1 / 2 := min_le_right _ _
    rw [le_div_iff₀ hε]
    linarith
  set x : ℝ := L ^ (2 / ε)
  have hx_ge_L : L ≤ x := by
    calc
      L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ (2 / ε) := Real.rpow_le_rpow_of_exponent_le hL_ge1 h2ε_ge1
  have hx_ge2 : 2 ≤ x := le_trans hL_ge2 hx_ge_L
  set m : ℕ := ⌊x⌋₊
  have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hx_lt_m1 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hm_ge_M0 : M₀ ≤ m := by
    have hM0_x : (M₀ : ℝ) + 1 < x := by
      have : (M₀ : ℝ) + 2 ≤ K₀ := le_max_left _ _
      linarith
    have : (M₀ : ℝ) < (m : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast this)
  have hm_ge_max : max (max M₁ M₂) 1 ≤ m := by
    have : max (max M₁ M₂) 1 ≤ M₀ := max_le_max le_rfl (by decide)
    exact le_trans this hm_ge_M0
  set N : ℕ := ⌈Real.exp (Real.log 4 * x)⌉₊
  have h4m_le_N : 4 ^ m ≤ N := by
    have h1 : ((4 ^ m : ℕ) : ℝ) = Real.exp (Real.log 4 * (m : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      rw [← Real.exp_nat_mul, mul_comm]
    have h2 : Real.exp (Real.log 4 * (m : ℝ)) ≤ Real.exp (Real.log 4 * x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_le_x hlog4.le)
    have h3 : ((4 ^ m : ℕ) : ℝ) ≤ (N : ℝ) :=
      (h1.trans_le h2).trans (Nat.le_ceil _)
    exact_mod_cast h3
  have hx_half_le_m : x / 2 ≤ (m : ℝ) := by linarith
  have hx_div_rpow : (x / 2) ^ ε = L ^ 2 / (2 : ℝ) ^ ε := by
    rw [Real.div_rpow (by positivity) (by norm_num)]
    congr 1
    rw [← Real.rpow_mul (by positivity : 0 ≤ L)]
    have heq : (2 / ε) * ε = (2 : ℝ) := div_mul_cancel₀ 2 hε.ne'
    rw [heq, Real.rpow_two]
  have hm_rpow_ge : L ^ 2 / (2 : ℝ) ^ ε ≤ (m : ℝ) ^ ε := by
    rw [← hx_div_rpow]
    exact Real.rpow_le_rpow (by positivity) hx_half_le_m hε.le
  set R : ℝ := max 0 (Real.log (C + 1))
  have hR_nonneg : 0 ≤ R := le_max_left _ _
  have hlogC1_le_R : Real.log (C + 1) ≤ R := le_max_right _ _
  have hL_gt_bound : ((2 : ℝ) ^ ε / c) * (1 + R) < L := by
    have : ((2 : ℝ) ^ ε / c) * (1 + R) + 2 ≤ K₀ := le_max_right _ _
    linarith
  have h1R_lt : 1 + R < (c / (2 : ℝ) ^ ε) * L := by
    have hpos2ε : (0 : ℝ) < (2 : ℝ) ^ ε := by positivity
    have hmul := mul_lt_mul_of_pos_left hL_gt_bound (div_pos hc hpos2ε)
    have hcancel : (c / (2 : ℝ) ^ ε) * (((2 : ℝ) ^ ε / c) * (1 + R)) = 1 + R := by
      field_simp [hc.ne', hpos2ε.ne']
    linarith
  have hcm_gt : L + Real.log (C + 1) < c * (m : ℝ) ^ ε := by
    have hstep1 : L + Real.log (C + 1) ≤ (1 + R) * L := by nlinarith
    have hstep2 : (1 + R) * L < (c / (2 : ℝ) ^ ε) * L * L :=
      mul_lt_mul_of_pos_right h1R_lt (by linarith)
    have hstep3 : (c / (2 : ℝ) ^ ε) * L * L = c * (L ^ 2 / (2 : ℝ) ^ ε) := by ring
    have hstep4 : c * (L ^ 2 / (2 : ℝ) ^ ε) ≤ c * (m : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_left hm_rpow_ge hc.le
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hC1_pos : (0 : ℝ) < C + 1 := by linarith
  have hexp_lt_one : (q : ℝ) * (C + 1) * Real.exp (-c * (m : ℝ) ^ ε) < 1 := by
    conv_lhs =>
      rw [← Real.exp_log hq_pos, ← Real.exp_log hC1_pos, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_lt_one_iff.mpr (by dsimp [L] at hcm_gt; linarith)
  have h4m_pos : (0 : ℝ) < ((4 ^ m : ℕ) : ℝ) := by positivity
  have hr_lt_real : (q : ℝ) * (r 4 (4 ^ m) : ℝ) < ((4 ^ m : ℕ) : ℝ) := by
    have hrb := hr4_bound m hm_ge_max
    have h1 : (q : ℝ) * (r 4 (4 ^ m) : ℝ) ≤
        (q : ℝ) * (C * ((4 ^ m : ℕ) : ℝ) * Real.exp (-c * (m : ℝ) ^ ε)) :=
      mul_le_mul_of_nonneg_left hrb hq_pos.le
    have h2 : (q : ℝ) * (C * ((4 ^ m : ℕ) : ℝ) * Real.exp (-c * (m : ℝ) ^ ε)) ≤
        ((q : ℝ) * (C + 1) * Real.exp (-c * (m : ℝ) ^ ε)) * ((4 ^ m : ℕ) : ℝ) := by
      have : C ≤ C + 1 := by linarith
      have hexp_nn : 0 ≤ Real.exp (-c * (m : ℝ) ^ ε) := (Real.exp_pos _).le
      nlinarith [mul_nonneg (mul_nonneg hq_pos.le h4m_pos.le) hexp_nn]
    have h3 : ((q : ℝ) * (C + 1) * Real.exp (-c * (m : ℝ) ^ ε)) * ((4 ^ m : ℕ) : ℝ) <
        1 * ((4 ^ m : ℕ) : ℝ) :=
      mul_lt_mul_of_pos_right hexp_lt_one h4m_pos
    linarith
  have hr_lt_nat : q * r 4 (4 ^ m) < 4 ^ m := by exact_mod_cast hr_lt_real
  obtain ⟨a, d, hd, hap⟩ := monochromatic_four_ap_of_r_lt hr_lt_nat col
  refine ⟨a, d, hd, fun i hi => ?_⟩
  obtain ⟨hmem, hcol⟩ := hap i hi
  exact ⟨Finset.Icc_subset_Icc_right h4m_le_N hmem, hcol⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R2
