import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H1.R3 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H1
-- Credit: @AllInStride

/-!
# Gowers U^3-Norm and Derivative-Spectrum Additive Energy Reduction for 4-AP-Free Sets

Reduces the asymptotic dyadic stretched-exponential bound for 4-term arithmetic progressions
`r 4 (2 ^ m) ≤ C * 2 ^ m * exp (-c * m ^ ε)` into the four stages of Gowers's U^3 architecture
over prime cyclic groups `ZMod p`:

- `H1` (Generalized von Neumann for 4-APs): any 4-AP-free subset `E ⊆ ZMod p` with `2 ≤ α ^ 3 * p`
  has Gowers U^3-norm bounded below by `(α ^ 4 / 8) ^ 8`.
- `H2` (Parseval derivative-spectrum extraction): for any 1-bounded `f : ZMod p → ℝ`, the U^3-norm
  is controlled by the average over shifts `h₁` of the peak linear Fourier coefficient of the
  multiplicative derivative `g₁ h₁ x = f x * f (x + h₁)`.
- `H3` (Gowers additive energy of the popular derivative spectrum): large average derivative Fourier
  correlation produces a popular shift set `U ⊆ ZMod p` on which every `h ∈ U` has large Fourier
  bias at `ξ h` and the graph `{(h, ξ h) : h ∈ U}` has additive energy at least `(η ^ 4 / 16) * p ^ 3`.
- `H4` (Inverse / density-increment closure): for sufficiently large primes `q`, any subset
  `E ⊆ ZMod q` of size `> q * exp (-c * (log q) ^ ε)` admitting a popular derivative spectrum
  with additive energy as in `H3` contains a non-trivial 4-AP.

The main theorem embeds a maximal 4-AP-free subset of `[1, 2 ^ m]` into `ZMod q` via Bertrand's
postulate (`2 * 2 ^ m < q ≤ 4 * 2 ^ m`), verifies preservation of 4-AP-freeness without wraparound,
and chains `H1`, `H2`, `H3`, and `H4`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R3

open Erdos142 Filter Finset Real
open scoped BigOperators

private lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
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
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

private lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

private lemma balanced_abs_le_one {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p)) (x : ZMod p) :
    |(if x ∈ E then (1 : ℝ) else 0) - (E.card : ℝ) / (p : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ (E.card : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : (E.card : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card p)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private lemma int_eq_zero_of_dvd_of_lt {q : ℕ} {z : ℤ} (hdvd : (q : ℤ) ∣ z)
    (hlt1 : -(q : ℤ) < z) (hlt2 : z < (q : ℤ)) : z = 0 := by
  obtain ⟨t, rfl⟩ := hdvd
  have hq : (0 : ℤ) < (q : ℤ) := by linarith
  have ht1 : -1 < t := by nlinarith
  have ht2 : t < 1 := by nlinarith
  have ht0 : t = 0 := by omega
  simp [ht0]

private lemma embed_zmod_apFree {N q : ℕ} (hq : 2 * N < q) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hfree : (S : Set ℕ).IsAPOfLengthFree 4) :
    let E : Finset (ZMod q) := S.image (fun n : ℕ => (n : ZMod q))
    E.card = S.card ∧
      ¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E := by
  intro E
  have : NeZero q := ⟨by omega⟩
  have hcard : E.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxN : x < q := by
      have := (Finset.mem_Icc.mp (hS hx)).2
      omega
    have hyN : y < q := by
      have := (Finset.mem_Icc.mp (hS hy)).2
      omega
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt hxN, ZMod.val_natCast_of_lt hyN] at hval
  refine ⟨hcard, ?_⟩
  rintro ⟨a, d, hd, hap⟩
  have h0 : a ∈ E := by simpa using hap 0 (by omega)
  have h1 : a + d ∈ E := by simpa using hap 1 (by omega)
  have h2 : a + 2 * d ∈ E := by simpa using hap 2 (by omega)
  have h3 : a + 3 * d ∈ E := by simpa using hap 3 (by omega)
  obtain ⟨x0, hx0S, hx0⟩ := Finset.mem_image.mp h0
  obtain ⟨x1, hx1S, hx1⟩ := Finset.mem_image.mp h1
  obtain ⟨x2, hx2S, hx2⟩ := Finset.mem_image.mp h2
  obtain ⟨x3, hx3S, hx3⟩ := Finset.mem_image.mp h3
  have hx0b := Finset.mem_Icc.mp (hS hx0S)
  have hx1b := Finset.mem_Icc.mp (hS hx1S)
  have hx2b := Finset.mem_Icc.mp (hS hx2S)
  have hx3b := Finset.mem_Icc.mp (hS hx3S)
  let g0 : ℤ := (x1 : ℤ) - (x0 : ℤ)
  let g1 : ℤ := (x2 : ℤ) - (x1 : ℤ)
  let g2 : ℤ := (x3 : ℤ) - (x2 : ℤ)
  have hz01 : ((g1 - g0 : ℤ) : ZMod q) = 0 := by
    dsimp [g0, g1]
    push_cast
    rw [hx0, hx1, hx2]
    ring
  have hz12 : ((g2 - g1 : ℤ) : ZMod q) = 0 := by
    dsimp [g1, g2]
    push_cast
    rw [hx1, hx2, hx3]
    ring
  have hg01 : g1 - g0 = 0 :=
    int_eq_zero_of_dvd_of_lt ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz01)
      (by dsimp [g0, g1]; omega) (by dsimp [g0, g1]; omega)
  have hg12 : g2 - g1 = 0 :=
    int_eq_zero_of_dvd_of_lt ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz12)
      (by dsimp [g1, g2]; omega) (by dsimp [g1, g2]; omega)
  have hg0_ne : g0 ≠ 0 := by
    intro hzero
    have heq : x1 = x0 := by dsimp [g0] at hzero; omega
    have hadd : a + d = a := by rw [← hx1, heq, hx0]
    exact hd (by simpa using hadd)
  have hno := (apFree_iff (by norm_num : 1 < 4)).mp hfree
  rcases lt_or_gt_of_ne hg0_ne with hneg | hpos
  · refine hno ⟨x3, x2 - x3, by dsimp [g0, g1, g2] at *; omega, ?_⟩
    intro i hi
    interval_cases i
    · simpa using hx3S
    · have : x3 + 1 * (x2 - x3) = x2 := by dsimp [g0, g1, g2] at *; omega
      rwa [this]
    · have : x3 + 2 * (x2 - x3) = x1 := by dsimp [g0, g1, g2] at *; omega
      rwa [this]
    · have : x3 + 3 * (x2 - x3) = x0 := by dsimp [g0, g1, g2] at *; omega
      rwa [this]
  · refine hno ⟨x0, x1 - x0, by dsimp [g0] at hpos; omega, ?_⟩
    intro i hi
    interval_cases i
    · simpa using hx0S
    · have : x0 + 1 * (x1 - x0) = x1 := by dsimp [g0] at hpos; omega
      rwa [this]
    · have : x0 + 2 * (x1 - x0) = x2 := by dsimp [g0, g1, g2] at *; omega
      rwa [this]
    · have : x0 + 3 * (x1 - x0) = x3 := by dsimp [g0, g1, g2] at *; omega
      rwa [this]

private lemma exp_stretched_dense {ε c : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ q : ℕ in atTop,
      2 ≤ Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 3 * (q : ℝ) := by
  have hlog_top : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_top : Tendsto (fun q : ℕ => Real.log (q : ℝ) ^ (1 - ε)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - ε)).comp hlog_top
  let K : ℝ := 3 * c
  filter_upwards [hpow_top.eventually_ge_atTop (2 * K),
    hlog_top.eventually_ge_atTop (max 2 (2 * Real.log 2)), eventually_gt_atTop 16] with q hpow hlog hq16
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hlog_pos : 0 < Real.log (q : ℝ) := by linarith [le_max_left 2 (2 * Real.log 2)]
  have hsplit : Real.log (q : ℝ) ^ ε * Real.log (q : ℝ) ^ (1 - ε) = Real.log (q : ℝ) := by
    rw [← Real.rpow_add hlog_pos]
    have : ε + (1 - ε) = 1 := by ring
    rw [this, Real.rpow_one]
  have h1_le : K * Real.log (q : ℝ) ^ ε ≤ (1 / 2) * Real.log (q : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hlog_pos.le ε)
    linarith
  have h2_le : Real.log 2 ≤ (1 / 2) * Real.log (q : ℝ) := by
    have := le_trans (le_max_right 2 (2 * Real.log 2)) hlog
    linarith
  have hsum : K * Real.log (q : ℝ) ^ ε + Real.log 2 ≤ Real.log (q : ℝ) := by linarith
  have hexp_le_q : Real.exp (K * Real.log (q : ℝ) ^ ε + Real.log 2) ≤ (q : ℝ) :=
    (Real.le_log_iff_exp_le hq_pos).mp hsum
  have h2mul : Real.exp (K * Real.log (q : ℝ) ^ ε + Real.log 2) =
      2 * Real.exp (K * Real.log (q : ℝ) ^ ε) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2mul] at hexp_le_q
  have hprod : Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 3 * Real.exp (K * Real.log (q : ℝ) ^ ε) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : ((3 : ℕ) : ℝ) * (-c * Real.log (q : ℝ) ^ ε) + K * Real.log (q : ℝ) ^ ε = 0 := by
      dsimp only [K]
      norm_num
      ring
    rw [this, Real.exp_zero]
  calc
    (2 : ℝ) = Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 3 * (2 * Real.exp (K * Real.log (q : ℝ) ^ ε)) := by
      have : Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 3 * (2 * Real.exp (K * Real.log (q : ℝ) ^ ε)) =
          2 * (Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 3 * Real.exp (K * Real.log (q : ℝ) ^ ε)) := by ring
      rw [this, hprod, mul_one]
    _ ≤ Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 3 * (q : ℝ) :=
      mul_le_mul_of_nonneg_left hexp_le_q (pow_nonneg (Real.exp_pos _).le 3)

/-- Generalized von Neumann U^3 lower bound for 4-AP-free subsets of `ZMod p`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    2 ≤ α ^ 3 * (p : ℝ) →
    (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
        g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)

/-- Gowers U^3 Parseval derivative-spectrum extraction on `ZMod p`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    ∃ ξ : ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
        g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃) ≤
      (p : ℝ) * ∑ h₁ : ZMod p,
        ‖∑ x : ZMod p, ((g1 h₁ x : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2

/-- Gowers additive energy lower bound for the popular derivative-spectrum graph on `ZMod p`. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    ∀ (ξ : ZMod p → ZMod p) (η : ℝ), 0 < η →
      η * (p : ℝ) ^ 3 ≤
        ∑ h₁ : ZMod p,
          ‖∑ x : ZMod p, ((g1 h₁ x : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
      ∃ U : Finset (ZMod p),
        (∀ h ∈ U,
          (η / 2) * (p : ℝ) ^ 2 ≤
            ‖∑ x : ZMod p, ((g1 h x : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
        (η ^ 4 / 16) * (p : ℝ) ^ 3 ≤
          ((((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t =>
            t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧
              ξ t.1.1 + ξ t.1.2 = ξ t.2.1 + ξ t.2.2).card : ℝ)

/-- Stretched-exponential 4-AP existence from high additive energy of the popular derivative spectrum. -/
def H4 : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
      (q : ℝ) * Real.exp (-c * Real.log (q : ℝ) ^ ε) < (E.card : ℝ) →
      (∃ (ξ : ZMod q → ZMod q) (U : Finset (ZMod q)),
        (∀ h ∈ U,
          ((α ^ 4 / 8) ^ 8 / 2) * (q : ℝ) ^ 2 ≤
            ‖∑ x : ZMod q, ((g1 h x : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) ∧
        (((α ^ 4 / 8) ^ 8) ^ 4 / 16) * (q : ℝ) ^ 3 ≤
          ((((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t =>
            t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧
              ξ t.1.1 + ξ t.1.2 = ξ t.2.1 + ξ t.2.2).card : ℝ)) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨c, ε, hc, hε0, hε1, h4_ev⟩ := h4
  have hev := h4_ev.and (exp_stretched_dense (c := c) hε0 hε1)
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp hev
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨max Q₀ 1, 4, c * Real.log 2 ^ ε, ε, by norm_num,
    mul_pos hc (Real.rpow_pos_of_pos hlog2_pos ε), hε0, ?_⟩
  intro m hm
  have hmQ : Q₀ ≤ m := le_trans (le_max_left Q₀ 1) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right Q₀ 1) hm
  let N : ℕ := 2 ^ m
  have hN_pos : 0 < N := pow_pos (by norm_num) m
  obtain ⟨S, hS_sub, hS_free, hr_eq⟩ := exists_maximizer (by norm_num : 1 < 4) N
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hQ₀_le_q : Q₀ ≤ q := by
    have hm_lt : m < N := Nat.lt_two_pow_self
    omega
  have : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨h4_q, hdense_q⟩ := hQ₀ q hQ₀_le_q
  let E : Finset (ZMod q) := S.image (fun n : ℕ => (n : ZMod q))
  have ⟨hE_card, hE_free⟩ := embed_zmod_apFree hq_gt hS_sub hS_free
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hE_bound : (E.card : ℝ) ≤ (q : ℝ) * Real.exp (-c * Real.log (q : ℝ) ^ ε) := by
    by_contra! hlt
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    have hα_gt : Real.exp (-c * Real.log (q : ℝ) ^ ε) < α := by
      dsimp only [α]
      rwa [lt_div_iff₀ hq_pos, mul_comm]
    have hα_pos : 0 < α := lt_trans (Real.exp_pos _) hα_gt
    have hα3q : 2 ≤ α ^ 3 * (q : ℝ) := by
      have hpow : Real.exp (-c * Real.log (q : ℝ) ^ ε) ^ 3 ≤ α ^ 3 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hα_gt.le 3
      exact hdense_q.trans (mul_le_mul_of_nonneg_right hpow hq_pos.le)
    have hvn := h1 q E hE_free hα3q
    obtain ⟨ξ, hspec⟩ := h2 q f (balanced_abs_le_one E)
    have hchain : (q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
        (q : ℝ) * ∑ h₁ : ZMod q,
          ‖∑ x : ZMod q, ((f x * f (x + h₁) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 :=
      hvn.trans hspec
    have hspec_div : (α ^ 4 / 8) ^ 8 * (q : ℝ) ^ 3 ≤
        ∑ h₁ : ZMod q,
          ‖∑ x : ZMod q, ((f x * f (x + h₁) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
      apply le_of_mul_le_mul_left _ hq_pos
      calc
        (q : ℝ) * ((α ^ 4 / 8) ^ 8 * (q : ℝ) ^ 3) = (q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 := by ring
        _ ≤ _ := hchain
    have hη_pos : 0 < (α ^ 4 / 8) ^ 8 := by positivity
    obtain ⟨U, hU1, hU2⟩ := h3 q f (balanced_abs_le_one E) ξ ((α ^ 4 / 8) ^ 8) hη_pos hspec_div
    exact hE_free (h4_q E hlt ⟨ξ, U, hU1, hU2⟩)
  have h2m_le_q : (2 : ℝ) ^ m ≤ (q : ℝ) := by
    have : N ≤ q := by omega
    exact_mod_cast this
  have hq_le_4 : (q : ℝ) ≤ 4 * (2 : ℝ) ^ m := by
    have : q ≤ 4 * N := by omega
    exact_mod_cast this
  have hlog_le : (m : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
    calc
      (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) := (Real.log_pow (2 : ℝ) m).symm
      _ ≤ Real.log (q : ℝ) := Real.log_le_log (by positivity) h2m_le_q
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hrpow_le : (m : ℝ) ^ ε * Real.log 2 ^ ε ≤ Real.log (q : ℝ) ^ ε := by
    rw [← Real.mul_rpow hm_nonneg hlog2_pos.le]
    exact Real.rpow_le_rpow (mul_nonneg hm_nonneg hlog2_pos.le) hlog_le hε0.le
  have hexp_le : Real.exp (-c * Real.log (q : ℝ) ^ ε) ≤
      Real.exp (-(c * Real.log 2 ^ ε) * (m : ℝ) ^ ε) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hrpow_le hc.le
    linarith
  calc
    (r 4 (2 ^ m) : ℝ) = (S.card : ℝ) := by exact_mod_cast hr_eq
    _ = (E.card : ℝ) := by exact_mod_cast hE_card.symm
    _ ≤ (q : ℝ) * Real.exp (-c * Real.log (q : ℝ) ^ ε) := hE_bound
    _ ≤ (4 * (2 : ℝ) ^ m) * Real.exp (-(c * Real.log 2 ^ ε) * (m : ℝ) ^ ε) :=
      mul_le_mul hq_le_4 hexp_le (Real.exp_nonneg _) (by positivity)
    _ = 4 * (2 : ℝ) ^ m * Real.exp (-(c * Real.log 2 ^ ε) * (m : ℝ) ^ ε) := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R3
