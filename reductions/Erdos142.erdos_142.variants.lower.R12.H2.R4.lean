import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12
import Mathlib.Tactic

-- Reduction Erdos142.erdos_142.variants.lower.R12.H2.R4 of step Erdos142.erdos_142.variants.lower.R12.H2
-- Credit: @JustinFleenor

/-!
# Length Monotonicity, Modulo-`q` Fiber Submultiplicativity, and Binary-Cube Prime-Scale Reduction

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R12.H2` (uniform logarithmic power saving
`r k N ≤ N / (log N) ^ (1 + ε)` across all composite progression lengths `k ≥ 4`) to prime
interval lengths `p` and pure power-of-two progression lengths `4` and `2 ^ m` (`m ≥ 3`),
separating `k = 4` (Green–Tao quadratic Fourier analysis) from higher binary-cube lengths `2 ^ m`:

Unconditionally proved below:
1. `r_mono_length`: upward progression-length monotonicity `r k N ≤ r L N` whenever `1 < k ≤ L`,
   allowing every composite `k ≥ 4` to be majorized by a pure power of two `2 ^ m ≥ k`.
2. `r_mono_scale` and `r_mul_le`: decomposing `[1, q * M]` into `q` residue-class progressions
   `x ≡ r₀ + 1 (mod q)` establishes exact stride-`q` submultiplicativity `r k (q * M) ≤ q * r k M`
   for all `k > 1` and `q ≥ 1`.

This splits `R12.H2` into:
- `H1`: every composite `k ≥ 4` equals `4` or satisfies `k ≤ 2 ^ m` for some `m ≥ 3` (`¬ Prime (2 ^ m)`).
- `H2`: `√N`-scale Bertrand prime-multiple bracketing (`N ≤ q * p ≤ 2 * N` with `p ≥ 3` prime and
  `log N ≤ 2 * log p`) and logarithmic constant absorption from `1 + 2 * ε` to `1 + ε`.
- `H3`: `4`-AP logarithmic power saving on prime interval scales `r 4 p`.
- `H4`: higher binary-cube `(2 ^ m)`-AP (`m ≥ 3`) logarithmic power saving on prime interval scales
  `r (2 ^ m) p` with `m`-dependent constants `C > 0`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R4

open Asymptotics Erdos142 Filter Real
open scoped Classical Topology BigOperators

/-- Every composite progression length `k ≥ 4` is either `4` or bounded above by a composite
power of two `2 ^ m` with `m ≥ 3`. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ¬ Nat.Prime k →
    k = 4 ∨ ∃ m : ℕ, 3 ≤ m ∧ k ≤ 2 ^ m ∧ ¬ Nat.Prime (2 ^ m)

/-- Square-root-scale Bertrand prime-multiple bracketing `N ≤ q * p` and logarithmic prefactor
absorption from exponent `1 + 2 * ε` to `1 + ε`. -/
def H2 : Prop :=
  ∀ (C ε : ℝ), 0 < C → 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∃ p q : ℕ, p.Prime ∧ 3 ≤ p ∧ 1 ≤ q ∧ N ≤ q * p ∧
      C * ((q * p : ℕ) : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * ε) ≤
        (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε)

/-- `4`-AP logarithmic power saving on prime interval lengths `p ≥ 3`. -/
def H3 : Prop :=
  ∃ ε₄ : ℝ, 0 < ε₄ ∧ ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ p : ℕ, p.Prime → 3 ≤ p →
    (r 4 p : ℝ) ≤ C₄ * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * ε₄)

/-- Binary-cube `(2 ^ m)`-AP (`m ≥ 3`) logarithmic power saving on prime interval lengths `p ≥ 3`
with `m`-dependent constants `C > 0`. -/
def H4 : Prop :=
  ∃ ε₈ : ℝ, 0 < ε₈ ∧ ∀ m : ℕ, 3 ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → 3 ≤ p →
    (r (2 ^ m) p : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * ε₈)

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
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

lemma le_r_of_apFree {k N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨T, hT, -, rfl⟩
    simpa using Finset.card_le_card hT
  · exact ⟨S, hS, hf, rfl⟩

/-- Upward monotonicity in progression length: `r k N ≤ r L N` whenever `1 < k ≤ L`. -/
theorem r_mono_length {k L : ℕ} (hk : 1 < k) (hkL : k ≤ L) (N : ℕ) :
    r k N ≤ r L N := by
  obtain ⟨S, hS, hf, hr⟩ := exists_maximizer hk N
  rw [hr]
  have hfL : (S : Set ℕ).IsAPOfLengthFree L := by
    rw [apFree_iff (lt_of_lt_of_le hk hkL)]
    rintro ⟨a, d, hd, hL⟩
    exact (apFree_iff hk).mp hf ⟨a, d, hd, fun i hi => hL i (lt_of_lt_of_le hi hkL)⟩
  exact le_r_of_apFree hS hfL

theorem r_mono_scale {k : ℕ} (hk : 1 < k) {M N : ℕ} (hMN : M ≤ N) :
    r k M ≤ r k N := by
  obtain ⟨S, hS, hf, hr⟩ := exists_maximizer hk M
  rw [hr]
  exact le_r_of_apFree (hS.trans (Finset.Icc_subset_Icc_right hMN)) hf

/-- Modulo-`q` residue-fiber submultiplicativity: `r k (q * M) ≤ q * r k M`. -/
theorem r_mul_le {k q : ℕ} (hk : 1 < k) (hq : 0 < q) (M : ℕ) :
    r k (q * M) ≤ q * r k M := by
  obtain ⟨S, hS, hf, hr⟩ := exists_maximizer hk (q * M)
  rw [hr]
  have hfib_sum : S.card =
      ∑ r0 ∈ Finset.range q, (S.filter (fun x => (x - 1) % q = r0)).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun x => (x - 1) % q)
      (fun x _ => Finset.mem_range.mpr (Nat.mod_lt (x - 1) hq))
  rw [hfib_sum]
  have hfib_le : ∀ r0 ∈ Finset.range q,
      (S.filter (fun x => (x - 1) % q = r0)).card ≤ r k M := by
    intro r0 hr0
    let F := S.filter (fun x => (x - 1) % q = r0)
    let T := F.image (fun x => (x - 1) / q + 1)
    have hrec : ∀ x ∈ F, x = q * ((x - 1) / q) + r0 + 1 := by
      intro x hx
      obtain ⟨hxS, hmod⟩ := Finset.mem_filter.mp hx
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hS hxS)).1
      have hdm := Nat.div_add_mod (x - 1) q
      omega
    have hT_sub : T ⊆ Finset.Icc 1 M := by
      intro y hy
      obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hy
      have hx_hi : x ≤ q * M := (Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hxF).1)).2
      have hx_eq := hrec x hxF
      have hdiv_lt : (x - 1) / q < M := by nlinarith
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩
    have hT_card : T.card = F.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      change (x - 1) / q + 1 = (y - 1) / q + 1 at hxy
      have hdiv_eq : (x - 1) / q = (y - 1) / q := by omega
      rw [hrec x hx, hrec y hy, hdiv_eq]
    have hT_free : (T : Set ℕ).IsAPOfLengthFree k := by
      rw [apFree_iff hk]
      rintro ⟨a, d, hd, hterms⟩
      have ha_mem : a ∈ T := by simpa using hterms 0 (by omega)
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hT_sub ha_mem)).1
      apply (apFree_iff hk).mp hf
      refine ⟨q * (a - 1) + r0 + 1, q * d, Nat.mul_pos hq hd, fun i hi => ?_⟩
      have hiT : a + i * d ∈ T := hterms i hi
      obtain ⟨x, hxF, hxeq⟩ := Finset.mem_image.mp hiT
      change (x - 1) / q + 1 = a + i * d at hxeq
      have hdiv_i : (x - 1) / q = (a - 1) + i * d := by omega
      have hval : q * (a - 1) + r0 + 1 + i * (q * d) = x := by
        rw [hrec x hxF, hdiv_i]
        ring
      rw [hval]
      exact (Finset.mem_filter.mp hxF).1
    change F.card ≤ r k M
    rw [← hT_card]
    exact le_r_of_apFree hT_sub hT_free
  calc
    ∑ r0 ∈ Finset.range q, (S.filter (fun x => (x - 1) % q = r0)).card
      ≤ ∑ _r0 ∈ Finset.range q, r k M := Finset.sum_le_sum hfib_le
    _ = q * r k M := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R12.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨ε₄, hε₄, C₄, hC₄, hbound₄⟩ := h3
  obtain ⟨ε₈, hε₈, hbound₈⟩ := h4
  let ε := min ε₄ ε₈
  have hε : 0 < ε := lt_min hε₄ hε₈
  refine ⟨ε, hε, fun k hk4 hcomp => ?_⟩
  have hk_gt1 : 1 < k := by omega
  have hprime_scale : ∃ L : ℕ, k ≤ L ∧ ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → 3 ≤ p →
      (r L p : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * ε) := by
    rcases h1 k hk4 hcomp with rfl | ⟨m, hm3, hkm, _⟩
    · refine ⟨4, le_rfl, C₄, hC₄, fun p hp hp3 => (hbound₄ p hp hp3).trans ?_⟩
      have h1lt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
      have hlog_ge : 1 ≤ Real.log (p : ℝ) := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        exact Real.exp_one_lt_three.le.trans hp3R
      have hexp : 1 + 2 * ε ≤ 1 + 2 * ε₄ := by linarith [min_le_left ε₄ ε₈]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hlog_ge hexp)
    · obtain ⟨C, hC, hCm⟩ := hbound₈ m hm3
      refine ⟨2 ^ m, hkm, C, hC, fun p hp hp3 => (hCm p hp hp3).trans ?_⟩
      have hlog_ge : 1 ≤ Real.log (p : ℝ) := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        exact Real.exp_one_lt_three.le.trans hp3R
      have hexp : 1 + 2 * ε ≤ 1 + 2 * ε₈ := by linarith [min_le_right ε₄ ε₈]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hlog_ge hexp)
  obtain ⟨L, hkL, C, hC, hL_bound⟩ := hprime_scale
  have hL_gt1 : 1 < L := lt_of_lt_of_le hk_gt1 hkL
  filter_upwards [h2 C ε hC hε] with N ⟨p, q, hpP, hp3, hq1, hNqp, hAbsorb⟩
  have hnat_chain : r k N ≤ q * r L p := by
    calc
      r k N ≤ r L N := r_mono_length hk_gt1 hkL N
      _ ≤ r L (q * p) := r_mono_scale hL_gt1 hNqp
      _ ≤ q * r L p := r_mul_le hL_gt1 (by omega) p
  calc
    (r k N : ℝ)
      ≤ (q : ℝ) * (r L p : ℝ) := by exact_mod_cast hnat_chain
    _ ≤ (q : ℝ) * (C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * ε)) :=
        mul_le_mul_of_nonneg_left (hL_bound p hpP hp3) (by positivity)
    _ = C * ((q * p : ℕ) : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * ε) := by
        push_cast; ring
    _ ≤ (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε) := hAbsorb

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R4
