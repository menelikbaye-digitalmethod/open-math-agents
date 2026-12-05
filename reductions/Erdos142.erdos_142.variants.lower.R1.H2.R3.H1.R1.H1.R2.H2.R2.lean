import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2
-- Credit: @Saschadss

/-!
# Iterated polylogarithmic density-increment reduction for multicolor van der Waerden (k >= 4)

Reduces the quasipolynomial multicolor van der Waerden bound on `[0, N)` for `k >= 4`
to a single-step polylogarithmic density increment on an arithmetic sub-progression for
`k`-AP-free sets, split into `k = 4` (`H1`) and `k >= 5` (`H2`).

Inside `main`, we prove:
1. Affine pullback invariance of `k`-AP-freeness along arithmetic sub-progressions.
2. Inductive density-increment iteration engine: starting from density `>= 1 / r`,
   a single-step multiplicative gain `1 + c / L^q` with log-length loss `C * L^B`
   (where `L = 2 + log r`) doubles the density every `ceil(L^q / c)` steps via Bernoulli's
   inequality, reaching density `> 1` in `O(L^(q + 1))` steps and thus contradicting
   `k`-AP-freeness once `log N >= K * L^(B + q + 1)`.
3. Color-class pigeonhole on `Finset.range N` to conclude the monochromatic `k`-AP.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2

open Finset Real

/-- One-step polylogarithmic density increment on an arithmetic sub-progression for `4`-AP-free sets. -/
def H1 : Prop :=
  ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
    ∀ (N : ℕ) (A : Finset ℕ),
      A ⊆ Finset.range N → 0 < A.card →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
        a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

/-- One-step polylogarithmic density increment on an arithmetic sub-progression for `k`-AP-free sets (`k >= 5`). -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
      ∀ (N : ℕ) (A : Finset ℕ),
        A ⊆ Finset.range N → 0 < A.card →
        C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) →
        ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
          a + (N' - 1) * d < N ∧
          Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
            (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

lemma pullback_ap_free {k a d N' : ℕ} {A : Finset ℕ}
    (hd : 0 < d)
    (hfree : ¬ ∃ x y : ℕ, 0 < y ∧ ∀ i : Fin k, x + i.val * y ∈ A) :
    ¬ ∃ x y : ℕ, 0 < y ∧
      ∀ i : Fin k, x + i.val * y ∈ (Finset.range N').filter (fun j => a + j * d ∈ A) := by
  rintro ⟨x, y, hy, hmem⟩
  apply hfree
  refine ⟨a + x * d, y * d, Nat.mul_pos hy hd, fun i => ?_⟩
  have hi := (Finset.mem_filter.mp (hmem i)).2
  have heq : a + x * d + i.val * (y * d) = a + (x + i.val * y) * d := by ring
  rwa [heq]

lemma iterate_increment {k : ℕ} {C c : ℝ} {B q : ℕ}
    (hC : 1 ≤ C) (hc : 0 < c)
    (hstep : ∀ (N : ℕ) (A : Finset ℕ),
      A ⊆ Finset.range N → 0 < A.card →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
        a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ))
    {r N₀ : ℕ} (hr : 0 < r) (hN₀ : 0 < N₀) {A₀ : Finset ℕ}
    (hsub₀ : A₀ ⊆ Finset.range N₀)
    (hfree₀ : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A₀)
    (hdens₀ : (1 : ℝ) / (r : ℝ) ≤ (A₀.card : ℝ) / (N₀ : ℝ))
    (t : ℕ)
    (ht : ((t : ℝ) + 1) * C * (2 + Real.log (r : ℝ)) ^ B ≤ Real.log (N₀ : ℝ)) :
    ∃ (N : ℕ) (A : Finset ℕ),
      0 < N ∧ A ⊆ Finset.range N ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) ∧
      Real.log (N₀ : ℝ) - (t : ℝ) * C * (2 + Real.log (r : ℝ)) ^ B ≤ Real.log (N : ℝ) ∧
      (1 + c / (2 + Real.log (r : ℝ)) ^ q) ^ t / (r : ℝ) ≤ (A.card : ℝ) / (N : ℝ) := by
  let L : ℝ := 2 + Real.log (r : ℝ)
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr)
  have hL2 : 2 ≤ L := by dsimp [L]; linarith
  have hLpos : 0 < L := by linarith
  have hCpos : 0 < C := by linarith
  have hCLB_nn : 0 ≤ C * L ^ B := by positivity
  have hη_nn : 0 ≤ c / L ^ q := by positivity
  induction t with
  | zero =>
    refine ⟨N₀, A₀, hN₀, hsub₀, hfree₀, ?_, ?_⟩
    · simp
    · simpa using hdens₀
  | succ t ih =>
    have ht_prev : ((t : ℝ) + 1) * C * L ^ B ≤ Real.log (N₀ : ℝ) := by
      have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
      have ht' : (((t : ℝ) + 1) + 1) * C * L ^ B ≤ Real.log (N₀ : ℝ) := by
        simpa [L, hcast] using ht
      nlinarith
    obtain ⟨N, A, hNpos, hsub, hfree, hlogN, hdens⟩ := ih ht_prev
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hpow_ge1 : (1 : ℝ) ≤ (1 + c / L ^ q) ^ t := one_le_pow₀ (by linarith)
    have hdens_ge_inv : (1 : ℝ) / (r : ℝ) ≤ (A.card : ℝ) / (N : ℝ) := by
      calc
        (1 : ℝ) / (r : ℝ) ≤ (1 + c / L ^ q) ^ t / (r : ℝ) :=
          div_le_div_of_nonneg_right hpow_ge1 hrpos.le
        _ ≤ (A.card : ℝ) / (N : ℝ) := hdens
    have hAposR : (0 : ℝ) < (A.card : ℝ) := by
      have hpos : (0 : ℝ) < (A.card : ℝ) / (N : ℝ) := lt_of_lt_of_le (by positivity) hdens_ge_inv
      exact (div_pos_iff_of_pos_right hNposR).mp hpos
    have hApos : 0 < A.card := by exact_mod_cast hAposR
    have hcard_le : (A.card : ℝ) ≤ (N : ℝ) := by
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      exact_mod_cast this
    have hratio_ge1 : (1 : ℝ) ≤ (N : ℝ) / (A.card : ℝ) := (one_le_div hAposR).mpr hcard_le
    have hratio_le : (N : ℝ) / (A.card : ℝ) ≤ (r : ℝ) := by
      rw [div_le_iff₀ hAposR]
      have h1 : (N : ℝ) ≤ (A.card : ℝ) * (r : ℝ) := by
        have h2 := (div_le_div_iff₀ hrpos hNposR).mp hdens_ge_inv
        linarith
      linarith
    let LA : ℝ := 2 + Real.log ((N : ℝ) / (A.card : ℝ))
    have hLA_ge2 : 2 ≤ LA := by
      dsimp [LA]
      linarith [Real.log_nonneg hratio_ge1]
    have hLA_le : LA ≤ L := by
      dsimp [LA, L]
      linarith [Real.log_le_log (by positivity) hratio_le]
    have hLA_pos : 0 < LA := by linarith
    have hCLA_le : C * LA ^ B ≤ C * L ^ B := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLA_pos.le hLA_le B) hCpos.le
    have hlogN_ge_CLB : C * L ^ B ≤ Real.log (N : ℝ) := by
      have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
      have ht' : (((t : ℝ) + 1) + 1) * C * L ^ B ≤ Real.log (N₀ : ℝ) := by
        simpa [L, hcast] using ht
      change Real.log (N₀ : ℝ) - (t : ℝ) * C * L ^ B ≤ Real.log (N : ℝ) at hlogN
      linarith
    obtain ⟨a, d, N', hd, hN'pos, _, hlogN', hdens'⟩ :=
      hstep N A hsub hApos (hCLA_le.trans hlogN_ge_CLB) hfree
    let A' := (Finset.range N').filter (fun i => a + i * d ∈ A)
    refine ⟨N', A', hN'pos, Finset.filter_subset _ _, pullback_ap_free hd hfree, ?_, ?_⟩
    · have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      change Real.log (N₀ : ℝ) - (t : ℝ) * C * L ^ B ≤ Real.log (N : ℝ) at hlogN
      change Real.log (N : ℝ) - C * LA ^ B ≤ Real.log (N' : ℝ) at hlogN'
      change Real.log (N₀ : ℝ) - ((t : ℝ) + 1) * C * L ^ B ≤ Real.log (N' : ℝ)
      linarith
    · have hpow_LA : LA ^ q ≤ L ^ q := pow_le_pow_left₀ hLA_pos.le hLA_le q
      have hdiv_ge : c / L ^ q ≤ c / LA ^ q :=
        div_le_div_of_nonneg_left hc.le (pow_pos hLA_pos q) hpow_LA
      have hstep_ge : 1 + c / L ^ q ≤ 1 + c / LA ^ q := by linarith
      change (1 + c / LA ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤ (A'.card : ℝ) / (N' : ℝ) at hdens'
      calc
        (1 + c / L ^ q) ^ (t + 1) / (r : ℝ)
            = (1 + c / L ^ q) * ((1 + c / L ^ q) ^ t / (r : ℝ)) := by rw [pow_succ]; ring
        _ ≤ (1 + c / LA ^ q) * ((A.card : ℝ) / (N : ℝ)) := by
            apply mul_le_mul hstep_ge hdens (by positivity) (by positivity)
        _ ≤ (A'.card : ℝ) / (N' : ℝ) := hdens'

lemma vdw_of_increment {k : ℕ} (hk : 4 ≤ k)
    (hinc : ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
      ∀ (N : ℕ) (A : Finset ℕ),
        A ⊆ Finset.range N → 0 < A.card →
        C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) →
        ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
          a + (N' - 1) * d < N ∧
          Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
            (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)) :
    ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
      ∀ N r : ℕ, 0 < r → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ) →
        ∀ color : ℕ → Fin r, ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧
          ∀ i : Fin k, color (a + i.val * d) = color a := by
  classical
  obtain ⟨C, c, B, q, hC, hc, hc1, hB, hstep⟩ := hinc
  let D : ℕ := B + q + 1
  let K : ℝ := 9 * C / c
  have hK1 : 1 ≤ K := by
    dsimp [K]
    rw [one_le_div hc]
    linarith
  have hDpos : 0 < D := by dsimp [D]; omega
  refine ⟨K, D, hK1, hDpos, fun N r hr hlogN color => ?_⟩
  let L : ℝ := 2 + Real.log (r : ℝ)
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr)
  have hL2 : 2 ≤ L := by dsimp [L]; linarith
  have hLpos : 0 < L := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    have hLD_pos : 0 < L ^ D := pow_pos hLpos D
    have hKpos : 0 < K := by linarith
    exact lt_of_lt_of_le (mul_pos hKpos hLD_pos) hlogN
  have hNpos : 0 < N := by
    by_contra! hN0
    have hNeq : N = 0 := Nat.eq_zero_of_le_zero hN0
    rw [hNeq, Nat.cast_zero, Real.log_zero] at hlogN_pos
    exact lt_irrefl 0 hlogN_pos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  -- Color-class pigeonhole on Finset.range N
  have hex_col : ∃ col : Fin r,
      (1 : ℝ) / (r : ℝ) ≤ (((Finset.range N).filter (fun x => color x = col)).card : ℝ) / (N : ℝ) := by
    by_contra! hsmall
    have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    have hsum_lt :
        ∑ col : Fin r, (((Finset.range N).filter (fun x => color x = col)).card : ℝ) <
          ∑ _col : Fin r, (N : ℝ) / (r : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty hne
      intro col _
      have h1 := hsmall col
      rw [div_lt_div_iff₀ hNposR hrpos] at h1
      rw [lt_div_iff₀ hrpos]
      linarith
    have hsum_eq :
        (∑ col : Fin r, ((Finset.range N).filter (fun x => color x = col)).card) = N := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := color)
        (s := Finset.range N) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_range] at hfib
      exact hfib.symm
    have hsum_eqR :
        ∑ col : Fin r, (((Finset.range N).filter (fun x => color x = col)).card : ℝ) = (N : ℝ) := by
      exact_mod_cast hsum_eq
    have hrhs : ∑ _col : Fin r, (N : ℝ) / (r : ℝ) = (N : ℝ) := by
      simp [Finset.sum_const, Fintype.card_fin]
      field_simp [hrpos.ne']
    linarith
  obtain ⟨col, hcol⟩ := hex_col
  let A₀ := (Finset.range N).filter (fun x => color x = col)
  have hnotfree : ¬ (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A₀) := by
    intro hfree₀
    let m : ℕ := ⌈L ^ q / c⌉₊
    let s : ℕ := ⌈L⌉₊
    let T : ℕ := 2 * s * m
    have hLq_ge1 : (1 : ℝ) ≤ L ^ q := one_le_pow₀ (by linarith)
    have hLq_div_ge1 : (1 : ℝ) ≤ L ^ q / c := (one_le_div hc).mpr (hc1.trans hLq_ge1)
    have hm_ge : L ^ q / c ≤ (m : ℝ) := Nat.le_ceil _
    have hm_le : (m : ℝ) ≤ 2 * (L ^ q / c) := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ q / c)
      dsimp [m]
      linarith
    have hs_ge : L ≤ (s : ℝ) := Nat.le_ceil _
    have hs_le : (s : ℝ) ≤ 2 * L := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ L)
      dsimp [s]
      linarith
    have hs_pos : 0 < s := by
      have : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le hLpos hs_ge
      exact_mod_cast this
    have hT_le : (T : ℝ) + 1 ≤ 9 / c * L ^ (q + 1) := by
      have hTm : (T : ℝ) = 2 * (s : ℝ) * (m : ℝ) := by dsimp [T]; push_cast; ring
      have hmul : (s : ℝ) * (m : ℝ) ≤ (2 * L) * (2 * (L ^ q / c)) :=
        mul_le_mul hs_le hm_le (by positivity) (by positivity)
      have h1 : (1 : ℝ) ≤ 1 / c * L ^ (q + 1) := by
        rw [one_div, ← div_eq_inv_mul, one_le_div hc]
        have : (1 : ℝ) ≤ L ^ (q + 1) := one_le_pow₀ (by linarith)
        linarith
      have hring : 2 * ((2 * L) * (2 * (L ^ q / c))) = 8 / c * L ^ (q + 1) := by
        rw [pow_succ]
        field_simp [hc.ne']
        ring
      have hring2 : 8 / c * L ^ (q + 1) + 1 / c * L ^ (q + 1) = 9 / c * L ^ (q + 1) := by ring
      linarith
    have hbudget : ((T : ℝ) + 1) * C * L ^ B ≤ Real.log (N : ℝ) := by
      have hCpos : 0 < C := by linarith
      calc
        ((T : ℝ) + 1) * C * L ^ B ≤ (9 / c * L ^ (q + 1)) * C * L ^ B := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_right hT_le hCpos.le
          · positivity
        _ = K * L ^ D := by
          dsimp [K, D]
          rw [show B + q + 1 = (q + 1) + B by omega, pow_add]
          ring
        _ ≤ Real.log (N : ℝ) := hlogN
    obtain ⟨N', A', hN'pos, hsub', _, _, hdens'⟩ :=
      iterate_increment hC hc hstep hr hNpos (Finset.filter_subset _ _) hfree₀ hcol T hbudget
    -- Show (1 + c / L^q)^T > r, contradicting A'.card / N' <= 1
    have hη_nn : 0 ≤ c / L ^ q := by positivity
    have hdouble : (2 : ℝ) ≤ (1 + c / L ^ q) ^ m := by
      have hbern : 1 + (m : ℝ) * (c / L ^ q) ≤ (1 + c / L ^ q) ^ m :=
        one_add_mul_le_pow (by linarith) m
      have hmη : 1 ≤ (m : ℝ) * (c / L ^ q) := by
        have := mul_le_mul_of_nonneg_right hm_ge hη_nn
        have hcancel : (L ^ q / c) * (c / L ^ q) = 1 := by
          field_simp [hc.ne', (pow_pos hLpos q).ne']
        linarith
      linarith
    have hpow_gt_r : (r : ℝ) < (1 + c / L ^ q) ^ T := by
      have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h1 : (r : ℝ) < Real.exp L := by
        rw [← Real.exp_log hrpos]
        exact Real.exp_lt_exp.mpr (by dsimp [L]; linarith)
      have h2 : Real.exp L ≤ Real.exp (s : ℝ) := Real.exp_le_exp.mpr hs_ge
      have h3 : Real.exp (s : ℝ) < (4 : ℝ) ^ s := by
        have hEq : Real.exp (s : ℝ) = (Real.exp 1) ^ s := by
          rw [← Real.exp_nat_mul]; simp
        rw [hEq]
        exact pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le hs_pos.ne'
      have h4 : (4 : ℝ) ^ s = (2 : ℝ) ^ (2 * s) := by
        rw [pow_mul]
        norm_num
      have h5 : (2 : ℝ) ^ (2 * s) ≤ (1 + c / L ^ q) ^ T := by
        have hTpow : (1 + c / L ^ q) ^ T = ((1 + c / L ^ q) ^ m) ^ (2 * s) := by
          dsimp [T]
          rw [mul_comm (2 * s) m, pow_mul]
        rw [hTpow]
        exact pow_le_pow_left₀ (by norm_num) hdouble (2 * s)
      linarith
    have hgt1 : (1 : ℝ) < (A'.card : ℝ) / (N' : ℝ) := by
      have h1 : (1 : ℝ) < (1 + c / L ^ q) ^ T / (r : ℝ) := (one_lt_div hrpos).mpr hpow_gt_r
      exact lt_of_lt_of_le h1 hdens'
    have hle1 : (A'.card : ℝ) / (N' : ℝ) ≤ 1 := by
      have hN'posR : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast hN'pos
      rw [div_le_one hN'posR]
      have hcard := Finset.card_le_card hsub'
      rw [Finset.card_range] at hcard
      exact_mod_cast hcard
    linarith
  push Not at hnotfree
  obtain ⟨a, d, hd, hmem⟩ := hnotfree
  have hlast := (Finset.mem_filter.mp (hmem ⟨k - 1, by omega⟩)).1
  have hbound : a + (k - 1) * d < N := Finset.mem_range.mp hlast
  have hc0 : color a = col := by
    have := (Finset.mem_filter.mp (hmem ⟨0, by omega⟩)).2
    simpa using this
  refine ⟨a, d, hd, hbound, fun i => ?_⟩
  exact ((Finset.mem_filter.mp (hmem i)).2).trans hc0.symm

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2.H2 := by
  intro h4 h5 k hk
  rcases eq_or_lt_of_le hk with rfl | hk5
  · exact vdw_of_increment (by omega) h4
  · exact vdw_of_increment (by omega) (h5 k hk5)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2
