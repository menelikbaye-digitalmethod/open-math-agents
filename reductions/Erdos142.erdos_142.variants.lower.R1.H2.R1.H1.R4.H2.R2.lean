import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R4.H2.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R4.H2
-- Credit: @Saschadss

/-!
# Single-step polylogarithmic density-increment reduction for the k >= 5 potential shrink

Reduces `Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R4.H2` (existence of a strictly shorter
occupied arithmetic progression `2 ≤ M < N` preserving the potential `log log N - C * p ^ β`
for every `k >= 5`) directly to a single-step polylogarithmic density increment
`1 + c / (2 + log (N / |A|)) ^ q` on arithmetic sub-progressions of `Finset.range N`,
split into `k = 5` (`H1`) and `k >= 6` (`H2`).

Unlike polynomial-gain concavity reductions (`u + c p ^ ν ≤ p`), this reduction needs only
an inverse-polylogarithmic multiplicative density boost (`1 + c / L ^ q`):
1. One-to-zero index shift `Finset.Icc 1 N → Finset.range N` preserving `k`-AP-freeness.
2. Strict density gain `(1 + c / L ^ q) * (|S| / N) ≤ |U| / M` forces `M < N` by rigidity
   of length-`N` progressions inside `[1, N]`.
3. Square-root potential (`β = 1/2`, `C = 1`) gains `√p - √u ≥ c / (2^(q+2) * p^(q+1))`
   from `Real.one_sub_inv_le_log_of_pos`.
4. Taylor domination `exp (√p) ≥ p^(B+q+1) / (2*(B+q+1))!` bounds the log-log length loss
   `log log N - log log M ≤ (log N - log M) / log M` strictly below `√p - √u`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R2

open Finset Real

/-- One-step polylogarithmic density increment on an arithmetic sub-progression for `5`-AP-free sets. -/
def H1 : Prop :=
  ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
    ∀ (N : ℕ) (A : Finset ℕ),
      A ⊆ Finset.range N → 0 < A.card →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 5, a + i.val * d ∈ A) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
        a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

/-- One-step polylogarithmic density increment on an arithmetic sub-progression for `k`-AP-free sets (`k >= 6`). -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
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

lemma shift_icc_to_range {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∃ A₀ : Finset ℕ, A₀ ⊆ Finset.range N ∧ A₀.card = S.card ∧
      (∀ y : ℕ, y ∈ A₀ ↔ y + 1 ∈ S) ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A₀ := by
  classical
  let A₀ : Finset ℕ := S.image (fun x => x - 1)
  have hsub : A₀ ⊆ Finset.range N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxI := Finset.mem_Icc.mp (hS hx)
    exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn (fun x : ℕ => x - 1) (S : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    have hxI := Finset.mem_Icc.mp (hS hx)
    have hyI := Finset.mem_Icc.mp (hS hy)
    omega
  have hcard : A₀.card = S.card := Finset.card_image_of_injOn hinj
  have hiff : ∀ y : ℕ, y ∈ A₀ ↔ y + 1 ∈ S := by
    intro y
    constructor
    · intro hy
      obtain ⟨x, hxS, hxeq⟩ := Finset.mem_image.mp hy
      have hxI := Finset.mem_Icc.mp (hS hxS)
      have hval : y + 1 = x := by omega
      rwa [hval]
    · intro hy1
      exact Finset.mem_image.mpr ⟨y + 1, hy1, by omega⟩
  refine ⟨A₀, hsub, hcard, hiff, ?_⟩
  rintro ⟨a, d, hd, hmem⟩
  apply hfree
  refine ⟨a + 1, d, hd, fun i hi => ?_⟩
  have hm := (hiff (a + i * d)).mp (hmem ⟨i, hi⟩)
  have hval : a + 1 + i * d = a + i * d + 1 := by omega
  rwa [hval]

lemma log_gain_of_step {c L p : ℝ} {q : ℕ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hL2 : 2 ≤ L) (hL2p : L ≤ 2 * p) :
    c / ((2 : ℝ) ^ (q + 1) * p ^ q) ≤ Real.log (1 + c / L ^ q) := by
  have hLpos : 0 < L := by linarith
  have hppos : 0 < p := by linarith
  let x : ℝ := c / L ^ q
  have hxpos : 0 < x := div_pos hc (pow_pos hLpos q)
  have hxle1 : x ≤ 1 := by
    dsimp [x]
    rw [div_le_one (pow_pos hLpos q)]
    have hLq1 : (1 : ℝ) ≤ L ^ q := one_le_pow₀ (by linarith)
    linarith
  have hlogx : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) :=
    Real.one_sub_inv_le_log_of_pos (by linarith)
  have hx2 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    have h1x : 0 < 1 + x := by linarith
    have hEq : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [h1x.ne']; ring
    rw [hEq]
    exact div_le_div_of_nonneg_left hxpos.le h1x (by linarith)
  have hLq_le : L ^ q ≤ (2 : ℝ) ^ q * p ^ q := by
    have := pow_le_pow_left₀ hLpos.le hL2p q
    rwa [mul_pow] at this
  have hx_ge : c / ((2 : ℝ) ^ (q + 1) * p ^ q) ≤ x / 2 := by
    dsimp [x]
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    rw [pow_succ]
    nlinarith
  exact hx_ge.trans (hx2.trans hlogx)

lemma sqrt_gain_of_drop {c p u : ℝ} {q : ℕ}
    (hc : 0 < c) (hp1 : 1 ≤ p) (hu0 : 0 < u)
    (hdrop : c / ((2 : ℝ) ^ (q + 1) * p ^ q) ≤ p - u) :
    c / ((2 : ℝ) ^ (q + 2) * p ^ (q + 1)) ≤ Real.sqrt p - Real.sqrt u := by
  have hppos : 0 < p := by linarith
  have hpos_rhs : 0 < c / ((2 : ℝ) ^ (q + 1) * p ^ q) := by positivity
  have hu_le_p : u ≤ p := by linarith
  have hsum_pos : 0 < Real.sqrt p + Real.sqrt u := by
    have : 0 < Real.sqrt p := Real.sqrt_pos.mpr hppos
    linarith [Real.sqrt_nonneg u]
  have hsum_le : Real.sqrt p + Real.sqrt u ≤ 2 * p := by
    have h1 : Real.sqrt u ≤ Real.sqrt p := Real.sqrt_le_sqrt hu_le_p
    have h2 : Real.sqrt p ≤ p := by
      have := Real.sqrt_le_sqrt (show p ≤ p * p by nlinarith)
      rwa [Real.sqrt_mul_self hppos.le] at this
    linarith
  have hdiff : Real.sqrt p - Real.sqrt u = (p - u) / (Real.sqrt p + Real.sqrt u) := by
    rw [eq_div_iff hsum_pos.ne']
    have hsq : (Real.sqrt p - Real.sqrt u) * (Real.sqrt p + Real.sqrt u) =
        (Real.sqrt p) ^ 2 - (Real.sqrt u) ^ 2 := by ring
    rw [hsq, Real.sq_sqrt hppos.le, Real.sq_sqrt hu0.le]
  rw [hdiff]
  calc
    c / ((2 : ℝ) ^ (q + 2) * p ^ (q + 1))
        = (c / ((2 : ℝ) ^ (q + 1) * p ^ q)) / (2 * p) := by
          rw [div_div, pow_succ (2 : ℝ) (q + 1), pow_succ p q]
          ring
    _ ≤ (p - u) / (2 * p) := div_le_div_of_nonneg_right hdrop (by positivity)
    _ ≤ (p - u) / (Real.sqrt p + Real.sqrt u) :=
          div_le_div_of_nonneg_left (by linarith) hsum_pos hsum_le

lemma loglog_loss_of_step {C c E₀ p logN logM : ℝ} {B q m : ℕ}
    (hC : 0 < C) (hc : 0 < c) (hE₀ : 0 < E₀) (hp : 0 < p)
    (hlogN_pos : 0 < logN) (hlogM_pos : 0 < logM)
    (hE₀_big : 4 * C * (2 : ℝ) ^ B * (m.factorial : ℝ) * (2 : ℝ) ^ (q + 2) / c ≤ E₀)
    (hloss : logN - logM ≤ C * (2 : ℝ) ^ B * p ^ B)
    (hden : E₀ / (2 * (m.factorial : ℝ)) * p ^ (B + q + 1) ≤ logM) :
    Real.log logN - Real.log logM ≤ c / ((2 : ℝ) ^ (q + 2) * p ^ (q + 1)) := by
  have hm_fac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hlog_div : Real.log logN - Real.log logM = Real.log (logN / logM) :=
    (Real.log_div hlogN_pos.ne' hlogM_pos.ne').symm
  have hsub1 : Real.log (logN / logM) ≤ logN / logM - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hlogN_pos hlogM_pos)
  have hfrac : logN / logM - 1 = (logN - logM) / logM := by
    field_simp [hlogM_pos.ne']
  have hden_pos : 0 < E₀ / (2 * (m.factorial : ℝ)) * p ^ (B + q + 1) := by positivity
  have hstep_div : (logN - logM) / logM ≤
      (C * (2 : ℝ) ^ B * p ^ B) / (E₀ / (2 * (m.factorial : ℝ)) * p ^ (B + q + 1)) := by
    calc
      (logN - logM) / logM ≤ (C * (2 : ℝ) ^ B * p ^ B) / logM :=
        div_le_div_of_nonneg_right hloss hlogM_pos.le
      _ ≤ (C * (2 : ℝ) ^ B * p ^ B) / (E₀ / (2 * (m.factorial : ℝ)) * p ^ (B + q + 1)) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden
  have hbound : (C * (2 : ℝ) ^ B * p ^ B) / (E₀ / (2 * (m.factorial : ℝ)) * p ^ (B + q + 1)) ≤
      c / ((2 : ℝ) ^ (q + 2) * p ^ (q + 1)) := by
    have hpB_pos : 0 < p ^ B := pow_pos hp B
    have hsimp : (C * (2 : ℝ) ^ B * p ^ B) / (E₀ / (2 * (m.factorial : ℝ)) * p ^ (B + q + 1)) =
        (2 * C * (2 : ℝ) ^ B * (m.factorial : ℝ)) / (E₀ * p ^ (q + 1)) := by
      rw [show B + q + 1 = B + (q + 1) by omega, pow_add]
      field_simp [hE₀.ne', hm_fac.ne', hpB_pos.ne', (pow_pos hp (q + 1)).ne']
    rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := (div_le_iff₀ hc).mp hE₀_big
    have hmul2 : 2 * C * (2 : ℝ) ^ B * (m.factorial : ℝ) * (2 : ℝ) ^ (q + 2) ≤ E₀ * c := by
      have : 0 ≤ C * (2 : ℝ) ^ B * (m.factorial : ℝ) * (2 : ℝ) ^ (q + 2) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right hmul2 (pow_nonneg hp.le (q + 1))
    linarith
  linarith

set_option maxHeartbeats 800000 in
lemma potential_shrink_of_increment {k : ℕ}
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
    ∃ (β C₀ T B₀ : ℝ), 0 < β ∧ β < 1 ∧ 0 < C₀ ∧
      ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
        let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
        T < p → B₀ ≤ Real.log (Real.log (N : ℝ)) - C₀ * p ^ β →
          ∃ a r M : ℕ, 0 < r ∧ 2 ≤ M ∧ M < N ∧
            (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * r ∈ Finset.Icc 1 N) ∧
            let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * r ∈ S)
            let u := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
            0 < U.card ∧
              Real.log (Real.log (N : ℝ)) - C₀ * p ^ β ≤ Real.log (Real.log (M : ℝ)) - C₀ * u ^ β := by
  classical
  obtain ⟨C, c, B, q, hC, hc, hc1, hB, hstep⟩ := hinc
  let m : ℕ := 2 * (B + q + 1)
  have hm_fac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  let E₀ : ℝ := max 4 (4 * C * (2 : ℝ) ^ B * (m.factorial : ℝ) * (2 : ℝ) ^ (q + 2) / c)
  have hE₀_ge4 : 4 ≤ E₀ := le_max_left _ _
  have hE₀_pos : 0 < E₀ := by linarith
  have hE₀_ge_big : 4 * C * (2 : ℝ) ^ B * (m.factorial : ℝ) * (2 : ℝ) ^ (q + 2) / c ≤ E₀ :=
    le_max_right _ _
  refine ⟨1 / 2, 1, 3, Real.log E₀, by norm_num, by norm_num, by norm_num, ?_⟩
  intro N S hN2 hS hSpos hfree
  intro p hp3 hbudget
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hSR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hS_le_N : (S.card : ℝ) ≤ (N : ℝ) := by
    have := Finset.card_le_card hS
    rw [Nat.card_Icc] at this
    exact_mod_cast (show S.card ≤ N by omega)
  have hp_eq : p = Real.log (2 * (N : ℝ) / (S.card : ℝ)) := by
    dsimp [p] at hp3 ⊢
    rcases le_total 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) with h | h
    · exact max_eq_right h
    · rw [max_eq_left h] at hp3
      linarith
  have hp_pos : 0 < p := by linarith
  obtain ⟨A₀, hsub₀, hcard₀, hiff₀, hfree₀⟩ := shift_icc_to_range hS hfree
  have hA₀pos : 0 < A₀.card := by omega
  have hA₀R : (A₀.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hcard₀
  set L : ℝ := 2 + Real.log ((N : ℝ) / (A₀.card : ℝ)) with hLdef
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    linarith
  have hratio_ge1 : (1 : ℝ) ≤ (N : ℝ) / (A₀.card : ℝ) := by
    rw [hA₀R]
    exact (one_le_div hSR).mpr hS_le_N
  have hL_ge2 : 2 ≤ L := by linarith [Real.log_nonneg hratio_ge1]
  have hL_pos : 0 < L := by linarith
  have hL_le_2p : L ≤ 2 * p := by
    have hlog_eq : Real.log (2 * (N : ℝ) / (S.card : ℝ)) = Real.log 2 + Real.log ((N : ℝ) / (S.card : ℝ)) := by
      rw [mul_div_assoc, Real.log_mul (by norm_num) (div_pos hNR hSR).ne']
    rw [hLdef, hA₀R]
    linarith
  have hsqrt_p : p ^ (1 / 2 : ℝ) = Real.sqrt p := (Real.sqrt_eq_rpow p).symm
  have hloglogN_ge : Real.log E₀ + Real.sqrt p ≤ Real.log (Real.log (N : ℝ)) := by
    rw [one_mul, hsqrt_p] at hbudget
    linarith
  have hlogN_ge_exp : E₀ * Real.exp (Real.sqrt p) ≤ Real.log (N : ℝ) := by
    have h1 := Real.exp_le_exp.mpr hloglogN_ge
    rw [Real.exp_add, Real.exp_log hE₀_pos] at h1
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    rwa [Real.exp_log hlogN_pos] at h1
  have hexp_sqrt_ge : p ^ (B + q + 1) / (m.factorial : ℝ) ≤ Real.exp (Real.sqrt p) := by
    have htay := Real.pow_div_factorial_le_exp (Real.sqrt p) (Real.sqrt_nonneg p) m
    have hpow : (Real.sqrt p) ^ m = p ^ (B + q + 1) := by
      dsimp [m]
      rw [pow_mul, Real.sq_sqrt hp_pos.le]
    rwa [hpow] at htay
  have hlogN_ge_poly : E₀ / (m.factorial : ℝ) * p ^ (B + q + 1) ≤ Real.log (N : ℝ) := by
    calc
      E₀ / (m.factorial : ℝ) * p ^ (B + q + 1)
          = E₀ * (p ^ (B + q + 1) / (m.factorial : ℝ)) := by ring
      _ ≤ E₀ * Real.exp (Real.sqrt p) := mul_le_mul_of_nonneg_left hexp_sqrt_ge hE₀_pos.le
      _ ≤ Real.log (N : ℝ) := hlogN_ge_exp
  have hCLB_le_2B : C * L ^ B ≤ C * (2 : ℝ) ^ B * p ^ B := by
    have h1 : L ^ B ≤ (2 * p) ^ B := pow_le_pow_left₀ hL_pos.le hL_le_2p B
    rw [mul_pow] at h1
    calc
      C * L ^ B ≤ C * ((2 : ℝ) ^ B * p ^ B) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = C * (2 : ℝ) ^ B * p ^ B := by ring
  have hCLB_le_quarter : 4 * (C * L ^ B) ≤ Real.log (N : ℝ) := by
    have hp_ge1 : (1 : ℝ) ≤ p ^ (q + 1) := one_le_pow₀ (by linarith)
    have h2q2 : (1 : ℝ) ≤ (2 : ℝ) ^ (q + 2) / c := by
      rw [one_le_div hc]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (q + 2) := one_le_pow₀ (by norm_num)
      linarith
    have hE0_C : 4 * C * (2 : ℝ) ^ B ≤ E₀ / (m.factorial : ℝ) := by
      rw [le_div_iff₀ hm_fac]
      have h1 : 4 * C * (2 : ℝ) ^ B * (m.factorial : ℝ) * 1 ≤
          4 * C * (2 : ℝ) ^ B * (m.factorial : ℝ) * ((2 : ℝ) ^ (q + 2) / c) :=
        mul_le_mul_of_nonneg_left h2q2 (by positivity)
      have h2 : 4 * C * (2 : ℝ) ^ B * (m.factorial : ℝ) * ((2 : ℝ) ^ (q + 2) / c) =
          4 * C * (2 : ℝ) ^ B * (m.factorial : ℝ) * (2 : ℝ) ^ (q + 2) / c := by ring
      linarith
    calc
      4 * (C * L ^ B) ≤ 4 * (C * (2 : ℝ) ^ B * p ^ B) := by linarith
      _ = (4 * C * (2 : ℝ) ^ B) * p ^ B * 1 := by ring
      _ ≤ (E₀ / (m.factorial : ℝ)) * p ^ B * p ^ (q + 1) := by
            apply mul_le_mul _ hp_ge1 (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hE0_C (by positivity)
      _ = E₀ / (m.factorial : ℝ) * p ^ (B + q + 1) := by
            rw [show B + q + 1 = B + (q + 1) by omega, pow_add]; ring
      _ ≤ Real.log (N : ℝ) := hlogN_ge_poly
  have hCLB_nn : 0 ≤ C * L ^ B := by positivity
  have hCLB_le_logN : C * L ^ B ≤ Real.log (N : ℝ) := by linarith
  obtain ⟨a₀, r, M, hr, hMpos, haM_lt, hlogM_ge, hdens⟩ :=
    hstep N A₀ hsub₀ hA₀pos (hLdef ▸ hCLB_le_logN) hfree₀
  have hlogN_ge4 : 4 ≤ Real.log (N : ℝ) := by
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (Real.sqrt p) := Real.one_le_exp (Real.sqrt_nonneg p)
    nlinarith
  have hlogM_ge' : Real.log (N : ℝ) - C * L ^ B ≤ Real.log (M : ℝ) := hLdef ▸ hlogM_ge
  have hlogM_half : Real.log (N : ℝ) / 2 ≤ Real.log (M : ℝ) := by linarith
  have hlogM_ge2 : 2 ≤ Real.log (M : ℝ) := by linarith
  have hM2 : 2 ≤ M := by
    have hlog_lt : Real.log 2 < Real.log (M : ℝ) := by linarith
    have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    have h2lt : (2 : ℝ) < (M : ℝ) := (Real.log_lt_log_iff (by norm_num) hMposR).mp hlog_lt
    have h2ltN : 2 < M := by exact_mod_cast h2lt
    omega
  let a : ℕ := a₀ + 1
  have hfit : ∀ i ∈ Finset.Icc 1 M, a + (i - 1) * r ∈ Finset.Icc 1 N := by
    intro i hi
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hiM := (Finset.mem_Icc.mp hi).2
    have hmul : (i - 1) * r ≤ (M - 1) * r := Nat.mul_le_mul_right r (by omega)
    exact Finset.mem_Icc.mpr ⟨by dsimp [a]; omega, by dsimp [a]; omega⟩
  let U₀ : Finset ℕ := (Finset.range M).filter (fun j => a₀ + j * r ∈ A₀)
  let U : Finset ℕ := (Finset.Icc 1 M).filter (fun i => a + (i - 1) * r ∈ S)
  have hU_card : U.card = U₀.card := by
    symm
    refine Finset.card_bij (fun j _ => j + 1) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjM, hjA⟩ := Finset.mem_filter.mp hj
      have hjlt : j < M := Finset.mem_range.mp hjM
      have hmemS := (hiff₀ (a₀ + j * r)).mp hjA
      have heq : a + (j + 1 - 1) * r = a₀ + j * r + 1 := by dsimp [a]; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heq.symm ▸ hmemS⟩
    · intro j₁ _ j₂ _ h
      omega
    · intro i hi
      obtain ⟨hiI, hiS⟩ := Finset.mem_filter.mp hi
      have hi1 := (Finset.mem_Icc.mp hiI).1
      have hiM := (Finset.mem_Icc.mp hiI).2
      refine ⟨i - 1, ?_, by omega⟩
      have heq : a₀ + (i - 1) * r + 1 = a + (i - 1) * r := by dsimp [a]; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (hiff₀ _).mpr (heq.symm ▸ hiS)⟩
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hdensU : (1 + c / L ^ q) * ((S.card : ℝ) / (N : ℝ)) ≤ (U.card : ℝ) / (M : ℝ) := by
    have hUcast : (U.card : ℝ) = (U₀.card : ℝ) := by exact_mod_cast hU_card
    rw [hUcast, ← hA₀R]
    exact hLdef ▸ hdens
  have hstep_gt1 : (1 : ℝ) < 1 + c / L ^ q := by
    have : 0 < c / L ^ q := div_pos hc (pow_pos hL_pos q)
    linarith
  have hdens_strict : (S.card : ℝ) / (N : ℝ) < (U.card : ℝ) / (M : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hstep_gt1 (div_pos hSR hNR)
    linarith
  have hUpos : 0 < U.card := by
    have hpos : (0 : ℝ) < (U.card : ℝ) / (M : ℝ) := lt_trans (div_pos hSR hNR) hdens_strict
    have hUR : (0 : ℝ) < (U.card : ℝ) := (div_pos_iff_of_pos_right hMR).mp hpos
    exact_mod_cast hUR
  have hUR : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hUpos
  have hM_lt_N : M < N := by
    have hM_le_N : M ≤ N := by
      have : M - 1 ≤ (M - 1) * r := Nat.le_mul_of_pos_right (M - 1) hr
      omega
    rcases lt_or_eq_of_le hM_le_N with hlt | heq
    · exact hlt
    · subst heq
      have hr1 : r = 1 := by
        by_contra hrne
        have hr2 : 2 ≤ r := by omega
        have : 2 * (M - 1) ≤ (M - 1) * r := by nlinarith
        omega
      have ha0 : a₀ = 0 := by
        rw [hr1, mul_one] at haM_lt
        omega
      have hU_eq_S : U = S := by
        ext i
        simp only [U, Finset.mem_filter]
        constructor
        · rintro ⟨hiI, hiS⟩
          have hi1 := (Finset.mem_Icc.mp hiI).1
          have hid : a + (i - 1) * r = i := by dsimp [a]; rw [ha0, hr1]; omega
          rwa [hid] at hiS
        · intro hiS
          have hiI := hS hiS
          have hi1 := (Finset.mem_Icc.mp hiI).1
          have hid : a + (i - 1) * r = i := by dsimp [a]; rw [ha0, hr1]; omega
          exact ⟨hiI, hid.symm ▸ hiS⟩
      rw [hU_eq_S] at hdens_strict
      linarith
  set u : ℝ := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ))) with hudef
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  have hlog_gain : c / ((2 : ℝ) ^ (q + 1) * p ^ q) ≤ Real.log (1 + c / L ^ q) :=
    log_gain_of_step hc hc1 hL_ge2 hL_le_2p
  have hdrop : c / ((2 : ℝ) ^ (q + 1) * p ^ q) ≤ p - u := by
    rw [hudef]
    rcases le_total 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ))) with h | h
    · rw [max_eq_right h]
      have hinv : 2 * (M : ℝ) / (U.card : ℝ) ≤ (2 * (N : ℝ) / (S.card : ℝ)) / (1 + c / L ^ q) := by
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + c / L ^ q)]
        have hcross : (1 + c / L ^ q) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤ (U.card : ℝ) := by
          have := mul_le_mul_of_nonneg_right hdensU hMR.le
          rwa [div_mul_cancel₀ _ hMR.ne'] at this
        rw [div_mul_eq_mul_div, div_le_iff₀ hUR]
        have hmul := mul_le_mul_of_nonneg_right hcross (div_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ)) hSR).le
        have hLHS : (1 + c / L ^ q) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) * (2 * (N : ℝ) / (S.card : ℝ)) =
            2 * (M : ℝ) * (1 + c / L ^ q) := by
          field_simp [hNR.ne', hSR.ne']
        have hRHS : (U.card : ℝ) * (2 * (N : ℝ) / (S.card : ℝ)) = 2 * (N : ℝ) / (S.card : ℝ) * (U.card : ℝ) := by
          ring
        linarith
      have hlog_le := Real.log_le_log (div_pos (by positivity) hUR) hinv
      rw [Real.log_div (div_pos (by positivity) hSR).ne' (by linarith : (1 + c / L ^ q) ≠ 0)] at hlog_le
      linarith
    · rw [max_eq_left h]
      have hsmall : c / ((2 : ℝ) ^ (q + 1) * p ^ q) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h2q1 : (1 : ℝ) ≤ (2 : ℝ) ^ (q + 1) := one_le_pow₀ (by norm_num)
        have hpq : (1 : ℝ) ≤ p ^ q := one_le_pow₀ (by linarith)
        nlinarith
      linarith
  have hsqrt_gain : c / ((2 : ℝ) ^ (q + 2) * p ^ (q + 1)) ≤ Real.sqrt p - Real.sqrt u :=
    sqrt_gain_of_drop hc (by linarith) hu_pos hdrop
  have hden_ge : E₀ / (2 * (m.factorial : ℝ)) * p ^ (B + q + 1) ≤ Real.log (M : ℝ) := by
    calc
      E₀ / (2 * (m.factorial : ℝ)) * p ^ (B + q + 1)
          = (E₀ / (m.factorial : ℝ) * p ^ (B + q + 1)) / 2 := by ring
      _ ≤ Real.log (N : ℝ) / 2 := by linarith
      _ ≤ Real.log (M : ℝ) := hlogM_half
  have hloglog_loss : Real.log (Real.log (N : ℝ)) - Real.log (Real.log (M : ℝ)) ≤
      c / ((2 : ℝ) ^ (q + 2) * p ^ (q + 1)) :=
    loglog_loss_of_step (by linarith) hc hE₀_pos hp_pos (by linarith) (by linarith)
      hE₀_ge_big (by linarith) hden_ge
  refine ⟨a, r, M, hr, hM2, hM_lt_N, hfit, hUpos, ?_⟩
  change Real.log (Real.log (N : ℝ)) - 1 * p ^ (1 / 2 : ℝ) ≤
    Real.log (Real.log (M : ℝ)) - 1 * u ^ (1 / 2 : ℝ)
  rw [one_mul, one_mul, hsqrt_p, ← Real.sqrt_eq_rpow u]
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4.H2 := by
  intro h5 h6 k hk
  rcases eq_or_lt_of_le hk with rfl | hk6
  · exact potential_shrink_of_increment h5
  · exact potential_shrink_of_increment (h6 k hk6)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R2
