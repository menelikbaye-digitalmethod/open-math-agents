import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib

/-!
# Gowers U^3 control + exponential-gain inverse increment reduction for 4-APs

Reduces `Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R3.H1` (exponential
density increment `p' ≤ (1 - η) * p` with sublinear log-log loss `K * p ^ β` for
4-AP-free subsets of `[1, N]`) to two analytic milestones in `ZMod q`:
1. `H1` (Gowers `U^3` non-uniformity of 4-AP-free sets in `ZMod q`): every 4-AP-free
   subset `E ⊆ ZMod q` of density `α = |E|/q` satisfying `2 ≤ α ^ 3 * q` has Gowers `U^3`
   cube sum at least `q ^ 4 * (α ^ 4 / 8) ^ 8`.
2. `H2` (`U^3` inverse theorem -> exponential-gain density increment): large Gowers `U^3`
   cube sum on the Bertrand-prime Freiman image `E ⊆ ZMod q` (`2 * N < q ≤ 4 * N`) of
   `S ⊆ [1, N]` produces an affine subprogression with `p' ≤ (1 - η) * p` and
   `log log N - L * p ^ β ≤ log log M`.

In `main`, Bertrand's postulate embeds `S ⊆ [1, N]` into `ZMod q` without wraparound
4-APs, the log-log budget verifies `2 ≤ α ^ 3 * q` via Taylor truncation of `exp`,
and `H1` + `H2` yield the required subprogression.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3_H1_R1

open Filter Real

/-- Gowers `U^3` non-uniformity of 4-AP-free subsets of `ZMod q` above the `2 ≤ α^3 q` threshold. -/
def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Finset (ZMod q)),
    (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 3 * (q : ℝ) →
    (q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)

/-- `U^3` inverse theorem to exponential-gain density increment for `k = 4`. -/
def H2 : Prop :=
  ∃ (β η L K₀ T₀ R₀ : ℝ), 0 < β ∧ β < 1 ∧ 0 < η ∧ η < 1 ∧ 0 < L ∧ 0 < K₀ ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
      T₀ < p → K₀ * p ^ β + R₀ ≤ Real.log (Real.log (N : ℝ)) →
      (∃ (q : ℕ) (_ : Fact q.Prime), 2 * N < q ∧ q ≤ 4 * N ∧
        let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
        let δ : ℝ := (E.card : ℝ) / (q : ℝ)
        let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - δ
        (q : ℝ) ^ 4 * (δ ^ 4 / 8) ^ 8 ≤
          ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
            f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
            f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) →
      ∃ (a r M : ℕ), 0 < r ∧ 2 ≤ M ∧
        (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * r ∈ Finset.Icc 1 N) ∧
        let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * r ∈ S)
        let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
        0 < U.card ∧ p' ≤ (1 - η) * p ∧
          Real.log (Real.log (N : ℝ)) - L * p ^ β ≤ Real.log (Real.log (M : ℝ))

lemma cyclic_embed_4ap_free {N q : ℕ} (hq : q.Prime) (hqN : 2 * N < q)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S) :
    (S.image (fun x : ℕ => (x : ZMod q))).card = S.card ∧
      ¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 →
        a + (i : ZMod q) * d ∈ S.image (fun x : ℕ => (x : ZMod q)) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod q)) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    have hyN := (Finset.mem_Icc.mp (hS hy)).2
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hmem⟩
  have hmem_nat : ∀ i : ℕ, i < 4 → ∃ x ∈ S, (x : ZMod q) = a + (i : ZMod q) * d := fun i hi =>
    Finset.mem_image.mp (hmem i hi)
  choose xs hxsS hxseq using hmem_nat
  have hxs_bd : ∀ i (hi : i < 4), 1 ≤ xs i hi ∧ xs i hi ≤ N := fun i hi =>
    Finset.mem_Icc.mp (hS (hxsS i hi))
  have hx01_ne : xs 0 (by omega) ≠ xs 1 (by omega) := by
    intro h
    have h0 := hxseq 0 (by omega); have h1 := hxseq 1 (by omega); rw [h] at h0
    have hd0 : d = 0 := by
      have : a + 0 = a + d := by simpa using h0.symm.trans h1
      exact (add_left_cancel this).symm
    exact hd hd0
  rcases lt_or_gt_of_ne hx01_ne with hlt | hgt
  · set δ : ℕ := xs 1 (by omega) - xs 0 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by
      have h0 := hxs_bd 0 (by omega); have h1 := hxs_bd 1 (by omega); omega
    have hd_eq : (δ : ZMod q) = d := by
      have hsum : (xs 0 (by omega) : ZMod q) + (δ : ZMod q) = (xs 1 (by omega) : ZMod q) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hlt.le]
      have h0 : (xs 0 (by omega) : ZMod q) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod q) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod q) = ((xs 0 (by omega) : ZMod q) + (δ : ZMod q)) - (xs 0 (by omega) : ZMod q) := by ring
        _ = (xs 1 (by omega) : ZMod q) - (xs 0 (by omega) : ZMod q) := by rw [hsum]
        _ = (a + d) - a := by rw [h0, h1]
        _ = d := by ring
    have hstep : ∀ i (hi : i + 1 < 4), xs (i + 1) hi = xs i (by omega) + δ := by
      intro i hi
      have hcast : ((xs (i + 1) hi : ℕ) : ZMod q) = ((xs i (by omega) + δ : ℕ) : ZMod q) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]
        ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hformula : ∀ i (hi : i < 4), xs i hi = xs 0 (by omega) + i * δ := by
      intro i
      induction i with
      | zero => intro hi; simp
      | succ i ih => intro hi; rw [hstep i hi, ih (by omega)]; ring
    refine hfree ⟨xs 0 (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hformula i hi]; exact hxsS i hi
  · set δ : ℕ := xs 0 (by omega) - xs 1 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by
      have h0 := hxs_bd 0 (by omega); have h1 := hxs_bd 1 (by omega); omega
    have hd_eq : (δ : ZMod q) = -d := by
      have hsum : (xs 1 (by omega) : ZMod q) + (δ : ZMod q) = (xs 0 (by omega) : ZMod q) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hgt.le]
      have h0 : (xs 0 (by omega) : ZMod q) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod q) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod q) = ((xs 1 (by omega) : ZMod q) + (δ : ZMod q)) - (xs 1 (by omega) : ZMod q) := by ring
        _ = (xs 0 (by omega) : ZMod q) - (xs 1 (by omega) : ZMod q) := by rw [hsum]
        _ = a - (a + d) := by rw [h0, h1]
        _ = -d := by ring
    have hstep : ∀ i (hi : i + 1 < 4), xs (i + 1) hi + δ = xs i (by omega) := by
      intro i hi
      have hcast : ((xs (i + 1) hi + δ : ℕ) : ZMod q) = ((xs i (by omega) : ℕ) : ZMod q) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]
        ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hrev : ∀ i (hi : i < 4), xs (3 - i) (by omega) = xs 3 (by omega) + i * δ := by
      intro i
      induction i with
      | zero => intro hi; simp
      | succ i ih =>
        intro hi
        have hs := hstep (3 - (i + 1)) (by omega)
        have hprev := ih (by omega)
        have hEq : xs (3 - (i + 1) + 1) (by omega) = xs (3 - i) (by omega) := by
          congr 1; omega
        rw [hEq] at hs
        have : xs (3 - (i + 1)) (by omega) = xs (3 - i) (by omega) + δ := by omega
        rw [this, hprev]; ring
    refine hfree ⟨xs 3 (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hrev i hi]; exact hxsS (3 - i) (by omega)

lemma dense_of_budget {β K : ℝ} {N q cS : ℕ} (hβ0 : 0 < β) (hK : 0 < K)
    (hN2 : 2 ≤ N) (hSpos : 0 < cS) (hq_pos : 0 < q) (hq_le : q ≤ 4 * N)
    {pN : ℝ} (hp2 : 2 ≤ pN) (hlogS : Real.log (2 * (N : ℝ) / (cS : ℝ)) ≤ pN)
    (hT₁p : ((4 * (((⌈1 / β⌉₊ + 1).factorial : ℕ) : ℝ)) / K ^ (⌈1 / β⌉₊ + 1)) ^ (1 / β) < pN)
    (hloglog_ge : K * pN ^ β ≤ Real.log (Real.log (N : ℝ))) :
    2 ≤ ((cS : ℝ) / (q : ℝ)) ^ 3 * (q : ℝ) := by
  let m : ℕ := ⌈1 / β⌉₊ + 1
  have hp_pos : 0 < pN := by linarith
  have hm_ge : 1 + β ≤ (m : ℝ) * β := by
    have hceil : 1 / β ≤ (⌈1 / β⌉₊ : ℝ) := Nat.le_ceil _
    have hmul : 1 ≤ (⌈1 / β⌉₊ : ℝ) * β := by
      have := mul_le_mul_of_nonneg_right hceil hβ0.le
      rwa [one_div_mul_cancel hβ0.ne'] at this
    dsimp [m]; push_cast; nlinarith
  have hmfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hSpos_r : (0 : ℝ) < (cS : ℝ) := by exact_mod_cast hSpos
  have hqpos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hq_le_r : (q : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hq_le
  have hlogN_ge : 3 * pN + 2 ≤ Real.log (N : ℝ) := by
    have hKp_nonneg : 0 ≤ K * pN ^ β := by positivity
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hexp_le : Real.exp (K * pN ^ β) ≤ Real.log (N : ℝ) := by
      have h1 := Real.exp_le_exp.mpr hloglog_ge
      rwa [Real.exp_log hlogN_pos] at h1
    have htaylor : (K * pN ^ β) ^ m / (m.factorial : ℝ) ≤ Real.exp (K * pN ^ β) :=
      Real.pow_div_factorial_le_exp (K * pN ^ β) hKp_nonneg m
    have hT₁_pow : 4 * (m.factorial : ℝ) / K ^ m ≤ pN ^ β := by
      have h1 : (((4 * (m.factorial : ℝ)) / K ^ m) ^ (1 / β)) ^ β ≤ pN ^ β :=
        Real.rpow_le_rpow (by positivity) hT₁p.le hβ0.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one] at h1
      exact h1
    have hcoeff : 4 ≤ K ^ m * pN ^ β / (m.factorial : ℝ) := by
      rw [le_div_iff₀ hmfac_pos]
      have hmul := mul_le_mul_of_nonneg_left hT₁_pow (pow_nonneg hK.le m)
      have hKm_ne : K ^ m ≠ 0 := (pow_pos hK m).ne'
      have heq : K ^ m * (4 * (m.factorial : ℝ) / K ^ m) = 4 * (m.factorial : ℝ) := by
        field_simp [hKm_ne]
      linarith
    have hp_rpow_m : (pN ^ β) ^ m = pN ^ ((m : ℝ) * β) := by
      rw [← Real.rpow_natCast (pN ^ β) m, ← Real.rpow_mul hp_pos.le, mul_comm]
    have hp_ge_1β : pN * pN ^ β ≤ pN ^ ((m : ℝ) * β) := by
      calc
        pN * pN ^ β = pN ^ (1 : ℝ) * pN ^ β := by rw [Real.rpow_one]
        _ = pN ^ (1 + β) := (Real.rpow_add hp_pos 1 β).symm
        _ ≤ pN ^ ((m : ℝ) * β) := Real.rpow_le_rpow_of_exponent_le (by linarith) hm_ge
    have h4p : 4 * pN ≤ (K * pN ^ β) ^ m / (m.factorial : ℝ) := by
      rw [mul_pow, hp_rpow_m]
      calc
        4 * pN ≤ (K ^ m * pN ^ β / (m.factorial : ℝ)) * pN :=
          mul_le_mul_of_nonneg_right hcoeff hp_pos.le
        _ = K ^ m * (pN * pN ^ β) / (m.factorial : ℝ) := by ring
        _ ≤ K ^ m * pN ^ ((m : ℝ) * β) / (m.factorial : ℝ) := by
          apply div_le_div_of_nonneg_right _ hmfac_pos.le
          exact mul_le_mul_of_nonneg_left hp_ge_1β (by positivity)
    linarith
  have h2NS : 2 * (N : ℝ) / (cS : ℝ) ≤ Real.exp pN :=
    (Real.log_le_iff_le_exp (by positivity)).mp hlogS
  have hS_ge : 2 * (N : ℝ) * Real.exp (-pN) ≤ (cS : ℝ) := by
    have h1 : 2 * (N : ℝ) ≤ Real.exp pN * (cS : ℝ) := (div_le_iff₀ hSpos_r).mp h2NS
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-pN)).le
    have hcancel : Real.exp pN * (cS : ℝ) * Real.exp (-pN) = (cS : ℝ) := by
      calc
        Real.exp pN * (cS : ℝ) * Real.exp (-pN)
            = (Real.exp pN * Real.exp (-pN)) * (cS : ℝ) := by ring
        _ = Real.exp (pN + -pN) * (cS : ℝ) := by rw [← Real.exp_add]
        _ = (cS : ℝ) := by rw [add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  have h4exp : 4 * Real.exp (3 * pN) ≤ (N : ℝ) := by
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4e2 : (4 : ℝ) ≤ Real.exp 2 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
        rwa [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at this
      have := Real.log_le_log (by norm_num) h4e2
      rwa [Real.log_exp] at this
    have hsum : Real.log (4 * Real.exp (3 * pN)) ≤ Real.log (N : ℝ) := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      linarith
    exact (Real.log_le_log_iff (by positivity) hNpos).mp hsum
  have hpow3 : 8 * (N : ℝ) ^ 3 * Real.exp (-(3 * pN)) ≤ (cS : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ (by positivity) hS_ge 3
    have hlhs : (2 * (N : ℝ) * Real.exp (-pN)) ^ 3 = 8 * (N : ℝ) ^ 3 * Real.exp (-(3 * pN)) := by
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
      ring_nf
    linarith
  have hq2 : (q : ℝ) ^ 2 ≤ 16 * (N : ℝ) ^ 2 := by nlinarith
  have h2q2 : 2 * (q : ℝ) ^ 2 ≤ (cS : ℝ) ^ 3 := by
    have h1 : 32 * (N : ℝ) ^ 2 ≤ 8 * (N : ℝ) ^ 3 * Real.exp (-(3 * pN)) := by
      have hmul := mul_le_mul_of_nonneg_right h4exp (by positivity : (0 : ℝ) ≤ 8 * (N : ℝ) ^ 2 * Real.exp (-(3 * pN)))
      have hl : 4 * Real.exp (3 * pN) * (8 * (N : ℝ) ^ 2 * Real.exp (-(3 * pN))) = 32 * (N : ℝ) ^ 2 := by
        calc
          4 * Real.exp (3 * pN) * (8 * (N : ℝ) ^ 2 * Real.exp (-(3 * pN)))
              = 32 * (N : ℝ) ^ 2 * (Real.exp (3 * pN) * Real.exp (-(3 * pN))) := by ring
          _ = 32 * (N : ℝ) ^ 2 * Real.exp (3 * pN + -(3 * pN)) := by rw [← Real.exp_add]
          _ = 32 * (N : ℝ) ^ 2 := by rw [add_neg_cancel, Real.exp_zero, mul_one]
      nlinarith
    linarith
  have heq : ((cS : ℝ) / (q : ℝ)) ^ 3 * (q : ℝ) = (cS : ℝ) ^ 3 / (q : ℝ) ^ 2 := by
    rw [div_pow, div_mul_eq_mul_div, show (q : ℝ) ^ 3 = (q : ℝ) ^ 2 * (q : ℝ) by ring,
      mul_div_mul_right _ _ hqpos_r.ne']
  rw [heq, le_div_iff₀ (sq_pos_of_pos hqpos_r)]
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3.H1 := by
  intro hvn hinv
  obtain ⟨β, η, L, K₀, T₀, R₀, hβ0, hβ1, hη0, hη1, hL, hK₀, hstep⟩ := hinv
  let K : ℝ := max K₀ L
  have hK_pos : 0 < K := lt_of_lt_of_le hK₀ (le_max_left _ _)
  have hK₀_le : K₀ ≤ K := le_max_left _ _
  have hL_le : L ≤ K := le_max_right _ _
  let T₁ : ℝ := ((4 * (((⌈1 / β⌉₊ + 1).factorial : ℕ) : ℝ)) / K ^ (⌈1 / β⌉₊ + 1)) ^ (1 / β)
  let T : ℝ := max T₀ (max 2 T₁)
  let R : ℝ := max R₀ 2
  refine ⟨β, η, K, T, R, hβ0, hβ1, hη0, hη1, hK_pos, ?_⟩
  intro N S hN2 hSsub hScard hSfree
  dsimp only
  set pN : ℝ := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
  intro hTp hbud
  have hp2 : (2 : ℝ) ≤ pN := le_max_left _ _
  have hp_pos : 0 < pN := by linarith
  have hT₀p : T₀ < pN := lt_of_le_of_lt (le_max_left _ _) hTp
  have hT₁p : T₁ < pN := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hTp
  have hR₀_le : R₀ ≤ R := le_max_left _ _
  have hR2 : (2 : ℝ) ≤ R := le_max_right _ _
  have hbud₀ : K₀ * pN ^ β + R₀ ≤ Real.log (Real.log (N : ℝ)) := by
    have hKmul : K₀ * pN ^ β ≤ K * pN ^ β :=
      mul_le_mul_of_nonneg_right hK₀_le (Real.rpow_nonneg hp_pos.le β)
    linarith
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨hEcard, hEfree⟩ := cyclic_embed_4ap_free hq_prime hq_gt hSsub hSfree
  let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
  have hdense : 2 ≤ ((E.card : ℝ) / (q : ℝ)) ^ 3 * (q : ℝ) := by
    have hEcard_r : (E.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hEcard
    rw [hEcard_r]
    exact dense_of_budget hβ0 hK_pos hN2 hScard hq_prime.pos (by omega) hp2
      (le_max_right _ _) hT₁p (by linarith)
  have hU3 := hvn q E hEfree hdense
  obtain ⟨a, r, M, hr, hM2, hAff, hUcard, hgain, hloss⟩ :=
    hstep N S hN2 hSsub hScard hT₀p hbud₀ ⟨q, inferInstance, hq_gt, by omega, hU3⟩
  have hLmul : L * pN ^ β ≤ K * pN ^ β :=
    mul_le_mul_of_nonneg_right hL_le (Real.rpow_nonneg hp_pos.le β)
  exact ⟨a, r, M, hr, hM2, hAff, hUcard, hgain, by linarith⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3_H1_R1
