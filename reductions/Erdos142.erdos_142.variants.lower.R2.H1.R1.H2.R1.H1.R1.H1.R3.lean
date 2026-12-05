import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib

/-!
# Gowers U^3 control + polynomial-gain inverse increment for k >= 4 sublinear budget

Reduces `Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R1.H1` (sublinear density increment
`p' + 1 ≤ p` preserving `C * p ^ β + R ≤ log log N` for `k ≥ 4`) to:
1. `H1` (Gowers `U^3` non-uniformity of 4-AP-free subsets of `ZMod q` above `2 ≤ α ^ 3 * q`).
2. `H2` (`U^3` inverse theorem -> polynomial-gain density increment for `k = 4`).
3. `H3` (Sublinear density increment for `k ≥ 5`).

In `main`, `k ≥ 5` dispatches to `H3`; for `k = 4`, Bertrand's postulate embeds `S` into
`ZMod q` without wraparound 4-APs, Taylor truncation verifies `2 ≤ α ^ 3 * q`, `H1` + `H2`
yield a polynomial-gain subprogression, and weighted AM-GM concavity transfers the gain
into `p' + 1 ≤ p` and `K * p' ^ β + R ≤ log log M`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R3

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

/-- `U^3` inverse theorem to polynomial-gain density increment for `k = 4`. -/
def H2 : Prop :=
  ∃ (α ν c L K₀ T₀ R₀ : ℝ), 0 ≤ α ∧ α < ν ∧ ν < 1 ∧ 0 < c ∧ 0 < L ∧ 0 < K₀ ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
      T₀ < p → K₀ * p ^ (1 - (ν - α) / 2) + R₀ ≤ Real.log (Real.log (N : ℝ)) →
      (∃ (q : ℕ) (_ : Fact q.Prime), 2 * N < q ∧ q ≤ 4 * N ∧
        let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
        let δ : ℝ := (E.card : ℝ) / (q : ℝ)
        let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - δ
        (q : ℝ) ^ 4 * (δ ^ 4 / 8) ^ 8 ≤
          ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
            f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
            f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) →
      ∃ a r M : ℕ, 0 < r ∧ 2 ≤ M ∧
        (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * r ∈ Finset.Icc 1 N) ∧
        let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * r ∈ S)
        let u := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
        0 < U.card ∧ u + c * p ^ ν ≤ p ∧
          Real.log (Real.log (N : ℝ)) - Real.log (Real.log (M : ℝ)) ≤ L * p ^ α

/-- Sublinear density increment for progression lengths `k ≥ 5`. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    ∃ (β C T R₀ : ℝ), 0 < β ∧ β < 1 ∧ 0 < C ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ (N : ℕ) (S : Finset ℕ),
        2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
          (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
        let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
        T < p → C * p ^ β + R ≤ Real.log (Real.log (N : ℝ)) →
          ∃ (a q M : ℕ), 0 < q ∧ 2 ≤ M ∧
            (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
            let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S)
            let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
            0 < U.card ∧ p' + 1 ≤ p ∧ C * p' ^ β + R ≤ Real.log (Real.log (M : ℝ))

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

lemma rpow_sub_rpow_ge {x y β : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    β * x ^ (β - 1) * (x - y) ≤ x ^ β - y ^ β := by
  have hx : 0 < x := lt_of_lt_of_le hy hyx
  have h1β : 0 ≤ 1 - β := by linarith
  have hAM := Real.geom_mean_le_arith_mean2_weighted hβ0 h1β (div_nonneg hy.le hx.le) zero_le_one
    (by ring)
  rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow hy.le hx.le] at hAM
  have hmul := mul_le_mul_of_nonneg_right hAM (Real.rpow_nonneg hx.le β)
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx β).ne'] at hmul
  have hdiv : (y / x) * x ^ β = y * x ^ (β - 1) := by
    rw [Real.rpow_sub hx, Real.rpow_one]
    field_simp [hx.ne']
  have hxp : x * x ^ (β - 1) = x ^ β := by
    rw [Real.rpow_sub hx, Real.rpow_one]
    field_simp [hx.ne']
  have hlin : (β * (y / x) + (1 - β)) * x ^ β = x ^ β - β * x ^ (β - 1) * (x - y) := by
    calc
      (β * (y / x) + (1 - β)) * x ^ β
          = β * ((y / x) * x ^ β) + (1 - β) * x ^ β := by ring
      _ = β * (y * x ^ (β - 1)) + x ^ β - β * (x * x ^ (β - 1)) := by rw [hdiv, hxp]; ring
      _ = x ^ β - β * x ^ (β - 1) * (x - y) := by ring
  rw [hlin] at hmul
  linarith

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

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro hvn hinv hhi k hk
  by_cases hk4 : k = 4
  · subst hk4
    obtain ⟨α, ν, c, L, K₀, T₀, R₀, hα0, hαν, hν1, hc, hL, hK₀, hstep⟩ := hinv
    have hν0 : 0 < ν := lt_of_le_of_lt hα0 hαν
    let β : ℝ := 1 - (ν - α) / 2
    have hβ0 : 0 < β := by dsimp [β]; linarith
    have hβ1 : β < 1 := by dsimp [β]; linarith
    let K : ℝ := max K₀ (L / (β * c))
    have hK_pos : 0 < K := lt_of_lt_of_le hK₀ (le_max_left _ _)
    have hK₀_le : K₀ ≤ K := le_max_left _ _
    have hKL_le : L / (β * c) ≤ K := le_max_right _ _
    let T₁ : ℝ := ((4 * (((⌈1 / β⌉₊ + 1).factorial : ℕ) : ℝ)) / K ^ (⌈1 / β⌉₊ + 1)) ^ (1 / β)
    let T₂ : ℝ := (1 / c) ^ (1 / ν)
    let T : ℝ := max T₀ (max 2 (max T₁ T₂))
    let Rmin : ℝ := max R₀ 2
    refine ⟨β, K, T, Rmin, hβ0, hβ1, hK_pos, ?_⟩
    intro R hR N S hN2 hSsub hScard hSfree
    dsimp only
    set pN : ℝ := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
    intro hTp hbud
    have hp2 : (2 : ℝ) ≤ pN := le_max_left _ _
    have hp_pos : 0 < pN := by linarith
    have hT₀p : T₀ < pN := lt_of_le_of_lt (le_max_left _ _) hTp
    have hT₁p : T₁ < pN := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hTp
    have hT₂p : T₂ < pN := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hTp
    have hR₀_le : R₀ ≤ R := le_trans (le_max_left _ _) hR
    have hR2 : (2 : ℝ) ≤ R := le_trans (le_max_right _ _) hR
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
    let U : Finset ℕ := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * r ∈ S)
    set pM : ℝ := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
    have hpM_pos : 0 < pM := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hcp_ge1 : 1 ≤ c * pN ^ ν := by
      have h1 : (1 / c) ≤ pN ^ ν := by
        have hpow := Real.rpow_le_rpow (by positivity) hT₂p.le hν0.le
        dsimp only [T₂] at hpow
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hν0.ne', Real.rpow_one] at hpow
        exact hpow
      have h2 := mul_le_mul_of_nonneg_left h1 hc.le
      rwa [mul_one_div_cancel hc.ne'] at h2
    have hpM_le : pM ≤ pN := by linarith
    have hdrop : β * pN ^ (β - 1) * (pN - pM) ≤ pN ^ β - pM ^ β :=
      rpow_sub_rpow_ge hpM_pos hpM_le hβ0.le hβ1.le
    have hdiff_ge : c * pN ^ ν ≤ pN - pM := by linarith
    have hexp_ge : α ≤ β - 1 + ν := by dsimp [β]; linarith
    have hp_exp : pN ^ α ≤ pN ^ (β - 1 + ν) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ pN) hexp_ge
    have hprod_pow : pN ^ (β - 1) * pN ^ ν = pN ^ (β - 1 + ν) :=
      (Real.rpow_add hp_pos (β - 1) ν).symm
    have hKβc : L ≤ K * β * c := by
      have hβc : 0 < β * c := mul_pos hβ0 hc
      have h1 := (div_le_iff₀ hβc).mp hKL_le
      linarith
    have hFdrop : L * pN ^ α ≤ K * pN ^ β - K * pM ^ β := by
      calc L * pN ^ α ≤ (K * β * c) * pN ^ (β - 1 + ν) :=
            mul_le_mul hKβc hp_exp (Real.rpow_nonneg hp_pos.le α) (by positivity)
        _ = K * (β * pN ^ (β - 1) * (c * pN ^ ν)) := by rw [← hprod_pow]; ring
        _ ≤ K * (β * pN ^ (β - 1) * (pN - pM)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_ge (by positivity)) hK_pos.le
        _ ≤ K * (pN ^ β - pM ^ β) := mul_le_mul_of_nonneg_left hdrop hK_pos.le
        _ = K * pN ^ β - K * pM ^ β := by ring
    exact ⟨a, r, M, hr, hM2, hAff, hUcard, by linarith, by linarith⟩
  · exact hhi k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R3
