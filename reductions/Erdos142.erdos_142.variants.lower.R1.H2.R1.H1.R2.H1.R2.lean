import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib

/-!
# Gowers U^4 control + inverse halving density increment reduction for 5-APs

Reduces `Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H1` (halving the log-density
parameter `p' ≤ p / 2` with `D * √p` log-log length loss for 5-AP-free sets) to:
1. `H1` (Gowers `U^4` non-uniformity of 5-AP-free subsets of `ZMod q` above `2 ≤ α ^ 4 * q`).
2. `H2` (`U^4` inverse theorem -> halving density increment): large Gowers `U^4` hypercube
   sum on the Bertrand-prime Freiman image `E ⊆ ZMod q` (`2 * N < q ≤ 4 * N`) produces a
   subprogression with `p' ≤ p / 2` and `log log N ≤ log log M + D * √p`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2

open Filter Real Finset

/-- Gowers `U^4` non-uniformity of 5-AP-free subsets of `ZMod q` above the `2 ≤ α^4 q` threshold. -/
def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Finset (ZMod q)),
    (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 4 * (q : ℝ) →
    (q : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))

/-- `U^4` inverse theorem to halving density increment for `k = 5`. -/
def H2 : Prop :=
  ∃ D L₀ T₀ : ℝ, 0 < D ∧ ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
    T₀ < p → L₀ * Real.sqrt p ≤ Real.log (Real.log (N : ℝ)) →
    (∃ (q : ℕ) (_ : Fact q.Prime), 2 * N < q ∧ q ≤ 4 * N ∧
      let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
      let δ : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - δ
      (q : ℝ) ^ 5 * (δ ^ 5 / 10) ^ 16 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
          ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
          (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))) →
    ∃ a r M : ℕ, 0 < r ∧ 2 ≤ M ∧
      (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * r ∈ Finset.Icc 1 N) ∧
      let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * r ∈ S)
      let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
      0 < U.card ∧ p' ≤ p / 2 ∧
        Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (M : ℝ)) + D * Real.sqrt p

lemma cyclic_embed_5ap_free {N p : ℕ} (hp : p.Prime) (hpN : 2 * N < p)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 5, a + i * d ∈ S) :
    (S.image (fun x : ℕ => (x : ZMod p))).card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 →
        a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    have hyN := (Finset.mem_Icc.mp (hS hy)).2
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hmem⟩
  have hmem_nat : ∀ i : ℕ, i < 5 → ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := fun i hi =>
    Finset.mem_image.mp (hmem i hi)
  choose xs hxsS hxseq using hmem_nat
  have hxs_bd : ∀ i (hi : i < 5), 1 ≤ xs i hi ∧ xs i hi ≤ N := fun i hi =>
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
    have hδ_lt : δ < N := by have h0 := hxs_bd 0 (by omega); have h1 := hxs_bd 1 (by omega); omega
    have hd_eq : (δ : ZMod p) = d := by
      have hsum : (xs 0 (by omega) : ZMod p) + (δ : ZMod p) = (xs 1 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hlt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 0 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 0 (by omega) : ZMod p) := by ring
        _ = (xs 1 (by omega) : ZMod p) - (xs 0 (by omega) : ZMod p) := by rw [hsum]
        _ = (a + d) - a := by rw [h0, h1]
        _ = d := by ring
    have hstep : ∀ i (hi : i + 1 < 5), xs (i + 1) hi = xs i (by omega) + δ := by
      intro i hi
      have hcast : ((xs (i + 1) hi : ℕ) : ZMod p) = ((xs i (by omega) + δ : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]; ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hformula : ∀ i (hi : i < 5), xs i hi = xs 0 (by omega) + i * δ := by
      intro i; induction i with
      | zero => intro hi; simp
      | succ i ih => intro hi; rw [hstep i hi, ih (by omega)]; ring
    refine hfree ⟨xs 0 (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hformula i hi]; exact hxsS i hi
  · set δ : ℕ := xs 0 (by omega) - xs 1 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by have h0 := hxs_bd 0 (by omega); have h1 := hxs_bd 1 (by omega); omega
    have hd_eq : (δ : ZMod p) = -d := by
      have hsum : (xs 1 (by omega) : ZMod p) + (δ : ZMod p) = (xs 0 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hgt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 1 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 1 (by omega) : ZMod p) := by ring
        _ = (xs 0 (by omega) : ZMod p) - (xs 1 (by omega) : ZMod p) := by rw [hsum]
        _ = a - (a + d) := by rw [h0, h1]
        _ = -d := by ring
    have hstep : ∀ i (hi : i + 1 < 5), xs (i + 1) hi + δ = xs i (by omega) := by
      intro i hi
      have hcast : ((xs (i + 1) hi + δ : ℕ) : ZMod p) = ((xs i (by omega) : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]; ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hrev : ∀ i (hi : i < 5), xs (4 - i) (by omega) = xs 4 (by omega) + i * δ := by
      intro i; induction i with
      | zero => intro hi; simp
      | succ i ih =>
        intro hi
        have hs := hstep (4 - (i + 1)) (by omega)
        have hprev := ih (by omega)
        have hEq : xs (4 - (i + 1) + 1) (by omega) = xs (4 - i) (by omega) := by congr 1; omega
        rw [hEq] at hs
        have : xs (4 - (i + 1)) (by omega) = xs (4 - i) (by omega) + δ := by omega
        rw [this, hprev]; ring
    refine hfree ⟨xs 4 (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hrev i hi]; exact hxsS (4 - i) (by omega)

lemma dense4_of_sqrt_budget {N cS q : ℕ} {L pN : ℝ}
    (hL1 : 1 ≤ L) (hN2 : 2 ≤ N) (hSpos : 0 < cS) (hqpos : 0 < q) (hqle : q ≤ 4 * N)
    (hp900 : 900 ≤ pN) (hlogS : Real.log (2 * (N : ℝ) / (cS : ℝ)) ≤ pN)
    (hbud : L * Real.sqrt pN ≤ Real.log (Real.log (N : ℝ))) :
    2 ≤ ((cS : ℝ) / (q : ℝ)) ^ 4 * (q : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hSpos_r : (0 : ℝ) < (cS : ℝ) := by exact_mod_cast hSpos
  have hqpos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hqle_r : (q : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hqle
  have hsqrt30 : 30 ≤ Real.sqrt pN := by
    have := Real.sqrt_le_sqrt hp900
    rwa [show (900 : ℝ) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hLsqrt : Real.sqrt pN ≤ L * Real.sqrt pN := by nlinarith
  have h5p_le_logN : 4 * pN + 5 ≤ Real.log (N : ℝ) := by
    have htaylor : (Real.sqrt pN) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp (Real.sqrt pN) :=
      Real.pow_div_factorial_le_exp (Real.sqrt pN) (Real.sqrt_nonneg pN) 3
    have hcub : (Real.sqrt pN) ^ 3 = pN * Real.sqrt pN := by
      have hsq : Real.sqrt pN * Real.sqrt pN = pN := Real.mul_self_sqrt (by linarith)
      calc (Real.sqrt pN) ^ 3 = (Real.sqrt pN * Real.sqrt pN) * Real.sqrt pN := by ring
        _ = pN * Real.sqrt pN := by rw [hsq]
    have hexp_le : Real.exp (Real.sqrt pN) ≤ Real.log (N : ℝ) := by
      have h1 := Real.exp_le_exp.mpr (hLsqrt.trans hbud)
      have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      rwa [Real.exp_log hlogN_pos] at h1
    have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hcub, hfac] at htaylor
    -- Wait: pN * sqrt pN / 6 >= pN * 6 / 6 = pN — need 5 * pN! So use hp900 (sqrt pN >= 30)!
    nlinarith
  have h2NS : 2 * (N : ℝ) / (cS : ℝ) ≤ Real.exp pN :=
    (Real.log_le_iff_le_exp (by positivity)).mp hlogS
  have hS_ge : 2 * (N : ℝ) * Real.exp (-pN) ≤ (cS : ℝ) := by
    have h1 : 2 * (N : ℝ) ≤ Real.exp pN * (cS : ℝ) := (div_le_iff₀ hSpos_r).mp h2NS
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-pN)).le
    have hcancel : Real.exp pN * (cS : ℝ) * Real.exp (-pN) = (cS : ℝ) := by
      calc Real.exp pN * (cS : ℝ) * Real.exp (-pN) = (Real.exp pN * Real.exp (-pN)) * (cS : ℝ) := by ring
        _ = Real.exp (pN + -pN) * (cS : ℝ) := by rw [← Real.exp_add]
        _ = (cS : ℝ) := by rw [add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  have h8exp : 8 * Real.exp (4 * pN) ≤ (N : ℝ) := by
    have hlog8 : Real.log 8 ≤ 5 := by
      have h8e5 : (8 : ℝ) ≤ Real.exp 5 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h5 : (2 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) he 5
        rw [← Real.exp_nat_mul] at h5; norm_num at h5 ⊢; linarith
      have := Real.log_le_log (by norm_num) h8e5; rwa [Real.log_exp] at this
    have hsum : Real.log (8 * Real.exp (4 * pN)) ≤ Real.log (N : ℝ) := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      linarith
    exact (Real.log_le_log_iff (by positivity) hNpos).mp hsum
  have hpow4 : 16 * (N : ℝ) ^ 4 * Real.exp (-(4 * pN)) ≤ (cS : ℝ) ^ 4 := by
    have h := pow_le_pow_left₀ (by positivity) hS_ge 4
    have hlhs : (2 * (N : ℝ) * Real.exp (-pN)) ^ 4 = 16 * (N : ℝ) ^ 4 * Real.exp (-(4 * pN)) := by
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf
    linarith
  have hq3 : (q : ℝ) ^ 3 ≤ 64 * (N : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ hqpos_r.le hqle_r 3
    have : (4 * (N : ℝ)) ^ 3 = 64 * (N : ℝ) ^ 3 := by ring
    linarith
  have h2q3 : 2 * (q : ℝ) ^ 3 ≤ (cS : ℝ) ^ 4 := by
    have h1 : 128 * (N : ℝ) ^ 3 ≤ 16 * (N : ℝ) ^ 4 * Real.exp (-(4 * pN)) := by
      have hmul := mul_le_mul_of_nonneg_right h8exp (by positivity : (0 : ℝ) ≤ 16 * (N : ℝ) ^ 3 * Real.exp (-(4 * pN)))
      have hl : 8 * Real.exp (4 * pN) * (16 * (N : ℝ) ^ 3 * Real.exp (-(4 * pN))) = 128 * (N : ℝ) ^ 3 := by
        calc 8 * Real.exp (4 * pN) * (16 * (N : ℝ) ^ 3 * Real.exp (-(4 * pN)))
            = 128 * (N : ℝ) ^ 3 * (Real.exp (4 * pN) * Real.exp (-(4 * pN))) := by ring
          _ = 128 * (N : ℝ) ^ 3 * Real.exp (4 * pN + -(4 * pN)) := by rw [← Real.exp_add]
          _ = 128 * (N : ℝ) ^ 3 := by rw [add_neg_cancel, Real.exp_zero, mul_one]
      nlinarith
    linarith
  have heq : ((cS : ℝ) / (q : ℝ)) ^ 4 * (q : ℝ) = (cS : ℝ) ^ 4 / (q : ℝ) ^ 3 := by
    rw [div_pow, div_mul_eq_mul_div, show (q : ℝ) ^ 4 = (q : ℝ) ^ 3 * (q : ℝ) by ring,
      mul_div_mul_right _ _ hqpos_r.ne']
  rw [heq, le_div_iff₀ (pow_pos hqpos_r 3)]
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2.H1 := by
  intro hvn hinv
  obtain ⟨D, L₀, T₀, hD, hstep⟩ := hinv
  let L : ℝ := max L₀ 1
  let T : ℝ := max T₀ 900
  refine ⟨D, L, T, hD, ?_⟩
  intro N S hN2 hSsub hScard hSfree
  dsimp only
  set pN : ℝ := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
  intro hTp hbud
  have hL1 : 1 ≤ L := le_max_right _ _
  have hL₀ : L₀ ≤ L := le_max_left _ _
  have hT₀ : T₀ < pN := lt_of_le_of_lt (le_max_left _ _) hTp
  have hp900 : (900 : ℝ) ≤ pN := (le_max_right _ _).trans hTp.le
  have hbud₀ : L₀ * Real.sqrt pN ≤ Real.log (Real.log (N : ℝ)) :=
    (mul_le_mul_of_nonneg_right hL₀ (Real.sqrt_nonneg pN)).trans hbud
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨hEcard, hEfree⟩ := cyclic_embed_5ap_free hq_prime hq_gt hSsub hSfree
  let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
  have hdense : 2 ≤ ((E.card : ℝ) / (q : ℝ)) ^ 4 * (q : ℝ) := by
    have hEcard_r : (E.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hEcard
    rw [hEcard_r]
    exact dense4_of_sqrt_budget hL1 hN2 hScard hq_prime.pos (by omega) hp900 (le_max_right _ _) hbud
  have hU4 := hvn q E hEfree hdense
  exact hstep N S hN2 hSsub hScard hT₀ hbud₀ ⟨q, inferInstance, hq_gt, by omega, hU4⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2
