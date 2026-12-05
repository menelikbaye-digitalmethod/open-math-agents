import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib

/-!
# Gowers U^5 control + inverse halving density increment for 6-APs (`R1.H2.R1.H1.R2.H2`)

Reduces `Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2` (halving the log-density
parameter `p' ≤ p / 2` with `D * √p` log-log length loss for `k ≥ 6`) to:
1. `H1` (Gowers `U^5` non-uniformity of 6-AP-free subsets of `ZMod q` above `2 ≤ α ^ 5 * q`).
2. `H2` (`U^5` inverse theorem -> halving density increment for `k = 6`).
3. `H3` (Halving density increment for `k ≥ 7`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R2

open Filter Real Finset

/-- Gowers `U^5` non-uniformity of 6-AP-free subsets of `ZMod q` above the `2 ≤ α^5 q` threshold. -/
def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Finset (ZMod q)),
    (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod q → ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    2 ≤ α ^ 5 * (q : ℝ) →
    (q : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ h₅ : ZMod q, ∑ x : ZMod q,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅)

/-- `U^5` inverse theorem to halving density increment for `k = 6`. -/
def H2 : Prop :=
  ∃ D L₀ T₀ : ℝ, 0 < D ∧ ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
    T₀ < p → L₀ * Real.sqrt p ≤ Real.log (Real.log (N : ℝ)) →
    (∃ (q : ℕ) (_ : Fact q.Prime), 2 * N < q ∧ q ≤ 4 * N ∧
      let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
      let δ : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - δ
      let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
      let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
      let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
      let g4 : ZMod q → ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
      (q : ℝ) ^ 6 * (δ ^ 6 / 12) ^ 32 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ h₅ : ZMod q, ∑ x : ZMod q,
          g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅)) →
    ∃ a r M : ℕ, 0 < r ∧ 2 ≤ M ∧
      (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * r ∈ Finset.Icc 1 N) ∧
      let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * r ∈ S)
      let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
      0 < U.card ∧ p' ≤ p / 2 ∧
        Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (M : ℝ)) + D * Real.sqrt p

/-- Halving density increment for progressions of length `k ≥ 7`. -/
def H3 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ D L T : ℝ, 0 < D ∧ ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
    T < p → L * Real.sqrt p ≤ Real.log (Real.log (N : ℝ)) →
    ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧
      (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
      let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S)
      let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
      0 < U.card ∧ p' ≤ p / 2 ∧
        Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (M : ℝ)) + D * Real.sqrt p

lemma cyclic_embed_6ap_free {N p : ℕ} (hp : p.Prime) (hpN : 2 * N < p)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 6, a + i * d ∈ S) :
    (S.image (fun x : ℕ => (x : ZMod p))).card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 6 →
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
  have hmem_nat : ∀ i : ℕ, i < 6 → ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := fun i hi =>
    Finset.mem_image.mp (hmem i hi)
  choose xs hxsS hxseq using hmem_nat
  have hxs_bd : ∀ i (hi : i < 6), 1 ≤ xs i hi ∧ xs i hi ≤ N := fun i hi =>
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
    have hstep : ∀ i (hi : i + 1 < 6), xs (i + 1) hi = xs i (by omega) + δ := by
      intro i hi
      have hcast : ((xs (i + 1) hi : ℕ) : ZMod p) = ((xs i (by omega) + δ : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]; ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hformula : ∀ i (hi : i < 6), xs i hi = xs 0 (by omega) + i * δ := by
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
    have hstep : ∀ i (hi : i + 1 < 6), xs (i + 1) hi + δ = xs i (by omega) := by
      intro i hi
      have hcast : ((xs (i + 1) hi + δ : ℕ) : ZMod p) = ((xs i (by omega) : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]; ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hrev : ∀ i (hi : i < 6), xs (5 - i) (by omega) = xs 5 (by omega) + i * δ := by
      intro i; induction i with
      | zero => intro hi; simp
      | succ i ih =>
        intro hi
        have hs := hstep (5 - (i + 1)) (by omega)
        have hprev := ih (by omega)
        have hEq : xs (5 - (i + 1) + 1) (by omega) = xs (5 - i) (by omega) := by congr 1; omega
        rw [hEq] at hs
        have : xs (5 - (i + 1)) (by omega) = xs (5 - i) (by omega) + δ := by omega
        rw [this, hprev]; ring
    refine hfree ⟨xs 5 (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hrev i hi]; exact hxsS (5 - i) (by omega)

lemma dense5_of_sqrt_budget {N cS q : ℕ} {L pN : ℝ}
    (hL1 : 1 ≤ L) (hN2 : 2 ≤ N) (hSpos : 0 < cS) (hqpos : 0 < q) (hqle : q ≤ 4 * N)
    (hp1600 : 1600 ≤ pN) (hlogS : Real.log (2 * (N : ℝ) / (cS : ℝ)) ≤ pN)
    (hbud : L * Real.sqrt pN ≤ Real.log (Real.log (N : ℝ))) :
    2 ≤ ((cS : ℝ) / (q : ℝ)) ^ 5 * (q : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hSpos_r : (0 : ℝ) < (cS : ℝ) := by exact_mod_cast hSpos
  have hqpos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hqle_r : (q : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hqle
  have hsqrt40 : 40 ≤ Real.sqrt pN := by
    have := Real.sqrt_le_sqrt hp1600
    rwa [show (1600 : ℝ) = 40 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hLsqrt : Real.sqrt pN ≤ L * Real.sqrt pN := by nlinarith
  have h5p_le_logN : 5 * pN + 10 ≤ Real.log (N : ℝ) := by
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
  have h16exp : 16 * Real.exp (5 * pN) ≤ (N : ℝ) := by
    have hlog16 : Real.log 16 ≤ 10 := by
      have h16e10 : (16 : ℝ) ≤ Real.exp 10 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h10 : (2 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) he 10
        rw [← Real.exp_nat_mul] at h10; norm_num at h10 ⊢; linarith
      have := Real.log_le_log (by norm_num) h16e10; rwa [Real.log_exp] at this
    have hsum : Real.log (16 * Real.exp (5 * pN)) ≤ Real.log (N : ℝ) := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      linarith
    exact (Real.log_le_log_iff (by positivity) hNpos).mp hsum
  have hpow5 : 32 * (N : ℝ) ^ 5 * Real.exp (-(5 * pN)) ≤ (cS : ℝ) ^ 5 := by
    have h := pow_le_pow_left₀ (by positivity) hS_ge 5
    have hlhs : (2 * (N : ℝ) * Real.exp (-pN)) ^ 5 = 32 * (N : ℝ) ^ 5 * Real.exp (-(5 * pN)) := by
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf
    linarith
  have hq4 : (q : ℝ) ^ 4 ≤ 256 * (N : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ hqpos_r.le hqle_r 4
    have : (4 * (N : ℝ)) ^ 4 = 256 * (N : ℝ) ^ 4 := by ring
    linarith
  have h2q4 : 2 * (q : ℝ) ^ 4 ≤ (cS : ℝ) ^ 5 := by
    have h1 : 512 * (N : ℝ) ^ 4 ≤ 32 * (N : ℝ) ^ 5 * Real.exp (-(5 * pN)) := by
      have hmul := mul_le_mul_of_nonneg_right h16exp (by positivity : (0 : ℝ) ≤ 32 * (N : ℝ) ^ 4 * Real.exp (-(5 * pN)))
      have hl : 16 * Real.exp (5 * pN) * (32 * (N : ℝ) ^ 4 * Real.exp (-(5 * pN))) = 512 * (N : ℝ) ^ 4 := by
        calc 16 * Real.exp (5 * pN) * (32 * (N : ℝ) ^ 4 * Real.exp (-(5 * pN)))
            = 512 * (N : ℝ) ^ 4 * (Real.exp (5 * pN) * Real.exp (-(5 * pN))) := by ring
          _ = 512 * (N : ℝ) ^ 4 * Real.exp (5 * pN + -(5 * pN)) := by rw [← Real.exp_add]
          _ = 512 * (N : ℝ) ^ 4 := by rw [add_neg_cancel, Real.exp_zero, mul_one]
      nlinarith
    linarith
  have heq : ((cS : ℝ) / (q : ℝ)) ^ 5 * (q : ℝ) = (cS : ℝ) ^ 5 / (q : ℝ) ^ 4 := by
    rw [div_pow, div_mul_eq_mul_div, show (q : ℝ) ^ 5 = (q : ℝ) ^ 4 * (q : ℝ) by ring,
      mul_div_mul_right _ _ hqpos_r.ne']
  rw [heq, le_div_iff₀ (pow_pos hqpos_r 4)]
  linarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2.H2 := by
  intro hvn hinv hhi k hk
  by_cases hk6 : k = 6
  · subst hk6
    obtain ⟨D, L₀, T₀, hD, hstep⟩ := hinv
    let L : ℝ := max L₀ 1
    let T : ℝ := max T₀ 1600
    refine ⟨D, L, T, hD, ?_⟩
    intro N S hN2 hSsub hScard hSfree
    dsimp only
    set pN : ℝ := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
    intro hTp hbud
    have hL1 : 1 ≤ L := le_max_right _ _
    have hL₀ : L₀ ≤ L := le_max_left _ _
    have hT₀ : T₀ < pN := lt_of_le_of_lt (le_max_left _ _) hTp
    have hp1600 : (1600 : ℝ) ≤ pN := (le_max_right _ _).trans hTp.le
    have hbud₀ : L₀ * Real.sqrt pN ≤ Real.log (Real.log (N : ℝ)) :=
      (mul_le_mul_of_nonneg_right hL₀ (Real.sqrt_nonneg pN)).trans hbud
    obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
    have : Fact q.Prime := ⟨hq_prime⟩
    obtain ⟨hEcard, hEfree⟩ := cyclic_embed_6ap_free hq_prime hq_gt hSsub hSfree
    let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
    have hdense : 2 ≤ ((E.card : ℝ) / (q : ℝ)) ^ 5 * (q : ℝ) := by
      have hEcard_r : (E.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hEcard
      rw [hEcard_r]
      exact dense5_of_sqrt_budget hL1 hN2 hScard hq_prime.pos (by omega) hp1600 (le_max_right _ _) hbud
    have hU5 := hvn q E hEfree hdense
    exact hstep N S hN2 hSsub hScard hT₀ hbud₀ ⟨q, inferInstance, hq_gt, by omega, hU5⟩
  · exact hhi k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R2
