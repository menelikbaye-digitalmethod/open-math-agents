import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic

/-!
# Prime-cyclic condensation reduction for 4^(2^m) scales (k >= 4)

Reduces the dyadic-condensation progression threshold on `[1, 4 ^ (2 ^ m)]`
(`4 ^ (2 ^ m) < 2 ^ m * S.card * (m + 1) ^ 2` forces a `k`-AP for all `k >= 4`)
to the prime-cyclic density bound
  `|E| ≤ C * p / (log p * (log log p) ^ 3)` in `ZMod p`,
split into `k = 4` (`H1`) and `k >= 5` (`H2`), via Bertrand's postulate
(`2 * 4 ^ (2 ^ m) < p ≤ 4 * 4 ^ (2 ^ m)`) and wraparound-free Freiman embedding.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1

open Erdos142 Filter Real

/-- Prime-cyclic 4-AP-free bound at the `p / (log p * (log log p) ^ 3)` threshold. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 3)

/-- Prime-cyclic k-AP-free bound at the `p / (log p * (log log p) ^ 3)` threshold for `k >= 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 3)

lemma cyclic_embed_no_wrap {k N p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hpN : 2 * N < p) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    have hyN := (Finset.mem_Icc.mp (hS hy)).2
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  refine ⟨E, Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hmem⟩
  have hmem_nat : ∀ i < k, ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := fun i hi =>
    Finset.mem_image.mp (hmem i hi)
  choose xs hxsS hxseq using hmem_nat
  have hxs_bd : ∀ i (hi : i < k), 1 ≤ xs i hi ∧ xs i hi ≤ N := fun i hi =>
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
    have hd_eq : (δ : ZMod p) = d := by
      have hsum : (xs 0 (by omega) : ZMod p) + (δ : ZMod p) = (xs 1 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hlt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 0 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 0 (by omega) : ZMod p) := by ring
        _ = (xs 1 (by omega) : ZMod p) - (xs 0 (by omega) : ZMod p) := by rw [hsum]
        _ = (a + d) - a := by rw [h0, h1]
        _ = d := by ring
    have hstep : ∀ i (hi : i + 1 < k), xs (i + 1) hi = xs i (by omega) + δ := by
      intro i hi
      have hcast : ((xs (i + 1) hi : ℕ) : ZMod p) = ((xs i (by omega) + δ : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]
        ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hformula : ∀ i (hi : i < k), xs i hi = xs 0 (by omega) + i * δ := by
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
    have hd_eq : (δ : ZMod p) = -d := by
      have hsum : (xs 1 (by omega) : ZMod p) + (δ : ZMod p) = (xs 0 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hgt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 1 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 1 (by omega) : ZMod p) := by ring
        _ = (xs 0 (by omega) : ZMod p) - (xs 1 (by omega) : ZMod p) := by rw [hsum]
        _ = a - (a + d) := by rw [h0, h1]
        _ = -d := by ring
    have hstep : ∀ i (hi : i + 1 < k), xs (i + 1) hi + δ = xs i (by omega) := by
      intro i hi
      have hcast : ((xs (i + 1) hi + δ : ℕ) : ZMod p) = ((xs i (by omega) : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]
        ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hrev : ∀ i (hi : i < k), xs (k - 1 - i) (by omega) = xs (k - 1) (by omega) + i * δ := by
      intro i
      induction i with
      | zero => intro hi; simp
      | succ i ih =>
        intro hi
        have hs := hstep (k - 1 - (i + 1)) (by omega)
        have hprev := ih (by omega)
        have hEq : xs (k - 1 - (i + 1) + 1) (by omega) = xs (k - 1 - i) (by omega) := by
          congr 1; omega
        rw [hEq] at hs
        have : xs (k - 1 - (i + 1)) (by omega) = xs (k - 1 - i) (by omega) + δ := by omega
        rw [this, hprev]; ring
    refine hfree ⟨xs (k - 1) (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hrev i hi]; exact hxsS (k - 1 - i) (by omega)

lemma dense_ap_of_cyclic {k : ℕ} (hk : 2 ≤ k)
    (hcyc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) / (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 3)) :
    ∀ᶠ m : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 ^ (2 ^ m)) →
      4 ^ (2 ^ m) < 2 ^ m * S.card * (m + 1) ^ 2 → ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  obtain ⟨C, hC, hP⟩ := hcyc
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hP
  have hm_top : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4_gt1 : 1 < Real.log 4 := by
    have he4 : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he4
  filter_upwards [eventually_ge_atTop (max P₀ 4),
    hm_top.eventually (eventually_gt_atTop (16 * C / (Real.log 2 / 2) ^ 3))] with m hm hmbig S hS hdense
  have hmP : P₀ ≤ m := (le_max_left _ _).trans hm
  have hm4 : 4 ≤ m := (le_max_right _ _).trans hm
  by_contra hfree
  set N : ℕ := 4 ^ (2 ^ m)
  have hN_pos : 0 < N := by positivity
  obtain ⟨p, hp, hp2N, hp4N⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by positivity)
  have hpP₀ : P₀ ≤ p := by
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : 2 ^ m < 4 ^ (2 ^ m) := Nat.lt_pow_self (by decide : 1 < 4)
    omega
  obtain ⟨E, hEcard, hEfree⟩ := cyclic_embed_no_wrap hk hp hp2N hS hfree
  have hEb := hP₀ p hpP₀ hp E hEfree
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hNp : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show N ≤ p by omega)
  have hp_le : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (show p ≤ 4 * N by omega)
  have hlogN_eq : Real.log (N : ℝ) = (2 : ℝ) ^ m * Real.log 4 := by
    dsimp [N]
    push_cast
    rw [Real.log_pow]
    norm_cast
  have hlogp_ge : (2 : ℝ) ^ m ≤ Real.log (p : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hNR hNp
    rw [hlogN_eq] at h1
    have h2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m * Real.log 4 := by
      have : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      nlinarith
    linarith
  have hllp_ge : (m : ℝ) * Real.log 2 ≤ Real.log (Real.log (p : ℝ)) := by
    have h1 : Real.log ((2 : ℝ) ^ m) ≤ Real.log (Real.log (p : ℝ)) :=
      Real.log_le_log (by positivity) hlogp_ge
    rwa [Real.log_pow] at h1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hm_half : ((m : ℝ) + 1) / 2 ≤ (m : ℝ) := by linarith
  have hllp_ge2 : ((m : ℝ) + 1) * (Real.log 2 / 2) ≤ Real.log (Real.log (p : ℝ)) := by
    nlinarith [hlog2_pos]
  have hll_pos : 0 < ((m : ℝ) + 1) * (Real.log 2 / 2) := by positivity
  have hll3_ge : ((m : ℝ) + 1) ^ 3 * (Real.log 2 / 2) ^ 3 ≤ Real.log (Real.log (p : ℝ)) ^ 3 := by
    have := pow_le_pow_left₀ hll_pos.le hllp_ge2 3
    linarith [show (((m : ℝ) + 1) * (Real.log 2 / 2)) ^ 3 =
      ((m : ℝ) + 1) ^ 3 * (Real.log 2 / 2) ^ 3 by ring]
  have hden_ge : (2 : ℝ) ^ m * (((m : ℝ) + 1) ^ 3 * (Real.log 2 / 2) ^ 3) ≤
      Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 3 :=
    mul_le_mul hlogp_ge hll3_ge (by positivity) (by positivity)
  have hden_pos : 0 < (2 : ℝ) ^ m * (((m : ℝ) + 1) ^ 3 * (Real.log 2 / 2) ^ 3) := by positivity
  have hEcard' : (E.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hEcard
  rw [hEcard'] at hEb
  have hS_le : (S.card : ℝ) ≤
      4 * C * (N : ℝ) / ((2 : ℝ) ^ m * (((m : ℝ) + 1) ^ 3 * (Real.log 2 / 2) ^ 3)) := by
    calc
      (S.card : ℝ) ≤ C * (p : ℝ) / (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 3) := hEb
      _ ≤ C * (4 * (N : ℝ)) / ((2 : ℝ) ^ m * (((m : ℝ) + 1) ^ 3 * (Real.log 2 / 2) ^ 3)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hp_le hC.le) hden_pos hden_ge
      _ = 4 * C * (N : ℝ) / ((2 : ℝ) ^ m * (((m : ℝ) + 1) ^ 3 * (Real.log 2 / 2) ^ 3)) := by ring
  have hdenseR : (N : ℝ) < (2 : ℝ) ^ m * (S.card : ℝ) * ((m : ℝ) + 1) ^ 2 := by
    have : (N : ℝ) < ((2 ^ m * S.card * (m + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hdense
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using this
  have hS_mul : (S.card : ℝ) * ((2 : ℝ) ^ m * (((m : ℝ) + 1) ^ 3 * (Real.log 2 / 2) ^ 3)) ≤
      4 * C * (N : ℝ) := (le_div_iff₀ hden_pos).mp hS_le
  have hcoeff : 16 * C < (m : ℝ) * (Real.log 2 / 2) ^ 3 := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (Real.log 2 / 2) ^ 3)).mp hmbig
    linarith
  have hcoeff2 : 4 * C < ((m : ℝ) + 1) * (Real.log 2 / 2) ^ 3 := by
    have : (0 : ℝ) < (Real.log 2 / 2) ^ 3 := by positivity
    nlinarith
  have hprod : ((2 : ℝ) ^ m * (S.card : ℝ) * ((m : ℝ) + 1) ^ 2) *
      (((m : ℝ) + 1) * (Real.log 2 / 2) ^ 3) ≤ 4 * C * (N : ℝ) := by
    linarith [show ((2 : ℝ) ^ m * (S.card : ℝ) * ((m : ℝ) + 1) ^ 2) *
      (((m : ℝ) + 1) * (Real.log 2 / 2) ^ 3) =
      (S.card : ℝ) * ((2 : ℝ) ^ m * (((m : ℝ) + 1) ^ 3 * (Real.log 2 / 2) ^ 3)) by ring]
  have hgt : 4 * C * (N : ℝ) < (N : ℝ) * (((m : ℝ) + 1) * (Real.log 2 / 2) ^ 3) := by
    nlinarith
  have hlt2 : (N : ℝ) * (((m : ℝ) + 1) * (Real.log 2 / 2) ^ 3) <
      ((2 : ℝ) ^ m * (S.card : ℝ) * ((m : ℝ) + 1) ^ 2) *
      (((m : ℝ) + 1) * (Real.log 2 / 2) ^ 3) :=
    mul_lt_mul_of_pos_right hdenseR (by positivity)
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3.H1 := by
  intro h4 h5 k hk
  rcases eq_or_lt_of_le hk with rfl | hk5
  · exact dense_ap_of_cyclic (by decide) h4
  · exact dense_ap_of_cyclic (by omega) (h5 k hk5)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1
