import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib

/-!
# Prime-cyclic quadratic-logarithmic reduction for doubly-exponential scales (k >= 5)

Reduces `Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3.R3.H2` (doubly-exponential
density decay `r k (4 ^ (2 ^ m)) / 4 ^ (2 ^ m) ≤ C / (m ^ p * 2 ^ m)` for all `k >= 5`)
to prime-cyclic `k`-AP-free density bounds at the `C * p / (log p) ^ 2` threshold in
`ZMod p`, split into `k = 5` (`H1`) and `k >= 6` (`H2`), via:
1. Extremal subset extraction at `N = 4 ^ (2 ^ m)`.
2. Bertrand-prime (`2 * N < q ≤ 4 * N`) wraparound-free Freiman embedding into `ZMod q`.
3. Logarithmic scale comparison `log q ≥ 2 ^ m * log 4 ≥ 2 ^ m` and `m ^ 2 ≤ 2 ^ m`
   for `m ≥ 4`, giving `1 / (log q) ^ 2 ≤ 1 / (m ^ 2 * 2 ^ m)`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R1

open Erdos142 Filter Real

/-- Prime-cyclic 5-AP-free bound at the `(log q) ^ 2` threshold. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, q.Prime →
    ∀ E : Finset (ZMod q),
      (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E) →
      (E.card : ℝ) ≤ C * (q : ℝ) / Real.log (q : ℝ) ^ 2

/-- Prime-cyclic k-AP-free bound at the `(log q) ^ 2` threshold for all `k >= 6`. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, q.Prime →
    ∀ E : Finset (ZMod q),
      (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod q) * d ∈ E) →
      (E.card : ℝ) ≤ C * (q : ℝ) / Real.log (q : ℝ) ^ 2

lemma exists_extremal_ap_free {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) ∧
      S.card = r k N := by
  let M : Set ℕ :=
    {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hne : M.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
    intro t ht hAP
    have hte : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    subst hte
    have hk0 : (0 : ℕ∞) < k := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hk0 hAP).elim
  have hbdd : BddAbove M := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    exact (Finset.card_le_card hS).trans_eq (by simp [Nat.card_Icc])
  obtain ⟨S, hsub, hfree, hcard⟩ := Nat.sSup_mem hne hbdd
  refine ⟨S, hsub, ?_, hcard⟩
  rintro ⟨a, d, hd, hmem⟩
  let T : Finset ℕ := (Finset.range k).image (fun i => a + i * d)
  have hTsub : (T : Set ℕ) ⊆ (S : Set ℕ) := by
    intro y hy
    simp only [T, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    exact hmem i hi
  have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hTcard : ENat.card (T : Set ℕ) = k := by
    have hTc : T.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, hTc]
  have hTeq : (T : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext y
    simp only [T, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
      Set.mem_ofPred_eq, smul_eq_mul]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, by exact_mod_cast hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, by exact_mod_cast hi, rfl⟩
  have hle : (k : ℕ∞) ≤ 1 := hfree (T : Set ℕ) hTsub ⟨a, d, hTcard, hTeq⟩
  have hlt : (1 : ℕ∞) < k := by exact_mod_cast (show 1 < k by omega)
  exact not_lt_of_ge hle hlt

lemma cyclic_embed_no_wrap {k N q : ℕ} (hk : 2 ≤ k) (hq : q.Prime)
    (hqN : 2 * N < q) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∃ E : Finset (ZMod q), E.card = S.card ∧
      ¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod q) * d ∈ E := by
  have : NeZero q := ⟨hq.ne_zero⟩
  let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod q)) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    have hyN := (Finset.mem_Icc.mp (hS hy)).2
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  refine ⟨E, Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hmem⟩
  have hmem_nat : ∀ i < k, ∃ x ∈ S, (x : ZMod q) = a + (i : ZMod q) * d := fun i hi =>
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
    have hd_eq : (δ : ZMod q) = d := by
      have hsum : (xs 0 (by omega) : ZMod q) + (δ : ZMod q) = (xs 1 (by omega) : ZMod q) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hlt.le]
      have h0 : (xs 0 (by omega) : ZMod q) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod q) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod q) = ((xs 0 (by omega) : ZMod q) + (δ : ZMod q)) - (xs 0 (by omega) : ZMod q) := by ring
        _ = (xs 1 (by omega) : ZMod q) - (xs 0 (by omega) : ZMod q) := by rw [hsum]
        _ = (a + d) - a := by rw [h0, h1]
        _ = d := by ring
    have hstep : ∀ i (hi : i + 1 < k), xs (i + 1) hi = xs i (by omega) + δ := by
      intro i hi
      have hcast : ((xs (i + 1) hi : ℕ) : ZMod q) = ((xs i (by omega) + δ : ℕ) : ZMod q) := by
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
    have hd_eq : (δ : ZMod q) = -d := by
      have hsum : (xs 1 (by omega) : ZMod q) + (δ : ZMod q) = (xs 0 (by omega) : ZMod q) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hgt.le]
      have h0 : (xs 0 (by omega) : ZMod q) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod q) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod q) = ((xs 1 (by omega) : ZMod q) + (δ : ZMod q)) - (xs 1 (by omega) : ZMod q) := by ring
        _ = (xs 0 (by omega) : ZMod q) - (xs 1 (by omega) : ZMod q) := by rw [hsum]
        _ = a - (a + d) := by rw [h0, h1]
        _ = -d := by ring
    have hstep : ∀ i (hi : i + 1 < k), xs (i + 1) hi + δ = xs i (by omega) := by
      intro i hi
      have hcast : ((xs (i + 1) hi + δ : ℕ) : ZMod q) = ((xs i (by omega) : ℕ) : ZMod q) := by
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

lemma sq_le_two_pow : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h4 | hlt
    · have hm3 : m = 3 := by omega
      subst hm3; decide
    · have hih := ih (by omega)
      have h2m : 2 * m + 1 ≤ m ^ 2 := by nlinarith
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      nlinarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3.H2 := by
  intro h5 h6 k hk
  have hcyc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, q.Prime →
      ∀ E : Finset (ZMod q),
        (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod q) * d ∈ E) →
        (E.card : ℝ) ≤ C * (q : ℝ) / Real.log (q : ℝ) ^ 2 := by
    rcases eq_or_lt_of_le hk with rfl | hk6
    · exact h5
    · exact h6 k hk6
  obtain ⟨C, hC, hQ⟩ := hcyc
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp hQ
  refine ⟨4 * C, 2, by positivity, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (max Q₀ 4)] with m hm
  have hmQ : Q₀ ≤ m := (le_max_left _ _).trans hm
  have hm4 : 4 ≤ m := (le_max_right _ _).trans hm
  let N : ℕ := 4 ^ (2 ^ m)
  have hNpos : 0 < N := by positivity
  obtain ⟨S, hSsub, hSfree, hScard⟩ := exists_extremal_ap_free (k := k) (by omega) N
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by positivity)
  have hqQ₀ : Q₀ ≤ q := by
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : 2 ^ m < 4 ^ (2 ^ m) := Nat.lt_pow_self (by decide : 1 < 4)
    omega
  obtain ⟨E, hEcard, hEfree⟩ := cyclic_embed_no_wrap (by omega) hq_prime hq_gt hSsub hSfree
  have hEb := hQ₀ q hqQ₀ hq_prime E hEfree
  have hEcard' : (E.card : ℝ) = (r k N : ℝ) := by exact_mod_cast hEcard.trans hScard
  rw [hEcard'] at hEb
  have hlog4 : 1 < Real.log 4 := by
    have he4 : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he4
  have hN_r_pos : (0 : ℝ) < (4 : ℝ) ^ (2 ^ m : ℕ) := by positivity
  have hq_ge_N : (4 : ℝ) ^ (2 ^ m : ℕ) ≤ (q : ℝ) := by
    exact_mod_cast (show N ≤ q by omega)
  have hq_le_4N : (q : ℝ) ≤ 4 * (4 : ℝ) ^ (2 ^ m : ℕ) := by
    exact_mod_cast (show q ≤ 4 * N by omega)
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hlogq_ge : (2 : ℝ) ^ m ≤ Real.log (q : ℝ) := by
    have h1 : Real.log ((4 : ℝ) ^ (2 ^ m : ℕ)) ≤ Real.log (q : ℝ) := Real.log_le_log hN_r_pos hq_ge_N
    rw [Real.log_pow] at h1
    have hcast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
    rw [hcast] at h1
    nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm2_le : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by
    exact_mod_cast sq_le_two_pow m hm4
  have hlogq_sq : (m : ℝ) ^ 2 * (2 : ℝ) ^ m ≤ Real.log (q : ℝ) ^ 2 := by
    have hsq : ((2 : ℝ) ^ m) ^ 2 ≤ Real.log (q : ℝ) ^ 2 :=
      pow_le_pow_left₀ h2m_pos.le hlogq_ge 2
    nlinarith [mul_le_mul_of_nonneg_right hm2_le h2m_pos.le]
  have hr_le : (r k N : ℝ) ≤ 4 * C * (4 : ℝ) ^ (2 ^ m : ℕ) / ((m : ℝ) ^ 2 * (2 : ℝ) ^ m) := by
    calc
      (r k N : ℝ) ≤ C * (q : ℝ) / Real.log (q : ℝ) ^ 2 := hEb
      _ ≤ C * (4 * (4 : ℝ) ^ (2 ^ m : ℕ)) / ((m : ℝ) ^ 2 * (2 : ℝ) ^ m) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hq_le_4N hC.le)
            (by positivity) hlogq_sq
      _ = 4 * C * (4 : ℝ) ^ (2 ^ m : ℕ) / ((m : ℝ) ^ 2 * (2 : ℝ) ^ m) := by ring
  have hpow2 : (m : ℝ) ^ (2 : ℝ) = (m : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow2]
  calc
    (r k N : ℝ) / (4 : ℝ) ^ (2 ^ m : ℕ)
        ≤ (4 * C * (4 : ℝ) ^ (2 ^ m : ℕ) / ((m : ℝ) ^ 2 * (2 : ℝ) ^ m)) / (4 : ℝ) ^ (2 ^ m : ℕ) :=
          div_le_div_of_nonneg_right hr_le hN_r_pos.le
    _ = (4 * C * ((m : ℝ) ^ 2)⁻¹) / (2 : ℝ) ^ m := by
          field_simp [hN_r_pos.ne', hm_pos.ne', h2m_pos.ne']

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R1
