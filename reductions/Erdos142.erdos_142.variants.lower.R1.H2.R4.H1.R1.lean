import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic

/-!
# Prime-cyclic cubic-logarithmic reduction for the 4-adic logarithmic moment step (k >= 4)

Reduces `Erdos142.erdos_142.variants.lower.R1.H2.R4.H1` (divergence of the first logarithmic
moment `∑_{n ∈ A} (Nat.log 4 n) / n` on separated 4-adic blocks `(4 * 4 ^ j, 5 * 4 ^ j]`
forces `k`-APs for all `k >= 4`) to prime-cyclic `k`-AP-free density bounds at the
`C * p / (log p) ^ 3` threshold in `ZMod p`, split into `k = 4` (`H1`) and `k >= 5` (`H2`), via:
1. Slicing `A` into 4-adic block slices `B j ⊆ [1, 4 ^ j]` and proving `Nat.log 4 x = j + 1`
   on `(4 * 4 ^ j, 5 * 4 ^ j]`.
2. Bertrand-prime (`2 * 4 ^ j < p ≤ 4 * 4 ^ j`) wraparound-free Freiman embedding into `ZMod p`.
3. Summability of `(j + 1) / (j ^ 3)` by `p`-series comparison, contradicting divergence.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1

open Erdos142 Filter Real

/-- Prime-cyclic 4-AP-free bound at the `(log p) ^ 3` threshold. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 3

/-- Prime-cyclic k-AP-free bound at the `(log p) ^ 3` threshold for all `k >= 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 3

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

lemma nat_log_four_block {j x : ℕ} (hlo : 4 * 4 ^ j < x) (hhi : x ≤ 5 * 4 ^ j) :
    Nat.log 4 x = j + 1 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · have : 4 ^ (j + 1) = 4 * 4 ^ j := by rw [pow_succ']
    omega
  · have : 4 ^ (j + 2) = 16 * 4 ^ j := by rw [pow_succ', pow_succ']; ring
    have hp : 0 < 4 ^ j := by positivity
    omega

lemma summable_moment_of_slices {A : Set ℕ}
    (hsupp : ∀ x ∈ A, ∃ j : ℕ, 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j)
    (B : ℕ → Finset ℕ) (hB_sub : ∀ j, B j ⊆ Finset.Icc 1 (4 ^ j))
    (hB_mem : ∀ x ∈ A, ∃ j : ℕ, ∃ b ∈ B j, x = 4 * 4 ^ j + b)
    (hsum : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * ((B j).card : ℝ) / (4 : ℝ) ^ j)) :
    Summable (A.indicator (fun n : ℕ => (Nat.log 4 n : ℝ) / (n : ℝ))) := by
  classical
  have hnonneg : ∀ n : ℕ, 0 ≤ A.indicator (fun n : ℕ => (Nat.log 4 n : ℝ) / (n : ℝ)) n := by
    intro n
    by_cases hn : n ∈ A
    · rw [Set.indicator_of_mem hn]; positivity
    · rw [Set.indicator_of_notMem hn]
  refine summable_of_sum_le hnonneg (c := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * ((B j).card : ℝ) / (4 : ℝ) ^ j)
    (fun s => ?_)
  let sA : Finset ℕ := s.filter (fun n => n ∈ A)
  have hs_eq : ∑ n ∈ s, A.indicator (fun n : ℕ => (Nat.log 4 n : ℝ) / (n : ℝ)) n =
      ∑ n ∈ sA, (Nat.log 4 n : ℝ) / (n : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : n ∈ A <;> simp [Set.indicator, hn]
  rw [hs_eq]
  let J : ℕ := sA.sup (fun n => Nat.log 4 n) + 1
  let block : ℕ → Finset ℕ := fun j => (B j).image (fun b => 4 * 4 ^ j + b)
  have hcov : sA ⊆ (Finset.range J).biUnion block := by
    intro x hx
    have hxA : x ∈ A := (Finset.mem_filter.mp hx).2
    obtain ⟨j, b, hb, rfl⟩ := hB_mem x hxA
    have hb_bd := Finset.mem_Icc.mp (hB_sub j hb)
    have hlogx : Nat.log 4 (4 * 4 ^ j + b) = j + 1 := nat_log_four_block (by omega) (by omega)
    have hj_lt : j < J := by
      have hle : Nat.log 4 (4 * 4 ^ j + b) ≤ sA.sup (fun n => Nat.log 4 n) :=
        Finset.le_sup (f := fun n => Nat.log 4 n) hx
      omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
      Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
  have hblk_le : ∀ j : ℕ, ∑ x ∈ block j, (Nat.log 4 x : ℝ) / (x : ℝ) ≤
      ((j + 1 : ℕ) : ℝ) * ((B j).card : ℝ) / (4 : ℝ) ^ j := by
    intro j
    have hinj : Function.Injective (fun b => 4 * 4 ^ j + b) := fun _ _ h => Nat.add_left_cancel h
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    have hterm : ∀ b ∈ B j,
        (Nat.log 4 (4 * 4 ^ j + b) : ℝ) / ((4 * 4 ^ j + b : ℕ) : ℝ) ≤
          ((j + 1 : ℕ) : ℝ) / (4 : ℝ) ^ j := by
      intro b hb
      have hb_bd := Finset.mem_Icc.mp (hB_sub j hb)
      rw [nat_log_four_block (j := j) (by omega) (by omega)]
      have hden_ge : (4 : ℝ) ^ j ≤ ((4 * 4 ^ j + b : ℕ) : ℝ) := by
        have : 4 ^ j ≤ 4 * 4 ^ j + b := by omega
        exact_mod_cast this
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (by norm_num : (0 : ℝ) < 4) j) hden_ge
    calc
      ∑ b ∈ B j, (Nat.log 4 (4 * 4 ^ j + b) : ℝ) / ((4 * 4 ^ j + b : ℕ) : ℝ)
          ≤ ∑ _b ∈ B j, ((j + 1 : ℕ) : ℝ) / (4 : ℝ) ^ j := Finset.sum_le_sum hterm
      _ = ((B j).card : ℝ) * (((j + 1 : ℕ) : ℝ) / (4 : ℝ) ^ j) := by simp
      _ = ((j + 1 : ℕ) : ℝ) * ((B j).card : ℝ) / (4 : ℝ) ^ j := by ring
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ) block := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
    obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨b₂, hb₂, heq⟩ := Finset.mem_image.mp hx₂
    have hbd₁ := Finset.mem_Icc.mp (hB_sub j₁ hb₁)
    have hbd₂ := Finset.mem_Icc.mp (hB_sub j₂ hb₂)
    have hl₁ : Nat.log 4 (4 * 4 ^ j₁ + b₁) = j₁ + 1 := nat_log_four_block (j := j₁) (by omega) (by omega)
    have hl₂ : Nat.log 4 (4 * 4 ^ j₂ + b₂) = j₂ + 1 := nat_log_four_block (j := j₂) (by omega) (by omega)
    rw [heq] at hl₂
    omega
  calc
    ∑ n ∈ sA, (Nat.log 4 n : ℝ) / (n : ℝ)
        ≤ ∑ n ∈ (Finset.range J).biUnion block, (Nat.log 4 n : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
    _ = ∑ j ∈ Finset.range J, ∑ x ∈ block j, (Nat.log 4 x : ℝ) / (x : ℝ) :=
          Finset.sum_biUnion hdisj
    _ ≤ ∑ j ∈ Finset.range J, ((j + 1 : ℕ) : ℝ) * ((B j).card : ℝ) / (4 : ℝ) ^ j :=
          Finset.sum_le_sum fun j _ => hblk_le j
    _ ≤ ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * ((B j).card : ℝ) / (4 : ℝ) ^ j :=
          hsum.sum_le_tsum (Finset.range J) (fun j _ => by positivity)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4.H1 := by
  classical
  intro h4 h5 A hsupp hdiv k hk
  have hcyc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 3 := by
    rcases eq_or_lt_of_le hk with rfl | hk5
    · exact h4
    · exact h5 k hk5
  obtain ⟨C, hC, hP⟩ := hcyc
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hP
  by_contra hnoA
  let B : ℕ → Finset ℕ := fun j => (Finset.Icc 1 (4 ^ j)).filter (fun b => 4 * 4 ^ j + b ∈ A)
  have hB_sub : ∀ j, B j ⊆ Finset.Icc 1 (4 ^ j) := fun j => Finset.filter_subset _ _
  have hB_mem : ∀ x ∈ A, ∃ j : ℕ, ∃ b ∈ B j, x = 4 * 4 ^ j + b := by
    intro x hx
    obtain ⟨j, hlo, hhi⟩ := hsupp x hx
    refine ⟨j, x - 4 * 4 ^ j, ?_, by omega⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simpa [Nat.add_sub_of_le hlo.le] using hx
  have hB_no : ∀ j, ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ B j := by
    intro j
    rintro ⟨a, d, hd, hmem⟩
    refine hnoA ⟨4 * 4 ^ j + a, d, hd, fun i hi => ?_⟩
    have hb := (Finset.mem_filter.mp (hmem i hi)).2
    simpa [Nat.add_assoc] using hb
  have hsum : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * ((B j).card : ℝ) / (4 : ℝ) ^ j) := by
    have hbase : Summable (fun j : ℕ => (8 * C) * ((j : ℝ) ^ (2 : ℝ))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).mul_left (8 * C)
    apply hbase.of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop (max P₀ 2)] with j hj
    have hjP : P₀ ≤ j := (le_max_left _ _).trans hj
    have hj2 : 2 ≤ j := (le_max_right _ _).trans hj
    obtain ⟨p, hp, hp2N, hp4N⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * 4 ^ j) (by positivity)
    have hpP₀ : P₀ ≤ p := by
      have hjlt : j < 4 ^ j := Nat.lt_pow_self (by decide : 1 < 4)
      omega
    obtain ⟨E, hEcard, hEfree⟩ := cyclic_embed_no_wrap (by omega) hp hp2N (hB_sub j) (hB_no j)
    have hEb := hP₀ p hpP₀ hp E hEfree
    have hlog4 : 1 < Real.log 4 := by
      have he4 : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he4
    have h4j_pos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
    have hp_ge : (4 : ℝ) ^ j ≤ (p : ℝ) := by exact_mod_cast (show 4 ^ j ≤ p by omega)
    have hp_le : (p : ℝ) ≤ 4 * (4 : ℝ) ^ j := by exact_mod_cast (show p ≤ 4 * 4 ^ j by omega)
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hlogp_ge : (j : ℝ) ≤ Real.log (p : ℝ) := by
      have h1 : Real.log ((4 : ℝ) ^ j) ≤ Real.log (p : ℝ) := Real.log_le_log h4j_pos hp_ge
      rw [Real.log_pow] at h1
      nlinarith
    have hpow3_ge : (j : ℝ) ^ 3 ≤ Real.log (p : ℝ) ^ 3 :=
      pow_le_pow_left₀ hj_pos.le hlogp_ge 3
    have hEcard' : (E.card : ℝ) = ((B j).card : ℝ) := by exact_mod_cast hEcard
    rw [hEcard'] at hEb
    have hB_le : ((B j).card : ℝ) ≤ 4 * C * (4 : ℝ) ^ j / (j : ℝ) ^ 3 := by
      calc
        ((B j).card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 3 := hEb
        _ ≤ C * (4 * (4 : ℝ) ^ j) / (j : ℝ) ^ 3 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hp_le hC.le)
              (pow_pos hj_pos 3) hpow3_ge
        _ = 4 * C * (4 : ℝ) ^ j / (j : ℝ) ^ 3 := by ring
    have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
      have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      push_cast; linarith
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow2 : (j : ℝ) ^ (2 : ℝ) = (j : ℝ) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow2]
    calc
      ((j + 1 : ℕ) : ℝ) * ((B j).card : ℝ) / (4 : ℝ) ^ j
          ≤ (2 * (j : ℝ)) * (4 * C * (4 : ℝ) ^ j / (j : ℝ) ^ 3) / (4 : ℝ) ^ j := by
            apply div_le_div_of_nonneg_right _ h4j_pos.le
            exact mul_le_mul hj1_le hB_le (Nat.cast_nonneg _) (by positivity)
      _ = (8 * C) * ((j : ℝ) ^ 2)⁻¹ := by
            field_simp [hj_pos.ne', h4j_pos.ne']
            ring
  exact hdiv (summable_moment_of_slices hsupp B hB_sub hB_mem hsum)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1
