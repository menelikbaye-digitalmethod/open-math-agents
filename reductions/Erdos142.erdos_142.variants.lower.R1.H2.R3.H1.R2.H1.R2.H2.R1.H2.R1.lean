import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R1.H2
-- Credit: @drdedge

/-!
# Iterated U^{k-1} density increment reduction for k >= 6
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R1

open Real Finset

private lemma subprog_apk_free {k a d N' : ℕ} (hd : 0 < d) {A : Finset ℕ}
    (hfree : ¬ ∃ x y : ℕ, 0 < y ∧ ∀ i : ℕ, i < k → x + i * y ∈ A) :
    ¬ ∃ b e : ℕ, 0 < e ∧ ∀ i : ℕ, i < k →
      b + i * e ∈ (Finset.range N').filter (fun j => a + j * d ∈ A) := by
  rintro ⟨b, e, he, hmem⟩
  refine hfree ⟨a + b * d, e * d, Nat.mul_pos he hd, fun i hi => ?_⟩
  have hmem_i := (Finset.mem_filter.mp (hmem i hi)).2
  have heq : a + b * d + i * (e * d) = a + (b + i * e) * d := by ring
  rwa [heq]

private lemma zmod_card_filter_val {N p : ℕ} [NeZero p] (hp : N ≤ p) {A : Finset ℕ}
    (hA : A ⊆ Finset.range N) :
    (Finset.univ.filter (fun x : ZMod p => x.val ∈ A)).card = A.card := by
  refine Finset.card_nbij' (fun x : ZMod p => x.val) (fun n : ℕ => (n : ZMod p)) ?_ ?_ ?_ ?_
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [ZMod.val_natCast_of_lt ((Finset.mem_range.mp (hA hn)).trans_le hp)]
  · intro x _
    exact ZMod.natCast_zmod_val x
  · intro n hn
    exact ZMod.val_natCast_of_lt ((Finset.mem_range.mp (hA hn)).trans_le hp)

private lemma range_apk_free_to_zmod {k N p : ℕ} [NeZero p] (hk : 2 ≤ k) (hNp : 2 * N ≤ p)
    {A : Finset ℕ} (hA : A ⊆ Finset.range N)
    (hfree : ¬ ∃ x y : ℕ, 0 < y ∧ ∀ i : ℕ, i < k → x + i * y ∈ A) :
    ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
      a + (i : ZMod p) * d ∈ Finset.univ.filter (fun x : ZMod p => x.val ∈ A) := by
  rintro ⟨a, d, hd, hmem⟩
  let u : ℕ → ℕ := fun i => (a + (i : ZMod p) * d).val
  have huA : ∀ i < k, u i ∈ A := fun i hi => (Finset.mem_filter.mp (hmem i hi)).2
  have huN : ∀ i < k, u i < N := fun i hi => Finset.mem_range.mp (hA (huA i hi))
  have h01 : u 0 ≠ u 1 := by
    intro heq
    have hz : a + (0 : ZMod p) * d = a + (1 : ZMod p) * d :=
      ZMod.val_injective p (by simpa [u] using heq)
    have h1 : (0 : ZMod p) = d := by simpa using add_left_cancel hz
    exact hd h1.symm
  have hmid : ∀ i, i + 2 < k → u (i + 2) + u i = 2 * u (i + 1) := by
    intro i hi2
    have hzm : (a + ((i + 2 : ℕ) : ZMod p) * d) + (a + (i : ZMod p) * d) =
        (2 : ZMod p) * (a + ((i + 1 : ℕ) : ZMod p) * d) := by
      push_cast
      ring
    have hzc : ((u (i + 2) + u i : ℕ) : ZMod p) = ((2 * u (i + 1) : ℕ) : ZMod p) := by
      dsimp [u]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      simpa [Nat.cast_add] using hzm
    have hv := congrArg ZMod.val hzc
    have hltL : u (i + 2) + u i < p := by have := huN (i + 2) hi2; have := huN i (by omega); omega
    have hltR : 2 * u (i + 1) < p := by have := huN (i + 1) (by omega); omega
    rw [ZMod.val_natCast_of_lt hltL, ZMod.val_natCast_of_lt hltR] at hv
    exact hv
  rcases lt_or_gt_of_ne h01 with hlt | hgt
  · let δ := u 1 - u 0
    have hstep : ∀ i, (i < k → u i = u 0 + i * δ) ∧ (i + 1 < k → u (i + 1) = u 0 + (i + 1) * δ) := by
      intro i
      induction i with
      | zero =>
        refine ⟨fun _ => by simp, fun _ => by dsimp [δ]; omega⟩
      | succ i ih =>
        refine ⟨ih.2, fun hi2 => ?_⟩
        have h12 : i + 1 + 1 = i + 2 := by omega
        rw [h12] at hi2 ⊢
        have e0 := ih.1 (by omega)
        have e1 := ih.2 (by omega)
        have em := hmid i hi2
        have hm1 : (i + 1) * δ = i * δ + δ := Nat.succ_mul i δ
        have hm2 : (i + 2) * δ = (i + 1) * δ + δ := Nat.succ_mul (i + 1) δ
        omega
    refine hfree ⟨u 0, δ, by omega, fun i hi => ?_⟩
    rw [← (hstep i).1 hi]
    exact huA i hi
  · let δ := u 0 - u 1
    have hstep : ∀ i, (i < k → u i + i * δ = u 0) ∧ (i + 1 < k → u (i + 1) + (i + 1) * δ = u 0) := by
      intro i
      induction i with
      | zero =>
        refine ⟨fun _ => by simp, fun _ => by dsimp [δ]; omega⟩
      | succ i ih =>
        refine ⟨ih.2, fun hi2 => ?_⟩
        have h12 : i + 1 + 1 = i + 2 := by omega
        rw [h12] at hi2 ⊢
        have e0 := ih.1 (by omega)
        have e1 := ih.2 (by omega)
        have em := hmid i hi2
        have hm1 : (i + 1) * δ = i * δ + δ := Nat.succ_mul i δ
        have hm2 : (i + 2) * δ = (i + 1) * δ + δ := Nat.succ_mul (i + 1) δ
        omega
    refine hfree ⟨u (k - 1), δ, by omega, fun j hj => ?_⟩
    have elast := (hstep (k - 1)).1 (by omega)
    have erev := (hstep (k - 1 - j)).1 (by omega)
    have hsplit : j * δ + (k - 1 - j) * δ = (k - 1) * δ := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega : j ≤ k - 1)]
    have heq : u (k - 1) + j * δ = u (k - 1 - j) := by omega
    rw [heq]
    exact huA (k - 1 - j) (by omega)

private lemma exp_half_le_one_add {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    Real.exp (δ / 2) ≤ 1 + δ := by
  have hexp_pos : 0 < Real.exp (δ / 2) := Real.exp_pos _
  have hneg : 1 - δ / 2 ≤ Real.exp (- (δ / 2)) := by
    linarith [Real.add_one_le_exp (- (δ / 2))]
  have hprod : 1 ≤ (1 + δ) * (1 - δ / 2) := by nlinarith
  have hle : 1 ≤ (1 + δ) * Real.exp (- (δ / 2)) := by
    calc (1 : ℝ) ≤ (1 + δ) * (1 - δ / 2) := hprod
      _ ≤ (1 + δ) * Real.exp (- (δ / 2)) := mul_le_mul_of_nonneg_left hneg (by linarith)
  have hcancel : Real.exp (δ / 2) * Real.exp (- (δ / 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  calc Real.exp (δ / 2) = Real.exp (δ / 2) * 1 := (mul_one _).symm
    _ ≤ Real.exp (δ / 2) * ((1 + δ) * Real.exp (- (δ / 2))) :=
        mul_le_mul_of_nonneg_left hle hexp_pos.le
    _ = (1 + δ) * (Real.exp (δ / 2) * Real.exp (- (δ / 2))) := by ring
    _ = 1 + δ := by rw [hcancel, mul_one]

private lemma density_floor_of_log_budget_k {k N p : ℕ} {A : Finset ℕ} {C₁ : ℝ} {B : ℕ}
    (hk : 6 ≤ k) (hCK : (2 * (k : ℝ) ^ 2 + (k : ℝ)) ≤ C₁) (hB : 1 ≤ B)
    (hAN : A.card ≤ N) (hApos : 0 < A.card) (hpkN : k * N < p) (hp2kN : p ≤ 2 * k * N)
    (hbud : C₁ * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ)) :
    2 ≤ ((A.card : ℝ) / (p : ℝ)) ^ (k - 1) * (p : ℝ) := by
  have hAposR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hApos
  have hNpos : 0 < N := lt_of_lt_of_le hApos hAN
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hratio1 : 1 ≤ (N : ℝ) / (A.card : ℝ) := (one_le_div hAposR).mpr (by exact_mod_cast hAN)
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) / (A.card : ℝ)) := Real.log_nonneg hratio1
  have hbase1 : 1 ≤ 2 + Real.log ((N : ℝ) / (A.card : ℝ)) := by linarith
  have hpow1 : 2 + Real.log ((N : ℝ) / (A.card : ℝ)) ≤ (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B :=
    le_self_pow₀ hbase1 (by omega)
  have hlin : 2 * (k : ℝ) ^ 2 + ((k - 1 : ℕ) : ℝ) * Real.log ((N : ℝ) / (A.card : ℝ)) ≤ Real.log (N : ℝ) := by
    have hksub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.sub_le k 1
    have hmul_log : ((k - 1 : ℕ) : ℝ) * Real.log ((N : ℝ) / (A.card : ℝ)) ≤
        (k : ℝ) * Real.log ((N : ℝ) / (A.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hksub hlog_nn
    have hmul1 : (2 * (k : ℝ) ^ 2 + (k : ℝ)) * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ≤
        C₁ * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B :=
      mul_le_mul hCK hpow1 (by linarith) (by linarith [show 0 ≤ 2 * (k : ℝ) ^ 2 + (k : ℝ) by positivity])
    have hmul2 : 2 * (k : ℝ) ^ 2 + (k : ℝ) * Real.log ((N : ℝ) / (A.card : ℝ)) ≤
        (2 * (k : ℝ) ^ 2 + (k : ℝ)) * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) := by
      nlinarith
    linarith
  have hexp_2k : 2 * (k : ℝ) ≤ Real.exp (2 * (k : ℝ)) := by
    linarith [Real.add_one_lt_exp (mul_ne_zero two_ne_zero hkposR.ne')]
  have hexp_const : 2 * (2 * (k : ℝ)) ^ (k - 1) ≤ Real.exp (2 * (k : ℝ) ^ 2) := by
    have h1 : 2 * (2 * (k : ℝ)) ^ (k - 1) ≤ (2 * (k : ℝ)) * (2 * (k : ℝ)) ^ (k - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (2 * (k : ℝ)) * (2 * (k : ℝ)) ^ (k - 1) = (2 * (k : ℝ)) ^ k := by
      rw [← pow_succ', show (k - 1) + 1 = k by omega]
    have h3 : (2 * (k : ℝ)) ^ k ≤ (Real.exp (2 * (k : ℝ))) ^ k :=
      pow_le_pow_left₀ (by positivity) hexp_2k k
    have h4 : (Real.exp (2 * (k : ℝ))) ^ k = Real.exp (2 * (k : ℝ) ^ 2) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    linarith [h1, h2, h3, h4]
  have hlog_pow : Real.log (((N : ℝ) / (A.card : ℝ)) ^ (k - 1)) =
      ((k - 1 : ℕ) : ℝ) * Real.log ((N : ℝ) / (A.card : ℝ)) :=
    Real.log_pow _ _
  have hpow_exp : Real.exp (2 * (k : ℝ) ^ 2) * ((N : ℝ) / (A.card : ℝ)) ^ (k - 1) ≤ (N : ℝ) := by
    have hpos : 0 < Real.exp (2 * (k : ℝ) ^ 2) * ((N : ℝ) / (A.card : ℝ)) ^ (k - 1) := by positivity
    have hl : Real.log (Real.exp (2 * (k : ℝ) ^ 2) * ((N : ℝ) / (A.card : ℝ)) ^ (k - 1)) ≤
        Real.log (N : ℝ) := by
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, hlog_pow]
      exact hlin
    exact (Real.log_le_log_iff hpos hNposR).mp hl
  have hN_bound : 2 * (2 * (k : ℝ)) ^ (k - 1) * ((N : ℝ) / (A.card : ℝ)) ^ (k - 1) ≤ (N : ℝ) :=
    (mul_le_mul_of_nonneg_right hexp_const (by positivity)).trans hpow_exp
  have hpkNR : (k : ℝ) * (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show k * N ≤ p by omega)
  have hp2kNR : (p : ℝ) ≤ 2 * (k : ℝ) * (N : ℝ) := by exact_mod_cast hp2kN
  have hlow : ((A.card : ℝ) / (2 * (k : ℝ) * (N : ℝ))) ^ (k - 1) * ((k : ℝ) * (N : ℝ)) ≤
      ((A.card : ℝ) / (p : ℝ)) ^ (k - 1) * (p : ℝ) := by
    have h1 : (A.card : ℝ) / (2 * (k : ℝ) * (N : ℝ)) ≤ (A.card : ℝ) / (p : ℝ) :=
      div_le_div_of_nonneg_left hAposR.le hpposR hp2kNR
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) hpkNR (by positivity) (by positivity)
  have hinv : (2 : ℝ) ≤ ((A.card : ℝ) / (2 * (k : ℝ) * (N : ℝ))) ^ (k - 1) * ((k : ℝ) * (N : ℝ)) := by
    have h2kpos : 0 < (2 * (k : ℝ)) ^ (k - 1) := by positivity
    have hNk : (N : ℝ) ≤ (k : ℝ) * (N : ℝ) := by nlinarith
    have hstep1 : 2 * (2 * (k : ℝ)) ^ (k - 1) * (N : ℝ) ^ (k - 1) ≤
        (k : ℝ) * (N : ℝ) * (A.card : ℝ) ^ (k - 1) := by
      have hmul := mul_le_mul_of_nonneg_right hN_bound (pow_nonneg hAposR.le (k - 1))
      rw [mul_assoc, div_pow] at hmul
      have hdiv : ((N : ℝ) ^ (k - 1) / (A.card : ℝ) ^ (k - 1)) * (A.card : ℝ) ^ (k - 1) =
          (N : ℝ) ^ (k - 1) := by field_simp
      rw [hdiv] at hmul
      calc 2 * (2 * (k : ℝ)) ^ (k - 1) * (N : ℝ) ^ (k - 1)
          = 2 * (2 * (k : ℝ)) ^ (k - 1) * (N : ℝ) ^ (k - 1) := rfl
        _ ≤ (N : ℝ) * (A.card : ℝ) ^ (k - 1) := by linarith
        _ ≤ ((k : ℝ) * (N : ℝ)) * (A.card : ℝ) ^ (k - 1) :=
            mul_le_mul_of_nonneg_right hNk (by positivity)
    have hrw : ((A.card : ℝ) / (2 * (k : ℝ) * (N : ℝ))) ^ (k - 1) * ((k : ℝ) * (N : ℝ)) =
        ((k : ℝ) * (N : ℝ) * (A.card : ℝ) ^ (k - 1)) /
          ((2 * (k : ℝ)) ^ (k - 1) * (N : ℝ) ^ (k - 1)) := by
      rw [div_pow, mul_pow]
      ring
    rw [hrw, le_div_iff₀ (by positivity)]
    linarith
  linarith

private lemma iter_density_step_k {k : ℕ} {C c : ℝ} {B q : ℕ}
    (_hk : 2 ≤ k) (hC1 : 1 ≤ C) (hc : 0 < c) (_hc1 : c ≤ 1) (_hB : 1 ≤ B)
    (hCK : C ≤ max C (2 * (k : ℝ) ^ 2 + (k : ℝ)))
    (step : ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.range N → 0 < A.card →
      max C (2 * (k : ℝ) ^ 2 + (k : ℝ)) * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ))
    (L u : ℝ) (_hL2 : 2 ≤ L) (_hu : 0 ≤ u) (_hL : 2 + u ≤ L)
    (j N₀ : ℕ) (A₀ : Finset ℕ) (hA₀sub : A₀ ⊆ Finset.range N₀) (hA₀pos : 0 < A₀.card)
    (hA₀free : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A₀)
    (hα₀ : (N₀ : ℝ) / (A₀.card : ℝ) ≤ Real.exp u)
    (hbudget : ((j : ℝ) * max C (2 * (k : ℝ) ^ 2 + (k : ℝ)) * L ^ B) ≤ Real.log (N₀ : ℝ)) :
    ∃ (Nj : ℕ) (Aj : Finset ℕ), Aj ⊆ Finset.range Nj ∧ 0 < Aj.card ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ Aj) ∧
      Real.log (N₀ : ℝ) - (j : ℝ) * C * L ^ B ≤ Real.log (Nj : ℝ) ∧
      ((A₀.card : ℝ) / (N₀ : ℝ)) * (1 + c / L ^ q) ^ j ≤ (Aj.card : ℝ) / (Nj : ℝ) := by
  induction j with
  | zero =>
    refine ⟨N₀, A₀, hA₀sub, hA₀pos, hA₀free, by simp, by simp⟩
  | succ j ih =>
    let C₁ : ℝ := max C (2 * (k : ℝ) ^ 2 + (k : ℝ))
    have hC₁pos : 0 < C₁ := by dsimp [C₁]; positivity
    have hLpos : 0 < L := by linarith
    have hjbud : ((j : ℝ) * C₁ * L ^ B) ≤ Real.log (N₀ : ℝ) := by
      have h1 : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
      have h2 : (j : ℝ) * C₁ * L ^ B ≤ ((j + 1 : ℕ) : ℝ) * C₁ * L ^ B := by gcongr
      exact h2.trans hbudget
    obtain ⟨Nj, Aj, hAjsub, hAjpos, hAjfree, hjlog, hjalpha⟩ := ih hjbud
    have hAjleNj : Aj.card ≤ Nj := (Finset.card_le_card hAjsub).trans (by simp)
    have hNjpos : 0 < Nj := lt_of_lt_of_le hAjpos hAjleNj
    have hNjposR : (0 : ℝ) < (Nj : ℝ) := by exact_mod_cast hNjpos
    have hAjposR : (0 : ℝ) < (Aj.card : ℝ) := by exact_mod_cast hAjpos
    have hA₀leN₀ : A₀.card ≤ N₀ := (Finset.card_le_card hA₀sub).trans (by simp)
    have hN₀pos : 0 < N₀ := lt_of_lt_of_le hA₀pos hA₀leN₀
    have hN₀posR : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀pos
    have hA₀posR : (0 : ℝ) < (A₀.card : ℝ) := by exact_mod_cast hA₀pos
    have hfac1 : 1 ≤ (1 + c / L ^ q) ^ j :=
      one_le_pow₀ (by linarith [show 0 ≤ c / L ^ q by positivity])
    have halp_ge : (A₀.card : ℝ) / (N₀ : ℝ) ≤ (Aj.card : ℝ) / (Nj : ℝ) := by
      calc (A₀.card : ℝ) / (N₀ : ℝ) = ((A₀.card : ℝ) / (N₀ : ℝ)) * 1 := (mul_one _).symm
        _ ≤ ((A₀.card : ℝ) / (N₀ : ℝ)) * (1 + c / L ^ q) ^ j :=
            mul_le_mul_of_nonneg_left hfac1 (by positivity)
        _ ≤ (Aj.card : ℝ) / (Nj : ℝ) := hjalpha
    have hinv_le : (Nj : ℝ) / (Aj.card : ℝ) ≤ Real.exp u := by
      have h1 : (Nj : ℝ) / (Aj.card : ℝ) ≤ (N₀ : ℝ) / (A₀.card : ℝ) := by
        rw [div_le_div_iff₀ hAjposR hA₀posR]
        have h2 := (div_le_div_iff₀ hN₀posR hNjposR).mp halp_ge
        linarith
      exact h1.trans hα₀
    have hlog_inv : 2 + Real.log ((Nj : ℝ) / (Aj.card : ℝ)) ≤ L := by
      have h1 : Real.log ((Nj : ℝ) / (Aj.card : ℝ)) ≤ u := by
        rw [← Real.log_exp u]
        exact Real.log_le_log (by positivity) hinv_le
      linarith
    have hlog_inv_nn : 0 ≤ 2 + Real.log ((Nj : ℝ) / (Aj.card : ℝ)) := by
      have h1 : 1 ≤ (Nj : ℝ) / (Aj.card : ℝ) := (one_le_div hAjposR).mpr (by exact_mod_cast hAjleNj)
      linarith [Real.log_nonneg h1]
    have hLjpow : (2 + Real.log ((Nj : ℝ) / (Aj.card : ℝ))) ^ B ≤ L ^ B :=
      pow_le_pow_left₀ hlog_inv_nn hlog_inv B
    have hj_step_bud : C₁ * (2 + Real.log ((Nj : ℝ) / (Aj.card : ℝ))) ^ B ≤ Real.log (Nj : ℝ) := by
      have h1 : C₁ * (2 + Real.log ((Nj : ℝ) / (Aj.card : ℝ))) ^ B ≤ C₁ * L ^ B :=
        mul_le_mul_of_nonneg_left hLjpow hC₁pos.le
      have h2 : ((j : ℝ) + 1) * C₁ * L ^ B ≤ Real.log (N₀ : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hbudget
      have h3 : (j : ℝ) * C * L ^ B + C₁ * L ^ B ≤ (j : ℝ) * C₁ * L ^ B + C₁ * L ^ B := by
        have hmul : (j : ℝ) * C * L ^ B ≤ (j : ℝ) * C₁ * L ^ B := by gcongr
        linarith
      have h4 : C₁ * L ^ B ≤ Real.log (N₀ : ℝ) - (j : ℝ) * C * L ^ B := by linarith
      exact h1.trans (h4.trans hjlog)
    obtain ⟨a, d, N', hd, hN'pos, hfit, hlog', halp'⟩ :=
      step Nj Aj hAjsub hAjpos hj_step_bud hAjfree
    let A' := (Finset.range N').filter (fun i => a + i * d ∈ Aj)
    have hA'sub : A' ⊆ Finset.range N' := Finset.filter_subset _ _
    have hA'free : ¬ ∃ b e : ℕ, 0 < e ∧ ∀ i : ℕ, i < k → b + i * e ∈ A' :=
      subprog_apk_free (N' := N') hd hAjfree
    have hA'pos : 0 < A'.card := by
      by_contra h0
      have hz : A'.card = 0 := by omega
      have hposL : 0 < (1 + c / (2 + Real.log ((Nj : ℝ) / (Aj.card : ℝ))) ^ q) *
          ((Aj.card : ℝ) / (Nj : ℝ)) := by positivity
      have hzr : ((A'.card : ℝ) / (N' : ℝ)) = 0 := by simp [hz]
      change (1 + c / (2 + Real.log ((Nj : ℝ) / (Aj.card : ℝ))) ^ q) *
          ((Aj.card : ℝ) / (Nj : ℝ)) ≤ (A'.card : ℝ) / (N' : ℝ) at halp'
      linarith
    have hpow_q : (2 + Real.log ((Nj : ℝ) / (Aj.card : ℝ))) ^ q ≤ L ^ q :=
      pow_le_pow_left₀ hlog_inv_nn hlog_inv q
    have hinc_q : 1 + c / L ^ q ≤ 1 + c / (2 + Real.log ((Nj : ℝ) / (Aj.card : ℝ))) ^ q := by
      have hpos_q : 0 < (2 + Real.log ((Nj : ℝ) / (Aj.card : ℝ))) ^ q := by
        have h2 : 1 ≤ 2 + Real.log ((Nj : ℝ) / (Aj.card : ℝ)) := by
          have h1 : 1 ≤ (Nj : ℝ) / (Aj.card : ℝ) :=
            (one_le_div hAjposR).mpr (by exact_mod_cast hAjleNj)
          linarith [Real.log_nonneg h1]
        positivity
      have hdiv : c / L ^ q ≤ c / (2 + Real.log ((Nj : ℝ) / (Aj.card : ℝ))) ^ q :=
        div_le_div_of_nonneg_left hc.le hpos_q hpow_q
      linarith
    refine ⟨N', A', hA'sub, hA'pos, hA'free, ?_, ?_⟩
    · have hmulC : C * (2 + Real.log ((Nj : ℝ) / (Aj.card : ℝ))) ^ B ≤ C * L ^ B :=
        mul_le_mul_of_nonneg_left hLjpow (by linarith)
      have hsum : Real.log (N₀ : ℝ) - ((j + 1 : ℕ) : ℝ) * C * L ^ B =
          (Real.log (N₀ : ℝ) - (j : ℝ) * C * L ^ B) - C * L ^ B := by
        push_cast
        ring
      linarith
    · calc ((A₀.card : ℝ) / (N₀ : ℝ)) * (1 + c / L ^ q) ^ (j + 1)
          = ((A₀.card : ℝ) / (N₀ : ℝ)) * (1 + c / L ^ q) ^ j * (1 + c / L ^ q) := by ring
        _ ≤ ((Aj.card : ℝ) / (Nj : ℝ)) * (1 + c / L ^ q) :=
            mul_le_mul_of_nonneg_right hjalpha (by positivity)
        _ ≤ ((Aj.card : ℝ) / (Nj : ℝ)) *
              (1 + c / (2 + Real.log ((Nj : ℝ) / (Aj.card : ℝ))) ^ q) :=
            mul_le_mul_of_nonneg_left hinc_q (by positivity)
        _ = (1 + c / (2 + Real.log ((Nj : ℝ) / (Aj.card : ℝ))) ^ q) *
              ((Aj.card : ℝ) / (Nj : ℝ)) := by ring
        _ ≤ (A'.card : ℝ) / (N' : ℝ) := halp'

def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ (p : ℕ) [NeZero p], p.Prime → k ≤ p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    2 ≤ ((E.card : ℝ) / (p : ℝ)) ^ (k - 1) * (p : ℝ) →
    (p : ℝ) ^ k * (((E.card : ℝ) / (p : ℝ)) ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
      ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p, ∏ ω : Fin (k - 1) → Bool,
        ((if (x + ∑ j : Fin (k - 1), if ω j then h j else 0) ∈ E then (1 : ℝ) else 0) -
          (E.card : ℝ) / (p : ℝ))

def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
    ∀ (N p : ℕ) [NeZero p] (A : Finset ℕ), A ⊆ Finset.range N → 0 < A.card →
      p.Prime → k * N < p → p ≤ 2 * k * N →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (p : ℝ) ^ k * (((A.card : ℝ) / (p : ℝ)) ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
        ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p, ∏ ω : Fin (k - 1) → Bool,
          ((if (x + ∑ j : Fin (k - 1), if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
            (A.card : ℝ) / (p : ℝ)) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1.H2 := by
  intro hgvn h2 k hk
  obtain ⟨C, c, B, q, hC1, hc, hc1, hB, hinc⟩ := h2 k hk
  let C₁ : ℝ := max C (2 * (k : ℝ) ^ 2 + (k : ℝ))
  have hCK : 2 * (k : ℝ) ^ 2 + (k : ℝ) ≤ C₁ := le_max_right _ _
  have hCC₁ : C ≤ C₁ := le_max_left _ _
  have hC₁1 : 1 ≤ C₁ := hC1.trans hCC₁
  have hstep : ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.range N → 0 < A.card →
      C₁ * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ) := by
    intro N A hAsub hApos hbud hfree
    have hAleN : A.card ≤ N := (Finset.card_le_card hAsub).trans (by simp)
    have hNpos : 0 < N := lt_of_lt_of_le hApos hAleN
    obtain ⟨p, hp, hpkN, hp2kN⟩ := Nat.exists_prime_lt_and_le_two_mul (k * N) (Nat.mul_ne_zero (by omega) hNpos.ne')
    have hp2kN' : p ≤ 2 * k * N := by rw [mul_assoc]; exact hp2kN
    have hkp : k ≤ p := by nlinarith
    have : NeZero p := ⟨hp.ne_zero⟩
    let E : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p => x.val ∈ A)
    have hEcard : E.card = A.card := zmod_card_filter_val (by nlinarith) hAsub
    have h2Np : 2 * N ≤ p := (Nat.mul_le_mul_right N (by omega : 2 ≤ k)).trans hpkN.le
    have hEfree := range_apk_free_to_zmod (by omega) h2Np hAsub hfree
    have hfloor : 2 ≤ ((E.card : ℝ) / (p : ℝ)) ^ (k - 1) * (p : ℝ) := by
      rw [hEcard]
      exact density_floor_of_log_budget_k hk hCK hB hAleN hApos hpkN hp2kN' hbud
    have hgow := hgvn k hk p hp hkp E hEfree hfloor
    rw [hEcard] at hgow
    have hgowA : (p : ℝ) ^ k * (((A.card : ℝ) / (p : ℝ)) ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
        ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p, ∏ ω : Fin (k - 1) → Bool,
          ((if (x + ∑ j : Fin (k - 1), if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
            (A.card : ℝ) / (p : ℝ)) := by
      simpa only [E, Finset.mem_filter, Finset.mem_univ, true_and] using hgow
    have hbudC : C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) := by
      have h1 : C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤
          C₁ * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B := by
        have hnn : 0 ≤ 2 + Real.log ((N : ℝ) / (A.card : ℝ)) := by
          have hr1 : 1 ≤ (N : ℝ) / (A.card : ℝ) :=
            (one_le_div (by exact_mod_cast hApos)).mpr (by exact_mod_cast hAleN)
          linarith [Real.log_nonneg hr1]
        gcongr
      exact h1.trans hbud
    exact hinc N p A hAsub hApos hp hpkN hp2kN' hbudC hgowA
  let D : ℕ := B + q + 1
  have hDpos : 0 < D := by dsimp [D]; omega
  let ε : ℝ := (D : ℝ)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  let c₀ : ℝ := c / (6 * C₁)
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let N₀ : ℕ := Nat.ceil (Real.exp ((2 / c₀) ^ D)) + 2
  refine ⟨N₀, c₀, ε, hc₀, hε, ?_⟩
  intro N hNN₀ A hAsub hAfree
  by_cases hA0 : A.card = 0
  · simp [hA0]
  have hApos : 0 < A.card := Nat.pos_of_ne_zero hA0
  have hAleN : A.card ≤ N := (Finset.card_le_card hAsub).trans (by simp)
  have hNpos : 0 < N := lt_of_lt_of_le hApos hAleN
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hAposR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hApos
  by_contra! hgt
  let u : ℝ := c₀ * Real.log (N : ℝ) ^ ε
  have hNge2 : Real.exp ((2 / c₀) ^ D) ≤ (N : ℝ) := by
    have hc1' : Real.exp ((2 / c₀) ^ D) ≤ (Nat.ceil (Real.exp ((2 / c₀) ^ D)) : ℝ) :=
      Nat.le_ceil _
    have hc2' : (Nat.ceil (Real.exp ((2 / c₀) ^ D)) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show Nat.ceil (Real.exp ((2 / c₀) ^ D)) ≤ N by dsimp [N₀] at hNN₀; omega)
    exact hc1'.trans hc2'
  have hlogN_bd : (2 / c₀) ^ D ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp ((2 / c₀) ^ D)]
    exact Real.log_le_log (Real.exp_pos _) hNge2
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by
    have : 0 ≤ (2 / c₀) ^ D := by positivity
    linarith
  have hu2 : 2 ≤ u := by
    have hpow_le : (2 / c₀) ≤ Real.log (N : ℝ) ^ ε := by
      have h1 : ((2 / c₀) ^ D) ^ ε ≤ Real.log (N : ℝ) ^ ε :=
        Real.rpow_le_rpow (by positivity) hlogN_bd hε.le
      have h2 : ((2 / c₀) ^ D) ^ ε = 2 / c₀ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hDpos.ne'
        rw [show (D : ℝ) * ε = 1 by dsimp [ε]; field_simp, Real.rpow_one]
      linarith
    calc (2 : ℝ) = c₀ * (2 / c₀) := by field_simp
      _ ≤ c₀ * Real.log (N : ℝ) ^ ε := mul_le_mul_of_nonneg_left hpow_le hc₀.le
  have hα₀ : (N : ℝ) / (A.card : ℝ) ≤ Real.exp u := by
    have hdiv : (N : ℝ) / (A.card : ℝ) < Real.exp u := by
      rw [div_lt_iff₀ hAposR]
      linarith
    exact hdiv.le
  let L : ℝ := 2 + u
  have hL2 : 2 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hL_le_2u : L ≤ 2 * u := by dsimp [L]; linarith
  let δ : ℝ := c / L ^ q
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ L ^ q := one_le_pow₀ (by linarith)
    linarith
  let m : ℕ := Nat.floor (2 * u / δ) + 1
  have hm_gt : 2 * u / δ < (m : ℝ) := by
    dsimp [m]
    push_cast
    exact Nat.lt_floor_add_one _
  have hm_le : (m : ℝ) ≤ 2 * u / δ + 1 := by
    have hf : (Nat.floor (2 * u / δ) : ℝ) ≤ 2 * u / δ := Nat.floor_le (by positivity)
    dsimp [m]
    push_cast
    linarith
  have hm_le_pow : (m : ℝ) ≤ (3 / c) * L ^ (q + 1) := by
    have huL : u ≤ L := by dsimp [L]; linarith
    have hLq1 : 1 ≤ L ^ (q + 1) := one_le_pow₀ (by linarith)
    calc (m : ℝ) ≤ 2 * (u * L ^ q) / c + 1 := by
          have : 2 * u / δ = 2 * (u * L ^ q) / c := by dsimp [δ]; field_simp
          linarith
      _ ≤ 2 * (L * L ^ q) / c + 1 := by gcongr
      _ = 2 / c * L ^ (q + 1) + 1 := by rw [pow_succ']; ring
      _ ≤ 2 / c * L ^ (q + 1) + 1 / c * L ^ (q + 1) := by
          gcongr
          calc (1 : ℝ) ≤ 1 / c := (one_le_div hc).mpr hc1
            _ = 1 / c * 1 := (mul_one _).symm
            _ ≤ 1 / c * L ^ (q + 1) := mul_le_mul_of_nonneg_left hLq1 (by positivity)
      _ = (3 / c) * L ^ (q + 1) := by ring
  have hmbud : (m : ℝ) * C₁ * L ^ B ≤ Real.log (N : ℝ) := by
    have hL2u : L ≤ (c / (3 * C₁)) * Real.log (N : ℝ) ^ ε := by
      have h1 : 2 * u = (c / (3 * C₁)) * Real.log (N : ℝ) ^ ε := by
        dsimp [u, c₀]
        ring
      linarith
    have hc3C : c / (3 * C₁) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hcpow : (c / (3 * C₁)) ^ D ≤ c / (3 * C₁) := by
      rw [show D = (D - 1) + 1 by omega, pow_succ]
      have hle1 : (c / (3 * C₁)) ^ (D - 1) ≤ 1 := pow_le_one₀ (by positivity) hc3C
      calc (c / (3 * C₁)) ^ (D - 1) * (c / (3 * C₁))
          ≤ 1 * (c / (3 * C₁)) := mul_le_mul_of_nonneg_right hle1 (by positivity)
        _ = c / (3 * C₁) := one_mul _
    have hrpowD : (Real.log (N : ℝ) ^ ε) ^ D = Real.log (N : ℝ) := by
      dsimp [ε]
      exact Real.rpow_inv_natCast_pow hlogN_nn hDpos.ne'
    calc (m : ℝ) * C₁ * L ^ B
        ≤ ((3 / c) * L ^ (q + 1)) * C₁ * L ^ B := by gcongr
      _ = (3 * C₁ / c) * L ^ D := by
          dsimp [D]
          rw [show B + q + 1 = q + 1 + B by omega, pow_add]
          ring
      _ ≤ (3 * C₁ / c) * ((c / (3 * C₁)) * Real.log (N : ℝ) ^ ε) ^ D := by gcongr
      _ = (3 * C₁ / c) * (c / (3 * C₁)) ^ D * Real.log (N : ℝ) := by
          rw [mul_pow, hrpowD]
          ring
      _ ≤ (3 * C₁ / c) * (c / (3 * C₁)) * Real.log (N : ℝ) := by gcongr
      _ = Real.log (N : ℝ) := by field_simp
  obtain ⟨Nm, Am, hAmsub, hAmpos, _, _, hmalpha⟩ :=
    iter_density_step_k (by omega) hC1 hc hc1 hB hCC₁ hstep L u hL2 (by linarith) le_rfl
      m N A hAsub hApos hAfree hα₀ hmbud
  have hAmle : (Am.card : ℝ) / (Nm : ℝ) ≤ 1 := by
    have hcard : Am.card ≤ Nm := (Finset.card_le_card hAmsub).trans (by simp)
    have hNmpos : 0 < Nm := lt_of_lt_of_le hAmpos hcard
    rw [div_le_one (by exact_mod_cast hNmpos)]
    exact_mod_cast hcard
  have hexp_m : Real.exp (m * (δ / 2)) ≤ (1 + δ) ^ m := by
    calc Real.exp (m * (δ / 2)) = (Real.exp (δ / 2)) ^ m := by rw [Real.exp_nat_mul]
      _ ≤ (1 + δ) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le (exp_half_le_one_add hδpos.le hδ1) m
  have hmud : u < (m : ℝ) * (δ / 2) := by
    have h1 := mul_lt_mul_of_pos_right hm_gt hδpos
    rw [div_mul_cancel₀ _ hδpos.ne'] at h1
    linarith
  have hm_alpha_gt : 1 < ((A.card : ℝ) / (N : ℝ)) * (1 + δ) ^ m := by
    have h1 : Real.exp u < Real.exp ((m : ℝ) * (δ / 2)) := Real.exp_lt_exp.mpr hmud
    have h2 : (N : ℝ) / (A.card : ℝ) < (1 + δ) ^ m := hα₀.trans_lt (h1.trans_le hexp_m)
    have hmul := mul_lt_mul_of_pos_left h2 (by positivity : 0 < (A.card : ℝ) / (N : ℝ))
    have hcancel : ((A.card : ℝ) / (N : ℝ)) * ((N : ℝ) / (A.card : ℝ)) = 1 := by field_simp
    linarith [hcancel]
  have hmalpha' : ((A.card : ℝ) / (N : ℝ)) * (1 + δ) ^ m ≤ (Am.card : ℝ) / (Nm : ℝ) := hmalpha
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R1
