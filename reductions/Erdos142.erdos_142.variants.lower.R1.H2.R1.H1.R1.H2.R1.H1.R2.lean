import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R1.H1.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @Narden91

/-!
# Cyclic Gowers U^{k-1} reduction of the exponential-threshold density increment (k >= 5)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1.H1` (the exponential
threshold density increment at density `exp(-(j+1))` for `k ≥ 5`) to:
- `H1`: the Gowers `U^{k-1}` local polynomial-phase inverse theorem on `ZMod P` (`k ≥ 5`), and
- `H2`: super-polylogarithmic `k`-AP existence in `ZMod P` from degree-`(k - 2)` local
  polynomial-phase correlation (`k ≥ 5`).

Inside `main`, we prove unconditionally:
1. Bertrand prime cyclic embedding (`2 * N < P ≤ 4 * N`) preserving `k`-AP-freeness for all
   `k ≥ 5` (`no_wrap_k_ap`).
2. Full arbitrary-order Generalized von Neumann inequality over `ZMod P` (`gvn_unnorm`) and
   exact `k`-AP product telescoping (`box_lower_of_ap_free`).
3. Double-logarithmic budget inversion with `β = 1 / A` and `C = (4 / c)^β`, lifting any dense
   `k`-AP-free set at exponential level `j + 1` into `ZMod P` to trigger `H1` and contradict `H2`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2

open Finset BigOperators Filter Real

/-- Gowers U^{k-1} local polynomial-phase inverse theorem over ZMod P for k >= 5. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (P : ℕ) [Fact P.Prime], k ≤ P → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
      ∀ f : ZMod P → ℝ, (∀ x, |f x| ≤ 1) →
        (P : ℝ) ^ k * δ ^ (2 ^ (k - 1)) ≤
          ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
            ∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j) →
        ∃ (M : ℕ) (a q : ZMod P) (φ : Polynomial ℝ),
          1 ≤ M ∧ M ≤ P ∧ q ≠ 0 ∧ φ.natDegree ≤ k - 2 ∧
          (P : ℝ) ^ (δ ^ C₁) / 2 ≤ (M : ℝ) ∧
          δ ^ C₂ * (M : ℝ) ≤
            ‖∑ n ∈ Finset.range M, ((f (a + (n : ZMod P) * q) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((φ.eval (n : ℝ) : ℝ) : ℂ))‖

/-- Super-polylogarithmic k-AP existence in ZMod P from local polynomial-phase correlation (k >= 5). -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ →
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ P : ℕ in Filter.atTop, ∀ [Fact P.Prime],
      ∀ S : Finset (ZMod P),
        let α : ℝ := (S.card : ℝ) / (P : ℝ)
        let δ : ℝ := α ^ k / (2 * ((k - 1 : ℕ) : ℝ))
        let f : ZMod P → ℝ := fun x ↦ (if x ∈ S then (1 : ℝ) else 0) - α
        (P : ℝ) * Real.exp (-c * Real.log (Real.log (P : ℝ)) ^ A) < (S.card : ℝ) →
        (∃ (M : ℕ) (a q : ZMod P) (φ : Polynomial ℝ),
          1 ≤ M ∧ M ≤ P ∧ q ≠ 0 ∧ φ.natDegree ≤ k - 2 ∧
          (P : ℝ) ^ (δ ^ C₁) / 2 ≤ (M : ℝ) ∧
          δ ^ C₂ * (M : ℝ) ≤
            ‖∑ n ∈ Finset.range M, ((f (a + (n : ZMod P) * q) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((φ.eval (n : ℝ) : ℝ) : ℂ))‖) →
        ∃ x d : ZMod P, d ≠ 0 ∧ ∀ i < k, x + (i : ZMod P) * d ∈ S

lemma lift_midpoint_nat {P N a b c : ℕ} (hP : 2 * N < P)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N)
    (h : (a : ZMod P) + (c : ZMod P) = (b : ZMod P) + (b : ZMod P)) : a + c = b + b := by
  have h' : ((a + c : ℕ) : ZMod P) = ((b + b : ℕ) : ZMod P) := by
    simpa only [Nat.cast_add] using h
  have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h'
  rwa [Nat.mod_eq_of_lt (by omega : a + c < P), Nat.mod_eq_of_lt (by omega : b + b < P)] at hm

lemma no_wrap_k_ap {P N k : ℕ} [NeZero P] (hk : 2 ≤ k) (hP : 2 * N < P)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∀ x d : ZMod P, d ≠ 0 →
      ¬ (∀ i < k, x + (i : ZMod P) * d ∈ S.image (fun n : ℕ ↦ (n : ZMod P))) := by
  intro x d hd hAP
  have hex : ∀ i : Fin k, ∃ a ∈ S, (a : ZMod P) = x + (i.val : ZMod P) * d := fun i ↦
    Finset.mem_image.mp (hAP i.val i.isLt)
  choose g hgS hgEq using hex
  have hgN : ∀ i : Fin k, g i ≤ N := fun i ↦ (Finset.mem_Icc.mp (hS (hgS i))).2
  have hmid : ∀ i : ℕ, (hi : i + 2 < k) →
      g ⟨i, by omega⟩ + g ⟨i + 2, hi⟩ = g ⟨i + 1, by omega⟩ + g ⟨i + 1, by omega⟩ := by
    intro i hi
    apply lift_midpoint_nat hP (hgN _) (hgN _) (hgN _)
    rw [hgEq ⟨i, by omega⟩, hgEq ⟨i + 2, hi⟩, hgEq ⟨i + 1, by omega⟩]
    push_cast
    ring
  have h01 : g ⟨0, by omega⟩ ≠ g ⟨1, by omega⟩ := by
    intro heq
    have h0 := hgEq ⟨0, by omega⟩
    have h1 := hgEq ⟨1, by omega⟩
    rw [heq] at h0
    have : x + (0 : ℕ) * d = x + (1 : ℕ) * d := h0.symm.trans h1
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at this
    exact hd (by linear_combination -this)
  rcases lt_or_gt_of_ne h01 with hlt | hgt
  · set step : ℕ := g ⟨1, by omega⟩ - g ⟨0, by omega⟩
    have hstep_pos : 0 < step := by omega
    have hform : ∀ i : ℕ, (hi : i < k) → g ⟨i, hi⟩ = g ⟨0, by omega⟩ + i * step := by
      intro i
      induction i using Nat.strong_induction_on with
      | h n ih =>
        intro hn
        match n with
        | 0 => simp
        | 1 => dsimp [step]; omega
        | m + 2 =>
          have hm0 := ih m (by omega) (by omega)
          have hm1 := ih (m + 1) (by omega) (by omega)
          have hm := hmid m hn
          have hmul : (m + 2) * step = (m + 1) * step + step := by ring
          have hmul1 : (m + 1) * step = m * step + step := by ring
          omega
    refine hfree ⟨g ⟨0, by omega⟩, step, hstep_pos, fun i hi ↦ ?_⟩
    rw [← hform i hi]
    exact hgS ⟨i, hi⟩
  · set step : ℕ := g ⟨0, by omega⟩ - g ⟨1, by omega⟩
    have hstep_pos : 0 < step := by omega
    have hform : ∀ i : ℕ, (hi : i < k) → g ⟨i, hi⟩ + i * step = g ⟨0, by omega⟩ := by
      intro i
      induction i using Nat.strong_induction_on with
      | h n ih =>
        intro hn
        match n with
        | 0 => simp
        | 1 => dsimp [step]; omega
        | m + 2 =>
          have hm0 := ih m (by omega) (by omega)
          have hm1 := ih (m + 1) (by omega) (by omega)
          have hm := hmid m hn
          have hmul : (m + 2) * step = (m + 1) * step + step := by ring
          have hmul1 : (m + 1) * step = m * step + step := by ring
          omega
    have hlast := hform (k - 1) (by omega)
    refine hfree ⟨g ⟨k - 1, by omega⟩, step, hstep_pos, fun i hi ↦ ?_⟩
    have hrev := hform (k - 1 - i) (by omega)
    have heq : g ⟨k - 1, by omega⟩ + i * step = g ⟨k - 1 - i, by omega⟩ := by
      have hmul : (k - 1 - i) * step + i * step = (k - 1) * step := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      omega
    rw [heq]
    exact hgS ⟨k - 1 - i, by omega⟩

lemma cs_bounded_fin {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, |a i| ≤ 1) :
    (∑ i : ι, a i * b i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (b i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) a b
  have ha2 : ∑ i : ι, (a i) ^ 2 ≤ (Fintype.card ι : ℝ) := by
    calc ∑ i : ι, (a i) ^ 2
        ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have h1 : |a i| ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [abs_nonneg (a i), ha i]) (ha i)
          simpa [sq_abs] using h1
      _ = (Fintype.card ι : ℝ) := by simp
  exact le_trans hcs (mul_le_mul_of_nonneg_right ha2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

lemma sum_pow_two_pow_le {ι : Type*} [Fintype ι] (s : ℕ) (b : ι → ℝ) :
    (∑ i : ι, b i) ^ (2 ^ s) ≤ (Fintype.card ι : ℝ) ^ (2 ^ s - 1) * ∑ i : ι, (b i) ^ (2 ^ s) := by
  induction s generalizing b with
  | zero => simp
  | succ s ih =>
    have hcs : (∑ i : ι, b i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (b i) ^ 2 := by
      simpa using cs_bounded_fin (fun _ : ι ↦ (1 : ℝ)) b (fun _ ↦ by norm_num)
    have hpow := pow_le_pow_left₀ (sq_nonneg _) hcs (2 ^ s)
    have hih := ih (fun i ↦ (b i) ^ 2)
    have hexp1 : ((∑ i : ι, b i) ^ 2) ^ (2 ^ s) = (∑ i : ι, b i) ^ (2 ^ (s + 1)) := by
      rw [← pow_mul, pow_succ']
    have hexp2 : ∀ i : ι, ((b i) ^ 2) ^ (2 ^ s) = (b i) ^ (2 ^ (s + 1)) := fun i ↦ by
      rw [← pow_mul, pow_succ']
    have hcard_exp : (Fintype.card ι : ℝ) ^ (2 ^ s) * (Fintype.card ι : ℝ) ^ (2 ^ s - 1) =
        (Fintype.card ι : ℝ) ^ (2 ^ (s + 1) - 1) := by
      rw [← pow_add]
      congr 1
      have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      rw [pow_succ']
      omega
    rw [hexp1, mul_pow] at hpow
    simp_rw [hexp2] at hih
    calc (∑ i : ι, b i) ^ (2 ^ (s + 1))
        ≤ (Fintype.card ι : ℝ) ^ (2 ^ s) * (∑ i : ι, (b i) ^ 2) ^ (2 ^ s) := hpow
      _ ≤ (Fintype.card ι : ℝ) ^ (2 ^ s) *
            ((Fintype.card ι : ℝ) ^ (2 ^ s - 1) * ∑ i : ι, (b i) ^ (2 ^ (s + 1))) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
      _ = (Fintype.card ι : ℝ) ^ (2 ^ (s + 1) - 1) * ∑ i : ι, (b i) ^ (2 ^ (s + 1)) := by
          rw [← mul_assoc, hcard_exp]

lemma box_succ_eq {P : ℕ} [NeZero P] (s : ℕ) (f : ZMod P → ℝ) :
    (∑ x : ZMod P, ∑ h : Fin (s + 1) → ZMod P,
      ∏ ω : Finset (Fin (s + 1)), f (x + ∑ j ∈ ω, h j)) =
    ∑ hlast : ZMod P, ∑ x : ZMod P, ∑ h : Fin s → ZMod P,
      ∏ ω : Finset (Fin s), (f (x + ∑ j ∈ ω, h j) * f (x + ∑ j ∈ ω, h j + hlast)) := by
  have hprod : ∀ (x : ZMod P) (h : Fin (s + 1) → ZMod P),
      (∏ ω : Finset (Fin (s + 1)), f (x + ∑ j ∈ ω, h j)) =
      ∏ ω : Finset (Fin s),
        (f (x + ∑ j ∈ ω, h j.castSucc) * f (x + ∑ j ∈ ω, h j.castSucc + h (Fin.last s))) := by
    intro x h
    let emb : Fin s ↪ Fin (s + 1) := Fin.castSuccEmb
    let e0 : Finset (Fin s) → Finset (Fin (s + 1)) := fun ω ↦ ω.map emb
    let e1 : Finset (Fin s) → Finset (Fin (s + 1)) := fun ω ↦ insert (Fin.last s) (ω.map emb)
    let splitEquiv : Finset (Fin s) ⊕ Finset (Fin s) ≃ Finset (Fin (s + 1)) :=
      { toFun := Sum.elim e0 e1
        invFun := fun τ ↦
          let ω := Finset.univ.filter (fun j : Fin s ↦ j.castSucc ∈ τ)
          if Fin.last s ∈ τ then Sum.inr ω else Sum.inl ω
        left_inv := by
          rintro (ω | ω)
          · have hnot : Fin.last s ∉ e0 ω := by
              simp [e0, emb, Fin.castSucc_ne_last]
            dsimp only [Sum.elim_inl]
            rw [if_neg hnot]
            congr 1
            ext j
            simp [e0, emb]
          · have hmem : Fin.last s ∈ e1 ω := Finset.mem_insert_self _ _
            dsimp only [Sum.elim_inr]
            rw [if_pos hmem]
            congr 1
            ext j
            simp [e1, emb, Fin.castSucc_ne_last]
        right_inv := by
          intro τ
          by_cases hlast : Fin.last s ∈ τ
          · simp only [if_pos hlast, Sum.elim_inr]
            ext a
            simp only [e1, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
              true_and, emb, Fin.castSuccEmb_apply]
            constructor
            · rintro (rfl | ⟨j, hj, rfl⟩)
              · exact hlast
              · exact hj
            · intro ha
              refine Fin.lastCases (fun _ ↦ Or.inl rfl) (fun j hj ↦ Or.inr ⟨j, hj, rfl⟩) a ha
          · simp only [if_neg hlast, Sum.elim_inl]
            ext a
            simp only [e0, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
              Fin.castSuccEmb_apply]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact hj
            · intro ha
              refine Fin.lastCases (fun h ↦ absurd h hlast) (fun j hj ↦ ⟨j, hj, rfl⟩) a ha }
    rw [← Fintype.prod_equiv splitEquiv _ _ (fun _ ↦ rfl), Fintype.prod_sum_type,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro ω _
    have hnot : Fin.last s ∉ ω.map emb := by
      simp [emb, Fin.castSucc_ne_last]
    have hsum0 : ∑ j ∈ e0 ω, h j = ∑ j ∈ ω, h j.castSucc := by
      simp [e0, emb]
    have hsum1 : ∑ j ∈ e1 ω, h j = h (Fin.last s) + ∑ j ∈ ω, h j.castSucc := by
      simp [e1, Finset.sum_insert hnot, emb]
    simp only [splitEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hsum0, hsum1]
    congr 2
    ring
  simp_rw [hprod]
  let finEquiv : (Fin s → ZMod P) × ZMod P ≃ (Fin (s + 1) → ZMod P) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun h ↦ (fun j ↦ h j.castSucc, h (Fin.last s))
      left_inv := fun ⟨h, a⟩ ↦ by
        ext j
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      right_inv := fun h ↦ by
        ext a
        refine Fin.lastCases ?_ (fun j ↦ ?_) a
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc] }
  have hinner : ∀ x : ZMod P,
      (∑ h : Fin (s + 1) → ZMod P, ∏ ω : Finset (Fin s),
        (f (x + ∑ j ∈ ω, h j.castSucc) * f (x + ∑ j ∈ ω, h j.castSucc + h (Fin.last s)))) =
      ∑ hlast : ZMod P, ∑ h : Fin s → ZMod P, ∏ ω : Finset (Fin s),
        (f (x + ∑ j ∈ ω, h j) * f (x + ∑ j ∈ ω, h j + hlast)) := by
    intro x
    rw [← Fintype.sum_equiv finEquiv _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro hlast _
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.prod_congr rfl
    intro ω _
    simp [finEquiv, Fin.snoc_castSucc, Fin.snoc_last]
  simp_rw [hinner]
  rw [Finset.sum_comm]

lemma gvn_unnorm (P : ℕ) [Fact P.Prime] :
    ∀ (s : ℕ) (c : Fin s → ZMod P) (cStar : ZMod P),
      (∀ j : Fin s, c j ≠ cStar) →
      ∀ (g : Fin s → ZMod P → ℝ) (f : ZMod P → ℝ),
        (∀ j x, |g j x| ≤ 1) →
        (∑ x : ZMod P, ∑ d : ZMod P,
          (∏ j : Fin s, g j (x + c j * d)) * f (x + cStar * d)) ^ (2 ^ s) ≤
        (P : ℝ) ^ (2 ^ (s + 1) - (s + 1)) *
          ∑ x : ZMod P, ∑ h : Fin s → ZMod P,
            ∏ ω : Finset (Fin s), f (x + ∑ j ∈ ω, h j) := by
  intro s
  induction s with
  | zero =>
    intro c cStar _ g f _
    have hL : (∑ x : ZMod P, ∑ d : ZMod P,
        (∏ j : Fin 0, g j (x + c j * d)) * f (x + cStar * d)) =
        (P : ℝ) * ∑ x : ZMod P, f x := by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      rw [Finset.sum_comm]
      have hsh : ∀ d : ZMod P, ∑ x : ZMod P, f (x + cStar * d) = ∑ x : ZMod P, f x := fun d ↦
        Fintype.sum_equiv (Equiv.addRight (cStar * d)) _ _ (fun _ ↦ rfl)
      simp_rw [hsh]
      simp [ZMod.card]
    have hR : (∑ x : ZMod P, ∑ h : Fin 0 → ZMod P,
        ∏ ω : Finset (Fin 0), f (x + ∑ j ∈ ω, h j)) = ∑ x : ZMod P, f x := by
      apply Finset.sum_congr rfl
      intro x _
      have h1 : ∀ h : Fin 0 → ZMod P,
          (∏ ω : Finset (Fin 0), f (x + ∑ j ∈ ω, h j)) = f x := fun h ↦ by
        have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
          ext ω; simp [Finset.eq_empty_of_isEmpty]
        rw [huniv, Finset.prod_singleton, Finset.sum_empty, add_zero]
      simp_rw [h1]
      simp
    rw [hL, hR]
    simp
  | succ s ih =>
    intro c cStar hc g f hg
    have hp_card : (Fintype.card (ZMod P) : ℝ) = (P : ℝ) := by simp [ZMod.card]
    set cs : ZMod P := c (Fin.last s)
    let a : Fin s → ZMod P := fun j ↦ c j.castSucc - cs
    set aStar : ZMod P := cStar - cs
    have haStar_ne : aStar ≠ 0 := sub_ne_zero.mpr (hc (Fin.last s)).symm
    have ha_ne : ∀ j : Fin s, a j ≠ aStar := fun j heq ↦ by
      have : c j.castSucc = cStar := by
        have h1 : c j.castSucc - cs = cStar - cs := heq
        linear_combination h1
      exact hc j.castSucc this
    set S : ℝ := ∑ x : ZMod P, ∑ d : ZMod P,
        (∏ j : Fin (s + 1), g j (x + c j * d)) * f (x + cStar * d)
    have hS_rewrite : S = ∑ u : ZMod P, g (Fin.last s) u *
        ∑ d : ZMod P, (∏ j : Fin s, g j.castSucc (u + a j * d)) * f (u + aStar * d) := by
      dsimp only [S]
      rw [Finset.sum_comm]
      have hsh : ∀ d : ZMod P,
          (∑ x : ZMod P, (∏ j : Fin (s + 1), g j (x + c j * d)) * f (x + cStar * d)) =
          ∑ u : ZMod P, g (Fin.last s) u *
            ((∏ j : Fin s, g j.castSucc (u + a j * d)) * f (u + aStar * d)) := by
        intro d
        refine Fintype.sum_equiv (Equiv.addRight (cs * d)) _ _ (fun x ↦ ?_)
        change (∏ j : Fin (s + 1), g j (x + c j * d)) * f (x + cStar * d) =
          g (Fin.last s) (x + cs * d) *
            ((∏ j : Fin s, g j.castSucc (x + cs * d + a j * d)) * f (x + cs * d + aStar * d))
        rw [Fin.prod_univ_castSucc]
        have hpr : ∏ j : Fin s, g j.castSucc (x + c j.castSucc * d) =
            ∏ j : Fin s, g j.castSucc (x + cs * d + a j * d) := by
          apply Finset.prod_congr rfl
          intro j _
          congr 1
          dsimp only [a]
          ring
        have hf1 : x + cStar * d = x + cs * d + aStar * d := by dsimp only [aStar]; ring
        rw [hpr, hf1]
        ring
      simp_rw [hsh]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    let dg : ZMod P → Fin s → ZMod P → ℝ :=
      fun k j y ↦ g j.castSucc y * g j.castSucc (y + a j * k)
    let df : ZMod P → ZMod P → ℝ := fun k y ↦ f y * f (y + aStar * k)
    have hdg_bd : ∀ k j y, |dg k j y| ≤ 1 := fun k j y ↦ by
      dsimp only [dg]
      rw [abs_mul]
      nlinarith [hg j.castSucc y, hg j.castSucc (y + a j * k),
        abs_nonneg (g j.castSucc y), abs_nonneg (g j.castSucc (y + a j * k))]
    let T : ZMod P → ℝ := fun k ↦
      ∑ u : ZMod P, ∑ d : ZMod P, (∏ j : Fin s, dg k j (u + a j * d)) * df k (u + aStar * d)
    have hS2 : S ^ 2 ≤ (P : ℝ) * ∑ k : ZMod P, T k := by
      have hcs := cs_bounded_fin (g (Fin.last s))
        (fun u ↦ ∑ d : ZMod P, (∏ j : Fin s, g j.castSucc (u + a j * d)) * f (u + aStar * d))
        (hg (Fin.last s))
      rw [← hS_rewrite, hp_card] at hcs
      have hsq : (∑ u : ZMod P,
          (∑ d : ZMod P, (∏ j : Fin s, g j.castSucc (u + a j * d)) * f (u + aStar * d)) ^ 2) =
          ∑ k : ZMod P, T k := by
        have hexp : ∀ u : ZMod P,
            (∑ d : ZMod P, (∏ j : Fin s, g j.castSucc (u + a j * d)) * f (u + aStar * d)) ^ 2 =
            ∑ k : ZMod P, ∑ d : ZMod P,
              (∏ j : Fin s, dg k j (u + a j * d)) * df k (u + aStar * d) := by
          intro u
          rw [sq, Finset.sum_mul_sum]
          have hre : ∀ d : ZMod P,
              (∑ d' : ZMod P,
                ((∏ j : Fin s, g j.castSucc (u + a j * d)) * f (u + aStar * d)) *
                ((∏ j : Fin s, g j.castSucc (u + a j * d')) * f (u + aStar * d'))) =
              ∑ k : ZMod P, (∏ j : Fin s, dg k j (u + a j * d)) * df k (u + aStar * d) := by
            intro d
            refine Fintype.sum_equiv (Equiv.subRight d) _ _ (fun d' ↦ ?_)
            change ((∏ j : Fin s, g j.castSucc (u + a j * d)) * f (u + aStar * d)) *
                ((∏ j : Fin s, g j.castSucc (u + a j * d')) * f (u + aStar * d')) =
              (∏ j : Fin s, dg (d' - d) j (u + a j * d)) * df (d' - d) (u + aStar * d)
            have hpm : (∏ j : Fin s, g j.castSucc (u + a j * d)) *
                (∏ j : Fin s, g j.castSucc (u + a j * d')) =
                ∏ j : Fin s, dg (d' - d) j (u + a j * d) := by
              rw [← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl
              intro j _
              dsimp only [dg]
              congr 2
              ring
            have hfm : f (u + aStar * d) * f (u + aStar * d') =
                df (d' - d) (u + aStar * d) := by
              dsimp only [df]
              congr 2
              ring
            calc ((∏ j : Fin s, g j.castSucc (u + a j * d)) * f (u + aStar * d)) *
                    ((∏ j : Fin s, g j.castSucc (u + a j * d')) * f (u + aStar * d'))
                = ((∏ j : Fin s, g j.castSucc (u + a j * d)) *
                    (∏ j : Fin s, g j.castSucc (u + a j * d'))) *
                    (f (u + aStar * d) * f (u + aStar * d')) := by ring
              _ = (∏ j : Fin s, dg (d' - d) j (u + a j * d)) * df (d' - d) (u + aStar * d) := by
                    rw [hpm, hfm]
          simp_rw [hre]
          rw [Finset.sum_comm]
        simp_rw [hexp]
        rw [Finset.sum_comm]
      rwa [hsq] at hcs
    have hT_pow : ∀ k : ZMod P, (T k) ^ (2 ^ s) ≤
        (P : ℝ) ^ (2 ^ (s + 1) - (s + 1)) *
          ∑ x : ZMod P, ∑ h : Fin s → ZMod P,
            ∏ ω : Finset (Fin s), (f (x + ∑ j ∈ ω, h j) * f (x + ∑ j ∈ ω, h j + aStar * k)) :=
      fun k ↦ ih a aStar ha_ne (dg k) (df k) (hdg_bd k)
    have hsum_box : (∑ k : ZMod P, ∑ x : ZMod P, ∑ h : Fin s → ZMod P,
        ∏ ω : Finset (Fin s), (f (x + ∑ j ∈ ω, h j) * f (x + ∑ j ∈ ω, h j + aStar * k))) =
        ∑ x : ZMod P, ∑ h : Fin (s + 1) → ZMod P,
          ∏ ω : Finset (Fin (s + 1)), f (x + ∑ j ∈ ω, h j) := by
      rw [box_succ_eq s f]
      exact Fintype.sum_equiv (Equiv.mulLeft₀ aStar haStar_ne) _ _ (fun _ ↦ rfl)
    have hS_pow := pow_le_pow_left₀ (sq_nonneg S) hS2 (2 ^ s)
    rw [← pow_mul, ← pow_succ', mul_pow] at hS_pow
    have hjensen := sum_pow_two_pow_le s T
    rw [hp_card] at hjensen
    have hsumT : ∑ k : ZMod P, (T k) ^ (2 ^ s) ≤
        (P : ℝ) ^ (2 ^ (s + 1) - (s + 1)) *
          ∑ x : ZMod P, ∑ h : Fin (s + 1) → ZMod P,
            ∏ ω : Finset (Fin (s + 1)), f (x + ∑ j ∈ ω, h j) := by
      calc ∑ k : ZMod P, (T k) ^ (2 ^ s)
          ≤ ∑ k : ZMod P, ((P : ℝ) ^ (2 ^ (s + 1) - (s + 1)) *
              ∑ x : ZMod P, ∑ h : Fin s → ZMod P,
                ∏ ω : Finset (Fin s),
                  (f (x + ∑ j ∈ ω, h j) * f (x + ∑ j ∈ ω, h j + aStar * k))) :=
            Finset.sum_le_sum fun k _ ↦ hT_pow k
        _ = (P : ℝ) ^ (2 ^ (s + 1) - (s + 1)) *
              ∑ x : ZMod P, ∑ h : Fin (s + 1) → ZMod P,
                ∏ ω : Finset (Fin (s + 1)), f (x + ∑ j ∈ ω, h j) := by
            rw [← Finset.mul_sum, hsum_box]
    have hexp_total :
        (P : ℝ) ^ (2 ^ s) * (P : ℝ) ^ (2 ^ s - 1) * (P : ℝ) ^ (2 ^ (s + 1) - (s + 1)) =
        (P : ℝ) ^ (2 ^ (s + 2) - (s + 2)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      have h2 : s + 1 ≤ 2 ^ (s + 1) := Nat.lt_two_pow_self.le
      have h3 : 2 ^ (s + 2) = 2 ^ (s + 1) + 2 ^ (s + 1) := by ring
      have h4 : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by ring
      omega
    calc S ^ (2 ^ (s + 1))
        ≤ (P : ℝ) ^ (2 ^ s) * (∑ k : ZMod P, T k) ^ (2 ^ s) := hS_pow
      _ ≤ (P : ℝ) ^ (2 ^ s) * ((P : ℝ) ^ (2 ^ s - 1) * ∑ k : ZMod P, (T k) ^ (2 ^ s)) :=
          mul_le_mul_of_nonneg_left hjensen (by positivity)
      _ ≤ (P : ℝ) ^ (2 ^ s) * ((P : ℝ) ^ (2 ^ s - 1) *
            ((P : ℝ) ^ (2 ^ (s + 1) - (s + 1)) *
              ∑ x : ZMod P, ∑ h : Fin (s + 1) → ZMod P,
                ∏ ω : Finset (Fin (s + 1)), f (x + ∑ j ∈ ω, h j))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsumT (by positivity)) (by positivity)
      _ = (P : ℝ) ^ (2 ^ (s + 2) - (s + 2)) *
            ∑ x : ZMod P, ∑ h : Fin (s + 1) → ZMod P,
              ∏ ω : Finset (Fin (s + 1)), f (x + ∑ j ∈ ω, h j) := by
          rw [← mul_assoc, ← mul_assoc, hexp_total]

lemma prod_sub_prod_fin :
    ∀ (k : ℕ) (a b : Fin k → ℝ),
      (∏ i : Fin k, a i) - (∏ i : Fin k, b i) =
      ∑ m : Fin k,
        (∏ j : Fin k, if j < m then b j else if j = m then a m - b m else a j) := by
  intro k
  induction k with
  | zero => intro a b; simp
  | succ k ih =>
    intro a b
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hsplit : a 0 * (∏ i : Fin k, a i.succ) - b 0 * (∏ i : Fin k, b i.succ) =
        (a 0 - b 0) * (∏ i : Fin k, a i.succ) +
        b 0 * ((∏ i : Fin k, a i.succ) - (∏ i : Fin k, b i.succ)) := by ring
    rw [hsplit, ih (fun i ↦ a i.succ) (fun i ↦ b i.succ), Finset.mul_sum]
    congr 1
    · rw [Fin.prod_univ_succ]
      simp only [lt_self_iff_false, ↓reduceIte]
      exact congrArg ((a 0 - b 0) * ·) (Finset.prod_congr rfl fun i _ ↦ by
        have h1 : ¬ i.succ < 0 := Fin.not_lt_zero _
        have h2 : i.succ ≠ 0 := Fin.succ_ne_zero i
        simp [h1, h2])
    · apply Finset.sum_congr rfl
      intro m _
      rw [Fin.prod_univ_succ]
      have h0 : (0 : Fin (k + 1)) < m.succ := Fin.succ_pos m
      simp only [h0, ↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      simp [Fin.succ_lt_succ_iff, Fin.succ_inj]

lemma box_lower_of_ap_free {P k : ℕ} [Fact P.Prime] (hk : 4 ≤ k) (hkP : k ≤ P)
    (S : Finset (ZMod P))
    (hfree : ∀ x d : ZMod P, d ≠ 0 → ¬ (∀ i < k, x + (i : ZMod P) * d ∈ S))
    (hdens : (2 : ℝ) ≤ ((S.card : ℝ) / (P : ℝ)) ^ (k - 1) * (P : ℝ)) :
    let α : ℝ := (S.card : ℝ) / (P : ℝ)
    let δ : ℝ := α ^ k / (2 * ((k - 1 : ℕ) : ℝ))
    let f : ZMod P → ℝ := fun x ↦ (if x ∈ S then (1 : ℝ) else 0) - α
    (P : ℝ) ^ k * δ ^ (2 ^ (k - 1)) ≤
      ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
        ∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j) := by
  intro α δ f
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (Fact.out : P.Prime).pos
  have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hP_pos]
    have hle : S.card ≤ Fintype.card (ZMod P) := Finset.card_le_univ S
    rw [ZMod.card] at hle
    exact_mod_cast hle
  let ind : ZMod P → ℝ := fun x ↦ if x ∈ S then 1 else 0
  let cα : ZMod P → ℝ := fun _ ↦ α
  have hind_bd : ∀ x, |ind x| ≤ 1 := fun x ↦ by dsimp only [ind]; split_ifs <;> norm_num
  have hcα_bd : ∀ x, |cα x| ≤ 1 := fun x ↦ by
    dsimp only [cα]; rw [abs_of_nonneg hα_nn]; exact hα_le1
  have hf_sum : ∑ x : ZMod P, f x = 0 := by
    dsimp only [f, α]
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_div_cancel₀ _ hP_pos.ne']
    simp
  have hcount : (∑ x : ZMod P, ∑ d : ZMod P, ∏ i : Fin k, ind (x + (i.val : ZMod P) * d)) =
      (S.card : ℝ) := by
    have hfib : ∀ x : ZMod P,
        (∑ d : ZMod P, ∏ i : Fin k, ind (x + (i.val : ZMod P) * d)) = ind x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod P)]
      · simp only [mul_zero, add_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        dsimp only [ind]
        split_ifs
        · simp
        · exact zero_pow (by omega)
      · intro d _ hd0
        have hnot := hfree x d hd0
        push Not at hnot
        obtain ⟨i, hi, hnotmem⟩ := hnot
        refine Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩) ?_
        simp [ind, hnotmem]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hfib]
    simp [ind]
  have hconst : (∑ x : ZMod P, ∑ d : ZMod P, ∏ i : Fin k, cα (x + (i.val : ZMod P) * d)) =
      α ^ k * (P : ℝ) ^ 2 := by
    simp [cα, ZMod.card, sq]
    ring
  let T : Fin k → ℝ := fun m ↦
    ∑ x : ZMod P, ∑ d : ZMod P,
      ∏ j : Fin k, if j < m then cα (x + (j.val : ZMod P) * d)
        else if j = m then f (x + (m.val : ZMod P) * d)
        else ind (x + (j.val : ZMod P) * d)
  have htele : (S.card : ℝ) - α ^ k * (P : ℝ) ^ 2 = ∑ m : Fin k, T m := by
    rw [← hcount, ← hconst]
    simp_rw [← Finset.sum_sub_distrib]
    have hpt : ∀ x d : ZMod P,
        (∏ i : Fin k, ind (x + (i.val : ZMod P) * d)) -
          (∏ i : Fin k, cα (x + (i.val : ZMod P) * d)) =
        ∑ m : Fin k,
          ∏ j : Fin k, if j < m then cα (x + (j.val : ZMod P) * d)
            else if j = m then f (x + (m.val : ZMod P) * d)
            else ind (x + (j.val : ZMod P) * d) := fun x d ↦
      prod_sub_prod_fin k (fun i ↦ ind (x + (i.val : ZMod P) * d))
        (fun i ↦ cα (x + (i.val : ZMod P) * d))
    simp_rw [hpt]
    rw [Finset.sum_comm]
    have hswap : ∀ x : ZMod P,
        (∑ d : ZMod P, ∑ m : Fin k,
          ∏ j : Fin k, if j < m then cα (x + (j.val : ZMod P) * d)
            else if j = m then f (x + (m.val : ZMod P) * d)
            else ind (x + (j.val : ZMod P) * d)) =
        ∑ m : Fin k, ∑ d : ZMod P,
          ∏ j : Fin k, if j < m then cα (x + (j.val : ZMod P) * d)
            else if j = m then f (x + (m.val : ZMod P) * d)
            else ind (x + (j.val : ZMod P) * d) := fun _ ↦ Finset.sum_comm
    rw [Finset.sum_comm]
    simp_rw [hswap]
    rw [Finset.sum_comm]
  have hT_last : T ⟨k - 1, by omega⟩ = 0 := by
    dsimp only [T]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hprod_eq : ∀ x : ZMod P,
        (∏ j : Fin k, if j < ⟨k - 1, by omega⟩ then cα (x + (j.val : ZMod P) * d)
          else if j = ⟨k - 1, by omega⟩ then f (x + ((k - 1 : ℕ) : ZMod P) * d)
          else ind (x + (j.val : ZMod P) * d)) =
        α ^ (k - 1) * f (x + ((k - 1 : ℕ) : ZMod P) * d) := by
      intro x
      have hmem : (⟨k - 1, by omega⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
      rw [← Finset.mul_prod_erase _ _ hmem]
      simp only [lt_self_iff_false, ↓reduceIte]
      have herase : ∏ j ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k),
          (if j < ⟨k - 1, by omega⟩ then cα (x + (j.val : ZMod P) * d)
            else if j = ⟨k - 1, by omega⟩ then f (x + ((k - 1 : ℕ) : ZMod P) * d)
            else ind (x + (j.val : ZMod P) * d)) = α ^ (k - 1) := by
        have hcon : ∀ j ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k),
            (if j < ⟨k - 1, by omega⟩ then cα (x + (j.val : ZMod P) * d)
              else if j = ⟨k - 1, by omega⟩ then f (x + ((k - 1 : ℕ) : ZMod P) * d)
              else ind (x + (j.val : ZMod P) * d)) = α := by
          intro j hj
          have hne : j ≠ ⟨k - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
          have hlt : j < ⟨k - 1, by omega⟩ := by
            apply Fin.lt_def.mpr
            simp only
            have h1 := j.isLt
            have h2 : j.val ≠ k - 1 := fun hv ↦ hne (Fin.ext hv)
            omega
          simp [hlt, cα]
        rw [Finset.prod_congr rfl hcon, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [herase, mul_comm]
    simp_rw [hprod_eq, ← Finset.mul_sum]
    have hshift : ∑ x : ZMod P, f (x + ((k - 1 : ℕ) : ZMod P) * d) = ∑ x : ZMod P, f x :=
      Fintype.sum_equiv (Equiv.addRight (((k - 1 : ℕ) : ZMod P) * d)) _ _ (fun _ ↦ rfl)
    rw [hshift, hf_sum, mul_zero]
  have hsum_erase : ∑ m : Fin k, T m = ∑ m ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), T m := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k)), hT_last, zero_add]
  have hScard_eq : (S.card : ℝ) = α * (P : ℝ) := by
    dsimp only [α]; rw [div_mul_cancel₀ _ hP_pos.ne']
  have hα_big : (S.card : ℝ) ≤ α ^ k * (P : ℝ) ^ 2 / 2 := by
    have h1 : α ^ k * (P : ℝ) ^ 2 = α * (P : ℝ) * (α ^ (k - 1) * (P : ℝ)) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ]
      ring
    rw [hScard_eq, h1]
    have hαP : 0 ≤ α * (P : ℝ) := mul_nonneg hα_nn hP_pos.le
    nlinarith only [hαP, hdens]
  have hsum_abs : α ^ k * (P : ℝ) ^ 2 / 2 ≤
      ∑ m ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), |T m| := by
    have hneg : α ^ k * (P : ℝ) ^ 2 - (S.card : ℝ) =
        -(∑ m ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), T m) := by
      linarith [htele, hsum_erase]
    have hle : -(∑ m ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), T m) ≤
        ∑ m ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), |T m| := by
      calc -(∑ m ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), T m)
          ≤ |∑ m ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), T m| := neg_le_abs _
        _ ≤ ∑ m ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), |T m| := Finset.abs_sum_le_sum_abs _ _
    linarith
  have hne_er : (Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k)).Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro h
    have hv := congrArg Fin.val h
    simp only at hv
    omega
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image _ (fun m ↦ |T m|) hne_er
  have hcard_er : (Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k)).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hm_ge : (P : ℝ) ^ 2 * δ ≤ |T m| := by
    have h1 : ∑ j ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), |T j| ≤
        ((k - 1 : ℕ) : ℝ) * |T m| := by
      calc ∑ j ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), |T j|
          ≤ ∑ _j ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), |T m| :=
            Finset.sum_le_sum fun j hj ↦ hm_max j hj
        _ = ((k - 1 : ℕ) : ℝ) * |T m| := by rw [Finset.sum_const, hcard_er, nsmul_eq_mul]
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    dsimp only [δ]
    rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((k - 1 : ℕ) : ℝ))]
    nlinarith
  -- Apply gvn_unnorm to T m by reindexing the k - 1 non-m positions via Fin (k - 1)
  have hTm_pow : (T m) ^ (2 ^ (k - 1)) ≤
      (P : ℝ) ^ (2 ^ k - k) *
        ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
          ∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j) := by
    let ePos : Fin (k - 1) → Fin k := fun j ↦
      if hlt : j.val < m.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
    have hePos_ne : ∀ j : Fin (k - 1), ePos j ≠ m := by
      intro j heq
      have hv := congrArg Fin.val heq
      dsimp only [ePos] at hv
      split_ifs at hv <;> simp only at hv <;> omega
    have hePos_inj : Function.Injective ePos := by
      intro j₁ j₂ heq
      have hv := congrArg Fin.val heq
      dsimp only [ePos] at hv
      apply Fin.ext
      split_ifs at hv <;> simp only at hv <;> omega
    have hePos_range : Finset.univ.image ePos = Finset.univ.erase m := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨hePos_ne j, Finset.mem_univ _⟩
      · rw [Finset.card_image_of_injective _ hePos_inj, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    let c : Fin (k - 1) → ZMod P := fun j ↦ ((ePos j).val : ZMod P)
    let cStar : ZMod P := (m.val : ZMod P)
    have hc_ne : ∀ j : Fin (k - 1), c j ≠ cStar := by
      intro j heq
      have hm_eq := (ZMod.natCast_eq_natCast_iff' _ _ _).mp heq
      rw [Nat.mod_eq_of_lt ((ePos j).isLt.trans_le hkP),
        Nat.mod_eq_of_lt (m.isLt.trans_le hkP)] at hm_eq
      exact hePos_ne j (Fin.ext hm_eq)
    let g : Fin (k - 1) → ZMod P → ℝ := fun j ↦
      if ePos j < m then cα else ind
    have hg_bd : ∀ j x, |g j x| ≤ 1 := fun j x ↦ by
      dsimp only [g]; split_ifs
      · exact hcα_bd x
      · exact hind_bd x
    have hTm_eq : T m = ∑ x : ZMod P, ∑ d : ZMod P,
        (∏ j : Fin (k - 1), g j (x + c j * d)) * f (x + cStar * d) := by
      dsimp only [T]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro d _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
      simp only [lt_self_iff_false, ↓reduceIte]
      rw [mul_comm]
      congr 1
      rw [← hePos_range, Finset.prod_image (fun a _ b _ h ↦ hePos_inj h)]
      apply Finset.prod_congr rfl
      intro j _
      dsimp only [g, c]
      by_cases hlt : ePos j < m
      · simp [hlt]
      · simp [hlt, hePos_ne j]
    have hgvn := gvn_unnorm P (k - 1) c cStar hc_ne g f hg_bd
    rw [show (k - 1) + 1 = k by omega] at hgvn
    rwa [← hTm_eq] at hgvn
  have hTm_abs : |T m| ^ (2 ^ (k - 1)) = (T m) ^ (2 ^ (k - 1)) := by
    have hev : Even (2 ^ (k - 1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    exact hev.pow_abs (T m)
  have hpow_ge : ((P : ℝ) ^ 2 * δ) ^ (2 ^ (k - 1)) ≤ (T m) ^ (2 ^ (k - 1)) := by
    rw [← hTm_abs]
    have hδ_nn : 0 ≤ δ := div_nonneg (pow_nonneg hα_nn k) (by positivity)
    exact pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hδ_nn) hm_ge (2 ^ (k - 1))
  have hmul_eq : ((P : ℝ) ^ 2 * δ) ^ (2 ^ (k - 1)) =
      (P : ℝ) ^ (2 ^ k - k) * ((P : ℝ) ^ k * δ ^ (2 ^ (k - 1))) := by
    rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
    congr 2
    have hle : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    have h2 : 2 * 2 ^ (k - 1) = 2 ^ k := by
      rw [← pow_succ', show (k - 1) + 1 = k by omega]
    omega
  have hcomb : (P : ℝ) ^ (2 ^ k - k) * ((P : ℝ) ^ k * δ ^ (2 ^ (k - 1))) ≤
      (P : ℝ) ^ (2 ^ k - k) *
        ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
          ∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j) := by
    linarith [hpow_ge, hTm_pow, hmul_eq]
  exact le_of_mul_le_mul_left hcomb (by positivity : (0 : ℝ) < (P : ℝ) ^ (2 ^ k - k))

lemma exp_ge_const_mul_rpow {A K : ℝ} (hK : 0 ≤ K) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → K * x ^ A ≤ Real.exp x := by
  let m : ℕ := Nat.ceil A
  have hAm : A ≤ (m : ℝ) := Nat.le_ceil A
  refine ⟨max 1 (K * ((m + 1).factorial : ℝ)), le_max_left _ _, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxK : K * ((m + 1).factorial : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 1)
  have hpow1 : x ^ A ≤ x ^ m := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hx1 hAm
  have hpow2 : K * x ^ m ≤ x ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, pow_succ]
    have hxm : 0 ≤ x ^ m := by positivity
    nlinarith
  have hexp : x ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x (by linarith) (m + 1)
  calc K * x ^ A ≤ K * x ^ m := mul_le_mul_of_nonneg_left hpow1 hK
    _ ≤ x ^ (m + 1) / ((m + 1).factorial : ℝ) := hpow2
    _ ≤ Real.exp x := hexp


theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro hinv hcorr k hk
  obtain ⟨C₁, C₂, hC₁, hC₂, hU⟩ := hinv k hk
  obtain ⟨A, c, hA, hc, hP_ev⟩ := hcorr k hk C₁ C₂ hC₁ hC₂
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp hP_ev
  have hA0 : 0 < A := by linarith
  set β : ℝ := 1 / A
  have hβ0 : 0 < β := by dsimp only [β]; positivity
  have hβ1 : β < 1 := (div_lt_one hA0).mpr hA
  set C : ℝ := (4 / c) ^ β
  have hC0 : 0 < C := by dsimp only [C]; positivity
  have hCA : C ^ A = 4 / c := by
    dsimp only [C, β]
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4 / c), one_div_mul_cancel hA0.ne',
      Real.rpow_one]
  set K : ℝ := (k : ℝ) / C ^ A + 2 * (k : ℝ)
  have hK0 : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨X₀, hX₀1, hX₀⟩ := exp_ge_const_mul_rpow (A := A) hK0
  set Nmin : ℕ := max (max P₀ k) 10
  set B : ℝ := max (max 1 (4 / c)) (Real.log (Real.log (Nmin : ℝ)))
  set J : ℕ := Nat.ceil ((X₀ / C) ^ A) + 2
  refine ⟨β, C, B, J, hβ0, hβ1, hC0, ?_⟩
  intro j hj N S hS hfree hScard_ge hbudget
  exfalso
  set p : ℝ := ((j + 1 : ℕ) : ℝ)
  have hp2 : (2 : ℝ) ≤ p := by
    have : 2 ≤ j + 1 := by omega
    dsimp only [p]
    exact_mod_cast this
  have hp0 : 0 < p := by linarith
  have hB1 : 1 ≤ B := le_trans (le_max_left 1 (4 / c)) (le_max_left _ _)
  have hB4c : 4 / c ≤ B := le_trans (le_max_right 1 (4 / c)) (le_max_left _ _)
  have hBNmin : Real.log (Real.log (Nmin : ℝ)) ≤ B := le_max_right _ _
  have hCp_nn : 0 ≤ C * p ^ β := mul_nonneg hC0.le (Real.rpow_nonneg hp0.le β)
  have hllN_ge_B : B ≤ Real.log (Real.log (N : ℝ)) := by linarith
  have hNmin_ge10 : (10 : ℝ) ≤ (Nmin : ℝ) := by exact_mod_cast le_max_right (max P₀ k) 10
  have hlogNmin_gt1 : 1 < Real.log (Nmin : ℝ) := by
    have he10 : Real.exp 1 < (Nmin : ℝ) :=
      lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hNmin_ge10
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he10
  have hN_ge3 : 3 ≤ N := by
    by_contra! hlt
    have hll_le : Real.log (Real.log (N : ℝ)) ≤ 0 := by
      interval_cases N
      · simp
      · simp
      · have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
        have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith only [this]
        exact Real.log_nonpos hlog2_pos.le hlog2_le1
    linarith only [hB1, hllN_ge_B, hll_le]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hN_ge_Nmin : Nmin ≤ N := by
    have hlogN_ge : Real.log (Nmin : ℝ) ≤ Real.log (N : ℝ) := by
      by_contra! hlt
      have h1 := Real.log_lt_log hlogN_pos hlt
      linarith only [h1, hBNmin, hllN_ge_B]
    have h1 := Real.exp_le_exp.mpr hlogN_ge
    rw [Real.exp_log (by linarith), Real.exp_log hN_pos] at h1
    exact_mod_cast h1
  have hS_pos : (0 : ℝ) < (S.card : ℝ) :=
    lt_of_lt_of_le (mul_pos hN_pos (Real.exp_pos _)) hScard_ge
  -- Bertrand prime 2N < P <= 4N
  obtain ⟨P, hP_prime, hP_lo, hP_hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hP_hi4 : P ≤ 4 * N := by omega
  have hP_ge_P0 : P₀ ≤ P := by
    have h1 : P₀ ≤ Nmin := le_trans (le_max_left P₀ k) (le_max_left _ _)
    omega
  have hkP : k ≤ P := by
    have h1 : k ≤ Nmin := le_trans (le_max_right P₀ k) (le_max_left _ _)
    omega
  let : Fact P.Prime := ⟨hP_prime⟩
  let SP : Finset (ZMod P) := S.image (fun n : ℕ ↦ (n : ZMod P))
  have hinj : Set.InjOn (fun n : ℕ ↦ (n : ZMod P)) (S : Set ℕ) := by
    intro a ha b hb heq
    have haN : a ≤ N := (Finset.mem_Icc.mp (hS ha)).2
    have hbN : b ≤ N := (Finset.mem_Icc.mp (hS hb)).2
    have hm := (ZMod.natCast_eq_natCast_iff' a b P).mp heq
    rwa [Nat.mod_eq_of_lt (by omega : a < P), Nat.mod_eq_of_lt (by omega : b < P)] at hm
  have hSP_card : SP.card = S.card := Finset.card_image_of_injOn hinj
  have hSP_free : ∀ x d : ZMod P, d ≠ 0 → ¬ (∀ i < k, x + (i : ZMod P) * d ∈ SP) :=
    no_wrap_k_ap (by omega) hP_lo hS hfree
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_prime.pos
  have hlogN_gt1 : 1 < Real.log (N : ℝ) :=
    lt_of_lt_of_le hlogNmin_gt1 (Real.log_le_log (by linarith) (by exact_mod_cast hN_ge_Nmin))
  have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  have hllP_ge : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (P : ℝ)) := by
    have hNP : (N : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show N ≤ P by omega)
    exact Real.log_le_log (by linarith) (Real.log_le_log hN_pos hNP)
  have hp_le_ll : p ≤ (c / 4) * Real.log (Real.log (N : ℝ)) ^ A := by
    have hCp_le : C * p ^ β ≤ Real.log (Real.log (N : ℝ)) := by linarith
    have hpow := Real.rpow_le_rpow hCp_nn hCp_le hA0.le
    rw [Real.mul_rpow hC0.le (Real.rpow_nonneg hp0.le β), hCA,
      ← Real.rpow_mul hp0.le, show β * A = 1 by dsimp only [β]; field_simp,
      Real.rpow_one] at hpow
    have h1 := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ c / 4 by positivity)
    have h2 : (c / 4) * (4 / c * p) = p := by field_simp
    linarith only [h1, h2]
  have hlog4_lt : Real.log 4 < (c / 2) * Real.log (Real.log (N : ℝ)) ^ A := by
    have hll1 : 1 ≤ Real.log (Real.log (N : ℝ)) := by linarith only [hB1, hllN_ge_B]
    have hllA : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (N : ℝ)) ^ A := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hll1 hA.le
    have h1 : 2 ≤ (c / 2) * Real.log (Real.log (N : ℝ)) ^ A := by
      have h2 : (2 : ℝ) = (c / 2) * (4 / c) := by field_simp; ring
      have h3 := mul_le_mul_of_nonneg_left (le_trans hB4c (le_trans hllN_ge_B hllA))
        (show (0 : ℝ) ≤ c / 2 by positivity)
      linarith only [h2, h3]
    have hlog2 : Real.log 2 < 1 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      norm_num at h ⊢
      exact h
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith only [h1, hlog2, hlog4]
  have hSP_dense : (P : ℝ) * Real.exp (-c * Real.log (Real.log (P : ℝ)) ^ A) < (SP.card : ℝ) := by
    rw [hSP_card]
    have hP4N : (P : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hP_hi4
    have hllA_le : Real.log (Real.log (N : ℝ)) ^ A ≤ Real.log (Real.log (P : ℝ)) ^ A :=
      Real.rpow_le_rpow hllN_pos.le hllP_ge hA0.le
    have hexp_lt : 4 * Real.exp (-c * Real.log (Real.log (P : ℝ)) ^ A) < Real.exp (-p) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_add, Real.exp_lt_exp, neg_mul]
      have hcmul : c * Real.log (Real.log (N : ℝ)) ^ A ≤ c * Real.log (Real.log (P : ℝ)) ^ A :=
        mul_le_mul_of_nonneg_left hllA_le hc.le
      have h14 : (c / 4) * Real.log (Real.log (N : ℝ)) ^ A =
          (1 / 4) * (c * Real.log (Real.log (N : ℝ)) ^ A) := by ring
      have h12 : (c / 2) * Real.log (Real.log (N : ℝ)) ^ A =
          (1 / 2) * (c * Real.log (Real.log (N : ℝ)) ^ A) := by ring
      have hcll_nn : 0 ≤ c * Real.log (Real.log (N : ℝ)) ^ A :=
        mul_nonneg hc.le (Real.rpow_nonneg hllN_pos.le A)
      linarith only [hp_le_ll, hlog4_lt, hcmul, h14, h12, hcll_nn]
    calc (P : ℝ) * Real.exp (-c * Real.log (Real.log (P : ℝ)) ^ A)
        ≤ (4 * (N : ℝ)) * Real.exp (-c * Real.log (Real.log (P : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_right hP4N (Real.exp_pos _).le
      _ = (N : ℝ) * (4 * Real.exp (-c * Real.log (Real.log (P : ℝ)) ^ A)) := by ring
      _ < (N : ℝ) * Real.exp (-p) := mul_lt_mul_of_pos_left hexp_lt hN_pos
      _ ≤ (S.card : ℝ) := hScard_ge
  have hdens : (2 : ℝ) ≤ ((SP.card : ℝ) / (P : ℝ)) ^ (k - 1) * (P : ℝ) := by
    have hx_ge : X₀ ≤ C * p ^ β := by
      have hp_ge : (X₀ / C) ^ A ≤ p := by
        have h1 : Nat.ceil ((X₀ / C) ^ A) ≤ j + 1 := by omega
        have h2 : (Nat.ceil ((X₀ / C) ^ A) : ℝ) ≤ p := by
          dsimp only [p]
          exact_mod_cast h1
        exact le_trans (Nat.le_ceil _) h2
      have hpow := Real.rpow_le_rpow (by positivity) hp_ge hβ0.le
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ X₀ / C),
        show A * β = 1 by dsimp only [β]; field_simp, Real.rpow_one] at hpow
      have h1 := mul_le_mul_of_nonneg_left hpow hC0.le
      rwa [mul_div_cancel₀ _ hC0.ne'] at h1
    have hexp_Cp : K * (C * p ^ β) ^ A ≤ Real.exp (C * p ^ β) := hX₀ (C * p ^ β) hx_ge
    have hCpA : (C * p ^ β) ^ A = C ^ A * p := by
      rw [Real.mul_rpow hC0.le (Real.rpow_nonneg hp0.le β), ← Real.rpow_mul hp0.le,
        show β * A = 1 by dsimp only [β]; field_simp, Real.rpow_one]
    have hlogN_ge : (k : ℝ) * p + 2 * (k : ℝ) ≤ Real.log (N : ℝ) := by
      have h1 : Real.exp (C * p ^ β) ≤ Real.log (N : ℝ) := by
        have hle : C * p ^ β ≤ Real.log (Real.log (N : ℝ)) := by linarith only [hB1, hbudget]
        simpa [Real.exp_log hlogN_pos] using Real.exp_le_exp.mpr hle
      have h2 : (k : ℝ) * p + 2 * (k : ℝ) ≤ K * (C ^ A * p) := by
        dsimp only [K]
        have hCA_pos : 0 < C ^ A := by positivity
        have h3 : ((k : ℝ) / C ^ A + 2 * (k : ℝ)) * (C ^ A * p) =
            (k : ℝ) * p + 2 * (k : ℝ) * (C ^ A * p) := by field_simp
        rw [h3]
        have hCA_p : 1 ≤ C ^ A * p := by
          have : 1 ≤ (C * p ^ β) ^ A := Real.one_le_rpow (le_trans hX₀1 hx_ge) hA0.le
          rwa [hCpA] at this
        have hk_nn : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
        nlinarith only [hCA_p, hk_nn]
      rw [hCpA] at hexp_Cp
      linarith only [h1, h2, hexp_Cp]
    have hα_ge : (1 / 4 : ℝ) * Real.exp (-p) ≤ (SP.card : ℝ) / (P : ℝ) := by
      rw [hSP_card, le_div_iff₀ hP_pos]
      have hP4N : (P : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hP_hi4
      have hmul := mul_le_mul_of_nonneg_left hP4N
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (Real.exp_pos (-p)).le)
      linarith only [hmul, hScard_ge]
    have hpow_ge : ((1 / 4 : ℝ) * Real.exp (-p)) ^ (k - 1) ≤ ((SP.card : ℝ) / (P : ℝ)) ^ (k - 1) :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.exp_pos (-p)).le) hα_ge (k - 1)
    have h2N : 2 * (N : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_lo.le
    have hN_big : (4 : ℝ) ^ (k - 1) * Real.exp (((k - 1 : ℕ) : ℝ) * p) ≤ (N : ℝ) := by
      have hlog4 : Real.log 4 ≤ 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith only [h, h4]
      have harg : ((k - 1 : ℕ) : ℝ) * Real.log 4 + ((k - 1 : ℕ) : ℝ) * p ≤ Real.log (N : ℝ) := by
        have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        have hk1_nn : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have h1 : ((k - 1 : ℕ) : ℝ) * Real.log 4 ≤ 2 * (k : ℝ) := by nlinarith only [hlog4, hk1, hk1_nn]
        have h2 : ((k - 1 : ℕ) : ℝ) * p ≤ (k : ℝ) * p := mul_le_mul_of_nonneg_right hk1 hp0.le
        linarith only [h1, h2, hlogN_ge]
      have hexp := Real.exp_le_exp.mpr harg
      rw [Real.exp_log hN_pos, Real.exp_add, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 4)] at hexp
      exact hexp
    have hprod_ge : ((1 / 4 : ℝ) * Real.exp (-p)) ^ (k - 1) * (2 * (N : ℝ)) ≥ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have hinv : Real.exp (((k - 1 : ℕ) : ℝ) * -p) * Real.exp (((k - 1 : ℕ) : ℝ) * p) = 1 := by
        rw [← Real.exp_add]
        have : ((k - 1 : ℕ) : ℝ) * -p + ((k - 1 : ℕ) : ℝ) * p = 0 := by ring
        rw [this, Real.exp_zero]
      have hpow4 : (1 / 4 : ℝ) ^ (k - 1) * (4 : ℝ) ^ (k - 1) = 1 := by
        rw [← mul_pow]; norm_num
      have hmul := mul_le_mul_of_nonneg_left hN_big
        (mul_nonneg
          (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (k - 1))
            (Real.exp_pos (((k - 1 : ℕ) : ℝ) * -p)).le)
          (by norm_num : (0 : ℝ) ≤ 2))
      have hlhs : (1 / 4 : ℝ) ^ (k - 1) * Real.exp (((k - 1 : ℕ) : ℝ) * -p) * 2 *
          ((4 : ℝ) ^ (k - 1) * Real.exp (((k - 1 : ℕ) : ℝ) * p)) = 2 := by
        calc (1 / 4 : ℝ) ^ (k - 1) * Real.exp (((k - 1 : ℕ) : ℝ) * -p) * 2 *
              ((4 : ℝ) ^ (k - 1) * Real.exp (((k - 1 : ℕ) : ℝ) * p))
            = 2 * ((1 / 4 : ℝ) ^ (k - 1) * (4 : ℝ) ^ (k - 1)) *
                (Real.exp (((k - 1 : ℕ) : ℝ) * -p) * Real.exp (((k - 1 : ℕ) : ℝ) * p)) := by ring
          _ = 2 * 1 * 1 := by rw [hpow4, hinv]
          _ = 2 := by norm_num
      linarith only [hmul, hlhs]
    have hmul2 := mul_le_mul hpow_ge h2N (mul_nonneg (by norm_num) hN_pos.le)
      (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hP_pos.le) _)
    linarith only [hmul2, hprod_ge]
  set α : ℝ := (SP.card : ℝ) / (P : ℝ)
  set δ : ℝ := α ^ k / (2 * ((k - 1 : ℕ) : ℝ))
  let f : ZMod P → ℝ := fun x ↦ (if x ∈ SP then (1 : ℝ) else 0) - α
  have hα_pos : 0 < α := by dsimp only [α]; rw [hSP_card]; exact div_pos hS_pos hP_pos
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hP_pos]
    have hle : SP.card ≤ Fintype.card (ZMod P) := Finset.card_le_univ SP
    rw [ZMod.card] at hle
    exact_mod_cast hle
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    exact div_pos (pow_pos hα_pos k) (mul_pos (by norm_num) hk1_pos)
  have hδ_le : δ ≤ 1 / 2 := by
    dsimp only [δ]
    have hk1_ge : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
    have hαk_le1 : α ^ k ≤ 1 := pow_le_one₀ hα_pos.le hα_le1
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hf_bd : ∀ x : ZMod P, |f x| ≤ 1 := fun x ↦ by
    dsimp only [f]
    split_ifs
    · rw [abs_le]; constructor <;> linarith
    · rw [zero_sub, abs_neg, abs_of_nonneg hα_pos.le]; exact hα_le1
  have hbox := box_lower_of_ap_free (by omega : 4 ≤ k) hkP SP hSP_free hdens
  have hphase := hU P hkP δ hδ_pos hδ_le f hf_bd hbox
  obtain ⟨x, d, hd, hAP⟩ := hP₀ P hP_ge_P0 SP hSP_dense hphase
  exact hSP_free x d hd hAP

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2
