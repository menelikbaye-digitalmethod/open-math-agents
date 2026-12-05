import OMAStatements.S_mo_468656
import Mathlib

namespace MO468656

open Finset

/-! ### Step 1: Hoeffding's Lemma for finite uniform averages -/

private lemma hoeffding_scalar (p h : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) :
    ((1 - p) + p * Real.exp h) * Real.exp (-p * h) ≤ Real.exp (h ^ 2 / 8) := by
  let d : ℝ → ℝ := fun x => (1 - p) + p * Real.exp x
  have hd_pos : ∀ x, 0 < d x := by
    intro x
    change 0 < (1 - p) + p * Real.exp x
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · norm_num
    · have : 0 < p * Real.exp x := mul_pos hp_pos (Real.exp_pos x)
      linarith
  have hd_deriv : ∀ x, HasDerivAt d (p * Real.exp x) x := by
    intro x
    have h1 := ((Real.hasDerivAt_exp x).const_mul p).const_add (1 - p)
    simpa [d] using h1
  let q : ℝ → ℝ := fun x => (p * Real.exp x) / d x
  have hq_deriv : ∀ x, HasDerivAt q (q x * (1 - q x)) x := by
    intro x
    have hnum : HasDerivAt (fun t => p * Real.exp t) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hdiv := hnum.div (hd_deriv x) (ne_of_gt (hd_pos x))
    have hEq :
        (p * Real.exp x * d x - p * Real.exp x * (p * Real.exp x)) / d x ^ 2 =
          q x * (1 - q x) := by
      have hdx : d x ≠ 0 := ne_of_gt (hd_pos x)
      dsimp only [q]
      field_simp [hdx]
    rw [hEq] at hdiv
    exact hdiv
  let φ : ℝ → ℝ := fun x => x ^ 2 / 8 + p * x - Real.log (d x)
  let φ' : ℝ → ℝ := fun x => x / 4 + p - q x
  have hφ_deriv : ∀ x, HasDerivAt φ (φ' x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 8) (x / 4) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 8) ((2 : ℝ) * x ^ (2 - 1) / 8) x := by
        simpa using (hasDerivAt_pow 2 x).div_const (8 : ℝ)
      have hval : (2 : ℝ) * x ^ (2 - 1) / 8 = x / 4 := by
        simp only [Nat.reduceSub, pow_one]
        ring
      rwa [hval] at hsq
    have h2 : HasDerivAt (fun t : ℝ => p * t) p x := by
      simpa using (hasDerivAt_id x).const_mul p
    have h3 : HasDerivAt (fun t => Real.log (d t)) (q x) x :=
      (hd_deriv x).log (ne_of_gt (hd_pos x))
    exact (h1.add h2).sub h3
  have hφ'_deriv : ∀ x, HasDerivAt φ' (1 / 4 - q x * (1 - q x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const (4 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => t / 4 + p) (1 / 4) x := by
      simpa using h1.add_const p
    exact h2.sub (hq_deriv x)
  have hφ'_mono : Monotone φ' := by
    apply monotone_of_deriv_nonneg (fun x => (hφ'_deriv x).differentiableAt)
    intro x
    rw [(hφ'_deriv x).deriv]
    nlinarith [sq_nonneg (q x - 1 / 2)]
  have hφ'_zero : φ' 0 = 0 := by
    dsimp only [φ', q, d]
    norm_num
  have hφ_mono : MonotoneOn φ (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun x =>
        (hφ_deriv x).differentiableAt.continuousAt).continuousOn
    · exact fun x _ => (hφ_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hφ_deriv x).deriv]
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      calc
        0 = φ' 0 := hφ'_zero.symm
        _ ≤ φ' x := hφ'_mono hx0
  have hφ_zero : φ 0 = 0 := by
    dsimp only [φ, d]
    norm_num
  have hφ_nonneg : 0 ≤ φ h := by
    calc
      0 = φ 0 := hφ_zero.symm
      _ ≤ φ h := hφ_mono (Set.mem_Ici.mpr le_rfl) hh hh
  have hlog_le : Real.log (d h) ≤ h ^ 2 / 8 + p * h := by
    dsimp only [φ] at hφ_nonneg
    linarith
  have hd_le : d h ≤ Real.exp (h ^ 2 / 8 + p * h) := by
    calc
      d h = Real.exp (Real.log (d h)) := (Real.exp_log (hd_pos h)).symm
      _ ≤ Real.exp (h ^ 2 / 8 + p * h) := Real.exp_le_exp.mpr hlog_le
  have hmul := mul_le_mul_of_nonneg_right hd_le (le_of_lt (Real.exp_pos (-p * h)))
  calc
    d h * Real.exp (-p * h) ≤ Real.exp (h ^ 2 / 8 + p * h) * Real.exp (-p * h) := hmul
    _ = Real.exp (h ^ 2 / 8 + p * h + -p * h) := (Real.exp_add _ _).symm
    _ = Real.exp (h ^ 2 / 8) := by ring_nf

private lemma hoeffding_finset {α : Type*} (I : Finset α) (hI : I.Nonempty) (g : α → ℝ)
    (a b lam : ℝ) (hlam : 0 ≤ lam)
    (hbound : ∀ x ∈ I, a ≤ g x ∧ g x ≤ b)
    (hsum : ∑ x ∈ I, g x = 0) :
    (∑ x ∈ I, Real.exp (lam * g x)) / (I.card : ℝ) ≤
      Real.exp (lam ^ 2 * (b - a) ^ 2 / 8) := by
  have hN_pos : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  have hN_ne : (I.card : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hab : a ≤ b := by
    rcases hI with ⟨x₀, hx₀⟩
    exact (hbound x₀ hx₀).1.trans (hbound x₀ hx₀).2
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hga : ∀ x ∈ I, g x = a := fun x hx =>
      le_antisymm (hbound x hx).2 (hbound x hx).1
    have ha0 : a = 0 := by
      have h1 : ∑ x ∈ I, g x = (I.card : ℝ) * a := by
        rw [Finset.sum_congr rfl hga, Finset.sum_const, nsmul_eq_mul]
      rw [hsum] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hN_ne
    have hg0 : ∀ x ∈ I, g x = 0 := fun x hx => (hga x hx).trans ha0
    have hExpSum : ∑ x ∈ I, Real.exp (lam * g x) = (I.card : ℝ) := by
      have : ∀ x ∈ I, Real.exp (lam * g x) = 1 := fun x hx => by
        rw [hg0 x hx, mul_zero, Real.exp_zero]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hExpSum, div_self hN_ne]
    simp
  · set D : ℝ := b - a
    have hD_pos : 0 < D := sub_pos.mpr hlt
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have ha_le : a ≤ 0 := by
      have h1 : (I.card : ℝ) * a ≤ ∑ x ∈ I, g x := by
        calc
          (I.card : ℝ) * a = ∑ _x ∈ I, a := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ I, g x := Finset.sum_le_sum fun x hx => (hbound x hx).1
      rw [hsum] at h1
      nlinarith
    have hb_ge : 0 ≤ b := by
      have h1 : ∑ x ∈ I, g x ≤ (I.card : ℝ) * b := by
        calc
          ∑ x ∈ I, g x ≤ ∑ _x ∈ I, b := Finset.sum_le_sum fun x hx => (hbound x hx).2
          _ = (I.card : ℝ) * b := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsum] at h1
      nlinarith
    have hpt : ∀ x ∈ I, Real.exp (lam * g x) ≤
        ((b - g x) / D) * Real.exp (lam * a) + ((g x - a) / D) * Real.exp (lam * b) := by
      intro x hx
      have hgx := hbound x hx
      have h1 : 0 ≤ (b - g x) / D := div_nonneg (sub_nonneg.mpr hgx.2) (le_of_lt hD_pos)
      have h2 : 0 ≤ (g x - a) / D := div_nonneg (sub_nonneg.mpr hgx.1) (le_of_lt hD_pos)
      have h12 : (b - g x) / D + (g x - a) / D = 1 := by
        field_simp [hD_ne]
        dsimp only [D]
        ring
      have hcomb : (b - g x) / D * (lam * a) + (g x - a) / D * (lam * b) = lam * g x := by
        field_simp [hD_ne]
        dsimp only [D]
        ring
      have hconv := convexOn_exp.2 (Set.mem_univ (lam * a)) (Set.mem_univ (lam * b)) h1 h2 h12
      simpa [smul_eq_mul, hcomb] using hconv
    have hsum_le : ∑ x ∈ I, Real.exp (lam * g x) ≤
        ((I.card : ℝ) * b / D) * Real.exp (lam * a) +
        ((-(I.card : ℝ) * a) / D) * Real.exp (lam * b) := by
      calc
        ∑ x ∈ I, Real.exp (lam * g x)
            ≤ ∑ x ∈ I, (((b - g x) / D) * Real.exp (lam * a) +
                ((g x - a) / D) * Real.exp (lam * b)) := Finset.sum_le_sum hpt
        _ = (∑ x ∈ I, (b - g x) / D) * Real.exp (lam * a) +
              (∑ x ∈ I, (g x - a) / D) * Real.exp (lam * b) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        _ = ((I.card : ℝ) * b / D) * Real.exp (lam * a) +
              ((-(I.card : ℝ) * a) / D) * Real.exp (lam * b) := by
              have hs1 : ∑ x ∈ I, (b - g x) / D = (I.card : ℝ) * b / D := by
                rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
                  hsum, sub_zero]
              have hs2 : ∑ x ∈ I, (g x - a) / D = (-(I.card : ℝ) * a) / D := by
                rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
                  hsum, zero_sub]
                ring
              rw [hs1, hs2]
    have hdiv_le : (∑ x ∈ I, Real.exp (lam * g x)) / (I.card : ℝ) ≤
        (b / D) * Real.exp (lam * a) + (-a / D) * Real.exp (lam * b) := by
      have h1 := div_le_div_of_nonneg_right hsum_le (le_of_lt hN_pos)
      have hEq : (((I.card : ℝ) * b / D) * Real.exp (lam * a) +
          ((-(I.card : ℝ) * a) / D) * Real.exp (lam * b)) / (I.card : ℝ) =
          (b / D) * Real.exp (lam * a) + (-a / D) * Real.exp (lam * b) := by
        field_simp [hN_ne, hD_ne]
      exact h1.trans_eq hEq
    set p : ℝ := -a / D
    set h : ℝ := lam * D
    have hp0 : 0 ≤ p := div_nonneg (neg_nonneg.mpr ha_le) (le_of_lt hD_pos)
    have hp1 : p ≤ 1 := by
      rw [div_le_one hD_pos]
      dsimp only [D]
      linarith
    have hh : 0 ≤ h := mul_nonneg hlam (le_of_lt hD_pos)
    have hrewrite : (b / D) * Real.exp (lam * a) + (-a / D) * Real.exp (lam * b) =
        ((1 - p) + p * Real.exp h) * Real.exp (-p * h) := by
      have h1p : 1 - p = b / D := by
        dsimp only [p, D]
        field_simp [hD_ne]
        ring
      have hpa : -p * h = lam * a := by
        dsimp only [p, h]
        field_simp [hD_ne]
      have hpb : h + (-p * h) = lam * b := by
        rw [hpa]
        dsimp only [h, D]
        ring
      rw [h1p, add_mul, mul_assoc, ← Real.exp_add, hpb, hpa]
    have hsc := hoeffding_scalar p h hp0 hp1 hh
    have hexp_eq : h ^ 2 / 8 = lam ^ 2 * (b - a) ^ 2 / 8 := by
      dsimp only [h, D]
      ring
    calc
      (∑ x ∈ I, Real.exp (lam * g x)) / (I.card : ℝ)
          ≤ (b / D) * Real.exp (lam * a) + (-a / D) * Real.exp (lam * b) := hdiv_le
      _ = ((1 - p) + p * Real.exp h) * Real.exp (-p * h) := hrewrite
      _ ≤ Real.exp (h ^ 2 / 8) := hsc
      _ = Real.exp (lam ^ 2 * (b - a) ^ 2 / 8) := by rw [hexp_eq]

private lemma hoeffding_finset_osc {α : Type*} (I : Finset α) (hI : I.Nonempty) (g : α → ℝ)
    (L lam : ℝ) (hL : 0 ≤ L) (hlam : 0 ≤ lam)
    (hosc : ∀ x ∈ I, ∀ y ∈ I, g x - g y ≤ L)
    (hsum : ∑ x ∈ I, g x = 0) :
    (∑ x ∈ I, Real.exp (lam * g x)) / (I.card : ℝ) ≤
      Real.exp (lam ^ 2 * L ^ 2 / 8) := by
  let a := I.inf' hI g
  let b := I.sup' hI g
  have hbound : ∀ x ∈ I, a ≤ g x ∧ g x ≤ b := fun x hx =>
    ⟨Finset.inf'_le g hx, Finset.le_sup' g hx⟩
  have hba_nonneg : 0 ≤ b - a := by
    rcases hI with ⟨x₀, hx₀⟩
    have := hbound x₀ hx₀
    linarith
  have hba_le : b - a ≤ L := by
    obtain ⟨x₀, hx₀, hxb⟩ := Finset.exists_mem_eq_sup' hI g
    obtain ⟨y₀, hy₀, hya⟩ := Finset.exists_mem_eq_inf' hI g
    dsimp only [a, b]
    rw [hxb, hya]
    exact hosc x₀ hx₀ y₀ hy₀
  have hsq : (b - a) ^ 2 ≤ L ^ 2 := by
    nlinarith
  have hexp : lam ^ 2 * (b - a) ^ 2 / 8 ≤ lam ^ 2 * L ^ 2 / 8 := by
    have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
    nlinarith
  exact (hoeffding_finset I hI g a b lam hlam hbound hsum).trans (Real.exp_le_exp.mpr hexp)

/-! ### Step 2: Maurey's Permutation Martingale MGF Bound -/

private lemma sum_fiber_avg {α : Type*} [DecidableEq α] (E : Finset α) (C : α → Finset α)
    (h : α → ℝ)
    (hsub : ∀ x ∈ E, C x ⊆ E)
    (hrefl : ∀ x ∈ E, x ∈ C x)
    (hconst : ∀ x ∈ E, ∀ y ∈ C x, C y = C x) :
    ∑ x ∈ E, (∑ y ∈ C x, h y) / ((C x).card : ℝ) = ∑ y ∈ E, h y := by
  have hstep1 : ∀ x ∈ E, (∑ y ∈ C x, h y) / ((C x).card : ℝ) =
      ∑ y ∈ E, if y ∈ C x then h y / ((C x).card : ℝ) else 0 := by
    intro x hx
    rw [Finset.sum_div, ← Finset.sum_filter]
    have hflt : E.filter (fun y => y ∈ C x) = C x := by
      ext y
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hy => hsub x hx hy
    rw [hflt]
  rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  have hswap : ∀ x ∈ E,
      (if y ∈ C x then h y / ((C x).card : ℝ) else 0) =
      (if x ∈ C y then h y / ((C y).card : ℝ) else 0) := by
    intro x hx
    by_cases hyx : y ∈ C x
    · have hEq : C y = C x := hconst x hx y hyx
      have hxy : x ∈ C y := by rw [hEq]; exact hrefl x hx
      rw [if_pos hyx, if_pos hxy, hEq]
    · have hxy : x ∉ C y := by
        intro hxy
        have hEq : C x = C y := hconst y hy x hxy
        exact hyx (by rw [hEq]; exact hrefl y hy)
      rw [if_neg hyx, if_neg hxy]
  rw [Finset.sum_congr rfl hswap, ← Finset.sum_filter]
  have hflt : E.filter (fun x => x ∈ C y) = C y := by
    ext x
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hx => hsub y hy hx
  rw [hflt, Finset.sum_const, nsmul_eq_mul]
  have hcard_ne : ((C y).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨y, hrefl y hy⟩).ne'
  field_simp [hcard_ne]

private def permFiber (n m : ℕ) (σ : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun τ => ∀ j : Fin n, j.1 < m → τ j = σ j

private lemma mem_permFiber_self (n m : ℕ) (σ : Equiv.Perm (Fin n)) :
    σ ∈ permFiber n m σ := by
  simp [permFiber]

private lemma permFiber_nonempty (n m : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permFiber n m σ).Nonempty :=
  ⟨σ, mem_permFiber_self n m σ⟩

private lemma permFiber_eq_of_mem {n m : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (hτ : τ ∈ permFiber n m σ) : permFiber n m τ = permFiber n m σ := by
  simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
  ext ρ
  simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h j hj
    rw [h j hj, hτ j hj]
  · intro h j hj
    rw [h j hj, ← hτ j hj]

private lemma permFiber_succ_subset {n m : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (hτ : τ ∈ permFiber n m σ) : permFiber n (m + 1) τ ⊆ permFiber n m σ := by
  simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
  intro ρ hρ
  simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
  intro j hj
  rw [hρ j (Nat.lt_succ_of_lt hj), hτ j hj]

private lemma permFiber_zero (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permFiber n 0 σ = Finset.univ := by
  ext τ
  simp [permFiber]

private lemma permFiber_self_len (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permFiber n n σ = {σ} := by
  ext τ
  simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    ext j
    exact congrArg Fin.val (h j j.2)
  · rintro rfl j _
    rfl

private noncomputable def mart (n : ℕ) (F : Equiv.Perm (Fin n) → ℝ) (m : ℕ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  (∑ τ ∈ permFiber n m σ, F τ) / ((permFiber n m σ).card : ℝ)

private lemma mart_eq_of_mem {n m : ℕ} (F : Equiv.Perm (Fin n) → ℝ)
    {σ τ : Equiv.Perm (Fin n)} (hτ : τ ∈ permFiber n m σ) :
    mart n F m τ = mart n F m σ := by
  simp only [mart, permFiber_eq_of_mem hτ]

private lemma permFiber_succ_swap_maps {n m : ℕ} (hm : m < n) {σ τ₁ τ₂ : Equiv.Perm (Fin n)}
    (hτ₁ : τ₁ ∈ permFiber n m σ) (hτ₂ : τ₂ ∈ permFiber n m σ) :
    ∀ ρ ∈ permFiber n (m + 1) τ₁,
      Equiv.swap (τ₁ ⟨m, hm⟩) (τ₂ ⟨m, hm⟩) * ρ ∈ permFiber n (m + 1) τ₂ := by
  simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hτ₁ hτ₂
  set idx : Fin n := ⟨m, hm⟩
  set u := τ₁ idx
  set v := τ₂ idx
  intro ρ hρ
  simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | hjeq
  · have hρj : ρ j = σ j := by rw [hρ j hj, hτ₁ j hjm]
    have hji : j ≠ idx := fun h => by
      have : j.1 = m := congrArg Fin.val h
      omega
    have hne_u : σ j ≠ u := by
      rw [← hτ₁ j hjm]
      exact fun h => hji (τ₁.injective h)
    have hne_v : σ j ≠ v := by
      rw [← hτ₂ j hjm]
      exact fun h => hji (τ₂.injective h)
    change Equiv.swap u v (ρ j) = τ₂ j
    rw [hρj, Equiv.swap_apply_of_ne_of_ne hne_u hne_v, hτ₂ j hjm]
  · have hjidx : j = idx := Fin.ext hjeq
    rw [hjidx]
    have hρi : ρ idx = u := hρ idx (Nat.lt_succ_self m)
    change Equiv.swap u v (ρ idx) = v
    rw [hρi, Equiv.swap_apply_left]

private lemma mart_succ_osc {n m : ℕ} (hm : m < n) (F : Equiv.Perm (Fin n) → ℝ) (L : ℝ)
    (hlip : ∀ (σ : Equiv.Perm (Fin n)) (u v : Fin n), |F (Equiv.swap u v * σ) - F σ| ≤ L)
    (σ : Equiv.Perm (Fin n)) {τ₁ τ₂ : Equiv.Perm (Fin n)}
    (hτ₁ : τ₁ ∈ permFiber n m σ) (hτ₂ : τ₂ ∈ permFiber n m σ) :
    mart n F (m + 1) τ₁ - mart n F (m + 1) τ₂ ≤ L := by
  set idx : Fin n := ⟨m, hm⟩
  set u := τ₁ idx
  set v := τ₂ idx
  let ψ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun ρ => Equiv.swap u v * ρ
  have hmaps₁ : ∀ ρ ∈ permFiber n (m + 1) τ₁, ψ ρ ∈ permFiber n (m + 1) τ₂ :=
    permFiber_succ_swap_maps hm hτ₁ hτ₂
  have hmaps₂ : ∀ ρ ∈ permFiber n (m + 1) τ₂, ψ ρ ∈ permFiber n (m + 1) τ₁ := by
    intro ρ hρ
    have := permFiber_succ_swap_maps hm hτ₂ hτ₁ ρ hρ
    simpa [ψ, Equiv.swap_comm] using this
  have hinv : ∀ ρ, ψ (ψ ρ) = ρ := by
    intro ρ
    refine Equiv.ext fun x => ?_
    change Equiv.swap u v (Equiv.swap u v (ρ x)) = ρ x
    simp
  have hcard : (permFiber n (m + 1) τ₁).card = (permFiber n (m + 1) τ₂).card := by
    refine Finset.card_bij (fun ρ _ => ψ ρ) hmaps₁ ?_ ?_
    · intro a _ b _ hab
      have := congrArg ψ hab
      simpa [hinv] using this
    · intro b hb
      exact ⟨ψ b, hmaps₂ b hb, hinv b⟩
  have hsum₂ : ∑ ρ ∈ permFiber n (m + 1) τ₂, F ρ =
      ∑ ρ ∈ permFiber n (m + 1) τ₁, F (ψ ρ) := by
    symm
    refine Finset.sum_bij (fun ρ _ => ψ ρ) hmaps₁ ?_ ?_ (fun _ _ => rfl)
    · intro a _ b _ hab
      have := congrArg ψ hab
      simpa [hinv] using this
    · intro b hb
      exact ⟨ψ b, hmaps₂ b hb, hinv b⟩
  have hN_pos : (0 : ℝ) < (permFiber n (m + 1) τ₁).card := by
    exact_mod_cast (permFiber_nonempty n (m + 1) τ₁).card_pos
  have hN_ne : ((permFiber n (m + 1) τ₁).card : ℝ) ≠ 0 := ne_of_gt hN_pos
  dsimp only [mart]
  rw [← hcard, hsum₂, ← sub_div, ← Finset.sum_sub_distrib]
  have hpt : ∀ ρ ∈ permFiber n (m + 1) τ₁, F ρ - F (ψ ρ) ≤ L := by
    intro ρ _
    have h := (abs_le.mp (hlip ρ u v)).1
    dsimp only [ψ]
    linarith
  calc
    (∑ ρ ∈ permFiber n (m + 1) τ₁, (F ρ - F (ψ ρ))) / ((permFiber n (m + 1) τ₁).card : ℝ)
        ≤ (∑ _ρ ∈ permFiber n (m + 1) τ₁, L) / ((permFiber n (m + 1) τ₁).card : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (le_of_lt hN_pos)
    _ = L := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ L hN_ne]

private lemma maurey_step {n m : ℕ} (hm : m < n) (F : Equiv.Perm (Fin n) → ℝ)
    (L lam : ℝ) (hL : 0 ≤ L) (hlam : 0 ≤ lam)
    (hlip : ∀ (σ : Equiv.Perm (Fin n)) (u v : Fin n), |F (Equiv.swap u v * σ) - F σ| ≤ L) :
    ∑ σ : Equiv.Perm (Fin n), Real.exp (lam * mart n F (m + 1) σ) ≤
      Real.exp (lam ^ 2 * L ^ 2 / 8) *
        ∑ σ : Equiv.Perm (Fin n), Real.exp (lam * mart n F m σ) := by
  have hfiber : ∀ σ : Equiv.Perm (Fin n),
      (∑ τ ∈ permFiber n m σ, Real.exp (lam * mart n F (m + 1) τ)) /
        ((permFiber n m σ).card : ℝ) ≤
      Real.exp (lam ^ 2 * L ^ 2 / 8) * Real.exp (lam * mart n F m σ) := by
    intro σ
    let g : Equiv.Perm (Fin n) → ℝ := fun τ => mart n F (m + 1) τ - mart n F m σ
    have hsum0 : ∑ τ ∈ permFiber n m σ, g τ = 0 := by
      have havg : ∑ τ ∈ permFiber n m σ, mart n F (m + 1) τ =
          ∑ τ ∈ permFiber n m σ, F τ := by
        exact sum_fiber_avg (permFiber n m σ) (permFiber n (m + 1)) F
          (fun τ hτ => permFiber_succ_subset hτ)
          (fun τ _ => mem_permFiber_self n (m + 1) τ)
          (fun τ _ ρ hρ => permFiber_eq_of_mem hρ)
      have hN_ne : ((permFiber n m σ).card : ℝ) ≠ 0 := by
        exact_mod_cast (permFiber_nonempty n m σ).card_pos.ne'
      dsimp only [g]
      rw [Finset.sum_sub_distrib, havg, Finset.sum_const, nsmul_eq_mul]
      dsimp only [mart]
      field_simp [hN_ne]
      ring
    have hosc : ∀ τ₁ ∈ permFiber n m σ, ∀ τ₂ ∈ permFiber n m σ, g τ₁ - g τ₂ ≤ L := by
      intro τ₁ hτ₁ τ₂ hτ₂
      have hEq : g τ₁ - g τ₂ = mart n F (m + 1) τ₁ - mart n F (m + 1) τ₂ := by
        dsimp only [g]; ring
      rw [hEq]
      exact mart_succ_osc hm F L hlip σ hτ₁ hτ₂
    have hhoeff := hoeffding_finset_osc (permFiber n m σ) (permFiber_nonempty n m σ)
      g L lam hL hlam hosc hsum0
    have hmul := mul_le_mul_of_nonneg_right hhoeff
      (le_of_lt (Real.exp_pos (lam * mart n F m σ)))
    have hLHS : ((∑ τ ∈ permFiber n m σ, Real.exp (lam * g τ)) /
        ((permFiber n m σ).card : ℝ)) * Real.exp (lam * mart n F m σ) =
        (∑ τ ∈ permFiber n m σ, Real.exp (lam * mart n F (m + 1) τ)) /
        ((permFiber n m σ).card : ℝ) := by
      rw [div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro τ _
      rw [← Real.exp_add]
      dsimp only [g]
      ring_nf
    simpa [hLHS] using hmul
  have hsum_all := Finset.sum_le_sum (s := Finset.univ) fun σ _ => hfiber σ
  have hLHS_all : ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      (∑ τ ∈ permFiber n m σ, Real.exp (lam * mart n F (m + 1) τ)) /
        ((permFiber n m σ).card : ℝ) =
      ∑ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        Real.exp (lam * mart n F (m + 1) τ) := by
    exact sum_fiber_avg Finset.univ (permFiber n m)
      (fun τ => Real.exp (lam * mart n F (m + 1) τ))
      (fun _ _ => Finset.subset_univ _)
      (fun σ _ => mem_permFiber_self n m σ)
      (fun _ _ τ hτ => permFiber_eq_of_mem hτ)
  rw [hLHS_all, ← Finset.mul_sum] at hsum_all
  exact hsum_all

private lemma maurey_mgf {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ)
    (L lam : ℝ) (hL : 0 ≤ L) (hlam : 0 ≤ lam)
    (hlip : ∀ (σ : Equiv.Perm (Fin n)) (u v : Fin n), |F (Equiv.swap u v * σ) - F σ| ≤ L) :
    let μ := (∑ σ : Equiv.Perm (Fin n), F σ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
    ∑ σ : Equiv.Perm (Fin n), Real.exp (lam * (F σ - μ)) ≤
      Real.exp ((n : ℝ) * lam ^ 2 * L ^ 2 / 8) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
  intro μ
  have hind : ∀ m ≤ n,
      ∑ σ : Equiv.Perm (Fin n), Real.exp (lam * mart n F m σ) ≤
        Real.exp ((m : ℝ) * lam ^ 2 * L ^ 2 / 8) *
          ∑ σ : Equiv.Perm (Fin n), Real.exp (lam * mart n F 0 σ) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < n := Nat.lt_of_succ_le hm
      have h1 := maurey_step hm_lt F L lam hL hlam hlip
      have h2 := ih (Nat.le_of_succ_le hm)
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos (lam ^ 2 * L ^ 2 / 8)))
      calc
        ∑ σ : Equiv.Perm (Fin n), Real.exp (lam * mart n F (m + 1) σ)
            ≤ Real.exp (lam ^ 2 * L ^ 2 / 8) *
                ∑ σ : Equiv.Perm (Fin n), Real.exp (lam * mart n F m σ) := h1
        _ ≤ Real.exp (lam ^ 2 * L ^ 2 / 8) *
              (Real.exp ((m : ℝ) * lam ^ 2 * L ^ 2 / 8) *
                ∑ σ : Equiv.Perm (Fin n), Real.exp (lam * mart n F 0 σ)) := h3
        _ = Real.exp (((m + 1 : ℕ) : ℝ) * lam ^ 2 * L ^ 2 / 8) *
              ∑ σ : Equiv.Perm (Fin n), Real.exp (lam * mart n F 0 σ) := by
              rw [← mul_assoc, ← Real.exp_add]
              congr 2
              push_cast
              ring
  have hfull := hind n le_rfl
  have hm_n : ∀ σ : Equiv.Perm (Fin n), mart n F n σ = F σ := by
    intro σ
    simp [mart, permFiber_self_len]
  have hm_0 : ∀ σ : Equiv.Perm (Fin n), mart n F 0 σ = μ := by
    intro σ
    simp [mart, permFiber_zero, μ]
  have hfull' : ∑ σ : Equiv.Perm (Fin n), Real.exp (lam * F σ) ≤
      Real.exp ((n : ℝ) * lam ^ 2 * L ^ 2 / 8) *
        ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * Real.exp (lam * μ)) := by
    have hL1 : ∑ σ : Equiv.Perm (Fin n), Real.exp (lam * mart n F n σ) =
        ∑ σ : Equiv.Perm (Fin n), Real.exp (lam * F σ) :=
      Finset.sum_congr rfl fun σ _ => by rw [hm_n σ]
    have hR1 : ∑ σ : Equiv.Perm (Fin n), Real.exp (lam * mart n F 0 σ) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * Real.exp (lam * μ) := by
      rw [Finset.sum_congr rfl fun σ _ => by rw [hm_0 σ], Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    rw [hL1, hR1] at hfull
    exact hfull
  have hmul := mul_le_mul_of_nonneg_right hfull' (le_of_lt (Real.exp_pos (-(lam * μ))))
  have hLHS : (∑ σ : Equiv.Perm (Fin n), Real.exp (lam * F σ)) * Real.exp (-(lam * μ)) =
      ∑ σ : Equiv.Perm (Fin n), Real.exp (lam * (F σ - μ)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Real.exp_add]
    ring_nf
  have hRHS : Real.exp ((n : ℝ) * lam ^ 2 * L ^ 2 / 8) *
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * Real.exp (lam * μ)) *
      Real.exp (-(lam * μ)) =
      Real.exp ((n : ℝ) * lam ^ 2 * L ^ 2 / 8) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    have : Real.exp (lam * μ) * Real.exp (-(lam * μ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      Real.exp ((n : ℝ) * lam ^ 2 * L ^ 2 / 8) *
          ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * Real.exp (lam * μ)) *
          Real.exp (-(lam * μ))
          = Real.exp ((n : ℝ) * lam ^ 2 * L ^ 2 / 8) *
              (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
              (Real.exp (lam * μ) * Real.exp (-(lam * μ))) := by ring
      _ = Real.exp ((n : ℝ) * lam ^ 2 * L ^ 2 / 8) *
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by rw [this, mul_one]
  simpa [hLHS, hRHS] using hmul

/-! ### Step 3: Pushforward from `Equiv.Perm (Fin n)` to `OMA.S_mo_468656.strings n k` -/

private def subsetOfPerm (n k : ℕ) (σ : Equiv.Perm (Fin n)) : Finset ℕ :=
  (Finset.univ.filter fun i : Fin n => (σ i).1 < k).image Fin.val

private lemma subsetOfPerm_mem_strings {n k : ℕ} (hk : k ≤ n) (σ : Equiv.Perm (Fin n)) :
    subsetOfPerm n k σ ∈ OMA.S_mo_468656.strings n k := by
  simp only [OMA.S_mo_468656.strings, Finset.mem_powersetCard]
  constructor
  · intro x hx
    simp only [subsetOfPerm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr i.2
  · rw [subsetOfPerm, Finset.card_image_of_injective _ Fin.val_injective]
    have hcard : (Finset.univ.filter fun i : Fin n => (σ i).1 < k).card =
        (Finset.range k).card := by
      refine Finset.card_bij (fun i _ => (σ i).1) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro a _ b _ hab
        exact σ.injective (Fin.ext hab)
      · intro b hb
        have hbk : b < k := Finset.mem_range.mp hb
        refine ⟨σ⁻¹ ⟨b, lt_of_lt_of_le hbk hk⟩, ?_, ?_⟩
        · simp [hbk]
        · simp
    rw [hcard, Finset.card_range]

private lemma card_preimage_eq {n k : ℕ} {s₁ s₂ : Finset ℕ}
    (hs₁ : s₁ ∈ OMA.S_mo_468656.strings n k)
    (hs₂ : s₂ ∈ OMA.S_mo_468656.strings n k) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => subsetOfPerm n k σ = s₁).card =
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => subsetOfPerm n k σ = s₂).card := by
  simp only [OMA.S_mo_468656.strings, Finset.mem_powersetCard] at hs₁ hs₂
  let t₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 ∈ s₁
  let t₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 ∈ s₂
  have ht₁_card : t₁.card = k := by
    rw [← hs₁.2]
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      simpa [t₁] using hi
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro b hb
      have hbn : b < n := Finset.mem_range.mp (hs₁.1 hb)
      exact ⟨⟨b, hbn⟩, by simpa [t₁] using hb, rfl⟩
  have ht₂_card : t₂.card = k := by
    rw [← hs₂.2]
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      simpa [t₂] using hi
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro b hb
      have hbn : b < n := Finset.mem_range.mp (hs₂.1 hb)
      exact ⟨⟨b, hbn⟩, by simpa [t₂] using hb, rfl⟩
  have hc₁ : Fintype.card {i : Fin n // i ∈ t₁} = Fintype.card {i : Fin n // i ∈ t₂} := by
    simp [Fintype.card_coe, ht₁_card, ht₂_card]
  have hc₂ : Fintype.card {i : Fin n // i ∉ t₁} = Fintype.card {i : Fin n // i ∉ t₂} := by
    have h1 : Fintype.card {i : Fin n // i ∉ t₁} = t₁ᶜ.card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩,
        fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩, fun _ => rfl, fun _ => rfl⟩
    have h2 : Fintype.card {i : Fin n // i ∉ t₂} = t₂ᶜ.card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩,
        fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [h1, h2, Finset.card_compl, Finset.card_compl, ht₁_card, ht₂_card]
  let e₁ : {i : Fin n // i ∈ t₁} ≃ {i : Fin n // i ∈ t₂} := Fintype.equivOfCardEq hc₁
  let e₂ : {i : Fin n // i ∉ t₁} ≃ {i : Fin n // i ∉ t₂} := Fintype.equivOfCardEq hc₂
  let π : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ t₁)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ t₂)))
  have hπ_mem : ∀ i : Fin n, (π i).1 ∈ s₂ ↔ i.1 ∈ s₁ := by
    intro i
    by_cases hi : i ∈ t₁
    · have his₁ : i.1 ∈ s₁ := by simpa [t₁] using hi
      have hπi : π i = (e₁ ⟨i, hi⟩).1 := by
        simp [π, Equiv.sumCompl_symm_apply_of_pos hi]
      have hπt₂ : π i ∈ t₂ := by rw [hπi]; exact (e₁ ⟨i, hi⟩).2
      have hπs₂ : (π i).1 ∈ s₂ := by simpa [t₂] using hπt₂
      simp [his₁, hπs₂]
    · have his₁ : i.1 ∉ s₁ := by simpa [t₁] using hi
      have hπi : π i = (e₂ ⟨i, hi⟩).1 := by
        simp [π, Equiv.sumCompl_symm_apply_of_neg hi]
      have hπt₂ : π i ∉ t₂ := by rw [hπi]; exact (e₂ ⟨i, hi⟩).2
      have hπs₂ : (π i).1 ∉ s₂ := by simpa [t₂] using hπt₂
      simp [his₁, hπs₂]
  have hmaps : ∀ σ : Equiv.Perm (Fin n),
      subsetOfPerm n k σ = s₁ → subsetOfPerm n k (σ * π⁻¹) = s₂ := by
    intro σ hσ
    ext x
    simp only [subsetOfPerm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hmem1 : (π⁻¹ j).1 ∈ subsetOfPerm n k σ := by
        simp only [subsetOfPerm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨π⁻¹ j, hj, rfl⟩
      rw [hσ] at hmem1
      have h := (hπ_mem (π⁻¹ j)).mpr hmem1
      simpa using h
    · intro hx
      have hxn : x < n := Finset.mem_range.mp (hs₂.1 hx)
      refine ⟨⟨x, hxn⟩, ?_, rfl⟩
      have h1 : (π (π⁻¹ ⟨x, hxn⟩)).1 ∈ s₂ := by simpa using hx
      have h2 : (π⁻¹ ⟨x, hxn⟩).1 ∈ s₁ := (hπ_mem (π⁻¹ ⟨x, hxn⟩)).mp h1
      rw [← hσ] at h2
      simp only [subsetOfPerm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with ⟨i, hi, heq⟩
      have hi_eq : i = π⁻¹ ⟨x, hxn⟩ := Fin.ext heq
      change (σ (π⁻¹ ⟨x, hxn⟩)).1 < k
      rw [← hi_eq]
      exact hi
  refine Finset.card_bij (fun σ _ => σ * π⁻¹) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact hmaps σ hσ
  · intro a _ b _ hab
    exact mul_right_cancel hab
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨τ * π, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext x
    simp only [subsetOfPerm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hmem2 : (π i).1 ∈ subsetOfPerm n k τ := by
        simp only [subsetOfPerm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨π i, hi, rfl⟩
      rw [hτ] at hmem2
      exact (hπ_mem i).mp hmem2
    · intro hx
      have hxn : x < n := Finset.mem_range.mp (hs₁.1 hx)
      refine ⟨⟨x, hxn⟩, ?_, rfl⟩
      have h2 : (π ⟨x, hxn⟩).1 ∈ s₂ := (hπ_mem ⟨x, hxn⟩).mpr hx
      rw [← hτ] at h2
      simp only [subsetOfPerm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with ⟨j, hj, heq⟩
      have hj_eq : j = π ⟨x, hxn⟩ := Fin.ext heq
      change (τ (π ⟨x, hxn⟩)).1 < k
      rw [← hj_eq]
      exact hj

private lemma perm_avg_eq_strings_avg {n k : ℕ} (hk : k ≤ n) (h : Finset ℕ → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), h (subsetOfPerm n k σ)) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
    (∑ s ∈ OMA.S_mo_468656.strings n k, h s) /
      ((OMA.S_mo_468656.strings n k).card : ℝ) := by
  set Ω := OMA.S_mo_468656.strings n k
  have hs₀ : Finset.range k ∈ Ω := by
    simp only [Ω, OMA.S_mo_468656.strings, Finset.mem_powersetCard, Finset.card_range, and_true]
    exact Finset.range_mono hk
  let c₀ : ℕ :=
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => subsetOfPerm n k σ = Finset.range k).card
  have hsum_eq : ∀ g : Finset ℕ → ℝ,
      ∑ σ : Equiv.Perm (Fin n), g (subsetOfPerm n k σ) =
      (c₀ : ℝ) * ∑ s ∈ Ω, g s := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (g := subsetOfPerm n k) (t := Ω)
      (fun σ _ => subsetOfPerm_mem_strings hk σ)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    have hcongr : ∑ σ ∈ Finset.univ.filter (fun σ => subsetOfPerm n k σ = s),
        g (subsetOfPerm n k σ) =
        ∑ _σ ∈ Finset.univ.filter (fun σ => subsetOfPerm n k σ = s), g s := by
      apply Finset.sum_congr rfl
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rw [hσ]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [card_preimage_eq hs hs₀]
  have hcard_eq : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (c₀ : ℝ) * (Ω.card : ℝ) := by
    have := hsum_eq (fun _ => (1 : ℝ))
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  have hc₀_ne : (c₀ : ℝ) ≠ 0 := by
    intro hc
    rw [hc, zero_mul] at hcard_eq
    linarith
  have hΩ_ne : (Ω.card : ℝ) ≠ 0 := by
    intro hΩ
    rw [hΩ, mul_zero] at hcard_eq
    linarith
  rw [hsum_eq h, hcard_eq]
  field_simp [hc₀_ne, hΩ_ne]

private lemma upperTail_le_of_lip {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (f : Finset ℕ → ℕ) (L : ℝ) (hL : 0 < L)
    (hlip : ∀ (σ : Equiv.Perm (Fin n)) (u v : Fin n),
      |(f (subsetOfPerm n k (Equiv.swap u v * σ)) : ℝ) -
        (f (subsetOfPerm n k σ) : ℝ)| ≤ L)
    (t : ℝ) (ht : 0 ≤ t) :
    OMA.S_mo_468656.upperTail n k f t ≤ Real.exp (-(2 / L ^ 2) * t ^ 2 / (n : ℝ)) := by
  let Ω := OMA.S_mo_468656.strings n k
  let F : Equiv.Perm (Fin n) → ℝ := fun σ => (f (subsetOfPerm n k σ) : ℝ)
  let μ : ℝ := (∑ s ∈ Ω, (f s : ℝ)) / (Ω.card : ℝ)
  have hμ_eq : (∑ σ : Equiv.Perm (Fin n), F σ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = μ :=
    perm_avg_eq_strings_avg hk (fun s => (f s : ℝ))
  have htail_eq : OMA.S_mo_468656.upperTail n k f t =
      (((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => μ + t ≤ F σ).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
    classical
    let ind : Finset ℕ → ℝ := fun s => if μ + t ≤ (f s : ℝ) then 1 else 0
    have havg := perm_avg_eq_strings_avg hk ind
    have hLHS : ∑ σ : Equiv.Perm (Fin n), ind (subsetOfPerm n k σ) =
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => μ + t ≤ F σ).card : ℝ) := by
      simp [ind, F, Finset.sum_boole]
    have hRHS : ∑ s ∈ Ω, ind s =
        ((Ω.filter fun s => μ + t ≤ (f s : ℝ)).card : ℝ) := by
      simp [ind, Finset.sum_boole]
    rw [hLHS, hRHS] at havg
    simpa [OMA.S_mo_468656.upperTail, Ω, μ] using havg.symm
  rw [htail_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL
  set lam : ℝ := 4 * t / ((n : ℝ) * L ^ 2)
  have hlam : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt (mul_pos hn_pos hL2_pos))
  have hmgf := maurey_mgf F L lam (le_of_lt hL) hlam hlip
  dsimp only at hmgf
  rw [hμ_eq] at hmgf
  have hmarkov :
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => μ + t ≤ F σ).card : ℝ) *
        Real.exp (lam * t) ≤
      ∑ σ : Equiv.Perm (Fin n), Real.exp (lam * (F σ - μ)) := by
    calc
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => μ + t ≤ F σ).card : ℝ) *
          Real.exp (lam * t)
          = ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => μ + t ≤ F σ),
              Real.exp (lam * t) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => μ + t ≤ F σ),
              Real.exp (lam * (F σ - μ)) := by
            apply Finset.sum_le_sum
            intro σ hσ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_left (by linarith) hlam
      _ ≤ ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
              Real.exp (lam * (F σ - μ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro σ _ _
            exact le_of_lt (Real.exp_pos _)
  have hcomb : ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => μ + t ≤ F σ).card : ℝ) *
      Real.exp (lam * t) ≤
      Real.exp ((n : ℝ) * lam ^ 2 * L ^ 2 / 8) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    hmarkov.trans hmgf
  have hP_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  have hexp_pos : 0 < Real.exp (lam * t) := Real.exp_pos _
  have hdiv : ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => μ + t ≤ F σ).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      Real.exp ((n : ℝ) * lam ^ 2 * L ^ 2 / 8) / Real.exp (lam * t) := by
    rw [div_le_div_iff₀ hP_pos hexp_pos]
    exact hcomb
  rw [← Real.exp_sub] at hdiv
  have hexp_eq : (n : ℝ) * lam ^ 2 * L ^ 2 / 8 - lam * t =
      -(2 / L ^ 2) * t ^ 2 / (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hL_ne : L ≠ 0 := ne_of_gt hL
    dsimp only [lam]
    field_simp [hn_ne, hL_ne]
    ring
  rw [hexp_eq] at hdiv
  exact hdiv

/-! ### Step 4: Left-swap Lipschitz bound `L = 6` for `pairs n` and `triples n` -/

private lemma subsetOfPerm_swap_agree {n k : ℕ} (σ : Equiv.Perm (Fin n)) (u v : Fin n)
    {x : ℕ} (hx1 : x ≠ (σ⁻¹ u).1) (hx2 : x ≠ (σ⁻¹ v).1) :
    x ∈ subsetOfPerm n k (Equiv.swap u v * σ) ↔ x ∈ subsetOfPerm n k σ := by
  simp only [subsetOfPerm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  have hswap : ∀ i : Fin n, i.1 = x → (Equiv.swap u v * σ) i = σ i := by
    intro i hi
    have hiu : σ i ≠ u := by
      intro h
      apply hx1
      rw [← hi]
      have : i = σ⁻¹ u := by simp [← h]
      exact congrArg Fin.val this
    have hiv : σ i ≠ v := by
      intro h
      apply hx2
      rw [← hi]
      have : i = σ⁻¹ v := by simp [← h]
      exact congrArg Fin.val this
    change Equiv.swap u v (σ i) = σ i
    exact Equiv.swap_apply_of_ne_of_ne hiu hiv
  constructor
  · rintro ⟨i, hi, hix⟩
    refine ⟨i, ?_, hix⟩
    rwa [hswap i hix] at hi
  · rintro ⟨i, hi, hix⟩
    refine ⟨i, ?_, hix⟩
    rwa [hswap i hix]

private lemma card_filter_sub_le {n : ℕ} {P Q : ℕ → Prop}
    [DecidablePred P] [DecidablePred Q] (B : Finset ℕ)
    (hagree : ∀ i ∈ Finset.range n, i ∉ B → (P i ↔ Q i)) :
    |(((Finset.range n).filter P).card : ℝ) - (((Finset.range n).filter Q).card : ℝ)| ≤
      (B.card : ℝ) := by
  have h1 : ((Finset.range n).filter P).card ≤ ((Finset.range n).filter Q).card + B.card := by
    have hsub : (Finset.range n).filter P ⊆ ((Finset.range n).filter Q) ∪ B := by
      intro i hi
      simp only [Finset.mem_filter] at hi
      by_cases hiB : i ∈ B
      · exact Finset.mem_union_right _ hiB
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi.1, (hagree i hi.1 hiB).mp hi.2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : ((Finset.range n).filter Q).card ≤ ((Finset.range n).filter P).card + B.card := by
    have hsub : (Finset.range n).filter Q ⊆ ((Finset.range n).filter P) ∪ B := by
      intro i hi
      simp only [Finset.mem_filter] at hi
      by_cases hiB : i ∈ B
      · exact Finset.mem_union_right _ hiB
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi.1, (hagree i hi.1 hiB).mpr hi.2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1' : (((Finset.range n).filter P).card : ℝ) ≤
      (((Finset.range n).filter Q).card : ℝ) + (B.card : ℝ) := by exact_mod_cast h1
  have h2' : (((Finset.range n).filter Q).card : ℝ) ≤
      (((Finset.range n).filter P).card : ℝ) + (B.card : ℝ) := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

private def preShift (n r a : ℕ) : ℕ :=
  (a + n - r % n) % n

private lemma eq_preShift_of_add_mod_eq {n r i a : ℕ} (hn : 0 < n) (hi : i < n)
    (h : (i + r) % n = a) : i = preShift n r a := by
  have hr : r % n < n := Nat.mod_lt r hn
  have hmod : (i + r % n) % n = a := by
    simpa [Nat.add_mod_mod] using h
  dsimp only [preShift]
  by_cases hlt : i + r % n < n
  · have ha : a = i + r % n := by rw [← hmod, Nat.mod_eq_of_lt hlt]
    rw [ha]
    have hsub : i + r % n + n - r % n = i + n := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hlt2 : i + r % n - n < n := by omega
    have ha : a = i + r % n - n := by
      have hge : n ≤ i + r % n := by omega
      rw [← hmod, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    rw [ha]
    have hsub : i + r % n - n + n - r % n = i := by omega
    rw [hsub, Nat.mod_eq_of_lt hi]

private lemma pairs_lip {n k : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (u v : Fin n) :
    |(OMA.S_mo_468656.pairs n (subsetOfPerm n k (Equiv.swap u v * σ)) : ℝ) -
      (OMA.S_mo_468656.pairs n (subsetOfPerm n k σ) : ℝ)| ≤ 6 := by
  set p := (σ⁻¹ u).1
  set q := (σ⁻¹ v).1
  let B : Finset ℕ := {p, q, preShift n 1 p, preShift n 1 q}
  have hB_card : (B.card : ℝ) ≤ 6 := by
    have h4 : B.card ≤ 4 := by
      dsimp only [B]
      calc
        ({p, q, preShift n 1 p, preShift n 1 q} : Finset ℕ).card
            ≤ ({q, preShift n 1 p, preShift n 1 q} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({preShift n 1 p, preShift n 1 q} : Finset ℕ).card + 1 + 1 := by
              gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({preShift n 1 q} : Finset ℕ).card + 1 + 1 + 1 := by
              gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    have : (B.card : ℝ) ≤ 4 := by exact_mod_cast h4
    linarith
  have hagree : ∀ i ∈ Finset.range n, i ∉ B →
      ((i ∈ subsetOfPerm n k (Equiv.swap u v * σ) ∧
          (i + 1) % n ∈ subsetOfPerm n k (Equiv.swap u v * σ)) ↔
        (i ∈ subsetOfPerm n k σ ∧ (i + 1) % n ∈ subsetOfPerm n k σ)) := by
    intro i hi hiB
    have hin : i < n := Finset.mem_range.mp hi
    simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or] at hiB
    have h0 := subsetOfPerm_swap_agree (k := k) σ u v hiB.1 hiB.2.1
    have h1 : (i + 1) % n ≠ p := fun h => hiB.2.2.1 (eq_preShift_of_add_mod_eq hn hin h)
    have h2 : (i + 1) % n ≠ q := fun h => hiB.2.2.2 (eq_preShift_of_add_mod_eq hn hin h)
    have h1_ag := subsetOfPerm_swap_agree (k := k) σ u v h1 h2
    exact and_congr h0 h1_ag
  exact (card_filter_sub_le B hagree).trans hB_card

private lemma triples_lip {n k : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (u v : Fin n) :
    |(OMA.S_mo_468656.triples n (subsetOfPerm n k (Equiv.swap u v * σ)) : ℝ) -
      (OMA.S_mo_468656.triples n (subsetOfPerm n k σ) : ℝ)| ≤ 6 := by
  set p := (σ⁻¹ u).1
  set q := (σ⁻¹ v).1
  let B : Finset ℕ :=
    {p, q, preShift n 1 p, preShift n 1 q, preShift n 2 p, preShift n 2 q}
  have hB_card : (B.card : ℝ) ≤ 6 := by
    have h6 : B.card ≤ 6 := by
      dsimp only [B]
      calc
        ({p, q, preShift n 1 p, preShift n 1 q, preShift n 2 p, preShift n 2 q} : Finset ℕ).card
            ≤ ({q, preShift n 1 p, preShift n 1 q, preShift n 2 p, preShift n 2 q} : Finset ℕ).card + 1 :=
              Finset.card_insert_le _ _
        _ ≤ ({preShift n 1 p, preShift n 1 q, preShift n 2 p, preShift n 2 q} : Finset ℕ).card + 1 + 1 := by
              gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({preShift n 1 q, preShift n 2 p, preShift n 2 q} : Finset ℕ).card + 1 + 1 + 1 := by
              gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({preShift n 2 p, preShift n 2 q} : Finset ℕ).card + 1 + 1 + 1 + 1 := by
              gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({preShift n 2 q} : Finset ℕ).card + 1 + 1 + 1 + 1 + 1 := by
              gcongr; exact Finset.card_insert_le _ _
        _ = 6 := by simp
    exact_mod_cast h6
  have hagree : ∀ i ∈ Finset.range n, i ∉ B →
      ((i ∉ subsetOfPerm n k (Equiv.swap u v * σ) ∧
          (i + 1) % n ∈ subsetOfPerm n k (Equiv.swap u v * σ) ∧
          (i + 2) % n ∈ subsetOfPerm n k (Equiv.swap u v * σ)) ↔
        (i ∉ subsetOfPerm n k σ ∧
          (i + 1) % n ∈ subsetOfPerm n k σ ∧
          (i + 2) % n ∈ subsetOfPerm n k σ)) := by
    intro i hi hiB
    have hin : i < n := Finset.mem_range.mp hi
    simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or] at hiB
    have h0 := subsetOfPerm_swap_agree (k := k) σ u v hiB.1 hiB.2.1
    have h1p : (i + 1) % n ≠ p := fun h => hiB.2.2.1 (eq_preShift_of_add_mod_eq hn hin h)
    have h1q : (i + 1) % n ≠ q := fun h => hiB.2.2.2.1 (eq_preShift_of_add_mod_eq hn hin h)
    have h1_ag := subsetOfPerm_swap_agree (k := k) σ u v h1p h1q
    have h2p : (i + 2) % n ≠ p := fun h => hiB.2.2.2.2.1 (eq_preShift_of_add_mod_eq hn hin h)
    have h2q : (i + 2) % n ≠ q := fun h => hiB.2.2.2.2.2 (eq_preShift_of_add_mod_eq hn hin h)
    have h2_ag := subsetOfPerm_swap_agree (k := k) σ u v h2p h2q
    exact and_congr (not_congr h0) (and_congr h1_ag h2_ag)
  exact (card_filter_sub_le B hagree).trans hB_card

end MO468656

theorem OMA.solution : type_of% @OMA.S_mo_468656.main := by
  refine ⟨1 / 18, by norm_num, ?_⟩
  intro n k hn hk t ht
  have hc : (-(2 / (6 : ℝ) ^ 2)) = -(1 / 18 : ℝ) := by norm_num
  constructor
  · have h := MO468656.upperTail_le_of_lip hn hk (OMA.S_mo_468656.pairs n) 6 (by norm_num)
      (MO468656.pairs_lip hn) t ht
    simpa [hc] using h
  · have h := MO468656.upperTail_le_of_lip hn hk (OMA.S_mo_468656.triples n) 6 (by norm_num)
      (MO468656.triples_lip hn) t ht
    simpa [hc] using h
