import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H1_R1
import Mathlib

namespace OMA.Win
open Real MvPolynomial Set
open scoped NNReal

theorem castLE_succ {i n : ℕ} (h : i + 1 ≤ n + 1) (l : Fin i) :
    (Fin.succ l).castLE h = Fin.succ (l.castLE (Nat.le_of_succ_le_succ h)) := by
  ext
  simp

end OMA.Win

open Real MvPolynomial Set in
open scoped NNReal in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H1_R1.H2 := by
  intro k hk patch window N d x g v hN hg hv
  obtain ⟨w, P, φ, L, hmono, hw, hP, hφ, hsupp, hLip, hLexp, hgdef⟩ := hg
  obtain ⟨c, Lv, hvb, hvs, hvLip, hvexp⟩ := hv
  rw [add_comm 1 d]
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let w' : Fin (d + 1) → ℕ := Fin.cons 1 w
  let P' : (i : Fin (d + 1)) → MvPolynomial (Unit ⊕ Fin i.val) ℝ :=
    Fin.cases (motive := fun i => MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (C (1 / (N : ℝ)) * X (Sum.inl ()) - C c)
      (fun i => rename (Sum.map id Fin.succ) (P i))
  let φ' : (Fin (d + 1) → ℝ) → ℝ := fun y => v (c - y 0) * φ (fun j => y j.succ)
  have hP0 : P' 0 = C (1 / (N : ℝ)) * X (Sum.inl ()) - C c := rfl
  have hPs : ∀ j : Fin d, P' j.succ = rename (Sum.map id Fin.succ) (P j) := fun j => rfl
  have hA0 : ∀ fn : Unit ⊕ Fin (0 : Fin (d + 1)).val → ℝ,
      aeval fn (C (1 / (N : ℝ)) * X (Sum.inl ()) - C c :
        MvPolynomial (Unit ⊕ Fin (0 : Fin (d + 1)).val) ℝ) = 1 / (N : ℝ) * fn (Sum.inl ()) - c := by
    intro fn
    rw [map_sub, map_mul, aeval_C, aeval_C, aeval_X]
    rfl
  let h : ℕ → ℝ := fun t => ∑' z : Fin (d + 1) → ℤ,
    φ' (fun i => (z i : ℝ) - aeval
      (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P' i))
  have hLv0 : (0 : ℝ) ≤ Lv := Lv.coe_nonneg
  have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
  refine ⟨h, ⟨w', P', φ', Lv + L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun t => rfl⟩, ?_⟩
  · -- monotone
    intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact le_refl _
      | succ b => simp only [w', Fin.cons_zero, Fin.cons_succ]; exact (hw b).1
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd hab (by simp)
      | succ b =>
        simp only [w', Fin.cons_succ]
        exact hmono (Fin.succ_le_succ_iff.mp hab)
  · -- weights
    intro i
    induction i using Fin.cases with
    | zero => simp only [w', Fin.cons_zero]; omega
    | succ i => simp only [w', Fin.cons_succ]; exact hw i
  · -- supports of the polynomials
    intro i
    induction i using Fin.cases with
    | zero =>
      rw [hP0]
      refine Submodule.sub_mem _ ?_ ?_
      · rw [C_mul_X_eq_monomial, monomial_mem_restrictSupport]
        left
        rw [Set.mem_setOf_eq, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
        simp [w']
      · rw [C_apply, monomial_mem_restrictSupport]
        left
        rw [Set.mem_setOf_eq, map_zero]
        exact Nat.zero_le _
    | succ i =>
      rw [hPs, mem_restrictSupport_iff]
      intro m hm
      have hinj : Function.Injective (Sum.map id Fin.succ : Unit ⊕ Fin i.val → Unit ⊕ Fin (i.val + 1)) :=
        Sum.map_injective.mpr ⟨Function.injective_id, Fin.succ_injective _⟩
      classical
      rw [Finset.mem_coe, support_rename_of_injective hinj, Finset.mem_image] at hm
      obtain ⟨m0, hm0, rfl⟩ := hm
      have hPi : ((P i).support : Set (Unit ⊕ Fin i.val →₀ ℕ)) ⊆ _ := hP i
      have h0 := hPi (Finset.mem_coe.mpr hm0)
      simp only [Set.mem_setOf_eq] at h0 ⊢
      have e : Finsupp.weight (Sum.elim (fun _ => 1)
            (fun j : Fin (i.succ : Fin (d + 1)).val => w' (j.castLE (i.succ).isLt.le)))
            (Finsupp.mapDomain (Sum.map id Fin.succ) m0) =
          Finsupp.weight (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m0 := by
        rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index]
        · refine Finsupp.sum_congr fun a _ => ?_
          rcases a with u | l
          · rfl
          · simp only [Sum.map_inr, Sum.elim_inr]
            rw [OMA.Win.castLE_succ]
            simp only [w', Fin.cons_succ]
        · intro a; simp
        · intro a b1 b2; exact add_smul b1 b2 _
      rw [e]
      simpa only [w', Fin.cons_succ] using h0
  · -- range of the bump
    intro y
    have h1 := hvb (c - y 0)
    have h2 := hφ (fun j => y j.succ)
    exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩
  · -- support of the bump
    intro y hy i
    have hy' := mul_ne_zero_iff.mp hy
    induction i using Fin.cases with
    | zero =>
      have := (hvs _ hy'.1).2.2
      rw [abs_lt] at this
      rw [abs_le]
      constructor <;> linarith [this.1, this.2]
    | succ i => exact hsupp _ hy'.2 i
  · -- Lipschitz
    apply LipschitzWith.of_dist_le_mul
    intro y y'
    have d0 : dist (y 0) (y' 0) ≤ dist y y' := dist_le_pi_dist y y' 0
    have dt : dist (fun j : Fin d => y j.succ) (fun j : Fin d => y' j.succ) ≤ dist y y' :=
      (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist y y' j.succ
    have a1 := hvLip.dist_le_mul (c - y 0) (c - y' 0)
    have a2 := hLip.dist_le_mul (fun j : Fin d => y j.succ) (fun j : Fin d => y' j.succ)
    have e1 : dist (c - y 0) (c - y' 0) = dist (y 0) (y' 0) := by
      rw [Real.dist_eq, Real.dist_eq, show c - y 0 - (c - y' 0) = -(y 0 - y' 0) by ring, abs_neg]
    rw [e1] at a1
    rw [Real.dist_eq] at a1 a2 ⊢
    have b1 := hvb (c - y' 0)
    have b2 := hφ (fun j : Fin d => y j.succ)
    have hdn : 0 ≤ dist y y' := dist_nonneg
    have key : v (c - y 0) * φ (fun j => y j.succ) - v (c - y' 0) * φ (fun j => y' j.succ) =
        (v (c - y 0) - v (c - y' 0)) * φ (fun j => y j.succ) +
          v (c - y' 0) * (φ (fun j => y j.succ) - φ (fun j => y' j.succ)) := by ring
    show |v (c - y 0) * φ (fun j => y j.succ) - v (c - y' 0) * φ (fun j => y' j.succ)| ≤
      ((Lv + L : ℝ≥0) : ℝ) * dist y y'
    rw [key]
    push_cast
    calc |(v (c - y 0) - v (c - y' 0)) * φ (fun j => y j.succ) +
          v (c - y' 0) * (φ (fun j => y j.succ) - φ (fun j => y' j.succ))|
        ≤ |(v (c - y 0) - v (c - y' 0)) * φ (fun j => y j.succ)| +
          |v (c - y' 0) * (φ (fun j => y j.succ) - φ (fun j => y' j.succ))| := abs_add_le _ _
      _ = |v (c - y 0) - v (c - y' 0)| * φ (fun j => y j.succ) +
          v (c - y' 0) * |φ (fun j => y j.succ) - φ (fun j => y' j.succ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg b2.1, abs_of_nonneg b1.1]
      _ ≤ (Lv : ℝ) * dist (y 0) (y' 0) * 1 + 1 * ((L : ℝ) * dist (fun j : Fin d => y j.succ)
            (fun j : Fin d => y' j.succ)) := by
          have t1 : |v (c - y 0) - v (c - y' 0)| * φ (fun j => y j.succ) ≤
              (Lv : ℝ) * dist (y 0) (y' 0) * 1 :=
            mul_le_mul a1 b2.2 b2.1 (mul_nonneg hLv0 dist_nonneg)
          have t2 : v (c - y' 0) * |φ (fun j => y j.succ) - φ (fun j => y' j.succ)| ≤
              1 * ((L : ℝ) * dist (fun j : Fin d => y j.succ) (fun j : Fin d => y' j.succ)) :=
            mul_le_mul b1.2 a2 (abs_nonneg _) (by norm_num)
          exact add_le_add t1 t2
      _ ≤ ((Lv : ℝ) + L) * dist y y' := by nlinarith
  · -- Lipschitz constant budget
    have e : (2 * x + 1 - ((d + 1 : ℕ) : ℝ)) = x + (x - d) := by push_cast; ring
    rw [e, Real.exp_add]
    push_cast
    nlinarith [mul_nonneg hLv0 hL0]
  · -- values on the interval
    intro i hi
    have hiR : ((i : ℝ)) / N < 1 := by
      rw [div_lt_one hNR]; exact_mod_cast hi
    have hi0 : 0 ≤ (i : ℝ) / N := by positivity
    set Φ : (Fin d → ℤ) → ℝ := fun z => φ (fun j => (z j : ℝ) - aeval
      (Sum.elim (fun _ => (i : ℝ)) (fun l : Fin j.val => (z (l.castLE j.isLt.le) : ℝ))) (P j)) with hΦ
    set F : (Fin (d + 1) → ℤ) → ℝ := fun z => φ' (fun j => (z j : ℝ) - aeval
      (Sum.elim (fun _ => (i : ℝ)) (fun l : Fin j.val => (z (l.castLE j.isLt.le) : ℝ))) (P' j)) with hF
    have hFz : ∀ z : Fin (d + 1) → ℤ, F z = v ((i : ℝ) / N - z 0) * Φ (fun j => z j.succ) := by
      intro z
      simp only [hF, hΦ, φ']
      congr 1
      · congr 1
        rw [hP0, hA0]
        simp only [Sum.elim_inl]
        ring
      · congr 1
        funext j
        rw [hPs, aeval_rename]
        congr 2
        refine congrArg _ ?_
        funext a
        rcases a with u | l
        · rfl
        · simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr]
          rw [OMA.Win.castLE_succ]
    have hzero : ∀ z : Fin (d + 1) → ℤ, F z ≠ 0 → z 0 = 0 := by
      intro z hz
      rw [hFz] at hz
      have := (hvs _ (mul_ne_zero_iff.mp hz).1)
      have h1 : ((z 0 : ℤ) : ℝ) < 1 := by linarith [this.1]
      have h2 : (-1 : ℝ) < ((z 0 : ℤ) : ℝ) := by linarith [this.2.1]
      have h1' : z 0 < 1 := by exact_mod_cast h1
      have h2' : -1 < z 0 := by exact_mod_cast h2
      omega
    have hinj : Function.Injective (fun z : Fin d → ℤ => (Fin.cons 0 z : Fin (d + 1) → ℤ)) :=
      Fin.cons_right_injective (α := fun _ => ℤ) 0
    have hsub : Function.support F ⊆ Set.range (fun z : Fin d → ℤ => (Fin.cons 0 z : Fin (d + 1) → ℤ)) := by
      intro z hz
      refine ⟨fun j => z j.succ, ?_⟩
      have h0 := hzero z hz
      funext j
      induction j using Fin.cases with
      | zero => simp [h0]
      | succ j => simp
    have hts := hinj.tsum_eq hsub
    show ∑' z : Fin (d + 1) → ℤ, F z = v ((i : ℝ) / N) * g i
    rw [← hts, hgdef i]
    have hterm : ∀ z : Fin d → ℤ, F (Fin.cons 0 z) = v ((i : ℝ) / N) * Φ z := by
      intro z
      rw [hFz]
      simp
    simp_rw [hterm]
    rw [tsum_mul_left]
