import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.Absorb
open Real MvPolynomial Set
open scoped NNReal BigOperators

theorem P0_mem (a c : ℝ) (W : Unit ⊕ Fin 0 → ℕ) (B : ℕ) (hW : W (Sum.inl ()) ≤ B) :
    (C a * X (Sum.inl ()) - C c : MvPolynomial (Unit ⊕ Fin 0) ℝ) ∈
      restrictSupport ℝ {m | Finsupp.weight W m ≤ B} := by
  refine Submodule.sub_mem _ ?_ ?_
  · rw [C_mul_X_eq_monomial, mem_restrictSupport_iff]
    intro m hm
    have hm' := support_monomial_subset (Finset.mem_coe.mp hm)
    rw [Finset.mem_singleton] at hm'
    subst hm'
    show Finsupp.weight W _ ≤ B
    rw [Finsupp.weight_single]
    simpa using hW
  · rw [C_apply, mem_restrictSupport_iff]
    intro m hm
    have hm' := support_monomial_subset (Finset.mem_coe.mp hm)
    rw [Finset.mem_singleton] at hm'
    subst hm'
    show Finsupp.weight W _ ≤ B
    rw [map_zero]
    exact Nat.zero_le _

theorem aeval_P0 (a c : ℝ) (f : Unit ⊕ Fin 0 → ℝ) :
    aeval f (C a * X (Sum.inl ()) - C c : MvPolynomial (Unit ⊕ Fin 0) ℝ) = a * f (Sum.inl ()) - c := by
  simp

set_option maxHeartbeats 1600000 in
theorem absorb (k : ℕ) (hk : 4 ≤ k) (N d : ℕ) (x : ℝ) (g : ℕ → ℝ) (v : ℝ → ℝ) (hN : 0 < N)
    (hp : ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+2 ≤ exp (x - d) ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
    (hw : ∃ (c : ℝ) (L : ℝ≥0), (∀ t, 0 ≤ v t ∧ v t ≤ 1) ∧
      (∀ t, v t ≠ 0 → 0 < t ∧ t < 1 ∧ |t-c| < 1/4) ∧
      LipschitzWith L v ∧ (L:ℝ)+2 ≤ exp x) :
    ∃ h : ℕ → ℝ,
      (∃ (w : Fin (d+1) → ℕ) (P : (i : Fin (d+1)) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin (d+1) → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+2 ≤ exp ((2*x+1) - ((d+1 : ℕ) : ℝ)) ∧ ∀ t, h t = ∑' z : Fin (d+1) → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i))) ∧
      ∀ i < N, h i = v ((i:ℝ)/N) * g i := by
  classical
  obtain ⟨w, P, φ, L, hmono, hw12, hP, hφ01, hφsupp, hφlip, hLexp, hg⟩ := hp
  obtain ⟨c, Lv, hv01, hvsupp, hvlip, hLv⟩ := hw
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let w' : Fin (d+1) → ℕ := Fin.cons 1 w
  let P' : (i : Fin (d+1)) → MvPolynomial (Unit ⊕ Fin i.val) ℝ :=
    Fin.cases (motive := fun i => MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (C (1/(N:ℝ)) * X (Sum.inl ()) - C c)
      (fun i => rename (Sum.map id Fin.succ) (P i))
  let φ' : (Fin (d+1) → ℝ) → ℝ := fun y => v (c - y 0) * φ (fun i => y i.succ)
  refine ⟨fun t => ∑' z : Fin (d+1) → ℤ,
        φ' (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P' i)),
    ⟨w', P', φ', Lv + L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun t => rfl⟩, ?_⟩
  · -- monotone
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact le_rfl
      | succ j =>
        show (Fin.cons 1 w : Fin (d+1) → ℕ) 0 ≤ (Fin.cons 1 w : Fin (d+1) → ℕ) j.succ
        rw [Fin.cons_zero, Fin.cons_succ]
        exact (hw12 j).1
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (by simp [Fin.le_def])
      | succ j =>
        show (Fin.cons 1 w : Fin (d+1) → ℕ) i.succ ≤ (Fin.cons 1 w : Fin (d+1) → ℕ) j.succ
        rw [Fin.cons_succ, Fin.cons_succ]
        exact hmono (Fin.succ_le_succ_iff.mp hij)
  · intro i
    induction i using Fin.cases with
    | zero =>
      show 1 ≤ (Fin.cons 1 w : Fin (d+1) → ℕ) 0 ∧ (Fin.cons 1 w : Fin (d+1) → ℕ) 0 ≤ k - 2
      rw [Fin.cons_zero]
      omega
    | succ i =>
      show 1 ≤ (Fin.cons 1 w : Fin (d+1) → ℕ) i.succ ∧ (Fin.cons 1 w : Fin (d+1) → ℕ) i.succ ≤ k - 2
      rw [Fin.cons_succ]
      exact hw12 i
  · -- restrictSupport
    intro i
    induction i using Fin.cases with
    | zero =>
      refine P0_mem (1/(N:ℝ)) c _ _ ?_
      show (1 : ℕ) ≤ (Fin.cons 1 w : Fin (d+1) → ℕ) 0
      rw [Fin.cons_zero]
    | succ i =>
      show (rename (Sum.map id Fin.succ) (P i) : MvPolynomial (Unit ⊕ Fin (i.val + 1)) ℝ) ∈ _
      rw [mem_restrictSupport_iff]
      have hinj : Function.Injective (Sum.map (id : Unit → Unit) (Fin.succ : Fin i.val → Fin (i.val + 1))) :=
        Sum.map_injective.mpr ⟨Function.injective_id, Fin.succ_injective _⟩
      rw [support_rename_of_injective hinj]
      intro m' hm'
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm')
      have h0 := hP i
      rw [mem_restrictSupport_iff] at h0
      have h1 := h0 (Finset.mem_coe.mpr hm)
      show Finsupp.weight _ (Finsupp.mapDomain _ m) ≤ (Fin.cons 1 w : Fin (d+1) → ℕ) i.succ
      rw [Fin.cons_succ]
      refine le_trans (le_of_eq ?_) h1
      show (Finsupp.linearCombination ℕ _) (Finsupp.mapDomain _ m) = (Finsupp.linearCombination ℕ _) m
      rw [Finsupp.linearCombination_mapDomain]
      congr 2
      funext s
      rcases s with u | j
      · rfl
      · simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr]
        rw [Fin.castLE_succ]
        exact Fin.cons_succ _ _ _
  · intro y
    have h1 := hv01 (c - y 0)
    have h2 := hφ01 (fun i => y i.succ)
    exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩
  · intro y hy i
    have hy1 : v (c - y 0) ≠ 0 := left_ne_zero_of_mul hy
    have hy2 : φ (fun i => y i.succ) ≠ 0 := right_ne_zero_of_mul hy
    induction i using Fin.cases with
    | zero =>
      have := (hvsupp _ hy1).2.2
      have e : c - y 0 - c = -(y 0) := by ring
      rw [e, abs_neg] at this
      exact this.le
    | succ i => exact hφsupp _ hy2 i
  · -- Lipschitz
    apply LipschitzWith.of_dist_le_mul
    intro y y'
    have h1 : dist (v (c - y 0)) (v (c - y' 0)) ≤ Lv * dist y y' := by
      refine (hvlip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ Lv.coe_nonneg)
      rw [dist_sub_left]
      exact dist_le_pi_dist y y' 0
    have h2 : dist (φ (fun i => y i.succ)) (φ (fun i => y' i.succ)) ≤ L * dist y y' := by
      refine (hφlip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
      exact (dist_pi_le_iff dist_nonneg).mpr (fun i => dist_le_pi_dist y y' i.succ)
    have a1 := hv01 (c - y' 0)
    have a2 := hφ01 (fun i => y i.succ)
    show dist (v (c - y 0) * φ (fun i => y i.succ)) (v (c - y' 0) * φ (fun i => y' i.succ)) ≤ _
    rw [Real.dist_eq] at h1 h2 ⊢
    have e : v (c - y 0) * φ (fun i => y i.succ) - v (c - y' 0) * φ (fun i => y' i.succ) =
        (v (c - y 0) - v (c - y' 0)) * φ (fun i => y i.succ) +
        v (c - y' 0) * (φ (fun i => y i.succ) - φ (fun i => y' i.succ)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg a2.1, abs_of_nonneg a1.1]
    have b1 : |v (c - y 0) - v (c - y' 0)| * φ (fun i => y i.succ) ≤ Lv * dist y y' :=
      (mul_le_of_le_one_right (abs_nonneg _) a2.2).trans h1
    have b2 : v (c - y' 0) * |φ (fun i => y i.succ) - φ (fun i => y' i.succ)| ≤ L * dist y y' :=
      (mul_le_of_le_one_left (abs_nonneg _) a1.2).trans h2
    push_cast
    linarith
  · -- exp bound
    have e : (2*x+1) - ((d+1 : ℕ) : ℝ) = x + (x - d) := by push_cast; ring
    rw [e, exp_add]
    have hLv0 : (0 : ℝ) ≤ Lv := Lv.coe_nonneg
    have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
    push_cast
    nlinarith [mul_le_mul hLv hLexp (by linarith) (by linarith [exp_pos x])]
  · -- value on [0,N)
    intro t ht
    have htr : (0 : ℝ) ≤ (t : ℝ) / N := by positivity
    have htr1 : (t : ℝ) / N < 1 := by
      rw [div_lt_one hNr]
      exact_mod_cast ht
    set F : (Fin d → ℤ) → ℝ := fun z' => φ (fun i => (z' i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z' (j.castLE i.isLt.le) : ℝ))) (P i)) with hF
    have hsummand : ∀ z : Fin (d+1) → ℤ,
        φ' (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P' i)) =
        v ((t:ℝ)/N - (z 0 : ℝ)) * F (fun i => z i.succ) := by
      intro z
      show v (c - ((z 0 : ℝ) - aeval _ (C (1/(N:ℝ)) * X (Sum.inl ()) - C c : MvPolynomial (Unit ⊕ Fin 0) ℝ))) *
        φ (fun i => (z i.succ : ℝ) - aeval _ (rename (Sum.map id Fin.succ) (P i))) = _
      congr 1
      · congr 1
        have e0 := aeval_P0 (1/(N:ℝ)) c (Sum.elim (fun _ : Unit => (t : ℝ))
            (fun j : Fin 0 => (z (j.castLE (Nat.zero_le _)) : ℝ)))
        simp only [Sum.elim_inl] at e0
        refine Eq.trans (congrArg (fun r => c - ((z 0 : ℝ) - r)) e0) ?_
        ring
      · rw [hF]
        simp only
        congr 1
        funext i
        congr 1
        rw [aeval_rename]
        congr 2
        funext s
        rcases s with u | j
        · rfl
        · show ((z ((Fin.succ j).castLE _) : ℤ) : ℝ) = ((z (Fin.succ (j.castLE _)) : ℤ) : ℝ)
          rw [Fin.castLE_succ]
    show (∑' z : Fin (d+1) → ℤ, φ' (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P' i))) =
      v ((t:ℝ)/N) * g t
    simp_rw [hsummand]
    rw [hg t, ← tsum_mul_left]
    rw [← (Fin.consEquiv (fun _ : Fin (d+1) => ℤ)).tsum_eq]
    have hinj : Function.Injective (fun z' : Fin d → ℤ => ((0 : ℤ), z')) := by
      intro a b hab
      exact (Prod.mk.inj hab).2
    rw [← hinj.tsum_eq]
    · refine tsum_congr fun z' => ?_
      show v ((t:ℝ)/N - ((Fin.cons (0:ℤ) z' : Fin (d+1) → ℤ) 0 : ℝ)) *
        F (fun i => (Fin.cons (0:ℤ) z' : Fin (d+1) → ℤ) i.succ) = v ((t:ℝ)/N) * F z'
      simp only [Fin.cons_zero, Fin.cons_succ, Int.cast_zero, sub_zero]
    · intro p hp
      rw [Function.mem_support] at hp
      have hv0 : v ((t:ℝ)/N - ((Fin.cons p.1 p.2 : Fin (d+1) → ℤ) 0 : ℝ)) ≠ 0 := left_ne_zero_of_mul hp
      rw [Fin.cons_zero] at hv0
      obtain ⟨h1, h2, -⟩ := hvsupp _ hv0
      have hp1 : p.1 = 0 := by
        have a1 : (p.1 : ℝ) < 1 := by linarith
        have a2 : (-1 : ℝ) < p.1 := by linarith
        have b1 : p.1 < 1 := by exact_mod_cast a1
        have b2 : -1 < p.1 := by exact_mod_cast a2
        omega
      exact ⟨p.2, Prod.ext hp1.symm rfl⟩

end OMA.Absorb

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro k hk patch window N d x g v hN hp hw
  have h := OMA.Absorb.absorb k hk N d x g v hN hp hw
  rw [show 1 + d = d + 1 from Nat.add_comm 1 d]
  exact h
