import OMAStatements.S_mo_264127
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OMA.R_mo_264127_R1

open intervalIntegral

def H1 : Prop :=
  ∀ (d : ℕ), d = 6 ∨ d = 7 →
  ∀ (f Ψ : ℕ → ℝ → ℝ) (U : ℕ → ℕ → ℝ → ℝ),
    (∀ m, f m 0 = 1) →
    (∀ t, HasDerivAt (f d) (-(d : ℝ) * f d t) t) →
    (∀ m < d, ∀ t, HasDerivAt (f m) (-(m : ℝ) * f m t + (m * (d - m) : ℝ) * (f (m + 1) t - f m t)) t) →
    (∀ m, Ψ m 0 = 1) →
    (∀ t, HasDerivAt (Ψ d) (-(d : ℝ) * Ψ d t) t) →
    (∀ m < d, ∀ t, HasDerivAt (Ψ m) (-(m : ℝ) * Ψ m t + ((d - 1) * (d - m) : ℝ) * (Ψ (m + 1) t - Ψ m t)) t) →
    (∀ m w t, d - 1 ≤ m + w ∨ m = d → U m w t = Ψ m t) →
    (∀ m w, m + w ≤ d - 2 → U m w 0 = 1) →
    (∀ m w, 1 ≤ m → m + w ≤ d - 2 → ∀ t,
      let k := m + w
      let rTot := k * (d - 2) + 2 - m
      let r1 := min (k * (d - m)) rTot
      let r0 := rTot - r1
      HasDerivAt (U m w)
        (-(m : ℝ) * U m w t + (r1 : ℝ) * (U (m + 1) w t - U m w t) + (r0 : ℝ) * (U m (w + 1) t - U m w t)) t) →
    ∀ m, 1 ≤ m → m ≤ d - 2 → ∀ t : ℝ, 0 ≤ t →
      (m : ℝ) * f (m + 1) t ≤ ((m - 1 : ℕ) : ℝ) * U (m + 1) 0 t + U m 1 t

def H2 : Prop :=
  ∀ (d : ℕ), 8 ≤ d →
  ∀ (f : ℕ → ℝ → ℝ),
    (∀ m, f m 0 = 1) →
    (∀ t, HasDerivAt (f d) (-(d : ℝ) * f d t) t) →
    (∀ m < d, ∀ t, HasDerivAt (f m) (-(m : ℝ) * f m t + (m * (d - m) : ℝ) * (f (m + 1) t - f m t)) t) →
    ∃ (V : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ),
      (∀ m, 1 ≤ m → m ≤ d → ∀ r1 e, r1 + e ≤ (d - 1) * (d - m) → ∀ r0, ContinuousOn (V m r1 r0 e) (Set.Ici 0)) ∧
      (∀ r0 t, 0 ≤ t → V d 0 r0 0 t ≤ Real.exp (-(d : ℝ) * t)) ∧
      (∀ m, 1 ≤ m → m ≤ d → ∀ r1 e, r1 + e ≤ (d - 1) * (d - m) → ∀ r0 t, 0 ≤ t → V m r1 (r0 + 1) e t ≤ V m r1 r0 e t) ∧
      (∀ m, 1 ≤ m → m < d → ∀ r1 e, r1 + e ≤ (d - 1) * (d - m) → ∀ r0,
        ∀ (a du w : Fin (d - m) → ℕ),
          (∑ r, a r = r1) → (∑ r, w r = e) →
          (∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1)) →
        ∀ (c : ℕ), (c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e) →
        ∀ t : ℝ, 0 ≤ t →
          let lam : ℝ := ((m + r1 + r0 : ℕ) : ℝ)
          V m r1 r0 e t ≤ Real.exp (-lam * t) +
            ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) *
              ((∑ r : Fin (d - m), (a r : ℝ) * V (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) s) +
               (r0 : ℝ) * V m (r1 + c) (r0 + d - 2 - c) (e - c) s)) ∧
      (∀ r1 e, r1 ≤ d - 1 → r1 + e ≤ (d - 1) * (d - 1) → ∀ t : ℝ, 0 ≤ t → f 1 t ≤ V 1 r1 (d - 1 - r1) e t)

open scoped Classical

/-! ### Section 1: Scalar Linear ODE Utilities (Zero Top-Level `def`s) -/

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s => Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  have h1 : HasDerivAt (fun s => c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  simpa [mul_comm] using h1.exp

private lemma ode_le_of_deriv {lam : ℝ} {f g rf rg : ℝ → ℝ}
    (h0 : g 0 ≤ f 0)
    (hf : ∀ t, HasDerivAt f (-lam * f t + rf t) t)
    (hg : ∀ t, HasDerivAt g (-lam * g t + rg t) t)
    (hr : ∀ t, 0 ≤ t → rg t ≤ rf t) :
    ∀ t, 0 ≤ t → g t ≤ f t := by
  let h : ℝ → ℝ := fun t => Real.exp (lam * t) * (f t - g t)
  have hderiv : ∀ t, HasDerivAt h (Real.exp (lam * t) * (rf t - rg t)) t := by
    intro t
    have hsub : HasDerivAt (fun s => f s - g s) ((-lam * f t + rf t) - (-lam * g t + rg t)) t :=
      (hf t).sub (hg t)
    have hmul := (hasDerivAt_exp_mul lam t).mul hsub
    have heq : lam * Real.exp (lam * t) * (f t - g t) +
        Real.exp (lam * t) * (-lam * f t + rf t - (-lam * g t + rg t)) =
        Real.exp (lam * t) * (rf t - rg t) := by ring
    exact heq ▸ hmul
  have hdiff : Differentiable ℝ h := fun t => (hderiv t).differentiableAt
  have hmono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact hdiff.continuous.continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      rw [(hderiv t).deriv]
      exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (hr t ht0))
  intro t ht
  have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have h0t : h 0 ≤ h t := hmono h0mem ht ht
  have h0nonneg : 0 ≤ h 0 := by
    simp only [h, mul_zero, Real.exp_zero, one_mul]
    linarith
  have htnonneg : 0 ≤ Real.exp (lam * t) * (f t - g t) := le_trans h0nonneg h0t
  have hsub : 0 ≤ f t - g t := nonneg_of_mul_nonneg_right htnonneg (Real.exp_pos _)
  linarith

private lemma ode_unique {lam : ℝ} {f g r : ℝ → ℝ}
    (h0 : f 0 = g 0)
    (hf : ∀ t, HasDerivAt f (-lam * f t + r t) t)
    (hg : ∀ t, HasDerivAt g (-lam * g t + r t) t) :
    ∀ t, f t = g t := by
  let h : ℝ → ℝ := fun t => Real.exp (lam * t) * (f t - g t)
  have hderiv : ∀ t, HasDerivAt h 0 t := by
    intro t
    have hsub : HasDerivAt (fun s => f s - g s) ((-lam * f t + r t) - (-lam * g t + r t)) t :=
      (hf t).sub (hg t)
    have hmul := (hasDerivAt_exp_mul lam t).mul hsub
    have heq : lam * Real.exp (lam * t) * (f t - g t) +
        Real.exp (lam * t) * (-lam * f t + r t - (-lam * g t + r t)) = 0 := by ring
    exact heq ▸ hmul
  have hconst := is_const_of_deriv_eq_zero
    (fun t => (hderiv t).differentiableAt)
    (fun t => (hderiv t).deriv)
  intro t
  have ht := hconst t 0
  have h0eq : h 0 = 0 := by simp [h, h0]
  rw [h0eq] at ht
  have hfg : f t - g t = 0 := (mul_eq_zero.mp ht).resolve_left (ne_of_gt (Real.exp_pos _))
  linarith

private lemma ode_eq_integral {lam : ℝ} {f r : ℝ → ℝ}
    (h0 : f 0 = 1)
    (hf : ∀ t, HasDerivAt f (-lam * f t + r t) t)
    (hr : Continuous r) :
    ∀ t, f t = Real.exp (-lam * t) + ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * r s := by
  intro t
  have hderiv : ∀ s, HasDerivAt (fun x => Real.exp (lam * x) * f x) (Real.exp (lam * s) * r s) s := by
    intro s
    have hmul := (hasDerivAt_exp_mul lam s).mul (hf s)
    have heq : lam * Real.exp (lam * s) * f s + Real.exp (lam * s) * (-lam * f s + r s) =
        Real.exp (lam * s) * r s := by ring
    exact heq ▸ hmul
  have hint : IntervalIntegrable (fun s => Real.exp (lam * s) * r s) MeasureTheory.volume 0 t :=
    ((continuous_const.mul continuous_id).rexp.mul hr).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) hint
  simp only [mul_zero, Real.exp_zero, one_mul, h0] at hftc
  have hmul : Real.exp (-lam * t) * (Real.exp (lam * t) * f t) =
      Real.exp (-lam * t) * (1 + ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * r s) := by
    congr 1
    linarith
  have hleft : Real.exp (-lam * t) * (Real.exp (lam * t) * f t) = f t := by
    rw [← mul_assoc, ← Real.exp_add]
    simp
  rw [hleft, mul_add, mul_one, ← intervalIntegral.integral_const_mul] at hmul
  rw [hmul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma exists_scalar_ode (lam : ℝ) (r : ℝ → ℝ) (hr : Continuous r) :
    ∃ y : ℝ → ℝ, Continuous y ∧ y 0 = 1 ∧ ∀ t, HasDerivAt y (-lam * y t + r t) t := by
  let g : ℝ → ℝ := fun s => Real.exp (lam * s) * r s
  have hg : Continuous g := (continuous_const.mul continuous_id).rexp.mul hr
  let y : ℝ → ℝ := fun t => Real.exp (-lam * t) * (1 + ∫ s in (0 : ℝ)..t, g s)
  have hyderiv : ∀ t, HasDerivAt y (-lam * y t + r t) t := by
    intro t
    have hi : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, g s) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    have h1i : HasDerivAt (fun u => 1 + ∫ s in (0 : ℝ)..u, g s) (g t) t := by
      simpa using hi.const_add 1
    have hmul := (hasDerivAt_exp_mul (-lam) t).mul h1i
    have heq : -lam * Real.exp (-lam * t) * (1 + ∫ s in (0 : ℝ)..t, g s) +
        Real.exp (-lam * t) * g t = -lam * y t + r t := by
      simp only [y, g]
      have hexp : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
        rw [← Real.exp_add]
        simp
      calc
        -lam * Real.exp (-lam * t) * (1 + ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * r s) +
            Real.exp (-lam * t) * (Real.exp (lam * t) * r t)
            = -lam * Real.exp (-lam * t) * (1 + ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * r s) +
                (Real.exp (-lam * t) * Real.exp (lam * t)) * r t := by ring
        _ = -lam * (Real.exp (-lam * t) * (1 + ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * r s)) + r t := by
            rw [hexp]; ring
    exact heq ▸ hmul
  have hydiff : Differentiable ℝ y := fun t => (hyderiv t).differentiableAt
  refine ⟨y, hydiff.continuous, ?_, hyderiv⟩
  simp [y, intervalIntegral.integral_same]

private lemma exists_ode_f (d : ℕ) :
    ∃ f : ℕ → ℝ → ℝ,
      (∀ m, Continuous (f m)) ∧
      (∀ m, f m 0 = 1) ∧
      (∀ t, HasDerivAt (f d) (-(d : ℝ) * f d t) t) ∧
      (∀ m < d, ∀ t, HasDerivAt (f m) (-(m : ℝ) * f m t + (m * (d - m) : ℝ) * (f (m + 1) t - f m t)) t) := by
  have hrec : ∀ k ≤ d, ∃ f : ℕ → ℝ → ℝ,
      (∀ m, Continuous (f m)) ∧
      (∀ m, f m 0 = 1) ∧
      (∀ t, HasDerivAt (f d) (-(d : ℝ) * f d t) t) ∧
      (∀ m, d - k ≤ m → m < d → ∀ t,
        HasDerivAt (f m) (-(m : ℝ) * f m t + (m * (d - m) : ℝ) * (f (m + 1) t - f m t)) t) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ t => Real.exp (-(d : ℝ) * t), ?_, ?_, ?_, ?_⟩
      · intro _; exact (continuous_const.mul continuous_id).rexp
      · intro _; simp
      · intro t; exact hasDerivAt_exp_mul (-(d : ℝ)) t
      · intro m hm1 hm2; omega
    | succ k ih =>
      intro hk
      obtain ⟨f, hfc, hf0, hfd, hfm⟩ := ih (Nat.le_of_succ_le hk)
      let m0 : ℕ := d - (k + 1)
      have hm0lt : m0 < d := by omega
      let lam : ℝ := (m0 : ℝ) + (m0 * (d - m0) : ℝ)
      let r : ℝ → ℝ := fun t => (m0 * (d - m0) : ℝ) * f (m0 + 1) t
      obtain ⟨y, hyc, hy0, hyd⟩ := exists_scalar_ode lam r (continuous_const.mul (hfc (m0 + 1)))
      refine ⟨fun m => if m = m0 then y else f m, ?_, ?_, ?_, ?_⟩
      · intro m; dsimp only; split_ifs; exact hyc; exact hfc m
      · intro m; dsimp only; split_ifs; exact hy0; exact hf0 m
      · intro t
        have hne : d ≠ m0 := by omega
        simpa [hne] using hfd t
      · intro m hm1 hm2 t
        by_cases hmeq : m = m0
        · subst hmeq
          have hne : m0 + 1 ≠ m0 := by omega
          simp only [↓reduceIte, hne]
          convert hyd t using 1
          simp only [lam, r]
          ring
        · have hmgt : d - k ≤ m := by omega
          have hne1 : m + 1 ≠ m0 := by omega
          simpa [hmeq, hne1] using hfm m hmgt hm2 t
  obtain ⟨f, hfc, hf0, hfd, hfm⟩ := hrec d le_rfl
  exact ⟨f, hfc, hf0, hfd, fun m hm => hfm m (by omega) hm⟩

private lemma exists_ode_Psi (d : ℕ) :
    ∃ Ψ : ℕ → ℝ → ℝ,
      (∀ m, Continuous (Ψ m)) ∧
      (∀ m, Ψ m 0 = 1) ∧
      (∀ t, HasDerivAt (Ψ d) (-(d : ℝ) * Ψ d t) t) ∧
      (∀ m < d, ∀ t, HasDerivAt (Ψ m) (-(m : ℝ) * Ψ m t + ((d - 1) * (d - m) : ℝ) * (Ψ (m + 1) t - Ψ m t)) t) := by
  have hrec : ∀ k ≤ d, ∃ Ψ : ℕ → ℝ → ℝ,
      (∀ m, Continuous (Ψ m)) ∧
      (∀ m, Ψ m 0 = 1) ∧
      (∀ t, HasDerivAt (Ψ d) (-(d : ℝ) * Ψ d t) t) ∧
      (∀ m, d - k ≤ m → m < d → ∀ t,
        HasDerivAt (Ψ m) (-(m : ℝ) * Ψ m t + ((d - 1) * (d - m) : ℝ) * (Ψ (m + 1) t - Ψ m t)) t) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ t => Real.exp (-(d : ℝ) * t), ?_, ?_, ?_, ?_⟩
      · intro _; exact (continuous_const.mul continuous_id).rexp
      · intro _; simp
      · intro t; exact hasDerivAt_exp_mul (-(d : ℝ)) t
      · intro m hm1 hm2; omega
    | succ k ih =>
      intro hk
      obtain ⟨Ψ, hΨc, hΨ0, hΨd, hΨm⟩ := ih (Nat.le_of_succ_le hk)
      let m0 : ℕ := d - (k + 1)
      have hm0lt : m0 < d := by omega
      let lam : ℝ := (m0 : ℝ) + ((d - 1) * (d - m0) : ℝ)
      let r : ℝ → ℝ := fun t => ((d - 1) * (d - m0) : ℝ) * Ψ (m0 + 1) t
      obtain ⟨y, hyc, hy0, hyd⟩ := exists_scalar_ode lam r (continuous_const.mul (hΨc (m0 + 1)))
      refine ⟨fun m => if m = m0 then y else Ψ m, ?_, ?_, ?_, ?_⟩
      · intro m; dsimp only; split_ifs; exact hyc; exact hΨc m
      · intro m; dsimp only; split_ifs; exact hy0; exact hΨ0 m
      · intro t
        have hne : d ≠ m0 := by omega
        simpa [hne] using hΨd t
      · intro m hm1 hm2 t
        by_cases hmeq : m = m0
        · subst hmeq
          have hne : m0 + 1 ≠ m0 := by omega
          simp only [↓reduceIte, hne]
          convert hyd t using 1
          simp only [lam, r]
          ring
        · have hmgt : d - k ≤ m := by omega
          have hne1 : m + 1 ≠ m0 := by omega
          simpa [hmeq, hne1] using hΨm m hmgt hm2 t
  obtain ⟨Ψ, hΨc, hΨ0, hΨd, hΨm⟩ := hrec d le_rfl
  exact ⟨Ψ, hΨc, hΨ0, hΨd, fun m hm => hΨm m (by omega) hm⟩

/-! ### Section 2: Core Bridge from `OMA.S_mo_264127.hit` and `prob` to `q` and CTMC ODE -/

private lemma hit_refl {V : Type} (R : V → V → Prop) (x : V) :
    ∀ (k : ℕ) (w : Fin k → V × V), OMA.S_mo_264127.hit R x x k w
  | 0, _ => rfl
  | k + 1, w => Or.inl (hit_refl R x k (Fin.tail w))

private lemma failCount_succ {V : Type} [Fintype V]
    (R : V → V → Prop) (A : Finset V) (j : V) (hj : j ∉ A) (k : ℕ) :
    (Finset.univ.filter fun w : Fin (k + 1) → V × V =>
      ∀ a ∈ A, ¬ OMA.S_mo_264127.hit R a j (k + 1) w).card =
    ((Fintype.card V) ^ 2 - ∑ v ∈ Aᶜ, (A.filter fun u => R u v).card) *
      (Finset.univ.filter fun w : Fin k → V × V => ∀ a ∈ A, ¬ OMA.S_mo_264127.hit R a j k w).card +
    ∑ v ∈ (insert j A)ᶜ, (A.filter fun u => R u v).card *
      (Finset.univ.filter fun w : Fin k → V × V => ∀ a ∈ insert v A, ¬ OMA.S_mo_264127.hit R a j k w).card := by
  let P : Finset V → (Fin k → V × V) → Prop :=
    fun X w => ∀ a ∈ X, ¬ OMA.S_mo_264127.hit R a j k w
  let cnt : Finset V → ℕ := fun X => (Finset.univ.filter fun w : Fin k → V × V => P X w).card
  have hbij : (Finset.univ.filter fun w : Fin (k + 1) → V × V =>
      ∀ a ∈ A, ¬ OMA.S_mo_264127.hit R a j (k + 1) w).card =
      ∑ e : V × V, (Finset.univ.filter fun w' : Fin k → V × V =>
        ∀ a ∈ A, ¬ OMA.S_mo_264127.hit R a j (k + 1) (Fin.cons e w')).card := by
    have h1 : (Finset.univ.filter fun w : Fin (k + 1) → V × V =>
        ∀ a ∈ A, ¬ OMA.S_mo_264127.hit R a j (k + 1) w).card =
        (Finset.univ.filter fun p : (V × V) × (Fin k → V × V) =>
          ∀ a ∈ A, ¬ OMA.S_mo_264127.hit R a j (k + 1) (Fin.cons p.1 p.2)).card := by
      refine Finset.card_bij (fun w _ => (w 0, Fin.tail w)) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        simpa [Fin.cons_self_tail] using hw
      · intro w1 _ w2 _ h
        have h0 : w1 0 = w2 0 := congrArg Prod.fst h
        have ht : Fin.tail w1 = Fin.tail w2 := congrArg Prod.snd h
        rw [← Fin.cons_self_tail w1, ← Fin.cons_self_tail w2, h0, ht]
      · intro p hp
        refine ⟨Fin.cons p.1 p.2, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
        · ext <;> simp
    rw [h1, Finset.card_filter, Fintype.sum_prod_type]
    congr 1
    ext e
    rw [Finset.card_filter]
  have hstep : ∀ e : V × V,
      (Finset.univ.filter fun w' : Fin k → V × V =>
        ∀ a ∈ A, ¬ OMA.S_mo_264127.hit R a j (k + 1) (Fin.cons e w')).card =
      if e.1 ∈ A ∧ R e.1 e.2 ∧ e.2 ∉ A then
        if e.2 = j then 0 else cnt (insert e.2 A)
      else cnt A := by
    intro e
    have hpred : ∀ w' : Fin k → V × V,
        (∀ a ∈ A, ¬ OMA.S_mo_264127.hit R a j (k + 1) (Fin.cons e w')) ↔
        (P A w' ∧ (e.1 ∈ A → R e.1 e.2 → ¬ OMA.S_mo_264127.hit R e.2 j k w')) := by
      intro w'
      constructor
      · intro h
        refine ⟨fun a ha => ?_, fun h1 h2 => ?_⟩
        · have ha' := h a ha
          simp only [OMA.S_mo_264127.hit, Fin.cons_zero, Fin.tail_cons, not_or] at ha'
          exact ha'.1
        · have ha' := h e.1 h1
          simp only [OMA.S_mo_264127.hit, Fin.cons_zero, Fin.tail_cons, not_or, not_and] at ha'
          exact ha'.2 trivial h2
      · rintro ⟨hA, hE⟩ a ha
        simp only [OMA.S_mo_264127.hit, Fin.cons_zero, Fin.tail_cons, not_or]
        refine ⟨hA a ha, ?_⟩
        rintro ⟨rfl, hR, hhit⟩
        exact hE ha hR hhit
    split_ifs with h1 h2
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w' _
      rw [hpred]
      rintro ⟨_, hE⟩
      exact hE h1.1 h1.2.1 (h2 ▸ hit_refl R j k w')
    · congr 1
      ext w'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpred, P, Finset.mem_insert]
      constructor
      · rintro ⟨hA, hE⟩ a (rfl | ha)
        · exact hE h1.1 h1.2.1
        · exact hA a ha
      · intro h
        exact ⟨fun a ha => h a (Or.inr ha), fun _ _ => h e.2 (Or.inl rfl)⟩
    · congr 1
      ext w'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpred, P]
      constructor
      · exact fun h => h.1
      · intro hA
        refine ⟨hA, fun h1' h2' => ?_⟩
        have hmem : e.2 ∈ A := by
          by_contra hnot
          exact h1 ⟨h1', h2', hnot⟩
        exact hA e.2 hmem
  rw [hbij]
  simp_rw [hstep]
  let E_cross : Finset (V × V) := Finset.univ.filter fun e => e.1 ∈ A ∧ R e.1 e.2 ∧ e.2 ∉ A
  have hsplit : ∑ e : V × V,
      (if e.1 ∈ A ∧ R e.1 e.2 ∧ e.2 ∉ A then
        if e.2 = j then 0 else cnt (insert e.2 A)
      else cnt A) =
      (∑ e ∈ E_cross, if e.2 = j then 0 else cnt (insert e.2 A)) +
      (∑ _e ∈ E_crossᶜ, cnt A) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : V × V => e.1 ∈ A ∧ R e.1 e.2 ∧ e.2 ∉ A)]
    congr 1
    · apply Finset.sum_congr rfl
      intro e he
      have hcond : e.1 ∈ A ∧ R e.1 e.2 ∧ e.2 ∉ A := (Finset.mem_filter.mp he).2
      simp [hcond]
    · apply Finset.sum_congr
      · ext e; simp [E_cross]
      · intro e he
        have hcond : ¬ (e.1 ∈ A ∧ R e.1 e.2 ∧ e.2 ∉ A) := by
          simpa [E_cross] using he
        simp [hcond]
  rw [hsplit]
  have hEcross_card : E_cross.card = ∑ v ∈ Aᶜ, (A.filter fun u => R u v).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V => v ∉ A)]
    have hzero : ∑ v ∈ Finset.univ.filter (fun v : V => ¬ v ∉ A),
        ∑ u : V, (if u ∈ A ∧ R u v ∧ v ∉ A then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have hvm : ¬ v ∉ A := (Finset.mem_filter.mp hv).2
      simp [hvm]
    rw [hzero, add_zero]
    have hAc : Finset.univ.filter (fun v : V => v ∉ A) = Aᶜ := by ext v; simp
    rw [hAc]
    apply Finset.sum_congr rfl
    intro v hv
    have hvna : v ∉ A := by simpa using hv
    rw [Finset.card_filter]
    dsimp only
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : V => u ∈ A)]
    have hz : ∑ u ∈ Finset.univ.filter (fun u : V => u ∉ A),
        (if u ∈ A ∧ R u v ∧ v ∉ A then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have huna : u ∉ A := (Finset.mem_filter.mp hu).2
      simp [huna]
    rw [hz, add_zero]
    have hAf : Finset.univ.filter (fun u : V => u ∈ A) = A := by ext u; simp
    rw [hAf]
    apply Finset.sum_congr rfl
    intro u hu
    simp [hu, hvna]
  have hcompl_card : E_crossᶜ.card = (Fintype.card V) ^ 2 - ∑ v ∈ Aᶜ, (A.filter fun u => R u v).card := by
    rw [Finset.card_compl, Fintype.card_prod, ← sq, hEcross_card]
  have hsum2 : ∑ _e ∈ E_crossᶜ, cnt A =
      ((Fintype.card V) ^ 2 - ∑ v ∈ Aᶜ, (A.filter fun u => R u v).card) * cnt A := by
    rw [Finset.sum_const, smul_eq_mul, hcompl_card]
  have hsum1 : ∑ e ∈ E_cross, (if e.2 = j then 0 else cnt (insert e.2 A)) =
      ∑ v ∈ (insert j A)ᶜ, (A.filter fun u => R u v).card * cnt (insert v A) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type_right]
    have hsplitv : ∑ v : V, ∑ u : V, (if u ∈ A ∧ R u v ∧ v ∉ A then if v = j then 0 else cnt (insert v A) else 0) =
        ∑ v ∈ (insert j A)ᶜ, ∑ u : V, (if u ∈ A ∧ R u v ∧ v ∉ A then if v = j then 0 else cnt (insert v A) else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V => v ∈ (insert j A)ᶜ)]
      have h0 : ∑ v ∈ Finset.univ.filter (fun v : V => v ∉ (insert j A)ᶜ),
          ∑ u : V, (if u ∈ A ∧ R u v ∧ v ∉ A then if v = j then 0 else cnt (insert v A) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        have hvin : v = j ∨ v ∈ A := by
          have hv2 := (Finset.mem_filter.mp hv).2
          rw [Finset.mem_compl, not_not, Finset.mem_insert] at hv2
          exact hv2
        apply Finset.sum_eq_zero
        intro u _
        rcases hvin with rfl | hvA
        · simp
        · simp [hvA]
      rw [h0, add_zero]
      congr 1
      ext v; simp
    rw [hsplitv]
    apply Finset.sum_congr rfl
    intro v hv
    have hvne : v ≠ j := by
      intro h; subst h; simp at hv
    have hvna : v ∉ A := by
      intro h; exact (Finset.mem_compl.mp hv) (Finset.mem_insert_of_mem h)
    have hinner : ∑ u : V, (if u ∈ A ∧ R u v ∧ v ∉ A then if v = j then 0 else cnt (insert v A) else 0) =
        ∑ u ∈ A.filter (fun u => R u v), cnt (insert v A) := by
      rw [Finset.sum_filter]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : V => u ∈ A)]
      have h0 : ∑ u ∈ Finset.univ.filter (fun u : V => u ∉ A),
          (if u ∈ A ∧ R u v ∧ v ∉ A then if v = j then 0 else cnt (insert v A) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        have huna : u ∉ A := (Finset.mem_filter.mp hu).2
        simp [huna]
      rw [h0, add_zero]
      have hAf : Finset.univ.filter (fun u : V => u ∈ A) = A := by ext u; simp
      rw [hAf]
      apply Finset.sum_congr rfl
      intro u hu
      simp [hu, hvna, hvne]
    rw [hinner, Finset.sum_const, smul_eq_mul]
  rw [hsum1, hsum2, add_comm]

private lemma failCount_le_pow {V : Type} [Fintype V]
    (R : V → V → Prop) (A : Finset V) (j : V) (k : ℕ) :
    (Finset.univ.filter fun w : Fin k → V × V => ∀ a ∈ A, ¬ OMA.S_mo_264127.hit R a j k w).card ≤
    ((Fintype.card V) ^ 2) ^ k := by
  calc
    (Finset.univ.filter fun w : Fin k → V × V => ∀ a ∈ A, ¬ OMA.S_mo_264127.hit R a j k w).card
        ≤ (Finset.univ : Finset (Fin k → V × V)).card := Finset.card_filter_le _ _
    _ = ((Fintype.card V) ^ 2) ^ k := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, sq]

private lemma summable_failCount_series {V : Type} [Fintype V]
    (R : V → V → Prop) (A : Finset V) (j : V) (t : ℝ) :
    Summable (fun k : ℕ =>
      ((Finset.univ.filter fun w : Fin k → V × V => ∀ a ∈ A, ¬ OMA.S_mo_264127.hit R a j k w).card : ℝ) *
        t ^ k / (k.factorial : ℝ)) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => (((Fintype.card V : ℝ) ^ 2 * |t|) ^ k) / (k.factorial : ℝ))
    (Real.summable_pow_div_factorial _) ?_
  intro k
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
  have hle : ((Finset.univ.filter fun w : Fin k → V × V => ∀ a ∈ A, ¬ OMA.S_mo_264127.hit R a j k w).card : ℝ) ≤
      ((Fintype.card V : ℝ) ^ 2) ^ k := by
    exact_mod_cast failCount_le_pow R A j k
  rw [mul_pow]
  gcongr

private lemma prob_eq_one_sub_q {V : Type} [Fintype V]
    (R : V → V → Prop) (i j : V) (t : ℝ) :
    OMA.S_mo_264127.prob R i j t =
      1 - Real.exp (-(Fintype.card V : ℝ) ^ 2 * t) *
        ∑' k : ℕ, ((Finset.univ.filter fun w : Fin k → V × V =>
          ∀ a ∈ ({i} : Finset V), ¬ OMA.S_mo_264127.hit R a j k w).card : ℝ) * t ^ k / (k.factorial : ℝ) := by
  have hcard : ∀ k : ℕ,
      (OMA.S_mo_264127.successes R i j k : ℝ) +
      ((Finset.univ.filter fun w : Fin k → V × V =>
        ∀ a ∈ ({i} : Finset V), ¬ OMA.S_mo_264127.hit R a j k w).card : ℝ) =
      ((Fintype.card V : ℝ) ^ 2) ^ k := by
    intro k
    have h1 : OMA.S_mo_264127.successes R i j k +
        (Finset.univ.filter fun w : Fin k → V × V =>
          ∀ a ∈ ({i} : Finset V), ¬ OMA.S_mo_264127.hit R a j k w).card =
        ((Fintype.card V) ^ 2) ^ k := by
      unfold OMA.S_mo_264127.successes
      have hfilt : (Finset.univ.filter fun w : Fin k → V × V =>
          ∀ a ∈ ({i} : Finset V), ¬ OMA.S_mo_264127.hit R a j k w) =
          (Finset.univ.filter fun w : Fin k → V × V => ¬ OMA.S_mo_264127.hit R i j k w) := by
        ext w; simp
      rw [hfilt]
      have hsum := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin k → V × V)))
        (p := fun w => OMA.S_mo_264127.hit R i j k w) (f := fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
        Fintype.card_prod, Fintype.card_fin, ← sq] at hsum
      have hsame : (Finset.univ.filter fun w : Fin k → V × V => OMA.S_mo_264127.hit R i j k w).card =
          (Finset.univ.filter fun w : Fin k → V × V => OMA.S_mo_264127.hit R i j k w).card := rfl
      simpa using hsum
    exact_mod_cast h1
  have hsum_succ : Summable (fun k : ℕ => (OMA.S_mo_264127.successes R i j k : ℝ) * t ^ k / (k.factorial : ℝ)) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => (((Fintype.card V : ℝ) ^ 2 * |t|) ^ k) / (k.factorial : ℝ))
      (Real.summable_pow_div_factorial _) ?_
    intro k
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    have hle : (OMA.S_mo_264127.successes R i j k : ℝ) ≤ ((Fintype.card V : ℝ) ^ 2) ^ k := by
      have := hcard k
      have hnn : (0 : ℝ) ≤ ((Finset.univ.filter fun w : Fin k → V × V =>
        ∀ a ∈ ({i} : Finset V), ¬ OMA.S_mo_264127.hit R a j k w).card : ℝ) := Nat.cast_nonneg _
      linarith
    rw [mul_pow]
    gcongr
  have hsum_fail := summable_failCount_series R {i} j t
  have hadd : (∑' k : ℕ, (OMA.S_mo_264127.successes R i j k : ℝ) * t ^ k / (k.factorial : ℝ)) +
      (∑' k : ℕ, ((Finset.univ.filter fun w : Fin k → V × V =>
        ∀ a ∈ ({i} : Finset V), ¬ OMA.S_mo_264127.hit R a j k w).card : ℝ) * t ^ k / (k.factorial : ℝ)) =
      Real.exp ((Fintype.card V : ℝ) ^ 2 * t) := by
    rw [← hsum_succ.tsum_add hsum_fail]
    have hexp : Real.exp ((Fintype.card V : ℝ) ^ 2 * t) =
        ∑' k : ℕ, (((Fintype.card V : ℝ) ^ 2 * t) ^ k) / (k.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hexp]
    congr 1
    ext k
    rw [mul_pow, ← hcard k]
    ring
  unfold OMA.S_mo_264127.prob
  have hexpmul : Real.exp (-(Fintype.card V : ℝ) ^ 2 * t) * Real.exp ((Fintype.card V : ℝ) ^ 2 * t) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    Real.exp (-(Fintype.card V : ℝ) ^ 2 * t) *
        ∑' k : ℕ, (OMA.S_mo_264127.successes R i j k : ℝ) * t ^ k / (k.factorial : ℝ)
        = Real.exp (-(Fintype.card V : ℝ) ^ 2 * t) *
            (Real.exp ((Fintype.card V : ℝ) ^ 2 * t) -
              ∑' k : ℕ, ((Finset.univ.filter fun w : Fin k → V × V =>
                ∀ a ∈ ({i} : Finset V), ¬ OMA.S_mo_264127.hit R a j k w).card : ℝ) * t ^ k / (k.factorial : ℝ)) := by
          congr 1; linarith
    _ = 1 - Real.exp (-(Fintype.card V : ℝ) ^ 2 * t) *
          ∑' k : ℕ, ((Finset.univ.filter fun w : Fin k → V × V =>
            ∀ a ∈ ({i} : Finset V), ¬ OMA.S_mo_264127.hit R a j k w).card : ℝ) * t ^ k / (k.factorial : ℝ) := by
          rw [mul_sub, hexpmul]

private lemma hasDerivAt_q {V : Type} [Fintype V]
    (R : V → V → Prop) (q : Finset V → ℝ → ℝ) (j : V)
    (hq : ∀ X s, q X s = Real.exp (-(Fintype.card V : ℝ) ^ 2 * s) *
      ∑' k : ℕ, ((Finset.univ.filter fun w : Fin k → V × V =>
        ∀ a ∈ X, ¬ OMA.S_mo_264127.hit R a j k w).card : ℝ) * s ^ k / (k.factorial : ℝ))
    (A : Finset V) (hj : j ∉ A) (t : ℝ) :
    HasDerivAt (q A)
      (-(∑ v ∈ Aᶜ, ((A.filter fun u => R u v).card : ℝ)) * q A t +
        ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u => R u v).card : ℝ) * q (insert v A) t) t := by
  let c : Finset V → ℕ → ℕ := fun X k =>
    (Finset.univ.filter fun w : Fin k → V × V => ∀ a ∈ X, ¬ OMA.S_mo_264127.hit R a j k w).card
  let F : Finset V → ℝ → ℝ := fun X s => ∑' k : ℕ, (c X k : ℝ) * s ^ k / (k.factorial : ℝ)
  have hqF : ∀ X s, q X s = Real.exp (-(Fintype.card V : ℝ) ^ 2 * s) * F X s := hq
  let g : ℕ → ℝ → ℝ := fun k s => (c A k : ℝ) * s ^ k / (k.factorial : ℝ)
  let g' : ℕ → ℝ → ℝ := fun k s =>
    if k = 0 then 0 else (c A k : ℝ) * s ^ (k - 1) / ((k - 1).factorial : ℝ)
  let M : ℝ := (Fintype.card V : ℝ) ^ 2
  let B : ℝ := |t| + 1
  let u : ℕ → ℝ := fun k =>
    if k = 0 then 0 else M * ((M * B) ^ (k - 1) / ((k - 1).factorial : ℝ))
  have hu_summ : Summable u := by
    have hshift : Summable (fun k : ℕ => M * ((M * B) ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (M * B)).mul_left M
    rw [← summable_nat_add_iff 1]
    simpa [u] using hshift
  have hg_deriv : ∀ k : ℕ, ∀ y ∈ Metric.ball t 1, HasDerivAt (g k) (g' k y) y := by
    intro k y _
    cases k with
    | zero =>
      simp only [g, g', pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
      exact hasDerivAt_const y _
    | succ k =>
      simp only [g, g', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hp : HasDerivAt (fun s : ℝ => s ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * y ^ k) y :=
        hasDerivAt_pow (k + 1) y
      have hmul := (hp.const_mul (c A (k + 1) : ℝ)).div_const ((k + 1).factorial : ℝ)
      have heq : (c A (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * y ^ k) / ((k + 1).factorial : ℝ) =
          (c A (k + 1) : ℝ) * y ^ k / (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hk1]
      exact heq ▸ hmul
  have hg'_bound : ∀ k : ℕ, ∀ y ∈ Metric.ball t 1, ‖g' k y‖ ≤ u k := by
    intro k y hy
    cases k with
    | zero => simp [g', u]
    | succ k =>
      simp only [g', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
      have hyB : |y| ≤ B := by
        have hdist : |y - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
        have htri : |y| ≤ |y - t| + |t| := by
          simpa [sub_add_cancel] using abs_add_le (y - t) t
        linarith
      have hcle : (c A (k + 1) : ℝ) ≤ M ^ (k + 1) := by
        dsimp only [c, M]
        exact_mod_cast failCount_le_pow R A j (k + 1)
      have hpow : M ^ (k + 1) * |y| ^ k ≤ M * (M * B) ^ k := by
        rw [pow_succ', mul_pow, mul_assoc]
        have hMnn : 0 ≤ M := sq_nonneg _
        gcongr
      calc
        (c A (k + 1) : ℝ) * |y| ^ k / (k.factorial : ℝ)
            ≤ (M ^ (k + 1) * |y| ^ k) / (k.factorial : ℝ) := by gcongr
        _ ≤ (M * (M * B) ^ k) / (k.factorial : ℝ) := by gcongr
        _ = M * ((M * B) ^ k / (k.factorial : ℝ)) := by ring
  have hFderiv : HasDerivAt (F A) (∑' k : ℕ, g' k t) t := by
    refine hasDerivAt_tsum_of_isPreconnected hu_summ Metric.isOpen_ball (convex_ball t 1).isPreconnected
      hg_deriv hg'_bound (Metric.mem_ball_self zero_lt_one) (summable_failCount_series R A j t)
      (Metric.mem_ball_self zero_lt_one)
  have htsum_g' : (∑' k : ℕ, g' k t) =
      ∑' k : ℕ, (c A (k + 1) : ℝ) * t ^ k / (k.factorial : ℝ) := by
    have hgsumm : Summable (fun k : ℕ => g' k t) :=
      Summable.of_norm_bounded hu_summ (fun k => hg'_bound k t (Metric.mem_ball_self zero_lt_one))
    rw [hgsumm.tsum_eq_zero_add]
    simp [g']
  have htsum_rec : (∑' k : ℕ, (c A (k + 1) : ℝ) * t ^ k / (k.factorial : ℝ)) =
      (M - ∑ v ∈ Aᶜ, ((A.filter fun u => R u v).card : ℝ)) * F A t +
      ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u => R u v).card : ℝ) * F (insert v A) t := by
    have hexit_le : ∑ v ∈ Aᶜ, (A.filter fun u => R u v).card ≤ (Fintype.card V) ^ 2 := by
      have h1 : ∑ v ∈ Aᶜ, (A.filter fun u => R u v).card ≤ ∑ _v ∈ Aᶜ, A.card :=
        Finset.sum_le_sum fun v _ => Finset.card_filter_le _ _
      calc
        ∑ v ∈ Aᶜ, (A.filter fun u => R u v).card ≤ Aᶜ.card * A.card := by
          simpa [Finset.sum_const, smul_eq_mul] using h1
        _ ≤ Fintype.card V * Fintype.card V := Nat.mul_le_mul (Finset.card_le_univ _) (Finset.card_le_univ _)
        _ = (Fintype.card V) ^ 2 := (sq _).symm
    have hterm : ∀ k : ℕ,
        (c A (k + 1) : ℝ) * t ^ k / (k.factorial : ℝ) =
        (M - ∑ v ∈ Aᶜ, ((A.filter fun u => R u v).card : ℝ)) * ((c A k : ℝ) * t ^ k / (k.factorial : ℝ)) +
        ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u => R u v).card : ℝ) * ((c (insert v A) k : ℝ) * t ^ k / (k.factorial : ℝ)) := by
      intro k
      have hnat : c A (k + 1) =
          ((Fintype.card V) ^ 2 - ∑ v ∈ Aᶜ, (A.filter fun u => R u v).card) * c A k +
          ∑ v ∈ (insert j A)ᶜ, (A.filter fun u => R u v).card * c (insert v A) k :=
        failCount_succ R A j hj k
      have hreal : (c A (k + 1) : ℝ) =
          (M - ∑ v ∈ Aᶜ, ((A.filter fun u => R u v).card : ℝ)) * (c A k : ℝ) +
          ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u => R u v).card : ℝ) * (c (insert v A) k : ℝ) := by
        have hcast : (c A (k + 1) : ℝ) =
            (((Fintype.card V) ^ 2 - ∑ v ∈ Aᶜ, (A.filter fun u => R u v).card : ℕ) : ℝ) * (c A k : ℝ) +
            ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u => R u v).card : ℝ) * (c (insert v A) k : ℝ) := by
          exact_mod_cast hnat
        rw [hcast, Nat.cast_sub hexit_le, Nat.cast_pow, Nat.cast_sum]
      rw [hreal, add_mul, add_div, Finset.sum_mul, Finset.sum_div]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro v _; ring
    simp_rw [hterm]
    have hs1 : Summable (fun k : ℕ =>
        (M - ∑ v ∈ Aᶜ, ((A.filter fun u => R u v).card : ℝ)) * ((c A k : ℝ) * t ^ k / (k.factorial : ℝ))) :=
      (summable_failCount_series R A j t).mul_left _
    have hs2 : ∀ v ∈ (insert j A)ᶜ, Summable (fun k : ℕ =>
        ((A.filter fun u => R u v).card : ℝ) * ((c (insert v A) k : ℝ) * t ^ k / (k.factorial : ℝ))) :=
      fun v _ => (summable_failCount_series R (insert v A) j t).mul_left _
    rw [hs1.tsum_add (summable_sum hs2), tsum_mul_left, Summable.tsum_finsetSum hs2]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    rw [tsum_mul_left]
  rw [htsum_g', htsum_rec] at hFderiv
  have hmul := (hasDerivAt_exp_mul (-M) t).mul hFderiv
  have hfn : ((fun s => Real.exp (-M * s)) * F A) = q A := by
    funext s
    exact (hqF A s).symm
  have heq : -M * Real.exp (-M * t) * F A t +
      Real.exp (-M * t) *
        ((M - ∑ v ∈ Aᶜ, ((A.filter fun u => R u v).card : ℝ)) * F A t +
          ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u => R u v).card : ℝ) * F (insert v A) t) =
      -(∑ v ∈ Aᶜ, ((A.filter fun u => R u v).card : ℝ)) * q A t +
        ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u => R u v).card : ℝ) * q (insert v A) t := by
    have hsum_eq : Real.exp (-M * t) *
        ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u => R u v).card : ℝ) * F (insert v A) t =
        ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u => R u v).card : ℝ) * q (insert v A) t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [hqF (insert v A) t]
      ring
    rw [mul_add, hsum_eq, hqF A t]
    ring
  rw [hfn, heq] at hmul
  exact hmul

private lemma q_zero {V : Type} [Fintype V]
    (R : V → V → Prop) (A : Finset V) (j : V) (hj : j ∉ A) :
    Real.exp (-(Fintype.card V : ℝ) ^ 2 * (0 : ℝ)) *
      ∑' k : ℕ, ((Finset.univ.filter fun w : Fin k → V × V =>
        ∀ a ∈ A, ¬ OMA.S_mo_264127.hit R a j k w).card : ℝ) * (0 : ℝ) ^ k / (k.factorial : ℝ) = 1 := by
  rw [mul_zero, Real.exp_zero, one_mul]
  rw [(summable_failCount_series R A j 0).tsum_eq_zero_add]
  have htail : ∑' k : ℕ, ((Finset.univ.filter fun w : Fin (k + 1) → V × V =>
      ∀ a ∈ A, ¬ OMA.S_mo_264127.hit R a j (k + 1) w).card : ℝ) * (0 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) = 0 := by
    simp
  rw [htail, add_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  have hcard : (Finset.univ.filter fun w : Fin 0 → V × V => ∀ a ∈ A, ¬ OMA.S_mo_264127.hit R a j 0 w).card = 1 := by
    have hfilt : (Finset.univ.filter fun w : Fin 0 → V × V => ∀ a ∈ A, ¬ OMA.S_mo_264127.hit R a j 0 w) =
        Finset.univ := by
      ext w
      rw [Finset.mem_filter]
      refine ⟨fun h => h.1, fun hw => ⟨hw, fun a ha hEq => hj (hEq ▸ ha)⟩⟩
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
  rw [hcard]
  norm_num

private lemma exists_q {V : Type} [Fintype V] (R : V → V → Prop) (j : V) :
    ∃ q : Finset V → ℝ → ℝ,
      (∀ i t, OMA.S_mo_264127.prob R i j t = 1 - q {i} t) ∧
      (∀ A, j ∉ A → q A 0 = 1) ∧
      (∀ A, j ∉ A → ∀ t, HasDerivAt (q A)
        (-(∑ v ∈ Aᶜ, ((A.filter fun u => R u v).card : ℝ)) * q A t +
          ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u => R u v).card : ℝ) * q (insert v A) t) t) := by
  let q : Finset V → ℝ → ℝ := fun X s =>
    Real.exp (-(Fintype.card V : ℝ) ^ 2 * s) *
      ∑' k : ℕ, ((Finset.univ.filter fun w : Fin k → V × V =>
        ∀ a ∈ X, ¬ OMA.S_mo_264127.hit R a j k w).card : ℝ) * s ^ k / (k.factorial : ℝ)
  exact ⟨q, fun i t => prob_eq_one_sub_q R i j t, fun A hjA => q_zero R A j hjA,
    fun A hjA t => hasDerivAt_q R q j (fun _ _ => rfl) A hjA t⟩

private lemma q_clique_eq_f {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ)
    (hreg : G.IsRegularOfDegree d) (S : Finset V) (i j : S) (hij : G.Adj i.val j.val)
    (hS : ∀ v, G.Adj i.val v → v ∈ S)
    (f : ℕ → ℝ → ℝ)
    (hf0 : ∀ m, f m 0 = 1)
    (hfd : ∀ t, HasDerivAt (f d) (-(d : ℝ) * f d t) t)
    (hfm : ∀ m < d, ∀ t, HasDerivAt (f m) (-(m : ℝ) * f m t + (m * (d - m) : ℝ) * (f (m + 1) t - f m t)) t)
    (t : ℝ) :
    1 - OMA.S_mo_264127.prob (OMA.S_mo_264127.clique (fun x y : S => G.Adj x.val y.val) i) i j t = f 1 t := by
  let R : S → S → Prop := fun x y => G.Adj x.val y.val
  let K : S → S → Prop := OMA.S_mo_264127.clique R i
  obtain ⟨qK, hqK_prob, hqK_zero, hqK_deriv⟩ := exists_q K j
  let C : Finset S := Finset.univ.filter fun x : S => x = i ∨ R i x
  have hiC : i ∈ C := by simp [C]
  have hjC : j ∈ C := by simp [C, R, hij]
  have hne : i ≠ j := fun h => G.ne_of_adj hij (congrArg Subtype.val h)
  have hCcard : C.card = d + 1 := by
    have herase : (C.erase i).card = (G.neighborFinset i.val).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, C, R] at hx
        have hRx : G.Adj i.val x.val := hx.2.resolve_left hx.1
        exact (G.mem_neighborFinset i.val x.val).mpr hRx
      · intro x1 _ x2 _ h; exact Subtype.ext h
      · intro v hv
        have hadj : G.Adj i.val v := (G.mem_neighborFinset i.val v).mp hv
        refine ⟨⟨v, hS v hadj⟩, ?_, rfl⟩
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, C, R]
        refine ⟨fun h => G.ne_of_adj hadj (congrArg Subtype.val h).symm, Or.inr hadj⟩
    have hdeg : (G.neighborFinset i.val).card = d := by
      rw [G.card_neighborFinset_eq_degree, hreg i.val]
    have h1 : (C.erase i).card + 1 = C.card := Finset.card_erase_add_one hiC
    omega
  have hmain : ∀ n : ℕ, ∀ A : Finset S, A ⊆ C.erase j → d - A.card = n → ∀ s : ℝ, qK A s = f A.card s := by
    intro n
    induction n with
    | zero =>
      intro A hAC hcard s
      have hjA : j ∉ A := fun hj => (Finset.mem_erase.mp (hAC hj)).1 rfl
      have hAle : A.card ≤ d := by
        have h1 : A.card ≤ (C.erase j).card := Finset.card_le_card hAC
        have h2 : (C.erase j).card = d := by
          have := Finset.card_erase_add_one hjC
          omega
        omega
      have hAeq : A.card = d := by omega
      have hAeqC : A = C.erase j := by
        apply Finset.eq_of_subset_of_card_le hAC
        have := Finset.card_erase_add_one hjC
        omega
      have hderivA : ∀ x : ℝ, HasDerivAt (qK A) (-(d : ℝ) * qK A x + 0) x := by
        intro x
        have hd := hqK_deriv A hjA x
        have hsum_compl : ∑ v ∈ Aᶜ, ((A.filter fun u => K u v).card : ℝ) = (d : ℝ) := by
          have hfilter : ∀ v ∈ Aᶜ, (A.filter fun u => K u v).card = if v = j then d else 0 := by
            intro v hv
            by_cases hvj : v = j
            · subst v
              simp only [↓reduceIte]
              have hfilt : (A.filter fun u => K u j) = A := by
                ext u
                simp only [Finset.mem_filter, and_iff_left_iff_imp, K, OMA.S_mo_264127.clique]
                intro hu
                have huC := (Finset.mem_erase.mp (hAC hu)).2
                have huj := (Finset.mem_erase.mp (hAC hu)).1
                have huCond := (Finset.mem_filter.mp huC).2
                have hjCond := (Finset.mem_filter.mp hjC).2
                exact ⟨huj, huCond, hjCond⟩
              rw [hfilt, hAeq]
            · simp only [hvj, ↓reduceIte]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro u _ hK
              have hvC : v ∈ C := by
                simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
                exact hK.2.2
              have hvA : v ∈ A := by
                rw [hAeqC]
                exact Finset.mem_erase.mpr ⟨hvj, hvC⟩
              exact (Finset.mem_compl.mp hv) hvA
          have h1 : ∑ v ∈ Aᶜ, ((A.filter fun u => K u v).card : ℝ) =
              ∑ v ∈ Aᶜ, (if v = j then (d : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro v hv
            rw [hfilter v hv]
            split_ifs <;> simp
          rw [h1, Finset.sum_ite_eq']
          simp [hjA]
        have hsum_ins : ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u => K u v).card : ℝ) * qK (insert v A) x = 0 := by
          apply Finset.sum_eq_zero
          intro v hv
          have hvj : v ≠ j := fun h => (Finset.mem_compl.mp hv) (h ▸ Finset.mem_insert_self j A)
          have hvna : v ∉ A := fun h => (Finset.mem_compl.mp hv) (Finset.mem_insert_of_mem h)
          have hzero : (A.filter fun u => K u v).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u _ hK
            have hvC : v ∈ C := by
              simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hK.2.2
            exact hvna (hAeqC ▸ Finset.mem_erase.mpr ⟨hvj, hvC⟩)
          simp [hzero]
        convert hd using 1
        rw [← hsum_compl, ← hsum_ins]
        congr!
      rw [hAeq]
      exact ode_unique (by rw [hqK_zero A hjA, hf0 d]) hderivA (fun x => by simpa using hfd x) s
    | succ n ih =>
      intro A hAC hcard s
      have hjA : j ∉ A := fun hj => (Finset.mem_erase.mp (hAC hj)).1 rfl
      have hAlt : A.card < d := by omega
      let m : ℕ := A.card
      have hderivA : ∀ x : ℝ, HasDerivAt (qK A)
          (-((m : ℝ) + (m * (d - m) : ℝ)) * qK A x + (m * (d - m) : ℝ) * f (m + 1) x) x := by
        intro x
        have hd := hqK_deriv A hjA x
        have hecut : ∀ v : S, v ∉ A → (A.filter fun u => K u v).card = if v ∈ C then m else 0 := by
          intro v hvna
          by_cases hvC : v ∈ C
          · simp only [hvC, ↓reduceIte]
            have hfilt : (A.filter fun u => K u v) = A := by
              ext u
              simp only [Finset.mem_filter, and_iff_left_iff_imp, K, OMA.S_mo_264127.clique]
              intro hu
              have huv : u ≠ v := fun h => hvna (h ▸ hu)
              have huC := (Finset.mem_erase.mp (hAC hu)).2
              exact ⟨huv, (Finset.mem_filter.mp huC).2, (Finset.mem_filter.mp hvC).2⟩
            rw [hfilt]
          · simp only [hvC, ↓reduceIte]
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u _ hK
            exact hvC (by simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; exact hK.2.2)
        have hrem_card : ((C.erase j) \ A).card = d - m := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAC]
          have hCe : (C.erase j).card = d := by
            have := Finset.card_erase_add_one hjC
            omega
          rw [hCe]
        have hsum_ins : ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u => K u v).card : ℝ) * qK (insert v A) x =
            (m * (d - m) : ℝ) * f (m + 1) x := by
          have hsub : (C.erase j) \ A ⊆ (insert j A)ᶜ := by
            intro v hv
            rw [Finset.mem_sdiff] at hv
            rw [Finset.mem_compl, Finset.mem_insert, not_or]
            exact ⟨(Finset.mem_erase.mp hv.1).1, hv.2⟩
          rw [← Finset.sum_subset hsub]
          · have hterm : ∀ v ∈ (C.erase j) \ A,
                ((A.filter fun u => K u v).card : ℝ) * qK (insert v A) x = (m : ℝ) * f (m + 1) x := by
              intro v hv
              rw [Finset.mem_sdiff] at hv
              have hvC : v ∈ C := (Finset.mem_erase.mp hv.1).2
              rw [hecut v hv.2, if_pos hvC]
              have hins_sub : insert v A ⊆ C.erase j := Finset.insert_subset hv.1 hAC
              have hins_card : (insert v A).card = m + 1 := Finset.card_insert_of_notMem hv.2
              have hih := ih (insert v A) hins_sub (by omega) x
              rw [hih, hins_card]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hrem_card]
            have hcast : ((d - m : ℕ) : ℝ) = (d : ℝ) - (m : ℝ) := Nat.cast_sub (le_of_lt hAlt)
            rw [hcast]
            ring
          · intro v hv hvn
            have hvna : v ∉ A := fun h => (Finset.mem_compl.mp hv) (Finset.mem_insert_of_mem h)
            have hvne : v ≠ j := fun h => (Finset.mem_compl.mp hv) (h ▸ Finset.mem_insert_self j A)
            have hvnC : v ∉ C := fun hC => hvn (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvne, hC⟩, hvna⟩)
            rw [hecut v hvna, if_neg hvnC]
            simp
        have hsum_compl : ∑ v ∈ Aᶜ, ((A.filter fun u => K u v).card : ℝ) =
            (m : ℝ) + (m * (d - m) : ℝ) := by
          have hjmem : j ∈ Aᶜ := Finset.mem_compl.mpr hjA
          rw [← Finset.add_sum_erase _ _ hjmem]
          have herase_eq : Aᶜ.erase j = (insert j A)ᶜ := by ext v; simp
          rw [herase_eq, hecut j hjA, if_pos hjC]
          have hsub : (C.erase j) \ A ⊆ (insert j A)ᶜ := by
            intro v hv
            rw [Finset.mem_sdiff] at hv
            rw [Finset.mem_compl, Finset.mem_insert, not_or]
            exact ⟨(Finset.mem_erase.mp hv.1).1, hv.2⟩
          rw [← Finset.sum_subset hsub]
          · have hterm : ∀ v ∈ (C.erase j) \ A, ((A.filter fun u => K u v).card : ℝ) = (m : ℝ) := by
              intro v hv
              rw [Finset.mem_sdiff] at hv
              rw [hecut v hv.2, if_pos (Finset.mem_erase.mp hv.1).2]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hrem_card]
            have hcast : ((d - m : ℕ) : ℝ) = (d : ℝ) - (m : ℝ) := Nat.cast_sub (le_of_lt hAlt)
            rw [hcast]
            ring
          · intro v hv hvn
            have hvna : v ∉ A := fun h => (Finset.mem_compl.mp hv) (Finset.mem_insert_of_mem h)
            have hvne : v ≠ j := fun h => (Finset.mem_compl.mp hv) (h ▸ Finset.mem_insert_self j A)
            have hvnC : v ∉ C := fun hC => hvn (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvne, hC⟩, hvna⟩)
            rw [hecut v hvna, if_neg hvnC]
            simp
        convert hd using 1
        rw [← hsum_compl, ← hsum_ins]
        congr!
      exact ode_unique (by rw [hqK_zero A hjA, hf0 m]) hderivA
        (fun x => by convert hfm m hAlt x using 1; ring) s
  rw [hqK_prob i t, sub_sub_cancel]
  have hiSub : ({i} : Finset S) ⊆ C.erase j :=
    Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hne, hiC⟩)
  have hdpos : 1 ≤ d := by
    have h1 : j.val ∈ G.neighborFinset i.val := (G.mem_neighborFinset i.val j.val).mpr hij
    have h2 : 0 < (G.neighborFinset i.val).card := Finset.card_pos.mpr ⟨j.val, h1⟩
    rw [G.card_neighborFinset_eq_degree, hreg i.val] at h2
    omega
  have h1 := hmain (d - 1) {i} hiSub (by simp) t
  rw [Finset.card_singleton] at h1
  exact h1

/-! ### Section 3: Graph Cut Accounting, `f`/`Ψ` Properties, Lemma 2.1, and `d ≤ 4` -/

private lemma graph_deg_le {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ)
    (hreg : G.IsRegularOfDegree d) (S : Finset V) (x : S) :
    (Finset.univ.filter fun y : S => G.Adj x.val y.val).card ≤ d := by
  have hinj : (Finset.univ.filter fun y : S => G.Adj x.val y.val).card ≤ (G.neighborFinset x.val).card := by
    refine Finset.card_le_card_of_injOn (fun y : S => y.val) ?_ ?_
    · intro y hy
      have hadj : G.Adj x.val y.val := (Finset.mem_filter.mp hy).2
      exact (G.mem_neighborFinset x.val y.val).mpr hadj
    · intro y1 _ y2 _ h; exact Subtype.ext h
  rwa [G.card_neighborFinset_eq_degree, hreg x.val] at hinj

private lemma graph_exitRate_add_internal {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ)
    (hreg : G.IsRegularOfDegree d) (S : Finset V) (A : Finset S) :
    (∑ v ∈ Aᶜ, (A.filter fun u : S => G.Adj u.val v.val).card) +
      (∑ u ∈ A, (A.filter fun v : S => G.Adj u.val v.val).card) ≤ A.card * d := by
  let R : S → S → Prop := fun x y => G.Adj x.val y.val
  have hswap : ∑ v ∈ Aᶜ, (A.filter fun u => R u v).card = ∑ u ∈ A, (Aᶜ.filter fun v => R u v).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  calc
    ∑ u ∈ A, ((Aᶜ.filter fun v => R u v).card + (A.filter fun v => R u v).card)
        = ∑ u ∈ A, (Finset.univ.filter fun v : S => R u v).card := by
          apply Finset.sum_congr rfl
          intro u _
          have hdisj : Disjoint (Aᶜ.filter fun v => R u v) (A.filter fun v => R u v) :=
            Finset.disjoint_filter_filter disjoint_compl_left
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1
          ext v
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
          tauto
    _ ≤ ∑ _u ∈ A, d := Finset.sum_le_sum fun u _ => graph_deg_le G d hreg S u
    _ = A.card * d := by rw [Finset.sum_const, smul_eq_mul]

private lemma graph_internal_insert {V : Type} (G : SimpleGraph V) (S : Finset V)
    (A : Finset S) (v : S) (hv : v ∉ A) :
    ∑ u ∈ insert v A, ((insert v A).filter fun y : S => G.Adj u.val y.val).card =
      (∑ u ∈ A, (A.filter fun y : S => G.Adj u.val y.val).card) +
      2 * (A.filter fun u : S => G.Adj u.val v.val).card := by
  rw [Finset.sum_insert hv]
  have hv_self : ((insert v A).filter fun y : S => G.Adj v.val y.val).card =
      (A.filter fun u : S => G.Adj u.val v.val).card := by
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | huA, hadj⟩
      · exact (G.loopless.irrefl u.val hadj).elim
      · exact ⟨huA, (G.adj_comm _ _).mp hadj⟩
    · rintro ⟨huA, hadj⟩
      exact ⟨Or.inr huA, (G.adj_comm _ _).mp hadj⟩
  have hrest : ∑ u ∈ A, ((insert v A).filter fun y : S => G.Adj u.val y.val).card =
      (∑ u ∈ A, (A.filter fun y : S => G.Adj u.val y.val).card) +
      (A.filter fun u : S => G.Adj u.val v.val).card := by
    have hterm : ∀ u ∈ A, ((insert v A).filter fun y : S => G.Adj u.val y.val).card =
        (A.filter fun y : S => G.Adj u.val y.val).card + (if G.Adj u.val v.val then 1 else 0) := by
      intro u _
      rw [Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (fun hm => hv (Finset.mem_filter.mp hm).1)]
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.card_filter]
  rw [hv_self, hrest]
  ring

private lemma graph_ecut_B_le {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ)
    (hreg : G.IsRegularOfDegree d) (S : Finset V) (j : S) (A : Finset S) (hj : j ∉ A)
    (u : S) (huj : G.Adj u.val j.val) :
    (A.filter fun x : S => G.Adj x.val u.val).card ≤ d - 1 := by
  have hsub : (A.filter fun x : S => G.Adj x.val u.val) ⊆
      (Finset.univ.filter fun y : S => G.Adj u.val y.val).erase j := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_erase, Finset.mem_filter]
    exact ⟨fun h => hj (h ▸ hx.1), Finset.mem_univ _, (G.adj_comm _ _).mp hx.2⟩
  have hle := Finset.card_le_card hsub
  have hjmem : j ∈ Finset.univ.filter fun y : S => G.Adj u.val y.val := by
    simp [huj]
  have hdeg := graph_deg_le G d hreg S u
  have he := Finset.card_erase_add_one hjmem
  omega

private lemma f_props (d : ℕ) (f : ℕ → ℝ → ℝ)
    (hf0 : ∀ m, f m 0 = 1)
    (hfd : ∀ t, HasDerivAt (f d) (-(d : ℝ) * f d t) t)
    (hfm : ∀ m < d, ∀ t, HasDerivAt (f m) (-(m : ℝ) * f m t + (m * (d - m) : ℝ) * (f (m + 1) t - f m t)) t) :
    (∀ m ≤ d, ∀ t, 0 ≤ t → 0 ≤ f m t) ∧
    (∀ m < d, ∀ t, 0 ≤ t → f (m + 1) t ≤ f m t) := by
  have hnonneg : ∀ k ≤ d, ∀ t, 0 ≤ t → 0 ≤ f (d - k) t := by
    intro k
    induction k with
    | zero =>
      intro _ t _
      have heq : f d t = Real.exp (-(d : ℝ) * t) :=
        ode_unique (lam := (d : ℝ)) (f := f d) (g := fun s => Real.exp (-(d : ℝ) * s)) (r := fun _ => 0)
          (by simp [hf0 d])
          (fun x => by convert hfd x using 1; ring)
          (fun x => by convert hasDerivAt_exp_mul (-(d : ℝ)) x using 1; ring) t
      simp only [Nat.sub_zero, heq]
      exact Real.exp_nonneg _
    | succ k ih =>
      intro hk t ht
      let m := d - (k + 1)
      have hmlt : m < d := by omega
      have hm1 : m + 1 = d - k := by omega
      have hih : ∀ s, 0 ≤ s → 0 ≤ f (m + 1) s := fun s hs => hm1 ▸ ih (Nat.le_of_succ_le hk) s hs
      refine ode_le_of_deriv (lam := (m : ℝ) + (m * (d - m) : ℝ))
        (f := f m) (g := fun _ => 0)
        (rf := fun s => (m * (d - m) : ℝ) * f (m + 1) s) (rg := fun _ => 0)
        (by rw [hf0 m]; norm_num)
        (fun x => by convert hfm m hmlt x using 1; ring)
        (fun x => by simpa using hasDerivAt_const x (0 : ℝ))
        (fun s hs => mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr (by exact_mod_cast le_of_lt hmlt))) (hih s hs))
        t ht
  have hnn_all : ∀ m ≤ d, ∀ t, 0 ≤ t → 0 ≤ f m t := by
    intro m hm t ht
    have heq : d - (d - m) = m := by omega
    rw [← heq]
    exact hnonneg (d - m) (by omega) t ht
  have hanti : ∀ k, k < d → ∀ t, 0 ≤ t → f (d - k) t ≤ f (d - (k + 1)) t := by
    intro k
    induction k with
    | zero =>
      intro hk t ht
      let m := d - 1
      have hmlt : m < d := by omega
      have hmsucc : m + 1 = d := by omega
      have hdm : ((d : ℝ) - (m : ℝ)) = 1 := by
        have : (m : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hmsucc
        linarith
      refine ode_le_of_deriv (lam := (m : ℝ) + (m * (d - m) : ℝ))
        (f := f m) (g := f d)
        (rf := fun s => (m * (d - m) : ℝ) * f d s)
        (rg := fun s => ((m : ℝ) + (m * (d - m) : ℝ) - (d : ℝ)) * f d s)
        (by rw [hf0 m, hf0 d])
        (fun x => by convert hfm m hmlt x using 1; rw [hmsucc]; ring)
        (fun x => by convert hfd x using 1; ring)
        (fun s hs => by
          have hfnn := hnn_all d le_rfl s hs
          have hcoeff : ((m : ℝ) + (m * (d - m) : ℝ) - (d : ℝ)) ≤ (m * (d - m) : ℝ) := by
            have : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_of_lt hmlt
            linarith
          nlinarith)
        t ht
    | succ k ih =>
      intro hk t ht
      let m := d - (k + 2)
      have hmlt : m < d := by omega
      have hm1 : m + 1 = d - (k + 1) := by omega
      have hm2 : m + 2 = d - k := by omega
      have hm1lt : m + 1 < d := by omega
      have hih : ∀ s, 0 ≤ s → f (m + 2) s ≤ f (m + 1) s := fun s hs => by
        rw [hm2, hm1]; exact ih (by omega) s hs
      have hstep : f (m + 1) t ≤ f m t := by
        refine ode_le_of_deriv (lam := (m : ℝ) + (m * (d - m) : ℝ))
          (f := f m) (g := f (m + 1))
          (rf := fun s => (m * (d - m) : ℝ) * f (m + 1) s)
          (rg := fun s => ((m : ℝ) + (m * (d - m) : ℝ) - ((m + 1 : ℕ) : ℝ)) * f (m + 1) s +
            (((m + 1 : ℕ) : ℝ) * ((d : ℝ) - ((m + 1 : ℕ) : ℝ))) * (f (m + 2) s - f (m + 1) s))
          (by rw [hf0 m, hf0 (m + 1)])
          (fun x => by convert hfm m hmlt x using 1; ring)
          (fun x => by convert hfm (m + 1) hm1lt x using 1; ring)
          (fun s hs => by
            have hfnn := hnn_all (m + 1) (le_of_lt hm1lt) s hs
            have hdiff : f (m + 2) s - f (m + 1) s ≤ 0 := sub_nonpos.mpr (hih s hs)
            have hc2 : 0 ≤ (((m + 1 : ℕ) : ℝ) * ((d : ℝ) - ((m + 1 : ℕ) : ℝ))) :=
              mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast le_of_lt hm1lt))
            have hterm2 : (((m + 1 : ℕ) : ℝ) * ((d : ℝ) - ((m + 1 : ℕ) : ℝ))) * (f (m + 2) s - f (m + 1) s) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hc2 hdiff
            have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
            nlinarith)
          t ht
      simpa [m, hm1] using hstep
  refine ⟨hnn_all, ?_⟩
  intro m hm t ht
  have hk : d - (m + 1) < d := by omega
  have h1 : d - (d - (m + 1)) = m + 1 := by omega
  have h2 : d - (d - (m + 1) + 1) = m := by omega
  have := hanti (d - (m + 1)) hk t ht
  rwa [h1, h2] at this

private lemma Psi_props (d : ℕ) (hd : 1 ≤ d) (f Ψ : ℕ → ℝ → ℝ)
    (hf0 : ∀ m, f m 0 = 1)
    (hfd : ∀ t, HasDerivAt (f d) (-(d : ℝ) * f d t) t)
    (hfm : ∀ m < d, ∀ t, HasDerivAt (f m) (-(m : ℝ) * f m t + (m * (d - m) : ℝ) * (f (m + 1) t - f m t)) t)
    (hΨ0 : ∀ m, Ψ m 0 = 1)
    (hΨd : ∀ t, HasDerivAt (Ψ d) (-(d : ℝ) * Ψ d t) t)
    (hΨm : ∀ m < d, ∀ t, HasDerivAt (Ψ m) (-(m : ℝ) * Ψ m t + ((d - 1) * (d - m) : ℝ) * (Ψ (m + 1) t - Ψ m t)) t) :
    (∀ m ≤ d, ∀ t, 0 ≤ t → 0 ≤ Ψ m t) ∧
    (∀ m < d, ∀ t, 0 ≤ t → Ψ (m + 1) t ≤ Ψ m t) ∧
    (∀ t, Ψ d t = f d t) ∧
    (∀ t, Ψ (d - 1) t = f (d - 1) t) ∧
    (∀ m ≤ d, ∀ t, 0 ≤ t → Ψ m t ≤ f m t) := by
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
  have hnonneg : ∀ k ≤ d, ∀ t, 0 ≤ t → 0 ≤ Ψ (d - k) t := by
    intro k
    induction k with
    | zero =>
      intro _ t _
      have heq : Ψ d t = Real.exp (-(d : ℝ) * t) :=
        ode_unique (lam := (d : ℝ)) (f := Ψ d) (g := fun s => Real.exp (-(d : ℝ) * s)) (r := fun _ => 0)
          (by simp [hΨ0 d])
          (fun x => by convert hΨd x using 1; ring)
          (fun x => by convert hasDerivAt_exp_mul (-(d : ℝ)) x using 1; ring) t
      simp only [Nat.sub_zero, heq]
      exact Real.exp_nonneg _
    | succ k ih =>
      intro hk t ht
      let m := d - (k + 1)
      have hmlt : m < d := by omega
      have hm1 : m + 1 = d - k := by omega
      have hih : ∀ s, 0 ≤ s → 0 ≤ Ψ (m + 1) s := fun s hs => hm1 ▸ ih (Nat.le_of_succ_le hk) s hs
      refine ode_le_of_deriv (lam := (m : ℝ) + ((d - 1) * (d - m) : ℝ))
        (f := Ψ m) (g := fun _ => 0)
        (rf := fun s => ((d - 1) * (d - m) : ℝ) * Ψ (m + 1) s) (rg := fun _ => 0)
        (by rw [hΨ0 m]; norm_num)
        (fun x => by convert hΨm m hmlt x using 1; ring)
        (fun x => by simpa using hasDerivAt_const x (0 : ℝ))
        (fun s hs => mul_nonneg (mul_nonneg hd1 (sub_nonneg.mpr (by exact_mod_cast le_of_lt hmlt))) (hih s hs))
        t ht
  have hnn_all : ∀ m ≤ d, ∀ t, 0 ≤ t → 0 ≤ Ψ m t := by
    intro m hm t ht
    have heq : d - (d - m) = m := by omega
    rw [← heq]
    exact hnonneg (d - m) (by omega) t ht
  have hanti : ∀ k, k < d → ∀ t, 0 ≤ t → Ψ (d - k) t ≤ Ψ (d - (k + 1)) t := by
    intro k
    induction k with
    | zero =>
      intro hk t ht
      let m := d - 1
      have hmlt : m < d := by omega
      have hmsucc : m + 1 = d := by omega
      refine ode_le_of_deriv (lam := (m : ℝ) + ((d - 1) * (d - m) : ℝ))
        (f := Ψ m) (g := Ψ d)
        (rf := fun s => ((d - 1) * (d - m) : ℝ) * Ψ d s)
        (rg := fun s => ((m : ℝ) + ((d - 1) * (d - m) : ℝ) - (d : ℝ)) * Ψ d s)
        (by rw [hΨ0 m, hΨ0 d])
        (fun x => by convert hΨm m hmlt x using 1; rw [hmsucc]; ring)
        (fun x => by convert hΨd x using 1; ring)
        (fun s hs => by
          have hnn := hnn_all d le_rfl s hs
          have hmle : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_of_lt hmlt
          nlinarith)
        t ht
    | succ k ih =>
      intro hk t ht
      let m := d - (k + 2)
      have hmlt : m < d := by omega
      have hm1 : m + 1 = d - (k + 1) := by omega
      have hm2 : m + 2 = d - k := by omega
      have hm1lt : m + 1 < d := by omega
      have hih : ∀ s, 0 ≤ s → Ψ (m + 2) s ≤ Ψ (m + 1) s := fun s hs => by
        rw [hm2, hm1]; exact ih (by omega) s hs
      have hstep : Ψ (m + 1) t ≤ Ψ m t := by
        refine ode_le_of_deriv (lam := (m : ℝ) + ((d - 1) * (d - m) : ℝ))
          (f := Ψ m) (g := Ψ (m + 1))
          (rf := fun s => ((d - 1) * (d - m) : ℝ) * Ψ (m + 1) s)
          (rg := fun s => ((m : ℝ) + ((d - 1) * (d - m) : ℝ) - ((m + 1 : ℕ) : ℝ)) * Ψ (m + 1) s +
            (((d : ℝ) - 1) * ((d : ℝ) - ((m + 1 : ℕ) : ℝ))) * (Ψ (m + 2) s - Ψ (m + 1) s))
          (by rw [hΨ0 m, hΨ0 (m + 1)])
          (fun x => by convert hΨm m hmlt x using 1; ring)
          (fun x => by convert hΨm (m + 1) hm1lt x using 1; ring)
          (fun s hs => by
            have hnn := hnn_all (m + 1) (le_of_lt hm1lt) s hs
            have hdiff : Ψ (m + 2) s - Ψ (m + 1) s ≤ 0 := sub_nonpos.mpr (hih s hs)
            have hc2 : 0 ≤ ((d : ℝ) - 1) * ((d : ℝ) - ((m + 1 : ℕ) : ℝ)) :=
              mul_nonneg hd1 (sub_nonneg.mpr (by exact_mod_cast le_of_lt hm1lt))
            have hterm2 := mul_nonpos_of_nonneg_of_nonpos hc2 hdiff
            have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
            nlinarith)
          t ht
      simpa [m, hm1] using hstep
  have hanti_all : ∀ m < d, ∀ t, 0 ≤ t → Ψ (m + 1) t ≤ Ψ m t := by
    intro m hm t ht
    have hk : d - (m + 1) < d := by omega
    have h1 : d - (d - (m + 1)) = m + 1 := by omega
    have h2 : d - (d - (m + 1) + 1) = m := by omega
    have := hanti (d - (m + 1)) hk t ht
    rwa [h1, h2] at this
  have hPsid_eq : ∀ t, Ψ d t = f d t := fun t =>
    ode_unique (lam := (d : ℝ)) (r := fun _ => 0) (by rw [hΨ0 d, hf0 d])
      (fun x => by simpa using hΨd x) (fun x => by simpa using hfd x) t
  have hPsid1_eq : ∀ t, Ψ (d - 1) t = f (d - 1) t := by
    intro t
    have hm_lt : d - 1 < d := by omega
    have hm_succ : d - 1 + 1 = d := by omega
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
    refine ode_unique (lam := ((d - 1 : ℕ) : ℝ) + ((d - 1 : ℝ) * ((d : ℝ) - ((d - 1 : ℕ) : ℝ))))
      (r := fun s => ((d - 1 : ℝ) * ((d : ℝ) - ((d - 1 : ℕ) : ℝ))) * f d s)
      (by rw [hΨ0 (d - 1), hf0 (d - 1)]) ?_ ?_ t
    · intro x
      convert hΨm (d - 1) hm_lt x using 1
      rw [hm_succ, hPsid_eq x]
      ring
    · intro x
      convert hfm (d - 1) hm_lt x using 1
      rw [hm_succ, hcast]
      ring
  have hf_anti := (f_props d f hf0 hfd hfm).2
  have hPsi_le_f : ∀ k ≤ d, ∀ t, 0 ≤ t → Ψ (d - k) t ≤ f (d - k) t := by
    intro k
    induction k with
    | zero =>
      intro _ t _
      simp only [Nat.sub_zero, hPsid_eq t, le_refl]
    | succ k ih =>
      intro hk t ht
      let m := d - (k + 1)
      have hmlt : m < d := by omega
      have hm1 : m + 1 = d - k := by omega
      have hih : ∀ s, 0 ≤ s → Ψ (m + 1) s ≤ f (m + 1) s := fun s hs => hm1 ▸ ih (Nat.le_of_succ_le hk) s hs
      refine ode_le_of_deriv (lam := (m : ℝ) + ((d - 1) * (d - m) : ℝ))
        (f := f m) (g := Ψ m)
        (rf := fun s => (((d : ℝ) - 1 - (m : ℝ)) * ((d : ℝ) - (m : ℝ))) * f m s +
          ((m : ℝ) * ((d : ℝ) - (m : ℝ))) * f (m + 1) s)
        (rg := fun s => ((d - 1) * (d - m) : ℝ) * Ψ (m + 1) s)
        (by rw [hf0 m, hΨ0 m])
        (fun x => by convert hfm m hmlt x using 1; ring)
        (fun x => by convert hΨm m hmlt x using 1; ring)
        (fun s hs => by
          have hdm : (0 : ℝ) ≤ (d : ℝ) - (m : ℝ) := sub_nonneg.mpr (by exact_mod_cast le_of_lt hmlt)
          have hdm1 : (0 : ℝ) ≤ (d : ℝ) - 1 - (m : ℝ) := by
            have : m ≤ d - 1 := by omega
            have h1 : (m : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast this
            rw [Nat.cast_sub hd, Nat.cast_one] at h1
            linarith
          have hf1 := hf_anti m hmlt s hs
          have hihs := hih s hs
          have h1 : (((d : ℝ) - 1 - (m : ℝ)) * ((d : ℝ) - (m : ℝ))) * f (m + 1) s ≤
              (((d : ℝ) - 1 - (m : ℝ)) * ((d : ℝ) - (m : ℝ))) * f m s :=
            mul_le_mul_of_nonneg_left hf1 (mul_nonneg hdm1 hdm)
          have h2 : (((d : ℝ) - 1) * ((d : ℝ) - (m : ℝ))) * Ψ (m + 1) s ≤
              (((d : ℝ) - 1) * ((d : ℝ) - (m : ℝ))) * f (m + 1) s :=
            mul_le_mul_of_nonneg_left hihs (mul_nonneg hd1 hdm)
          have hsum : (((d : ℝ) - 1 - (m : ℝ)) * ((d : ℝ) - (m : ℝ))) * f (m + 1) s +
              ((m : ℝ) * ((d : ℝ) - (m : ℝ))) * f (m + 1) s =
              (((d : ℝ) - 1) * ((d : ℝ) - (m : ℝ))) * f (m + 1) s := by ring
          linarith)
        t ht
  refine ⟨hnn_all, hanti_all, hPsid_eq, hPsid1_eq, ?_⟩
  intro m hm t ht
  have heq : d - (d - m) = m := by omega
  rw [← heq]
  exact hPsi_le_f (d - m) (by omega) t ht

private lemma Psi_anti_le (d : ℕ) (Ψ : ℕ → ℝ → ℝ)
    (hanti : ∀ m < d, ∀ t, 0 ≤ t → Ψ (m + 1) t ≤ Ψ m t)
    {m1 m2 : ℕ} (hm : m1 ≤ m2) (h2 : m2 ≤ d) (t : ℝ) (ht : 0 ≤ t) :
    Ψ m2 t ≤ Ψ m1 t := by
  induction hm with
  | refl => exact le_rfl
  | @step k hmk ih => exact le_trans (hanti k (by omega) t ht) (ih (by omega))

private lemma q_ge_Psi {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ) (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) (S : Finset V) (j : S)
    (q : Finset S → ℝ → ℝ)
    (hq0 : ∀ A, j ∉ A → q A 0 = 1)
    (hqd : ∀ A, j ∉ A → ∀ t, HasDerivAt (q A)
      (-(∑ v ∈ Aᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ)) * q A t +
        ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) t) t)
    (Ψ : ℕ → ℝ → ℝ)
    (hΨ0 : ∀ m, Ψ m 0 = 1)
    (hΨd : ∀ t, HasDerivAt (Ψ d) (-(d : ℝ) * Ψ d t) t)
    (hΨm : ∀ m < d, ∀ t, HasDerivAt (Ψ m) (-(m : ℝ) * Ψ m t + ((d - 1) * (d - m) : ℝ) * (Ψ (m + 1) t - Ψ m t)) t)
    (hΨanti : ∀ m < d, ∀ t, 0 ≤ t → Ψ (m + 1) t ≤ Ψ m t) :
    let Nj : Finset S := Finset.univ.filter fun u : S => G.Adj u.val j.val
    ∀ A : Finset S, j ∉ A → ∀ t, 0 ≤ t → Ψ (A ∩ Nj).card t ≤ q A t := by
  intro Nj
  have hNj_card : Nj.card ≤ d := by
    have hEq : Nj = Finset.univ.filter fun u : S => G.Adj j.val u.val := by
      ext u; simp [Nj, G.adj_comm]
    rw [hEq]
    exact graph_deg_le G d hreg S j
  have hjNj : j ∉ Nj := by simp [Nj]
  have hmain : ∀ n : ℕ, ∀ A : Finset S, j ∉ A → Fintype.card S - A.card = n →
      ∀ t, 0 ≤ t → Ψ (A ∩ Nj).card t ≤ q A t := by
    intro n
    induction n with
    | zero =>
      intro A hjA hcard t _
      have hAle : A.card < Fintype.card S := by
        have hlt : A.card < (insert j A).card := by
          rw [Finset.card_insert_of_notMem hjA]; omega
        exact lt_of_lt_of_le hlt (Finset.card_le_univ _)
      omega
    | succ n ih =>
      intro A hjA hcard t ht
      let m := (A ∩ Nj).card
      have hm_le : m ≤ d := le_trans (Finset.card_le_card Finset.inter_subset_right) hNj_card
      let B := Nj \ A
      let W := (insert j (A ∪ Nj))ᶜ
      have hBW_disj : Disjoint B W := by
        rw [Finset.disjoint_left]
        intro v hvB hvW
        have hvNj : v ∈ Nj := (Finset.mem_sdiff.mp hvB).1
        exact (Finset.mem_compl.mp hvW) (Finset.mem_insert_of_mem (Finset.mem_union_right A hvNj))
      have hBW_union : B ∪ W = (insert j A)ᶜ := by
        ext v
        simp only [B, W, Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_insert, not_or]
        constructor
        · rintro (⟨hvNj, hvA⟩ | ⟨hvj, hvA, _⟩)
          · exact ⟨fun h => hjNj (h ▸ hvNj), hvA⟩
          · exact ⟨hvj, hvA⟩
        · rintro ⟨hvj, hvA⟩
          by_cases hvNj : v ∈ Nj
          · exact Or.inl ⟨hvNj, hvA⟩
          · exact Or.inr ⟨hvj, hvA, hvNj⟩
      let r1 : ℕ := ∑ v ∈ B, (A.filter fun u : S => G.Adj u.val v.val).card
      let r0 : ℕ := ∑ v ∈ W, (A.filter fun u : S => G.Adj u.val v.val).card
      have hexit : ∑ v ∈ Aᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) =
          (m : ℝ) + (r1 : ℝ) + (r0 : ℝ) := by
        have hjmem : j ∈ Aᶜ := Finset.mem_compl.mpr hjA
        rw [← Finset.add_sum_erase _ _ hjmem]
        have herase : Aᶜ.erase j = (insert j A)ᶜ := by ext v; simp
        rw [herase, ← hBW_union, Finset.sum_union hBW_disj]
        have hjfilt : (A.filter fun u : S => G.Adj u.val j.val) = A ∩ Nj := by
          ext u; simp [Nj]
        rw [hjfilt]
        push_cast [r1, r0]
        ring
      have hih_B : ∀ v ∈ B, ∀ s, 0 ≤ s → Ψ (m + 1) s ≤ q (insert v A) s := by
        intro v hvB s hs
        have hvNj : v ∈ Nj := (Finset.mem_sdiff.mp hvB).1
        have hvA : v ∉ A := (Finset.mem_sdiff.mp hvB).2
        have hvj : v ≠ j := fun h => hjNj (h ▸ hvNj)
        have hj_ins : j ∉ insert v A := by simp [hvj.symm, hjA]
        have hcard_ins : Fintype.card S - (insert v A).card = n := by
          rw [Finset.card_insert_of_notMem hvA]; omega
        have hm_ins : (insert v A ∩ Nj).card = m + 1 := by
          have heq : insert v A ∩ Nj = insert v (A ∩ Nj) := by
            ext u; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
            · rintro ⟨rfl | huA, huNj⟩; exact Or.inl rfl; exact Or.inr ⟨huA, huNj⟩
            · rintro (rfl | ⟨huA, huNj⟩); exact ⟨Or.inl rfl, hvNj⟩; exact ⟨Or.inr huA, huNj⟩
          rw [heq, Finset.card_insert_of_notMem (fun h => hvA (Finset.mem_inter.mp h).1)]
        simpa [hm_ins] using ih (insert v A) hj_ins hcard_ins s hs
      have hih_W : ∀ v ∈ W, ∀ s, 0 ≤ s → Ψ m s ≤ q (insert v A) s := by
        intro v hvW s hs
        have hvW' : v ≠ j ∧ v ∉ A ∧ v ∉ Nj := by
          simpa [W, not_or] using hvW
        have hj_ins : j ∉ insert v A := by simp [hvW'.1.symm, hjA]
        have hcard_ins : Fintype.card S - (insert v A).card = n := by
          rw [Finset.card_insert_of_notMem hvW'.2.1]; omega
        have hm_ins : (insert v A ∩ Nj).card = m := by
          have heq : insert v A ∩ Nj = A ∩ Nj := by
            ext u; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
            · rintro ⟨rfl | huA, huNj⟩; exact (hvW'.2.2 huNj).elim; exact ⟨huA, huNj⟩
            · rintro ⟨huA, huNj⟩; exact ⟨Or.inr huA, huNj⟩
          rw [heq]
        simpa [hm_ins] using ih (insert v A) hj_ins hcard_ins s hs
      have hB_card : B.card ≤ d - m := by
        have h1 : B.card + m = Nj.card := by
          have hdisj : Disjoint B (A ∩ Nj) := by
            rw [Finset.disjoint_left]
            intro v hvB hvI
            exact (Finset.mem_sdiff.mp hvB).2 (Finset.mem_inter.mp hvI).1
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1; ext v; simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        omega
      have hr1_le : r1 ≤ (d - 1) * (d - m) := by
        calc
          r1 = ∑ v ∈ B, (A.filter fun u : S => G.Adj u.val v.val).card := rfl
          _ ≤ ∑ _v ∈ B, (d - 1) := by
            refine Finset.sum_le_sum fun v hvB => ?_
            have hvNj : G.Adj v.val j.val := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hvB).1).2
            exact graph_ecut_B_le G d hreg S j A hjA v hvNj
          _ = B.card * (d - 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (d - m) * (d - 1) := Nat.mul_le_mul_right _ hB_card
          _ = (d - 1) * (d - m) := mul_comm _ _
      by_cases hmd : m = d
      · have hB_empty : B = ∅ := by
          rw [Finset.card_eq_zero.symm]; omega
        have hr1_zero : r1 = 0 := by simp [r1, hB_empty]
        refine ode_le_of_deriv (lam := (d : ℝ) + (r0 : ℝ))
          (f := q A) (g := Ψ d)
          (rf := fun s => ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) s)
          (rg := fun s => (r0 : ℝ) * Ψ d s)
          (by rw [hq0 A hjA, hΨ0 d])
          (fun x => by
            have h := hqd A hjA x
            rw [hexit, hmd, hr1_zero] at h
            convert h using 1; ring)
          (fun x => by convert hΨd x using 1; ring)
          (fun s hs => by
            rw [← hBW_union, Finset.sum_union hBW_disj, hB_empty, Finset.sum_empty, zero_add]
            have hsum_ge : (r0 : ℝ) * Ψ d s ≤ ∑ v ∈ W, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) s := by
              have hr0_eq : (r0 : ℝ) * Ψ d s = ∑ v ∈ W, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * Ψ d s := by
                simp only [r0, Nat.cast_sum, Finset.sum_mul]
              rw [hr0_eq]
              refine Finset.sum_le_sum fun v hvW => ?_
              exact mul_le_mul_of_nonneg_left (hmd ▸ hih_W v hvW s hs) (Nat.cast_nonneg _)
            exact hsum_ge)
          t ht |> fun h => by simpa [m, hmd] using h
      · have hmlt : m < d := by omega
        refine ode_le_of_deriv (lam := (m : ℝ) + (r1 : ℝ) + (r0 : ℝ))
          (f := q A) (g := Ψ m)
          (rf := fun s => ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) s)
          (rg := fun s => ((r1 : ℝ) + (r0 : ℝ)) * Ψ m s + ((d - 1) * (d - m) : ℝ) * (Ψ (m + 1) s - Ψ m s))
          (by rw [hq0 A hjA, hΨ0 m])
          (fun x => by
            have h := hqd A hjA x
            rw [hexit] at h
            exact h)
          (fun x => by convert hΨm m hmlt x using 1; ring)
          (fun s hs => by
            rw [← hBW_union, Finset.sum_union hBW_disj]
            have hB_ge : (r1 : ℝ) * Ψ (m + 1) s ≤ ∑ v ∈ B, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) s := by
              have hr1_eq : (r1 : ℝ) * Ψ (m + 1) s = ∑ v ∈ B, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * Ψ (m + 1) s := by
                simp only [r1, Nat.cast_sum, Finset.sum_mul]
              rw [hr1_eq]
              exact Finset.sum_le_sum fun v hvB => mul_le_mul_of_nonneg_left (hih_B v hvB s hs) (Nat.cast_nonneg _)
            have hW_ge : (r0 : ℝ) * Ψ m s ≤ ∑ v ∈ W, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) s := by
              have hr0_eq : (r0 : ℝ) * Ψ m s = ∑ v ∈ W, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * Ψ m s := by
                simp only [r0, Nat.cast_sum, Finset.sum_mul]
              rw [hr0_eq]
              exact Finset.sum_le_sum fun v hvW => mul_le_mul_of_nonneg_left (hih_W v hvW s hs) (Nat.cast_nonneg _)
            have hr1_real : (r1 : ℝ) ≤ ((d : ℝ) - 1) * ((d : ℝ) - (m : ℝ)) := by
              have h1 : (r1 : ℝ) ≤ (((d - 1) * (d - m) : ℕ) : ℝ) := by exact_mod_cast hr1_le
              rw [Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one, Nat.cast_sub (le_of_lt hmlt)] at h1
              exact h1
            have hdiff : Ψ (m + 1) s - Ψ m s ≤ 0 := sub_nonpos.mpr (hΨanti m hmlt s hs)
            nlinarith)
          t ht
  intro A hjA t ht
  exact hmain (Fintype.card S - A.card) A hjA rfl t ht

private lemma case_d_le_4 {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ)
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (hreg : G.IsRegularOfDegree d) (S : Finset V) (i j : S)
    (hij : G.Adj i.val j.val) (hS : ∀ v, G.Adj i.val v → v ∈ S)
    (f : ℕ → ℝ → ℝ)
    (hf0 : ∀ m, f m 0 = 1)
    (hfd : ∀ t, HasDerivAt (f d) (-(d : ℝ) * f d t) t)
    (hfm : ∀ m < d, ∀ t, HasDerivAt (f m) (-(m : ℝ) * f m t + (m * (d - m) : ℝ) * (f (m + 1) t - f m t)) t)
    (q : Finset S → ℝ → ℝ)
    (hq0 : ∀ A, j ∉ A → q A 0 = 1)
    (hqd : ∀ A, j ∉ A → ∀ t, HasDerivAt (q A)
      (-(∑ v ∈ Aᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ)) * q A t +
        ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) t) t)
    (t : ℝ) (ht : 0 ≤ t) :
    f 1 t ≤ q {i} t := by
  obtain ⟨Ψ, _, hΨ0, hΨd, hΨm⟩ := exists_ode_Psi d
  obtain ⟨hΨnn, hΨanti, hΨd_eq, hΨd1_eq, _⟩ := Psi_props d hd1 f Ψ hf0 hfd hfm hΨ0 hΨd hΨm
  obtain ⟨hfnn, hfanti⟩ := f_props d f hf0 hfd hfm
  let Nj : Finset S := Finset.univ.filter fun u : S => G.Adj u.val j.val
  have hqPsi : ∀ A : Finset S, j ∉ A → ∀ s, 0 ≤ s → Ψ (A ∩ Nj).card s ≤ q A s :=
    q_ge_Psi G d hd1 hreg S j q hq0 hqd Ψ hΨ0 hΨd hΨm hΨanti
  have hne : i ≠ j := fun h => G.ne_of_adj hij (congrArg Subtype.val h)
  have hj_i : j ∉ ({i} : Finset S) := by simp [hne.symm]
  have hiNj : i ∈ Nj := by simp [Nj, hij]
  have hm_i : (({i} : Finset S) ∩ Nj).card = 1 := by
    have : ({i} : Finset S) ∩ Nj = {i} := by ext u; simp [hiNj]
    rw [this, Finset.card_singleton]
  have hNj_le : Nj.card ≤ d := by
    have hEq : Nj = Finset.univ.filter fun u : S => G.Adj j.val u.val := by
      ext u; simp [Nj, G.adj_comm]
    rw [hEq]
    exact graph_deg_le G d hreg S j
  -- Helper: any A with (A ∩ Nj).card ≤ d - 1 satisfies f (d - 1) s ≤ q A s
  have hq_ge_fd1 : ∀ A : Finset S, j ∉ A → (A ∩ Nj).card ≤ d - 1 → ∀ s, 0 ≤ s → f (d - 1) s ≤ q A s := by
    intro A hjA hmA s hs
    rw [← hΨd1_eq s]
    exact le_trans (Psi_anti_le d Ψ hΨanti hmA (by omega) s hs) (hqPsi A hjA s hs)
  -- Helper for 1-step from {i} when all neighbors u of i (u ≠ j) have q {i, u} ≥ f 2
  have hstep_i : (2 ≤ d) →
      (∀ u ∈ (insert j ({i} : Finset S))ᶜ, G.Adj i.val u.val → ∀ s, 0 ≤ s → f 2 s ≤ q (insert u {i}) s) →
      f 1 t ≤ q {i} t := by
    intro hd2 hnb
    let r_i : ℕ := ∑ v ∈ (insert j ({i} : Finset S))ᶜ, (({i} : Finset S).filter fun u : S => G.Adj u.val v.val).card
    have hexit_i : ∑ v ∈ ({i} : Finset S)ᶜ, ((({i} : Finset S).filter fun u : S => G.Adj u.val v.val).card : ℝ) =
        1 + (r_i : ℝ) := by
      have hjmem : j ∈ ({i} : Finset S)ᶜ := Finset.mem_compl.mpr hj_i
      rw [← Finset.add_sum_erase _ _ hjmem]
      have herase : ({i} : Finset S)ᶜ.erase j = (insert j ({i} : Finset S))ᶜ := by ext v; simp
      rw [herase]
      have hjf : (({i} : Finset S).filter fun u : S => G.Adj u.val j.val).card = 1 := by
        have : ({i} : Finset S).filter (fun u : S => G.Adj u.val j.val) = {i} := by
          ext u; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
          rintro rfl; exact hij
        rw [this, Finset.card_singleton]
      rw [hjf]
      simp [r_i]
    have hr_le : r_i ≤ d - 1 := by
      have htot := graph_exitRate_add_internal G d hreg S {i}
      have h1 : (∑ v ∈ ({i} : Finset S)ᶜ, (({i} : Finset S).filter fun u : S => G.Adj u.val v.val).card) ≤ d := by
        simpa using Nat.le_trans (Nat.le_add_right _ _) htot
      have h2 : (∑ v ∈ ({i} : Finset S)ᶜ, (({i} : Finset S).filter fun u : S => G.Adj u.val v.val).card) = 1 + r_i := by
        have hcast : ((∑ v ∈ ({i} : Finset S)ᶜ, (({i} : Finset S).filter fun u : S => G.Adj u.val v.val).card : ℕ) : ℝ) =
            ((1 + r_i : ℕ) : ℝ) := by
          simpa [Nat.cast_sum] using hexit_i
        exact_mod_cast hcast
      omega
    refine ode_le_of_deriv (lam := 1 + (r_i : ℝ))
      (f := q {i}) (g := f 1)
      (rf := fun s => ∑ v ∈ (insert j ({i} : Finset S))ᶜ,
        ((({i} : Finset S).filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v {i}) s)
      (rg := fun s => (r_i : ℝ) * f 1 s + (1 * ((d : ℝ) - 1)) * (f 2 s - f 1 s))
      (by rw [hq0 {i} hj_i, hf0 1])
      (fun x => by
        have h := hqd {i} hj_i x
        rw [hexit_i] at h
        exact h)
      (fun x => by convert hfm 1 (by omega) x using 1; ring)
      (fun s hs => by
        have hsum_ge : (r_i : ℝ) * f 2 s ≤ ∑ v ∈ (insert j ({i} : Finset S))ᶜ,
            ((({i} : Finset S).filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v {i}) s := by
          have hr_eq : (r_i : ℝ) * f 2 s = ∑ v ∈ (insert j ({i} : Finset S))ᶜ,
              ((({i} : Finset S).filter fun u : S => G.Adj u.val v.val).card : ℝ) * f 2 s := by
            simp only [r_i, Nat.cast_sum, Finset.sum_mul]
          rw [hr_eq]
          refine Finset.sum_le_sum fun v hv => ?_
          by_cases hadj : G.Adj i.val v.val
          · exact mul_le_mul_of_nonneg_left (hnb v hv hadj s hs) (Nat.cast_nonneg _)
          · have hz : (({i} : Finset S).filter fun u : S => G.Adj u.val v.val).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro u hu; simp only [Finset.mem_singleton] at hu; subst hu; exact hadj
            simp [hz]
        have hr_real : (r_i : ℝ) ≤ (d : ℝ) - 1 := by
          have h1 : (r_i : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hr_le
          rwa [Nat.cast_sub hd1, Nat.cast_one] at h1
        have hdiff : f 2 s - f 1 s ≤ 0 := sub_nonpos.mpr (hfanti 1 (by omega) s hs)
        nlinarith)
      t ht
  -- Case split on d ∈ {1, 2, 3, 4}
  interval_cases d
  · -- d = 1
    rw [← hΨd_eq t, ← hm_i]
    exact hqPsi {i} hj_i t ht
  · -- d = 2
    rw [← hΨd1_eq t]
    simpa [hm_i] using hqPsi {i} hj_i t ht
  · -- d = 3
    refine hstep_i (by omega) ?_
    intro u hu _ s hs
    have hj_ins : j ∉ insert u ({i} : Finset S) := by
      have huj : u ≠ j := fun h => (Finset.mem_compl.mp hu) (h ▸ Finset.mem_insert_self j {i})
      simp [huj.symm, hj_i]
    have hm_le : (insert u ({i} : Finset S) ∩ Nj).card ≤ 2 := by
      calc (insert u ({i} : Finset S) ∩ Nj).card ≤ (insert u ({i} : Finset S)).card :=
            Finset.card_le_card Finset.inter_subset_left
        _ ≤ 2 := by
            have := Finset.card_insert_le u ({i} : Finset S)
            simpa using this
    exact hq_ge_fd1 (insert u {i}) hj_ins hm_le s hs
  · -- d = 4
    refine hstep_i (by omega) ?_
    intro u hu hiu s hs
    let A : Finset S := insert u {i}
    have hui : u ≠ i := fun h => G.ne_of_adj hiu (congrArg Subtype.val h).symm
    have huj : u ≠ j := fun h => (Finset.mem_compl.mp hu) (h ▸ Finset.mem_insert_self j {i})
    have hjA : j ∉ A := by simp [A, huj.symm, hj_i]
    have hAcard : A.card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hui]), Finset.card_singleton]
    let mA : ℕ := (A ∩ Nj).card
    have hmA_le : mA ≤ 2 := by
      calc mA ≤ A.card := Finset.card_le_card Finset.inter_subset_left
        _ = 2 := hAcard
    let rA : ℕ := ∑ v ∈ (insert j A)ᶜ, (A.filter fun x : S => G.Adj x.val v.val).card
    have hexitA : ∑ v ∈ Aᶜ, ((A.filter fun x : S => G.Adj x.val v.val).card : ℝ) = (mA : ℝ) + (rA : ℝ) := by
      have hjmem : j ∈ Aᶜ := Finset.mem_compl.mpr hjA
      rw [← Finset.add_sum_erase _ _ hjmem]
      have herase : Aᶜ.erase j = (insert j A)ᶜ := by ext v; simp
      rw [herase]
      have hjf : (A.filter fun x : S => G.Adj x.val j.val) = A ∩ Nj := by ext x; simp [Nj]
      rw [hjf]
      simp [mA, rA]
    have hmr_le : mA + rA ≤ 6 := by
      have htot := graph_exitRate_add_internal G 4 hreg S A
      have hint : 2 ≤ ∑ x ∈ A, (A.filter fun y : S => G.Adj x.val y.val).card := by
        have heq := graph_internal_insert G S {i} u (by simp [hui])
        have h1 : (({i} : Finset S).filter fun x : S => G.Adj x.val u.val).card = 1 := by
          have : ({i} : Finset S).filter (fun x : S => G.Adj x.val u.val) = {i} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
            rintro rfl; exact hiu
          rw [this, Finset.card_singleton]
        change 2 ≤ ∑ x ∈ (insert u {i} : Finset S), ((insert u {i} : Finset S).filter fun y : S => G.Adj x.val y.val).card
        rw [heq, h1]; omega
      have hcast : ((∑ v ∈ Aᶜ, (A.filter fun x : S => G.Adj x.val v.val).card : ℕ) : ℝ) = ((mA + rA : ℕ) : ℝ) := by
        simpa [Nat.cast_sum] using hexitA
      have hex : ∑ v ∈ Aᶜ, (A.filter fun x : S => G.Adj x.val v.val).card = mA + rA := by exact_mod_cast hcast
      rw [hAcard, hex] at htot
      omega
    refine ode_le_of_deriv (lam := (mA : ℝ) + (rA : ℝ))
      (f := q A) (g := f 2)
      (rf := fun x => ∑ v ∈ (insert j A)ᶜ, ((A.filter fun y : S => G.Adj y.val v.val).card : ℝ) * q (insert v A) x)
      (rg := fun x => ((mA : ℝ) + (rA : ℝ) - 2) * f 2 x + (2 * (4 - 2)) * (f 3 x - f 2 x))
      (by rw [hq0 A hjA, hf0 2])
      (fun x => by
        have h := hqd A hjA x
        rw [hexitA] at h
        exact h)
      (fun x => by convert hfm 2 (by omega) x using 1; norm_num; ring)
      (fun x hx => by
        have hsum_ge : (rA : ℝ) * f 3 x ≤
            ∑ v ∈ (insert j A)ᶜ, ((A.filter fun y : S => G.Adj y.val v.val).card : ℝ) * q (insert v A) x := by
          have hr_eq : (rA : ℝ) * f 3 x =
              ∑ v ∈ (insert j A)ᶜ, ((A.filter fun y : S => G.Adj y.val v.val).card : ℝ) * f 3 x := by
            simp only [rA, Nat.cast_sum, Finset.sum_mul]
          rw [hr_eq]
          refine Finset.sum_le_sum fun v hv => ?_
          have hvj : v ≠ j := fun h => (Finset.mem_compl.mp hv) (h ▸ Finset.mem_insert_self j A)
          have hj_ins : j ∉ insert v A := by simp [hvj.symm, hjA]
          have hm_ins : (insert v A ∩ Nj).card ≤ 3 := by
            calc (insert v A ∩ Nj).card ≤ (insert v A).card := Finset.card_le_card Finset.inter_subset_left
              _ ≤ A.card + 1 := Finset.card_insert_le v A
              _ = 3 := by omega
          exact mul_le_mul_of_nonneg_left (hq_ge_fd1 (insert v A) hj_ins hm_ins x hx) (Nat.cast_nonneg _)
        have hmA_r : (mA : ℝ) ≤ 2 := by exact_mod_cast hmA_le
        have hmr_r : (mA : ℝ) + (rA : ℝ) ≤ 6 := by exact_mod_cast hmr_le
        have hf2nn := hfnn 2 (by omega) x hx
        have hf3nn := hfnn 3 (by omega) x hx
        have hf23 := hfanti 2 (by omega) x hx
        by_cases hr4 : (rA : ℝ) ≤ 4
        · nlinarith
        · nlinarith)
      s hs

/-! ### Section 4: Unconditional Continuous-Time Degree-6 Proof for `d = 5` -/

private lemma case_d5 {V : Type} (G : SimpleGraph V) [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 5) (S : Finset V) (i j : S)
    (hij : G.Adj i.val j.val)
    (f : ℕ → ℝ → ℝ)
    (hf0 : ∀ m, f m 0 = 1)
    (hfd : ∀ t, HasDerivAt (f 5) (-(5 : ℝ) * f 5 t) t)
    (hfm : ∀ m < 5, ∀ t, HasDerivAt (f m) (-(m : ℝ) * f m t + (m * (5 - m) : ℝ) * (f (m + 1) t - f m t)) t)
    (q : Finset S → ℝ → ℝ)
    (hq0 : ∀ A, j ∉ A → q A 0 = 1)
    (hqd : ∀ A, j ∉ A → ∀ t, HasDerivAt (q A)
      (-(∑ v ∈ Aᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ)) * q A t +
        ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) t) t)
    (t : ℝ) (ht : 0 ≤ t) :
    f 1 t ≤ q {i} t := by
  obtain ⟨Ψ, _, hΨ0, hΨd, hΨm⟩ := exists_ode_Psi 5
  obtain ⟨hΨnn, hΨanti, hΨ5_eq, hΨ4_eq, hΨ_le_f⟩ := Psi_props 5 (by omega) f Ψ hf0 hfd hfm hΨ0 hΨd hΨm
  obtain ⟨hfnn, hfanti⟩ := f_props 5 f hf0 hfd hfm
  let Nj : Finset S := Finset.univ.filter fun u : S => G.Adj u.val j.val
  have hqPsi : ∀ A : Finset S, j ∉ A → ∀ s, 0 ≤ s → Ψ (A ∩ Nj).card s ≤ q A s :=
    q_ge_Psi G 5 (by omega) hreg S j q hq0 hqd Ψ hΨ0 hΨd hΨm hΨanti
  have hNj_le : Nj.card ≤ 5 := by
    have hEq : Nj = Finset.univ.filter fun u : S => G.Adj j.val u.val := by
      ext u; simp [Nj, G.adj_comm]
    rw [hEq]
    exact graph_deg_le G 5 hreg S j
  -- Explicit closed forms for f5, f4, f3, f2, Ψ3, Φ29
  let f5e : ℝ → ℝ := fun x => Real.exp (-5 * x)
  let f4e : ℝ → ℝ := fun x => (4 / 3 : ℝ) * Real.exp (-5 * x) - (1 / 3 : ℝ) * Real.exp (-8 * x)
  let f3e : ℝ → ℝ := fun x => 2 * Real.exp (-5 * x) - 2 * Real.exp (-8 * x) + Real.exp (-9 * x)
  let f2e : ℝ → ℝ := fun x => 4 * Real.exp (-5 * x) + (3 - 12 * x) * Real.exp (-8 * x) - 6 * Real.exp (-9 * x)
  let P3e : ℝ → ℝ := fun x => (16 / 9 : ℝ) * Real.exp (-5 * x) - (8 / 9 : ℝ) * Real.exp (-8 * x) + (1 / 9 : ℝ) * Real.exp (-11 * x)
  let Phi : ℝ → ℝ := fun x => (8 / 3 : ℝ) * Real.exp (-5 * x) - (8 / 3 : ℝ) * Real.exp (-8 * x) + (1 + x) * Real.exp (-11 * x)
  have hf5_eq : ∀ x, f 5 x = f5e x := fun x =>
    ode_unique (lam := 5) (r := fun _ => 0) (by simp [hf0 5, f5e]) (fun s => by simpa using hfd s)
      (fun s => by simpa [f5e] using hasDerivAt_exp_mul (-5) s) x
  have hf4_eq : ∀ x, f 4 x = f4e x := by
    intro x
    refine ode_unique (lam := 8) (r := fun s => 4 * f5e s) (by simp [hf0 4, f4e]; ring)
      (fun s => by convert hfm 4 (by omega) s using 1; rw [hf5_eq s]; norm_num; ring) ?_ x
    intro s
    have h1 := ((hasDerivAt_exp_mul (-5) s).const_mul (4 / 3 : ℝ)).sub
      ((hasDerivAt_exp_mul (-8) s).const_mul (1 / 3 : ℝ))
    have hfn : (fun y => (4 / 3 : ℝ) * Real.exp (-5 * y) - (1 / 3 : ℝ) * Real.exp (-8 * y)) = f4e := rfl
    have heq : (4 / 3 : ℝ) * (-5 * Real.exp (-5 * s)) - (1 / 3 : ℝ) * (-8 * Real.exp (-8 * s)) =
        -8 * f4e s + 4 * f5e s := by dsimp only [f4e, f5e]; ring
    exact heq ▸ (hfn ▸ h1)
  have hf3_eq : ∀ x, f 3 x = f3e x := by
    intro x
    refine ode_unique (lam := 9) (r := fun s => 6 * f4e s) (by simp [hf0 3, f3e])
      (fun s => by convert hfm 3 (by omega) s using 1; rw [hf4_eq s]; norm_num; ring) ?_ x
    intro s
    have h1 := (((hasDerivAt_exp_mul (-5) s).const_mul 2).sub
      ((hasDerivAt_exp_mul (-8) s).const_mul 2)).add (hasDerivAt_exp_mul (-9) s)
    have hfn : (fun y => 2 * Real.exp (-5 * y) - 2 * Real.exp (-8 * y) + Real.exp (-9 * y)) = f3e := rfl
    have heq : 2 * (-5 * Real.exp (-5 * s)) - 2 * (-8 * Real.exp (-8 * s)) + -9 * Real.exp (-9 * s) =
        -9 * f3e s + 6 * f4e s := by dsimp only [f3e, f4e]; ring
    exact heq ▸ (hfn ▸ h1)
  have hf2_eq : ∀ x, f 2 x = f2e x := by
    intro x
    refine ode_unique (lam := 8) (r := fun s => 6 * f3e s) (by simp [hf0 2, f2e]; ring)
      (fun s => by convert hfm 2 (by omega) s using 1; rw [hf3_eq s]; norm_num; ring) ?_ x
    intro s
    have hlin : HasDerivAt (fun y : ℝ => 3 - 12 * y) (-12) s := by
      have h0 := ((hasDerivAt_id s).const_mul (-12 : ℝ)).const_add (3 : ℝ)
      have hfn0 : (fun y : ℝ => 3 + -12 * y) = (fun y : ℝ => 3 - 12 * y) := by funext y; ring
      have heq0 : (-12 : ℝ) * 1 = -12 := by ring
      exact heq0 ▸ (hfn0 ▸ h0)
    have h1 := (((hasDerivAt_exp_mul (-5) s).const_mul 4).add
      (hlin.mul (hasDerivAt_exp_mul (-8) s))).sub ((hasDerivAt_exp_mul (-9) s).const_mul 6)
    have hfn : (fun y => 4 * Real.exp (-5 * y) + (3 - 12 * y) * Real.exp (-8 * y) - 6 * Real.exp (-9 * y)) = f2e := rfl
    have heq : 4 * (-5 * Real.exp (-5 * s)) + (-12 * Real.exp (-8 * s) + (3 - 12 * s) * (-8 * Real.exp (-8 * s))) -
        6 * (-9 * Real.exp (-9 * s)) = -8 * f2e s + 6 * f3e s := by dsimp only [f2e, f3e]; ring
    exact heq ▸ (hfn ▸ h1)
  have hP3_eq : ∀ x, Ψ 3 x = P3e x := by
    intro x
    refine ode_unique (lam := 11) (r := fun s => 8 * f4e s) (by simp [hΨ0 3, P3e]; ring)
      (fun s => by convert hΨm 3 (by omega) s using 1; rw [hΨ4_eq s, hf4_eq s]; norm_num; ring) ?_ x
    intro s
    have h1 := (((hasDerivAt_exp_mul (-5) s).const_mul (16 / 9 : ℝ)).sub
      ((hasDerivAt_exp_mul (-8) s).const_mul (8 / 9 : ℝ))).add
      ((hasDerivAt_exp_mul (-11) s).const_mul (1 / 9 : ℝ))
    have hfn : (fun y => (16 / 9 : ℝ) * Real.exp (-5 * y) - (8 / 9 : ℝ) * Real.exp (-8 * y) +
        (1 / 9 : ℝ) * Real.exp (-11 * y)) = P3e := rfl
    have heq : (16 / 9 : ℝ) * (-5 * Real.exp (-5 * s)) - (8 / 9 : ℝ) * (-8 * Real.exp (-8 * s)) +
        (1 / 9 : ℝ) * (-11 * Real.exp (-11 * s)) = -11 * P3e s + 8 * f4e s := by dsimp only [P3e, f4e]; ring
    exact heq ▸ (hfn ▸ h1)
  have hPhi_deriv : ∀ s, HasDerivAt Phi (-11 * Phi s + 9 * P3e s) s := by
    intro s
    have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 s := (hasDerivAt_id s).const_add (1 : ℝ)
    have h1 := (((hasDerivAt_exp_mul (-5) s).const_mul (8 / 3 : ℝ)).sub
      ((hasDerivAt_exp_mul (-8) s).const_mul (8 / 3 : ℝ))).add
      (hlin.mul (hasDerivAt_exp_mul (-11) s))
    have hfn : (fun y => (8 / 3 : ℝ) * Real.exp (-5 * y) - (8 / 3 : ℝ) * Real.exp (-8 * y) +
        (1 + y) * Real.exp (-11 * y)) = Phi := rfl
    have heq : (8 / 3 : ℝ) * (-5 * Real.exp (-5 * s)) - (8 / 3 : ℝ) * (-8 * Real.exp (-8 * s)) +
        (1 * Real.exp (-11 * s) + (1 + s) * (-11 * Real.exp (-11 * s))) = -11 * Phi s + 9 * P3e s := by
      dsimp only [Phi, P3e]; ring
    exact heq ▸ (hfn ▸ h1)
  -- Four algebraic positivity inequalities via u = exp s - 1 ≥ 0 and 0 ≤ s ≤ u
  have h_ineqs : ∀ s, 0 ≤ s →
      P3e s ≤ Phi s ∧ f3e s ≤ Phi s ∧ 2 * f3e s ≤ Phi s + P3e s ∧ 2 * f3e s ≤ f2e s + P3e s := by
    intro s hs
    let u : ℝ := Real.exp s - 1
    have hu : 0 ≤ u := by
      have := Real.add_one_le_exp s; dsimp only [u]; linarith
    have hsu : s ≤ u := by
      have := Real.add_one_le_exp s; dsimp only [u]; linarith
    have he1 : Real.exp s = 1 + u := by dsimp only [u]; ring
    have he5 : Real.exp (11 * s) * Real.exp (-5 * s) = (1 + u) ^ 6 := by
      rw [← Real.exp_add, ← he1, ← Real.exp_nat_mul]; congr 1; ring
    have he8 : Real.exp (11 * s) * Real.exp (-8 * s) = (1 + u) ^ 3 := by
      rw [← Real.exp_add, ← he1, ← Real.exp_nat_mul]; congr 1; ring
    have he9 : Real.exp (11 * s) * Real.exp (-9 * s) = (1 + u) ^ 2 := by
      rw [← Real.exp_add, ← he1, ← Real.exp_nat_mul]; congr 1; ring
    have he11 : Real.exp (11 * s) * Real.exp (-11 * s) = 1 := by
      rw [← Real.exp_add]; simp
    have hpos : 0 < Real.exp (11 * s) := Real.exp_pos _
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : 0 ≤ Real.exp (11 * s) * (Phi s - P3e s) := by
        have hcalc : Real.exp (11 * s) * (Phi s - P3e s) =
            s + 8 * u ^ 2 + 16 * u ^ 3 + (40 / 3 : ℝ) * u ^ 4 + (16 / 3 : ℝ) * u ^ 5 + (8 / 9 : ℝ) * u ^ 6 := by
          simp only [Phi, P3e]
          calc Real.exp (11 * s) * ((8 / 3) * Real.exp (-5 * s) - (8 / 3) * Real.exp (-8 * s) + (1 + s) * Real.exp (-11 * s) -
                  ((16 / 9) * Real.exp (-5 * s) - (8 / 9) * Real.exp (-8 * s) + (1 / 9) * Real.exp (-11 * s)))
              = (8 / 9) * (Real.exp (11 * s) * Real.exp (-5 * s)) - (16 / 9) * (Real.exp (11 * s) * Real.exp (-8 * s)) +
                  (8 / 9 + s) * (Real.exp (11 * s) * Real.exp (-11 * s)) := by ring
            _ = (8 / 9) * (1 + u) ^ 6 - (16 / 9) * (1 + u) ^ 3 + (8 / 9 + s) * 1 := by rw [he5, he8, he11]
            _ = s + 8 * u ^ 2 + 16 * u ^ 3 + (40 / 3) * u ^ 4 + (16 / 3) * u ^ 5 + (8 / 9) * u ^ 6 := by ring
        rw [hcalc]; positivity
      linarith [nonneg_of_mul_nonneg_right h1 hpos]
    · have h1 : 0 ≤ Real.exp (11 * s) * (Phi s - f3e s) := by
        have hcalc : Real.exp (11 * s) * (Phi s - f3e s) =
            s + 7 * u ^ 2 + (38 / 3 : ℝ) * u ^ 3 + 10 * u ^ 4 + 4 * u ^ 5 + (2 / 3 : ℝ) * u ^ 6 := by
          simp only [Phi, f3e]
          calc Real.exp (11 * s) * ((8 / 3) * Real.exp (-5 * s) - (8 / 3) * Real.exp (-8 * s) + (1 + s) * Real.exp (-11 * s) -
                  (2 * Real.exp (-5 * s) - 2 * Real.exp (-8 * s) + Real.exp (-9 * s)))
              = (2 / 3) * (Real.exp (11 * s) * Real.exp (-5 * s)) - (2 / 3) * (Real.exp (11 * s) * Real.exp (-8 * s)) -
                  (Real.exp (11 * s) * Real.exp (-9 * s)) + (1 + s) * (Real.exp (11 * s) * Real.exp (-11 * s)) := by ring
            _ = (2 / 3) * (1 + u) ^ 6 - (2 / 3) * (1 + u) ^ 3 - (1 + u) ^ 2 + (1 + s) * 1 := by rw [he5, he8, he9, he11]
            _ = s + 7 * u ^ 2 + (38 / 3) * u ^ 3 + 10 * u ^ 4 + 4 * u ^ 5 + (2 / 3) * u ^ 6 := by ring
        rw [hcalc]; positivity
      linarith [nonneg_of_mul_nonneg_right h1 hpos]
    · have h1 : 0 ≤ Real.exp (11 * s) * (Phi s + P3e s - 2 * f3e s) := by
        have hcalc : Real.exp (11 * s) * (Phi s + P3e s - 2 * f3e s) =
            s + 6 * u ^ 2 + (28 / 3 : ℝ) * u ^ 3 + (20 / 3 : ℝ) * u ^ 4 + (8 / 3 : ℝ) * u ^ 5 + (4 / 9 : ℝ) * u ^ 6 := by
          simp only [Phi, P3e, f3e]
          calc Real.exp (11 * s) * ((8 / 3) * Real.exp (-5 * s) - (8 / 3) * Real.exp (-8 * s) + (1 + s) * Real.exp (-11 * s) +
                  ((16 / 9) * Real.exp (-5 * s) - (8 / 9) * Real.exp (-8 * s) + (1 / 9) * Real.exp (-11 * s)) -
                  2 * (2 * Real.exp (-5 * s) - 2 * Real.exp (-8 * s) + Real.exp (-9 * s)))
              = (4 / 9) * (Real.exp (11 * s) * Real.exp (-5 * s)) + (4 / 9) * (Real.exp (11 * s) * Real.exp (-8 * s)) -
                  2 * (Real.exp (11 * s) * Real.exp (-9 * s)) + (10 / 9 + s) * (Real.exp (11 * s) * Real.exp (-11 * s)) := by ring
            _ = (4 / 9) * (1 + u) ^ 6 + (4 / 9) * (1 + u) ^ 3 - 2 * (1 + u) ^ 2 + (10 / 9 + s) * 1 := by rw [he5, he8, he9, he11]
            _ = s + 6 * u ^ 2 + (28 / 3) * u ^ 3 + (20 / 3) * u ^ 4 + (8 / 3) * u ^ 5 + (4 / 9) * u ^ 6 := by ring
        rw [hcalc]; positivity
      linarith [nonneg_of_mul_nonneg_right h1 hpos]
    · have h1 : 0 ≤ Real.exp (11 * s) * (f2e s + P3e s - 2 * f3e s) := by
        have hcalc : Real.exp (11 * s) * (f2e s + P3e s - 2 * f3e s) =
            12 * (u - s) * (1 + u) ^ 3 +
            (u + u ^ 2 + (17 / 3 : ℝ) * u ^ 3 + (44 / 3 : ℝ) * u ^ 4 + (32 / 3 : ℝ) * u ^ 5 + (16 / 9 : ℝ) * u ^ 6) := by
          simp only [f2e, P3e, f3e]
          calc Real.exp (11 * s) * (4 * Real.exp (-5 * s) + (3 - 12 * s) * Real.exp (-8 * s) - 6 * Real.exp (-9 * s) +
                  ((16 / 9) * Real.exp (-5 * s) - (8 / 9) * Real.exp (-8 * s) + (1 / 9) * Real.exp (-11 * s)) -
                  2 * (2 * Real.exp (-5 * s) - 2 * Real.exp (-8 * s) + Real.exp (-9 * s)))
              = (16 / 9) * (Real.exp (11 * s) * Real.exp (-5 * s)) + (55 / 9 - 12 * s) * (Real.exp (11 * s) * Real.exp (-8 * s)) -
                  8 * (Real.exp (11 * s) * Real.exp (-9 * s)) + (1 / 9) * (Real.exp (11 * s) * Real.exp (-11 * s)) := by ring
            _ = (16 / 9) * (1 + u) ^ 6 + (55 / 9 - 12 * s) * (1 + u) ^ 3 - 8 * (1 + u) ^ 2 + (1 / 9) * 1 := by rw [he5, he8, he9, he11]
            _ = 12 * (u - s) * (1 + u) ^ 3 +
                  (u + u ^ 2 + (17 / 3) * u ^ 3 + (44 / 3) * u ^ 4 + (32 / 3) * u ^ 5 + (16 / 9) * u ^ 6) := by ring
        rw [hcalc]
        have hus : 0 ≤ u - s := sub_nonneg.mpr hsu
        positivity
      linarith [nonneg_of_mul_nonneg_right h1 hpos]
  -- Step A: |A| = 3 bounds
  -- (A1) |A| = 3, m ≤ 2, internalDegSum ≥ 4 → Phi s ≤ q A s
  have hcard3_m2 : ∀ A : Finset S, j ∉ A → A.card = 3 → (A ∩ Nj).card ≤ 2 →
      4 ≤ ∑ x ∈ A, (A.filter fun y : S => G.Adj x.val y.val).card →
      ∀ s, 0 ≤ s → Phi s ≤ q A s := by
    intro A hjA hA3 hmA2 hint s hs
    let mA := (A ∩ Nj).card
    let rA := ∑ v ∈ (insert j A)ᶜ, (A.filter fun x : S => G.Adj x.val v.val).card
    have hexitA : ∑ v ∈ Aᶜ, ((A.filter fun x : S => G.Adj x.val v.val).card : ℝ) = (mA : ℝ) + (rA : ℝ) := by
      have hjmem : j ∈ Aᶜ := Finset.mem_compl.mpr hjA
      rw [← Finset.add_sum_erase _ _ hjmem]
      have herase : Aᶜ.erase j = (insert j A)ᶜ := by ext v; simp
      rw [herase]
      have hjf : (A.filter fun x : S => G.Adj x.val j.val) = A ∩ Nj := by ext x; simp [Nj]
      rw [hjf]; simp [mA, rA]
    have hmr_le : mA + rA ≤ 11 := by
      have htot := graph_exitRate_add_internal G 5 hreg S A
      have hcast : ((∑ v ∈ Aᶜ, (A.filter fun x : S => G.Adj x.val v.val).card : ℕ) : ℝ) = ((mA + rA : ℕ) : ℝ) := by
        simpa [Nat.cast_sum] using hexitA
      have hex : ∑ v ∈ Aᶜ, (A.filter fun x : S => G.Adj x.val v.val).card = mA + rA := by exact_mod_cast hcast
      rw [hA3, hex] at htot; omega
    refine ode_le_of_deriv (lam := (mA : ℝ) + (rA : ℝ))
      (f := q A) (g := Phi)
      (rf := fun x => ∑ v ∈ (insert j A)ᶜ, ((A.filter fun y : S => G.Adj y.val v.val).card : ℝ) * q (insert v A) x)
      (rg := fun x => ((mA : ℝ) + (rA : ℝ) - 11) * Phi x + 9 * P3e x)
      (by rw [hq0 A hjA]; simp [Phi])
      (fun x => by have h := hqd A hjA x; rw [hexitA] at h; exact h)
      (fun x => by convert hPhi_deriv x using 1; ring)
      (fun x hx => by
        have hsum_ge : (rA : ℝ) * P3e x ≤
            ∑ v ∈ (insert j A)ᶜ, ((A.filter fun y : S => G.Adj y.val v.val).card : ℝ) * q (insert v A) x := by
          have hr_eq : (rA : ℝ) * P3e x =
              ∑ v ∈ (insert j A)ᶜ, ((A.filter fun y : S => G.Adj y.val v.val).card : ℝ) * P3e x := by
            simp only [rA, Nat.cast_sum, Finset.sum_mul]
          rw [hr_eq]
          refine Finset.sum_le_sum fun v hv => ?_
          have hvj : v ≠ j := fun h => (Finset.mem_compl.mp hv) (h ▸ Finset.mem_insert_self j A)
          have hj_ins : j ∉ insert v A := by simp [hvj.symm, hjA]
          have hm_ins : (insert v A ∩ Nj).card ≤ 3 := by
            have h1 : insert v A ∩ Nj ⊆ insert v (A ∩ Nj) := by
              intro y hy; simp only [Finset.mem_inter, Finset.mem_insert] at hy ⊢
              rcases hy.1 with rfl | hyA; exact Or.inl rfl; exact Or.inr ⟨hyA, hy.2⟩
            calc (insert v A ∩ Nj).card ≤ (insert v (A ∩ Nj)).card := Finset.card_le_card h1
              _ ≤ (A ∩ Nj).card + 1 := Finset.card_insert_le _ _
              _ ≤ 3 := by omega
          have hq3 : P3e x ≤ q (insert v A) x := by
            rw [← hP3_eq x]
            exact le_trans (Psi_anti_le 5 Ψ hΨanti hm_ins (by omega) x hx) (hqPsi (insert v A) hj_ins x hx)
          exact mul_le_mul_of_nonneg_left hq3 (Nat.cast_nonneg _)
        have hm_r : (mA : ℝ) ≤ 2 := by exact_mod_cast hmA2
        have hmr_r : (mA : ℝ) + (rA : ℝ) ≤ 11 := by exact_mod_cast hmr_le
        have hP3nn : 0 ≤ P3e x := by rw [← hP3_eq x]; exact hΨnn 3 (by omega) x hx
        have hP3Phi := (h_ineqs x hx).1
        have hPhinn : 0 ≤ Phi x := le_trans hP3nn hP3Phi
        by_cases hr9 : (rA : ℝ) ≤ 9
        · nlinarith
        · nlinarith)
      s hs
  -- (A2) |A| = 3, triangle, m = 3 → f 3 s ≤ q A s
  have hcard3_tri : ∀ A : Finset S, j ∉ A → A.card = 3 → (A ∩ Nj).card = 3 →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x.val y.val) →
      ∀ s, 0 ≤ s → f 3 s ≤ q A s := by
    intro A hjA hA3 hmA3 htri s hs
    let rA := ∑ v ∈ (insert j A)ᶜ, (A.filter fun x : S => G.Adj x.val v.val).card
    have hexitA : ∑ v ∈ Aᶜ, ((A.filter fun x : S => G.Adj x.val v.val).card : ℝ) = 3 + (rA : ℝ) := by
      have hjmem : j ∈ Aᶜ := Finset.mem_compl.mpr hjA
      rw [← Finset.add_sum_erase _ _ hjmem]
      have herase : Aᶜ.erase j = (insert j A)ᶜ := by ext v; simp
      rw [herase]
      have hjf : (A.filter fun x : S => G.Adj x.val j.val) = A ∩ Nj := by ext x; simp [Nj]
      rw [hjf, hmA3]; simp [rA]
    have hr_le : rA ≤ 6 := by
      have htot := graph_exitRate_add_internal G 5 hreg S A
      have hint : ∑ x ∈ A, (A.filter fun y : S => G.Adj x.val y.val).card = 6 := by
        have hterm : ∀ x ∈ A, (A.filter fun y : S => G.Adj x.val y.val).card = 2 := by
          intro x hx
          have heq : (A.filter fun y : S => G.Adj x.val y.val) = A.erase x := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hyA, hadj⟩; exact ⟨fun h => G.loopless.irrefl x.val (h ▸ hadj), hyA⟩
            · rintro ⟨hxy, hyA⟩; exact ⟨hyA, htri x hx y hyA hxy.symm⟩
          rw [heq]; have := Finset.card_erase_add_one hx; omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hA3]
      have hcast : ((∑ v ∈ Aᶜ, (A.filter fun x : S => G.Adj x.val v.val).card : ℕ) : ℝ) = ((3 + rA : ℕ) : ℝ) := by
        simpa [Nat.cast_sum] using hexitA
      have hex : ∑ v ∈ Aᶜ, (A.filter fun x : S => G.Adj x.val v.val).card = 3 + rA := by exact_mod_cast hcast
      rw [hA3, hex, hint] at htot; omega
    refine ode_le_of_deriv (lam := 3 + (rA : ℝ))
      (f := q A) (g := f 3)
      (rf := fun x => ∑ v ∈ (insert j A)ᶜ, ((A.filter fun y : S => G.Adj y.val v.val).card : ℝ) * q (insert v A) x)
      (rg := fun x => (rA : ℝ) * f 3 x + 6 * (f 4 x - f 3 x))
      (by rw [hq0 A hjA, hf0 3])
      (fun x => by have h := hqd A hjA x; rw [hexitA] at h; exact h)
      (fun x => by convert hfm 3 (by omega) x using 1; norm_num; ring)
      (fun x hx => by
        have hsum_ge : (rA : ℝ) * f 4 x ≤
            ∑ v ∈ (insert j A)ᶜ, ((A.filter fun y : S => G.Adj y.val v.val).card : ℝ) * q (insert v A) x := by
          have hr_eq : (rA : ℝ) * f 4 x =
              ∑ v ∈ (insert j A)ᶜ, ((A.filter fun y : S => G.Adj y.val v.val).card : ℝ) * f 4 x := by
            simp only [rA, Nat.cast_sum, Finset.sum_mul]
          rw [hr_eq]
          refine Finset.sum_le_sum fun v hv => ?_
          have hvj : v ≠ j := fun h => (Finset.mem_compl.mp hv) (h ▸ Finset.mem_insert_self j A)
          have hj_ins : j ∉ insert v A := by simp [hvj.symm, hjA]
          have hm_ins : (insert v A ∩ Nj).card ≤ 4 := by
            calc (insert v A ∩ Nj).card ≤ (insert v A).card := Finset.card_le_card Finset.inter_subset_left
              _ ≤ A.card + 1 := Finset.card_insert_le _ _
              _ = 4 := by omega
          have hq4 : f 4 x ≤ q (insert v A) x := by
            rw [← hΨ4_eq x]
            exact le_trans (Psi_anti_le 5 Ψ hΨanti hm_ins (by omega) x hx) (hqPsi (insert v A) hj_ins x hx)
          exact mul_le_mul_of_nonneg_left hq4 (Nat.cast_nonneg _)
        have hr_r : (rA : ℝ) ≤ 6 := by exact_mod_cast hr_le
        have hf34 := hfanti 3 (by omega) x hx
        nlinarith)
      s hs
  -- Step B: |A| = 2, A = {i, u} with G.Adj i.val u.val → f 2 s ≤ q {i, u} s
  have hne : i ≠ j := fun h => G.ne_of_adj hij (congrArg Subtype.val h)
  have hj_i : j ∉ ({i} : Finset S) := by simp [hne.symm]
  have hcard2 : ∀ u : S, u ≠ j → G.Adj i.val u.val → ∀ s, 0 ≤ s → f 2 s ≤ q (insert u {i}) s := by
    intro u huj hiu s hs
    let A : Finset S := insert u {i}
    have hui : u ≠ i := fun h => G.ne_of_adj hiu (congrArg Subtype.val h).symm
    have hjA : j ∉ A := by simp [A, huj.symm, hj_i]
    have hA2 : A.card = 2 := by rw [Finset.card_insert_of_notMem (by simp [hui]), Finset.card_singleton]
    let mA := (A ∩ Nj).card
    let rA := ∑ v ∈ (insert j A)ᶜ, (A.filter fun x : S => G.Adj x.val v.val).card
    have hexitA : ∑ v ∈ Aᶜ, ((A.filter fun x : S => G.Adj x.val v.val).card : ℝ) = (mA : ℝ) + (rA : ℝ) := by
      have hjmem : j ∈ Aᶜ := Finset.mem_compl.mpr hjA
      rw [← Finset.add_sum_erase _ _ hjmem]
      have herase : Aᶜ.erase j = (insert j A)ᶜ := by ext v; simp
      rw [herase]
      have hjf : (A.filter fun x : S => G.Adj x.val j.val) = A ∩ Nj := by ext x; simp [Nj]
      rw [hjf]; simp [mA, rA]
    have hint2 : 2 ≤ ∑ x ∈ A, (A.filter fun y : S => G.Adj x.val y.val).card := by
      have heq := graph_internal_insert G S {i} u (by simp [hui])
      have h1 : (({i} : Finset S).filter fun x : S => G.Adj x.val u.val).card = 1 := by
        have : ({i} : Finset S).filter (fun x : S => G.Adj x.val u.val) = {i} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
          rintro rfl; exact hiu
        rw [this, Finset.card_singleton]
      change 2 ≤ ∑ x ∈ (insert u {i} : Finset S), ((insert u {i} : Finset S).filter fun y : S => G.Adj x.val y.val).card
      rw [heq, h1]; omega
    have hmr_le : mA + rA ≤ 8 := by
      have htot := graph_exitRate_add_internal G 5 hreg S A
      have hcast : ((∑ v ∈ Aᶜ, (A.filter fun x : S => G.Adj x.val v.val).card : ℕ) : ℝ) = ((mA + rA : ℕ) : ℝ) := by
        simpa [Nat.cast_sum] using hexitA
      have hex : ∑ v ∈ Aᶜ, (A.filter fun x : S => G.Adj x.val v.val).card = mA + rA := by exact_mod_cast hcast
      rw [hA2, hex] at htot; omega
    have hmA_le : mA ≤ 2 := le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
    by_cases hm2 : mA = 2
    · -- mA = 2: both i and u are in Nj
      have hANj : A ⊆ Nj := by
        have h1 : A ∩ Nj = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        intro x hx; exact (Finset.mem_inter.mp (h1 ▸ hx)).2
      let B := Nj \ A
      let W := (insert j (A ∪ Nj))ᶜ
      have hjNj : j ∉ Nj := by simp [Nj]
      have hBW_disj : Disjoint B W := by
        rw [Finset.disjoint_left]
        intro v hvB hvW
        exact (Finset.mem_compl.mp hvW) (Finset.mem_insert_of_mem (Finset.mem_union_right A (Finset.mem_sdiff.mp hvB).1))
      have hBW_union : B ∪ W = (insert j A)ᶜ := by
        ext v; simp only [B, W, Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_insert, not_or]
        constructor
        · rintro (⟨hvNj, hvA⟩ | ⟨hvj, hvA, _⟩); exact ⟨fun h => hjNj (h ▸ hvNj), hvA⟩; exact ⟨hvj, hvA⟩
        · rintro ⟨hvj, hvA⟩; by_cases hvNj : v ∈ Nj; exact Or.inl ⟨hvNj, hvA⟩; exact Or.inr ⟨hvj, hvA, hvNj⟩
      have hB_le : B.card ≤ 3 := by
        have h1 : B.card = Nj.card - (A ∩ Nj).card := by
          dsimp only [B]; rw [Finset.card_sdiff]
        rw [Finset.inter_eq_left.mpr hANj, hA2] at h1
        omega
      let B2 := B.filter fun v => (A.filter fun x : S => G.Adj x.val v.val).card = 2
      let B1 := B.filter fun v => (A.filter fun x : S => G.Adj x.val v.val).card = 1
      have hB21_disj : Disjoint B2 B1 := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega
      have hB21_sub : B2 ∪ B1 ⊆ B := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hB21_card : B2.card + B1.card ≤ 3 := by
        rw [← Finset.card_union_of_disjoint hB21_disj]
        exact le_trans (Finset.card_le_card hB21_sub) hB_le
      let r0 := ∑ v ∈ W, (A.filter fun x : S => G.Adj x.val v.val).card
      have hrA_decomp : rA = 2 * B2.card + B1.card + r0 := by
        have hBsum : ∑ v ∈ B, (A.filter fun x : S => G.Adj x.val v.val).card = 2 * B2.card + B1.card := by
          rw [← Finset.sum_subset hB21_sub, Finset.sum_union hB21_disj]
          · have h2 : ∑ v ∈ B2, (A.filter fun x : S => G.Adj x.val v.val).card = 2 * B2.card := by
              rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2), Finset.sum_const, smul_eq_mul]; ring
            have h1 : ∑ v ∈ B1, (A.filter fun x : S => G.Adj x.val v.val).card = B1.card := by
              rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2), Finset.sum_const, smul_eq_mul]; ring
            rw [h2, h1]
          · intro v hvB hvnot
            have hle2 : (A.filter fun x : S => G.Adj x.val v.val).card ≤ 2 := by
              calc (A.filter fun x : S => G.Adj x.val v.val).card ≤ A.card := Finset.card_filter_le _ _
                _ = 2 := hA2
            have hn2 : (A.filter fun x : S => G.Adj x.val v.val).card ≠ 2 := fun h =>
              hvnot (Finset.mem_union_left B1 (Finset.mem_filter.mpr ⟨hvB, h⟩))
            have hn1 : (A.filter fun x : S => G.Adj x.val v.val).card ≠ 1 := fun h =>
              hvnot (Finset.mem_union_right B2 (Finset.mem_filter.mpr ⟨hvB, h⟩))
            omega
        dsimp only [rA]
        rw [← hBW_union, Finset.sum_union hBW_disj, hBsum]
      refine ode_le_of_deriv (lam := 2 + (rA : ℝ))
        (f := q A) (g := f 2)
        (rf := fun x => ∑ v ∈ (insert j A)ᶜ, ((A.filter fun y : S => G.Adj y.val v.val).card : ℝ) * q (insert v A) x)
        (rg := fun x => (rA : ℝ) * f 2 x + 6 * (f 3 x - f 2 x))
        (by rw [hq0 A hjA, hf0 2])
        (fun x => by have h := hqd A hjA x; rw [hexitA, hm2] at h; simpa using h)
        (fun x => by convert hfm 2 (by omega) x using 1; norm_num; ring)
        (fun x hx => by
          rw [← hBW_union, Finset.sum_union hBW_disj]
          have hB_ge : (2 * (B2.card : ℝ)) * f 3 x + (B1.card : ℝ) * P3e x ≤
              ∑ v ∈ B, ((A.filter fun y : S => G.Adj y.val v.val).card : ℝ) * q (insert v A) x := by
            have hsub_ge : ∑ v ∈ B2 ∪ B1, ((A.filter fun y : S => G.Adj y.val v.val).card : ℝ) * q (insert v A) x ≤
                ∑ v ∈ B, ((A.filter fun y : S => G.Adj y.val v.val).card : ℝ) * q (insert v A) x := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hB21_sub fun v hvB _ => ?_
              have hvj : v ≠ j := fun h => hjNj (h ▸ (Finset.mem_sdiff.mp hvB).1)
              have hqnn : 0 ≤ q (insert v A) x := by
                have hj_ins : j ∉ insert v A := by simp [hvj.symm, hjA]
                exact le_trans (hΨnn _ (le_trans (Finset.card_le_card Finset.inter_subset_right) hNj_le) x hx)
                  (hqPsi (insert v A) hj_ins x hx)
              exact mul_nonneg (Nat.cast_nonneg _) hqnn
            refine le_trans ?_ hsub_ge
            rw [Finset.sum_union hB21_disj]
            refine add_le_add ?_ ?_
            · have h2eq : (2 * (B2.card : ℝ)) * f 3 x = ∑ _v ∈ B2, (2 : ℝ) * f 3 x := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
              rw [h2eq]
              refine Finset.sum_le_sum fun v hv => ?_
              have hvB := (Finset.mem_filter.mp hv).1
              have hdeg2 := (Finset.mem_filter.mp hv).2
              have hvNj := (Finset.mem_sdiff.mp hvB).1
              have hvA := (Finset.mem_sdiff.mp hvB).2
              have hvj : v ≠ j := fun h => hjNj (h ▸ hvNj)
              have hj_ins : j ∉ insert v A := by simp [hvj.symm, hjA]
              have hfilt_eq : (A.filter fun y : S => G.Adj y.val v.val) = A :=
                Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
              have hadj_all : ∀ y ∈ A, G.Adj y.val v.val := by
                intro y hy
                have hy' : y ∈ (A.filter fun z : S => G.Adj z.val v.val) := hfilt_eq.symm ▸ hy
                exact (Finset.mem_filter.mp hy').2
              have hcard3 : (insert v A).card = 3 := by rw [Finset.card_insert_of_notMem hvA, hA2]
              have hm3 : (insert v A ∩ Nj).card = 3 := by
                have hsub3 : insert v A ⊆ Nj := Finset.insert_subset hvNj hANj
                rw [Finset.inter_eq_left.mpr hsub3, hcard3]
              have htri : ∀ a ∈ insert v A, ∀ b ∈ insert v A, a ≠ b → G.Adj a.val b.val := by
                intro a ha b hb hab
                simp only [Finset.mem_insert] at ha hb
                rcases ha with rfl | haA <;> rcases hb with rfl | hbA
                · exact (hab rfl).elim
                · exact (G.adj_comm _ _).mp (hadj_all b hbA)
                · exact hadj_all a haA
                · simp only [A, Finset.mem_insert, Finset.mem_singleton] at haA hbA
                  rcases haA with rfl | rfl <;> rcases hbA with rfl | rfl
                  · exact (hab rfl).elim
                  · exact (G.adj_comm _ _).mp hiu
                  · exact hiu
                  · exact (hab rfl).elim
              rw [hdeg2]
              simpa using mul_le_mul_of_nonneg_left (hcard3_tri (insert v A) hj_ins hcard3 hm3 htri x hx) (by norm_num : (0 : ℝ) ≤ 2)
            · have h1eq : (B1.card : ℝ) * P3e x = ∑ _v ∈ B1, (1 : ℝ) * P3e x := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
              rw [h1eq]
              refine Finset.sum_le_sum fun v hv => ?_
              have hvB := (Finset.mem_filter.mp hv).1
              have hdeg1 := (Finset.mem_filter.mp hv).2
              have hvNj := (Finset.mem_sdiff.mp hvB).1
              have hvA := (Finset.mem_sdiff.mp hvB).2
              have hvj : v ≠ j := fun h => hjNj (h ▸ hvNj)
              have hj_ins : j ∉ insert v A := by simp [hvj.symm, hjA]
              have hm3 : (insert v A ∩ Nj).card = 3 := by
                have hsub3 : insert v A ⊆ Nj := Finset.insert_subset hvNj hANj
                rw [Finset.inter_eq_left.mpr hsub3, Finset.card_insert_of_notMem hvA, hA2]
              rw [hdeg1, Nat.cast_one, one_mul, one_mul, ← hP3_eq x, ← hm3]
              exact hqPsi (insert v A) hj_ins x hx
          have hW_ge : (r0 : ℝ) * Phi x ≤
              ∑ v ∈ W, ((A.filter fun y : S => G.Adj y.val v.val).card : ℝ) * q (insert v A) x := by
            have hr0_eq : (r0 : ℝ) * Phi x =
                ∑ v ∈ W, ((A.filter fun y : S => G.Adj y.val v.val).card : ℝ) * Phi x := by
              simp only [r0, Nat.cast_sum, Finset.sum_mul]
            rw [hr0_eq]
            refine Finset.sum_le_sum fun v hvW => ?_
            by_cases hpos : (A.filter fun y : S => G.Adj y.val v.val).card = 0
            · simp [hpos]
            · have hvW' : v ≠ j ∧ v ∉ A ∧ v ∉ Nj := by simpa [W, not_or] using hvW
              have hj_ins : j ∉ insert v A := by simp [hvW'.1.symm, hjA]
              have hcard3 : (insert v A).card = 3 := by rw [Finset.card_insert_of_notMem hvW'.2.1, hA2]
              have hm2_ins : (insert v A ∩ Nj).card ≤ 2 := by
                have heq : insert v A ∩ Nj = A ∩ Nj := by
                  ext y; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
                  · rintro ⟨rfl | hyA, hyNj⟩; exact (hvW'.2.2 hyNj).elim; exact ⟨hyA, hyNj⟩
                  · rintro ⟨hyA, hyNj⟩; exact ⟨Or.inr hyA, hyNj⟩
                rw [heq]; omega
              have hint4 : 4 ≤ ∑ y ∈ insert v A, ((insert v A).filter fun z : S => G.Adj y.val z.val).card := by
                rw [graph_internal_insert G S A v hvW'.2.1]; omega
              exact mul_le_mul_of_nonneg_left (hcard3_m2 (insert v A) hj_ins hcard3 hm2_ins hint4 x hx) (Nat.cast_nonneg _)
          have hrA_r : (rA : ℝ) = 2 * (B2.card : ℝ) + (B1.card : ℝ) + (r0 : ℝ) := by exact_mod_cast hrA_decomp
          have hrA_le6 : (rA : ℝ) ≤ 6 := by
            have : rA ≤ 6 := by omega
            exact_mod_cast this
          have hB21_r : (B2.card : ℝ) + (B1.card : ℝ) ≤ 3 := by exact_mod_cast hB21_card
          have hI := h_ineqs x hx
          have hf3_ge_P3 : P3e x ≤ f 3 x := by rw [← hP3_eq x]; exact hΨ_le_f 3 (by omega) x hx
          have h1 : 2 * f 3 x ≤ Phi x + P3e x := by rw [hf3_eq x]; exact hI.2.2.1
          have h2 : 2 * f 3 x ≤ f 2 x + P3e x := by rw [hf2_eq x, hf3_eq x]; exact hI.2.2.2
          have hr0nn : (0 : ℝ) ≤ (r0 : ℝ) := Nat.cast_nonneg _
          have h6r : 0 ≤ 6 - (rA : ℝ) := by linarith
          have hp1 : 0 ≤ (6 - (rA : ℝ)) * ((f 2 x - f 3 x) - (f 3 x - P3e x)) :=
            mul_nonneg h6r (by linarith)
          have hp2 : 0 ≤ (r0 : ℝ) * ((Phi x - f 3 x) - (f 3 x - P3e x)) :=
            mul_nonneg hr0nn (by linarith)
          have hp3 : 0 ≤ (6 - 2 * (B2.card : ℝ) - 2 * (B1.card : ℝ)) * (f 3 x - P3e x) :=
            mul_nonneg (by linarith) (by linarith)
          have hident : (2 * (B2.card : ℝ) * f 3 x + (B1.card : ℝ) * P3e x + (r0 : ℝ) * Phi x) -
              ((rA : ℝ) * f 2 x + 6 * (f 3 x - f 2 x)) =
              (6 - (rA : ℝ)) * ((f 2 x - f 3 x) - (f 3 x - P3e x)) +
              (r0 : ℝ) * ((Phi x - f 3 x) - (f 3 x - P3e x)) +
              (6 - 2 * (B2.card : ℝ) - 2 * (B1.card : ℝ)) * (f 3 x - P3e x) := by
            rw [hrA_r]; ring
          linarith)
        s hs
    · -- mA ≤ 1: every neighbor insert v A has card 3, m ≤ 2, internalDegSum ≥ 4 → q ≥ Phi ≥ f 3
      have hmA1 : mA ≤ 1 := by omega
      refine ode_le_of_deriv (lam := (mA : ℝ) + (rA : ℝ))
        (f := q A) (g := f 2)
        (rf := fun x => ∑ v ∈ (insert j A)ᶜ, ((A.filter fun y : S => G.Adj y.val v.val).card : ℝ) * q (insert v A) x)
        (rg := fun x => ((mA : ℝ) + (rA : ℝ) - 2) * f 2 x + 6 * (f 3 x - f 2 x))
        (by rw [hq0 A hjA, hf0 2])
        (fun x => by have h := hqd A hjA x; rw [hexitA] at h; exact h)
        (fun x => by convert hfm 2 (by omega) x using 1; norm_num; ring)
        (fun x hx => by
          have hsum_ge : (rA : ℝ) * f 3 x ≤
              ∑ v ∈ (insert j A)ᶜ, ((A.filter fun y : S => G.Adj y.val v.val).card : ℝ) * q (insert v A) x := by
            have hr_eq : (rA : ℝ) * f 3 x =
                ∑ v ∈ (insert j A)ᶜ, ((A.filter fun y : S => G.Adj y.val v.val).card : ℝ) * f 3 x := by
              simp only [rA, Nat.cast_sum, Finset.sum_mul]
            rw [hr_eq]
            refine Finset.sum_le_sum fun v hv => ?_
            by_cases hpos : (A.filter fun y : S => G.Adj y.val v.val).card = 0
            · simp [hpos]
            · have hvj : v ≠ j := fun h => (Finset.mem_compl.mp hv) (h ▸ Finset.mem_insert_self j A)
              have hvA : v ∉ A := fun h => (Finset.mem_compl.mp hv) (Finset.mem_insert_of_mem h)
              have hj_ins : j ∉ insert v A := by simp [hvj.symm, hjA]
              have hcard3 : (insert v A).card = 3 := by rw [Finset.card_insert_of_notMem hvA, hA2]
              have hm2_ins : (insert v A ∩ Nj).card ≤ 2 := by
                have h1 : insert v A ∩ Nj ⊆ insert v (A ∩ Nj) := by
                  intro y hy; simp only [Finset.mem_inter, Finset.mem_insert] at hy ⊢
                  rcases hy.1 with rfl | hyA; exact Or.inl rfl; exact Or.inr ⟨hyA, hy.2⟩
                calc (insert v A ∩ Nj).card ≤ (insert v (A ∩ Nj)).card := Finset.card_le_card h1
                  _ ≤ (A ∩ Nj).card + 1 := Finset.card_insert_le _ _
                  _ ≤ 2 := by omega
              have hint4 : 4 ≤ ∑ y ∈ insert v A, ((insert v A).filter fun z : S => G.Adj y.val z.val).card := by
                rw [graph_internal_insert G S A v hvA]; omega
              have hf3Phi : f 3 x ≤ Phi x := by rw [hf3_eq x]; exact (h_ineqs x hx).2.1
              exact mul_le_mul_of_nonneg_left
                (le_trans hf3Phi (hcard3_m2 (insert v A) hj_ins hcard3 hm2_ins hint4 x hx)) (Nat.cast_nonneg _)
          have hm_r : (mA : ℝ) ≤ 2 := by exact_mod_cast hmA_le
          have hmr_r : (mA : ℝ) + (rA : ℝ) ≤ 8 := by exact_mod_cast hmr_le
          have hf2nn := hfnn 2 (by omega) x hx
          have hf3nn := hfnn 3 (by omega) x hx
          have hf23 := hfanti 2 (by omega) x hx
          by_cases hr6 : (rA : ℝ) ≤ 6
          · nlinarith
          · nlinarith)
        s hs
  -- Step C: |A| = 1, A = {i} → f 1 t ≤ q {i} t
  let r_i : ℕ := ∑ v ∈ (insert j ({i} : Finset S))ᶜ, (({i} : Finset S).filter fun u : S => G.Adj u.val v.val).card
  have hexit_i : ∑ v ∈ ({i} : Finset S)ᶜ, ((({i} : Finset S).filter fun u : S => G.Adj u.val v.val).card : ℝ) =
      1 + (r_i : ℝ) := by
    have hjmem : j ∈ ({i} : Finset S)ᶜ := Finset.mem_compl.mpr hj_i
    rw [← Finset.add_sum_erase _ _ hjmem]
    have herase : ({i} : Finset S)ᶜ.erase j = (insert j ({i} : Finset S))ᶜ := by ext v; simp
    rw [herase]
    have hjf : (({i} : Finset S).filter fun u : S => G.Adj u.val j.val).card = 1 := by
      have : ({i} : Finset S).filter (fun u : S => G.Adj u.val j.val) = {i} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl; exact hij
      rw [this, Finset.card_singleton]
    rw [hjf]; simp [r_i]
  have hr_le : r_i ≤ 4 := by
    have htot := graph_exitRate_add_internal G 5 hreg S {i}
    have h1 : (∑ v ∈ ({i} : Finset S)ᶜ, (({i} : Finset S).filter fun u : S => G.Adj u.val v.val).card) ≤ 5 := by
      simpa using Nat.le_trans (Nat.le_add_right _ _) htot
    have hcast : ((∑ v ∈ ({i} : Finset S)ᶜ, (({i} : Finset S).filter fun u : S => G.Adj u.val v.val).card : ℕ) : ℝ) =
        ((1 + r_i : ℕ) : ℝ) := by simpa [Nat.cast_sum] using hexit_i
    have h2 : ∑ v ∈ ({i} : Finset S)ᶜ, (({i} : Finset S).filter fun u : S => G.Adj u.val v.val).card = 1 + r_i := by
      exact_mod_cast hcast
    omega
  refine ode_le_of_deriv (lam := 1 + (r_i : ℝ))
    (f := q {i}) (g := f 1)
    (rf := fun x => ∑ v ∈ (insert j ({i} : Finset S))ᶜ,
      ((({i} : Finset S).filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v {i}) x)
    (rg := fun x => (r_i : ℝ) * f 1 x + 4 * (f 2 x - f 1 x))
    (by rw [hq0 {i} hj_i, hf0 1])
    (fun x => by have h := hqd {i} hj_i x; rw [hexit_i] at h; exact h)
    (fun x => by convert hfm 1 (by omega) x using 1; norm_num; ring)
    (fun x hx => by
      have hsum_ge : (r_i : ℝ) * f 2 x ≤
          ∑ v ∈ (insert j ({i} : Finset S))ᶜ,
            ((({i} : Finset S).filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v {i}) x := by
        have hr_eq : (r_i : ℝ) * f 2 x = ∑ v ∈ (insert j ({i} : Finset S))ᶜ,
            ((({i} : Finset S).filter fun u : S => G.Adj u.val v.val).card : ℝ) * f 2 x := by
          simp only [r_i, Nat.cast_sum, Finset.sum_mul]
        rw [hr_eq]
        refine Finset.sum_le_sum fun v hv => ?_
        by_cases hadj : G.Adj i.val v.val
        · have hvj : v ≠ j := fun h => (Finset.mem_compl.mp hv) (h ▸ Finset.mem_insert_self j {i})
          exact mul_le_mul_of_nonneg_left (hcard2 v hvj hadj x hx) (Nat.cast_nonneg _)
        · have hz : (({i} : Finset S).filter fun u : S => G.Adj u.val v.val).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u hu; simp only [Finset.mem_singleton] at hu; subst hu; exact hadj
          simp [hz]
      have hr_r : (r_i : ℝ) ≤ 4 := by exact_mod_cast hr_le
      have hf12 := hfanti 1 (by omega) x hx
      nlinarith)
    t ht

/-! ### Section 5: Unconditional All-`d` `U(m, w)` Reduction for `d ∈ {6, 7}` Invoking `H1` -/

private lemma exists_ode_U (d : ℕ) (hd : 3 ≤ d) (Ψ : ℕ → ℝ → ℝ)
    (hΨc : ∀ m, Continuous (Ψ m)) (hΨ0 : ∀ m, Ψ m 0 = 1) :
    ∃ U : ℕ → ℕ → ℝ → ℝ,
      (∀ m w, Continuous (U m w)) ∧
      (∀ m w t, d - 1 ≤ m + w ∨ m = d → U m w t = Ψ m t) ∧
      (∀ m w, m + w ≤ d - 2 → U m w 0 = 1) ∧
      (∀ m w, 1 ≤ m → m + w ≤ d - 2 → ∀ t,
        let k := m + w
        let rTot := k * (d - 2) + 2 - m
        let r1 := min (k * (d - m)) rTot
        let r0 := rTot - r1
        HasDerivAt (U m w)
          (-(m : ℝ) * U m w t + (r1 : ℝ) * (U (m + 1) w t - U m w t) + (r0 : ℝ) * (U m (w + 1) t - U m w t)) t) := by
  have hrec : ∀ s ≤ d - 1, ∃ U : ℕ → ℕ → ℝ → ℝ,
      (∀ m w, Continuous (U m w)) ∧
      (∀ m w t, d - 1 ≤ m + w ∨ m = d → U m w t = Ψ m t) ∧
      (∀ m w, U m w 0 = 1) ∧
      (∀ m w, 1 ≤ m → d - 1 - s ≤ m + w → m + w ≤ d - 2 → ∀ t,
        let k := m + w
        let rTot := k * (d - 2) + 2 - m
        let r1 := min (k * (d - m)) rTot
        let r0 := rTot - r1
        HasDerivAt (U m w)
          (-(m : ℝ) * U m w t + (r1 : ℝ) * (U (m + 1) w t - U m w t) + (r0 : ℝ) * (U m (w + 1) t - U m w t)) t) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨fun m _ t => Ψ m t, fun m _ => hΨc m, fun _ _ _ _ => rfl, fun m _ => hΨ0 m, ?_⟩
      intro m w _ h1 h2; omega
    | succ s ih =>
      intro hs
      obtain ⟨U, hUc, hUb, hU0, hUd⟩ := ih (Nat.le_of_succ_le hs)
      let k0 : ℕ := d - 1 - (s + 1)
      have hk0_le : k0 ≤ d - 2 := by omega
      have hlayer : ∀ m : ℕ, ∃ y : ℝ → ℝ, Continuous y ∧ y 0 = 1 ∧
          (1 ≤ m → m ≤ k0 → ∀ t,
            let w := k0 - m
            let rTot := k0 * (d - 2) + 2 - m
            let r1 := min (k0 * (d - m)) rTot
            let r0 := rTot - r1
            HasDerivAt y
              (-(m : ℝ) * y t + (r1 : ℝ) * (U (m + 1) w t - y t) + (r0 : ℝ) * (U m (w + 1) t - y t)) t) := by
        intro m
        let w := k0 - m
        let rTot := k0 * (d - 2) + 2 - m
        let r1 := min (k0 * (d - m)) rTot
        let r0 := rTot - r1
        let lam : ℝ := (m : ℝ) + (r1 : ℝ) + (r0 : ℝ)
        let r : ℝ → ℝ := fun t => (r1 : ℝ) * U (m + 1) w t + (r0 : ℝ) * U m (w + 1) t
        have hrc : Continuous r :=
          (continuous_const.mul (hUc (m + 1) w)).add (continuous_const.mul (hUc m (w + 1)))
        obtain ⟨y, hyc, hy0, hyd⟩ := exists_scalar_ode lam r hrc
        refine ⟨y, hyc, hy0, ?_⟩
        intro _ _ t
        convert hyd t using 1
        dsimp only [lam, r]
        ring
      choose Y hYc hY0 hYd using hlayer
      refine ⟨fun m w => if 1 ≤ m ∧ m + w = k0 then Y m else U m w, ?_, ?_, ?_, ?_⟩
      · intro m w; dsimp only; split_ifs; exact hYc m; exact hUc m w
      · intro m w t hcond
        have hne : ¬ (1 ≤ m ∧ m + w = k0) := by omega
        simp only [hne, ↓reduceIte]
        exact hUb m w t hcond
      · intro m w; dsimp only; split_ifs; exact hY0 m; exact hU0 m w
      · intro m w hm1 hlo hhi t
        by_cases hkeq : m + w = k0
        · have hcond : 1 ≤ m ∧ m + w = k0 := ⟨hm1, hkeq⟩
          have hne1 : ¬ (1 ≤ m + 1 ∧ m + 1 + w = k0) := by omega
          have hne2 : ¬ (1 ≤ m ∧ m + (w + 1) = k0) := by omega
          have hw : k0 - m = w := by omega
          dsimp only
          rw [if_pos hcond, if_neg hne1, if_neg hne2]
          have h1 := hYd m hm1 (by omega) t
          simpa only [hkeq, hw] using h1
        · have hne0 : ¬ (1 ≤ m ∧ m + w = k0) := fun h => hkeq h.2
          have hne1 : ¬ (1 ≤ m + 1 ∧ m + 1 + w = k0) := by omega
          have hne2 : ¬ (1 ≤ m ∧ m + (w + 1) = k0) := by omega
          simp only [hne0, hne1, hne2, ↓reduceIte]
          exact hUd m w hm1 (by omega) hhi t
  obtain ⟨U, hUc, hUb, hU0, hUd⟩ := hrec (d - 1) le_rfl
  exact ⟨U, hUc, hUb, fun m w _ => hU0 m w, fun m w hm1 hhi => hUd m w hm1 (by omega) hhi⟩

private lemma U_props (d : ℕ) (hd : 3 ≤ d) (f Ψ : ℕ → ℝ → ℝ) (U : ℕ → ℕ → ℝ → ℝ)
    (hf0 : ∀ m, f m 0 = 1)
    (hfd : ∀ t, HasDerivAt (f d) (-(d : ℝ) * f d t) t)
    (hfm : ∀ m < d, ∀ t, HasDerivAt (f m) (-(m : ℝ) * f m t + (m * (d - m) : ℝ) * (f (m + 1) t - f m t)) t)
    (hΨ0 : ∀ m, Ψ m 0 = 1)
    (hΨd : ∀ t, HasDerivAt (Ψ d) (-(d : ℝ) * Ψ d t) t)
    (hΨm : ∀ m < d, ∀ t, HasDerivAt (Ψ m) (-(m : ℝ) * Ψ m t + ((d - 1) * (d - m) : ℝ) * (Ψ (m + 1) t - Ψ m t)) t)
    (hUb : ∀ m w t, d - 1 ≤ m + w ∨ m = d → U m w t = Ψ m t)
    (hU0 : ∀ m w, m + w ≤ d - 2 → U m w 0 = 1)
    (hUd : ∀ m w, 1 ≤ m → m + w ≤ d - 2 → ∀ t,
      let k := m + w
      let rTot := k * (d - 2) + 2 - m
      let r1 := min (k * (d - m)) rTot
      let r0 := rTot - r1
      HasDerivAt (U m w)
        (-(m : ℝ) * U m w t + (r1 : ℝ) * (U (m + 1) w t - U m w t) + (r0 : ℝ) * (U m (w + 1) t - U m w t)) t) :
    (∀ m w, 1 ≤ m → m ≤ d → ∀ t, 0 ≤ t → 0 ≤ U m w t) ∧
    (∀ m w, 1 ≤ m → m + w ≤ d - 1 → 1 ≤ w → ∀ t, 0 ≤ t → U (m + 1) (w - 1) t ≤ U m w t) ∧
    (∀ m w, 1 ≤ m → m + w ≤ d - 2 → ∀ t, 0 ≤ t → U m (w + 1) t ≤ U m w t) ∧
    (∀ m, 1 ≤ m → m ≤ d → ∀ t, 0 ≤ t → U m 0 t ≤ f m t) := by
  obtain ⟨hΨnn, hΨanti, hΨd_eq, hΨd1_eq, _⟩ := Psi_props d (by omega) f Ψ hf0 hfd hfm hΨ0 hΨd hΨm
  have hU0_all : ∀ m w, U m w 0 = 1 := by
    intro m w
    by_cases h : m + w ≤ d - 2
    · exact hU0 m w h
    · rw [hUb m w 0 (Or.inl (by omega)), hΨ0 m]
  -- Helper: rTot = k*(d-2)+2-m, m + rTot = k*(d-2)+2 (no underflow for 1 ≤ m, m ≤ k)
  have hlam_eq : ∀ m w, 1 ≤ m →
      let k := m + w
      let rTot := k * (d - 2) + 2 - m
      let r1 := min (k * (d - m)) rTot
      let r0 := rTot - r1
      (m : ℝ) + (r1 : ℝ) + (r0 : ℝ) = ((k * (d - 2) + 2 : ℕ) : ℝ) := by
    intro m w hm1
    dsimp only
    have h1 : m ≤ (m + w) * (d - 2) + 2 := by
      have : m ≤ (m + w) * 1 := by omega
      have : (m + w) * 1 ≤ (m + w) * (d - 2) := Nat.mul_le_mul_left _ (by omega)
      omega
    have h2 : min ((m + w) * (d - m)) ((m + w) * (d - 2) + 2 - m) ≤ (m + w) * (d - 2) + 2 - m :=
      min_le_right _ _
    have hnat : m + min ((m + w) * (d - m)) ((m + w) * (d - 2) + 2 - m) +
        ((m + w) * (d - 2) + 2 - m - min ((m + w) * (d - m)) ((m + w) * (d - 2) + 2 - m)) =
        (m + w) * (d - 2) + 2 := by omega
    exact_mod_cast hnat
  -- Simultaneous downward induction on s = (d - 1) - k for (M0), (M2), (M1)
  have hind : ∀ s ≤ d - 1,
      (∀ m w, 1 ≤ m → m ≤ d → d - 1 - s ≤ m + w → ∀ t, 0 ≤ t → 0 ≤ U m w t) ∧
      (∀ m w, 1 ≤ m → d - 1 - s ≤ m + w → m + w ≤ d - 1 → 1 ≤ w → ∀ t, 0 ≤ t → U (m + 1) (w - 1) t ≤ U m w t) ∧
      (∀ m w, 1 ≤ m → d - 1 - s ≤ m + w → m + w ≤ d - 2 → ∀ t, 0 ≤ t → U m (w + 1) t ≤ U m w t) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨?_, ?_, ?_⟩
      · intro m w _ hmd hge t ht
        rw [hUb m w t (Or.inl (by omega))]
        exact hΨnn m hmd t ht
      · intro m w hm1 hge hle hw1 t ht
        rw [hUb m w t (Or.inl (by omega)), hUb (m + 1) (w - 1) t (Or.inl (by omega))]
        exact hΨanti m (by omega) t ht
      · intro m w _ hge hle; omega
    | succ s ih =>
      intro hs
      obtain ⟨ih0, ih2, ih1⟩ := ih (Nat.le_of_succ_le hs)
      let k0 : ℕ := d - 1 - (s + 1)
      have hk0_le : k0 ≤ d - 2 := by omega
      have hM0_k0 : ∀ m w, 1 ≤ m → m + w = k0 → ∀ t, 0 ≤ t → 0 ≤ U m w t := by
        intro m w hm1 hkw t ht
        let rTot := k0 * (d - 2) + 2 - m
        let r1 := min (k0 * (d - m)) rTot
        let r0 := rTot - r1
        have hdU := hUd m w hm1 (by omega)
        refine ode_le_of_deriv (lam := (m : ℝ) + (r1 : ℝ) + (r0 : ℝ))
          (f := U m w) (g := fun _ => 0)
          (rf := fun x => (r1 : ℝ) * U (m + 1) w x + (r0 : ℝ) * U m (w + 1) x)
          (rg := fun _ => 0)
          (by rw [hU0_all m w]; norm_num)
          (fun x => by convert hdU x using 1; dsimp only [r1, r0, rTot]; rw [hkw]; ring)
          (fun x => by simpa using hasDerivAt_const x (0 : ℝ))
          (fun x hx => add_nonneg
            (mul_nonneg (Nat.cast_nonneg _) (ih0 (m + 1) w (by omega) (by omega) (by omega) x hx))
            (mul_nonneg (Nat.cast_nonneg _) (ih0 m (w + 1) hm1 (by omega) (by omega) x hx)))
          t ht
      have hM2_k0 : ∀ m w, 1 ≤ m → m + w = k0 → 1 ≤ w → ∀ t, 0 ≤ t → U (m + 1) (w - 1) t ≤ U m w t := by
        intro m w hm1 hkw hw1 t ht
        let rTot := k0 * (d - 2) + 2 - m
        let r1 := min (k0 * (d - m)) rTot
        let r0 := rTot - r1
        let rTot' := k0 * (d - 2) + 2 - (m + 1)
        let r1' := min (k0 * (d - (m + 1))) rTot'
        let r0' := rTot' - r1'
        have hlam1 : (m : ℝ) + (r1 : ℝ) + (r0 : ℝ) = ((k0 * (d - 2) + 2 : ℕ) : ℝ) := by
          simpa only [hkw] using hlam_eq m w hm1
        have hlam2 : ((m + 1 : ℕ) : ℝ) + (r1' : ℝ) + (r0' : ℝ) = ((k0 * (d - 2) + 2 : ℕ) : ℝ) := by
          have hk' : m + 1 + (w - 1) = k0 := by omega
          simpa only [hk'] using hlam_eq (m + 1) (w - 1) (by omega)
        have hrt_sub : (r1 : ℝ) + (r0 : ℝ) = (r1' : ℝ) + (r0' : ℝ) + 1 := by
          have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          linarith
        have hw_succ : w - 1 + 1 = w := by omega
        refine ode_le_of_deriv (lam := ((k0 * (d - 2) + 2 : ℕ) : ℝ))
          (f := U m w) (g := U (m + 1) (w - 1))
          (rf := fun x => (r1 : ℝ) * U (m + 1) w x + (r0 : ℝ) * U m (w + 1) x)
          (rg := fun x => (r1' : ℝ) * U (m + 2) (w - 1) x + (r0' : ℝ) * U (m + 1) w x)
          (by rw [hU0_all m w, hU0_all (m + 1) (w - 1)])
          (fun x => by
            have h := hUd m w hm1 (by omega) x
            rw [← hlam1]
            convert h using 1
            dsimp only [r1, r0, rTot]; rw [hkw]; ring)
          (fun x => by
            have h := hUd (m + 1) (w - 1) (by omega) (by omega) x
            have hk' : m + 1 + (w - 1) = k0 := by omega
            rw [← hlam2]
            convert h using 1
            dsimp only [r1', r0', rTot']; rw [hk', hw_succ]; ring)
          (fun x hx => by
            have ha : 0 ≤ U m (w + 1) x - U (m + 1) w x :=
              sub_nonneg.mpr (by simpa only [Nat.add_sub_cancel] using ih2 m (w + 1) hm1 (by omega) (by omega) (by omega) x hx)
            have hb : 0 ≤ U (m + 1) w x - U (m + 2) (w - 1) x :=
              sub_nonneg.mpr (ih2 (m + 1) w (by omega) (by omega) (by omega) hw1 x hx)
            have hc : 0 ≤ U (m + 2) (w - 1) x := ih0 (m + 2) (w - 1) (by omega) (by omega) (by omega) x hx
            have hdiff : ((r1 : ℝ) * U (m + 1) w x + (r0 : ℝ) * U m (w + 1) x) -
                ((r1' : ℝ) * U (m + 2) (w - 1) x + (r0' : ℝ) * U (m + 1) w x) =
                (r0 : ℝ) * (U m (w + 1) x - U (m + 1) w x) +
                (1 + (r1' : ℝ)) * (U (m + 1) w x - U (m + 2) (w - 1) x) +
                U (m + 2) (w - 1) x := by
              have hr1eq : (r1 : ℝ) + (r0 : ℝ) - (r0' : ℝ) = 1 + (r1' : ℝ) := by linarith
              calc
                ((r1 : ℝ) * U (m + 1) w x + (r0 : ℝ) * U m (w + 1) x) -
                    ((r1' : ℝ) * U (m + 2) (w - 1) x + (r0' : ℝ) * U (m + 1) w x)
                    = (r0 : ℝ) * (U m (w + 1) x - U (m + 1) w x) +
                      ((r1 : ℝ) + (r0 : ℝ) - (r0' : ℝ)) * (U (m + 1) w x - U (m + 2) (w - 1) x) +
                      ((r1 : ℝ) + (r0 : ℝ) - (r1' : ℝ) - (r0' : ℝ)) * U (m + 2) (w - 1) x := by ring
                _ = (r0 : ℝ) * (U m (w + 1) x - U (m + 1) w x) +
                    (1 + (r1' : ℝ)) * (U (m + 1) w x - U (m + 2) (w - 1) x) +
                    U (m + 2) (w - 1) x := by rw [hr1eq, hrt_sub]; ring
            have hge : 0 ≤ (r0 : ℝ) * (U m (w + 1) x - U (m + 1) w x) +
                (1 + (r1' : ℝ)) * (U (m + 1) w x - U (m + 2) (w - 1) x) + U (m + 2) (w - 1) x := by
              have hr0nn : (0 : ℝ) ≤ (r0 : ℝ) := Nat.cast_nonneg _
              have hr1nn : (0 : ℝ) ≤ 1 + (r1' : ℝ) := by positivity
              nlinarith
            linarith)
          t ht
      have hM1_k0 : ∀ m w, 1 ≤ m → m + w = k0 → ∀ t, 0 ≤ t → U m (w + 1) t ≤ U m w t := by
        intro m w hm1 hkw t ht
        let rTot := k0 * (d - 2) + 2 - m
        let r1 := min (k0 * (d - m)) rTot
        let r0 := rTot - r1
        have hlam1 : (m : ℝ) + (r1 : ℝ) + (r0 : ℝ) = ((k0 * (d - 2) + 2 : ℕ) : ℝ) := by
          simpa only [hkw] using hlam_eq m w hm1
        by_cases hk_top : k0 = d - 2
        · -- U m (w + 1) = Ψ m and U (m + 1) w = Ψ (m + 1)
          have hUw1 : ∀ x, U m (w + 1) x = Ψ m x := fun x => hUb m (w + 1) x (Or.inl (by omega))
          have hUm1 : ∀ x, U (m + 1) w x = Ψ (m + 1) x := fun x => hUb (m + 1) w x (Or.inl (by omega))
          rw [hUw1 t]
          refine ode_le_of_deriv (lam := (m : ℝ) + (r1 : ℝ) + (r0 : ℝ))
            (f := U m w) (g := Ψ m)
            (rf := fun x => (r1 : ℝ) * Ψ (m + 1) x + (r0 : ℝ) * Ψ m x)
            (rg := fun x => ((r1 : ℝ) + (r0 : ℝ)) * Ψ m x + ((d - 1) * (d - m) : ℝ) * (Ψ (m + 1) x - Ψ m x))
            (by rw [hU0_all m w, hΨ0 m])
            (fun x => by
              have h := hUd m w hm1 (by omega) x
              rw [hUm1 x, hUw1 x] at h
              convert h using 1
              dsimp only [r1, r0, rTot]; rw [hkw]; ring)
            (fun x => by convert hΨm m (by omega) x using 1; ring)
            (fun x hx => by
              have hr1_le : r1 ≤ (d - 1) * (d - m) :=
                le_trans (min_le_left _ _) (Nat.mul_le_mul_right _ (by omega))
              have hr1_r : (r1 : ℝ) ≤ ((d : ℝ) - 1) * ((d : ℝ) - (m : ℝ)) := by
                have h1 : (r1 : ℝ) ≤ (((d - 1) * (d - m) : ℕ) : ℝ) := by exact_mod_cast hr1_le
                rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, Nat.cast_sub (by omega : m ≤ d)] at h1
                exact h1
              have hdiff := sub_nonpos.mpr (hΨanti m (by omega) x hx)
              nlinarith)
            t ht
        · -- k0 ≤ d - 3, so m + (w + 1) = k0 + 1 ≤ d - 2
          have hk1_le : k0 + 1 ≤ d - 2 := by omega
          let rTot' := (k0 + 1) * (d - 2) + 2 - m
          let r1' := min ((k0 + 1) * (d - m)) rTot'
          let r0' := rTot' - r1'
          have hlam2 : (m : ℝ) + (r1' : ℝ) + (r0' : ℝ) = (((k0 + 1) * (d - 2) + 2 : ℕ) : ℝ) := by
            have hk' : m + (w + 1) = k0 + 1 := by omega
            simpa only [hk'] using hlam_eq m (w + 1) hm1
          have hr1_le : r1 ≤ r1' := by
            apply min_le_min
            · exact Nat.mul_le_mul_right _ (Nat.le_succ k0)
            · have : k0 * (d - 2) ≤ (k0 + 1) * (d - 2) := Nat.mul_le_mul_right _ (Nat.le_succ k0)
              omega
          have hdiff_lam : (r1' : ℝ) + (r0' : ℝ) - ((r1 : ℝ) + (r0 : ℝ)) = ((d - 2 : ℕ) : ℝ) := by
            have h1 : ((k0 + 1) * (d - 2) + 2 : ℕ) = k0 * (d - 2) + 2 + (d - 2) := by ring
            have h2 : (((k0 + 1) * (d - 2) + 2 : ℕ) : ℝ) = ((k0 * (d - 2) + 2 : ℕ) : ℝ) + ((d - 2 : ℕ) : ℝ) := by
              exact_mod_cast h1
            linarith
          refine ode_le_of_deriv (lam := (m : ℝ) + (r1 : ℝ) + (r0 : ℝ))
            (f := U m w) (g := U m (w + 1))
            (rf := fun x => (r1 : ℝ) * U (m + 1) w x + (r0 : ℝ) * U m (w + 1) x)
            (rg := fun x => (-((d - 2 : ℕ) : ℝ)) * U m (w + 1) x +
              (r1' : ℝ) * U (m + 1) (w + 1) x + (r0' : ℝ) * U m (w + 2) x)
            (by rw [hU0_all m w, hU0_all m (w + 1)])
            (fun x => by
              have h := hUd m w hm1 (by omega) x
              convert h using 1
              dsimp only [r1, r0, rTot]; rw [hkw]; ring)
            (fun x => by
              have h := hUd m (w + 1) hm1 (by omega) x
              have hk' : m + (w + 1) = k0 + 1 := by omega
              have hstep : -((m : ℝ) + (r1 : ℝ) + (r0 : ℝ)) * U m (w + 1) x +
                  (-((d - 2 : ℕ) : ℝ) * U m (w + 1) x + (r1' : ℝ) * U (m + 1) (w + 1) x + (r0' : ℝ) * U m (w + 2) x) =
                  -(m : ℝ) * U m (w + 1) x + (r1' : ℝ) * (U (m + 1) (w + 1) x - U m (w + 1) x) +
                  (r0' : ℝ) * (U m (w + 1 + 1) x - U m (w + 1) x) := by
                have heq : (m : ℝ) + (r1 : ℝ) + (r0 : ℝ) + ((d - 2 : ℕ) : ℝ) = (m : ℝ) + (r1' : ℝ) + (r0' : ℝ) := by
                  linarith
                calc
                  -((m : ℝ) + (r1 : ℝ) + (r0 : ℝ)) * U m (w + 1) x +
                      (-((d - 2 : ℕ) : ℝ) * U m (w + 1) x + (r1' : ℝ) * U (m + 1) (w + 1) x + (r0' : ℝ) * U m (w + 2) x)
                      = -((m : ℝ) + (r1 : ℝ) + (r0 : ℝ) + ((d - 2 : ℕ) : ℝ)) * U m (w + 1) x +
                        (r1' : ℝ) * U (m + 1) (w + 1) x + (r0' : ℝ) * U m (w + 2) x := by ring
                  _ = -((m : ℝ) + (r1' : ℝ) + (r0' : ℝ)) * U m (w + 1) x +
                        (r1' : ℝ) * U (m + 1) (w + 1) x + (r0' : ℝ) * U m (w + 2) x := by rw [heq]
                  _ = -(m : ℝ) * U m (w + 1) x + (r1' : ℝ) * (U (m + 1) (w + 1) x - U m (w + 1) x) +
                        (r0' : ℝ) * (U m (w + 1 + 1) x - U m (w + 1) x) := by ring
              rw [hstep]
              convert h using 1
              dsimp only [r1', r0', rTot']; rw [hk'])
            (fun x hx => by
              have h1 : U (m + 1) (w + 1) x ≤ U (m + 1) w x := ih1 (m + 1) w (by omega) (by omega) (by omega) x hx
              have h2 : U (m + 1) w x ≤ U m (w + 1) x := by
                simpa only [Nat.add_sub_cancel] using ih2 m (w + 1) hm1 (by omega) (by omega) (by omega) x hx
              have h3 : U m (w + 2) x ≤ U m (w + 1) x := ih1 m (w + 1) hm1 (by omega) (by omega) x hx
              have hr1r : (r1 : ℝ) ≤ (r1' : ℝ) := by exact_mod_cast hr1_le
              have hr1nn : (0 : ℝ) ≤ (r1 : ℝ) := Nat.cast_nonneg _
              have hr0nn : (0 : ℝ) ≤ (r0' : ℝ) := Nat.cast_nonneg _
              have hident : ((r1 : ℝ) * U (m + 1) w x + (r0 : ℝ) * U m (w + 1) x) -
                  (-((d - 2 : ℕ) : ℝ) * U m (w + 1) x + (r1' : ℝ) * U (m + 1) (w + 1) x + (r0' : ℝ) * U m (w + 2) x) =
                  (r1 : ℝ) * (U (m + 1) w x - U (m + 1) (w + 1) x) +
                  ((r1' : ℝ) - (r1 : ℝ)) * (U m (w + 1) x - U (m + 1) (w + 1) x) +
                  (r0' : ℝ) * (U m (w + 1) x - U m (w + 2) x) := by
                have hd2 : ((d - 2 : ℕ) : ℝ) = (r1' : ℝ) + (r0' : ℝ) - (r1 : ℝ) - (r0 : ℝ) := by linarith
                rw [hd2]; ring
              have hp1 : 0 ≤ (r1 : ℝ) * (U (m + 1) w x - U (m + 1) (w + 1) x) := mul_nonneg hr1nn (by linarith)
              have hp2 : 0 ≤ ((r1' : ℝ) - (r1 : ℝ)) * (U m (w + 1) x - U (m + 1) (w + 1) x) :=
                mul_nonneg (by linarith) (by linarith)
              have hp3 : 0 ≤ (r0' : ℝ) * (U m (w + 1) x - U m (w + 2) x) := mul_nonneg hr0nn (by linarith)
              linarith)
            t ht
      refine ⟨?_, ?_, ?_⟩
      · intro m w hm1 hmd hge t ht
        by_cases hkeq : m + w = k0
        · exact hM0_k0 m w hm1 hkeq t ht
        · exact ih0 m w hm1 hmd (by omega) t ht
      · intro m w hm1 hge hle hw1 t ht
        by_cases hkeq : m + w = k0
        · exact hM2_k0 m w hm1 hkeq hw1 t ht
        · exact ih2 m w hm1 (by omega) hle hw1 t ht
      · intro m w hm1 hge hle t ht
        by_cases hkeq : m + w = k0
        · exact hM1_k0 m w hm1 hkeq t ht
        · exact ih1 m w hm1 (by omega) hle t ht
  obtain ⟨hM0, hM2, hM1⟩ := hind (d - 1) le_rfl
  -- (M3): U m 0 t ≤ f m t for 1 ≤ m ≤ d
  have hM3 : ∀ k ≤ d - 1, ∀ t, 0 ≤ t → U (d - k) 0 t ≤ f (d - k) t := by
    intro k
    induction k with
    | zero =>
      intro _ t _
      simp only [Nat.sub_zero]
      rw [hUb d 0 t (Or.inr rfl), hΨd_eq t]
    | succ k ih =>
      intro hk t ht
      let m := d - (k + 1)
      have hm1 : 1 ≤ m := by omega
      have hmlt : m < d := by omega
      have hmsucc : m + 1 = d - k := by omega
      by_cases hmd1 : m = d - 1
      · change U m 0 t ≤ f m t
        rw [hUb m 0 t (Or.inl (by omega)), hmd1, hΨd1_eq t]
      · have hm_le : m ≤ d - 2 := by omega
        have hr1_eq : min (m * (d - m)) (m * (d - 2) + 2 - m) = m * (d - m) := by
          apply min_eq_left
          have hle : (m - 1) * (m - 2) + m * (d - m) + m = m * (d - 2) + 2 := by
            rcases Nat.eq_or_lt_of_le hm1 with hm_eq | hm2
            · rw [← hm_eq]; simp; omega
            · zify [hm1, (by omega : 2 ≤ d), (by omega : m ≤ d), (by omega : 2 ≤ m)]
              ring
          omega
        let rTot := m * (d - 2) + 2 - m
        let r0 := rTot - m * (d - m)
        have hih : ∀ x, 0 ≤ x → U (m + 1) 0 x ≤ f (m + 1) x := fun x hx => hmsucc ▸ ih (by omega) x hx
        refine ode_le_of_deriv (lam := (m : ℝ) + (m * (d - m) : ℝ))
          (f := f m) (g := U m 0)
          (rf := fun x => (m * (d - m) : ℝ) * f (m + 1) x)
          (rg := fun x => (m * (d - m) : ℝ) * U (m + 1) 0 x + (r0 : ℝ) * (U m 1 x - U m 0 x))
          (by rw [hf0 m, hU0_all m 0])
          (fun x => by convert hfm m hmlt x using 1; ring)
          (fun x => by
            have h := hUd m 0 hm1 (by omega) x
            have hcast : ((m * (d - m) : ℕ) : ℝ) = (m : ℝ) * ((d : ℝ) - (m : ℝ)) := by
              rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hmlt)]
            have h' : HasDerivAt (U m 0)
                (-(m : ℝ) * U m 0 x + ((m * (d - m) : ℕ) : ℝ) * (U (m + 1) 0 x - U m 0 x) +
                  (r0 : ℝ) * (U m 1 x - U m 0 x)) x := by
              simpa only [add_zero, hr1_eq, r0, rTot] using h
            rw [hcast] at h'
            convert h' using 1; ring)
          (fun x hx => by
            have hdm : (0 : ℝ) ≤ (m : ℝ) * ((d : ℝ) - (m : ℝ)) :=
              mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast le_of_lt hmlt))
            have h1 := mul_le_mul_of_nonneg_left (hih x hx) hdm
            have h2 : (r0 : ℝ) * (U m 1 x - U m 0 x) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
                (sub_nonpos.mpr (hM1 m 0 hm1 (by omega) (by omega) x hx))
            linarith)
          t ht
  refine ⟨fun m w hm1 hmd t ht => hM0 m w hm1 hmd (by omega) t ht,
    fun m w hm1 hle hw1 t ht => hM2 m w hm1 (by omega) hle hw1 t ht,
    fun m w hm1 hle t ht => hM1 m w hm1 (by omega) hle t ht, ?_⟩
  intro m hm1 hmd t ht
  have heq : d - (d - m) = m := by omega
  rw [← heq]
  exact hM3 (d - m) (by omega) t ht

private lemma case_d67 {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ)
    (hd67 : d = 6 ∨ d = 7) (hH1 : H1)
    (hreg : G.IsRegularOfDegree d) (S : Finset V) (i j : S)
    (hij : G.Adj i.val j.val)
    (f : ℕ → ℝ → ℝ)
    (hf0 : ∀ m, f m 0 = 1)
    (hfd : ∀ t, HasDerivAt (f d) (-(d : ℝ) * f d t) t)
    (hfm : ∀ m < d, ∀ t, HasDerivAt (f m) (-(m : ℝ) * f m t + (m * (d - m) : ℝ) * (f (m + 1) t - f m t)) t)
    (q : Finset S → ℝ → ℝ)
    (hq0 : ∀ A, j ∉ A → q A 0 = 1)
    (hqd : ∀ A, j ∉ A → ∀ t, HasDerivAt (q A)
      (-(∑ v ∈ Aᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ)) * q A t +
        ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) t) t)
    (t : ℝ) (ht : 0 ≤ t) :
    f 1 t ≤ q {i} t := by
  have hd3 : 3 ≤ d := by omega
  obtain ⟨Ψ, hΨc, hΨ0, hΨd, hΨm⟩ := exists_ode_Psi d
  obtain ⟨U, _, hUb, hU0, hUd⟩ := exists_ode_U d hd3 Ψ hΨc hΨ0
  obtain ⟨hΨnn, hΨanti, hΨd_eq, hΨd1_eq, _⟩ := Psi_props d (by omega) f Ψ hf0 hfd hfm hΨ0 hΨd hΨm
  obtain ⟨hU0nn, hUM2, hUM1, hUM3⟩ := U_props d hd3 f Ψ U hf0 hfd hfm hΨ0 hΨd hΨm hUb hU0 hUd
  have hC : ∀ m, 1 ≤ m → m ≤ d - 2 → ∀ s, 0 ≤ s →
      (m : ℝ) * f (m + 1) s ≤ ((m - 1 : ℕ) : ℝ) * U (m + 1) 0 s + U m 1 s :=
    hH1 d hd67 f Ψ U hf0 hfd hfm hΨ0 hΨd hΨm hUb hU0 hUd
  let Nj : Finset S := Finset.univ.filter fun u : S => G.Adj u.val j.val
  have hqPsi : ∀ A : Finset S, j ∉ A → ∀ s, 0 ≤ s → Ψ (A ∩ Nj).card s ≤ q A s :=
    q_ge_Psi G d (by omega) hreg S j q hq0 hqd Ψ hΨ0 hΨd hΨm hΨanti
  have hNj_le : Nj.card ≤ d := by
    have hEq : Nj = Finset.univ.filter fun u : S => G.Adj j.val u.val := by
      ext u; simp [Nj, G.adj_comm]
    rw [hEq]
    exact graph_deg_le G d hreg S j
  have hjNj : j ∉ Nj := by simp [Nj]
  have hiNj : i ∈ Nj := by simp [Nj, hij]
  let isClq : Finset S → Prop := fun A => A ⊆ Nj ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x.val y.val
  have hmain : ∀ n : ℕ, ∀ A : Finset S, i ∈ A → j ∉ A →
      2 * (A.card - 1) ≤ ∑ x ∈ A, (A.filter fun y : S => G.Adj x.val y.val).card →
      Fintype.card S - A.card = n →
      ∀ s, 0 ≤ s → (if isClq A then f A.card s else U (A ∩ Nj).card (A.card - (A ∩ Nj).card) s) ≤ q A s := by
    intro n
    induction n with
    | zero =>
      intro A _ hjA _ hcard s _
      have hlt : A.card < Fintype.card S := by
        have h1 : A.card < (insert j A).card := by rw [Finset.card_insert_of_notMem hjA]; omega
        exact lt_of_lt_of_le h1 (Finset.card_le_univ _)
      omega
    | succ n ih =>
      intro A hiA hjA hint hcard s hs
      let m := (A ∩ Nj).card
      let w := A.card - m
      have hm1 : 1 ≤ m := Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hiA, hiNj⟩⟩
      have hm_le_A : m ≤ A.card := Finset.card_le_card Finset.inter_subset_left
      have hm_le_d : m ≤ d := le_trans (Finset.card_le_card Finset.inter_subset_right) hNj_le
      have hmw : m + w = A.card := by omega
      -- Base boundary: A.card ≥ d - 1 or m = d
      by_cases hbound : d - 1 ≤ A.card ∨ m = d
      · split_ifs with hclq
        · have hmA : m = A.card := by
            dsimp only [m]; rw [Finset.inter_eq_left.mpr hclq.1]
          have hmd : A.card = d - 1 ∨ A.card = d := by omega
          rcases hmd with h1 | h2
          · rw [h1, ← hΨd1_eq s, ← h1, ← hmA]; exact hqPsi A hjA s hs
          · rw [h2, ← hΨd_eq s, ← h2, ← hmA]; exact hqPsi A hjA s hs
        · rw [hUb m w s (by omega)]
          exact hqPsi A hjA s hs
      · have hA_le : A.card ≤ d - 2 := by omega
        have hm_lt : m < d := by omega
        let B := Nj \ A
        let W := (insert j (A ∪ Nj))ᶜ
        have hBW_disj : Disjoint B W := by
          rw [Finset.disjoint_left]; intro v hvB hvW
          exact (Finset.mem_compl.mp hvW) (Finset.mem_insert_of_mem (Finset.mem_union_right A (Finset.mem_sdiff.mp hvB).1))
        have hBW_union : B ∪ W = (insert j A)ᶜ := by
          ext v; simp only [B, W, Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_insert, not_or]
          constructor
          · rintro (⟨hvNj, hvA⟩ | ⟨hvj, hvA, _⟩); exact ⟨fun h => hjNj (h ▸ hvNj), hvA⟩; exact ⟨hvj, hvA⟩
          · rintro ⟨hvj, hvA⟩; by_cases hvNj : v ∈ Nj; exact Or.inl ⟨hvNj, hvA⟩; exact Or.inr ⟨hvj, hvA, hvNj⟩
        let r1 : ℕ := ∑ v ∈ B, (A.filter fun u : S => G.Adj u.val v.val).card
        let r0 : ℕ := ∑ v ∈ W, (A.filter fun u : S => G.Adj u.val v.val).card
        have hexit : ∑ v ∈ Aᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) =
            (m : ℝ) + (r1 : ℝ) + (r0 : ℝ) := by
          have hjmem : j ∈ Aᶜ := Finset.mem_compl.mpr hjA
          rw [← Finset.add_sum_erase _ _ hjmem]
          have herase : Aᶜ.erase j = (insert j A)ᶜ := by ext v; simp
          rw [herase, ← hBW_union, Finset.sum_union hBW_disj]
          have hjf : (A.filter fun u : S => G.Adj u.val j.val) = A ∩ Nj := by ext u; simp [Nj]
          rw [hjf]; push_cast [r1, r0]; ring
        have hexit_nat : ∑ v ∈ Aᶜ, (A.filter fun u : S => G.Adj u.val v.val).card = m + r1 + r0 := by
          have hcast : ((∑ v ∈ Aᶜ, (A.filter fun u : S => G.Adj u.val v.val).card : ℕ) : ℝ) = ((m + r1 + r0 : ℕ) : ℝ) := by
            simpa [Nat.cast_sum] using hexit
          exact_mod_cast hcast
        have hB_le : B.card ≤ d - m := by
          have h1 : B.card + m = Nj.card := by
            have hdisj : Disjoint B (A ∩ Nj) := by
              rw [Finset.disjoint_left]; intro v hvB hvI
              exact (Finset.mem_sdiff.mp hvB).2 (Finset.mem_inter.mp hvI).1
            rw [← Finset.card_union_of_disjoint hdisj]
            congr 1; ext v; simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
          omega
        -- Helper: for any v ∈ (insert j A)ᶜ with eCut ≥ 1, IH applies to insert v A
        have hih_step : ∀ v ∈ (insert j A)ᶜ, 1 ≤ (A.filter fun u : S => G.Adj u.val v.val).card →
            ∀ x, 0 ≤ x →
              (if isClq (insert v A) then f (A.card + 1) x
                else U ((insert v A) ∩ Nj).card (A.card + 1 - ((insert v A) ∩ Nj).card) x) ≤ q (insert v A) x := by
          intro v hv hpos x hx
          have hvj : v ≠ j := fun h => (Finset.mem_compl.mp hv) (h ▸ Finset.mem_insert_self j A)
          have hvA : v ∉ A := fun h => (Finset.mem_compl.mp hv) (Finset.mem_insert_of_mem h)
          have hins_card : (insert v A).card = A.card + 1 := Finset.card_insert_of_notMem hvA
          have hint' : 2 * ((insert v A).card - 1) ≤
              ∑ y ∈ insert v A, ((insert v A).filter fun z : S => G.Adj y.val z.val).card := by
            rw [hins_card, graph_internal_insert G S A v hvA]; omega
          have h := ih (insert v A) (Finset.mem_insert_of_mem hiA) (by simp [hvj.symm, hjA]) hint' (by omega) x hx
          rwa [hins_card] at h
        split_ifs with hclq
        · -- Case 1: A is a clique in Nj (so m = A.card, w = 0)
          have hmA : m = A.card := by dsimp only [m]; rw [Finset.inter_eq_left.mpr hclq.1]
          have hint_clq : ∑ x ∈ A, (A.filter fun y : S => G.Adj x.val y.val).card = m * (m - 1) := by
            have hterm : ∀ x ∈ A, (A.filter fun y : S => G.Adj x.val y.val).card = m - 1 := by
              intro x hx
              have heq : (A.filter fun y : S => G.Adj x.val y.val) = A.erase x := by
                ext y; simp only [Finset.mem_filter, Finset.mem_erase]; constructor
                · rintro ⟨hyA, hadj⟩; exact ⟨fun h => G.loopless.irrefl x.val (h ▸ hadj), hyA⟩
                · rintro ⟨hxy, hyA⟩; exact ⟨hyA, hclq.2 x hx y hyA hxy.symm⟩
              rw [heq]; have := Finset.card_erase_add_one hx; omega
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, ← hmA]
          have hr10_le : r1 + r0 ≤ m * (d - m) := by
            have htot := graph_exitRate_add_internal G d hreg S A
            rw [hexit_nat, hint_clq, ← hmA] at htot
            have h1 : m * (d - m) + m + m * (m - 1) = m * d := by
              zify [hm1, (by omega : m ≤ d)]; ring
            omega
          let Bc := B.filter fun v => (A.filter fun u : S => G.Adj u.val v.val).card = m
          let Bl := B.filter fun v => (A.filter fun u : S => G.Adj u.val v.val).card < m
          have hBcl_disj : Disjoint Bc Bl := by
            rw [Finset.disjoint_left]; intro v h1 h2
            have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega
          have hBcl_union : Bc ∪ Bl = B := by
            ext v; simp only [Bc, Bl, Finset.mem_union, Finset.mem_filter]; constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
            · intro hvB
              have hle : (A.filter fun u : S => G.Adj u.val v.val).card ≤ m := by
                calc (A.filter fun u : S => G.Adj u.val v.val).card ≤ A.card := Finset.card_filter_le _ _
                  _ = m := hmA.symm
              by_cases heq : (A.filter fun u : S => G.Adj u.val v.val).card = m
              · exact Or.inl ⟨hvB, heq⟩
              · exact Or.inr ⟨hvB, by omega⟩
          let c := Bc.card
          have hc_le : c ≤ d - m := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hB_le
          let tnon := d - m - c
          let Slow := ∑ v ∈ Bl, (A.filter fun u : S => G.Adj u.val v.val).card
          have hBl_card : Bl.card ≤ tnon := by
            have : c + Bl.card = B.card := by
              rw [← Finset.card_union_of_disjoint hBcl_disj, hBcl_union]
            omega
          have hSlow_le : Slow ≤ (m - 1) * tnon := by
            calc Slow ≤ ∑ _v ∈ Bl, (m - 1) := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have := (Finset.mem_filter.mp hv).2; omega
              _ = Bl.card * (m - 1) := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ tnon * (m - 1) := Nat.mul_le_mul_right _ hBl_card
              _ = (m - 1) * tnon := mul_comm _ _
          have hr1_eq : r1 = m * c + Slow := by
            dsimp only [r1, Slow]
            rw [← hBcl_union, Finset.sum_union hBcl_disj]
            congr 1
            rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2), Finset.sum_const, smul_eq_mul, mul_comm]
          rw [← hmA]
          refine ode_le_of_deriv (lam := (m : ℝ) + (r1 : ℝ) + (r0 : ℝ))
            (f := q A) (g := f m)
            (rf := fun x => ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) x)
            (rg := fun x => ((r1 : ℝ) + (r0 : ℝ)) * f m x + (m * (d - m) : ℝ) * (f (m + 1) x - f m x))
            (by rw [hq0 A hjA, hf0 m])
            (fun x => by have h := hqd A hjA x; rw [hexit] at h; exact h)
            (fun x => by convert hfm m hm_lt x using 1; ring)
            (fun x hx => by
              rw [← hBW_union, Finset.sum_union hBW_disj, ← hBcl_union, Finset.sum_union hBcl_disj]
              have hBc_ge : ((m * c : ℕ) : ℝ) * f (m + 1) x ≤
                  ∑ v ∈ Bc, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) x := by
                have heq : ((m * c : ℕ) : ℝ) * f (m + 1) x = ∑ _v ∈ Bc, (m : ℝ) * f (m + 1) x := by
                  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]; ring
                rw [heq]
                refine Finset.sum_le_sum fun v hv => ?_
                have hvB := (Finset.mem_filter.mp hv).1
                have hdegm := (Finset.mem_filter.mp hv).2
                have hvNj := (Finset.mem_sdiff.mp hvB).1
                have hvA := (Finset.mem_sdiff.mp hvB).2
                have hvcompl : v ∈ (insert j A)ᶜ := hBW_union ▸ Finset.mem_union_left W hvB
                have hfilt_eq : (A.filter fun u : S => G.Adj u.val v.val) = A :=
                  Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
                have hclq' : isClq (insert v A) := by
                  refine ⟨Finset.insert_subset hvNj hclq.1, ?_⟩
                  intro a ha b hb hab
                  simp only [Finset.mem_insert] at ha hb
                  have hadj_all : ∀ y ∈ A, G.Adj y.val v.val := by
                    intro y hy
                    have hy' : y ∈ (A.filter fun z : S => G.Adj z.val v.val) := hfilt_eq.symm ▸ hy
                    exact (Finset.mem_filter.mp hy').2
                  rcases ha with rfl | haA <;> rcases hb with rfl | hbA
                  · exact (hab rfl).elim
                  · exact (G.adj_comm _ _).mp (hadj_all b hbA)
                  · exact hadj_all a haA
                  · exact hclq.2 a haA b hbA hab
                have hq_ge := hih_step v hvcompl (by omega) x hx
                rw [if_pos hclq', ← hmA] at hq_ge
                rw [hdegm]
                exact mul_le_mul_of_nonneg_left hq_ge (Nat.cast_nonneg _)
              have hBl_ge : (Slow : ℝ) * U (m + 1) 0 x ≤
                  ∑ v ∈ Bl, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) x := by
                have heq : (Slow : ℝ) * U (m + 1) 0 x =
                    ∑ v ∈ Bl, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * U (m + 1) 0 x := by
                  simp only [Slow, Nat.cast_sum, Finset.sum_mul]
                rw [heq]
                refine Finset.sum_le_sum fun v hv => ?_
                by_cases hpos : (A.filter fun u : S => G.Adj u.val v.val).card = 0
                · simp [hpos]
                · have hvB := (Finset.mem_filter.mp hv).1
                  have hltm := (Finset.mem_filter.mp hv).2
                  have hvNj := (Finset.mem_sdiff.mp hvB).1
                  have hvA := (Finset.mem_sdiff.mp hvB).2
                  have hvcompl : v ∈ (insert j A)ᶜ := hBW_union ▸ Finset.mem_union_left W hvB
                  have hnclq' : ¬ isClq (insert v A) := by
                    intro hc'
                    have hsub : A ⊆ A.filter fun u : S => G.Adj u.val v.val := by
                      intro u huA
                      exact Finset.mem_filter.mpr ⟨huA, hc'.2 u (Finset.mem_insert_of_mem huA) v (Finset.mem_insert_self v A) (fun h => hvA (h ▸ huA))⟩
                    have := Finset.card_le_card hsub; omega
                  have hm_ins : (insert v A ∩ Nj).card = m + 1 := by
                    have hsub : insert v A ⊆ Nj := Finset.insert_subset hvNj hclq.1
                    rw [Finset.inter_eq_left.mpr hsub, Finset.card_insert_of_notMem hvA, ← hmA]
                  have hq_ge := hih_step v hvcompl (by omega) x hx
                  rw [if_neg hnclq', hm_ins, ← hmA, Nat.sub_self] at hq_ge
                  exact mul_le_mul_of_nonneg_left hq_ge (Nat.cast_nonneg _)
              have hW_ge : (r0 : ℝ) * U m 1 x ≤
                  ∑ v ∈ W, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) x := by
                have heq : (r0 : ℝ) * U m 1 x =
                    ∑ v ∈ W, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * U m 1 x := by
                  simp only [r0, Nat.cast_sum, Finset.sum_mul]
                rw [heq]
                refine Finset.sum_le_sum fun v hvW => ?_
                by_cases hpos : (A.filter fun u : S => G.Adj u.val v.val).card = 0
                · simp [hpos]
                · have hvW' : v ≠ j ∧ v ∉ A ∧ v ∉ Nj := by simpa [W, not_or] using hvW
                  have hvcompl : v ∈ (insert j A)ᶜ := hBW_union ▸ Finset.mem_union_right B hvW
                  have hnclq' : ¬ isClq (insert v A) := fun hc' => hvW'.2.2 (hc'.1 (Finset.mem_insert_self v A))
                  have hm_ins : (insert v A ∩ Nj).card = m := by
                    have heqI : insert v A ∩ Nj = A ∩ Nj := by
                      ext y; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
                      · rintro ⟨rfl | hyA, hyNj⟩; exact (hvW'.2.2 hyNj).elim; exact ⟨hyA, hyNj⟩
                      · rintro ⟨hyA, hyNj⟩; exact ⟨Or.inr hyA, hyNj⟩
                    rw [heqI]
                  have hq_ge := hih_step v hvcompl (by omega) x hx
                  rw [if_neg hnclq', hm_ins, ← hmA, Nat.add_sub_cancel_left] at hq_ge
                  exact mul_le_mul_of_nonneg_left hq_ge (Nat.cast_nonneg _)
              have hZ_nn : (0 : ℝ) ≤ (m : ℝ) * (tnon : ℝ) - (Slow : ℝ) - (r0 : ℝ) := by
                have hZ : Slow + r0 ≤ m * tnon := by
                  have : m * c + m * tnon = m * (d - m) := by
                    rw [← mul_add]; congr 1; omega
                  omega
                have hZr : ((Slow + r0 : ℕ) : ℝ) ≤ ((m * tnon : ℕ) : ℝ) := by exact_mod_cast hZ
                push_cast at hZr; linarith
              have hdm_eq : ((d : ℝ) - (m : ℝ)) = (c : ℝ) + (tnon : ℝ) := by
                have : d - m = c + tnon := by omega
                have hr : ((d - m : ℕ) : ℝ) = ((c + tnon : ℕ) : ℝ) := by exact_mod_cast this
                rw [Nat.cast_sub (le_of_lt hm_lt), Nat.cast_add] at hr; exact hr
              have hr1_r : (r1 : ℝ) = (m : ℝ) * (c : ℝ) + (Slow : ℝ) := by exact_mod_cast hr1_eq
              have hSlow_r : (Slow : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * (tnon : ℝ) := by exact_mod_cast hSlow_le
              have hU_M3 : U m 1 x ≤ f m x :=
                le_trans (hUM1 m 0 hm1 (by omega) x hx) (hUM3 m hm1 (le_of_lt hm_lt) x hx)
              have hU_M2 : U (m + 1) 0 x ≤ U m 1 x := by
                simpa using hUM2 m 1 hm1 (by omega) le_rfl x hx
              have hCm := hC m hm1 (by omega) x hx
              have hident : (((m * c : ℕ) : ℝ) * f (m + 1) x + (Slow : ℝ) * U (m + 1) 0 x + (r0 : ℝ) * U m 1 x) -
                  (((r1 : ℝ) + (r0 : ℝ)) * f m x + (m : ℝ) * ((d : ℝ) - (m : ℝ)) * (f (m + 1) x - f m x)) =
                  ((m : ℝ) * (tnon : ℝ) - (Slow : ℝ) - (r0 : ℝ)) * (f m x - U m 1 x) +
                  (((m - 1 : ℕ) : ℝ) * (tnon : ℝ) - (Slow : ℝ)) * (U m 1 x - U (m + 1) 0 x) +
                  (tnon : ℝ) * (((m - 1 : ℕ) : ℝ) * U (m + 1) 0 x + U m 1 x - (m : ℝ) * f (m + 1) x) := by
                have hm1r : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
                rw [Nat.cast_mul, hdm_eq, hr1_r, hm1r]; ring
              have hp1 : 0 ≤ ((m : ℝ) * (tnon : ℝ) - (Slow : ℝ) - (r0 : ℝ)) * (f m x - U m 1 x) :=
                mul_nonneg hZ_nn (by linarith)
              have hp2 : 0 ≤ (((m - 1 : ℕ) : ℝ) * (tnon : ℝ) - (Slow : ℝ)) * (U m 1 x - U (m + 1) 0 x) :=
                mul_nonneg (by linarith) (by linarith)
              have hp3 : 0 ≤ (tnon : ℝ) * (((m - 1 : ℕ) : ℝ) * U (m + 1) 0 x + U m 1 x - (m : ℝ) * f (m + 1) x) :=
                mul_nonneg (Nat.cast_nonneg _) (by linarith)
              linarith)
            s hs
        · -- Case 2: A is not a clique in Nj
          let k := m + w
          let rTot := k * (d - 2) + 2 - m
          let R1 := min (k * (d - m)) rTot
          let R0 := rTot - R1
          have hr10_le : r1 + r0 ≤ rTot := by
            have htot := graph_exitRate_add_internal G d hreg S A
            rw [hexit_nat] at htot
            have h1 : A.card * (d - 2) + 2 + 2 * (A.card - 1) = A.card * d := by
              zify [(by omega : 1 ≤ A.card), (by omega : 2 ≤ d)]; ring
            have h2 : m + r1 + r0 ≤ A.card * (d - 2) + 2 := by omega
            dsimp only [rTot, k]; rw [hmw]; omega
          have hr1_le_km : r1 ≤ k * (d - m) := by
            calc r1 = ∑ v ∈ B, (A.filter fun u : S => G.Adj u.val v.val).card := rfl
              _ ≤ ∑ _v ∈ B, A.card := Finset.sum_le_sum fun _ _ => Finset.card_filter_le _ _
              _ = B.card * A.card := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ (d - m) * k := Nat.mul_le_mul hB_le (by omega)
              _ = k * (d - m) := mul_comm _ _
          have hr1_le_R1 : r1 ≤ R1 := le_min hr1_le_km (by omega)
          have hR10_eq : (R1 : ℝ) + (R0 : ℝ) = (rTot : ℝ) := by
            have : R1 + R0 = rTot := Nat.add_sub_of_le (min_le_right _ _)
            exact_mod_cast this
          refine ode_le_of_deriv (lam := (m : ℝ) + (r1 : ℝ) + (r0 : ℝ))
            (f := q A) (g := U m w)
            (rf := fun x => ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) x)
            (rg := fun x => ((r1 : ℝ) + (r0 : ℝ)) * U m w x +
              (R1 : ℝ) * (U (m + 1) w x - U m w x) + (R0 : ℝ) * (U m (w + 1) x - U m w x))
            (by rw [hq0 A hjA, hU0 m w (by omega)])
            (fun x => by have h := hqd A hjA x; rw [hexit] at h; exact h)
            (fun x => by convert hUd m w hm1 (by omega) x using 1; ring)
            (fun x hx => by
              rw [← hBW_union, Finset.sum_union hBW_disj]
              have hnclq_ins : ∀ v : S, ¬ isClq (insert v A) := by
                intro v ⟨hsub, hpair⟩
                apply hclq
                refine ⟨Finset.Subset.trans (Finset.subset_insert v A) hsub, fun a ha b hb hab =>
                  hpair a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab⟩
              have hB_ge : (r1 : ℝ) * U (m + 1) w x ≤
                  ∑ v ∈ B, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) x := by
                have heq : (r1 : ℝ) * U (m + 1) w x =
                    ∑ v ∈ B, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * U (m + 1) w x := by
                  simp only [r1, Nat.cast_sum, Finset.sum_mul]
                rw [heq]
                refine Finset.sum_le_sum fun v hvB => ?_
                by_cases hpos : (A.filter fun u : S => G.Adj u.val v.val).card = 0
                · simp [hpos]
                · have hvNj := (Finset.mem_sdiff.mp hvB).1
                  have hvA := (Finset.mem_sdiff.mp hvB).2
                  have hvcompl : v ∈ (insert j A)ᶜ := hBW_union ▸ Finset.mem_union_left W hvB
                  have hm_ins : (insert v A ∩ Nj).card = m + 1 := by
                    have heqI : insert v A ∩ Nj = insert v (A ∩ Nj) := by
                      ext y; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
                      · rintro ⟨rfl | hyA, hyNj⟩; exact Or.inl rfl; exact Or.inr ⟨hyA, hyNj⟩
                      · rintro (rfl | ⟨hyA, hyNj⟩); exact ⟨Or.inl rfl, hvNj⟩; exact ⟨Or.inr hyA, hyNj⟩
                    rw [heqI, Finset.card_insert_of_notMem (fun h => hvA (Finset.mem_inter.mp h).1)]
                  have hq_ge := hih_step v hvcompl (by omega) x hx
                  rw [if_neg (hnclq_ins v), hm_ins, show A.card + 1 - (m + 1) = w by omega] at hq_ge
                  exact mul_le_mul_of_nonneg_left hq_ge (Nat.cast_nonneg _)
              have hW_ge : (r0 : ℝ) * U m (w + 1) x ≤
                  ∑ v ∈ W, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) x := by
                have heq : (r0 : ℝ) * U m (w + 1) x =
                    ∑ v ∈ W, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * U m (w + 1) x := by
                  simp only [r0, Nat.cast_sum, Finset.sum_mul]
                rw [heq]
                refine Finset.sum_le_sum fun v hvW => ?_
                by_cases hpos : (A.filter fun u : S => G.Adj u.val v.val).card = 0
                · simp [hpos]
                · have hvW' : v ≠ j ∧ v ∉ A ∧ v ∉ Nj := by simpa [W, not_or] using hvW
                  have hvcompl : v ∈ (insert j A)ᶜ := hBW_union ▸ Finset.mem_union_right B hvW
                  have hm_ins : (insert v A ∩ Nj).card = m := by
                    have heqI : insert v A ∩ Nj = A ∩ Nj := by
                      ext y; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
                      · rintro ⟨rfl | hyA, hyNj⟩; exact (hvW'.2.2 hyNj).elim; exact ⟨hyA, hyNj⟩
                      · rintro ⟨hyA, hyNj⟩; exact ⟨Or.inr hyA, hyNj⟩
                    rw [heqI]
                  have hq_ge := hih_step v hvcompl (by omega) x hx
                  rw [if_neg (hnclq_ins v), hm_ins, show A.card + 1 - m = w + 1 by omega] at hq_ge
                  exact mul_le_mul_of_nonneg_left hq_ge (Nat.cast_nonneg _)
              have hr1_r : (r1 : ℝ) ≤ (R1 : ℝ) := by exact_mod_cast hr1_le_R1
              have hrt_r : (r1 : ℝ) + (r0 : ℝ) ≤ (rTot : ℝ) := by exact_mod_cast hr10_le
              have hM2_x : U (m + 1) w x ≤ U m (w + 1) x := by
                simpa only [Nat.add_sub_cancel] using hUM2 m (w + 1) hm1 (by omega) (by omega) x hx
              have hM1_x : U m (w + 1) x ≤ U m w x := hUM1 m w hm1 (by omega) x hx
              have hident : ((r1 : ℝ) * U (m + 1) w x + (r0 : ℝ) * U m (w + 1) x) -
                  (((r1 : ℝ) + (r0 : ℝ)) * U m w x + (R1 : ℝ) * (U (m + 1) w x - U m w x) +
                    (R0 : ℝ) * (U m (w + 1) x - U m w x)) =
                  ((R1 : ℝ) - (r1 : ℝ)) * (U m (w + 1) x - U (m + 1) w x) +
                  ((rTot : ℝ) - (r1 : ℝ) - (r0 : ℝ)) * (U m w x - U m (w + 1) x) := by
                have hR0 : (R0 : ℝ) = (rTot : ℝ) - (R1 : ℝ) := by linarith
                rw [hR0]; ring
              have hp1 : 0 ≤ ((R1 : ℝ) - (r1 : ℝ)) * (U m (w + 1) x - U (m + 1) w x) :=
                mul_nonneg (by linarith) (by linarith)
              have hp2 : 0 ≤ ((rTot : ℝ) - (r1 : ℝ) - (r0 : ℝ)) * (U m w x - U m (w + 1) x) :=
                mul_nonneg (by linarith) (by linarith)
              linarith)
            s hs
  have hne : i ≠ j := fun h => G.ne_of_adj hij (congrArg Subtype.val h)
  have hclq_i : isClq {i} := ⟨Finset.singleton_subset_iff.mpr hiNj, fun a ha b hb hab => by
    simp only [Finset.mem_singleton] at ha hb; exact (hab (ha.trans hb.symm)).elim⟩
  have hres := hmain (Fintype.card S - 1) {i} (Finset.mem_singleton_self i)
    (by simp [hne.symm]) (by simp) (by simp) t ht
  rw [if_pos hclq_i, Finset.card_singleton] at hres
  exact hres

/-! ### Section 6: Unconditional Sound Reduction to the 4-Variable `(m, R1, R0, E)` Integral Bellman Lemma `H2` (`d ≥ 8`) -/

private lemma case_d_ge_8 {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ)
    (hd8 : 8 ≤ d) (hH2 : H2)
    (hreg : G.IsRegularOfDegree d) (S : Finset V) (i j : S)
    (hij : G.Adj i.val j.val) (hS : ∀ v, G.Adj i.val v → v ∈ S)
    (f : ℕ → ℝ → ℝ)
    (hf0 : ∀ m, f m 0 = 1)
    (hfd : ∀ t, HasDerivAt (f d) (-(d : ℝ) * f d t) t)
    (hfm : ∀ m < d, ∀ t, HasDerivAt (f m) (-(m : ℝ) * f m t + (m * (d - m) : ℝ) * (f (m + 1) t - f m t)) t)
    (q : Finset S → ℝ → ℝ)
    (hq0 : ∀ A, j ∉ A → q A 0 = 1)
    (hqd : ∀ A, j ∉ A → ∀ t, HasDerivAt (q A)
      (-(∑ v ∈ Aᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ)) * q A t +
        ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) t) t)
    (t : ℝ) (ht : 0 ≤ t) :
    f 1 t ≤ q {i} t := by
  obtain ⟨Vbell, hVcont, hVd, hVr0, hVbell, hVstart⟩ := hH2 d hd8 f hf0 hfd hfm
  have hVr0_le : ∀ m, 1 ≤ m → m ≤ d → ∀ r1 e, r1 + e ≤ (d - 1) * (d - m) →
      ∀ r0 r0', r0 ≤ r0' → ∀ s, 0 ≤ s → Vbell m r1 r0' e s ≤ Vbell m r1 r0 e s := by
    intro m hm1 hmd r1 e hr1e r0 r0' hle s hs
    induction hle with
    | refl => exact le_rfl
    | @step k hk ih => exact le_trans (hVr0 m hm1 hmd r1 e hr1e k s hs) ih
  have hqcont : ∀ A : Finset S, j ∉ A → Continuous (q A) :=
    fun A hjA => Differentiable.continuous (fun s => (hqd A hjA s).differentiableAt)
  let Nj : Finset S := Finset.univ.filter fun u : S => G.Adj u.val j.val
  have hNj_le : Nj.card ≤ d := by
    have hEq : Nj = Finset.univ.filter fun u : S => G.Adj j.val u.val := by
      ext u; simp [Nj, G.adj_comm]
    rw [hEq]
    exact graph_deg_le G d hreg S j
  have hjNj : j ∉ Nj := by simp [Nj]
  have hiNj : i ∈ Nj := by simp [Nj, hij]
  -- Helper: R1(A) + E(A) ≤ |B(A)| * (d - 1) for every j ∉ A
  have hR1E_bound : ∀ A : Finset S, j ∉ A →
      let B := Nj \ A
      let W := (insert j (A ∪ Nj))ᶜ
      (∑ u ∈ B, (A.filter fun x : S => G.Adj x.val u.val).card) +
      (∑ u ∈ B, (W.filter fun y : S => G.Adj u.val y.val).card) ≤ B.card * (d - 1) := by
    intro A hjA
    dsimp only
    let B := Nj \ A
    let W := (insert j (A ∪ Nj))ᶜ
    rw [← Finset.sum_add_distrib]
    calc ∑ u ∈ B, ((A.filter fun x : S => G.Adj x.val u.val).card +
            (W.filter fun y : S => G.Adj u.val y.val).card)
        ≤ ∑ _u ∈ B, (d - 1) := by
          refine Finset.sum_le_sum fun u huB => ?_
          have huNj := (Finset.mem_sdiff.mp huB).1
          have huj : G.Adj u.val j.val := (Finset.mem_filter.mp huNj).2
          have hdeg_u := graph_deg_le G d hreg S u
          let sA := A.filter fun y : S => G.Adj u.val y.val
          let sW := W.filter fun y : S => G.Adj u.val y.val
          have hsA_eq : (A.filter fun x : S => G.Adj x.val u.val).card = sA.card := by
            congr 1; ext y; simp [sA, G.adj_comm]
          have hdisj : Disjoint sA sW := by
            rw [Finset.disjoint_left]; intro y hyA hyW
            have hyW' : y ≠ j ∧ y ∉ A ∧ y ∉ Nj := by simpa [W, not_or] using (Finset.mem_filter.mp hyW).1
            exact hyW'.2.1 (Finset.mem_filter.mp hyA).1
          have hsub : sA ∪ sW ⊆ (Finset.univ.filter fun y : S => G.Adj u.val y.val).erase j := by
            intro y hy
            rw [Finset.mem_erase, Finset.mem_filter]
            rcases Finset.mem_union.mp hy with hyA | hyW
            · exact ⟨fun h => hjA (h ▸ (Finset.mem_filter.mp hyA).1), Finset.mem_univ _, (Finset.mem_filter.mp hyA).2⟩
            · have hyW' : y ≠ j ∧ y ∉ A ∧ y ∉ Nj := by simpa [W, not_or] using (Finset.mem_filter.mp hyW).1
              exact ⟨hyW'.1, Finset.mem_univ _, (Finset.mem_filter.mp hyW).2⟩
          have hjmem : j ∈ Finset.univ.filter fun y : S => G.Adj u.val y.val := by simp [huj]
          have hcard_er := Finset.card_erase_add_one hjmem
          have hcard_u : (sA ∪ sW).card = sA.card + sW.card := Finset.card_union_of_disjoint hdisj
          have hle := Finset.card_le_card hsub
          rw [hsA_eq]
          change sA.card + sW.card ≤ d - 1
          omega
      _ = B.card * (d - 1) := by rw [Finset.sum_const, smul_eq_mul]
  -- Helper: q A t = exp (-d*t) when (A ∩ Nj).card = d
  have hq_md : ∀ n : ℕ, ∀ A : Finset S, j ∉ A → (A ∩ Nj).card = d → Fintype.card S - A.card = n →
      ∀ s, q A s = Real.exp (-(d : ℝ) * s) := by
    intro n
    induction n with
    | zero =>
      intro A hjA _ hcard _
      have hlt : A.card < Fintype.card S := by
        have h1 : A.card < (insert j A).card := by rw [Finset.card_insert_of_notMem hjA]; omega
        exact lt_of_lt_of_le h1 (Finset.card_le_univ _)
      omega
    | succ n ih =>
      intro A hjA hmA hcard s
      have hNj_sub : Nj ⊆ A := by
        have h1 : A ∩ Nj = Nj := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        intro x hx; exact (Finset.mem_inter.mp (h1.symm ▸ hx)).1
      let r0 : ℕ := ∑ v ∈ (insert j A)ᶜ, (A.filter fun u : S => G.Adj u.val v.val).card
      have hexit : ∑ v ∈ Aᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) = (d : ℝ) + (r0 : ℝ) := by
        have hjmem : j ∈ Aᶜ := Finset.mem_compl.mpr hjA
        rw [← Finset.add_sum_erase _ _ hjmem]
        have herase : Aᶜ.erase j = (insert j A)ᶜ := by ext v; simp
        rw [herase]
        have hjf : (A.filter fun u : S => G.Adj u.val j.val) = A ∩ Nj := by ext u; simp [Nj]
        rw [hjf, hmA]; simp [r0]
      refine ode_unique (lam := (d : ℝ) + (r0 : ℝ)) (f := q A) (g := fun s => Real.exp (-(d : ℝ) * s))
        (r := fun x => (r0 : ℝ) * Real.exp (-(d : ℝ) * x))
        (by rw [hq0 A hjA]; simp) ?_ (fun x => by convert hasDerivAt_exp_mul (-(d : ℝ)) x using 1; ring) s
      intro x
      have h := hqd A hjA x
      rw [hexit] at h
      have hsum : ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) x =
          (r0 : ℝ) * Real.exp (-(d : ℝ) * x) := by
        have hr0eq : (r0 : ℝ) * Real.exp (-(d : ℝ) * x) =
            ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * Real.exp (-(d : ℝ) * x) := by
          simp only [r0, Nat.cast_sum, Finset.sum_mul]
        rw [hr0eq]
        apply Finset.sum_congr rfl
        intro v hv
        have hvj : v ≠ j := fun h => (Finset.mem_compl.mp hv) (h ▸ Finset.mem_insert_self j A)
        have hvA : v ∉ A := fun h => (Finset.mem_compl.mp hv) (Finset.mem_insert_of_mem h)
        have hm' : (insert v A ∩ Nj).card = d := by
          have : insert v A ∩ Nj = Nj := Finset.inter_eq_right.mpr (Finset.Subset.trans hNj_sub (Finset.subset_insert v A))
          have hNj_ge : d ≤ Nj.card := hmA ▸ Finset.card_le_card Finset.inter_subset_right
          rw [this]; omega
        rw [ih (insert v A) (by simp [hvj.symm, hjA]) hm' (by rw [Finset.card_insert_of_notMem hvA]; omega) x]
      rwa [hsum] at h
  -- Main DAG induction: Vbell (m A) (R1 A) (R0 A) (E A) s ≤ q A s
  have hmain : ∀ n : ℕ, ∀ A : Finset S, i ∈ A → j ∉ A → Fintype.card S - A.card = n →
      ∀ s, 0 ≤ s →
        let m := (A ∩ Nj).card
        let B := Nj \ A
        let W := (insert j (A ∪ Nj))ᶜ
        let R1 := ∑ u ∈ B, (A.filter fun x : S => G.Adj x.val u.val).card
        let R0 := ∑ v ∈ W, (A.filter fun x : S => G.Adj x.val v.val).card
        let E := ∑ u ∈ B, (W.filter fun y : S => G.Adj u.val y.val).card
        Vbell m R1 R0 E s ≤ q A s := by
    intro n
    induction n with
    | zero =>
      intro A _ hjA hcard _ _
      have hlt : A.card < Fintype.card S := by
        have h1 : A.card < (insert j A).card := by rw [Finset.card_insert_of_notMem hjA]; omega
        exact lt_of_lt_of_le h1 (Finset.card_le_univ _)
      omega
    | succ n ih =>
      intro A hiA hjA hcard s hs
      dsimp only
      let m := (A ∩ Nj).card
      let B := Nj \ A
      let W := (insert j (A ∪ Nj))ᶜ
      let R1 := ∑ u ∈ B, (A.filter fun x : S => G.Adj x.val u.val).card
      let R0 := ∑ v ∈ W, (A.filter fun x : S => G.Adj x.val v.val).card
      let E := ∑ u ∈ B, (W.filter fun y : S => G.Adj u.val y.val).card
      have hm1 : 1 ≤ m := Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hiA, hiNj⟩⟩
      have hm_le_d : m ≤ d := le_trans (Finset.card_le_card Finset.inter_subset_right) hNj_le
      have hB_le : B.card ≤ d - m := by
        have h1 : B.card + m = Nj.card := by
          have hdisj : Disjoint B (A ∩ Nj) := by
            rw [Finset.disjoint_left]; intro v hvB hvI
            exact (Finset.mem_sdiff.mp hvB).2 (Finset.mem_inter.mp hvI).1
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1; ext v; simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        omega
      by_cases hmd : m = d
      · change Vbell m R1 R0 E s ≤ q A s
        have hB_empty : B = ∅ := Finset.card_eq_zero.mp (by omega)
        have hR1_zero : R1 = 0 := by simp [R1, hB_empty]
        have hE_zero : E = 0 := by simp [E, hB_empty]
        rw [hmd, hR1_zero, hE_zero, hq_md (n + 1) A hjA hmd hcard s]
        exact hVd R0 s hs
      · change Vbell m R1 R0 E s ≤ q A s
        have hmlt : m < d := by omega
        have hBW_disj : Disjoint B W := by
          rw [Finset.disjoint_left]; intro v hvB hvW
          exact (Finset.mem_compl.mp hvW) (Finset.mem_insert_of_mem (Finset.mem_union_right A (Finset.mem_sdiff.mp hvB).1))
        have hBW_union : B ∪ W = (insert j A)ᶜ := by
          ext v; simp only [B, W, Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_insert, not_or]
          constructor
          · rintro (⟨hvNj, hvA⟩ | ⟨hvj, hvA, _⟩); exact ⟨fun h => hjNj (h ▸ hvNj), hvA⟩; exact ⟨hvj, hvA⟩
          · rintro ⟨hvj, hvA⟩; by_cases hvNj : v ∈ Nj; exact Or.inl ⟨hvNj, hvA⟩; exact Or.inr ⟨hvj, hvA, hvNj⟩
        have hR1E_le_B : R1 + E ≤ B.card * (d - 1) := hR1E_bound A hjA
        have hR1E_le : R1 + E ≤ (d - 1) * (d - m) := by
          calc R1 + E ≤ B.card * (d - 1) := hR1E_le_B
            _ ≤ (d - m) * (d - 1) := Nat.mul_le_mul_right _ hB_le
            _ = (d - 1) * (d - m) := mul_comm _ _
        have hexit : ∑ v ∈ Aᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) = ((m + R1 + R0 : ℕ) : ℝ) := by
          have hjmem : j ∈ Aᶜ := Finset.mem_compl.mpr hjA
          rw [← Finset.add_sum_erase _ _ hjmem]
          have herase : Aᶜ.erase j = (insert j A)ᶜ := by ext v; simp
          rw [herase, ← hBW_union, Finset.sum_union hBW_disj]
          have hjf : (A.filter fun u : S => G.Adj u.val j.val) = A ∩ Nj := by ext u; simp [Nj]
          rw [hjf]; push_cast [R1, R0]; ring
        -- Embed B into Fin (d - m) and pad remaining entries with 0
        let eB : B ≃ Fin B.card := (Fintype.equivFin B).trans (finCongr (Fintype.card_coe B))
        let emb : B → Fin (d - m) := fun u => Fin.castLE hB_le (eB u)
        have hemb_inj : Function.Injective emb := fun u1 u2 h =>
          eB.injective (Fin.castLE_injective hB_le h)
        let a : Fin (d - m) → ℕ := fun r =>
          if h : r.val < B.card then (A.filter fun x : S => G.Adj x.val (eB.symm ⟨r.val, h⟩).val.val).card else 0
        let du : Fin (d - m) → ℕ := fun r =>
          if h : r.val < B.card then
            let u : S := (eB.symm ⟨r.val, h⟩).val
            ((B.erase u).filter fun y : S => G.Adj u.val y.val).card
          else 0
        let w : Fin (d - m) → ℕ := fun r =>
          if h : r.val < B.card then
            let u : S := (eB.symm ⟨r.val, h⟩).val
            (W.filter fun y : S => G.Adj u.val y.val).card
          else 0
        have ha_sum : ∑ r : Fin (d - m), a r = R1 := by
          have h1 : ∑ r : Fin (d - m), a r = ∑ u : B, a (emb u) := by
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
            · rw [Finset.sum_image (fun u1 _ u2 _ h => hemb_inj h)]
            · intro r _ hrnot
              have hge : ¬ r.val < B.card := by
                intro hlt
                apply hrnot
                refine Finset.mem_image.mpr ⟨eB.symm ⟨r.val, hlt⟩, Finset.mem_univ _, ?_⟩
                apply Fin.ext; simp [emb]
              simp [a, hge]
          rw [h1]
          have h2 : ∑ u : B, a (emb u) = ∑ u ∈ B.attach, (A.filter fun x : S => G.Adj x.val u.val.val).card := by
            apply Finset.sum_congr rfl
            intro u _
            have hlt : (emb u).val < B.card := (eB u).isLt
            simp only [a, hlt, ↓reduceDIte]
            have hsym : eB.symm ⟨(emb u).val, hlt⟩ = u := by
              have : (⟨(emb u).val, hlt⟩ : Fin B.card) = eB u := Fin.ext rfl
              rw [this]; exact eB.symm_apply_apply u
            rw [hsym]
          rw [h2, Finset.sum_attach B (fun u : S => (A.filter fun x : S => G.Adj x.val u.val).card)]
        have hw_sum : ∑ r : Fin (d - m), w r = E := by
          have h1 : ∑ r : Fin (d - m), w r = ∑ u : B, w (emb u) := by
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
            · rw [Finset.sum_image (fun u1 _ u2 _ h => hemb_inj h)]
            · intro r _ hrnot
              have hge : ¬ r.val < B.card := by
                intro hlt
                apply hrnot
                refine Finset.mem_image.mpr ⟨eB.symm ⟨r.val, hlt⟩, Finset.mem_univ _, ?_⟩
                apply Fin.ext; simp [emb]
              simp [w, hge]
          rw [h1]
          have h2 : ∑ u : B, w (emb u) = ∑ u ∈ B.attach, (W.filter fun y : S => G.Adj u.val.val y.val).card := by
            apply Finset.sum_congr rfl
            intro u _
            have hlt : (emb u).val < B.card := (eB u).isLt
            simp only [w, hlt, ↓reduceDIte]
            have hsym : eB.symm ⟨(emb u).val, hlt⟩ = u := by
              have : (⟨(emb u).val, hlt⟩ : Fin B.card) = eB u := Fin.ext rfl
              rw [this]; exact eB.symm_apply_apply u
            rw [hsym]
          rw [h2, Finset.sum_attach B (fun u : S => (W.filter fun y : S => G.Adj u.val y.val).card)]
        -- Helper: exact transition invariants when adding u ∈ B to A
        have hB_trans : ∀ u ∈ B,
            let au := (A.filter fun x : S => G.Adj x.val u.val).card
            let du_u := ((B.erase u).filter fun y : S => G.Adj u.val y.val).card
            let wu := (W.filter fun y : S => G.Adj u.val y.val).card
            au + du_u + wu ≤ d - 1 ∧
            (insert u A ∩ Nj).card = m + 1 ∧
            (Nj \ insert u A) = B.erase u ∧
            (insert j (insert u A ∪ Nj))ᶜ = W ∧
            (∑ y ∈ B.erase u, ((insert u A).filter fun x : S => G.Adj x.val y.val).card) = R1 - au + du_u ∧
            (∑ v ∈ W, ((insert u A).filter fun x : S => G.Adj x.val v.val).card) = R0 + wu ∧
            (∑ y ∈ B.erase u, (W.filter fun v : S => G.Adj y.val v.val).card) = E - wu := by
          intro u huB
          have huNj := (Finset.mem_sdiff.mp huB).1
          have huA := (Finset.mem_sdiff.mp huB).2
          have huj : G.Adj u.val j.val := (Finset.mem_filter.mp huNj).2
          have hdeg_u := graph_deg_le G d hreg S u
          have hpart : (A.filter fun x : S => G.Adj x.val u.val).card +
              ((B.erase u).filter fun y : S => G.Adj u.val y.val).card +
              (W.filter fun y : S => G.Adj u.val y.val).card ≤ d - 1 := by
            let sA := A.filter fun y : S => G.Adj u.val y.val
            let sB := (B.erase u).filter fun y : S => G.Adj u.val y.val
            let sW := W.filter fun y : S => G.Adj u.val y.val
            have hsA_eq : (A.filter fun x : S => G.Adj x.val u.val).card = sA.card := by
              congr 1; ext y; simp [sA, G.adj_comm]
            have hd1 : Disjoint sA sB := by
              rw [Finset.disjoint_left]; intro y hyA hyB
              exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hyB).1).2).2 (Finset.mem_filter.mp hyA).1
            have hd2 : Disjoint (sA ∪ sB) sW := by
              rw [Finset.disjoint_left]; intro y hyAB hyW
              have hyW' : y ≠ j ∧ y ∉ A ∧ y ∉ Nj := by simpa [W, not_or] using (Finset.mem_filter.mp hyW).1
              rcases Finset.mem_union.mp hyAB with hyA | hyB
              · exact hyW'.2.1 (Finset.mem_filter.mp hyA).1
              · exact hyW'.2.2 (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hyB).1).2).1
            have hsub : sA ∪ sB ∪ sW ⊆ (Finset.univ.filter fun y : S => G.Adj u.val y.val).erase j := by
              intro y hy
              rw [Finset.mem_erase, Finset.mem_filter]
              rcases Finset.mem_union.mp hy with hyAB | hyW
              · rcases Finset.mem_union.mp hyAB with hyA | hyB
                · exact ⟨fun h => hjA (h ▸ (Finset.mem_filter.mp hyA).1), Finset.mem_univ _, (Finset.mem_filter.mp hyA).2⟩
                · exact ⟨fun h => hjNj (h ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hyB).1).2).1),
                    Finset.mem_univ _, (Finset.mem_filter.mp hyB).2⟩
              · have hyW' : y ≠ j ∧ y ∉ A ∧ y ∉ Nj := by simpa [W, not_or] using (Finset.mem_filter.mp hyW).1
                exact ⟨hyW'.1, Finset.mem_univ _, (Finset.mem_filter.mp hyW).2⟩
            have hjmem : j ∈ Finset.univ.filter fun y : S => G.Adj u.val y.val := by simp [huj]
            have hcard_er := Finset.card_erase_add_one hjmem
            have hcard_u : (sA ∪ sB ∪ sW).card = sA.card + sB.card + sW.card := by
              rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
            have hle := Finset.card_le_card hsub
            rw [hsA_eq]
            change sA.card + sB.card + sW.card ≤ d - 1
            omega
          have hm_ins : (insert u A ∩ Nj).card = m + 1 := by
            have heqI : insert u A ∩ Nj = insert u (A ∩ Nj) := by
              ext y; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
              · rintro ⟨rfl | hyA, hyNj⟩; exact Or.inl rfl; exact Or.inr ⟨hyA, hyNj⟩
              · rintro (rfl | ⟨hyA, hyNj⟩); exact ⟨Or.inl rfl, huNj⟩; exact ⟨Or.inr hyA, hyNj⟩
            rw [heqI, Finset.card_insert_of_notMem (fun h => huA (Finset.mem_inter.mp h).1)]
          have hB_ins : Nj \ insert u A = B.erase u := by
            ext y; simp only [B, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
          have hW_ins : (insert j (insert u A ∪ Nj))ᶜ = W := by
            ext y; simp only [W, Finset.mem_compl, Finset.mem_insert, Finset.mem_union]
            constructor <;> intro h <;> intro h' <;> apply h
            · rcases h' with rfl | hyA | hyNj
              · exact Or.inl rfl
              · exact Or.inr (Or.inl (Or.inr hyA))
              · exact Or.inr (Or.inr hyNj)
            · rcases h' with rfl | (rfl | hyA) | hyNj
              · exact Or.inl rfl
              · exact Or.inr (Or.inr huNj)
              · exact Or.inr (Or.inl hyA)
              · exact Or.inr (Or.inr hyNj)
          have hR1_ins : (∑ y ∈ B.erase u, ((insert u A).filter fun x : S => G.Adj x.val y.val).card) =
              R1 - (A.filter fun x : S => G.Adj x.val u.val).card +
              ((B.erase u).filter fun y : S => G.Adj u.val y.val).card := by
            have hstep : ∀ y ∈ B.erase u, ((insert u A).filter fun x : S => G.Adj x.val y.val).card =
                (A.filter fun x : S => G.Adj x.val y.val).card + (if G.Adj u.val y.val then 1 else 0) := by
              intro y _
              rw [Finset.filter_insert]
              split_ifs with h
              · rw [Finset.card_insert_of_notMem (fun hm => huA (Finset.mem_filter.mp hm).1)]
              · simp
            rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.card_filter]
            have hadd := Finset.add_sum_erase B (fun y => (A.filter fun x : S => G.Adj x.val y.val).card) huB
            dsimp only [R1]; omega
          have hR0_ins : (∑ v ∈ W, ((insert u A).filter fun x : S => G.Adj x.val v.val).card) =
              R0 + (W.filter fun y : S => G.Adj u.val y.val).card := by
            have hstep : ∀ v ∈ W, ((insert u A).filter fun x : S => G.Adj x.val v.val).card =
                (A.filter fun x : S => G.Adj x.val v.val).card + (if G.Adj u.val v.val then 1 else 0) := by
              intro v _
              rw [Finset.filter_insert]
              split_ifs with h
              · rw [Finset.card_insert_of_notMem (fun hm => huA (Finset.mem_filter.mp hm).1)]
              · simp
            rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.card_filter]
          have hE_ins : (∑ y ∈ B.erase u, (W.filter fun v : S => G.Adj y.val v.val).card) =
              E - (W.filter fun y : S => G.Adj u.val y.val).card := by
            have hadd := Finset.add_sum_erase B (fun y => (W.filter fun v : S => G.Adj y.val v.val).card) huB
            dsimp only [E]; omega
          exact ⟨hpart, hm_ins, hB_ins, hW_ins, hR1_ins, hR0_ins, hE_ins⟩
        have hdu_ok : ∀ r : Fin (d - m),
            a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧
            R1 - a r + du r + (E - w r) ≤ (d - 1) * (d - m - 1) := by
          intro r
          by_cases h : r.val < B.card
          · simp only [a, du, w, h, ↓reduceDIte]
            let uB := eB.symm ⟨r.val, h⟩
            obtain ⟨hpart, _, hB_ins, hW_ins, hR1_ins, _, hE_ins⟩ := hB_trans uB.val uB.2
            have hdu1 : ((B.erase uB.val).filter fun y : S => G.Adj uB.val.val y.val).card ≤ d - m - 1 := by
              have h1 := Finset.card_filter_le (B.erase uB.val) (fun y : S => G.Adj uB.val.val y.val)
              have h2 := Finset.card_erase_add_one uB.2
              omega
            have hR1E'_le : R1 - (A.filter fun x : S => G.Adj x.val uB.val.val).card +
                ((B.erase uB.val).filter fun y : S => G.Adj uB.val.val y.val).card +
                (E - (W.filter fun y : S => G.Adj uB.val.val y.val).card) ≤ (d - 1) * (d - m - 1) := by
              rw [← hR1_ins, ← hE_ins]
              have huNj := (Finset.mem_sdiff.mp uB.2).1
              have huj : uB.val ≠ j := fun h => hjNj (h ▸ huNj)
              have hj_ins : j ∉ insert uB.val A := by simp [huj.symm, hjA]
              have hbd := hR1E_bound (insert uB.val A) hj_ins
              dsimp only at hbd
              rw [hB_ins, hW_ins] at hbd
              calc (∑ y ∈ B.erase uB.val, ((insert uB.val A).filter fun x : S => G.Adj x.val y.val).card) +
                    (∑ y ∈ B.erase uB.val, (W.filter fun v : S => G.Adj y.val v.val).card)
                  ≤ (B.erase uB.val).card * (d - 1) := hbd
                _ ≤ (d - m - 1) * (d - 1) := by
                    have := Finset.card_erase_add_one uB.2
                    exact Nat.mul_le_mul_right _ (by omega)
                _ = (d - 1) * (d - m - 1) := mul_comm _ _
            exact ⟨hpart, hdu1, hR1E'_le⟩
          · simp only [a, du, w, h, ↓reduceDIte, Nat.zero_le, Nat.sub_zero, add_zero, true_and]
            have hB_lt : B.card ≤ d - m - 1 := by
              have : B.card < d - m := lt_of_le_of_lt (Nat.le_of_not_lt h) r.isLt
              omega
            calc R1 + E ≤ B.card * (d - 1) := hR1E_le_B
              _ ≤ (d - m - 1) * (d - 1) := Nat.mul_le_mul_right _ hB_lt
              _ = (d - 1) * (d - m - 1) := mul_comm _ _
        -- Helper: exact transition invariants when adding v ∈ W with bv ≥ 1 to A
        have hW_trans : ∀ v ∈ W, 1 ≤ (A.filter fun x : S => G.Adj x.val v.val).card →
            let cv := (B.filter fun y : S => G.Adj v.val y.val).card
            cv ≤ d - m ∧ cv ≤ d - 1 ∧ cv ≤ E ∧
            (insert v A ∩ Nj).card = m ∧
            Nj \ insert v A = B ∧
            (insert j (insert v A ∪ Nj))ᶜ = W.erase v ∧
            (∑ u ∈ B, ((insert v A).filter fun x : S => G.Adj x.val u.val).card) = R1 + cv ∧
            (∑ x ∈ W.erase v, ((insert v A).filter fun u : S => G.Adj u.val x.val).card) ≤ R0 + d - 2 - cv ∧
            (∑ u ∈ B, ((W.erase v).filter fun y : S => G.Adj u.val y.val).card) = E - cv := by
          intro v hvW hbv1
          have hvW' : v ≠ j ∧ v ∉ A ∧ v ∉ Nj := by simpa [W, not_or] using hvW
          have hdeg_v := graph_deg_le G d hreg S v
          have hpart : (A.filter fun x : S => G.Adj x.val v.val).card +
              (B.filter fun y : S => G.Adj v.val y.val).card +
              ((W.erase v).filter fun y : S => G.Adj v.val y.val).card ≤ d := by
            let sA := A.filter fun y : S => G.Adj v.val y.val
            let sB := B.filter fun y : S => G.Adj v.val y.val
            let sW := (W.erase v).filter fun y : S => G.Adj v.val y.val
            have hsA_eq : (A.filter fun x : S => G.Adj x.val v.val).card = sA.card := by
              congr 1; ext y; simp [sA, G.adj_comm]
            have hd1 : Disjoint sA sB := by
              rw [Finset.disjoint_left]; intro y hyA hyB
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyB).1).2 (Finset.mem_filter.mp hyA).1
            have hd2 : Disjoint (sA ∪ sB) sW := by
              rw [Finset.disjoint_left]; intro y hyAB hyW
              have hyW' : y ≠ j ∧ y ∉ A ∧ y ∉ Nj := by
                simpa [W, not_or] using (Finset.mem_erase.mp (Finset.mem_filter.mp hyW).1).2
              rcases Finset.mem_union.mp hyAB with hyA | hyB
              · exact hyW'.2.1 (Finset.mem_filter.mp hyA).1
              · exact hyW'.2.2 (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyB).1).1
            have hsub : sA ∪ sB ∪ sW ⊆ Finset.univ.filter fun y : S => G.Adj v.val y.val := by
              intro y hy; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              rcases Finset.mem_union.mp hy with hyAB | hyW
              · rcases Finset.mem_union.mp hyAB with hyA | hyB
                · exact (Finset.mem_filter.mp hyA).2
                · exact (Finset.mem_filter.mp hyB).2
              · exact (Finset.mem_filter.mp hyW).2
            have hcard_u : (sA ∪ sB ∪ sW).card = sA.card + sB.card + sW.card := by
              rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
            have hle := Finset.card_le_card hsub
            rw [hsA_eq]
            change sA.card + sB.card + sW.card ≤ d
            omega
          have hcv1 : (B.filter fun y : S => G.Adj v.val y.val).card ≤ d - m :=
            le_trans (Finset.card_filter_le _ _) hB_le
          have hcv2 : (B.filter fun y : S => G.Adj v.val y.val).card ≤ d - 1 := by omega
          have hm_ins : (insert v A ∩ Nj).card = m := by
            have heqI : insert v A ∩ Nj = A ∩ Nj := by
              ext y; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
              · rintro ⟨rfl | hyA, hyNj⟩; exact (hvW'.2.2 hyNj).elim; exact ⟨hyA, hyNj⟩
              · rintro ⟨hyA, hyNj⟩; exact ⟨Or.inr hyA, hyNj⟩
            rw [heqI]
          have hB_ins : Nj \ insert v A = B := by
            ext y; simp only [B, Finset.mem_sdiff, Finset.mem_insert, not_or]
            constructor
            · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => hvW'.2.2 (h ▸ h1), h2⟩
          have hW_ins : (insert j (insert v A ∪ Nj))ᶜ = W.erase v := by
            ext y; simp only [W, Finset.mem_compl, Finset.mem_insert, Finset.mem_union, Finset.mem_erase, not_or]; tauto
          have hR1_ins : (∑ u ∈ B, ((insert v A).filter fun x : S => G.Adj x.val u.val).card) =
              R1 + (B.filter fun y : S => G.Adj v.val y.val).card := by
            have hstep : ∀ u ∈ B, ((insert v A).filter fun x : S => G.Adj x.val u.val).card =
                (A.filter fun x : S => G.Adj x.val u.val).card + (if G.Adj v.val u.val then 1 else 0) := by
              intro u _
              rw [Finset.filter_insert]
              split_ifs with h
              · rw [Finset.card_insert_of_notMem (fun hm => hvW'.2.1 (Finset.mem_filter.mp hm).1)]
              · simp
            rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.card_filter]
          have hR0_ins : (∑ x ∈ W.erase v, ((insert v A).filter fun u : S => G.Adj u.val x.val).card) ≤
              R0 + d - 2 - (B.filter fun y : S => G.Adj v.val y.val).card := by
            have hstep : ∀ x ∈ W.erase v, ((insert v A).filter fun u : S => G.Adj u.val x.val).card =
                (A.filter fun u : S => G.Adj u.val x.val).card + (if G.Adj v.val x.val then 1 else 0) := by
              intro x _
              rw [Finset.filter_insert]
              split_ifs with h
              · rw [Finset.card_insert_of_notMem (fun hm => hvW'.2.1 (Finset.mem_filter.mp hm).1)]
              · simp
            rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.card_filter]
            have hadd := Finset.add_sum_erase W (fun x => (A.filter fun u : S => G.Adj u.val x.val).card) hvW
            dsimp only [R0]
            omega
          have hE_sum : (∑ u ∈ B, ((W.erase v).filter fun y : S => G.Adj u.val y.val).card) +
              (B.filter fun y : S => G.Adj v.val y.val).card = E := by
            have hstep : ∀ u ∈ B, ((W.erase v).filter fun y : S => G.Adj u.val y.val).card +
                (if G.Adj v.val u.val then 1 else 0) = (W.filter fun y : S => G.Adj u.val y.val).card := by
              intro u _
              have hfe : (W.erase v).filter (fun y : S => G.Adj u.val y.val) =
                  (W.filter fun y : S => G.Adj u.val y.val).erase v := by
                ext y; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
              rw [hfe]
              split_ifs with h
              · exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hvW, (G.adj_comm _ _).mp h⟩)
              · rw [add_zero, Finset.erase_eq_of_notMem]
                intro hm
                exact h ((G.adj_comm _ _).mp (Finset.mem_filter.mp hm).2)
            rw [Finset.card_filter, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl hstep
          have hcvE : (B.filter fun y : S => G.Adj v.val y.val).card ≤ E := by omega
          have hE_ins : (∑ u ∈ B, ((W.erase v).filter fun y : S => G.Adj u.val y.val).card) =
              E - (B.filter fun y : S => G.Adj v.val y.val).card := by omega
          exact ⟨hcv1, hcv2, hcvE, hm_ins, hB_ins, hW_ins, hR1_ins, hR0_ins, hE_ins⟩
        -- Express q A s via variation-of-constants integral
        let lam : ℝ := ((m + R1 + R0 : ℕ) : ℝ)
        have hq_int : q A s = Real.exp (-lam * s) +
            ∫ x in (0 : ℝ)..s, Real.exp (-lam * (s - x)) *
              ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) x := by
          have hr_cont : Continuous (fun x =>
              ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) x) := by
            apply continuous_finsetSum
            intro v hv
            have hvj : v ≠ j := fun h => (Finset.mem_compl.mp hv) (h ▸ Finset.mem_insert_self j A)
            exact continuous_const.mul (hqcont (insert v A) (by simp [hvj.symm, hjA]))
          exact ode_eq_integral (hq0 A hjA) (fun x => by have h := hqd A hjA x; rw [hexit] at h; exact h) hr_cont s
        -- Pointwise comparison of B-sum against IH
        have hB_pt : ∀ x, 0 ≤ x →
            ∑ r : Fin (d - m), (a r : ℝ) * Vbell (m + 1) (R1 - a r + du r) (R0 + w r) (E - w r) x ≤
            ∑ u ∈ B, ((A.filter fun y : S => G.Adj y.val u.val).card : ℝ) * q (insert u A) x := by
          intro x hx
          have h1 : ∑ r : Fin (d - m), (a r : ℝ) * Vbell (m + 1) (R1 - a r + du r) (R0 + w r) (E - w r) x =
              ∑ u : B, (a (emb u) : ℝ) *
                Vbell (m + 1) (R1 - a (emb u) + du (emb u)) (R0 + w (emb u)) (E - w (emb u)) x := by
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
            · rw [Finset.sum_image (fun u1 _ u2 _ h => hemb_inj h)]
            · intro r _ hrnot
              have hge : ¬ r.val < B.card := by
                intro hlt; apply hrnot
                refine Finset.mem_image.mpr ⟨eB.symm ⟨r.val, hlt⟩, Finset.mem_univ _, Fin.ext (by simp [emb])⟩
              simp [a, hge]
          rw [h1, ← Finset.sum_attach B (fun u : S => ((A.filter fun y : S => G.Adj y.val u.val).card : ℝ) * q (insert u A) x)]
          apply Finset.sum_le_sum
          intro u _
          have hlt : (emb u).val < B.card := (eB u).isLt
          have hsym : eB.symm ⟨(emb u).val, hlt⟩ = u := by
            have : (⟨(emb u).val, hlt⟩ : Fin B.card) = eB u := Fin.ext rfl
            rw [this]; exact eB.symm_apply_apply u
          have ha_eq : a (emb u) = (A.filter fun y : S => G.Adj y.val u.val.val).card := by
            simp only [a, hlt, ↓reduceDIte, hsym]
          have hdu_eq : du (emb u) = ((B.erase u.val).filter fun y : S => G.Adj u.val.val y.val).card := by
            simp only [du, hlt, ↓reduceDIte, hsym]
          have hw_eq : w (emb u) = (W.filter fun y : S => G.Adj u.val.val y.val).card := by
            simp only [w, hlt, ↓reduceDIte, hsym]
          obtain ⟨_, hm_ins, hB_ins, hW_ins, hR1_ins, hR0_ins, hE_ins⟩ := hB_trans u.val u.2
          have huNj := (Finset.mem_sdiff.mp u.2).1
          have huA := (Finset.mem_sdiff.mp u.2).2
          have huj : u.val ≠ j := fun h => hjNj (h ▸ huNj)
          have hih_u := ih (insert u.val A) (Finset.mem_insert_of_mem hiA) (by simp [huj.symm, hjA])
            (by rw [Finset.card_insert_of_notMem huA]; omega) x hx
          dsimp only at hih_u
          rw [hm_ins, hB_ins, hW_ins, hR1_ins, hR0_ins, hE_ins] at hih_u
          rw [ha_eq, hdu_eq, hw_eq]
          exact mul_le_mul_of_nonneg_left hih_u (Nat.cast_nonneg _)
        -- Integrability helpers on [0, s]
        have hB_cont : ContinuousOn (fun x => Real.exp (-lam * (s - x)) *
            ∑ r : Fin (d - m), (a r : ℝ) * Vbell (m + 1) (R1 - a r + du r) (R0 + w r) (E - w r) x) (Set.Ici 0) := by
          refine ContinuousOn.mul ((continuous_const.mul (continuous_const.sub continuous_id)).rexp.continuousOn) ?_
          refine continuousOn_finsetSum _ fun r _ => ContinuousOn.mul continuousOn_const ?_
          have hbd := (hdu_ok r).2.2
          exact hVcont (m + 1) (by omega) (by omega) _ _ (by rwa [show d - (m + 1) = d - m - 1 by omega]) _
        have hq_rhs_int : IntervalIntegrable (fun x => Real.exp (-lam * (s - x)) *
            ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) x)
            MeasureTheory.volume 0 s := by
          refine Continuous.intervalIntegrable ?_ 0 s
          refine ((continuous_const.mul (continuous_const.sub continuous_id)).rexp).mul ?_
          refine continuous_finsetSum _ fun v hv => continuous_const.mul ?_
          have hvj : v ≠ j := fun h => (Finset.mem_compl.mp hv) (h ▸ Finset.mem_insert_self j A)
          exact hqcont (insert v A) (by simp [hvj.symm, hjA])
        by_cases hR0_zero : R0 = 0
        · -- R0 = 0: instantiate H2 with c = 0
          have hbell := hVbell m hm1 hmlt R1 E hR1E_le R0 a du w ha_sum hw_sum hdu_ok 0
            ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ s hs
          dsimp only at hbell
          refine le_trans hbell ?_
          rw [hq_int]
          refine add_le_add le_rfl ?_
          have hintL : IntervalIntegrable (fun x => Real.exp (-lam * (s - x)) *
              ((∑ r : Fin (d - m), (a r : ℝ) * Vbell (m + 1) (R1 - a r + du r) (R0 + w r) (E - w r) x) +
                (R0 : ℝ) * Vbell m (R1 + 0) (R0 + d - 2 - 0) (E - 0) x)) MeasureTheory.volume 0 s := by
            have hEq : (fun x => Real.exp (-lam * (s - x)) *
                ((∑ r : Fin (d - m), (a r : ℝ) * Vbell (m + 1) (R1 - a r + du r) (R0 + w r) (E - w r) x) +
                  (R0 : ℝ) * Vbell m (R1 + 0) (R0 + d - 2 - 0) (E - 0) x)) =
                (fun x => Real.exp (-lam * (s - x)) *
                  ∑ r : Fin (d - m), (a r : ℝ) * Vbell (m + 1) (R1 - a r + du r) (R0 + w r) (E - w r) x) := by
              funext x; simp [hR0_zero]
            rw [hEq]
            exact (hB_cont.mono (fun x hx => hx.1)).intervalIntegrable_of_Icc hs
          refine intervalIntegral.integral_mono_on hs hintL hq_rhs_int fun x hx => ?_
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
          rw [hR0_zero, Nat.cast_zero, zero_mul, add_zero, ← hBW_union, Finset.sum_union hBW_disj]
          have hW0 : ∑ v ∈ W, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) x = 0 := by
            apply Finset.sum_eq_zero
            intro v hvW
            have hzv : (A.filter fun u : S => G.Adj u.val v.val).card = 0 := by
              have hle := Finset.single_le_sum (f := fun z => (A.filter fun u : S => G.Adj u.val z.val).card)
                (fun _ _ => Nat.zero_le _) hvW
              change (A.filter fun u : S => G.Adj u.val v.val).card ≤ R0 at hle
              omega
            simp [hzv]
          rw [hW0, add_zero]
          simpa only [hR0_zero] using hB_pt x hx.1
        · -- R0 > 0: take convex combination with weights bv / R0 over Wp = {v ∈ W | bv ≥ 1}
          have hR0_pos : (0 : ℝ) < (R0 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR0_zero)
          let Wp := W.filter fun v => 1 ≤ (A.filter fun x : S => G.Adj x.val v.val).card
          have hWp_sum : ∑ v ∈ Wp, ((A.filter fun x : S => G.Adj x.val v.val).card : ℝ) = (R0 : ℝ) := by
            have hnat : ∑ v ∈ Wp, (A.filter fun x : S => G.Adj x.val v.val).card = R0 := by
              dsimp only [Wp, R0]
              rw [← Finset.sum_subset (Finset.filter_subset (fun v => 1 ≤ (A.filter fun x : S => G.Adj x.val v.val).card) W)]
              intro v hvW hnot
              have : ¬ 1 ≤ (A.filter fun x : S => G.Adj x.val v.val).card := fun h => hnot (Finset.mem_filter.mpr ⟨hvW, h⟩)
              omega
            exact_mod_cast hnat
          have hweight_sum : ∑ v ∈ Wp, ((A.filter fun x : S => G.Adj x.val v.val).card : ℝ) / (R0 : ℝ) = 1 := by
            rw [← Finset.sum_div, hWp_sum, div_self (ne_of_gt hR0_pos)]
          -- For each v ∈ Wp, instantiate H2 with c = cv and multiply by bv / R0
          let Fv : S → ℝ → ℝ := fun v x =>
            let cv := (B.filter fun y : S => G.Adj v.val y.val).card
            Real.exp (-lam * (s - x)) *
              ((∑ r : Fin (d - m), (a r : ℝ) * Vbell (m + 1) (R1 - a r + du r) (R0 + w r) (E - w r) x) +
                (R0 : ℝ) * Vbell m (R1 + cv) (R0 + d - 2 - cv) (E - cv) x)
          have hFv_int : ∀ v ∈ Wp, IntervalIntegrable (Fv v) MeasureTheory.volume 0 s := by
            intro v hv
            have hvW := (Finset.mem_filter.mp hv).1
            have hbv1 := (Finset.mem_filter.mp hv).2
            obtain ⟨_, _, hcvE, _, _, _, _, _, _⟩ := hW_trans v hvW hbv1
            have hW_cont : ContinuousOn (fun x => Real.exp (-lam * (s - x)) *
                ((R0 : ℝ) * Vbell m (R1 + (B.filter fun y : S => G.Adj v.val y.val).card)
                  (R0 + d - 2 - (B.filter fun y : S => G.Adj v.val y.val).card)
                  (E - (B.filter fun y : S => G.Adj v.val y.val).card) x)) (Set.Ici 0) :=
              ContinuousOn.mul ((continuous_const.mul (continuous_const.sub continuous_id)).rexp.continuousOn)
                (ContinuousOn.mul continuousOn_const (hVcont m hm1 (le_of_lt hmlt) _ _ (by omega) _))
            have hsum_cont : ContinuousOn (Fv v) (Set.Ici 0) := by
              have hEq : Fv v = fun x =>
                  Real.exp (-lam * (s - x)) *
                    (∑ r : Fin (d - m), (a r : ℝ) * Vbell (m + 1) (R1 - a r + du r) (R0 + w r) (E - w r) x) +
                  Real.exp (-lam * (s - x)) *
                    ((R0 : ℝ) * Vbell m (R1 + (B.filter fun y : S => G.Adj v.val y.val).card)
                      (R0 + d - 2 - (B.filter fun y : S => G.Adj v.val y.val).card)
                      (E - (B.filter fun y : S => G.Adj v.val y.val).card) x) := by
                funext x; dsimp only [Fv]; ring
              rw [hEq]
              exact hB_cont.add hW_cont
            exact (hsum_cont.mono (fun x hx => hx.1)).intervalIntegrable_of_Icc hs
          have hconv : Vbell m R1 R0 E s ≤ Real.exp (-lam * s) +
              ∫ x in (0 : ℝ)..s, ∑ v ∈ Wp,
                (((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) / (R0 : ℝ)) * Fv v x := by
            have hterm : ∀ v ∈ Wp,
                (((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) / (R0 : ℝ)) * Vbell m R1 R0 E s ≤
                (((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) / (R0 : ℝ)) * Real.exp (-lam * s) +
                ∫ x in (0 : ℝ)..s, (((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) / (R0 : ℝ)) * Fv v x := by
              intro v hv
              have hvW := (Finset.mem_filter.mp hv).1
              have hbv1 := (Finset.mem_filter.mp hv).2
              obtain ⟨hcv1, hcv2, hcvE, _, _, _, _, _, _⟩ := hW_trans v hvW hbv1
              have hbell := hVbell m hm1 hmlt R1 E hR1E_le R0 a du w ha_sum hw_sum hdu_ok
                (B.filter fun y : S => G.Adj v.val y.val).card ⟨hcv1, hcv2, hcvE⟩ s hs
              have hwnn : 0 ≤ ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) / (R0 : ℝ) :=
                div_nonneg (Nat.cast_nonneg _) (le_of_lt hR0_pos)
              have hmul := mul_le_mul_of_nonneg_left hbell hwnn
              rw [mul_add, ← intervalIntegral.integral_const_mul] at hmul
              exact hmul
            have hsum := Finset.sum_le_sum hterm
            rw [← Finset.sum_mul, hweight_sum, one_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
              hweight_sum, one_mul] at hsum
            have hint_sum : ∑ v ∈ Wp, ∫ x in (0 : ℝ)..s,
                (((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) / (R0 : ℝ)) * Fv v x =
                ∫ x in (0 : ℝ)..s, ∑ v ∈ Wp,
                  (((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) / (R0 : ℝ)) * Fv v x := by
              rw [intervalIntegral.integral_finsetSum]
              intro v hv
              exact (hFv_int v hv).const_mul _
            rwa [hint_sum] at hsum
          refine le_trans hconv ?_
          rw [hq_int]
          refine add_le_add le_rfl ?_
          have hintL : IntervalIntegrable (fun x => ∑ v ∈ Wp,
              (((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) / (R0 : ℝ)) * Fv v x)
              MeasureTheory.volume 0 s := by
            have h1 := IntervalIntegrable.sum Wp fun v hv => (hFv_int v hv).const_mul
              (((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) / (R0 : ℝ))
            have hfn : (∑ v ∈ Wp, fun x => (((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) / (R0 : ℝ)) * Fv v x) =
                (fun x => ∑ v ∈ Wp, (((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) / (R0 : ℝ)) * Fv v x) := by
              funext x; simp only [Finset.sum_apply]
            exact hfn ▸ h1
          refine intervalIntegral.integral_mono_on hs hintL hq_rhs_int fun x hx => ?_
          have hsimpL : ∑ v ∈ Wp, (((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) / (R0 : ℝ)) * Fv v x =
              Real.exp (-lam * (s - x)) *
                ((∑ r : Fin (d - m), (a r : ℝ) * Vbell (m + 1) (R1 - a r + du r) (R0 + w r) (E - w r) x) +
                  ∑ v ∈ Wp, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) *
                    Vbell m (R1 + (B.filter fun y : S => G.Adj v.val y.val).card)
                      (R0 + d - 2 - (B.filter fun y : S => G.Adj v.val y.val).card)
                      (E - (B.filter fun y : S => G.Adj v.val y.val).card) x) := by
            have h1 : ∀ v ∈ Wp, (((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) / (R0 : ℝ)) * Fv v x =
                (((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) / (R0 : ℝ)) *
                  (Real.exp (-lam * (s - x)) *
                    ∑ r : Fin (d - m), (a r : ℝ) * Vbell (m + 1) (R1 - a r + du r) (R0 + w r) (E - w r) x) +
                Real.exp (-lam * (s - x)) *
                  (((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) *
                    Vbell m (R1 + (B.filter fun y : S => G.Adj v.val y.val).card)
                      (R0 + d - 2 - (B.filter fun y : S => G.Adj v.val y.val).card)
                      (E - (B.filter fun y : S => G.Adj v.val y.val).card) x) := by
              intro v _
              dsimp only [Fv]
              have hmul : (((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) / (R0 : ℝ)) * (R0 : ℝ) =
                  ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) :=
                div_mul_cancel₀ _ (ne_of_gt hR0_pos)
              set cB : ℝ := ∑ r : Fin (d - m), (a r : ℝ) * Vbell (m + 1) (R1 - a r + du r) (R0 + w r) (E - w r) x
              set cW : ℝ := Vbell m (R1 + (B.filter fun y : S => G.Adj v.val y.val).card)
                (R0 + d - 2 - (B.filter fun y : S => G.Adj v.val y.val).card)
                (E - (B.filter fun y : S => G.Adj v.val y.val).card) x
              set bw : ℝ := ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ)
              set eL : ℝ := Real.exp (-lam * (s - x))
              calc
                (bw / (R0 : ℝ)) * (eL * (cB + (R0 : ℝ) * cW))
                    = (bw / (R0 : ℝ)) * (eL * cB) + eL * (((bw / (R0 : ℝ)) * (R0 : ℝ)) * cW) := by ring
                _ = (bw / (R0 : ℝ)) * (eL * cB) + eL * (bw * cW) := by rw [hmul]
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, hweight_sum, one_mul,
              ← Finset.mul_sum, ← mul_add]
          rw [hsimpL]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
          rw [← hBW_union, Finset.sum_union hBW_disj]
          refine add_le_add (hB_pt x hx.1) ?_
          have hW_eq : ∑ v ∈ W, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) x =
              ∑ v ∈ Wp, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) x := by
            symm
            rw [← Finset.sum_subset (Finset.filter_subset (fun v => 1 ≤ (A.filter fun x : S => G.Adj x.val v.val).card) W)]
            intro v hvW hnot
            have : (A.filter fun u : S => G.Adj u.val v.val).card = 0 := by
              have h : ¬ 1 ≤ (A.filter fun u : S => G.Adj u.val v.val).card := fun h => hnot (Finset.mem_filter.mpr ⟨hvW, h⟩)
              omega
            simp [this]
          rw [hW_eq]
          refine Finset.sum_le_sum fun v hv => ?_
          have hvW := (Finset.mem_filter.mp hv).1
          have hbv1 := (Finset.mem_filter.mp hv).2
          have hvW' : v ≠ j ∧ v ∉ A ∧ v ∉ Nj := by simpa [W, not_or] using hvW
          obtain ⟨_, _, hcvE, hm_ins, hB_ins, hW_ins, hR1_ins, hR0_ins, hE_ins⟩ := hW_trans v hvW hbv1
          have hih_v := ih (insert v A) (Finset.mem_insert_of_mem hiA) (by simp [hvW'.1.symm, hjA])
            (by rw [Finset.card_insert_of_notMem hvW'.2.1]; omega) x hx.1
          dsimp only at hih_v
          rw [hm_ins, hB_ins, hW_ins, hR1_ins, hE_ins] at hih_v
          have hmono := hVr0_le m hm1 (le_of_lt hmlt)
            (R1 + (B.filter fun y : S => G.Adj v.val y.val).card)
            (E - (B.filter fun y : S => G.Adj v.val y.val).card) (by omega) _ _ hR0_ins x hx.1
          exact mul_le_mul_of_nonneg_left (le_trans hmono hih_v) (Nat.cast_nonneg _)
  -- Instantiate hmain at A = {i}
  have hne : i ≠ j := fun h => G.ne_of_adj hij (congrArg Subtype.val h)
  have hj_i : j ∉ ({i} : Finset S) := by simp [hne.symm]
  have hres := hmain (Fintype.card S - 1) {i} (Finset.mem_singleton_self i) hj_i (by simp) t ht
  dsimp only at hres
  have hm_i : (({i} : Finset S) ∩ Nj).card = 1 := by
    have : ({i} : Finset S) ∩ Nj = {i} := by ext u; simp [hiNj]
    rw [this, Finset.card_singleton]
  -- Since ∀ v, G.Adj i.val v → v ∈ S, deg_{G[S]}(i) = d, so R1({i}) + R0({i}) = d - 1
  have hdeg_i : (Finset.univ.filter fun v : S => G.Adj i.val v.val).card = d := by
    have hbij : (Finset.univ.filter fun v : S => G.Adj i.val v.val).card = (G.neighborFinset i.val).card := by
      refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
      · intro v hv; exact (G.mem_neighborFinset i.val v.val).mpr (Finset.mem_filter.mp hv).2
      · intro v1 _ v2 _ h; exact Subtype.ext h
      · intro v hv
        have hadj := (G.mem_neighborFinset i.val v).mp hv
        exact ⟨⟨v, hS v hadj⟩, by simp [hadj], rfl⟩
    rw [hbij, G.card_neighborFinset_eq_degree, hreg i.val]
  let Bi := Nj \ {i}
  let Wi := (insert j ({i} ∪ Nj))ᶜ
  have hBW_disj : Disjoint Bi Wi := by
    rw [Finset.disjoint_left]; intro v hvB hvW
    exact (Finset.mem_compl.mp hvW) (Finset.mem_insert_of_mem (Finset.mem_union_right {i} (Finset.mem_sdiff.mp hvB).1))
  have hBW_union : Bi ∪ Wi = (insert j ({i} : Finset S))ᶜ := by
    ext v; simp only [Bi, Wi, Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_insert, not_or]
    constructor
    · rintro (⟨hvNj, hvA⟩ | ⟨hvj, hvA, _⟩); exact ⟨fun h => hjNj (h ▸ hvNj), hvA⟩; exact ⟨hvj, hvA⟩
    · rintro ⟨hvj, hvA⟩; by_cases hvNj : v ∈ Nj; exact Or.inl ⟨hvNj, hvA⟩; exact Or.inr ⟨hvj, hvA, hvNj⟩
  have hR10_sum : (∑ u ∈ Bi, (({i} : Finset S).filter fun x : S => G.Adj x.val u.val).card) +
      (∑ v ∈ Wi, (({i} : Finset S).filter fun x : S => G.Adj x.val v.val).card) = d - 1 := by
    rw [← Finset.sum_union hBW_disj, hBW_union]
    have h1 : ∀ v : S, (({i} : Finset S).filter fun x : S => G.Adj x.val v.val).card =
        if G.Adj i.val v.val then 1 else 0 := by
      intro v
      by_cases h : G.Adj i.val v.val
      · have : ({i} : Finset S).filter (fun x : S => G.Adj x.val v.val) = {i} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
          rintro rfl; exact h
        rw [this, Finset.card_singleton, if_pos h]
      · have : ({i} : Finset S).filter (fun x : S => G.Adj x.val v.val) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; exact h
        rw [this, Finset.card_empty, if_neg h]
    rw [Finset.sum_congr rfl (fun v _ => h1 v), ← Finset.card_filter]
    have hfilt : (insert j ({i} : Finset S))ᶜ.filter (fun v : S => G.Adj i.val v.val) =
        (Finset.univ.filter fun v : S => G.Adj i.val v.val).erase j := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_erase, Finset.mem_univ, true_and, not_or]
      constructor
      · rintro ⟨⟨hvj, _⟩, hadj⟩; exact ⟨hvj, hadj⟩
      · rintro ⟨hvj, hadj⟩; exact ⟨⟨hvj, fun h => G.loopless.irrefl i.val (h ▸ hadj)⟩, hadj⟩
    rw [hfilt]
    have hjmem : j ∈ Finset.univ.filter fun v : S => G.Adj i.val v.val := by simp [hij]
    have := Finset.card_erase_add_one hjmem
    omega
  let R1i := ∑ u ∈ Bi, (({i} : Finset S).filter fun x : S => G.Adj x.val u.val).card
  let R0i := ∑ v ∈ Wi, (({i} : Finset S).filter fun x : S => G.Adj x.val v.val).card
  let Ei := ∑ u ∈ Bi, (Wi.filter fun y : S => G.Adj u.val y.val).card
  have hBi_le : Bi.card ≤ d - 1 := by
    have : Bi = Nj.erase i := by ext v; simp [Bi, Finset.mem_erase, and_comm]
    rw [this]
    have := Finset.card_erase_add_one hiNj
    omega
  have hR1i_le : R1i ≤ d - 1 := by omega
  have hR0i_eq : R0i = d - 1 - R1i := by omega
  have hR1iEi_le : R1i + Ei ≤ (d - 1) * (d - 1) :=
    le_trans (hR1E_bound {i} hj_i) (Nat.mul_le_mul_right (d - 1) hBi_le)
  have hstart := hVstart R1i Ei hR1i_le hR1iEi_le t ht
  rw [hm_i] at hres
  have hres' : Vbell 1 R1i R0i Ei t ≤ q {i} t := hres
  rw [hR0i_eq] at hres'
  exact le_trans hstart hres'

/-! ### Section 7: Final Assembly of `theorem main` -/

theorem main : H1 → H2 → type_of% @OMA.S_mo_264127.main := by
  intro hH1 hH2 V G _ d hreg S i j hij hS t ht
  unfold OMA.S_mo_264127.comparison
  dsimp only
  let R : S → S → Prop := fun x y => G.Adj x.val y.val
  obtain ⟨f, _, hf0, hfd, hfm⟩ := exists_ode_f d
  obtain ⟨q, hq_prob, hq0, hqd_raw⟩ := exists_q R j
  have hqd : ∀ A : Finset S, j ∉ A → ∀ x, HasDerivAt (q A)
      (-(∑ v ∈ Aᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ)) * q A x +
        ∑ v ∈ (insert j A)ᶜ, ((A.filter fun u : S => G.Adj u.val v.val).card : ℝ) * q (insert v A) x) x := by
    intro A hjA x
    convert hqd_raw A hjA x using 1
    congr!
  have hK : 1 - OMA.S_mo_264127.prob (OMA.S_mo_264127.clique R i) i j t = f 1 t :=
    q_clique_eq_f G d hreg S i j hij hS f hf0 hfd hfm t
  have hG : OMA.S_mo_264127.prob R i j t = 1 - q {i} t := hq_prob i t
  suffices hq_ge : f 1 t ≤ q {i} t by linarith
  have hd1 : 1 ≤ d := by
    have h1 : j.val ∈ G.neighborFinset i.val := (G.mem_neighborFinset i.val j.val).mpr hij
    have h2 : 0 < (G.neighborFinset i.val).card := Finset.card_pos.mpr ⟨j.val, h1⟩
    rw [G.card_neighborFinset_eq_degree, hreg i.val] at h2
    omega
  by_cases hd4 : d ≤ 4
  · exact case_d_le_4 G d hd1 hd4 hreg S i j hij hS f hf0 hfd hfm q hq0 hqd t ht
  · by_cases hd5 : d = 5
    · subst hd5
      exact case_d5 G hreg S i j hij f hf0 hfd hfm q hq0 hqd t ht
    · by_cases hd67 : d = 6 ∨ d = 7
      · exact case_d67 G d hd67 hH1 hreg S i j hij f hf0 hfd hfm q hq0 hqd t ht
      · exact case_d_ge_8 G d (by omega) hH2 hreg S i j hij hS f hf0 hfd hfm q hq0 hqd t ht

end OMA.R_mo_264127_R1
