import OMAReductions.R_mo_264127_R1
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OMA.R_mo_264127_R1_H2_R1

def H1 : Prop :=
  ∀ (d m r1 r0 e : ℕ), 8 ≤ d → 1 ≤ m → m + 3 ≤ d → r1 ≤ d - m → 1 ≤ r0 → 1 ≤ e →
    r1 + e ≤ (d - 1) * (d - m) → m + 2 * (d - m) - 2 < 3 * r1 + min r0 e →
    let b : ℝ := ↑(d - m)
    let b1 : ℝ := ↑(d - m - 1)
    let b2 : ℝ := ↑(d - m - 2)
    let θ0 : ℝ := (((r1 : ℝ) + ↑(min r0 e)) / b - m) / b1
    let θW : ℝ := min 1 (θ0 + ↑(d - 2) / (b * b1))
    let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ) + θ * ((d : ℝ) - 1 - k)
    let μR : ℕ → ℝ → ℝ := fun k θ => ↑(d - k) * xV k θ
    let rR : ℕ → ℝ → ℝ := fun k θ => ↑(d - k) * (xV k θ - 1) - ↑(d - 2)
    let qR : ℕ → ℝ → ℝ := fun k θ => ↑(d - k - 1) * xV k θ
    let B1 : ℝ := ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))
    let gam : ℝ := ((r1 : ℝ) / b) * (2 / (b1 * b2)) * xV (m + 1) θ0 * B1
    let cF : ℕ → ℝ := fun k =>
      let s := ↑(d - k - 1) / b1
      gam + (9 / 10 - gam) * (1 - 3 / 10 * s - 7 / 10 * s ^ 3)
    (4 ≤ d - m → xV (m + 1) θ0 < (d : ℝ) / 4 + 1 → gam ≤ 2 * (1 + (r1 : ℝ) / b) / d) ∧
    (∀ k, m ≤ k → k ≤ d - 3 → gam ≤ 2 * (1 + (r1 : ℝ) / b) / d →
      μR (k + 1) θ0 < μR (k + 2) θ0 → 0 < μR (k + 1) θ0 * cF (k + 1) - cF k * μR (k + 2) θ0) ∧
    (∀ j, m ≤ j → j + 4 ≤ d → rR (j + 2) θ0 < rR j θW →
      1 - 3 / b ^ 2 ≤ (qR j θW / rR j θW) / (qR (j + 2) θ0 / rR (j + 2) θ0))

def H2 : Prop :=
  ∀ (d m r1 r0 e k : ℕ), 8 ≤ d → 1 ≤ m → m + 3 ≤ d → r1 ≤ d - m → 1 ≤ r0 → 1 ≤ e →
    r1 + e ≤ (d - 1) * (d - m) → m + 2 * (d - m) - 2 < 3 * r1 + min r0 e →
    m ≤ k → k ≤ d - 3 →
    let b : ℝ := ↑(d - m)
    let b1 : ℝ := ↑(d - m - 1)
    let b2 : ℝ := ↑(d - m - 2)
    let θ0 : ℝ := (((r1 : ℝ) + ↑(min r0 e)) / b - m) / b1
    let θW : ℝ := min 1 (θ0 + ↑(d - 2) / (b * b1))
    let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ) + θ * ((d : ℝ) - 1 - k)
    let μR : ℕ → ℝ → ℝ := fun k θ => ↑(d - k) * xV k θ
    let B1 : ℝ := ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))
    let gam : ℝ := ((r1 : ℝ) / b) * (2 / (b1 * b2)) * xV (m + 1) θ0 * B1
    let cF : ℕ → ℝ := fun j =>
      let s := ↑(d - j - 1) / b1
      gam + (9 / 10 - gam) * (1 - 3 / 10 * s - 7 / 10 * s ^ 3)
    let M : ℝ := μR (k + 1) θ0 * cF (k + 1) - cF k * μR (k + 2) θ0
    let η : ℝ := μR k θW - μR (k + 1) θ0
    let αLB : ℝ := 1 - 3 * ↑(d - k - 3) / b ^ 2
    let xkW : ℝ := xV k θW
    let xk1W : ℝ := xV (k + 1) θW
    let xk2 : ℝ := xV (k + 2) θ0
    let lam : ℝ := min ((η / xkW) * αLB) (M / xk2)
    let Zub : ℝ := if η ≤ xkW then 1 else (xkW / (xkW - 1)) * (xk1W / (xk1W - 1))
    gam ≤ 2 * (1 + (r1 : ℝ) / b) / d → 0 < M → 0 < η →
    ¬ (η ≤ xkW ∧ ((η / xkW) * αLB ≤ M / xk2 ∨ cF k ≤ 1 - η / xkW)) →
    0 ≤ (1 - η / xkW) * Zub + lam - cF k

def H3 : Prop :=
  ∀ d m r1 r0 e : ℕ, 8 ≤ d → 1 ≤ m → m + 3 ≤ d → d - m < r1 → 1 ≤ r0 → 1 ≤ e →
  r1 + e ≤ (d - 1) * (d - m) →
  let srH : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
    if a1 ≤ d - k then min (a0 : ℝ) ae else
      let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2) * ↑(d - k))
      let A := 5 * (a0 : ℝ) / (5 + ys); let β := 16 * ys / (16 * ys + 1)
      let R := if A + ae = 0 then 0 else A * ae * (A ^ 2 + 3 * A * ae + (ae : ℝ) ^ 2) / (A + ae) ^ 3
      (1 - β) * min A ae + β * R
  let th : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
    if k ≤ d - 2 then (((a1 : ℝ) + srH k a1 a0 ae) / ↑(d - k) - k) / ↑(d - 1 - k) else 0
  let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ) + θ * ((d : ℝ) - 1 - k)
  let y : ℝ := ((r1 : ℝ) - ↑(d - m)) / (↑(d - 2) * ↑(d - m))
  (5 + y) * e ≤ 5 * r0 →
  ∃ α : ℝ, 0 ≤ α ∧
    (∀ (a du w : Fin (d - m) → ℕ), (∑ r, a r = r1) → (∑ r, w r = e) →
      (∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1)) →
      -α ≤ ∑ r, (a r : ℝ) * (th m r1 r0 e - th (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r))) ∧
    (∀ c, c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e →
      let θ0 := th m r1 r0 e; let θW := th m (r1 + c) (r0 + d - 2 - c) (e - c)
      let H0 := srH m r1 r0 e; let μ0 := ↑(d - m) * xV m θ0; let μW := ↑(d - m) * xV m θW
      let x1 := xV (m + 1) θ0; let C1 := (↑(d - (m + 1)) : ℝ) * ↑(d - 1 - (m + 1))
      let B1 := ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))
      let P1 := ∏ j ∈ Finset.Ico (m + 1) (d - 1), xV j (max θ0 θW) * (xV j θ0 - 1) / (xV j θ0 * (xV j (max θ0 θW) - 1))
      let Q0 := H0 * ↑(d - m) - (r0 - H0) * max 0 (μW - μ0) / (xV m θ0 - 1) - r0 * max μ0 μW * (1 - P1)
      let Mlin := max 0 (max μ0 μW - ↑(d - (m + 1)) * x1 - 1) * B1 + C1 / x1
      let Mc := ↑(d - m - 3) * ↑(d - 1) * xV (m + 2) θ0 / (↑(d - 2) * (x1 + ↑(d - 1))) * (C1 / x1)
      α * (Mlin + (1 - 1 / x1) * Mc) ≤ Q0 ∧ α * (Mlin + Mc) ≤ H0 + Q0)

def H4 : Prop :=
  ∀ d m r1 r0 e : ℕ, 8 ≤ d → 1 ≤ m → m + 3 ≤ d → d - m < r1 → 1 ≤ r0 → 1 ≤ e →
  r1 + e ≤ (d - 1) * (d - m) →
  let srH : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
    if a1 ≤ d - k then min (a0 : ℝ) ae else
      let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2) * ↑(d - k))
      let A := 5 * (a0 : ℝ) / (5 + ys); let β := 16 * ys / (16 * ys + 1)
      let R := if A + ae = 0 then 0 else A * ae * (A ^ 2 + 3 * A * ae + (ae : ℝ) ^ 2) / (A + ae) ^ 3
      (1 - β) * min A ae + β * R
  let th : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
    if k ≤ d - 2 then (((a1 : ℝ) + srH k a1 a0 ae) / ↑(d - k) - k) / ↑(d - 1 - k) else 0
  let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ) + θ * ((d : ℝ) - 1 - k)
  let y : ℝ := ((r1 : ℝ) - ↑(d - m)) / (↑(d - 2) * ↑(d - m))
  5 * r0 ≤ (5 + y) * e →
  ∃ α : ℝ, 0 ≤ α ∧
    (∀ (a du w : Fin (d - m) → ℕ), (∑ r, a r = r1) → (∑ r, w r = e) →
      (∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1)) →
      -α ≤ ∑ r, (a r : ℝ) * (th m r1 r0 e - th (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r))) ∧
    (∀ c, c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e →
      let θ0 := th m r1 r0 e; let θW := th m (r1 + c) (r0 + d - 2 - c) (e - c)
      let H0 := srH m r1 r0 e; let μ0 := ↑(d - m) * xV m θ0; let μW := ↑(d - m) * xV m θW
      let x1 := xV (m + 1) θ0; let C1 := (↑(d - (m + 1)) : ℝ) * ↑(d - 1 - (m + 1))
      let B1 := ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))
      let P1 := ∏ j ∈ Finset.Ico (m + 1) (d - 1), xV j (max θ0 θW) * (xV j θ0 - 1) / (xV j θ0 * (xV j (max θ0 θW) - 1))
      let Q0 := H0 * ↑(d - m) - (r0 - H0) * max 0 (μW - μ0) / (xV m θ0 - 1) - r0 * max μ0 μW * (1 - P1)
      let Mlin := max 0 (max μ0 μW - ↑(d - (m + 1)) * x1 - 1) * B1 + C1 / x1
      let Mc := ↑(d - (m + 1)) * xV (m + 2) θ0 *
        ∑ j ∈ Finset.Ico (m + 2) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))
      α * (Mlin + (1 - 1 / x1) * Mc) ≤ Q0 ∧ α * (Mlin + Mc) ≤ H0 + Q0)

open intervalIntegral
lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s => Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  have h1 : HasDerivAt (fun s => c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  simpa [mul_comm] using h1.exp
lemma ode_nonneg_of_deriv {g g' : ℝ → ℝ} {lam : ℝ}
    (h0 : 0 ≤ g 0)
    (hd : ∀ s, 0 ≤ s → HasDerivAt g (g' s) s)
    (hle : ∀ s, 0 ≤ s → 0 ≤ g' s + lam * g s)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ g t := by
  let h : ℝ → ℝ := fun s => Real.exp (lam * s) * g s
  have hderiv : ∀ s, 0 ≤ s → HasDerivAt h (Real.exp (lam * s) * (g' s + lam * g s)) s := by
    intro s hs
    have hmul := (hasDerivAt_exp_mul lam s).mul (hd s hs)
    have heq : lam * Real.exp (lam * s) * g s + Real.exp (lam * s) * g' s =
        Real.exp (lam * s) * (g' s + lam * g s) := by ring
    exact heq ▸ hmul
  have hmono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
      exact (hderiv s hs0).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
      rw [(hderiv s hs0).deriv]
      exact mul_nonneg (Real.exp_nonneg _) (hle s hs0)
  have hge : h 0 ≤ h t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have h0' : 0 ≤ h 0 := by simp only [h, mul_zero, Real.exp_zero, one_mul]; exact h0
  exact nonneg_of_mul_nonneg_right (le_trans h0' hge) (Real.exp_pos _)
lemma ode_nonneg_of_deriv_var {g g' p : ℝ → ℝ}
    (h0 : 0 ≤ g 0)
    (hp : Continuous p)
    (hd : ∀ s, 0 ≤ s → HasDerivAt g (g' s) s)
    (hle : ∀ s, 0 ≤ s → 0 ≤ g' s + p s * g s)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ g t := by
  let P : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, p s
  let h : ℝ → ℝ := fun x => Real.exp (P x) * g x
  have hP : ∀ s, HasDerivAt P (p s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable 0 s)
      (hp.stronglyMeasurableAtFilter _ _) hp.continuousAt
  have hderiv : ∀ s, 0 ≤ s → HasDerivAt h (Real.exp (P s) * (g' s + p s * g s)) s := by
    intro s hs
    have hmul := (hP s).exp.mul (hd s hs)
    have heq : Real.exp (P s) * p s * g s + Real.exp (P s) * g' s =
        Real.exp (P s) * (g' s + p s * g s) := by ring
    exact heq ▸ hmul
  have hmono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
      exact (hderiv s hs0).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
      rw [(hderiv s hs0).deriv]
      exact mul_nonneg (Real.exp_nonneg _) (hle s hs0)
  have hge : h 0 ≤ h t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have h0' : 0 ≤ h 0 := by simp only [h, P, intervalIntegral.integral_same, Real.exp_zero, one_mul]; exact h0
  exact nonneg_of_mul_nonneg_right (le_trans h0' hge) (Real.exp_pos _)
lemma ode_unique {lam : ℝ} {f g r : ℝ → ℝ}
    (h0 : f 0 = g 0)
    (hf : ∀ t, HasDerivAt f (-lam * f t + r t) t)
    (hg : ∀ t, HasDerivAt g (-lam * g t + r t) t)
    (t : ℝ) :
    f t = g t := by
  let h : ℝ → ℝ := fun s => Real.exp (lam * s) * (f s - g s)
  have hderiv : ∀ s, HasDerivAt h 0 s := by
    intro s
    have hsub : HasDerivAt (fun x => f x - g x) ((-lam * f s + r s) - (-lam * g s + r s)) s :=
      (hf s).sub (hg s)
    have hmul := (hasDerivAt_exp_mul lam s).mul hsub
    have heq : lam * Real.exp (lam * s) * (f s - g s) +
        Real.exp (lam * s) * (-lam * f s + r s - (-lam * g s + r s)) = 0 := by ring
    exact heq ▸ hmul
  have hconst : h t = h 0 := is_const_of_deriv_eq_zero
    (fun s => (hderiv s).differentiableAt) (fun s => (hderiv s).deriv) t 0
  have h0val : h 0 = 0 := by simp [h, h0]
  rw [h0val] at hconst
  have hzero : f t - g t = 0 := (mul_eq_zero.mp hconst).resolve_left (ne_of_gt (Real.exp_pos _))
  linarith
lemma hasDerivAt_of_voc_init {lam c0 : ℝ} {r y : ℝ → ℝ} (hr : Continuous r)
    (hy : ∀ x, y x = Real.exp (-lam * x) * (c0 + ∫ s in (0 : ℝ)..x, Real.exp (lam * s) * r s))
    (t : ℝ) :
    HasDerivAt y (-lam * y t + r t) t := by
  have hg : Continuous (fun s => Real.exp (lam * s) * r s) :=
    (continuous_const.mul continuous_id).rexp.mul hr
  have hi : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, Real.exp (lam * s) * r s)
      (Real.exp (lam * t) * r t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have h1i : HasDerivAt (fun u => c0 + ∫ s in (0 : ℝ)..u, Real.exp (lam * s) * r s)
      (Real.exp (lam * t) * r t) t := by
    simpa using hi.const_add c0
  have hmul := (hasDerivAt_exp_mul (-lam) t).mul h1i
  have hexp : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
    rw [← Real.exp_add]; simp
  have heq : -lam * Real.exp (-lam * t) * (c0 + ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * r s) +
      Real.exp (-lam * t) * (Real.exp (lam * t) * r t) = -lam * y t + r t := by
    rw [hy t]
    calc _ = -lam * Real.exp (-lam * t) * (c0 + ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * r s) +
            (Real.exp (-lam * t) * Real.exp (lam * t)) * r t := by ring
      _ = _ := by rw [hexp]; ring
  have hfun : (fun x => Real.exp (-lam * x) * (c0 + ∫ s in (0 : ℝ)..x, Real.exp (lam * s) * r s)) = y :=
    funext fun x => (hy x).symm
  have hmul' : HasDerivAt
      (fun x => Real.exp (-lam * x) * (c0 + ∫ s in (0 : ℝ)..x, Real.exp (lam * s) * r s))
      (-lam * y t + r t) t := heq ▸ hmul
  exact hfun ▸ hmul'
theorem integral_le_of_deriv_le {g r : ℝ → ℝ} {lam : ℝ}
    (hg0 : g 0 ≤ 1)
    (hg_cont : ContinuousOn g (Set.Ici 0))
    (hr_cont : ContinuousOn r (Set.Ici 0))
    (hderiv : ∀ s, 0 < s → ∃ d : ℝ, HasDerivAt g d s ∧ d ≤ -lam * g s + r s)
    {t : ℝ} (ht : 0 ≤ t) :
    g t ≤ Real.exp (-lam * t) + ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * r s := by
  by_cases ht0 : t = 0
  · subst ht0; simpa using hg0
  let h : ℝ → ℝ := fun x => Real.exp (lam * x) * r x
  have hh_cont : ContinuousOn h (Set.Ici 0) :=
    ((continuous_const.mul continuous_id).rexp.continuousOn).mul hr_cont
  let I : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, h s
  let Φ : ℝ → ℝ := fun x => Real.exp (lam * x) * g x - I x
  have hI_cont : ContinuousOn I (Set.Icc 0 t) := by
    have hsub : Set.uIcc 0 t ⊆ Set.Ici (0 : ℝ) := by
      rw [Set.uIcc_of_le ht]; exact fun x hx => hx.1
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
      ((hh_cont.mono hsub).integrableOn_compact isCompact_uIcc)
    rw [Set.uIcc_of_le ht] at hprim
    exact hprim
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 t) :=
    (((continuous_const.mul continuous_id).rexp.continuousOn).mul hg_cont).mono
      (fun x hx => hx.1) |>.sub hI_cont
  have hΦ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) t, ∃ dΦ : ℝ, HasDerivAt Φ dΦ x ∧ dΦ ≤ 0 := by
    intro x hx
    obtain ⟨d, hgd, hdle⟩ := hderiv x hx.1
    have hnhds : Set.Ici (0 : ℝ) ∈ nhds x :=
      Filter.mem_of_superset (Ioi_mem_nhds hx.1) Set.Ioi_subset_Ici_self
    have hh_at : ContinuousAt h x := hh_cont.continuousAt hnhds
    have hI_at : HasDerivAt I (h x) x :=
      intervalIntegral.integral_hasDerivAt_right
        ((hh_cont.mono (fun y hy => hy.1)).intervalIntegrable_of_Icc (le_of_lt hx.1))
        ⟨Set.Ici 0, hnhds, hh_cont.aestronglyMeasurable measurableSet_Ici⟩
        hh_at
    have hsub : HasDerivAt Φ ((lam * Real.exp (lam * x) * g x + Real.exp (lam * x) * d) - h x) x :=
      ((hasDerivAt_exp_mul lam x).mul hgd).sub hI_at
    refine ⟨_, hsub, ?_⟩
    have heq : (lam * Real.exp (lam * x) * g x + Real.exp (lam * x) * d) - h x =
        Real.exp (lam * x) * (d + lam * g x - r x) := by dsimp only [h]; ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)
  have hΦ_anti : AntitoneOn Φ (Set.Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hΦ_cont
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨_, hdx, _⟩ := hΦ_deriv x hx
      exact hdx.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨_, hdx, hle⟩ := hΦ_deriv x hx
      rwa [hdx.deriv]
  have hΦ_le : Φ t ≤ Φ 0 := hΦ_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hΦ0 : Φ 0 = g 0 := by simp [Φ, I]
  have hΦt : Φ t = Real.exp (lam * t) * g t - I t := rfl
  have hbound : Real.exp (lam * t) * g t ≤ 1 + I t := by
    rw [hΦt, hΦ0] at hΦ_le
    linarith
  have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg (-lam * t))
  have hcancel : Real.exp (-lam * t) * (Real.exp (lam * t) * g t) = g t := by
    rw [← mul_assoc, ← Real.exp_add]
    have : -lam * t + lam * t = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  have hint_eq : Real.exp (-lam * t) * I t =
      ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * r s := by
    dsimp only [I, h]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hexp : Real.exp (-lam * (t - s)) = Real.exp (-lam * t) * Real.exp (lam * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, mul_assoc]
  rw [hcancel, mul_add, mul_one, hint_eq] at hmul
  exact hmul
private def H2_4var_at (d : ℕ) (f : ℕ → ℝ → ℝ) : Prop :=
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
theorem H2_4var_of_deriv {d : ℕ} {f : ℕ → ℝ → ℝ}
    (V : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ)
    (hcont : ∀ m, 1 ≤ m → m ≤ d → ∀ r1 e, r1 + e ≤ (d - 1) * (d - m) → ∀ r0,
      ContinuousOn (V m r1 r0 e) (Set.Ici 0))
    (h0 : ∀ m, 1 ≤ m → m < d → ∀ r1 e, r1 + e ≤ (d - 1) * (d - m) → ∀ r0,
      V m r1 r0 e 0 ≤ 1)
    (hd : ∀ r0 t, 0 ≤ t → V d 0 r0 0 t ≤ Real.exp (-(d : ℝ) * t))
    (hr0 : ∀ m, 1 ≤ m → m ≤ d → ∀ r1 e, r1 + e ≤ (d - 1) * (d - m) → ∀ r0 t, 0 ≤ t →
      V m r1 (r0 + 1) e t ≤ V m r1 r0 e t)
    (hderiv : ∀ m, 1 ≤ m → m < d → ∀ r1 e, r1 + e ≤ (d - 1) * (d - m) → ∀ r0,
      ∀ (a du w : Fin (d - m) → ℕ),
        (∑ r, a r = r1) → (∑ r, w r = e) →
        (∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1)) →
      ∀ (c : ℕ), (c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e) →
      ∀ s : ℝ, 0 < s →
        ∃ dv : ℝ, HasDerivAt (V m r1 r0 e) dv s ∧
          dv ≤ -(((m + r1 + r0 : ℕ) : ℝ)) * V m r1 r0 e s +
            ((∑ r : Fin (d - m), (a r : ℝ) * V (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) s) +
             (r0 : ℝ) * V m (r1 + c) (r0 + d - 2 - c) (e - c) s))
    (hstart : ∀ r1 e, r1 ≤ d - 1 → r1 + e ≤ (d - 1) * (d - 1) → ∀ t : ℝ, 0 ≤ t →
      f 1 t ≤ V 1 r1 (d - 1 - r1) e t) :
    H2_4var_at d f := by
  refine ⟨V, hcont, hd, hr0, ?_, hstart⟩
  intro m hm1 hmlt r1 e hr1e r0 a du w ha_sum hw_sum hvec c hc t ht
  have hr_cont : ContinuousOn (fun s =>
      (∑ r : Fin (d - m), (a r : ℝ) * V (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) s) +
      (r0 : ℝ) * V m (r1 + c) (r0 + d - 2 - c) (e - c) s) (Set.Ici 0) := by
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_finsetSum _ fun r _ => ContinuousOn.mul continuousOn_const ?_
      have hbd := (hvec r).2.2
      exact hcont (m + 1) (by omega) (by omega) _ _ (by rwa [show d - (m + 1) = d - m - 1 by omega]) _
    · exact ContinuousOn.mul continuousOn_const (hcont m hm1 (le_of_lt hmlt) (r1 + c) (e - c) (by omega) _)
  exact integral_le_of_deriv_le (h0 m hm1 hmlt r1 e hr1e r0)
    (hcont m hm1 (le_of_lt hmlt) r1 e hr1e r0) hr_cont
    (hderiv m hm1 hmlt r1 e hr1e r0 a du w ha_sum hw_sum hvec c hc) ht
private noncomputable def xVal (d k : ℕ) (θ : ℝ) : ℝ :=
  (k : ℝ) + θ * ((d : ℝ) - 1 - (k : ℝ))
private noncomputable def muRate (d k : ℕ) (θ : ℝ) : ℝ :=
  ((d - k : ℕ) : ℝ) * xVal d k θ
private noncomputable def cCoeff (d k : ℕ) : ℝ :=
  ((d - k : ℕ) : ℝ) * ((d : ℝ) - 1 - (k : ℝ))
private noncomputable def cliqueInterpAux (d : ℕ) (θ : ℝ) : ℕ → ℝ → ℝ
  | 0, t => Real.exp (-(d : ℝ) * t)
  | j + 1, t =>
      Real.exp (-(((d - (j + 1) : ℕ) : ℝ) + muRate d (d - (j + 1)) θ) * t) *
        (1 + ∫ s in (0 : ℝ)..t,
          Real.exp ((((d - (j + 1) : ℕ) : ℝ) + muRate d (d - (j + 1)) θ) * s) *
            (muRate d (d - (j + 1)) θ * cliqueInterpAux d θ j s))
private noncomputable def cliqueInterp (d m : ℕ) (θ t : ℝ) : ℝ :=
  cliqueInterpAux d θ (d - m) t
lemma cliqueInterp_zero (d m : ℕ) (θ : ℝ) : cliqueInterp d m θ 0 = 1 := by
  unfold cliqueInterp
  cases d - m <;> simp [cliqueInterpAux]
lemma cliqueInterp_d (d : ℕ) (θ t : ℝ) : cliqueInterp d d θ t = Real.exp (-(d : ℝ) * t) := by
  simp [cliqueInterp, cliqueInterpAux]
lemma cliqueInterpAux_continuous (d : ℕ) (θ : ℝ) :
    ∀ j : ℕ, Continuous (cliqueInterpAux d θ j) := by
  intro j
  induction j with
  | zero =>
    have h : cliqueInterpAux d θ 0 = fun t => Real.exp (-(d : ℝ) * t) :=
      funext fun t => by simp [cliqueInterpAux]
    rw [h]; fun_prop
  | succ j ih =>
    exact Differentiable.continuous fun t => (hasDerivAt_of_voc_init
      (lam := ((d - (j + 1) : ℕ) : ℝ) + muRate d (d - (j + 1)) θ) (c0 := 1)
      (r := fun s => muRate d (d - (j + 1)) θ * cliqueInterpAux d θ j s)
      (continuous_const.mul ih) (fun x => by simp only [cliqueInterpAux]) t).differentiableAt
lemma cliqueInterp_continuous (d m : ℕ) (θ : ℝ) : Continuous (cliqueInterp d m θ) :=
  cliqueInterpAux_continuous d θ (d - m)
lemma cliqueInterp_hasDerivAt_d (d : ℕ) (θ t : ℝ) :
    HasDerivAt (cliqueInterp d d θ) (-(d : ℝ) * cliqueInterp d d θ t) t := by
  have heq : cliqueInterp d d θ = fun s => Real.exp (-(d : ℝ) * s) := funext (cliqueInterp_d d θ)
  rw [heq]; exact hasDerivAt_exp_mul (-(d : ℝ)) t
lemma cliqueInterp_hasDerivAt {d m : ℕ} (hm : m < d) (θ t : ℝ) :
    HasDerivAt (cliqueInterp d m θ)
      (-(m : ℝ) * cliqueInterp d m θ t +
        muRate d m θ * (cliqueInterp d (m + 1) θ t - cliqueInterp d m θ t)) t := by
  have hsub : d - m = (d - (m + 1)) + 1 := by omega
  have hback : d - ((d - (m + 1)) + 1) = m := by omega
  have hy : ∀ x, cliqueInterp d m θ x = Real.exp (-((m : ℝ) + muRate d m θ) * x) *
      (1 + ∫ s in (0 : ℝ)..x, Real.exp (((m : ℝ) + muRate d m θ) * s) *
        (muRate d m θ * cliqueInterp d (m + 1) θ s)) := by
    intro x; unfold cliqueInterp; rw [hsub]; simp only [cliqueInterpAux, hback]
  have hd := hasDerivAt_of_voc_init (lam := (m : ℝ) + muRate d m θ) (c0 := 1)
    (r := fun s => muRate d m θ * cliqueInterp d (m + 1) θ s)
    (continuous_const.mul (cliqueInterp_continuous d (m + 1) θ)) hy t
  have heq : -((m : ℝ) + muRate d m θ) * cliqueInterp d m θ t +
      muRate d m θ * cliqueInterp d (m + 1) θ t =
      -(m : ℝ) * cliqueInterp d m θ t +
      muRate d m θ * (cliqueInterp d (m + 1) θ t - cliqueInterp d m θ t) := by ring
  exact heq ▸ hd
lemma muRate_zero {d k : ℕ} (hk : k ≤ d) : muRate d k 0 = (k : ℝ) * ((d : ℝ) - (k : ℝ)) := by
  unfold muRate xVal; rw [Nat.cast_sub hk]; ring
lemma muRate_pred {d : ℕ} (hd : 1 ≤ d) (θ : ℝ) : muRate d (d - 1) θ = ((d - 1 : ℕ) : ℝ) := by
  unfold muRate xVal
  have h1 : d - (d - 1) = 1 := by omega
  have h2 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd]; simp
  rw [h1, h2]; ring
lemma muRate_d (d : ℕ) (θ : ℝ) : muRate d d θ = 0 := by simp [muRate]
lemma xVal_mono_k {d m0 k : ℕ} {θ : ℝ} (hm0k : m0 ≤ k) (hθ1 : θ ≤ 1) :
    xVal d m0 θ ≤ xVal d k θ := by
  unfold xVal
  have hmk : (m0 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hm0k
  nlinarith
lemma xVal_nonneg_of_base {d m0 k : ℕ} {θ : ℝ} (hm0k : m0 ≤ k) (hθ1 : θ ≤ 1)
    (hbase : 0 ≤ xVal d m0 θ) : 0 ≤ xVal d k θ :=
  le_trans hbase (xVal_mono_k hm0k hθ1)
lemma muRate_nonneg_of_base {d m0 k : ℕ} {θ : ℝ} (hm0k : m0 ≤ k) (hθ1 : θ ≤ 1)
    (hbase : 0 ≤ xVal d m0 θ) : 0 ≤ muRate d k θ :=
  mul_nonneg (Nat.cast_nonneg _) (xVal_nonneg_of_base hm0k hθ1 hbase)
lemma muRate_second_diff {d k : ℕ} (hk : k + 1 + 1 ≤ d) (θ : ℝ) :
    2 * muRate d (k + 1) θ - muRate d k θ - muRate d (k + 1 + 1) θ = 2 - 2 * θ := by
  unfold muRate xVal
  rw [Nat.cast_sub (by omega : k ≤ d), Nat.cast_sub (by omega : k + 1 ≤ d), Nat.cast_sub hk]
  push_cast; ring
lemma muRate_sub (d k : ℕ) (θ₁ θ₂ : ℝ) :
    muRate d k θ₂ - muRate d k θ₁ = cCoeff d k * (θ₂ - θ₁) := by
  unfold muRate xVal cCoeff; ring
lemma cCoeff_nonneg {d k : ℕ} (hk : k ≤ d) : 0 ≤ cCoeff d k := by
  unfold cCoeff
  by_cases hkd : k = d
  · subst hkd; simp
  have hcast : ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
  push_cast at hcast
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
lemma cCoeff_antitone {d k : ℕ} (hk : k < d) : cCoeff d (k + 1) ≤ cCoeff d k := by
  unfold cCoeff
  by_cases hpred : k + 1 = d
  · rw [hpred, Nat.sub_self, Nat.cast_zero, zero_mul]
    exact cCoeff_nonneg (le_of_lt hk)
  have ha : ((d - (k + 1) : ℕ) : ℝ) ≤ ((d - k : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have hcast : ((k + 2 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
  push_cast at hcast
  have hb0 : 0 ≤ (d : ℝ) - 1 - ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hb : (d : ℝ) - 1 - ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) - 1 - (k : ℝ) := by push_cast; linarith
  exact mul_le_mul ha hb hb0 (Nat.cast_nonneg _)
lemma cliqueInterp_eq_clique_at_zero {d : ℕ} {f : ℕ → ℝ → ℝ}
    (hf0 : ∀ m, f m 0 = 1)
    (hfd : ∀ t, HasDerivAt (f d) (-(d : ℝ) * f d t) t)
    (hfm : ∀ m < d, ∀ t, HasDerivAt (f m) (-(m : ℝ) * f m t + (m * (d - m) : ℝ) * (f (m + 1) t - f m t)) t)
    {m : ℕ} (hm : m ≤ d) (t : ℝ) :
    cliqueInterp d m 0 t = f m t := by
  have haux : ∀ j, j ≤ d → ∀ s, cliqueInterp d (d - j) 0 s = f (d - j) s := by
    intro j
    induction j with
    | zero =>
      intro _ s
      simp only [Nat.sub_zero]
      exact ode_unique (lam := (d : ℝ)) (r := fun _ => 0)
        (by rw [cliqueInterp_zero, hf0])
        (fun x => by simpa using cliqueInterp_hasDerivAt_d d 0 x)
        (fun x => by simpa using hfd x) s
    | succ j ih =>
      intro hj s
      obtain ⟨k, hk⟩ : ∃ k, k = d - (j + 1) := ⟨_, rfl⟩
      have hlt : k < d := by omega
      have hsucc : d - j = k + 1 := by omega
      rw [← hk]; rw [hsucc] at ih
      have hih : ∀ x, cliqueInterp d (k + 1) 0 x = f (k + 1) x := ih (by omega)
      have hmu : muRate d k 0 = (k : ℝ) * ((d : ℝ) - (k : ℝ)) := muRate_zero (le_of_lt hlt)
      exact ode_unique (lam := (k : ℝ) + (k : ℝ) * ((d : ℝ) - (k : ℝ)))
        (r := fun x => (k : ℝ) * ((d : ℝ) - (k : ℝ)) * f (k + 1) x)
        (by rw [cliqueInterp_zero, hf0])
        (fun x => by
          have hd := cliqueInterp_hasDerivAt hlt 0 x
          rw [hmu, hih x] at hd
          have heq : -(k : ℝ) * cliqueInterp d k 0 x +
              (k : ℝ) * ((d : ℝ) - (k : ℝ)) * (f (k + 1) x - cliqueInterp d k 0 x) =
              -((k : ℝ) + (k : ℝ) * ((d : ℝ) - (k : ℝ))) * cliqueInterp d k 0 x +
              (k : ℝ) * ((d : ℝ) - (k : ℝ)) * f (k + 1) x := by ring
          exact heq ▸ hd)
        (fun x => by
          have hd := hfm k hlt x
          have heq : -(k : ℝ) * f k x + (k * (d - k) : ℝ) * (f (k + 1) x - f k x) =
              -((k : ℝ) + (k : ℝ) * ((d : ℝ) - (k : ℝ))) * f k x +
              (k : ℝ) * ((d : ℝ) - (k : ℝ)) * f (k + 1) x := by ring
          exact heq ▸ hd) s
  simpa [Nat.sub_sub_self hm] using haux (d - m) (Nat.sub_le d m) t
lemma cliqueInterp_pred_const {d : ℕ} (hd : 1 ≤ d) (θ₁ θ₂ t : ℝ) :
    cliqueInterp d (d - 1) θ₁ t = cliqueInterp d (d - 1) θ₂ t := by
  have hlt : d - 1 < d := by omega
  have hsucc : d - 1 + 1 = d := by omega
  exact ode_unique (lam := ((d - 1 : ℕ) : ℝ) + ((d - 1 : ℕ) : ℝ))
    (r := fun x => ((d - 1 : ℕ) : ℝ) * Real.exp (-(d : ℝ) * x))
    (by rw [cliqueInterp_zero, cliqueInterp_zero])
    (fun x => by
      have hd1 := cliqueInterp_hasDerivAt hlt θ₁ x
      rw [muRate_pred hd θ₁, hsucc, cliqueInterp_d] at hd1
      have heq : -((d - 1 : ℕ) : ℝ) * cliqueInterp d (d - 1) θ₁ x +
          ((d - 1 : ℕ) : ℝ) * (Real.exp (-(d : ℝ) * x) - cliqueInterp d (d - 1) θ₁ x) =
          -(((d - 1 : ℕ) : ℝ) + ((d - 1 : ℕ) : ℝ)) * cliqueInterp d (d - 1) θ₁ x +
          ((d - 1 : ℕ) : ℝ) * Real.exp (-(d : ℝ) * x) := by ring
      exact heq ▸ hd1)
    (fun x => by
      have hd2 := cliqueInterp_hasDerivAt hlt θ₂ x
      rw [muRate_pred hd θ₂, hsucc, cliqueInterp_d] at hd2
      have heq : -((d - 1 : ℕ) : ℝ) * cliqueInterp d (d - 1) θ₂ x +
          ((d - 1 : ℕ) : ℝ) * (Real.exp (-(d : ℝ) * x) - cliqueInterp d (d - 1) θ₂ x) =
          -(((d - 1 : ℕ) : ℝ) + ((d - 1 : ℕ) : ℝ)) * cliqueInterp d (d - 1) θ₂ x +
          ((d - 1 : ℕ) : ℝ) * Real.exp (-(d : ℝ) * x) := by ring
      exact heq ▸ hd2) t
lemma mul_convexOn_of_monotoneOn_convexOn {I : Set ℝ} {φ : ℝ → ℝ}
    (hI_nn : ∀ x ∈ I, 0 ≤ x)
    (hmono : MonotoneOn φ I)
    (hconv : ConvexOn ℝ I φ) :
    ConvexOn ℝ I (fun x => x * φ x) := by
  refine ⟨hconv.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy_nn : 0 ≤ a * x + b * y :=
    add_nonneg (mul_nonneg ha (hI_nn x hx)) (mul_nonneg hb (hI_nn y hy))
  have hφ : φ (a * x + b * y) ≤ a * φ x + b * φ y := by
    simpa only [smul_eq_mul] using hconv.2 hx hy ha hb hab
  have hstep1 : (a * x + b * y) * φ (a * x + b * y) ≤ (a * x + b * y) * (a * φ x + b * φ y) :=
    mul_le_mul_of_nonneg_left hφ hxy_nn
  have hcross : 0 ≤ (x - y) * (φ x - φ y) := by
    rcases le_total x y with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (hmono hx hy hle))
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hmono hy hx hle))
  have hb' : b = 1 - a := by linarith
  have hdiff : (a * (x * φ x) + b * (y * φ y)) - (a * x + b * y) * (a * φ x + b * φ y) =
      a * b * ((x - y) * (φ x - φ y)) := by rw [hb']; ring
  have hstep2 : (a * x + b * y) * (a * φ x + b * φ y) ≤ a * (x * φ x) + b * (y * φ y) := by
    have : 0 ≤ a * b * ((x - y) * (φ x - φ y)) := mul_nonneg (mul_nonneg ha hb) hcross
    linarith
  simp only [smul_eq_mul]
  exact le_trans hstep1 hstep2
private noncomputable def ZVal (d k : ℕ) (θ t : ℝ) : ℝ :=
  Real.exp ((d : ℝ) * t) * cliqueInterp d k θ t
private noncomputable def GVal (d k : ℕ) (θ t : ℝ) : ℝ :=
  if k < d then ZVal d k θ t - ZVal d (k + 1) θ t else 0
private noncomputable def WValAux (d : ℕ) (θ : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | j + 2, t =>
      let k := d - (j + 2)
      let lam := muRate d k θ - ((d - k : ℕ) : ℝ)
      Real.exp (-lam * t) *
        (0 + ∫ s in (0 : ℝ)..t, Real.exp (lam * s) *
          (muRate d k θ * WValAux d θ (j + 1) s + cCoeff d k * GVal d k θ s))
private noncomputable def WVal (d k : ℕ) (θ t : ℝ) : ℝ :=
  WValAux d θ (d - k) t
private noncomputable def BStar (d k : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico k (d - 1), ((d - 1 - j : ℕ) : ℝ) / (xVal d j θ * (xVal d j θ - 1))
private noncomputable def PFactor (d k : ℕ) (θ₀ θW : ℝ) : ℝ :=
  ∏ j ∈ Finset.Ico k (d - 1), (xVal d j θW * (xVal d j θ₀ - 1)) / (xVal d j θ₀ * (xVal d j θW - 1))
lemma ZVal_zero (d k : ℕ) (θ : ℝ) : ZVal d k θ 0 = 1 := by
  simp [ZVal, cliqueInterp_zero]
lemma ZVal_d (d : ℕ) (θ t : ℝ) : ZVal d d θ t = 1 := by
  unfold ZVal
  rw [cliqueInterp_d, ← Real.exp_add]
  have : (d : ℝ) * t + -(d : ℝ) * t = 0 := by ring
  rw [this, Real.exp_zero]
lemma ZVal_continuous (d k : ℕ) (θ : ℝ) : Continuous (ZVal d k θ) :=
  ((continuous_const.mul continuous_id).rexp).mul (cliqueInterp_continuous d k θ)
lemma GVal_zero (d k : ℕ) (θ : ℝ) : GVal d k θ 0 = 0 := by
  unfold GVal; split_ifs <;> simp [ZVal_zero]
lemma GVal_of_lt {d k : ℕ} (hk : k < d) (θ t : ℝ) :
    GVal d k θ t = ZVal d k θ t - ZVal d (k + 1) θ t := by
  simp [GVal, hk]
lemma GVal_of_ge {d k : ℕ} (hk : ¬ k < d) (θ t : ℝ) : GVal d k θ t = 0 := by
  simp [GVal, hk]
lemma GVal_continuous (d k : ℕ) (θ : ℝ) : Continuous (GVal d k θ) := by
  by_cases hk : k < d
  · have heq : GVal d k θ = fun t => ZVal d k θ t - ZVal d (k + 1) θ t := funext (GVal_of_lt hk θ)
    rw [heq]; exact (ZVal_continuous d k θ).sub (ZVal_continuous d (k + 1) θ)
  · have heq : GVal d k θ = fun _ => 0 := funext (GVal_of_ge hk θ)
    rw [heq]; exact continuous_const
lemma ZVal_hasDerivAt {d k : ℕ} (hk : k < d) (θ t : ℝ) :
    HasDerivAt (ZVal d k θ)
      (-((muRate d k θ) - ((d - k : ℕ) : ℝ)) * ZVal d k θ t +
        muRate d k θ * ZVal d (k + 1) θ t) t := by
  have hmul := (hasDerivAt_exp_mul (d : ℝ) t).mul (cliqueInterp_hasDerivAt hk θ t)
  have hsub : ((d - k : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hk)
  have heq : (d : ℝ) * Real.exp ((d : ℝ) * t) * cliqueInterp d k θ t +
      Real.exp ((d : ℝ) * t) * (-(k : ℝ) * cliqueInterp d k θ t +
        muRate d k θ * (cliqueInterp d (k + 1) θ t - cliqueInterp d k θ t)) =
      -(muRate d k θ - ((d - k : ℕ) : ℝ)) * ZVal d k θ t +
        muRate d k θ * ZVal d (k + 1) θ t := by
    unfold ZVal; rw [hsub]; ring
  exact heq ▸ hmul
lemma ZVal_hasDerivAt_d (d : ℕ) (θ t : ℝ) : HasDerivAt (ZVal d d θ) 0 t := by
  have heq : ZVal d d θ = fun _ => 1 := funext (ZVal_d d θ)
  rw [heq]; exact hasDerivAt_const t (1 : ℝ)
lemma GVal_hasDerivAt {d k : ℕ} (hk : k < d) (θ t : ℝ) :
    HasDerivAt (GVal d k θ)
      (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * GVal d k θ t +
        (ZVal d (k + 1) θ t + muRate d (k + 1) θ * GVal d (k + 1) θ t)) t := by
  have hEq : GVal d k θ = fun s => ZVal d k θ s - ZVal d (k + 1) θ s := funext (GVal_of_lt hk θ)
  rw [hEq]
  dsimp only
  have hdk := ZVal_hasDerivAt hk θ t
  by_cases hnext : k + 1 < d
  · have hdnext := ZVal_hasDerivAt hnext θ t
    have hsub : HasDerivAt (fun s => ZVal d k θ s - ZVal d (k + 1) θ s) _ t := hdk.sub hdnext
    have hb : ((d - k : ℕ) : ℝ) = ((d - (k + 1) : ℕ) : ℝ) + 1 := by
      have : d - k = d - (k + 1) + 1 := by omega
      exact_mod_cast this
    rw [GVal_of_lt hnext θ t]
    have heq : (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * ZVal d k θ t + muRate d k θ * ZVal d (k + 1) θ t) -
        (-(muRate d (k + 1) θ - ((d - (k + 1) : ℕ) : ℝ)) * ZVal d (k + 1) θ t +
          muRate d (k + 1) θ * ZVal d (k + 1 + 1) θ t) =
        -(muRate d k θ - ((d - k : ℕ) : ℝ)) * (ZVal d k θ t - ZVal d (k + 1) θ t) +
          (ZVal d (k + 1) θ t + muRate d (k + 1) θ * (ZVal d (k + 1) θ t - ZVal d (k + 1 + 1) θ t)) := by
      rw [hb]; ring
    exact heq ▸ hsub
  · have hpred : k + 1 = d := by omega
    have hdnext : HasDerivAt (ZVal d (k + 1) θ) 0 t := by rw [hpred]; exact ZVal_hasDerivAt_d d θ t
    have hsub : HasDerivAt (fun s => ZVal d k θ s - ZVal d (k + 1) θ s) _ t := hdk.sub hdnext
    have hb1 : d - k = 1 := by omega
    rw [GVal_of_ge hnext θ t]
    have heq : (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * ZVal d k θ t + muRate d k θ * ZVal d (k + 1) θ t) - 0 =
        -(muRate d k θ - ((d - k : ℕ) : ℝ)) * (ZVal d k θ t - ZVal d (k + 1) θ t) +
          (ZVal d (k + 1) θ t + muRate d (k + 1) θ * 0) := by
      rw [hb1]; push_cast; ring
    exact heq ▸ hsub
lemma WVal_zero (d k : ℕ) (θ : ℝ) : WVal d k θ 0 = 0 := by
  unfold WVal
  match h : d - k with
  | 0 => simp [WValAux]
  | 1 => simp [WValAux]
  | j + 2 => simp [WValAux]
lemma WVal_d (d : ℕ) (θ t : ℝ) : WVal d d θ t = 0 := by
  simp [WVal, WValAux]
lemma WVal_pred {d : ℕ} (hd : 1 ≤ d) (θ t : ℝ) : WVal d (d - 1) θ t = 0 := by
  unfold WVal
  have : d - (d - 1) = 1 := by omega
  rw [this]; rfl
lemma WValAux_continuous (d : ℕ) (θ : ℝ) : ∀ j : ℕ, Continuous (WValAux d θ j) := by
  intro j
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    cases j with
    | zero => exact continuous_const
    | succ j =>
      exact Differentiable.continuous fun t => (hasDerivAt_of_voc_init
        (lam := muRate d (d - (j + 2)) θ - ((d - (d - (j + 2)) : ℕ) : ℝ)) (c0 := 0)
        (r := fun s => muRate d (d - (j + 2)) θ * WValAux d θ (j + 1) s +
          cCoeff d (d - (j + 2)) * GVal d (d - (j + 2)) θ s)
        ((continuous_const.mul ih).add (continuous_const.mul (GVal_continuous d _ θ)))
        (fun x => by simp only [WValAux]) t).differentiableAt
lemma WVal_continuous (d k : ℕ) (θ : ℝ) : Continuous (WVal d k θ) :=
  WValAux_continuous d θ (d - k)
lemma WVal_hasDerivAt {d k : ℕ} (hk : k < d) (θ t : ℝ) :
    HasDerivAt (WVal d k θ)
      (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * WVal d k θ t +
        (muRate d k θ * WVal d (k + 1) θ t + cCoeff d k * GVal d k θ t)) t := by
  by_cases hpred : k = d - 1
  · subst hpred
    have hsucc : d - 1 + 1 = d := by omega
    have hc : cCoeff d (d - 1) = 0 := by
      unfold cCoeff
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hcast]; ring
    have heq : WVal d (d - 1) θ = fun _ => 0 := funext (WVal_pred (by omega) θ)
    rw [heq, hsucc, WVal_d, hc]
    simpa using hasDerivAt_const t (0 : ℝ)
  · have hsub : d - k = (d - (k + 1) - 1) + 2 := by omega
    have hback : d - ((d - (k + 1) - 1) + 2) = k := by omega
    have hnext : (d - (k + 1) - 1) + 1 = d - (k + 1) := by omega
    have hy : ∀ x, WVal d k θ x = Real.exp (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * x) *
        (0 + ∫ s in (0 : ℝ)..x, Real.exp ((muRate d k θ - ((d - k : ℕ) : ℝ)) * s) *
          (muRate d k θ * WVal d (k + 1) θ s + cCoeff d k * GVal d k θ s)) := by
      intro x; unfold WVal; rw [hsub]; dsimp only [WValAux]; rw [hback, hnext, ← hsub]
    exact hasDerivAt_of_voc_init (lam := muRate d k θ - ((d - k : ℕ) : ℝ)) (c0 := 0)
      (r := fun s => muRate d k θ * WVal d (k + 1) θ s + cCoeff d k * GVal d k θ s)
      ((continuous_const.mul (WVal_continuous d (k + 1) θ)).add
        (continuous_const.mul (GVal_continuous d k θ))) hy t
theorem ZVal_deriv_nonneg {d m0 : ℕ} {θ : ℝ} (hθ1 : θ ≤ 1) (hbase : 0 ≤ xVal d m0 θ) :
    ∀ k, m0 ≤ k → k < d → ∀ t, 0 ≤ t →
      0 ≤ -(muRate d k θ - ((d - k : ℕ) : ℝ)) * ZVal d k θ t + muRate d k θ * ZVal d (k + 1) θ t := by
  let Z' : ℕ → ℝ → ℝ := fun k t =>
    if k < d then -(muRate d k θ - ((d - k : ℕ) : ℝ)) * ZVal d k θ t + muRate d k θ * ZVal d (k + 1) θ t
    else 0
  have haux : ∀ j, j ≤ d - m0 → ∀ t, 0 ≤ t → 0 ≤ Z' (d - j) t := by
    intro j
    induction j with
    | zero => intro _ t _; simp [Z']
    | succ j ih =>
      intro hj t ht
      obtain ⟨k, hk⟩ : ∃ k, k = d - (j + 1) := ⟨_, rfl⟩
      have hk_ge : m0 ≤ k := by omega
      have hk_lt : k < d := by omega
      have hsucc : d - j = k + 1 := by omega
      rw [← hk]; rw [hsucc] at ih
      have hZ'k : Z' k = fun s =>
          -(muRate d k θ - ((d - k : ℕ) : ℝ)) * ZVal d k θ s + muRate d k θ * ZVal d (k + 1) θ s :=
        funext fun s => by simp [Z', hk_lt]
      have hdZ : ∀ s, HasDerivAt (Z' k)
          (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * Z' k s + muRate d k θ * Z' (k + 1) s) s := by
        intro s
        rw [hZ'k]
        have hd1 := (ZVal_hasDerivAt hk_lt θ s).const_mul (-(muRate d k θ - ((d - k : ℕ) : ℝ)))
        have hd2 : HasDerivAt (fun x => muRate d k θ * ZVal d (k + 1) θ x) (muRate d k θ * Z' (k + 1) s) s := by
          by_cases hnext : k + 1 < d
          · have := (ZVal_hasDerivAt hnext θ s).const_mul (muRate d k θ)
            simpa [Z', hnext] using this
          · have hpred : k + 1 = d := by omega
            have := (by rw [hpred]; exact ZVal_hasDerivAt_d d θ s : HasDerivAt (ZVal d (k + 1) θ) 0 s).const_mul (muRate d k θ)
            simpa [Z', hnext] using this
        have hadd : HasDerivAt (fun x => -(muRate d k θ - ((d - k : ℕ) : ℝ)) * ZVal d k θ x +
            muRate d k θ * ZVal d (k + 1) θ x) _ s := hd1.add hd2
        have hval : -(muRate d k θ - ((d - k : ℕ) : ℝ)) *
              (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * ZVal d k θ s + muRate d k θ * ZVal d (k + 1) θ s) +
            muRate d k θ * Z' (k + 1) s =
            -(muRate d k θ - ((d - k : ℕ) : ℝ)) * Z' k s + muRate d k θ * Z' (k + 1) s := by
          simp [Z', hk_lt]
        exact hval ▸ hadd
      refine ode_nonneg_of_deriv (g := Z' k) (lam := muRate d k θ - ((d - k : ℕ) : ℝ))
        (by rw [hZ'k]; simp only [ZVal_zero]; ring_nf; exact Nat.cast_nonneg _)
        (fun s _ => hdZ s)
        (fun s hs => by
          have heq : (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * Z' k s + muRate d k θ * Z' (k + 1) s) +
              (muRate d k θ - ((d - k : ℕ) : ℝ)) * Z' k s = muRate d k θ * Z' (k + 1) s := by ring
          rw [heq]
          exact mul_nonneg (muRate_nonneg_of_base hk_ge hθ1 hbase) (ih (by omega) s hs)) ht
  intro k hmk hkd t ht
  have h := haux (d - k) (by omega) t ht
  simpa [Z', hkd, Nat.sub_sub_self (le_of_lt hkd)] using h
lemma ZVal_ge_one {d m0 : ℕ} {θ : ℝ} (hθ1 : θ ≤ 1) (hbase : 0 ≤ xVal d m0 θ)
    {k : ℕ} (hmk : m0 ≤ k) (hkd : k ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ ZVal d k θ t := by
  by_cases hk : k = d
  · subst hk; rw [ZVal_d]
  have hlt : k < d := lt_of_le_of_ne hkd hk
  suffices h : 0 ≤ ZVal d k θ t - 1 by linarith
  refine ode_nonneg_of_deriv (g := fun s => ZVal d k θ s - 1) (lam := 0)
    (by simp [ZVal_zero])
    (fun s _ => (ZVal_hasDerivAt hlt θ s).sub (hasDerivAt_const s (1 : ℝ)))
    (fun s hs => by
      have := ZVal_deriv_nonneg hθ1 hbase k hmk hlt s hs
      linarith) ht
theorem ZVal_gap_bounds {d m0 : ℕ} {θ : ℝ} (hθ1 : θ ≤ 1) (hbase : 0 ≤ xVal d m0 θ)
    {k : ℕ} (hmk : m0 ≤ k) (hkd : k < d) {t : ℝ} (ht : 0 ≤ t) :
    xVal d k θ * GVal d k θ t ≤ ZVal d k θ t ∧
    (xVal d k θ - 1) * GVal d k θ t ≤ ZVal d (k + 1) θ t := by
  have hd := ZVal_deriv_nonneg hθ1 hbase k hmk hkd t ht
  have hb_pos : (0 : ℝ) < ((d - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [GVal_of_lt hkd]
  have h1 : -(muRate d k θ - ((d - k : ℕ) : ℝ)) * ZVal d k θ t + muRate d k θ * ZVal d (k + 1) θ t =
      ((d - k : ℕ) : ℝ) * (ZVal d k θ t - xVal d k θ * (ZVal d k θ t - ZVal d (k + 1) θ t)) := by
    unfold muRate; ring
  have h2 : -(muRate d k θ - ((d - k : ℕ) : ℝ)) * ZVal d k θ t + muRate d k θ * ZVal d (k + 1) θ t =
      ((d - k : ℕ) : ℝ) * (ZVal d (k + 1) θ t - (xVal d k θ - 1) * (ZVal d k θ t - ZVal d (k + 1) θ t)) := by
    unfold muRate; ring
  constructor
  · rw [h1] at hd; have := nonneg_of_mul_nonneg_right hd hb_pos; linarith
  · rw [h2] at hd; have := nonneg_of_mul_nonneg_right hd hb_pos; linarith
theorem GVal_props {d m0 : ℕ} {θ : ℝ} (hθ1 : θ ≤ 1) (hbase : 0 ≤ xVal d m0 θ) :
    (∀ k, m0 ≤ k → k ≤ d → ∀ t, 0 ≤ t → 0 ≤ GVal d k θ t) ∧
    (∀ k, m0 ≤ k → k < d → ∀ t, 0 ≤ t → GVal d (k + 1) θ t ≤ GVal d k θ t) := by
  have haux : ∀ j, j ≤ d - m0 →
      (∀ t, 0 ≤ t → 0 ≤ GVal d (d - j) θ t) ∧
      (∀ t, 0 ≤ t → GVal d (d - j + 1) θ t ≤ GVal d (d - j) θ t) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      exact ⟨fun t _ => le_of_eq (GVal_of_ge (lt_irrefl d) θ t).symm,
        fun t _ => by simp [GVal_of_ge (lt_irrefl d) θ t, GVal_of_ge (by omega : ¬ d + 1 < d) θ t]⟩
    | succ j ih =>
      intro hj
      obtain ⟨k, hk⟩ : ∃ k, k = d - (j + 1) := ⟨_, rfl⟩
      have hk_ge : m0 ≤ k := by omega
      have hk_lt : k < d := by omega
      have hsucc : d - j = k + 1 := by omega
      rw [← hk]; rw [hsucc] at ih
      obtain ⟨hGnext, hDnext⟩ := ih (by omega)
      have hG_nn : ∀ t, 0 ≤ t → 0 ≤ GVal d k θ t := by
        intro t ht
        refine ode_nonneg_of_deriv (g := GVal d k θ) (lam := muRate d k θ - ((d - k : ℕ) : ℝ))
          (by rw [GVal_zero]) (fun s _ => GVal_hasDerivAt hk_lt θ s) (fun s hs => ?_) ht
        have heq : (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * GVal d k θ s +
            (ZVal d (k + 1) θ s + muRate d (k + 1) θ * GVal d (k + 1) θ s)) +
            (muRate d k θ - ((d - k : ℕ) : ℝ)) * GVal d k θ s =
            ZVal d (k + 1) θ s + muRate d (k + 1) θ * GVal d (k + 1) θ s := by ring
        rw [heq]
        have hZ : 0 ≤ ZVal d (k + 1) θ s := le_trans zero_le_one (ZVal_ge_one hθ1 hbase (by omega) (by omega) hs)
        exact add_nonneg hZ (mul_nonneg (muRate_nonneg_of_base (by omega) hθ1 hbase) (hGnext s hs))
      refine ⟨hG_nn, ?_⟩
      intro t ht
      by_cases hpred : k + 1 = d
      · rw [GVal_of_ge (by omega) θ t]; exact hG_nn t ht
      · have hk2 : k + 1 + 1 ≤ d := by omega
        have hk1_lt : k + 1 < d := by omega
        suffices hD : 0 ≤ GVal d k θ t - GVal d (k + 1) θ t by linarith
        refine ode_nonneg_of_deriv (g := fun x => GVal d k θ x - GVal d (k + 1) θ x)
          (lam := muRate d k θ - ((d - k : ℕ) : ℝ))
          (by simp only [GVal_zero, sub_self, le_refl])
          (fun s _ => (GVal_hasDerivAt hk_lt θ s).sub (GVal_hasDerivAt hk1_lt θ s))
          (fun s hs => ?_) ht
        have hsec := muRate_second_diff hk2 θ
        have hb : ((d - k : ℕ) : ℝ) = ((d - (k + 1) : ℕ) : ℝ) + 1 := by
          have : d - k = d - (k + 1) + 1 := by omega
          exact_mod_cast this
        have hG1_eq : ZVal d (k + 1) θ s - ZVal d (k + 1 + 1) θ s = GVal d (k + 1) θ s :=
          (GVal_of_lt hk1_lt θ s).symm
        have halg : ((-(muRate d k θ - ((d - k : ℕ) : ℝ)) * GVal d k θ s +
              (ZVal d (k + 1) θ s + muRate d (k + 1) θ * GVal d (k + 1) θ s)) -
            (-(muRate d (k + 1) θ - ((d - (k + 1) : ℕ) : ℝ)) * GVal d (k + 1) θ s +
              (ZVal d (k + 1 + 1) θ s + muRate d (k + 1 + 1) θ * GVal d (k + 1 + 1) θ s))) +
            (muRate d k θ - ((d - k : ℕ) : ℝ)) * (GVal d k θ s - GVal d (k + 1) θ s) =
            (ZVal d (k + 1) θ s - ZVal d (k + 1 + 1) θ s) +
              (1 + (2 * muRate d (k + 1) θ - muRate d k θ - muRate d (k + 1 + 1) θ)) * GVal d (k + 1) θ s +
              muRate d (k + 1 + 1) θ * (GVal d (k + 1) θ s - GVal d (k + 1 + 1) θ s) := by
          rw [hb]; ring
        rw [halg, hG1_eq, hsec]
        have hG1_nn : 0 ≤ GVal d (k + 1) θ s := hGnext s hs
        have hD1_nn : 0 ≤ GVal d (k + 1) θ s - GVal d (k + 1 + 1) θ s := sub_nonneg.mpr (hDnext s hs)
        have hmu2 : 0 ≤ muRate d (k + 1 + 1) θ := muRate_nonneg_of_base (by omega) hθ1 hbase
        have h2θ : 0 ≤ 1 + (2 - 2 * θ) := by linarith
        exact add_nonneg (add_nonneg hG1_nn (mul_nonneg h2θ hG1_nn)) (mul_nonneg hmu2 hD1_nn)
  refine ⟨?_, ?_⟩
  · intro k hmk hkd t ht
    simpa [Nat.sub_sub_self hkd] using (haux (d - k) (by omega)).1 t ht
  · intro k hmk hkd t ht
    simpa [Nat.sub_sub_self (le_of_lt hkd)] using (haux (d - k) (by omega)).2 t ht
theorem GVal_deriv_nonneg {d m0 : ℕ} {θ : ℝ} (hθ1 : θ ≤ 1) (hbase : 0 ≤ xVal d m0 θ) :
    ∀ k, m0 ≤ k → k < d → ∀ t, 0 ≤ t →
      0 ≤ -(muRate d k θ - ((d - k : ℕ) : ℝ)) * GVal d k θ t +
        (ZVal d (k + 1) θ t + muRate d (k + 1) θ * GVal d (k + 1) θ t) := by
  let G' : ℕ → ℝ → ℝ := fun k t =>
    if k < d then -(muRate d k θ - ((d - k : ℕ) : ℝ)) * GVal d k θ t +
      (ZVal d (k + 1) θ t + muRate d (k + 1) θ * GVal d (k + 1) θ t)
    else 0
  let Z' : ℕ → ℝ → ℝ := fun k t =>
    if k < d then -(muRate d k θ - ((d - k : ℕ) : ℝ)) * ZVal d k θ t + muRate d k θ * ZVal d (k + 1) θ t
    else 0
  have haux : ∀ j, j ≤ d - m0 → ∀ t, 0 ≤ t → 0 ≤ G' (d - j) t := by
    intro j
    induction j with
    | zero => intro _ t _; simp [G']
    | succ j ih =>
      intro hj t ht
      obtain ⟨k, hk⟩ : ∃ k, k = d - (j + 1) := ⟨_, rfl⟩
      have hk_ge : m0 ≤ k := by omega
      have hk_lt : k < d := by omega
      have hsucc : d - j = k + 1 := by omega
      rw [← hk]; rw [hsucc] at ih
      have hG'k : G' k = fun s =>
          -(muRate d k θ - ((d - k : ℕ) : ℝ)) * GVal d k θ s +
            (ZVal d (k + 1) θ s + muRate d (k + 1) θ * GVal d (k + 1) θ s) :=
        funext fun s => by simp [G', hk_lt]
      have hdG : ∀ s, HasDerivAt (G' k)
          (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * G' k s +
            (Z' (k + 1) s + muRate d (k + 1) θ * G' (k + 1) s)) s := by
        intro s
        rw [hG'k]
        have hd1 := (GVal_hasDerivAt hk_lt θ s).const_mul (-(muRate d k θ - ((d - k : ℕ) : ℝ)))
        have hd2 : HasDerivAt (ZVal d (k + 1) θ) (Z' (k + 1) s) s := by
          by_cases hnext : k + 1 < d
          · simpa [Z', hnext] using ZVal_hasDerivAt hnext θ s
          · have hpred : k + 1 = d := by omega
            simpa [Z', hnext, hpred] using ZVal_hasDerivAt_d d θ s
        have hd3 : HasDerivAt (fun x => muRate d (k + 1) θ * GVal d (k + 1) θ x)
            (muRate d (k + 1) θ * G' (k + 1) s) s := by
          by_cases hnext : k + 1 < d
          · simpa [G', hnext] using (GVal_hasDerivAt hnext θ s).const_mul (muRate d (k + 1) θ)
          · have h0 : (fun x => muRate d (k + 1) θ * GVal d (k + 1) θ x) = fun _ => 0 :=
              funext fun x => by rw [GVal_of_ge hnext, mul_zero]
            rw [h0]; simpa [G', hnext] using hasDerivAt_const s (0 : ℝ)
        have hadd : HasDerivAt (fun x => -(muRate d k θ - ((d - k : ℕ) : ℝ)) * GVal d k θ x +
            (ZVal d (k + 1) θ x + muRate d (k + 1) θ * GVal d (k + 1) θ x)) _ s := hd1.add (hd2.add hd3)
        have hval : -(muRate d k θ - ((d - k : ℕ) : ℝ)) *
              (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * GVal d k θ s +
                (ZVal d (k + 1) θ s + muRate d (k + 1) θ * GVal d (k + 1) θ s)) +
            (Z' (k + 1) s + muRate d (k + 1) θ * G' (k + 1) s) =
            -(muRate d k θ - ((d - k : ℕ) : ℝ)) * G' k s +
              (Z' (k + 1) s + muRate d (k + 1) θ * G' (k + 1) s) := by
          simp [G', hk_lt]
        exact hval ▸ hadd
      refine ode_nonneg_of_deriv (g := G' k) (lam := muRate d k θ - ((d - k : ℕ) : ℝ))
        (by rw [hG'k]; simp [GVal_zero, ZVal_zero])
        (fun s _ => hdG s)
        (fun s hs => by
          have heq : (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * G' k s +
              (Z' (k + 1) s + muRate d (k + 1) θ * G' (k + 1) s)) +
              (muRate d k θ - ((d - k : ℕ) : ℝ)) * G' k s =
              Z' (k + 1) s + muRate d (k + 1) θ * G' (k + 1) s := by ring
          rw [heq]
          have hZnn : 0 ≤ Z' (k + 1) s := by
            by_cases hnext : k + 1 < d
            · simpa [Z', hnext] using ZVal_deriv_nonneg hθ1 hbase (k + 1) (by omega) hnext s hs
            · simp [Z', hnext]
          exact add_nonneg hZnn (mul_nonneg (muRate_nonneg_of_base (by omega) hθ1 hbase) (ih (by omega) s hs))) ht
  intro k hmk hkd t ht
  have h := haux (d - k) (by omega) t ht
  simpa [G', hkd, Nat.sub_sub_self (le_of_lt hkd)] using h
theorem ZVal_antitone_theta {d m0 : ℕ} {θ₁ θ₂ : ℝ} (hm0 : m0 < d)
    (hθle : θ₁ ≤ θ₂) (hθ2 : θ₂ ≤ 1) (hbase1 : 0 ≤ xVal d m0 θ₁) :
    (∀ k, m0 ≤ k → k ≤ d → ∀ t, 0 ≤ t → ZVal d k θ₂ t ≤ ZVal d k θ₁ t) ∧
    (∀ k, m0 ≤ k → k ≤ d → ∀ t, 0 ≤ t → GVal d k θ₂ t ≤ GVal d k θ₁ t) := by
  have hθ1 : θ₁ ≤ 1 := le_trans hθle hθ2
  have hc0 : 0 ≤ (d : ℝ) - 1 - (m0 : ℝ) := by
    have hcast : ((m0 + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hm0
    push_cast at hcast; linarith
  have hbase2 : 0 ≤ xVal d m0 θ₂ := by
    unfold xVal at hbase1 ⊢; have := mul_le_mul_of_nonneg_right hθle hc0; linarith
  obtain ⟨hG2_nn, hG2_anti⟩ := GVal_props hθ2 hbase2
  have haux : ∀ j, j ≤ d - m0 →
      (∀ t, 0 ≤ t → ZVal d (d - j) θ₂ t ≤ ZVal d (d - j) θ₁ t) ∧
      (∀ t, 0 ≤ t → GVal d (d - j) θ₂ t ≤ GVal d (d - j) θ₁ t) := by
    intro j
    induction j with
    | zero =>
      intro _; simp only [Nat.sub_zero]
      exact ⟨fun t _ => by simp [ZVal_d], fun t _ => by simp [GVal_of_ge (lt_irrefl d)]⟩
    | succ j ih =>
      intro hj
      obtain ⟨k, hk⟩ : ∃ k, k = d - (j + 1) := ⟨_, rfl⟩
      have hk_ge : m0 ≤ k := by omega
      have hk_lt : k < d := by omega
      have hsucc : d - j = k + 1 := by omega
      rw [← hk]; rw [hsucc] at ih
      obtain ⟨hDF_next, hDG_next⟩ := ih (by omega)
      have hDF : ∀ t, 0 ≤ t → ZVal d k θ₂ t ≤ ZVal d k θ₁ t := by
        intro t ht
        suffices h : 0 ≤ ZVal d k θ₁ t - ZVal d k θ₂ t by linarith
        refine ode_nonneg_of_deriv (g := fun x => ZVal d k θ₁ x - ZVal d k θ₂ x)
          (lam := muRate d k θ₁ - ((d - k : ℕ) : ℝ))
          (by simp only [ZVal_zero, sub_self, le_refl])
          (fun s _ => (ZVal_hasDerivAt hk_lt θ₁ s).sub (ZVal_hasDerivAt hk_lt θ₂ s))
          (fun s hs => ?_) ht
        have halg : ((-(muRate d k θ₁ - ((d - k : ℕ) : ℝ)) * ZVal d k θ₁ s + muRate d k θ₁ * ZVal d (k + 1) θ₁ s) -
            (-(muRate d k θ₂ - ((d - k : ℕ) : ℝ)) * ZVal d k θ₂ s + muRate d k θ₂ * ZVal d (k + 1) θ₂ s)) +
            (muRate d k θ₁ - ((d - k : ℕ) : ℝ)) * (ZVal d k θ₁ s - ZVal d k θ₂ s) =
            muRate d k θ₁ * (ZVal d (k + 1) θ₁ s - ZVal d (k + 1) θ₂ s) +
              (muRate d k θ₂ - muRate d k θ₁) * (ZVal d k θ₂ s - ZVal d (k + 1) θ₂ s) := by ring
        rw [halg, muRate_sub, ← GVal_of_lt hk_lt θ₂ s]
        exact add_nonneg (mul_nonneg (muRate_nonneg_of_base hk_ge hθ1 hbase1) (sub_nonneg.mpr (hDF_next s hs)))
          (mul_nonneg (mul_nonneg (cCoeff_nonneg (le_of_lt hk_lt)) (sub_nonneg.mpr hθle)) (hG2_nn k hk_ge (le_of_lt hk_lt) s hs))
      refine ⟨hDF, ?_⟩
      intro t ht
      suffices h : 0 ≤ GVal d k θ₁ t - GVal d k θ₂ t by linarith
      refine ode_nonneg_of_deriv (g := fun x => GVal d k θ₁ x - GVal d k θ₂ x)
        (lam := muRate d k θ₁ - ((d - k : ℕ) : ℝ))
        (by simp only [GVal_zero, sub_self, le_refl])
        (fun s _ => (GVal_hasDerivAt hk_lt θ₁ s).sub (GVal_hasDerivAt hk_lt θ₂ s))
        (fun s hs => ?_) ht
      have halg : ((-(muRate d k θ₁ - ((d - k : ℕ) : ℝ)) * GVal d k θ₁ s +
            (ZVal d (k + 1) θ₁ s + muRate d (k + 1) θ₁ * GVal d (k + 1) θ₁ s)) -
          (-(muRate d k θ₂ - ((d - k : ℕ) : ℝ)) * GVal d k θ₂ s +
            (ZVal d (k + 1) θ₂ s + muRate d (k + 1) θ₂ * GVal d (k + 1) θ₂ s))) +
          (muRate d k θ₁ - ((d - k : ℕ) : ℝ)) * (GVal d k θ₁ s - GVal d k θ₂ s) =
          (ZVal d (k + 1) θ₁ s - ZVal d (k + 1) θ₂ s) +
            muRate d (k + 1) θ₁ * (GVal d (k + 1) θ₁ s - GVal d (k + 1) θ₂ s) +
            ((muRate d k θ₂ - muRate d k θ₁) * GVal d k θ₂ s -
              (muRate d (k + 1) θ₂ - muRate d (k + 1) θ₁) * GVal d (k + 1) θ₂ s) := by ring
      rw [halg, muRate_sub, muRate_sub]
      have hprod := mul_le_mul (cCoeff_antitone hk_lt) (hG2_anti k hk_ge hk_lt s hs)
        (hG2_nn (k + 1) (by omega) (by omega) s hs) (cCoeff_nonneg (le_of_lt hk_lt))
      have hdiff : 0 ≤ cCoeff d k * (θ₂ - θ₁) * GVal d k θ₂ s -
          cCoeff d (k + 1) * (θ₂ - θ₁) * GVal d (k + 1) θ₂ s := by
        have := mul_le_mul_of_nonneg_right hprod (sub_nonneg.mpr hθle); linarith
      exact add_nonneg (add_nonneg (sub_nonneg.mpr (hDF_next s hs))
        (mul_nonneg (muRate_nonneg_of_base (by omega) hθ1 hbase1) (sub_nonneg.mpr (hDG_next s hs)))) hdiff
  exact ⟨fun k hmk hkd t ht => by simpa [Nat.sub_sub_self hkd] using (haux (d - k) (by omega)).1 t ht,
    fun k hmk hkd t ht => by simpa [Nat.sub_sub_self hkd] using (haux (d - k) (by omega)).2 t ht⟩
lemma cliqueInterp_antitone_theta {d m0 : ℕ} {θ₁ θ₂ : ℝ} (hm0 : m0 < d)
    (hθle : θ₁ ≤ θ₂) (hθ2 : θ₂ ≤ 1) (hbase1 : 0 ≤ xVal d m0 θ₁)
    {k : ℕ} (hmk : m0 ≤ k) (hkd : k ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    cliqueInterp d k θ₂ t ≤ cliqueInterp d k θ₁ t := by
  have h := (ZVal_antitone_theta hm0 hθle hθ2 hbase1).1 k hmk hkd t ht
  exact le_of_mul_le_mul_left h (Real.exp_pos ((d : ℝ) * t))
theorem cliqueInterp_convexOn_theta {d k : ℕ} {θ0 t : ℝ} (hkd : k < d) (ht : 0 ≤ t)
    (hbase0 : 0 ≤ xVal d k θ0) :
    ConvexOn ℝ (Set.Icc θ0 1) (fun θ => cliqueInterp d k θ t) := by
  have hpair : ∀ {θ₁ θ₂ a b : ℝ}, θ₁ ≤ θ₂ → θ₂ ≤ 1 → 0 ≤ xVal d k θ₁ → 0 ≤ a → 0 ≤ b → a + b = 1 →
      ZVal d k (a * θ₁ + b * θ₂) t ≤ a * ZVal d k θ₁ t + b * ZVal d k θ₂ t := by
    intro θ₁ θ₂ a b hθle hθ2 hb1 ha hb hab
    have hb' : b = 1 - a := by linarith
    subst hb'
    obtain ⟨θm, hθm⟩ : ∃ θm, θm = a * θ₁ + (1 - a) * θ₂ := ⟨_, rfl⟩
    rw [← hθm]
    have hθm1 : θ₁ ≤ θm := by
      have e : θm - θ₁ = (1 - a) * (θ₂ - θ₁) := by rw [hθm]; ring
      have := mul_nonneg hb (sub_nonneg.mpr hθle); linarith
    have hθm2 : θm ≤ 1 := by
      have hθ1 : θ₁ ≤ 1 := le_trans hθle hθ2
      have e1 := mul_le_mul_of_nonneg_left hθ1 ha
      have e2 := mul_le_mul_of_nonneg_left hθ2 hb
      rw [hθm]; linarith
    have hc0 : 0 ≤ (d : ℝ) - 1 - (k : ℝ) := by
      have hcast : ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hkd
      push_cast at hcast; linarith
    have hbm : 0 ≤ xVal d k θm := by
      unfold xVal at hb1 ⊢; have := mul_le_mul_of_nonneg_right hθm1 hc0; linarith
    obtain ⟨_, hG_anti⟩ := ZVal_antitone_theta hkd hθle hθ2 hb1
    have haux : ∀ j, j ≤ d - k → ∀ s, 0 ≤ s →
        0 ≤ a * ZVal d (d - j) θ₁ s + (1 - a) * ZVal d (d - j) θ₂ s - ZVal d (d - j) θm s := by
      intro j
      induction j with
      | zero =>
        intro _ s _; simp only [Nat.sub_zero, ZVal_d]; linarith
      | succ j ih =>
        intro hj s hs
        obtain ⟨r, hr⟩ : ∃ r, r = d - (j + 1) := ⟨_, rfl⟩
        have hr_ge : k ≤ r := by omega
        have hr_lt : r < d := by omega
        have hsucc : d - j = r + 1 := by omega
        rw [← hr]; rw [hsucc] at ih
        refine ode_nonneg_of_deriv
          (g := fun x => a * ZVal d r θ₁ x + (1 - a) * ZVal d r θ₂ x - ZVal d r θm x)
          (lam := muRate d r θm - ((d - r : ℕ) : ℝ))
          (by simp only [ZVal_zero]; linarith)
          (fun u _ => (((ZVal_hasDerivAt hr_lt θ₁ u).const_mul a).add
            ((ZVal_hasDerivAt hr_lt θ₂ u).const_mul (1 - a))).sub (ZVal_hasDerivAt hr_lt θm u))
          (fun u hu => ?_) hs
        have hmu_comb : muRate d r θm = a * muRate d r θ₁ + (1 - a) * muRate d r θ₂ := by
          rw [hθm]; unfold muRate xVal; ring
        have halg : (a * (-(muRate d r θ₁ - ((d - r : ℕ) : ℝ)) * ZVal d r θ₁ u + muRate d r θ₁ * ZVal d (r + 1) θ₁ u) +
              (1 - a) * (-(muRate d r θ₂ - ((d - r : ℕ) : ℝ)) * ZVal d r θ₂ u + muRate d r θ₂ * ZVal d (r + 1) θ₂ u) -
              (-(muRate d r θm - ((d - r : ℕ) : ℝ)) * ZVal d r θm u + muRate d r θm * ZVal d (r + 1) θm u)) +
            (muRate d r θm - ((d - r : ℕ) : ℝ)) *
              (a * ZVal d r θ₁ u + (1 - a) * ZVal d r θ₂ u - ZVal d r θm u) =
            muRate d r θm * (a * ZVal d (r + 1) θ₁ u + (1 - a) * ZVal d (r + 1) θ₂ u - ZVal d (r + 1) θm u) +
            a * (1 - a) * (muRate d r θ₂ - muRate d r θ₁) *
              ((ZVal d r θ₁ u - ZVal d (r + 1) θ₁ u) - (ZVal d r θ₂ u - ZVal d (r + 1) θ₂ u)) := by
          rw [hmu_comb]; ring
        rw [halg, muRate_sub, ← GVal_of_lt hr_lt θ₁ u, ← GVal_of_lt hr_lt θ₂ u]
        exact add_nonneg (mul_nonneg (muRate_nonneg_of_base hr_ge hθm2 hbm) (ih (by omega) u hu))
          (mul_nonneg (mul_nonneg (mul_nonneg ha hb) (mul_nonneg (cCoeff_nonneg (le_of_lt hr_lt)) (sub_nonneg.mpr hθle)))
            (sub_nonneg.mpr (hG_anti r hr_ge (le_of_lt hr_lt) u hu)))
    have h := haux (d - k) (by omega) t ht
    rw [Nat.sub_sub_self (le_of_lt hkd)] at h
    linarith
  have hc0 : 0 ≤ (d : ℝ) - 1 - (k : ℝ) := by
    have hcast : ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hkd
    push_cast at hcast; linarith
  have hbθ : ∀ θ ∈ Set.Icc θ0 1, 0 ≤ xVal d k θ := fun θ hθ => by
    unfold xVal at hbase0 ⊢; have := mul_le_mul_of_nonneg_right hθ.1 hc0; linarith
  refine ⟨convex_Icc θ0 1, ?_⟩
  intro θ₁ h₁ θ₂ h₂ a b ha hb hab
  simp only [smul_eq_mul]
  have hz : ZVal d k (a * θ₁ + b * θ₂) t ≤ a * ZVal d k θ₁ t + b * ZVal d k θ₂ t := by
    rcases le_total θ₁ θ₂ with hle | hle
    · exact hpair hle h₂.2 (hbθ θ₁ h₁) ha hb hab
    · have h := hpair hle h₁.2 (hbθ θ₂ h₂) hb ha (by linarith)
      rw [add_comm (b * θ₂), add_comm (b * ZVal d k θ₂ t)] at h
      exact h
  have hmul : Real.exp ((d : ℝ) * t) * cliqueInterp d k (a * θ₁ + b * θ₂) t ≤
      Real.exp ((d : ℝ) * t) * (a * cliqueInterp d k θ₁ t + b * cliqueInterp d k θ₂ t) := by
    unfold ZVal at hz; linarith
  exact le_of_mul_le_mul_left hmul (Real.exp_pos ((d : ℝ) * t))
theorem WVal_props {d m0 : ℕ} {θ : ℝ} (hθ1 : θ ≤ 1) (hbase : 0 ≤ xVal d m0 θ) :
    (∀ k, m0 ≤ k → k ≤ d → ∀ t, 0 ≤ t → 0 ≤ WVal d k θ t) ∧
    (∀ k, m0 ≤ k → k < d → ∀ t, 0 ≤ t → WVal d (k + 1) θ t ≤ WVal d k θ t) := by
  obtain ⟨hG_nn, hG_anti⟩ := GVal_props hθ1 hbase
  have haux : ∀ j, j ≤ d - m0 →
      (∀ t, 0 ≤ t → 0 ≤ WVal d (d - j) θ t) ∧
      (∀ t, 0 ≤ t → WVal d (d - j + 1) θ t ≤ WVal d (d - j) θ t) := by
    intro j
    induction j with
    | zero =>
      intro _; simp only [Nat.sub_zero]
      exact ⟨fun t _ => by simp [WVal_d], fun t _ => by simp [WVal, WValAux]⟩
    | succ j ih =>
      intro hj
      obtain ⟨k, hk⟩ : ∃ k, k = d - (j + 1) := ⟨_, rfl⟩
      have hk_ge : m0 ≤ k := by omega
      have hk_lt : k < d := by omega
      have hsucc : d - j = k + 1 := by omega
      rw [← hk]; rw [hsucc] at ih
      obtain ⟨hWnext, hDWnext⟩ := ih (by omega)
      have hW_nn : ∀ t, 0 ≤ t → 0 ≤ WVal d k θ t := by
        intro t ht
        refine ode_nonneg_of_deriv (g := WVal d k θ) (lam := muRate d k θ - ((d - k : ℕ) : ℝ))
          (by rw [WVal_zero]) (fun s _ => WVal_hasDerivAt hk_lt θ s) (fun s hs => ?_) ht
        have heq : (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * WVal d k θ s +
            (muRate d k θ * WVal d (k + 1) θ s + cCoeff d k * GVal d k θ s)) +
            (muRate d k θ - ((d - k : ℕ) : ℝ)) * WVal d k θ s =
            muRate d k θ * WVal d (k + 1) θ s + cCoeff d k * GVal d k θ s := by ring
        rw [heq]
        exact add_nonneg (mul_nonneg (muRate_nonneg_of_base hk_ge hθ1 hbase) (hWnext s hs))
          (mul_nonneg (cCoeff_nonneg (le_of_lt hk_lt)) (hG_nn k hk_ge (le_of_lt hk_lt) s hs))
      refine ⟨hW_nn, ?_⟩
      intro t ht
      by_cases hpred : k + 1 = d
      · rw [hpred, WVal_d]; exact hW_nn t ht
      · have hk1_lt : k + 1 < d := by omega
        suffices hD : 0 ≤ WVal d k θ t - WVal d (k + 1) θ t by linarith
        refine ode_nonneg_of_deriv (g := fun x => WVal d k θ x - WVal d (k + 1) θ x)
          (lam := muRate d k θ - ((d - k : ℕ) : ℝ))
          (by simp only [WVal_zero, sub_self, le_refl])
          (fun s _ => (WVal_hasDerivAt hk_lt θ s).sub (WVal_hasDerivAt hk1_lt θ s))
          (fun s hs => ?_) ht
        have hb : ((d - k : ℕ) : ℝ) = ((d - (k + 1) : ℕ) : ℝ) + 1 := by
          have : d - k = d - (k + 1) + 1 := by omega
          exact_mod_cast this
        have halg : ((-(muRate d k θ - ((d - k : ℕ) : ℝ)) * WVal d k θ s +
              (muRate d k θ * WVal d (k + 1) θ s + cCoeff d k * GVal d k θ s)) -
            (-(muRate d (k + 1) θ - ((d - (k + 1) : ℕ) : ℝ)) * WVal d (k + 1) θ s +
              (muRate d (k + 1) θ * WVal d (k + 1 + 1) θ s + cCoeff d (k + 1) * GVal d (k + 1) θ s))) +
            (muRate d k θ - ((d - k : ℕ) : ℝ)) * (WVal d k θ s - WVal d (k + 1) θ s) =
            WVal d (k + 1) θ s + muRate d (k + 1) θ * (WVal d (k + 1) θ s - WVal d (k + 1 + 1) θ s) +
              (cCoeff d k * GVal d k θ s - cCoeff d (k + 1) * GVal d (k + 1) θ s) := by
          rw [hb]; ring
        rw [halg]
        have hprod := mul_le_mul (cCoeff_antitone hk_lt) (hG_anti k hk_ge hk_lt s hs)
          (hG_nn (k + 1) (by omega) (by omega) s hs) (cCoeff_nonneg (le_of_lt hk_lt))
        exact add_nonneg (add_nonneg (hWnext s hs)
          (mul_nonneg (muRate_nonneg_of_base (by omega) hθ1 hbase) (sub_nonneg.mpr (hDWnext s hs))))
          (sub_nonneg.mpr hprod)
  exact ⟨fun k hmk hkd t ht => by simpa [Nat.sub_sub_self hkd] using (haux (d - k) (by omega)).1 t ht,
    fun k hmk hkd t ht => by simpa [Nat.sub_sub_self (le_of_lt hkd)] using (haux (d - k) (by omega)).2 t ht⟩
theorem ZVal_tangent_ge {d m0 : ℕ} {θ₀ θ : ℝ} (hm0 : m0 < d)
    (hθ0 : θ₀ ≤ 1) (hθ : θ ≤ 1)
    (hbase0 : 0 ≤ xVal d m0 θ₀) (hbase : 0 ≤ xVal d m0 θ) :
    ∀ k, m0 ≤ k → k ≤ d → ∀ t, 0 ≤ t →
      (θ₀ - θ) * WVal d k θ₀ t ≤ ZVal d k θ t - ZVal d k θ₀ t := by
  have haux : ∀ j, j ≤ d - m0 → ∀ t, 0 ≤ t →
      0 ≤ (ZVal d (d - j) θ t - ZVal d (d - j) θ₀ t) - (θ₀ - θ) * WVal d (d - j) θ₀ t := by
    intro j
    induction j with
    | zero => intro _ t _; simp [ZVal_d, WVal_d]
    | succ j ih =>
      intro hj t ht
      obtain ⟨k, hk⟩ : ∃ k, k = d - (j + 1) := ⟨_, rfl⟩
      have hk_ge : m0 ≤ k := by omega
      have hk_lt : k < d := by omega
      have hsucc : d - j = k + 1 := by omega
      rw [← hk]; rw [hsucc] at ih
      refine ode_nonneg_of_deriv
        (g := fun x => (ZVal d k θ x - ZVal d k θ₀ x) - (θ₀ - θ) * WVal d k θ₀ x)
        (lam := muRate d k θ₀ - ((d - k : ℕ) : ℝ))
        (by simp [ZVal_zero, WVal_zero])
        (fun s _ => ((ZVal_hasDerivAt hk_lt θ s).sub (ZVal_hasDerivAt hk_lt θ₀ s)).sub
          ((WVal_hasDerivAt hk_lt θ₀ s).const_mul (θ₀ - θ)))
        (fun s hs => ?_) ht
      have halg : (((-(muRate d k θ - ((d - k : ℕ) : ℝ)) * ZVal d k θ s + muRate d k θ * ZVal d (k + 1) θ s) -
            (-(muRate d k θ₀ - ((d - k : ℕ) : ℝ)) * ZVal d k θ₀ s + muRate d k θ₀ * ZVal d (k + 1) θ₀ s)) -
            (θ₀ - θ) * (-(muRate d k θ₀ - ((d - k : ℕ) : ℝ)) * WVal d k θ₀ s +
              (muRate d k θ₀ * WVal d (k + 1) θ₀ s + cCoeff d k * GVal d k θ₀ s))) +
          (muRate d k θ₀ - ((d - k : ℕ) : ℝ)) *
            ((ZVal d k θ s - ZVal d k θ₀ s) - (θ₀ - θ) * WVal d k θ₀ s) =
          muRate d k θ₀ * ((ZVal d (k + 1) θ s - ZVal d (k + 1) θ₀ s) - (θ₀ - θ) * WVal d (k + 1) θ₀ s) +
          (muRate d k θ₀ - muRate d k θ) * (ZVal d k θ s - ZVal d (k + 1) θ s) -
          (θ₀ - θ) * cCoeff d k * GVal d k θ₀ s := by ring
      rw [halg, muRate_sub, ← GVal_of_lt hk_lt θ s]
      have hsrc : 0 ≤ cCoeff d k * (θ₀ - θ) * GVal d k θ s - (θ₀ - θ) * cCoeff d k * GVal d k θ₀ s := by
        have hfac : cCoeff d k * (θ₀ - θ) * GVal d k θ s - (θ₀ - θ) * cCoeff d k * GVal d k θ₀ s =
            cCoeff d k * ((θ₀ - θ) * (GVal d k θ s - GVal d k θ₀ s)) := by ring
        rw [hfac]
        refine mul_nonneg (cCoeff_nonneg (le_of_lt hk_lt)) ?_
        rcases le_total θ θ₀ with hle | hle
        · have hGa := (ZVal_antitone_theta hm0 hle hθ0 hbase).2 k hk_ge (le_of_lt hk_lt) s hs
          exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hGa)
        · have hGa := (ZVal_antitone_theta hm0 hle hθ hbase0).2 k hk_ge (le_of_lt hk_lt) s hs
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr hGa)
      have h1 := mul_nonneg (muRate_nonneg_of_base hk_ge hθ0 hbase0) (ih (by omega) s hs)
      linarith
  intro k hmk hkd t ht
  have h := haux (d - k) (by omega) t ht
  rw [Nat.sub_sub_self hkd] at h
  linarith
theorem ZVal_logConvex_k {d m0 : ℕ} {θ : ℝ} (hθ1 : θ ≤ 1) (hbase : 0 ≤ xVal d m0 θ) :
    ∀ k, m0 ≤ k → k + 2 ≤ d → ∀ t, 0 ≤ t →
      ZVal d (k + 1) θ t ^ 2 ≤ ZVal d k θ t * ZVal d (k + 2) θ t := by
  obtain ⟨hG_nn, _⟩ := GVal_props hθ1 hbase
  have haux : ∀ j, j + 2 ≤ d - m0 → ∀ t, 0 ≤ t →
      0 ≤ ZVal d (d - (j + 2)) θ t * ZVal d (d - j) θ t - ZVal d (d - (j + 1)) θ t ^ 2 := by
    intro j
    induction j with
    | zero =>
      intro hj t ht
      obtain ⟨k, hk⟩ : ∃ k, k = d - 2 := ⟨_, rfl⟩
      have hk_ge : m0 ≤ k := by omega
      have hk_lt : k < d := by omega
      have hk1 : d - 1 = k + 1 := by omega
      have hk2 : d = k + 2 := by omega
      have hsec := muRate_second_diff (d := d) (k := k) (by omega) θ
      rw [show k + 1 + 1 = d by omega, muRate_d, sub_zero] at hsec
      simp only [Nat.sub_zero, ZVal_d, mul_one]
      rw [← hk, hk1]
      refine ode_nonneg_of_deriv (g := fun s => ZVal d k θ s - ZVal d (k + 1) θ s ^ 2)
        (lam := muRate d k θ - 2)
        (by simp [ZVal_zero])
        (fun s _ => (ZVal_hasDerivAt hk_lt θ s).sub ((ZVal_hasDerivAt (by omega : k + 1 < d) θ s).pow 2))
        (fun s hs => ?_) ht
      have hb0 : ((d - k : ℕ) : ℝ) = 2 := by
        have h : d - k = 2 := by omega
        exact_mod_cast h
      have hb1 : ((d - (k + 1) : ℕ) : ℝ) = 1 := by
        have h : d - (k + 1) = 1 := by omega
        exact_mod_cast h
      have hzd : ZVal d (k + 1 + 1) θ s = 1 := by rw [show k + 1 + 1 = d by omega, ZVal_d]
      have halg : ((-(muRate d k θ - ((d - k : ℕ) : ℝ)) * ZVal d k θ s + muRate d k θ * ZVal d (k + 1) θ s) -
            (((2 : ℕ) : ℝ) * ZVal d (k + 1) θ s ^ (2 - 1) *
              (-(muRate d (k + 1) θ - ((d - (k + 1) : ℕ) : ℝ)) * ZVal d (k + 1) θ s +
                muRate d (k + 1) θ * ZVal d (k + 1 + 1) θ s))) +
          (muRate d k θ - 2) * (ZVal d k θ s - ZVal d (k + 1) θ s ^ 2) =
          (2 * muRate d (k + 1) θ - muRate d k θ) * ZVal d (k + 1) θ s * (ZVal d (k + 1) θ s - 1) := by
        rw [hb0, hb1, hzd]; norm_num; ring
      rw [halg, hsec]
      have hZ1 := ZVal_ge_one hθ1 hbase (by omega : m0 ≤ k + 1) (by omega) hs
      exact mul_nonneg (mul_nonneg (by linarith) (le_trans zero_le_one hZ1)) (by linarith)
    | succ j ih =>
      intro hj t ht
      obtain ⟨k, hk⟩ : ∃ k, k = d - (j + 3) := ⟨_, rfl⟩
      have hk_ge : m0 ≤ k := by omega
      have hk_lt : k < d := by omega
      have hk1_lt : k + 1 < d := by omega
      have hk2_lt : k + 2 < d := by omega
      have h1 : d - (j + 2) = k + 1 := by omega
      have h2 : d - (j + 1) = k + 2 := by omega
      have h3 : d - j = k + 3 := by omega
      have hsec := muRate_second_diff (d := d) (k := k) (by omega) θ
      have hsec' : 2 * muRate d (k + 1) θ - muRate d k θ - muRate d (k + 2) θ = 2 - 2 * θ := hsec
      rw [show j + 1 + 2 = j + 3 by omega, ← hk, h1, h2]
      rw [h1, h2, h3] at ih
      let p : ℝ → ℝ := fun s =>
        (muRate d k θ - ((d - k : ℕ) : ℝ)) + (muRate d (k + 2) θ - ((d - (k + 2) : ℕ) : ℝ)) -
          muRate d (k + 2) θ * (ZVal d (k + 2) θ s / max 1 (ZVal d (k + 1) θ s))
      have hp_cont : Continuous p :=
        continuous_const.sub (continuous_const.mul ((ZVal_continuous d (k + 2) θ).div
          (continuous_const.max (ZVal_continuous d (k + 1) θ)) fun s =>
            ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))))
      refine ode_nonneg_of_deriv_var
        (g := fun s => ZVal d k θ s * ZVal d (k + 2) θ s - ZVal d (k + 1) θ s ^ 2)
        (p := p) (by simp [ZVal_zero]) hp_cont
        (fun s _ => ((ZVal_hasDerivAt hk_lt θ s).mul (ZVal_hasDerivAt hk2_lt θ s)).sub
          ((ZVal_hasDerivAt hk1_lt θ s).pow 2))
        (fun s hs => ?_) ht
      have hZ1_ge : 1 ≤ ZVal d (k + 1) θ s := ZVal_ge_one hθ1 hbase (by omega) (by omega) hs
      have hZ1_pos : 0 < ZVal d (k + 1) θ s := lt_of_lt_of_le zero_lt_one hZ1_ge
      have hmax : max 1 (ZVal d (k + 1) θ s) = ZVal d (k + 1) θ s := max_eq_right hZ1_ge
      have hb_sum : ((d - k : ℕ) : ℝ) + ((d - (k + 2) : ℕ) : ℝ) = 2 * ((d - (k + 1) : ℕ) : ℝ) := by
        have h : (d - k) + (d - (k + 2)) = 2 * (d - (k + 1)) := by omega
        exact_mod_cast h
      have halg : (((-(muRate d k θ - ((d - k : ℕ) : ℝ)) * ZVal d k θ s + muRate d k θ * ZVal d (k + 1) θ s) *
              ZVal d (k + 2) θ s +
            ZVal d k θ s * (-(muRate d (k + 2) θ - ((d - (k + 2) : ℕ) : ℝ)) * ZVal d (k + 2) θ s +
              muRate d (k + 2) θ * ZVal d (k + 2 + 1) θ s)) -
            (((2 : ℕ) : ℝ) * ZVal d (k + 1) θ s ^ (2 - 1) *
              (-(muRate d (k + 1) θ - ((d - (k + 1) : ℕ) : ℝ)) * ZVal d (k + 1) θ s +
                muRate d (k + 1) θ * ZVal d (k + 1 + 1) θ s))) +
          p s * (ZVal d k θ s * ZVal d (k + 2) θ s - ZVal d (k + 1) θ s ^ 2) =
          muRate d (k + 2) θ * (ZVal d k θ s / ZVal d (k + 1) θ s) *
            (ZVal d (k + 1) θ s * ZVal d (k + 3) θ s - ZVal d (k + 2) θ s ^ 2) +
          (2 * muRate d (k + 1) θ - muRate d k θ - muRate d (k + 2) θ) *
            ZVal d (k + 1) θ s * (ZVal d (k + 1) θ s - ZVal d (k + 2) θ s) := by
        dsimp only [p]
        rw [hmax]
        have hbk : ((d - k : ℕ) : ℝ) = 2 * ((d - (k + 1) : ℕ) : ℝ) - ((d - (k + 2) : ℕ) : ℝ) := by linarith
        have hne : ZVal d (k + 1) θ s ≠ 0 := ne_of_gt hZ1_pos
        rw [hbk]; norm_num; field_simp [hne]; ring
      rw [halg, hsec', ← GVal_of_lt hk1_lt θ s]
      have hZk_nn : 0 ≤ ZVal d k θ s := le_trans zero_le_one (ZVal_ge_one hθ1 hbase hk_ge (le_of_lt hk_lt) hs)
      have hCnext : 0 ≤ ZVal d (k + 1) θ s * ZVal d (k + 3) θ s - ZVal d (k + 2) θ s ^ 2 := ih (by omega) s hs
      have hG1_nn : 0 ≤ GVal d (k + 1) θ s := hG_nn (k + 1) (by omega) (by omega) s hs
      exact add_nonneg
        (mul_nonneg (mul_nonneg (muRate_nonneg_of_base (by omega) hθ1 hbase) (div_nonneg hZk_nn (le_of_lt hZ1_pos))) hCnext)
        (mul_nonneg (mul_nonneg (by linarith) (le_of_lt hZ1_pos)) hG1_nn)
  intro k hmk hk2 t ht
  have h := haux (d - k - 2) (by omega) t ht
  have h0 : d - (d - k - 2 + 2) = k := by omega
  have h1 : d - (d - k - 2 + 1) = k + 1 := by omega
  have h2 : d - (d - k - 2) = k + 2 := by omega
  rw [h0, h1, h2] at h
  linarith
lemma GVal_div_ZVal_antitone_k {d m0 : ℕ} {θ : ℝ} (hθ1 : θ ≤ 1) (hbase : 0 ≤ xVal d m0 θ)
    {k : ℕ} (hmk : m0 ≤ k) (hk2 : k + 2 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    GVal d (k + 1) θ t / ZVal d (k + 1) θ t ≤ GVal d k θ t / ZVal d k θ t := by
  have hZk : 0 < ZVal d k θ t := lt_of_lt_of_le zero_lt_one (ZVal_ge_one hθ1 hbase hmk (by omega) ht)
  have hZk1 : 0 < ZVal d (k + 1) θ t := lt_of_lt_of_le zero_lt_one (ZVal_ge_one hθ1 hbase (by omega) (by omega) ht)
  rw [div_le_div_iff₀ hZk1 hZk, GVal_of_lt (by omega), GVal_of_lt (by omega)]
  have hC := ZVal_logConvex_k hθ1 hbase k hmk hk2 t ht
  nlinarith
lemma BStar_pred (d : ℕ) (θ : ℝ) : BStar d (d - 1) θ = 0 := by
  simp [BStar]
lemma BStar_succ {d k : ℕ} (hk : k + 1 < d) (θ : ℝ) :
    BStar d k θ = ((d - 1 - k : ℕ) : ℝ) / (xVal d k θ * (xVal d k θ - 1)) + BStar d (k + 1) θ := by
  unfold BStar
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < d - 1)]
lemma BStar_nonneg {d m0 k : ℕ} {θ : ℝ} (hmk : m0 ≤ k) (hθ1 : θ ≤ 1)
    (hbase : 1 < xVal d m0 θ) : 0 ≤ BStar d k θ := by
  unfold BStar
  refine Finset.sum_nonneg fun j hj => ?_
  have hj_ge : m0 ≤ j := le_trans hmk (Finset.mem_Ico.mp hj).1
  have hxj : 1 < xVal d j θ := lt_of_lt_of_le hbase (xVal_mono_k hj_ge hθ1)
  exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (by linarith))
theorem WVal_le_x_mul_BStar_mul_GVal {d m0 : ℕ} {θ : ℝ} (hθ1 : θ ≤ 1) (hbase : 1 < xVal d m0 θ) :
    ∀ k, m0 ≤ k → k < d → ∀ t, 0 ≤ t →
      WVal d k θ t ≤ xVal d k θ * BStar d k θ * GVal d k θ t := by
  have hbase0 : 0 ≤ xVal d m0 θ := by linarith
  have haux : ∀ j, j + 1 ≤ d - m0 → ∀ t, 0 ≤ t →
      0 ≤ xVal d (d - (j + 1)) θ * BStar d (d - (j + 1)) θ * GVal d (d - (j + 1)) θ t -
        WVal d (d - (j + 1)) θ t := by
    intro j
    induction j with
    | zero =>
      intro hj t _; rw [BStar_pred, WVal_pred (by omega)]; norm_num
    | succ j ih =>
      intro hj t ht
      obtain ⟨k, hk⟩ : ∃ k, k = d - (j + 2) := ⟨_, rfl⟩
      have hk_ge : m0 ≤ k := by omega
      have hk_lt : k + 1 < d := by omega
      have hsucc : d - (j + 1) = k + 1 := by omega
      rw [show j + 1 + 1 = j + 2 by omega, ← hk]
      rw [hsucc] at ih
      have hxk : 1 < xVal d k θ := lt_of_lt_of_le hbase (xVal_mono_k hk_ge hθ1)
      have hBrec := BStar_succ hk_lt θ
      refine ode_nonneg_of_deriv
        (g := fun s => xVal d k θ * BStar d k θ * GVal d k θ s - WVal d k θ s)
        (lam := muRate d k θ - ((d - k : ℕ) : ℝ))
        (by simp [GVal_zero, WVal_zero])
        (fun s _ => ((GVal_hasDerivAt (by omega : k < d) θ s).const_mul (xVal d k θ * BStar d k θ)).sub
          (WVal_hasDerivAt (by omega : k < d) θ s))
        (fun s hs => ?_) ht
      have hG' := GVal_deriv_nonneg hθ1 hbase0 k hk_ge (by omega) s hs
      have hZ'1 := ZVal_deriv_nonneg hθ1 hbase0 (k + 1) (by omega) hk_lt s hs
      have hZ'1_eq : -(muRate d (k + 1) θ - ((d - (k + 1) : ℕ) : ℝ)) * ZVal d (k + 1) θ s +
          muRate d (k + 1) θ * ZVal d (k + 1 + 1) θ s =
          ((d - (k + 1) : ℕ) : ℝ) * (ZVal d (k + 1) θ s - xVal d (k + 1) θ * GVal d (k + 1) θ s) := by
        rw [GVal_of_lt hk_lt]; unfold muRate; ring
      have hb : ((d - k : ℕ) : ℝ) = ((d - (k + 1) : ℕ) : ℝ) + 1 := by
        have : d - k = d - (k + 1) + 1 := by omega
        exact_mod_cast this
      have hb1_pos : (0 : ℝ) < ((d - (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcast : ((d - 1 - k : ℕ) : ℝ) = (d : ℝ) - 1 - (k : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      have halg : (xVal d k θ * BStar d k θ *
              (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * GVal d k θ s +
                (ZVal d (k + 1) θ s + muRate d (k + 1) θ * GVal d (k + 1) θ s)) -
            (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * WVal d k θ s +
              (muRate d k θ * WVal d (k + 1) θ s + cCoeff d k * GVal d k θ s))) +
          (muRate d k θ - ((d - k : ℕ) : ℝ)) * (xVal d k θ * BStar d k θ * GVal d k θ s - WVal d k θ s) =
          muRate d k θ * (xVal d (k + 1) θ * BStar d (k + 1) θ * GVal d (k + 1) θ s - WVal d (k + 1) θ s) +
          ((d - 1 - k : ℕ) : ℝ) / (xVal d k θ - 1) *
            (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * GVal d k θ s +
              (ZVal d (k + 1) θ s + muRate d (k + 1) θ * GVal d (k + 1) θ s)) +
          xVal d k θ * BStar d (k + 1) θ / ((d - (k + 1) : ℕ) : ℝ) *
            (((d - (k + 1) : ℕ) : ℝ) * (ZVal d (k + 1) θ s - xVal d (k + 1) θ * GVal d (k + 1) θ s)) := by
        rw [hBrec]
        unfold muRate cCoeff
        have hx0 : xVal d k θ ≠ 0 := by linarith
        have hx1 : xVal d k θ - 1 ≠ 0 := by linarith
        have hb1_ne : ((d - (k + 1) : ℕ) : ℝ) ≠ 0 := ne_of_gt hb1_pos
        rw [hb, ← hcast]
        field_simp [hx0, hx1, hb1_ne]
        ring
      rw [halg, ← hZ'1_eq]
      exact add_nonneg (add_nonneg
        (mul_nonneg (muRate_nonneg_of_base hk_ge hθ1 hbase0) (ih (by omega) s hs))
        (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith)) hG'))
        (mul_nonneg (div_nonneg (mul_nonneg (by linarith) (BStar_nonneg (by omega) hθ1 hbase)) (le_of_lt hb1_pos)) hZ'1)
  intro k hmk hkd t ht
  have h := haux (d - k - 1) (by omega) t ht
  rw [show d - (d - k - 1 + 1) = k by omega] at h
  linarith
theorem Q_G_nonneg {d m0 : ℕ} {θ : ℝ} (hθ1 : θ ≤ 1) (hbase : 0 ≤ xVal d m0 θ) :
    ∀ k, m0 ≤ k → k + 2 ≤ d → ∀ t, 0 ≤ t →
      (xVal d k θ - 1) * GVal d k θ t ≤ xVal d (k + 1) θ * GVal d (k + 1) θ t := by
  let QG : ℕ → ℝ → ℝ := fun k t =>
    if k + 2 ≤ d then xVal d (k + 1) θ * GVal d (k + 1) θ t - (xVal d k θ - 1) * GVal d k θ t else 0
  have haux : ∀ j, j + 2 ≤ d - m0 → ∀ t, 0 ≤ t → 0 ≤ QG (d - (j + 2)) t := by
    intro j
    induction j with
    | zero =>
      intro hj t ht
      obtain ⟨k, hk⟩ : ∃ k, k = d - 2 := ⟨_, rfl⟩
      have hk_ge : m0 ≤ k := by omega
      have hk2 : k + 2 ≤ d := by omega
      have hk_lt : k < d := by omega
      have hk1_lt : k + 1 < d := by omega
      rw [← hk]; simp only [QG, hk2, ↓reduceIte]
      refine ode_nonneg_of_deriv
        (g := fun s => xVal d (k + 1) θ * GVal d (k + 1) θ s - (xVal d k θ - 1) * GVal d k θ s)
        (lam := muRate d k θ - ((d - k : ℕ) : ℝ))
        (by simp [GVal_zero])
        (fun s _ => ((GVal_hasDerivAt hk1_lt θ s).const_mul (xVal d (k + 1) θ)).sub
          ((GVal_hasDerivAt hk_lt θ s).const_mul (xVal d k θ - 1)))
        (fun s hs => ?_) ht
      have hZ'1 := ZVal_deriv_nonneg hθ1 hbase (k + 1) (by omega) hk1_lt s hs
      have hZ'1_eq : -(muRate d (k + 1) θ - ((d - (k + 1) : ℕ) : ℝ)) * ZVal d (k + 1) θ s +
          muRate d (k + 1) θ * ZVal d (k + 1 + 1) θ s =
          ((d - (k + 1) : ℕ) : ℝ) * (ZVal d (k + 1) θ s - xVal d (k + 1) θ * GVal d (k + 1) θ s) := by
        rw [GVal_of_lt hk1_lt]; unfold muRate; ring
      have hb0 : ((d - k : ℕ) : ℝ) = 2 := by
        have h : d - k = 2 := by omega
        exact_mod_cast h
      have hb1 : ((d - (k + 1) : ℕ) : ℝ) = 1 := by
        have h : d - (k + 1) = 1 := by omega
        exact_mod_cast h
      have hGd : GVal d (k + 1 + 1) θ s = 0 := GVal_of_ge (by omega) θ s
      have hZdiff : ZVal d (k + 1 + 1) θ s = ZVal d (k + 1) θ s - GVal d (k + 1) θ s := by
        rw [GVal_of_lt hk1_lt]; ring
      have hxdiff : xVal d (k + 1) θ - xVal d k θ = 1 - θ := by unfold xVal; push_cast; ring
      have halg : (xVal d (k + 1) θ * (-(muRate d (k + 1) θ - ((d - (k + 1) : ℕ) : ℝ)) * GVal d (k + 1) θ s +
              (ZVal d (k + 1 + 1) θ s + muRate d (k + 1 + 1) θ * GVal d (k + 1 + 1) θ s)) -
            (xVal d k θ - 1) * (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * GVal d k θ s +
              (ZVal d (k + 1) θ s + muRate d (k + 1) θ * GVal d (k + 1) θ s))) +
          (muRate d k θ - ((d - k : ℕ) : ℝ)) *
            (xVal d (k + 1) θ * GVal d (k + 1) θ s - (xVal d k θ - 1) * GVal d k θ s) =
          (2 - θ) * (((d - (k + 1) : ℕ) : ℝ) * (ZVal d (k + 1) θ s - xVal d (k + 1) θ * GVal d (k + 1) θ s)) := by
        rw [hGd, hZdiff, mul_zero, add_zero]
        unfold muRate
        rw [hb0, hb1]
        have hx1 : xVal d (k + 1) θ = xVal d k θ + (1 - θ) := by linarith
        rw [hx1]; ring
      rw [halg, ← hZ'1_eq]
      exact mul_nonneg (by linarith) hZ'1
    | succ j ih =>
      intro hj t ht
      obtain ⟨k, hk⟩ : ∃ k, k = d - (j + 3) := ⟨_, rfl⟩
      have hk_ge : m0 ≤ k := by omega
      have hk2 : k + 2 ≤ d := by omega
      have hk3 : k + 3 ≤ d := by omega
      have hk_lt : k < d := by omega
      have hk1_lt : k + 1 < d := by omega
      have hsucc : d - (j + 2) = k + 1 := by omega
      rw [show j + 1 + 2 = j + 3 by omega, ← hk]
      rw [hsucc] at ih
      simp only [QG, hk2, ↓reduceIte]
      refine ode_nonneg_of_deriv
        (g := fun s => xVal d (k + 1) θ * GVal d (k + 1) θ s - (xVal d k θ - 1) * GVal d k θ s)
        (lam := muRate d k θ - ((d - k : ℕ) : ℝ))
        (by simp [GVal_zero])
        (fun s _ => ((GVal_hasDerivAt hk1_lt θ s).const_mul (xVal d (k + 1) θ)).sub
          ((GVal_hasDerivAt hk_lt θ s).const_mul (xVal d k θ - 1)))
        (fun s hs => ?_) ht
      have hZ'1 := ZVal_deriv_nonneg hθ1 hbase (k + 1) (by omega) hk1_lt s hs
      have hZ'1_eq : -(muRate d (k + 1) θ - ((d - (k + 1) : ℕ) : ℝ)) * ZVal d (k + 1) θ s +
          muRate d (k + 1) θ * ZVal d (k + 1 + 1) θ s =
          ((d - (k + 1) : ℕ) : ℝ) * (ZVal d (k + 1) θ s - xVal d (k + 1) θ * GVal d (k + 1) θ s) := by
        rw [GVal_of_lt hk1_lt]; unfold muRate; ring
      have hb0 : ((d - k : ℕ) : ℝ) = ((d - (k + 2) : ℕ) : ℝ) + 2 := by
        have h : d - k = d - (k + 2) + 2 := by omega
        exact_mod_cast h
      have hb1 : ((d - (k + 1) : ℕ) : ℝ) = ((d - (k + 2) : ℕ) : ℝ) + 1 := by
        have h : d - (k + 1) = d - (k + 2) + 1 := by omega
        exact_mod_cast h
      have hb1_pos : (0 : ℝ) < ((d - (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hZdiff : ZVal d (k + 1 + 1) θ s = ZVal d (k + 1) θ s - GVal d (k + 1) θ s := by
        rw [GVal_of_lt hk1_lt]; ring
      have hxdiff : xVal d (k + 1) θ = xVal d k θ + (1 - θ) := by unfold xVal; push_cast; ring
      have halg : (xVal d (k + 1) θ * (-(muRate d (k + 1) θ - ((d - (k + 1) : ℕ) : ℝ)) * GVal d (k + 1) θ s +
              (ZVal d (k + 1 + 1) θ s + muRate d (k + 1 + 1) θ * GVal d (k + 1 + 1) θ s)) -
            (xVal d k θ - 1) * (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * GVal d k θ s +
              (ZVal d (k + 1) θ s + muRate d (k + 1) θ * GVal d (k + 1) θ s))) +
          (muRate d k θ - ((d - k : ℕ) : ℝ)) *
            (xVal d (k + 1) θ * GVal d (k + 1) θ s - (xVal d k θ - 1) * GVal d k θ s) =
          xVal d (k + 1) θ * ((d - (k + 2) : ℕ) : ℝ) *
            (xVal d (k + 2) θ * GVal d (k + 2) θ s - (xVal d (k + 1) θ - 1) * GVal d (k + 1) θ s) +
          (2 - θ) / ((d - (k + 1) : ℕ) : ℝ) *
            (((d - (k + 1) : ℕ) : ℝ) * (ZVal d (k + 1) θ s - xVal d (k + 1) θ * GVal d (k + 1) θ s)) := by
        rw [hZdiff]
        unfold muRate
        have hb1_ne : ((d - (k + 1) : ℕ) : ℝ) ≠ 0 := ne_of_gt hb1_pos
        field_simp [hb1_ne]
        rw [hb0, hb1, hxdiff]
        ring
      rw [halg, ← hZ'1_eq]
      have hQnext : 0 ≤ xVal d (k + 2) θ * GVal d (k + 2) θ s - (xVal d (k + 1) θ - 1) * GVal d (k + 1) θ s := by
        have h := ih (by omega) s hs
        simpa [QG, hk3] using h
      exact add_nonneg
        (mul_nonneg (mul_nonneg (xVal_nonneg_of_base (by omega) hθ1 hbase) (Nat.cast_nonneg _)) hQnext)
        (mul_nonneg (div_nonneg (by linarith) (le_of_lt hb1_pos)) hZ'1)
  intro k hmk hk2 t ht
  have h := haux (d - k - 2) (by omega) t ht
  rw [show d - (d - k - 2 + 2) = k by omega] at h
  simp only [QG, hk2, ↓reduceIte] at h
  linarith
lemma sum_max_sub_le (n : ℕ) : ∀ t : ℝ, 0 ≤ t →
    ∑ i ∈ Finset.range n, max (0 : ℝ) (t - (i : ℝ)) ≤ (t + 1 / 2) ^ 2 / 2 := by
  induction n with
  | zero => intro t _; simp; positivity
  | succ n ih =>
    intro t ht
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, sub_zero, max_eq_right ht, Nat.cast_add, Nat.cast_one]
    by_cases ht1 : t < 1
    · have h0 : ∑ k ∈ Finset.range n, max (0 : ℝ) (t - ((k : ℝ) + 1)) = 0 :=
        Finset.sum_eq_zero fun k _ => max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [h0, zero_add]
      nlinarith [sq_nonneg (t - 1 / 2)]
    · have ht1' : 0 ≤ t - 1 := by linarith
      have hshift : ∑ k ∈ Finset.range n, max (0 : ℝ) (t - ((k : ℝ) + 1)) =
          ∑ k ∈ Finset.range n, max (0 : ℝ) ((t - 1) - (k : ℝ)) :=
        Finset.sum_congr rfl fun k _ => by congr 1; ring
      rw [hshift]
      have hih := ih (t - 1) ht1'
      linarith [show (t - 1 + 1 / 2) ^ 2 / 2 + t = (t + 1 / 2) ^ 2 / 2 by ring]
lemma PFactor_pred (d : ℕ) (θ₀ θW : ℝ) : PFactor d (d - 1) θ₀ θW = 1 := by
  simp [PFactor]
lemma PFactor_succ {d k : ℕ} (hk : k + 1 < d) (θ₀ θW : ℝ) :
    PFactor d k θ₀ θW =
      (xVal d k θW * (xVal d k θ₀ - 1)) / (xVal d k θ₀ * (xVal d k θW - 1)) *
      PFactor d (k + 1) θ₀ θW := by
  unfold PFactor
  rw [← Finset.mul_prod_erase (Finset.Ico k (d - 1)) _ (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)]
  congr 1
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext j; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
lemma PFactor_pos_le_one {d m0 k : ℕ} {θ₀ θW : ℝ} (hmk : m0 ≤ k)
    (hθle : θ₀ ≤ θW) (hθW : θW ≤ 1) (hbase : 1 < xVal d m0 θ₀) :
    0 < PFactor d k θ₀ θW ∧ PFactor d k θ₀ θW ≤ 1 := by
  have hθ0 : θ₀ ≤ 1 := le_trans hθle hθW
  unfold PFactor
  constructor
  · refine Finset.prod_pos fun j hj => ?_
    have hj_ge : m0 ≤ j := le_trans hmk (Finset.mem_Ico.mp hj).1
    have hj_lt : j < d - 1 := (Finset.mem_Ico.mp hj).2
    have hxj0 : 1 < xVal d j θ₀ := lt_of_lt_of_le hbase (xVal_mono_k hj_ge hθ0)
    have hxjW : xVal d j θ₀ ≤ xVal d j θW := by
      unfold xVal
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at hcast; nlinarith
    exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  · refine Finset.prod_le_one (fun j hj => ?_) (fun j hj => ?_)
    · have hj_ge : m0 ≤ j := le_trans hmk (Finset.mem_Ico.mp hj).1
      have hj_lt : j < d - 1 := (Finset.mem_Ico.mp hj).2
      have hxj0 : 1 < xVal d j θ₀ := lt_of_lt_of_le hbase (xVal_mono_k hj_ge hθ0)
      have hxjW : xVal d j θ₀ ≤ xVal d j θW := by
        unfold xVal
        have hcast : ((j + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at hcast; nlinarith
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
    · have hj_ge : m0 ≤ j := le_trans hmk (Finset.mem_Ico.mp hj).1
      have hj_lt : j < d - 1 := (Finset.mem_Ico.mp hj).2
      have hxj0 : 1 < xVal d j θ₀ := lt_of_lt_of_le hbase (xVal_mono_k hj_ge hθ0)
      have hxjW : xVal d j θ₀ ≤ xVal d j θW := by
        unfold xVal
        have hcast : ((j + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at hcast; nlinarith
      rw [div_le_one (mul_pos (by linarith) (by linarith))]
      nlinarith
private lemma lemmaA_quad_bound {d b : ℕ} {v t : ℝ}
    (hb3 : 3 ≤ b) (hb_le : b ≤ d - 1)
    (hv_pos : 0 < v) (hv : v ≤ ((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ)))
    (ht_pos : 0 < t) (ht_le : t ≤ ((b - 2 : ℕ) : ℝ)) :
    v * ((d - 1 : ℕ) : ℝ) * (t + 1 / 2) ^ 2 ≤
      (((d - 1 : ℕ) : ℝ) - ((b - 3 : ℕ) : ℝ) * (((b - 2 : ℕ) : ℝ) - t) * v) *
      (((d - 2 : ℕ) : ℝ) - ((b - 3 : ℕ) : ℝ) * (((b - 2 : ℕ) : ℝ) - t) * v) := by
  let B2 : ℝ := ((b - 2 : ℕ) : ℝ)
  let B3 : ℝ := ((b - 3 : ℕ) : ℝ)
  let gq : ℝ → ℝ := fun x =>
    (((d - 1 : ℕ) : ℝ) - B3 * (B2 - x) * v) * (((d - 2 : ℕ) : ℝ) - B3 * (B2 - x) * v) -
      v * ((d - 1 : ℕ) : ℝ) * (x + 1 / 2) ^ 2
  suffices hg : 0 ≤ gq t by dsimp only [gq, B2, B3] at hg; linarith only [hg]
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_pos : 0 < (b : ℝ) * ((b - 1 : ℕ) : ℝ) := mul_pos hb_pos hb1_pos
  have hB2_pos : 0 < B2 := Nat.cast_pos.mpr (by omega)
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hb2 : B2 = (b : ℝ) - 2 := by dsimp only [B2]; rw [Nat.cast_sub (by omega)]; simp
  have hb3' : B3 = (b : ℝ) - 3 := by dsimp only [B3]; rw [Nat.cast_sub hb3]; simp
  have hb3r : (3 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb3
  have hbd : (b : ℝ) ≤ (d : ℝ) - 1 := by
    have h : (b : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hb_le
    rwa [hd1] at h
  have hB3_le : B3 ^ 2 * v ≤ ((d - 1 : ℕ) : ℝ) := by
    have h1 : B3 ^ 2 ≤ (b : ℝ) * ((b - 1 : ℕ) : ℝ) := by
      have ha : B3 ≤ (b : ℝ) := Nat.cast_le.mpr (by omega)
      have hb' : B3 ≤ ((b - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have hnn : 0 ≤ B3 := Nat.cast_nonneg _
      have := mul_le_mul ha hb' hnn (by linarith only [hb_pos])
      linarith only [this, show B3 ^ 2 = B3 * B3 by ring]
    have h2 : B3 ^ 2 * v ≤ B3 ^ 2 * (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    have h3 : B3 ^ 2 * (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) ≤ ((d - 1 : ℕ) : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hprod_pos, mul_comm ((d - 1 : ℕ) : ℝ)]
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt hd1_pos)
    exact le_trans h2 h3
  have hg0 : 0 ≤ gq 0 := by
    dsimp only [gq]
    have hB32_nn : 0 ≤ B3 * B2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hB2_pos)
    have h1 : ((d - 1 : ℕ) : ℝ) - B3 * B2 * (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) ≤
        ((d - 1 : ℕ) : ℝ) - B3 * (B2 - 0) * v := by
      have := mul_le_mul_of_nonneg_left hv hB32_nn; linarith only [this]
    have h2 : ((d - 2 : ℕ) : ℝ) - B3 * B2 * (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) ≤
        ((d - 2 : ℕ) : ℝ) - B3 * (B2 - 0) * v := by
      have := mul_le_mul_of_nonneg_left hv hB32_nn; linarith only [this]
    have h2pos : 0 ≤ ((d - 2 : ℕ) : ℝ) - B3 * B2 * (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) := by
      rw [sub_nonneg, mul_div_assoc', div_le_iff₀ hprod_pos, hd1, hd2, hb1, hb2, hb3']
      have ha : (4 * (b : ℝ) - 6) * (b : ℝ) ≤ (4 * (b : ℝ) - 6) * ((d : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hbd (by linarith only [hb3r])
      have hb' : (b : ℝ) * ((b : ℝ) - 1) ≤ (4 * (b : ℝ) - 6) * (b : ℝ) := by
        have := mul_nonneg (by linarith only [hb3r] : (0 : ℝ) ≤ (b : ℝ))
          (by linarith only [hb3r] : (0 : ℝ) ≤ 3 * (b : ℝ) - 5)
        linarith only [this, show (4 * (b : ℝ) - 6) * (b : ℝ) - (b : ℝ) * ((b : ℝ) - 1) =
          (b : ℝ) * (3 * (b : ℝ) - 5) by ring]
      linarith only [ha, hb', show ((d : ℝ) - 2) * ((b : ℝ) * ((b : ℝ) - 1)) - ((b : ℝ) - 3) * ((b : ℝ) - 2) * ((d : ℝ) - 1) =
        (4 * (b : ℝ) - 6) * ((d : ℝ) - 1) - (b : ℝ) * ((b : ℝ) - 1) by ring]
    have h1pos : 0 ≤ ((d - 1 : ℕ) : ℝ) - B3 * B2 * (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) := by
      have hle : ((d - 2 : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      linarith only [h2pos, hle]
    have hprod_ge := mul_le_mul h1 h2 h2pos (le_trans h1pos h1)
    have hsub_le : v * ((d - 1 : ℕ) : ℝ) * (0 + 1 / 2) ^ 2 ≤
        (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) * ((d - 1 : ℕ) : ℝ) * (1 / 4) := by
      have hsq : (0 + 1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
      rw [hsq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (le_of_lt hd1_pos)) (by norm_num)
    suffices hend0 : (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) * ((d - 1 : ℕ) : ℝ) * (1 / 4) ≤
        (((d - 1 : ℕ) : ℝ) - B3 * B2 * (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ)))) *
        (((d - 2 : ℕ) : ℝ) - B3 * B2 * (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ)))) by
      linarith only [hprod_ge, hsub_le, hend0]
    have hden_ne : (b : ℝ) * ((b - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hprod_pos
    have hmul4 : 0 ≤ 4 * ((b : ℝ) * ((b - 1 : ℕ) : ℝ)) ^ 2 *
        ((((d - 1 : ℕ) : ℝ) - B3 * B2 * (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ)))) *
         (((d - 2 : ℕ) : ℝ) - B3 * B2 * (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ)))) -
         (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) * ((d - 1 : ℕ) : ℝ) * (1 / 4)) := by
      have heq : 4 * ((b : ℝ) * ((b - 1 : ℕ) : ℝ)) ^ 2 *
          ((((d - 1 : ℕ) : ℝ) - B3 * B2 * (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ)))) *
           (((d - 2 : ℕ) : ℝ) - B3 * B2 * (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ)))) -
           (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) * ((d - 1 : ℕ) : ℝ) * (1 / 4)) =
          ((d : ℝ) - 1) * ((63 * (b : ℝ) ^ 2 - 191 * (b : ℝ) + 144) * ((d : ℝ) - 1) -
            (16 * (b : ℝ) - 24) * (b : ℝ) * ((b : ℝ) - 1)) := by
        field_simp [hden_ne]; rw [hd1, hd2, hb1, hb2, hb3']; ring
      rw [heq]
      refine mul_nonneg (by linarith only [hb3r, hbd]) ?_
      have hcoeff : 0 ≤ 63 * (b : ℝ) ^ 2 - 191 * (b : ℝ) + 144 := by
        have hsq := sq_nonneg ((b : ℝ) - 3)
        linarith only [hsq, hb3r, show 63 * (b : ℝ) ^ 2 - 191 * (b : ℝ) + 144 =
          63 * ((b : ℝ) - 3) ^ 2 + 187 * ((b : ℝ) - 3) + 138 by ring]
      have hstep : (63 * (b : ℝ) ^ 2 - 191 * (b : ℝ) + 144) * (b : ℝ) ≤
          (63 * (b : ℝ) ^ 2 - 191 * (b : ℝ) + 144) * ((d : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hbd hcoeff
      have hpoly : (16 * (b : ℝ) - 24) * (b : ℝ) * ((b : ℝ) - 1) ≤
          (63 * (b : ℝ) ^ 2 - 191 * (b : ℝ) + 144) * (b : ℝ) := by
        have hsq := sq_nonneg ((b : ℝ) - 3)
        have h1 : 0 ≤ 47 * ((b : ℝ) - 3) ^ 2 + 131 * ((b : ℝ) - 3) + 90 := by linarith only [hsq, hb3r]
        have h2 := mul_nonneg h1 (by linarith only [hb3r] : (0 : ℝ) ≤ (b : ℝ))
        linarith only [h2, show (63 * (b : ℝ) ^ 2 - 191 * (b : ℝ) + 144) * (b : ℝ) -
          (16 * (b : ℝ) - 24) * (b : ℝ) * ((b : ℝ) - 1) =
          (47 * ((b : ℝ) - 3) ^ 2 + 131 * ((b : ℝ) - 3) + 90) * (b : ℝ) by ring]
      linarith only [hstep, hpoly]
    have hpos4 : 0 < 4 * ((b : ℝ) * ((b - 1 : ℕ) : ℝ)) ^ 2 := by positivity
    have hge := nonneg_of_mul_nonneg_right hmul4 hpos4
    linarith only [hge]
  have hgB2 : 0 ≤ gq B2 := by
    dsimp only [gq]
    simp only [sub_self, mul_zero, zero_mul, sub_zero]
    have hle : v * ((d - 1 : ℕ) : ℝ) * (B2 + 1 / 2) ^ 2 ≤
        (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) * ((d - 1 : ℕ) : ℝ) * (B2 + 1 / 2) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (le_of_lt hd1_pos)) (sq_nonneg _)
    suffices hend : (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) * ((d - 1 : ℕ) : ℝ) * (B2 + 1 / 2) ^ 2 ≤
        ((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) by linarith only [hle, hend]
    rw [show (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) * ((d - 1 : ℕ) : ℝ) * (B2 + 1 / 2) ^ 2 =
      ((d - 1 : ℕ) : ℝ) * ((((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) * (B2 + 1 / 2) ^ 2) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hd1_pos)
    rw [div_mul_eq_mul_div, div_le_iff₀ hprod_pos, hd1, hd2, hb1, hb2]
    have h1 : (8 * (b : ℝ) - 9) * (b : ℝ) ≤ (8 * (b : ℝ) - 9) * ((d : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hbd (by linarith only [hb3r])
    have h2 : 4 * (b : ℝ) * ((b : ℝ) - 1) ≤ (8 * (b : ℝ) - 9) * (b : ℝ) := by
      have := mul_nonneg (by linarith only [hb3r] : (0 : ℝ) ≤ (b : ℝ))
        (by linarith only [hb3r] : (0 : ℝ) ≤ 4 * (b : ℝ) - 5)
      linarith only [this, show (8 * (b : ℝ) - 9) * (b : ℝ) - 4 * (b : ℝ) * ((b : ℝ) - 1) =
        (b : ℝ) * (4 * (b : ℝ) - 5) by ring]
    linarith only [h1, h2, show 4 * (((d : ℝ) - 2) * ((b : ℝ) * ((b : ℝ) - 1)) - ((d : ℝ) - 1) * (((b : ℝ) - 2) + 1 / 2) ^ 2) =
      (8 * (b : ℝ) - 9) * ((d : ℝ) - 1) - 4 * (b : ℝ) * ((b : ℝ) - 1) by ring]
  have hconc : ((B2 - t) / B2) * gq 0 + (t / B2) * gq B2 ≤ gq t := by
    have hdiff : gq t - (((B2 - t) / B2) * gq 0 + (t / B2) * gq B2) =
        v * (((d - 1 : ℕ) : ℝ) - B3 ^ 2 * v) * t * (B2 - t) := by
      dsimp only [gq]
      field_simp [ne_of_gt hB2_pos]
      ring
    have hnn : 0 ≤ v * (((d - 1 : ℕ) : ℝ) - B3 ^ 2 * v) * t * (B2 - t) :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hv_pos) (by linarith only [hB3_le])) (le_of_lt ht_pos))
        (by dsimp only [B2]; linarith only [ht_le])
    linarith only [hdiff, hnn]
  exact le_trans (add_nonneg (mul_nonneg (div_nonneg (by dsimp only [B2]; linarith only [ht_le]) (le_of_lt hB2_pos)) hg0)
    (mul_nonneg (div_nonneg (le_of_lt ht_pos) (le_of_lt hB2_pos)) hgB2)) hconc
private lemma lemmaA_sum_bound {d m k : ℕ} {θ₀ θW : ℝ}
    (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d) (hk1 : m + 1 ≤ k)
    (hθle : θ₀ ≤ θW) (hθW : θW ≤ 1)
    (hv : θW - θ₀ ≤ ((d - 1 : ℕ) : ℝ) / (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ))) :
    ∑ j ∈ Finset.Ico k (d - 2),
      max 0 (xVal d j θW - xVal d (j + 1) θ₀) / (xVal d j θW * (xVal d (j + 1) θ₀ - 1)) ≤
      1 / ((d - 1 : ℕ) : ℝ) := by
  let b : ℕ := d - m
  let u : ℝ := 1 - θ₀
  let v : ℝ := θW - θ₀
  have hu_ge_v : v ≤ u := by dsimp only [u, v]; linarith only [hθW]
  have hv_nn : 0 ≤ v := sub_nonneg.mpr hθle
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hv0 : v = 0
  · have hzero : ∀ j ∈ Finset.Ico k (d - 2), max 0 (xVal d j θW - xVal d (j + 1) θ₀) = 0 := by
      intro j _
      have heq : xVal d j θW - xVal d (j + 1) θ₀ = ((d : ℝ) - 1 - (j : ℝ)) * v - u := by
        unfold xVal; dsimp only [u, v]; push_cast; ring
      rw [heq, hv0, mul_zero, zero_sub]
      exact max_eq_left (by linarith only [hu_ge_v, hv_nn])
    rw [Finset.sum_eq_zero (fun j hj => by rw [hzero j hj, zero_div])]
    exact div_nonneg zero_le_one (le_of_lt hd1_pos)
  have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv0)
  let t : ℝ := ((b - 2 : ℕ) : ℝ) - u / v
  by_cases ht_neg : t ≤ 0
  · have hzero : ∀ j ∈ Finset.Ico k (d - 2), max 0 (xVal d j θW - xVal d (j + 1) θ₀) = 0 := by
      intro j hj
      have hj_ge : m + 1 ≤ j := le_trans hk1 (Finset.mem_Ico.mp hj).1
      have hj_lt : j < d - 2 := (Finset.mem_Ico.mp hj).2
      have hj_le : (d : ℝ) - 1 - (j : ℝ) ≤ ((b - 2 : ℕ) : ℝ) := by
        have hnat : d - 1 - j ≤ b - 2 := by omega
        have hcast : ((d - 1 - j : ℕ) : ℝ) ≤ ((b - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hcast
        push_cast at hcast; linarith only [hcast]
      have heq : xVal d j θW - xVal d (j + 1) θ₀ = v * (((d : ℝ) - 1 - (j : ℝ)) - u / v) := by
        have hv_ne : v ≠ 0 := ne_of_gt hv_pos
        have h1 : xVal d j θW - xVal d (j + 1) θ₀ = ((d : ℝ) - 1 - (j : ℝ)) * v - u := by
          unfold xVal; dsimp only [u, v]; push_cast; ring
        rw [h1]; field_simp [hv_ne]
      rw [heq]
      exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hv_pos) (by dsimp only [t] at ht_neg; linarith only [hj_le, ht_neg]))
    rw [Finset.sum_eq_zero (fun j hj => by rw [hzero j hj, zero_div])]
    exact div_nonneg zero_le_one (le_of_lt hd1_pos)
  have ht_pos : 0 < t := lt_of_not_ge ht_neg
  have ht_le : t ≤ ((b - 2 : ℕ) : ℝ) - 1 := by
    have h1 : 1 ≤ u / v := (one_le_div hv_pos).mpr hu_ge_v
    dsimp only [t]; linarith only [h1]
  have hb3 : 3 ≤ b := by omega
  have hb_le : b ≤ d - 1 := by omega
  let D1 : ℝ := ((d - 1 : ℕ) : ℝ) - ((b - 3 : ℕ) : ℝ) * (((b - 2 : ℕ) : ℝ) - t) * v
  let D2 : ℝ := ((d - 2 : ℕ) : ℝ) - ((b - 3 : ℕ) : ℝ) * (((b - 2 : ℕ) : ℝ) - t) * v
  have hD2_pos : 0 < D2 := by
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hprod_pos : 0 < (b : ℝ) * ((b - 1 : ℕ) : ℝ) := mul_pos hb_pos hb1_pos
    have hrem_le : ((b - 2 : ℕ) : ℝ) - t ≤ ((b - 2 : ℕ) : ℝ) := by linarith only [ht_pos]
    have hterm : ((b - 3 : ℕ) : ℝ) * (((b - 2 : ℕ) : ℝ) - t) * v ≤
        ((b - 3 : ℕ) : ℝ) * ((b - 2 : ℕ) : ℝ) * (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrem_le (Nat.cast_nonneg _)) hv hv_nn
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hstrict : ((b - 3 : ℕ) : ℝ) * ((b - 2 : ℕ) : ℝ) * (((d - 1 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) <
        ((d - 2 : ℕ) : ℝ) := by
      rw [mul_div_assoc', div_lt_iff₀ hprod_pos]
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
      have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hb2 : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
      have hb3' : ((b - 3 : ℕ) : ℝ) = (b : ℝ) - 3 := by rw [Nat.cast_sub hb3]; simp
      have hbd : (b : ℝ) ≤ (d : ℝ) - 1 := by
        have h : (b : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hb_le
        rwa [hd1] at h
      have hb3r : (3 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb3
      rw [hd1, hd2, hb1, hb2, hb3']
      have h1 : (4 * (b : ℝ) - 6) * (b : ℝ) ≤ (4 * (b : ℝ) - 6) * ((d : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hbd (by linarith only [hb3r])
      have h2 : (b : ℝ) * ((b : ℝ) - 1) < (4 * (b : ℝ) - 6) * (b : ℝ) := by
        have hpos := mul_pos (by linarith only [hb3r] : (0 : ℝ) < (b : ℝ))
          (by linarith only [hb3r] : (0 : ℝ) < 3 * (b : ℝ) - 5)
        linarith only [hpos, show (4 * (b : ℝ) - 6) * (b : ℝ) - (b : ℝ) * ((b : ℝ) - 1) =
          (b : ℝ) * (3 * (b : ℝ) - 5) by ring]
      linarith only [h1, h2, show ((d : ℝ) - 2) * ((b : ℝ) * ((b : ℝ) - 1)) - ((b : ℝ) - 3) * ((b : ℝ) - 2) * ((d : ℝ) - 1) =
        (4 * (b : ℝ) - 6) * ((d : ℝ) - 1) - (b : ℝ) * ((b : ℝ) - 1) by ring]
    dsimp only [D2]; linarith only [hterm, hstrict]
  have hD1_pos : 0 < D1 := by
    have hlt : ((d - 2 : ℕ) : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
    dsimp only [D1, D2] at hD2_pos ⊢; linarith only [hlt, hD2_pos]
  have hv_ne : v ≠ 0 := ne_of_gt hv_pos
  have hu_eq : u = (((b - 2 : ℕ) : ℝ) - t) * v := by dsimp only [t]; field_simp [hv_ne]; ring
  have hb2_succ : ((b - 2 : ℕ) : ℝ) = ((b - 3 : ℕ) : ℝ) + 1 := by
    have h : b - 2 = b - 3 + 1 := by omega
    exact_mod_cast h
  have hterm_le : ∀ j ∈ Finset.Ico k (d - 2),
      max 0 (xVal d j θW - xVal d (j + 1) θ₀) / (xVal d j θW * (xVal d (j + 1) θ₀ - 1)) ≤
      v * max 0 (t - ((j - (m + 1) : ℕ) : ℝ)) / (D1 * D2) := by
    intro j hj
    have hj_ge : m + 1 ≤ j := le_trans hk1 (Finset.mem_Ico.mp hj).1
    have hj_lt : j < d - 2 := (Finset.mem_Ico.mp hj).2
    have hr_eq : (d : ℝ) - 1 - (j : ℝ) = ((b - 2 : ℕ) : ℝ) - ((j - (m + 1) : ℕ) : ℝ) := by
      have hnat : (d - 1 - j) + (j - (m + 1)) = b - 2 := by omega
      have hcast : ((d - 1 - j : ℕ) : ℝ) + ((j - (m + 1) : ℕ) : ℝ) = ((b - 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hcast
      push_cast at hcast; linarith only [hcast]
    have hnum_eq : max 0 (xVal d j θW - xVal d (j + 1) θ₀) =
        v * max 0 (t - ((j - (m + 1) : ℕ) : ℝ)) := by
      have heq : xVal d j θW - xVal d (j + 1) θ₀ = v * (t - ((j - (m + 1) : ℕ) : ℝ)) := by
        have h1 : xVal d j θW - xVal d (j + 1) θ₀ = ((d : ℝ) - 1 - (j : ℝ)) * v - u := by
          unfold xVal; dsimp only [u, v]; push_cast; ring
        rw [h1, hr_eq]; dsimp only [t]; field_simp [hv_ne]; ring
      rw [heq]
      rcases le_total 0 (t - ((j - (m + 1) : ℕ) : ℝ)) with h | h
      · rw [max_eq_right h, max_eq_right (mul_nonneg (le_of_lt hv_pos) h)]
      · rw [max_eq_left h, mul_zero, max_eq_left (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hv_pos) h)]
    rw [hnum_eq]
    have hden1 : D1 ≤ xVal d j θW := by
      have hxjW : xVal d j θW = ((d - 1 : ℕ) : ℝ) - ((d : ℝ) - 1 - (j : ℝ)) * (u - v) := by
        unfold xVal; dsimp only [u, v]
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hr_le : (d : ℝ) - 1 - (j : ℝ) ≤ ((b - 2 : ℕ) : ℝ) := by
        linarith only [hr_eq, Nat.cast_nonneg (α := ℝ) (j - (m + 1))]
      have hprod_le : ((b - 2 : ℕ) : ℝ) * (u - v) ≤ ((b - 3 : ℕ) : ℝ) * (((b - 2 : ℕ) : ℝ) - t) * v := by
        rw [hu_eq, hb2_succ]
        have h2 := mul_nonneg (le_of_lt ht_pos) (le_of_lt hv_pos)
        linarith only [h2, show ((b - 3 : ℕ) : ℝ) * (((b - 3 : ℕ) : ℝ) + 1 - t) * v -
          (((b - 3 : ℕ) : ℝ) + 1) * ((((b - 3 : ℕ) : ℝ) + 1 - t) * v - v) = t * v by ring]
      have hmul_le : ((d : ℝ) - 1 - (j : ℝ)) * (u - v) ≤ ((b - 2 : ℕ) : ℝ) * (u - v) :=
        mul_le_mul_of_nonneg_right hr_le (sub_nonneg.mpr hu_ge_v)
      dsimp only [D1]; linarith only [hxjW, hmul_le, hprod_le]
    have hden2 : D2 ≤ xVal d (j + 1) θ₀ - 1 := by
      have hxj1 : xVal d (j + 1) θ₀ - 1 = ((d - 2 : ℕ) : ℝ) - ((d : ℝ) - 1 - ((j + 1 : ℕ) : ℝ)) * u := by
        unfold xVal; dsimp only [u]
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hr_le : (d : ℝ) - 1 - ((j + 1 : ℕ) : ℝ) ≤ ((b - 3 : ℕ) : ℝ) := by
        push_cast; linarith only [hr_eq, hb2_succ, Nat.cast_nonneg (α := ℝ) (j - (m + 1))]
      have hmul_le : ((d : ℝ) - 1 - ((j + 1 : ℕ) : ℝ)) * u ≤ ((b - 3 : ℕ) : ℝ) * u :=
        mul_le_mul_of_nonneg_right hr_le (le_trans hv_nn hu_ge_v)
      rw [hxj1, hu_eq] at *; dsimp only [D2]; linarith only [hmul_le]
    exact div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hv_pos) (le_max_left _ _))
      (mul_pos hD1_pos hD2_pos) (mul_le_mul hden1 hden2 (le_of_lt hD2_pos) (le_trans (le_of_lt hD1_pos) hden1))
  have hsum1 : ∑ j ∈ Finset.Ico k (d - 2),
      max 0 (xVal d j θW - xVal d (j + 1) θ₀) / (xVal d j θW * (xVal d (j + 1) θ₀ - 1)) ≤
      v * ((t + 1 / 2) ^ 2 / 2) / (D1 * D2) := by
    calc ∑ j ∈ Finset.Ico k (d - 2),
          max 0 (xVal d j θW - xVal d (j + 1) θ₀) / (xVal d j θW * (xVal d (j + 1) θ₀ - 1))
        ≤ ∑ j ∈ Finset.Ico k (d - 2), v * max 0 (t - ((j - (m + 1) : ℕ) : ℝ)) / (D1 * D2) :=
          Finset.sum_le_sum hterm_le
      _ ≤ ∑ j ∈ Finset.Ico (m + 1) (d - 2), v * max 0 (t - ((j - (m + 1) : ℕ) : ℝ)) / (D1 * D2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hk1)
            (fun _ _ _ => div_nonneg (mul_nonneg (le_of_lt hv_pos) (le_max_left _ _)) (le_of_lt (mul_pos hD1_pos hD2_pos)))
      _ = v * (∑ i ∈ Finset.range (b - 3), max (0 : ℝ) (t - (i : ℝ))) / (D1 * D2) := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
          congr 2
          refine Finset.sum_bij (fun j _ => j - (m + 1)) (fun j hj => by simp only [Finset.mem_range]; have := Finset.mem_Ico.mp hj; omega)
            (fun j₁ h₁ j₂ h₂ h => by have := Finset.mem_Ico.mp h₁; have := Finset.mem_Ico.mp h₂; omega)
            (fun i hi => ⟨i + (m + 1), Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
            (fun _ _ => rfl)
      _ ≤ v * ((t + 1 / 2) ^ 2 / 2) / (D1 * D2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_max_sub_le (b - 3) t (le_of_lt ht_pos)) (le_of_lt hv_pos))
            (le_of_lt (mul_pos hD1_pos hD2_pos))
  refine le_trans hsum1 ?_
  rw [div_le_div_iff₀ (mul_pos hD1_pos hD2_pos) hd1_pos, one_mul]
  have hquad := lemmaA_quad_bound hb3 hb_le hv_pos hv ht_pos (by linarith only [ht_le])
  have hnn : 0 ≤ v * ((d - 1 : ℕ) : ℝ) * (t + 1 / 2) ^ 2 := by positivity
  dsimp only [D1, D2]; linarith only [hquad, hnn]
theorem lemmaA_coeff_le_one {d m k : ℕ} {θ₀ θW : ℝ}
    (hd4 : 4 ≤ d) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hk1 : m + 1 ≤ k) (hkd : k ≤ d - 1)
    (hθle : θ₀ ≤ θW) (hθW : θW ≤ 1)
    (hbase : 1 < xVal d (m + 1) θ₀)
    (hv : θW - θ₀ ≤ ((d - 1 : ℕ) : ℝ) / (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ))) :
    (1 - PFactor d k θ₀ θW) * xVal d k θ₀ ≤ 1 := by
  by_cases hpred : k = d - 1
  · subst hpred; rw [PFactor_pred]; norm_num
  have hk_lt : k < d - 1 := lt_of_le_of_ne hkd hpred
  have hθ0 : θ₀ ≤ 1 := le_trans hθle hθW
  have hxk0 : 1 < xVal d k θ₀ := lt_of_lt_of_le hbase (xVal_mono_k hk1 hθ0)
  have hPpos := (PFactor_pos_le_one (m0 := m + 1) hk1 hθle hθW hbase).1
  suffices hM : (xVal d k θ₀ - 1) / xVal d k θ₀ / PFactor d k θ₀ θW ≤ 1 by
    have h1 : (xVal d k θ₀ - 1) / xVal d k θ₀ ≤ PFactor d k θ₀ θW := (div_le_one hPpos).mp hM
    have h2 : xVal d k θ₀ - 1 ≤ PFactor d k θ₀ θW * xVal d k θ₀ := (div_le_iff₀ (by linarith)).mp h1
    linarith
  have hM_eq : (xVal d k θ₀ - 1) / xVal d k θ₀ / PFactor d k θ₀ θW =
      (1 - 1 / xVal d (d - 2) θW) *
        ∏ j ∈ Finset.Ico k (d - 2),
          (1 + (xVal d j θW - xVal d (j + 1) θ₀) / (xVal d j θW * (xVal d (j + 1) θ₀ - 1))) := by
    have htele : ∀ r, m + 1 ≤ r → r ≤ d - 2 →
        (xVal d r θ₀ - 1) / xVal d r θ₀ / PFactor d r θ₀ θW =
        (1 - 1 / xVal d (d - 2) θW) *
          ∏ j ∈ Finset.Ico r (d - 2),
            (1 + (xVal d j θW - xVal d (j + 1) θ₀) / (xVal d j θW * (xVal d (j + 1) θ₀ - 1))) := by
      have haux : ∀ n, n ≤ d - 2 - (m + 1) →
          let r := d - 2 - n
          (xVal d r θ₀ - 1) / xVal d r θ₀ / PFactor d r θ₀ θW =
          (1 - 1 / xVal d (d - 2) θW) *
            ∏ j ∈ Finset.Ico r (d - 2),
              (1 + (xVal d j θW - xVal d (j + 1) θ₀) / (xVal d j θW * (xVal d (j + 1) θ₀ - 1))) := by
        intro n
        induction n with
        | zero =>
          intro _
          simp only [Nat.sub_zero, Finset.Ico_self, Finset.prod_empty, mul_one]
          rw [PFactor_succ (by omega : d - 2 + 1 < d), show d - 2 + 1 = d - 1 by omega, PFactor_pred, mul_one]
          have hxr0 : 1 < xVal d (d - 2) θ₀ := lt_of_lt_of_le hbase (xVal_mono_k (by omega) hθ0)
          have hxrW : xVal d (d - 2) θ₀ ≤ xVal d (d - 2) θW := by
            unfold xVal; have : ((d - 2 + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
            push_cast at this; nlinarith
          have hne1 : xVal d (d - 2) θ₀ ≠ 0 := by linarith
          have hne2 : xVal d (d - 2) θ₀ - 1 ≠ 0 := by linarith
          have hne3 : xVal d (d - 2) θW ≠ 0 := by linarith
          have hne4 : xVal d (d - 2) θW - 1 ≠ 0 := by linarith
          field_simp [hne1, hne2, hne3, hne4]
        | succ n ih =>
          intro hn
          dsimp only
          obtain ⟨r, hr⟩ : ∃ r, r = d - 2 - (n + 1) := ⟨_, rfl⟩
          have hr_lt : r < d - 2 := by omega
          have hr_ge : m + 1 ≤ r := by omega
          have hsucc : d - 2 - n = r + 1 := by omega
          rw [← hr]
          have hih := ih (by omega)
          dsimp only at hih; rw [hsucc] at hih
          rw [← Finset.mul_prod_erase (Finset.Ico r (d - 2)) _ (Finset.mem_Ico.mpr ⟨le_rfl, hr_lt⟩)]
          have hIco : (Finset.Ico r (d - 2)).erase r = Finset.Ico (r + 1) (d - 2) := by
            ext j; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
          rw [hIco, mul_left_comm, ← hih, PFactor_succ (by omega : r + 1 < d)]
          have hxr0 : 1 < xVal d r θ₀ := lt_of_lt_of_le hbase (xVal_mono_k hr_ge hθ0)
          have hxr1 : 1 < xVal d (r + 1) θ₀ := lt_of_lt_of_le hbase (xVal_mono_k (by omega) hθ0)
          have hxrW : xVal d r θ₀ ≤ xVal d r θW := by
            unfold xVal; have : ((r + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
            push_cast at this; nlinarith
          have hP1 : PFactor d (r + 1) θ₀ θW ≠ 0 := ne_of_gt (PFactor_pos_le_one (m0 := m + 1) (by omega) hθle hθW hbase).1
          have hne1 : xVal d r θ₀ ≠ 0 := by linarith
          have hne2 : xVal d r θ₀ - 1 ≠ 0 := by linarith
          have hne3 : xVal d r θW ≠ 0 := by linarith
          have hne4 : xVal d r θW - 1 ≠ 0 := by linarith
          have hne5 : xVal d (r + 1) θ₀ ≠ 0 := by linarith
          have hne6 : xVal d (r + 1) θ₀ - 1 ≠ 0 := by linarith
          field_simp [hP1, hne1, hne2, hne3, hne4, hne5, hne6]
          ring
      intro r hr1 hr2
      simpa [Nat.sub_sub_self hr2] using haux (d - 2 - r) (by omega)
    exact htele k hk1 (by omega)
  rw [hM_eq]
  have hxW_d2 : 1 < xVal d (d - 2) θW := by
    have h1 : 1 < xVal d (d - 2) θ₀ := lt_of_lt_of_le hbase (xVal_mono_k (by omega) hθ0)
    have h2 : xVal d (d - 2) θ₀ ≤ xVal d (d - 2) θW := by
      unfold xVal; have : ((d - 2 + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at this; nlinarith
    linarith
  have hlead_exp : 1 - 1 / xVal d (d - 2) θW ≤ Real.exp (-(1 / xVal d (d - 2) θW)) := by
    have := Real.add_one_le_exp (-(1 / xVal d (d - 2) θW)); linarith
  have hfac_nn : ∀ j ∈ Finset.Ico k (d - 2),
      0 ≤ 1 + (xVal d j θW - xVal d (j + 1) θ₀) / (xVal d j θW * (xVal d (j + 1) θ₀ - 1)) := by
    intro j hj
    have hj_ge : m + 1 ≤ j := le_trans hk1 (Finset.mem_Ico.mp hj).1
    have hj_lt : j < d - 2 := (Finset.mem_Ico.mp hj).2
    have hxj0 : 1 < xVal d j θ₀ := lt_of_lt_of_le hbase (xVal_mono_k hj_ge hθ0)
    have hxj1 : 1 < xVal d (j + 1) θ₀ := lt_of_lt_of_le hbase (xVal_mono_k (by omega) hθ0)
    have hxjW : xVal d j θ₀ ≤ xVal d j θW := by
      unfold xVal; have : ((j + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at this; nlinarith
    have heq : 1 + (xVal d j θW - xVal d (j + 1) θ₀) / (xVal d j θW * (xVal d (j + 1) θ₀ - 1)) =
        (xVal d j θW - 1) * xVal d (j + 1) θ₀ / (xVal d j θW * (xVal d (j + 1) θ₀ - 1)) := by
      have h1 : xVal d j θW ≠ 0 := by linarith
      have h2 : xVal d (j + 1) θ₀ - 1 ≠ 0 := by linarith
      field_simp [h1, h2]; ring
    rw [heq]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hprod_le : ∏ j ∈ Finset.Ico k (d - 2),
      (1 + (xVal d j θW - xVal d (j + 1) θ₀) / (xVal d j θW * (xVal d (j + 1) θ₀ - 1))) ≤
      Real.exp (∑ j ∈ Finset.Ico k (d - 2),
        max 0 (xVal d j θW - xVal d (j + 1) θ₀) / (xVal d j θW * (xVal d (j + 1) θ₀ - 1))) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod hfac_nn (fun j hj => ?_)
    have hj_ge : m + 1 ≤ j := le_trans hk1 (Finset.mem_Ico.mp hj).1
    have hj_lt : j < d - 2 := (Finset.mem_Ico.mp hj).2
    have hxj0 : 1 < xVal d j θ₀ := lt_of_lt_of_le hbase (xVal_mono_k hj_ge hθ0)
    have hxj1 : 1 < xVal d (j + 1) θ₀ := lt_of_lt_of_le hbase (xVal_mono_k (by omega) hθ0)
    have hxjW : xVal d j θ₀ ≤ xVal d j θW := by
      unfold xVal; have : ((j + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at this; nlinarith
    have hle : (xVal d j θW - xVal d (j + 1) θ₀) / (xVal d j θW * (xVal d (j + 1) θ₀ - 1)) ≤
        max 0 (xVal d j θW - xVal d (j + 1) θ₀) / (xVal d j θW * (xVal d (j + 1) θ₀ - 1)) :=
      div_le_div_of_nonneg_right (le_max_right _ _) (mul_nonneg (by linarith) (by linarith))
    have hexp := Real.add_one_le_exp
      (max 0 (xVal d j θW - xVal d (j + 1) θ₀) / (xVal d j θW * (xVal d (j + 1) θ₀ - 1)))
    linarith
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.Ico k (d - 2),
      (1 + (xVal d j θW - xVal d (j + 1) θ₀) / (xVal d j θW * (xVal d (j + 1) θ₀ - 1))) :=
    Finset.prod_nonneg hfac_nn
  have hxW_le_d1 : xVal d (d - 2) θW ≤ ((d - 1 : ℕ) : ℝ) := by
    unfold xVal
    have h1 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have h2 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [h1, h2]; nlinarith
  have h1_le : 1 / ((d - 1 : ℕ) : ℝ) ≤ 1 / xVal d (d - 2) θW :=
    one_div_le_one_div_of_le (by linarith) hxW_le_d1
  have hsum_le : ∑ j ∈ Finset.Ico k (d - 2),
      max 0 (xVal d j θW - xVal d (j + 1) θ₀) / (xVal d j θW * (xVal d (j + 1) θ₀ - 1)) ≤
      1 / xVal d (d - 2) θW :=
    le_trans (lemmaA_sum_bound hm1 hm3 hk1 hθle hθW hv) h1_le
  have hmul := mul_le_mul hlead_exp hprod_le hprod_nn (Real.exp_nonneg _)
  rw [← Real.exp_add] at hmul
  exact le_trans hmul (Real.exp_le_one_iff.mpr (by linarith))
theorem lemmaA_W_diff_le {d m : ℕ} {θ₀ θW : ℝ}
    (hd4 : 4 ≤ d) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hθle : θ₀ ≤ θW) (hθW : θW ≤ 1)
    (hbase : 1 < xVal d (m + 1) θ₀)
    (hv : θW - θ₀ ≤ ((d - 1 : ℕ) : ℝ) / (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ))) :
    ∀ k, m + 1 ≤ k → k ≤ d - 1 → ∀ t, 0 ≤ t →
      ZVal d k θ₀ t - ZVal d k θW t ≤ (1 - PFactor d k θ₀ θW) * xVal d k θ₀ * GVal d k θ₀ t := by
  have hθ0 : θ₀ ≤ 1 := le_trans hθle hθW
  have hbase0 : 0 ≤ xVal d (m + 1) θ₀ := by linarith
  have hbaseW0 : 0 ≤ xVal d (m + 1) θW := by
    unfold xVal at hbase0 ⊢
    have hcast : ((m + 1 + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at hbase0 hcast ⊢; nlinarith
  have haux : ∀ j, j + 1 ≤ d - (m + 1) → ∀ t, 0 ≤ t →
      let k := d - (j + 1)
      0 ≤ (1 - PFactor d k θ₀ θW) * xVal d k θ₀ * GVal d k θ₀ t - (ZVal d k θ₀ t - ZVal d k θW t) := by
    intro j
    induction j with
    | zero =>
      intro _ t _
      dsimp only
      rw [PFactor_pred]
      have hpred : ZVal d (d - 1) θ₀ t = ZVal d (d - 1) θW t := by
        unfold ZVal; rw [cliqueInterp_pred_const (by omega) θ₀ θW t]
      rw [hpred]; norm_num
    | succ j ih =>
      intro hj t ht
      dsimp only
      obtain ⟨k, hk⟩ : ∃ k, k = d - (j + 2) := ⟨_, rfl⟩
      have hk_ge : m + 1 ≤ k := by omega
      have hk_lt : k + 1 < d := by omega
      have hsucc : d - (j + 1) = k + 1 := by omega
      rw [show j + 1 + 1 = j + 2 by omega, ← hk]
      have hih := ih (by omega)
      dsimp only at hih; rw [hsucc] at hih
      let ck : ℝ := (1 - PFactor d k θ₀ θW) * xVal d k θ₀
      let ck1 : ℝ := (1 - PFactor d (k + 1) θ₀ θW) * xVal d (k + 1) θ₀
      have hxk0 : 1 < xVal d k θ₀ := lt_of_lt_of_le hbase (xVal_mono_k hk_ge hθ0)
      have hxkW : xVal d k θ₀ ≤ xVal d k θW := by
        unfold xVal
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at hcast; nlinarith
      have hP_le1 := (PFactor_pos_le_one (m0 := m + 1) hk_ge hθle hθW hbase).2
      have hck_nn : 0 ≤ ck := mul_nonneg (by linarith) (by linarith)
      have hck_le1 : ck ≤ 1 := lemmaA_coeff_le_one hd4 hm1 hm3 hk_ge (by omega) hθle hθW hbase hv
      refine ode_nonneg_of_deriv
        (g := fun s => ck * GVal d k θ₀ s - (ZVal d k θ₀ s - ZVal d k θW s))
        (lam := muRate d k θW - ((d - k : ℕ) : ℝ))
        (by simp [GVal_zero, ZVal_zero])
        (fun s _ => ((GVal_hasDerivAt (by omega : k < d) θ₀ s).const_mul ck).sub
          ((ZVal_hasDerivAt (by omega : k < d) θ₀ s).sub (ZVal_hasDerivAt (by omega : k < d) θW s)))
        (fun s hs => ?_) ht
      have hZ'1 := ZVal_deriv_nonneg hθ0 hbase0 (k + 1) (by omega) hk_lt s hs
      have hZ'1_eq : -(muRate d (k + 1) θ₀ - ((d - (k + 1) : ℕ) : ℝ)) * ZVal d (k + 1) θ₀ s +
          muRate d (k + 1) θ₀ * ZVal d (k + 1 + 1) θ₀ s =
          ((d - (k + 1) : ℕ) : ℝ) * (ZVal d (k + 1) θ₀ s - xVal d (k + 1) θ₀ * GVal d (k + 1) θ₀ s) := by
        rw [GVal_of_lt hk_lt]; unfold muRate; ring
      have hQG := Q_G_nonneg hθ0 hbase0 k hk_ge (by omega) s hs
      have hPrec := PFactor_succ hk_lt θ₀ θW
      have hb : ((d - k : ℕ) : ℝ) = ((d - (k + 1) : ℕ) : ℝ) + 1 := by
        have h : d - k = d - (k + 1) + 1 := by omega
        exact_mod_cast h
      have hb1_pos : (0 : ℝ) < ((d - (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcoef : ck * muRate d (k + 1) θ₀ - muRate d k θW * ck1 + ck * xVal d (k + 1) θ₀ =
          (1 - ck) / (xVal d k θ₀ - 1) * (muRate d k θW - muRate d k θ₀) * xVal d (k + 1) θ₀ := by
        dsimp only [ck, ck1]
        rw [hPrec]
        unfold muRate
        have hx0 : xVal d k θ₀ ≠ 0 := by linarith
        have hx1 : xVal d k θ₀ - 1 ≠ 0 := by linarith
        have hxW1 : xVal d k θW - 1 ≠ 0 := by linarith
        rw [hb]
        field_simp [hx0, hx1, hxW1]
        ring
      have halg : (ck * (-(muRate d k θ₀ - ((d - k : ℕ) : ℝ)) * GVal d k θ₀ s +
              (ZVal d (k + 1) θ₀ s + muRate d (k + 1) θ₀ * GVal d (k + 1) θ₀ s)) -
            ((-(muRate d k θ₀ - ((d - k : ℕ) : ℝ)) * ZVal d k θ₀ s + muRate d k θ₀ * ZVal d (k + 1) θ₀ s) -
              (-(muRate d k θW - ((d - k : ℕ) : ℝ)) * ZVal d k θW s + muRate d k θW * ZVal d (k + 1) θW s))) +
          (muRate d k θW - ((d - k : ℕ) : ℝ)) * (ck * GVal d k θ₀ s - (ZVal d k θ₀ s - ZVal d k θW s)) =
          muRate d k θW * (ck1 * GVal d (k + 1) θ₀ s - (ZVal d (k + 1) θ₀ s - ZVal d (k + 1) θW s)) +
          ck / ((d - (k + 1) : ℕ) : ℝ) *
            (((d - (k + 1) : ℕ) : ℝ) * (ZVal d (k + 1) θ₀ s - xVal d (k + 1) θ₀ * GVal d (k + 1) θ₀ s)) +
          (1 - ck) / (xVal d k θ₀ - 1) * (muRate d k θW - muRate d k θ₀) *
            (xVal d (k + 1) θ₀ * GVal d (k + 1) θ₀ s - (xVal d k θ₀ - 1) * GVal d k θ₀ s) := by
        have hG0 : ZVal d k θ₀ s - ZVal d (k + 1) θ₀ s = GVal d k θ₀ s := (GVal_of_lt (by omega) θ₀ s).symm
        have hb1_ne : ((d - (k + 1) : ℕ) : ℝ) ≠ 0 := ne_of_gt hb1_pos
        have hx1_ne : xVal d k θ₀ - 1 ≠ 0 := by linarith
        have h1 : ck / ((d - (k + 1) : ℕ) : ℝ) *
            (((d - (k + 1) : ℕ) : ℝ) * (ZVal d (k + 1) θ₀ s - xVal d (k + 1) θ₀ * GVal d (k + 1) θ₀ s)) =
            ck * ZVal d (k + 1) θ₀ s - ck * xVal d (k + 1) θ₀ * GVal d (k + 1) θ₀ s := by
          field_simp [hb1_ne]
        have h2 : (1 - ck) / (xVal d k θ₀ - 1) * (muRate d k θW - muRate d k θ₀) *
            (xVal d (k + 1) θ₀ * GVal d (k + 1) θ₀ s - (xVal d k θ₀ - 1) * GVal d k θ₀ s) =
            (1 - ck) / (xVal d k θ₀ - 1) * (muRate d k θW - muRate d k θ₀) * xVal d (k + 1) θ₀ *
              GVal d (k + 1) θ₀ s -
            (1 - ck) * (muRate d k θW - muRate d k θ₀) * GVal d k θ₀ s := by
          field_simp [hx1_ne]
        rw [h1, h2, ← hcoef, ← hG0]; ring
      rw [halg, ← hZ'1_eq]
      have hmu_le : muRate d k θ₀ ≤ muRate d k θW := by
        rw [← sub_nonneg, muRate_sub]; exact mul_nonneg (cCoeff_nonneg (by omega)) (sub_nonneg.mpr hθle)
      exact add_nonneg (add_nonneg
        (mul_nonneg (muRate_nonneg_of_base hk_ge hθW hbaseW0) (hih s hs))
        (mul_nonneg (div_nonneg hck_nn (le_of_lt hb1_pos)) hZ'1))
        (mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)) (sub_nonneg.mpr hQG))
  intro k hk1 hkd t ht
  have h := haux (d - k - 1) (by omega) t ht
  dsimp only at h
  rw [show d - (d - k - 1 + 1) = k by omega] at h
  linarith
private noncomputable def shiftRatR (A e : ℝ) : ℝ :=
  if A + e = 0 then 0 else A * e * (A ^ 2 + 3 * A * e + e ^ 2) / (A + e) ^ 3
private noncomputable def shiftRatYs (d m r1 : ℕ) : ℝ :=
  max 0 (((r1 : ℝ) - ((d - m : ℕ) : ℝ)) / (((d - 2 : ℕ) : ℝ) * ((d - m : ℕ) : ℝ)))
private noncomputable def shiftRatH (d m r1 r0 e : ℕ) : ℝ :=
  if r1 ≤ d - m then
    min (r0 : ℝ) (e : ℝ)
  else
    let ys := shiftRatYs d m r1
    let A := 5 * (r0 : ℝ) / (5 + ys)
    let beta := 16 * ys / (16 * ys + 1)
    (1 - beta) * min A (e : ℝ) + beta * shiftRatR A (e : ℝ)
private noncomputable def thetaShiftRat (d m r1 r0 e : ℕ) : ℝ :=
  if m ≤ d - 2 then
    (((r1 : ℝ) + shiftRatH d m r1 r0 e) / ((d - m : ℕ) : ℝ) - (m : ℝ)) / ((d - 1 - m : ℕ) : ℝ)
  else 0
private noncomputable def V_shiftRat (d m r1 r0 e : ℕ) (t : ℝ) : ℝ :=
  cliqueInterp d m (thetaShiftRat d m r1 r0 e) t
lemma shiftRatR_symm (A e : ℝ) : shiftRatR A e = shiftRatR e A := by
  unfold shiftRatR
  rw [add_comm A e]
  split_ifs
  · rfl
  · ring
lemma shiftRatR_zero_left (e : ℝ) : shiftRatR 0 e = 0 := by
  unfold shiftRatR; split_ifs <;> simp
lemma shiftRatR_zero_right (A : ℝ) : shiftRatR A 0 = 0 := by
  rw [shiftRatR_symm, shiftRatR_zero_left]
lemma shiftRatR_nonneg {A e : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e) : 0 ≤ shiftRatR A e := by
  unfold shiftRatR
  split_ifs with h
  · exact le_rfl
  · positivity
lemma shiftRatR_le_min {A e : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e) : shiftRatR A e ≤ min A e := by
  unfold shiftRatR
  split_ifs with h
  · exact le_min hA he
  · have hpos : 0 < A + e := lt_of_le_of_ne (add_nonneg hA he) (Ne.symm h)
    have hpow : 0 < (A + e) ^ 3 := pow_pos hpos 3
    refine le_min ?_ ?_
    · rw [div_le_iff₀ hpow]
      have : A * (A + e) ^ 3 - A * e * (A ^ 2 + 3 * A * e + e ^ 2) = A ^ 3 * (A + 2 * e) := by ring
      nlinarith [pow_nonneg hA 3, mul_nonneg (pow_nonneg hA 3) (by linarith : 0 ≤ A + 2 * e)]
    · rw [div_le_iff₀ hpow]
      have : e * (A + e) ^ 3 - A * e * (A ^ 2 + 3 * A * e + e ^ 2) = e ^ 3 * (e + 2 * A) := by ring
      nlinarith [pow_nonneg he 3, mul_nonneg (pow_nonneg he 3) (by linarith : 0 ≤ e + 2 * A)]
lemma shiftRatR_mono_left {A₁ A₂ e : ℝ} (hA1 : 0 ≤ A₁) (hA : A₁ ≤ A₂) (he : 0 ≤ e) :
    shiftRatR A₁ e ≤ shiftRatR A₂ e := by
  by_cases he0 : e = 0
  · subst he0; simp [shiftRatR_zero_right]
  have he_pos : 0 < e := lt_of_le_of_ne he (Ne.symm he0)
  have hp1 : 0 < A₁ + e := by linarith
  have hp2 : 0 < A₂ + e := by linarith
  unfold shiftRatR
  rw [if_neg (ne_of_gt hp1), if_neg (ne_of_gt hp2)]
  rw [div_le_div_iff₀ (pow_pos hp1 3) (pow_pos hp2 3)]
  let δ : ℝ := A₂ - A₁
  have hδ : 0 ≤ δ := sub_nonneg.mpr hA
  have hA2 : A₂ = A₁ + δ := by dsimp only [δ]; ring
  have hdiff : A₂ * e * (A₂ ^ 2 + 3 * A₂ * e + e ^ 2) * (A₁ + e) ^ 3 -
      A₁ * e * (A₁ ^ 2 + 3 * A₁ * e + e ^ 2) * (A₂ + e) ^ 3 =
      e ^ 3 * δ * ((4 * A₁ + e) * (A₁ + e) ^ 2 + (2 * A₁ + e) * (3 * (A₁ + e) * δ + δ ^ 2)) := by
    rw [hA2]; ring
  have hnn : 0 ≤ e ^ 3 * δ * ((4 * A₁ + e) * (A₁ + e) ^ 2 + (2 * A₁ + e) * (3 * (A₁ + e) * δ + δ ^ 2)) := by
    positivity
  linarith
lemma shiftRatR_mono_right {A e₁ e₂ : ℝ} (hA : 0 ≤ A) (he1 : 0 ≤ e₁) (he : e₁ ≤ e₂) :
    shiftRatR A e₁ ≤ shiftRatR A e₂ := by
  rw [shiftRatR_symm A e₁, shiftRatR_symm A e₂]
  exact shiftRatR_mono_left he1 he hA
lemma shiftRatR_lip_left {A₁ A₂ e : ℝ} (hA1 : 0 ≤ A₁) (hA : A₁ ≤ A₂) (he : 0 ≤ e) :
    shiftRatR A₂ e - shiftRatR A₁ e ≤ A₂ - A₁ := by
  by_cases h1 : A₁ + e = 0
  · have hA10 : A₁ = 0 := by linarith
    have he0 : e = 0 := by linarith
    subst hA10; subst he0; simp [shiftRatR_zero_right]; linarith
  have hp1 : 0 < A₁ + e := lt_of_le_of_ne (add_nonneg hA1 he) (Ne.symm h1)
  have hp2 : 0 < A₂ + e := by linarith
  have heq1 : A₁ - shiftRatR A₁ e = (A₁ / (A₁ + e)) ^ 3 * (A₁ + 2 * e) := by
    unfold shiftRatR; rw [if_neg (ne_of_gt hp1)]; field_simp [ne_of_gt hp1]; ring
  have heq2 : A₂ - shiftRatR A₂ e = (A₂ / (A₂ + e)) ^ 3 * (A₂ + 2 * e) := by
    unfold shiftRatR; rw [if_neg (ne_of_gt hp2)]; field_simp [ne_of_gt hp2]; ring
  suffices h : A₁ - shiftRatR A₁ e ≤ A₂ - shiftRatR A₂ e by linarith
  rw [heq1, heq2]
  have hfrac : A₁ / (A₁ + e) ≤ A₂ / (A₂ + e) := by
    rw [div_le_div_iff₀ hp1 hp2]; nlinarith
  have hpow : (A₁ / (A₁ + e)) ^ 3 ≤ (A₂ / (A₂ + e)) ^ 3 :=
    pow_le_pow_left₀ (div_nonneg hA1 (le_of_lt hp1)) hfrac 3
  exact mul_le_mul hpow (by linarith) (by linarith) (pow_nonneg (div_nonneg (by linarith) (le_of_lt hp2)) 3)
lemma shiftRatYs_nonneg (d m r1 : ℕ) : 0 ≤ shiftRatYs d m r1 := le_max_left _ _
lemma shiftRatYs_le_one {d m r1 : ℕ} (hd3 : 3 ≤ d) (hm : m < d) (hr1 : r1 ≤ (d - 1) * (d - m)) :
    shiftRatYs d m r1 ≤ 1 := by
  unfold shiftRatYs
  refine max_le zero_le_one ?_
  have hden : 0 < ((d - 2 : ℕ) : ℝ) * ((d - m : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  rw [div_le_one hden]
  have h1 : (r1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * ((d - m : ℕ) : ℝ) := by exact_mod_cast hr1
  have h2 : ((d - 1 : ℕ) : ℝ) = ((d - 2 : ℕ) : ℝ) + 1 := by
    have h : d - 1 = d - 2 + 1 := by omega
    exact_mod_cast h
  rw [h2] at h1; linarith
lemma shiftRatYs_mono_r1 {d m r1 r1' : ℕ} (h : r1 ≤ r1') :
    shiftRatYs d m r1 ≤ shiftRatYs d m r1' := by
  unfold shiftRatYs
  have h' : (r1 : ℝ) ≤ (r1' : ℝ) := Nat.cast_le.mpr h
  exact max_le_max le_rfl (div_le_div_of_nonneg_right (by linarith)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
lemma shiftRatH_nonneg (d m r1 r0 e : ℕ) : 0 ≤ shiftRatH d m r1 r0 e := by
  unfold shiftRatH
  split_ifs
  · exact le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · have hys := shiftRatYs_nonneg d m r1
    have hA : 0 ≤ 5 * (r0 : ℝ) / (5 + shiftRatYs d m r1) := div_nonneg (by positivity) (by linarith)
    have hbeta0 : 0 ≤ 16 * shiftRatYs d m r1 / (16 * shiftRatYs d m r1 + 1) := div_nonneg (by linarith) (by linarith)
    have hbeta1 : 16 * shiftRatYs d m r1 / (16 * shiftRatYs d m r1 + 1) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    exact add_nonneg (mul_nonneg (by linarith) (le_min hA (Nat.cast_nonneg _)))
      (mul_nonneg hbeta0 (shiftRatR_nonneg hA (Nat.cast_nonneg _)))
lemma shiftRatH_le_min (d m r1 r0 e : ℕ) : shiftRatH d m r1 r0 e ≤ min (r0 : ℝ) (e : ℝ) := by
  unfold shiftRatH
  split_ifs
  · exact le_rfl
  · have hys := shiftRatYs_nonneg d m r1
    let A := 5 * (r0 : ℝ) / (5 + shiftRatYs d m r1)
    let beta := 16 * shiftRatYs d m r1 / (16 * shiftRatYs d m r1 + 1)
    have hA_nn : 0 ≤ A := div_nonneg (by positivity) (by linarith)
    have hA_le : A ≤ (r0 : ℝ) := by
      dsimp only [A]; rw [div_le_iff₀ (by linarith)]; nlinarith [Nat.cast_nonneg (α := ℝ) r0]
    have hbeta0 : 0 ≤ beta := div_nonneg (by linarith) (by linarith)
    have hbeta1 : beta ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hR : shiftRatR A (e : ℝ) ≤ min A (e : ℝ) := shiftRatR_le_min hA_nn (Nat.cast_nonneg _)
    have hmin_le : min A (e : ℝ) ≤ min (r0 : ℝ) (e : ℝ) := min_le_min hA_le le_rfl
    have hcomb : (1 - beta) * min A (e : ℝ) + beta * shiftRatR A (e : ℝ) ≤ min A (e : ℝ) := by nlinarith
    exact le_trans hcomb hmin_le
lemma shiftRatH_zero_left (d m r1 e : ℕ) : shiftRatH d m r1 0 e = 0 := by
  have h1 := shiftRatH_nonneg d m r1 0 e
  have h2 := shiftRatH_le_min d m r1 0 e
  have h3 : min ((0 : ℕ) : ℝ) (e : ℝ) = 0 := by simp
  linarith
lemma shiftRatH_zero_right (d m r1 r0 : ℕ) : shiftRatH d m r1 r0 0 = 0 := by
  have h1 := shiftRatH_nonneg d m r1 r0 0
  have h2 := shiftRatH_le_min d m r1 r0 0
  have h3 : min (r0 : ℝ) ((0 : ℕ) : ℝ) = 0 := by simp
  linarith
lemma shiftRatH_ge_R {d m r1 r0 e : ℕ} (hr1 : ¬ r1 ≤ d - m) :
    shiftRatR (5 * (r0 : ℝ) / (5 + shiftRatYs d m r1)) (e : ℝ) ≤ shiftRatH d m r1 r0 e := by
  unfold shiftRatH
  rw [if_neg hr1]
  have hys := shiftRatYs_nonneg d m r1
  let A := 5 * (r0 : ℝ) / (5 + shiftRatYs d m r1)
  let beta := 16 * shiftRatYs d m r1 / (16 * shiftRatYs d m r1 + 1)
  have hA_nn : 0 ≤ A := div_nonneg (by positivity) (by linarith)
  have hbeta1 : beta ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hR := shiftRatR_le_min hA_nn (Nat.cast_nonneg (α := ℝ) e)
  nlinarith
lemma shiftRatH_mono_r0 {d m r1 r0₁ r0₂ e : ℕ} (h : r0₁ ≤ r0₂) :
    shiftRatH d m r1 r0₁ e ≤ shiftRatH d m r1 r0₂ e := by
  have hr : (r0₁ : ℝ) ≤ (r0₂ : ℝ) := Nat.cast_le.mpr h
  unfold shiftRatH
  split_ifs
  · exact min_le_min hr le_rfl
  · have hys := shiftRatYs_nonneg d m r1
    have hden : 0 < 5 + shiftRatYs d m r1 := by linarith
    let A1 := 5 * (r0₁ : ℝ) / (5 + shiftRatYs d m r1)
    let A2 := 5 * (r0₂ : ℝ) / (5 + shiftRatYs d m r1)
    let beta := 16 * shiftRatYs d m r1 / (16 * shiftRatYs d m r1 + 1)
    have hA1 : 0 ≤ A1 := div_nonneg (by positivity) (le_of_lt hden)
    have hA : A1 ≤ A2 := div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
    have hbeta0 : 0 ≤ beta := div_nonneg (by linarith) (by linarith)
    have hbeta1 : beta ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_min hA le_rfl) (by linarith))
      (mul_le_mul_of_nonneg_left (shiftRatR_mono_left hA1 hA (Nat.cast_nonneg _)) hbeta0)
lemma shiftRatH_mono_e {d m r1 r0 e₁ e₂ : ℕ} (h : e₁ ≤ e₂) :
    shiftRatH d m r1 r0 e₁ ≤ shiftRatH d m r1 r0 e₂ := by
  have he : (e₁ : ℝ) ≤ (e₂ : ℝ) := Nat.cast_le.mpr h
  unfold shiftRatH
  split_ifs
  · exact min_le_min le_rfl he
  · have hys := shiftRatYs_nonneg d m r1
    let A := 5 * (r0 : ℝ) / (5 + shiftRatYs d m r1)
    let beta := 16 * shiftRatYs d m r1 / (16 * shiftRatYs d m r1 + 1)
    have hA : 0 ≤ A := div_nonneg (by positivity) (by linarith)
    have hbeta0 : 0 ≤ beta := div_nonneg (by linarith) (by linarith)
    have hbeta1 : beta ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_min le_rfl he) (by linarith))
      (mul_le_mul_of_nonneg_left (shiftRatR_mono_right hA (Nat.cast_nonneg _) he) hbeta0)
lemma shiftRatH_anti_r1 {d m r1 r1' r0 e : ℕ} (h : r1 ≤ r1') :
    shiftRatH d m r1' r0 e ≤ shiftRatH d m r1 r0 e := by
  by_cases h1 : r1 ≤ d - m
  · unfold shiftRatH; rw [if_pos h1]; exact shiftRatH_le_min d m r1' r0 e
  · have h2 : ¬ r1' ≤ d - m := by omega
    unfold shiftRatH; rw [if_neg h1, if_neg h2]
    have hys1 := shiftRatYs_nonneg d m r1
    have hys2 := shiftRatYs_nonneg d m r1'
    have hys_le : shiftRatYs d m r1 ≤ shiftRatYs d m r1' := shiftRatYs_mono_r1 h
    let A1 := 5 * (r0 : ℝ) / (5 + shiftRatYs d m r1)
    let A2 := 5 * (r0 : ℝ) / (5 + shiftRatYs d m r1')
    let b1 := 16 * shiftRatYs d m r1 / (16 * shiftRatYs d m r1 + 1)
    let b2 := 16 * shiftRatYs d m r1' / (16 * shiftRatYs d m r1' + 1)
    have hA2_nn : 0 ≤ A2 := div_nonneg (by positivity) (by linarith)
    have hA_le : A2 ≤ A1 := div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have hb1_nn : 0 ≤ b1 := div_nonneg (by linarith) (by linarith)
    have hb2_le1 : b2 ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hb_le : b1 ≤ b2 := by
      dsimp only [b1, b2]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hR2_le : shiftRatR A2 (e : ℝ) ≤ min A2 (e : ℝ) := shiftRatR_le_min hA2_nn (Nat.cast_nonneg _)
    have hstep1 : (1 - b2) * min A2 (e : ℝ) + b2 * shiftRatR A2 (e : ℝ) ≤
        (1 - b1) * min A2 (e : ℝ) + b1 * shiftRatR A2 (e : ℝ) := by nlinarith
    have hstep2 : (1 - b1) * min A2 (e : ℝ) + b1 * shiftRatR A2 (e : ℝ) ≤
        (1 - b1) * min A1 (e : ℝ) + b1 * shiftRatR A1 (e : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_min hA_le le_rfl) (by linarith))
        (mul_le_mul_of_nonneg_left (shiftRatR_mono_left hA2_nn hA_le (Nat.cast_nonneg _)) hb1_nn)
    exact le_trans hstep1 hstep2
lemma shiftRatH_lip_r0 (d m r1 r0 k e : ℕ) :
    shiftRatH d m r1 (r0 + k) e - shiftRatH d m r1 r0 e ≤ (k : ℝ) := by
  unfold shiftRatH
  split_ifs
  · have : min ((r0 + k : ℕ) : ℝ) (e : ℝ) ≤ min (r0 : ℝ) (e : ℝ) + (k : ℝ) := by
      push_cast
      rcases min_cases (r0 : ℝ) (e : ℝ) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; exact le_trans (min_le_left _ _) le_rfl
      · rw [hm]; exact le_trans (min_le_right _ _) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  · have hys := shiftRatYs_nonneg d m r1
    have hden : 0 < 5 + shiftRatYs d m r1 := by linarith
    let A1 := 5 * (r0 : ℝ) / (5 + shiftRatYs d m r1)
    let A2 := 5 * ((r0 + k : ℕ) : ℝ) / (5 + shiftRatYs d m r1)
    let beta := 16 * shiftRatYs d m r1 / (16 * shiftRatYs d m r1 + 1)
    have hA1 : 0 ≤ A1 := div_nonneg (by positivity) (le_of_lt hden)
    have hAdiff : A2 - A1 ≤ (k : ℝ) := by
      dsimp only [A1, A2]; rw [← sub_div, div_le_iff₀ hden]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hA_le : A1 ≤ A2 := by
      dsimp only [A1, A2]; apply div_le_div_of_nonneg_right _ (le_of_lt hden); push_cast; linarith
    have hmin_lip : min A2 (e : ℝ) - min A1 (e : ℝ) ≤ A2 - A1 := by
      have : min A2 (e : ℝ) ≤ min A1 (e : ℝ) + (A2 - A1) := by
        rcases min_cases A1 (e : ℝ) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; exact le_trans (min_le_left _ _) (by linarith)
        · rw [hm]; exact le_trans (min_le_right _ _) (by linarith)
      linarith
    have hR_lip := shiftRatR_lip_left hA1 hA_le (Nat.cast_nonneg (α := ℝ) e)
    have hbeta0 : 0 ≤ beta := div_nonneg (by linarith) (by linarith)
    have hbeta1 : beta ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
lemma muRate_thetaShiftRat {d m r1 r0 e : ℕ} (hm : m + 2 ≤ d) :
    muRate d m (thetaShiftRat d m r1 r0 e) = (r1 : ℝ) + shiftRatH d m r1 r0 e := by
  have hbm_ne : ((d - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbm1_ne : ((d - 1 - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : (d : ℝ) - 1 - (m : ℝ) = ((d - 1 - m : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  unfold muRate xVal thetaShiftRat
  rw [if_pos (by omega), hcast, div_mul_cancel₀ _ hbm1_ne]
  have : (m : ℝ) + (((r1 : ℝ) + shiftRatH d m r1 r0 e) / ((d - m : ℕ) : ℝ) - (m : ℝ)) =
      ((r1 : ℝ) + shiftRatH d m r1 r0 e) / ((d - m : ℕ) : ℝ) := by ring
  rw [this, mul_div_cancel₀ _ hbm_ne]
lemma xVal_thetaShiftRat {d m r1 r0 e : ℕ} (hm : m + 2 ≤ d) :
    xVal d m (thetaShiftRat d m r1 r0 e) = ((r1 : ℝ) + shiftRatH d m r1 r0 e) / ((d - m : ℕ) : ℝ) := by
  have hmu := muRate_thetaShiftRat (d := d) (m := m) (r1 := r1) (r0 := r0) (e := e) hm
  unfold muRate at hmu
  have hbm_ne : ((d - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (eq_div_iff hbm_ne).mpr (by linarith)
lemma thetaShiftRat_base_nonneg {d m r1 r0 e : ℕ} (hm : m + 2 ≤ d) :
    0 ≤ xVal d m (thetaShiftRat d m r1 r0 e) := by
  rw [xVal_thetaShiftRat hm]
  exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (shiftRatH_nonneg d m r1 r0 e)) (Nat.cast_nonneg _)
lemma thetaShiftRat_le_one {d m r1 r0 e : ℕ} (hm : m + 2 ≤ d) (hr1e : r1 + e ≤ (d - 1) * (d - m)) :
    thetaShiftRat d m r1 r0 e ≤ 1 := by
  unfold thetaShiftRat
  rw [if_pos (by omega)]
  have hb_pos : (0 : ℝ) < ((d - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < ((d - 1 - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_one hb1_pos]
  have hH := le_trans (shiftRatH_le_min d m r1 r0 e) (min_le_right _ _)
  have hdiv : ((r1 : ℝ) + shiftRatH d m r1 r0 e) / ((d - m : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hb_pos]
    have hcast : ((r1 + e : ℕ) : ℝ) ≤ (((d - 1) * (d - m) : ℕ) : ℝ) := Nat.cast_le.mpr hr1e
    push_cast at hcast; linarith
  have hsub : ((d - 1 : ℕ) : ℝ) = (m : ℝ) + ((d - 1 - m : ℕ) : ℝ) := by
    have h : d - 1 = m + (d - 1 - m) := by omega
    exact_mod_cast h
  linarith
lemma shiftRat_thetaW_step_le {d m r1 r0 e c : ℕ}
    (hd4 : 4 ≤ d) (hm : m + 2 ≤ d) (hc : c ≤ d - 1) :
    thetaShiftRat d m (r1 + c) (r0 + d - 2 - c) (e - c) - thetaShiftRat d m r1 r0 e ≤
      ((d - 1 : ℕ) : ℝ) / (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ)) := by
  have hb_pos : (0 : ℝ) < ((d - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < ((d - 1 - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : (c : ℝ) + shiftRatH d m (r1 + c) (r0 + d - 2 - c) (e - c) - shiftRatH d m r1 r0 e ≤
      ((d - 1 : ℕ) : ℝ) := by
    by_cases hcd : c ≤ d - 2
    · have h1 : shiftRatH d m (r1 + c) (r0 + d - 2 - c) (e - c) ≤
          shiftRatH d m r1 (r0 + (d - 2 - c)) e := by
        have hr0_eq : r0 + d - 2 - c = r0 + (d - 2 - c) := by omega
        rw [hr0_eq]
        exact le_trans (shiftRatH_anti_r1 (Nat.le_add_right r1 c))
          (shiftRatH_mono_e (Nat.sub_le e c))
      have h2 := shiftRatH_lip_r0 d m r1 r0 (d - 2 - c) e
      have hcast : (c : ℝ) + ((d - 2 - c : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
        have h : c + (d - 2 - c) ≤ d - 1 := by omega
        exact_mod_cast h
      linarith
    · have hceq : c = d - 1 := by omega
      have h1 : shiftRatH d m (r1 + c) (r0 + d - 2 - c) (e - c) ≤ shiftRatH d m r1 r0 e :=
        le_trans (shiftRatH_anti_r1 (Nat.le_add_right r1 c))
          (le_trans (shiftRatH_mono_r0 (by omega)) (shiftRatH_mono_e (Nat.sub_le e c)))
      subst hceq; linarith
  unfold thetaShiftRat
  rw [if_pos (by omega), if_pos (by omega)]
  have heq : ((((r1 + c : ℕ) : ℝ) + shiftRatH d m (r1 + c) (r0 + d - 2 - c) (e - c)) / ((d - m : ℕ) : ℝ) - (m : ℝ)) /
        ((d - 1 - m : ℕ) : ℝ) -
      (((r1 : ℝ) + shiftRatH d m r1 r0 e) / ((d - m : ℕ) : ℝ) - (m : ℝ)) / ((d - 1 - m : ℕ) : ℝ) =
      ((c : ℝ) + shiftRatH d m (r1 + c) (r0 + d - 2 - c) (e - c) - shiftRatH d m r1 r0 e) /
        (((d - m : ℕ) : ℝ) * ((d - 1 - m : ℕ) : ℝ)) := by
    push_cast; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]; ring
  rw [heq, show d - 1 - m = d - m - 1 by omega]
  exact div_le_div_of_nonneg_right hstep (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
theorem V_shiftRat_continuousOn (d m r1 r0 e : ℕ) :
    ContinuousOn (V_shiftRat d m r1 r0 e) (Set.Ici 0) :=
  (cliqueInterp_continuous d m _).continuousOn
theorem V_shiftRat_boundary_d (d r0 : ℕ) (t : ℝ) :
    V_shiftRat d d 0 r0 0 t ≤ Real.exp (-(d : ℝ) * t) := by
  unfold V_shiftRat; rw [cliqueInterp_d]
theorem V_shiftRat_antitone_r0 {d m r1 r0 e : ℕ} (hd8 : 8 ≤ d)
    (_hm1 : 1 ≤ m) (hmd : m ≤ d) (hr1e : r1 + e ≤ (d - 1) * (d - m)) {t : ℝ} (ht : 0 ≤ t) :
    V_shiftRat d m r1 (r0 + 1) e t ≤ V_shiftRat d m r1 r0 e t := by
  unfold V_shiftRat
  by_cases hm2 : m + 2 ≤ d
  · have hθle : thetaShiftRat d m r1 r0 e ≤ thetaShiftRat d m r1 (r0 + 1) e := by
      unfold thetaShiftRat
      rw [if_pos (by omega), if_pos (by omega)]
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (div_le_div_of_nonneg_right
          (add_le_add le_rfl (shiftRatH_mono_r0 (Nat.le_succ r0))) (Nat.cast_nonneg _)) _)
        (Nat.cast_nonneg _)
    exact cliqueInterp_antitone_theta (by omega : m < d) hθle (thetaShiftRat_le_one hm2 hr1e)
      (thetaShiftRat_base_nonneg hm2) le_rfl hmd ht
  · have : ¬ m ≤ d - 2 := by omega
    simp [thetaShiftRat, this]
theorem V_shiftRat_start_m1 {d r1 e : ℕ} {f : ℕ → ℝ → ℝ} (hd8 : 8 ≤ d)
    (hf0 : ∀ m, f m 0 = 1)
    (hfd : ∀ t, HasDerivAt (f d) (-(d : ℝ) * f d t) t)
    (hfm : ∀ m < d, ∀ t, HasDerivAt (f m) (-(m : ℝ) * f m t + (m * (d - m) : ℝ) * (f (m + 1) t - f m t)) t)
    (hr1 : r1 ≤ d - 1) {t : ℝ} (ht : 0 ≤ t) :
    f 1 t ≤ V_shiftRat d 1 r1 (d - 1 - r1) e t := by
  rw [← cliqueInterp_eq_clique_at_zero hf0 hfd hfm (by omega : 1 ≤ d) t]
  unfold V_shiftRat
  have hm2 : 1 + 2 ≤ d := by omega
  have hθ0 : thetaShiftRat d 1 r1 (d - 1 - r1) e ≤ 0 := by
    unfold thetaShiftRat
    rw [if_pos (by omega)]
    have hb_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb1_pos : (0 : ℝ) < ((d - 1 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hH_le : shiftRatH d 1 r1 (d - 1 - r1) e ≤ ((d - 1 - r1 : ℕ) : ℝ) :=
      le_trans (shiftRatH_le_min d 1 r1 (d - 1 - r1) e) (min_le_left _ _)
    have hsum : (r1 : ℝ) + shiftRatH d 1 r1 (d - 1 - r1) e ≤ ((d - 1 : ℕ) : ℝ) := by
      have : ((r1 : ℕ) : ℝ) + ((d - 1 - r1 : ℕ) : ℝ) = ((d - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_sub_of_le hr1
      linarith
    have hdiv : ((r1 : ℝ) + shiftRatH d 1 r1 (d - 1 - r1) e) / ((d - 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hb_pos).mpr hsum
    exact div_nonpos_of_nonpos_of_nonneg (by push_cast; linarith) (le_of_lt hb1_pos)
  exact cliqueInterp_antitone_theta (by omega : 1 < d) hθ0 zero_le_one
    (thetaShiftRat_base_nonneg hm2) le_rfl (by omega) ht
private def ShiftRatBellmanDeriv (d m r1 r0 e : ℕ) (a du w : Fin (d - m) → ℕ) (c : ℕ) (s : ℝ) : Prop :=
  -(m : ℝ) * V_shiftRat d m r1 r0 e s +
    muRate d m (thetaShiftRat d m r1 r0 e) *
      (cliqueInterp d (m + 1) (thetaShiftRat d m r1 r0 e) s - V_shiftRat d m r1 r0 e s) ≤
  -(((m + r1 + r0 : ℕ) : ℝ)) * V_shiftRat d m r1 r0 e s +
    ((∑ r : Fin (d - m), (a r : ℝ) * V_shiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) s) +
     (r0 : ℝ) * V_shiftRat d m (r1 + c) (r0 + d - 2 - c) (e - c) s)
theorem shiftRat_clause4_m_pred {d r1 r0 e : ℕ} (hd2 : 2 ≤ d)
    (hr1e : r1 + e ≤ (d - 1) * (d - (d - 1)))
    (a du w : Fin (d - (d - 1)) → ℕ) (ha_sum : ∑ r, a r = r1) (c : ℕ)
    {s : ℝ} (hs : 0 ≤ s) :
    ShiftRatBellmanDeriv d (d - 1) r1 r0 e a du w c s := by
  unfold ShiftRatBellmanDeriv V_shiftRat
  have hsucc : d - 1 + 1 = d := by omega
  have hθ0 : thetaShiftRat d (d - 1) r1 r0 e = 0 := by unfold thetaShiftRat; rw [if_neg (by omega)]
  have hθW : thetaShiftRat d (d - 1) (r1 + c) (r0 + d - 2 - c) (e - c) = 0 := by
    unfold thetaShiftRat; rw [if_neg (by omega)]
  have hB : ∑ r : Fin (d - (d - 1)), (a r : ℝ) * cliqueInterp d (d - 1 + 1)
      (thetaShiftRat d (d - 1 + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s =
      (r1 : ℝ) * cliqueInterp d d 0 s := by
    have hconst : ∀ r : Fin (d - (d - 1)),
        cliqueInterp d (d - 1 + 1) (thetaShiftRat d (d - 1 + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s =
          cliqueInterp d d 0 s := fun _ => by rw [hsucc, cliqueInterp_d, cliqueInterp_d]
    rw [Finset.sum_congr rfl (fun r _ => by rw [hconst r]), ← Finset.sum_mul]
    have hcast : ∑ r : Fin (d - (d - 1)), (a r : ℝ) = (r1 : ℝ) := by exact_mod_cast ha_sum
    rw [hcast]
  rw [hB, hθ0, hθW, hsucc, muRate_pred (by omega)]
  have hGnn : 0 ≤ cliqueInterp d (d - 1) 0 s - cliqueInterp d d 0 s := by
    have hbase : 0 ≤ xVal d (d - 1) 0 := by unfold xVal; simp
    have hG := (GVal_props (d := d) (m0 := d - 1) zero_le_one hbase).1 (d - 1) le_rfl (by omega) s hs
    rw [GVal_of_lt (by omega), hsucc] at hG
    unfold ZVal at hG
    have h1 : 0 ≤ Real.exp ((d : ℝ) * s) * (cliqueInterp d (d - 1) 0 s - cliqueInterp d d 0 s) := by linarith
    exact nonneg_of_mul_nonneg_right h1 (Real.exp_pos _)
  have hr1_le : (r1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
    have : d - (d - 1) = 1 := by omega
    rw [this, mul_one] at hr1e
    exact_mod_cast (by omega : r1 ≤ d - 1)
  push_cast
  nlinarith
theorem shiftRat_clause4_r0_zero {d m r1 e : ℕ} (hd4 : 4 ≤ d)
    (hm1 : 1 ≤ m) (hmlt : m < d) (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (a du w : Fin (d - m) → ℕ)
    (ha_sum : ∑ r, a r = r1) (hw_sum : ∑ r, w r = e)
    (hvec : ∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧
      r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1))
    (c : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ShiftRatBellmanDeriv d m r1 0 e a du w c s := by
  by_cases hpred : m = d - 1
  · subst hpred; exact shiftRat_clause4_m_pred (by omega) hr1e a du w ha_sum c hs
  by_cases hm2 : m = d - 2
  · subst hm2
    unfold ShiftRatBellmanDeriv V_shiftRat
    have hmu := muRate_thetaShiftRat (d := d) (m := d - 2) (r1 := r1) (r0 := 0) (e := e) (by omega)
    rw [shiftRatH_zero_left, add_zero] at hmu
    have hm1_eq : d - 2 + 1 = d - 1 := by omega
    have hB : ∑ r : Fin (d - (d - 2)), (a r : ℝ) * cliqueInterp d (d - 2 + 1)
        (thetaShiftRat d (d - 2 + 1) (r1 - a r + du r) (0 + w r) (e - w r)) s =
        (r1 : ℝ) * cliqueInterp d (d - 2 + 1) (thetaShiftRat d (d - 2) r1 0 e) s := by
      have hconst : ∀ r : Fin (d - (d - 2)),
          cliqueInterp d (d - 2 + 1) (thetaShiftRat d (d - 2 + 1) (r1 - a r + du r) (0 + w r) (e - w r)) s =
            cliqueInterp d (d - 2 + 1) (thetaShiftRat d (d - 2) r1 0 e) s := fun _ => by
        rw [hm1_eq]; exact cliqueInterp_pred_const (by omega) _ _ s
      rw [Finset.sum_congr rfl (fun r _ => by rw [hconst r]), ← Finset.sum_mul]
      have hcast : ∑ r : Fin (d - (d - 2)), (a r : ℝ) = (r1 : ℝ) := by exact_mod_cast ha_sum
      rw [hcast]
    rw [hB, hmu]; push_cast; linarith
  have hm3 : m + 3 ≤ d := by omega
  unfold ShiftRatBellmanDeriv V_shiftRat
  have hmu := muRate_thetaShiftRat (d := d) (m := m) (r1 := r1) (r0 := 0) (e := e) (by omega)
  rw [shiftRatH_zero_left, add_zero] at hmu
  rw [hmu]
  suffices hB : (r1 : ℝ) * cliqueInterp d (m + 1) (thetaShiftRat d m r1 0 e) s ≤
      ∑ r : Fin (d - m), (a r : ℝ) * cliqueInterp d (m + 1)
        (thetaShiftRat d (m + 1) (r1 - a r + du r) (0 + w r) (e - w r)) s by
    push_cast; linarith
  let b : ℕ := d - m
  have hb3 : 3 ≤ b := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb2_pos : (0 : ℝ) < ((b - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdm1 : d - (m + 1) = b - 1 := by omega
  have hdm2 : d - 1 - (m + 1) = b - 2 := by omega
  let I : Set ℝ := Set.Icc 0 (min (r1 : ℝ) ((d - 1 : ℕ) : ℝ))
  let Rmax : ℝ → ℝ := fun x => min ((r1 : ℝ) + ((d - 1 : ℕ) : ℝ) - 2 * x) (((d - 1) * (b - 1) : ℕ) : ℝ)
  let θmax : ℝ → ℝ := fun x => (Rmax x / ((b - 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) / ((b - 2 : ℕ) : ℝ)
  let θ0 : ℝ := -(((m + 1 : ℕ) : ℝ) / ((b - 2 : ℕ) : ℝ))
  have hbase0 : 0 ≤ xVal d (m + 1) θ0 := by
    unfold xVal
    have hcast : (d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ) = ((b - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]; dsimp only [θ0]; rw [neg_mul, div_mul_cancel₀ _ (ne_of_gt hb2_pos)]; linarith
  have hθmax_mem : ∀ x ∈ I, θmax x ∈ Set.Icc θ0 1 := by
    intro x hx
    have hx_r1 : x ≤ (r1 : ℝ) := le_trans hx.2 (min_le_left _ _)
    have hx_d1 : x ≤ ((d - 1 : ℕ) : ℝ) := le_trans hx.2 (min_le_right _ _)
    have hRnn : 0 ≤ Rmax x := le_min (by linarith) (Nat.cast_nonneg _)
    have hRle : Rmax x ≤ ((d - 1 : ℕ) : ℝ) * ((b - 1 : ℕ) : ℝ) :=
      le_trans (min_le_right _ _) (by rw [Nat.cast_mul])
    constructor
    · dsimp only [θmax, θ0]; rw [sub_div]
      linarith [div_nonneg (div_nonneg hRnn (le_of_lt hb1_pos)) (le_of_lt hb2_pos)]
    · dsimp only [θmax]; rw [div_le_one hb2_pos]
      have hdiv : Rmax x / ((b - 1 : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := (div_le_iff₀ hb1_pos).mpr hRle
      have hsub : ((d - 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + ((b - 2 : ℕ) : ℝ) := by
        have h : d - 1 = (m + 1) + (b - 2) := by omega
        exact_mod_cast h
      linarith
  have hθmax_anti : Antitone θmax := fun x y hxy =>
    div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right
      (min_le_min (by linarith) le_rfl) (le_of_lt hb1_pos)) _) (le_of_lt hb2_pos)
  have hθmax_concave : ConcaveOn ℝ I θmax := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x _ y _ p q hp hq hpq
    have hq' : q = 1 - p := by linarith
    simp only [smul_eq_mul]
    have hRc : p * Rmax x + q * Rmax y ≤ Rmax (p * x + q * y) := by
      dsimp only [Rmax]
      refine le_min ?_ ?_
      · exact le_trans
          (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hp)
            (mul_le_mul_of_nonneg_left (min_le_left _ _) hq))
          (le_of_eq (by rw [hq']; ring))
      · exact le_trans
          (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hp)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hq))
          (le_of_eq (by rw [hq']; ring))
    dsimp only [θmax]
    have hlin : p * ((Rmax x / ((b - 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) / ((b - 2 : ℕ) : ℝ)) +
        q * ((Rmax y / ((b - 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) / ((b - 2 : ℕ) : ℝ)) =
        ((p * Rmax x + q * Rmax y) / ((b - 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) / ((b - 2 : ℕ) : ℝ) := by
      field_simp [ne_of_gt hb1_pos, ne_of_gt hb2_pos]; rw [hq']; ring
    rw [hlin]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right hRc (le_of_lt hb1_pos)) _)
      (le_of_lt hb2_pos)
  let φ : ℝ → ℝ := fun x => cliqueInterp d (m + 1) (θmax x) s
  have hF_anti : AntitoneOn (fun θ => cliqueInterp d (m + 1) θ s) (Set.Icc θ0 1) := by
    intro θ₁ h₁ θ₂ h₂ hle
    have hb1 : 0 ≤ xVal d (m + 1) θ₁ := by
      unfold xVal at hbase0 ⊢
      have hcast : (d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ) = ((b - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast] at hbase0 ⊢; nlinarith [h₁.1]
    exact cliqueInterp_antitone_theta (by omega : m + 1 < d) hle h₂.2 hb1 le_rfl (by omega) hs
  have hF_conv : ConvexOn ℝ (Set.Icc θ0 1) (fun θ => cliqueInterp d (m + 1) θ s) :=
    cliqueInterp_convexOn_theta (by omega) hs hbase0
  have hφ_mono : MonotoneOn φ I := fun x hx y hy hxy => hF_anti (hθmax_mem y hy) (hθmax_mem x hx) (hθmax_anti hxy)
  have hφ_conv : ConvexOn ℝ I φ := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy p q hp hq hpq
    have hcomb_mem : p * θmax x + q * θmax y ∈ Set.Icc θ0 1 := by
      simpa only [smul_eq_mul] using (convex_Icc θ0 1) (hθmax_mem x hx) (hθmax_mem y hy) hp hq hpq
    have h1 : φ (p * x + q * y) ≤ cliqueInterp d (m + 1) (p * θmax x + q * θmax y) s := by
      have hc := hθmax_concave.2 hx hy hp hq hpq; simp only [smul_eq_mul] at hc
      have hxy_mem : p * x + q * y ∈ I := by
        simpa only [smul_eq_mul] using (convex_Icc (0 : ℝ) (min (r1 : ℝ) ((d - 1 : ℕ) : ℝ))) hx hy hp hq hpq
      exact hF_anti hcomb_mem (hθmax_mem _ hxy_mem) hc
    have h2 := hF_conv.2 (hθmax_mem x hx) (hθmax_mem y hy) hp hq hpq
    simp only [smul_eq_mul] at h2 ⊢; exact le_trans h1 h2
  have hh_conv : ConvexOn ℝ I (fun x => x * φ x) :=
    mul_convexOn_of_monotoneOn_convexOn (fun x hx => hx.1) hφ_mono hφ_conv
  have hpt : ∀ r : Fin (d - m), (a r : ℝ) * φ (a r : ℝ) ≤
      (a r : ℝ) * cliqueInterp d (m + 1) (thetaShiftRat d (m + 1) (r1 - a r + du r) (0 + w r) (e - w r)) s := by
    intro r
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have har_le_r1 : a r ≤ r1 := by rw [← ha_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    have har_mem : (a r : ℝ) ∈ I :=
      ⟨Nat.cast_nonneg _, le_min (Nat.cast_le.mpr har_le_r1) (Nat.cast_le.mpr (by have := (hvec r).1; omega))⟩
    have hH' := shiftRatH_le_min d (m + 1) (r1 - a r + du r) (0 + w r) (e - w r)
    have hRle : ((r1 - a r + du r : ℕ) : ℝ) + shiftRatH d (m + 1) (r1 - a r + du r) (0 + w r) (e - w r) ≤ Rmax (a r : ℝ) := by
      obtain ⟨h1, _, h3⟩ := hvec r
      dsimp only [Rmax]
      refine le_min ?_ ?_
      · have hHw : shiftRatH d (m + 1) (r1 - a r + du r) (0 + w r) (e - w r) ≤ (w r : ℝ) := by
          simpa using le_trans hH' (min_le_left _ _)
        have hsub_cast : ((r1 - a r + du r : ℕ) : ℝ) = (r1 : ℝ) - (a r : ℝ) + (du r : ℝ) := by
          rw [Nat.cast_add, Nat.cast_sub har_le_r1]
        have h1' : (a r : ℝ) + (du r : ℝ) + (w r : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      · have hHe : shiftRatH d (m + 1) (r1 - a r + du r) (0 + w r) (e - w r) ≤ ((e - w r : ℕ) : ℝ) :=
          le_trans hH' (min_le_right _ _)
        have h3' : ((r1 - a r + du r : ℕ) : ℝ) + ((e - w r : ℕ) : ℝ) ≤ (((d - 1) * (b - 1) : ℕ) : ℝ) := by
          exact_mod_cast h3
        linarith
    have hθ_le : thetaShiftRat d (m + 1) (r1 - a r + du r) (0 + w r) (e - w r) ≤ θmax (a r : ℝ) := by
      unfold thetaShiftRat; rw [if_pos (by omega), hdm1, hdm2]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right hRle (le_of_lt hb1_pos)) _)
        (le_of_lt hb2_pos)
    have hθ_ge0 : θ0 ≤ thetaShiftRat d (m + 1) (r1 - a r + du r) (0 + w r) (e - w r) := by
      unfold thetaShiftRat; rw [if_pos (by omega), hdm1, hdm2, sub_div]
      dsimp only [θ0]
      have hnum_nn : 0 ≤ ((r1 - a r + du r : ℕ) : ℝ) +
          shiftRatH d (m + 1) (r1 - a r + du r) (0 + w r) (e - w r) :=
        add_nonneg (Nat.cast_nonneg _) (shiftRatH_nonneg d (m + 1) _ _ _)
      linarith [div_nonneg (div_nonneg hnum_nn (le_of_lt hb1_pos)) (le_of_lt hb2_pos)]
    exact hF_anti ⟨hθ_ge0, le_trans hθ_le (hθmax_mem _ har_mem).2⟩ (hθmax_mem _ har_mem) hθ_le
  have hjensen : ((r1 : ℝ) / (b : ℝ)) * φ ((r1 : ℝ) / (b : ℝ)) ≤
      ∑ r : Fin (d - m), ((1 : ℝ) / (b : ℝ)) * ((a r : ℝ) * φ (a r : ℝ)) := by
    have hsum_w : ∑ _r : Fin (d - m), ((1 : ℝ) / (b : ℝ)) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
      exact mul_inv_cancel₀ (ne_of_gt hb_pos)
    have hmem_a : ∀ r ∈ (Finset.univ : Finset (Fin (d - m))), (a r : ℝ) ∈ I := fun r _ => by
      have har_le_r1 : a r ≤ r1 := by rw [← ha_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      exact ⟨Nat.cast_nonneg _, le_min (Nat.cast_le.mpr har_le_r1) (Nat.cast_le.mpr (by have := (hvec r).1; omega))⟩
    have havg : ∑ r : Fin (d - m), ((1 : ℝ) / (b : ℝ)) * (a r : ℝ) = (r1 : ℝ) / (b : ℝ) := by
      rw [← Finset.mul_sum]; have hcast : ∑ r : Fin (d - m), (a r : ℝ) = (r1 : ℝ) := by exact_mod_cast ha_sum
      rw [hcast]; ring
    have hj := hh_conv.map_sum_le (fun _ _ => div_nonneg zero_le_one (le_of_lt hb_pos)) hsum_w hmem_a
    simp only [smul_eq_mul] at hj; rwa [havg] at hj
  have hmean_mem : (r1 : ℝ) / (b : ℝ) ∈ I := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hb_pos), le_min ?_ ?_⟩
    · exact div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.mpr (by omega))
    · rw [div_le_iff₀ hb_pos]; exact_mod_cast (by omega : r1 ≤ (d - 1) * (d - m))
  have hθ_mean_le : θmax ((r1 : ℝ) / (b : ℝ)) ≤ thetaShiftRat d m r1 0 e := by
    have hcons : (((r1 : ℝ) + ((d - 1 : ℕ) : ℝ) - 2 * ((r1 : ℝ) / (b : ℝ))) / ((b - 1 : ℕ) : ℝ) -
        ((m + 1 : ℕ) : ℝ)) / ((b - 2 : ℕ) : ℝ) = thetaShiftRat d m r1 0 e := by
      unfold thetaShiftRat; rw [if_pos (by omega), shiftRatH_zero_left, add_zero]
      have hd1 : ((d - 1 : ℕ) : ℝ) = (m : ℝ) + ((b - 1 : ℕ) : ℝ) := by
        have h : d - 1 = m + (b - 1) := by omega
        exact_mod_cast h
      have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hb2 : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
      have hdm1' : ((d - 1 - m : ℕ) : ℝ) = ((b - 1 : ℕ) : ℝ) := by congr 1; omega
      rw [hdm1']; change (((r1 : ℝ) + ((d - 1 : ℕ) : ℝ) - 2 * ((r1 : ℝ) / (b : ℝ))) / ((b - 1 : ℕ) : ℝ) -
        ((m + 1 : ℕ) : ℝ)) / ((b - 2 : ℕ) : ℝ) = ((r1 : ℝ) / (b : ℝ) - (m : ℝ)) / ((b - 1 : ℕ) : ℝ)
      field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos, ne_of_gt hb2_pos]; rw [hd1, hb1, hb2]; push_cast; ring
    rw [← hcons]; dsimp only [θmax]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right (min_le_left _ _) (le_of_lt hb1_pos)) _)
      (le_of_lt hb2_pos)
  have hφ_ge : cliqueInterp d (m + 1) (thetaShiftRat d m r1 0 e) s ≤ φ ((r1 : ℝ) / (b : ℝ)) :=
    hF_anti (hθmax_mem _ hmean_mem) ⟨le_trans (hθmax_mem _ hmean_mem).1 hθ_mean_le,
      thetaShiftRat_le_one (by omega) hr1e⟩ hθ_mean_le
  have h1 := le_trans (mul_le_mul_of_nonneg_left hφ_ge (div_nonneg (Nat.cast_nonneg _) (le_of_lt hb_pos))) hjensen
  have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hb_pos)
  have hL : (b : ℝ) * (((r1 : ℝ) / (b : ℝ)) * cliqueInterp d (m + 1) (thetaShiftRat d m r1 0 e) s) =
      (r1 : ℝ) * cliqueInterp d (m + 1) (thetaShiftRat d m r1 0 e) s := by field_simp [ne_of_gt hb_pos]
  have hR : (b : ℝ) * (∑ r : Fin (d - m), ((1 : ℝ) / (b : ℝ)) * ((a r : ℝ) * φ (a r : ℝ))) =
      ∑ r : Fin (d - m), (a r : ℝ) * φ (a r : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_; field_simp [ne_of_gt hb_pos]
  rw [hL, hR] at hmul
  exact le_trans hmul (Finset.sum_le_sum fun r _ => hpt r)
theorem shiftRat_clause4_e_zero {d m r1 r0 : ℕ} (hd4 : 4 ≤ d)
    (hm1 : 1 ≤ m) (hmlt : m < d) (hr1 : r1 ≤ (d - 1) * (d - m))
    (a du w : Fin (d - m) → ℕ)
    (ha_sum : ∑ r, a r = r1) (hw_sum : ∑ r, w r = 0)
    (hvec : ∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧
      r1 - a r + du r + (0 - w r) ≤ (d - 1) * (d - m - 1))
    (c : ℕ) (hc : c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ 0) {s : ℝ} (hs : 0 ≤ s) :
    ShiftRatBellmanDeriv d m r1 r0 0 a du w c s := by
  have hc0 : c = 0 := by omega
  have hw0 : ∀ r, w r = 0 := fun r => by
    have hle : w r ≤ ∑ r', w r' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    omega
  subst hc0
  have h0 := shiftRat_clause4_r0_zero hd4 hm1 hmlt (by omega : r1 + 0 ≤ (d - 1) * (d - m))
    a du w ha_sum hw_sum hvec 0 hs
  unfold ShiftRatBellmanDeriv V_shiftRat at h0 ⊢
  have hθ_eq : thetaShiftRat d m r1 r0 0 = thetaShiftRat d m r1 0 0 := by
    unfold thetaShiftRat; simp [shiftRatH_zero_right]
  have hθW_eq : thetaShiftRat d m (r1 + 0) (r0 + d - 2 - 0) (0 - 0) = thetaShiftRat d m r1 0 0 := by
    unfold thetaShiftRat; simp [shiftRatH_zero_right]
  have hB_eq : ∀ r : Fin (d - m),
      thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (0 - w r) =
      thetaShiftRat d (m + 1) (r1 - a r + du r) (0 + w r) (0 - w r) := fun r => by
    unfold thetaShiftRat; simp [hw0 r, shiftRatH_zero_right]
  rw [hθ_eq, hθW_eq, Finset.sum_congr rfl (fun r _ => by rw [hB_eq r])]
  push_cast at h0 ⊢; linarith
theorem shiftRat_clause4_m_pred2 {d r1 r0 e : ℕ} (hd4 : 4 ≤ d)
    (hr1e : r1 + e ≤ (d - 1) * (d - (d - 2)))
    (a du w : Fin (d - (d - 2)) → ℕ)
    (ha_sum : ∑ r, a r = r1) (hw_sum : ∑ r, w r = e)
    (hvec : ∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - (d - 2) - 1 ∧
      r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - (d - 2) - 1))
    (c : ℕ) (hc : c ≤ d - (d - 2) ∧ c ≤ d - 1 ∧ c ≤ e) {s : ℝ} (hs : 0 ≤ s) :
    ShiftRatBellmanDeriv d (d - 2) r1 r0 e a du w c s := by
  by_cases hr0 : r0 = 0
  · subst hr0; exact shiftRat_clause4_r0_zero hd4 (by omega) (by omega) hr1e a du w ha_sum hw_sum hvec c hs
  by_cases he0 : e = 0
  · subst he0; exact shiftRat_clause4_e_zero hd4 (by omega) (by omega) (by omega) a du w ha_sum hw_sum hvec c hc hs
  have hr0_pos : 1 ≤ r0 := Nat.pos_of_ne_zero hr0
  have he_pos : 1 ≤ e := Nat.pos_of_ne_zero he0
  unfold ShiftRatBellmanDeriv V_shiftRat
  have hmu := muRate_thetaShiftRat (d := d) (m := d - 2) (r1 := r1) (r0 := r0) (e := e) (by omega)
  have hm1_eq : d - 2 + 1 = d - 1 := by omega
  have hB : ∑ r : Fin (d - (d - 2)), (a r : ℝ) * cliqueInterp d (d - 2 + 1)
      (thetaShiftRat d (d - 2 + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s =
      (r1 : ℝ) * cliqueInterp d (d - 2 + 1) (thetaShiftRat d (d - 2) r1 r0 e) s := by
    have hconst : ∀ r : Fin (d - (d - 2)),
        cliqueInterp d (d - 2 + 1) (thetaShiftRat d (d - 2 + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s =
          cliqueInterp d (d - 2 + 1) (thetaShiftRat d (d - 2) r1 r0 e) s := fun _ => by
      rw [hm1_eq]; exact cliqueInterp_pred_const (by omega) _ _ s
    rw [Finset.sum_congr rfl (fun r _ => by rw [hconst r]), ← Finset.sum_mul]
    have hcast : ∑ r : Fin (d - (d - 2)), (a r : ℝ) = (r1 : ℝ) := by exact_mod_cast ha_sum
    rw [hcast]
  rw [hB, hmu]
  let θ₀ := thetaShiftRat d (d - 2) r1 r0 e
  let θW := thetaShiftRat d (d - 2) (r1 + c) (r0 + d - 2 - c) (e - c)
  let H₀ := shiftRatH d (d - 2) r1 r0 e
  suffices hZ : 0 ≤ (r0 : ℝ) * ZVal d (d - 2) θW s - ((r0 : ℝ) - H₀) * ZVal d (d - 2) θ₀ s -
      H₀ * ZVal d (d - 1) θ₀ s by
    have hmul : 0 ≤ Real.exp ((d : ℝ) * s) *
        (((r0 : ℝ) * cliqueInterp d (d - 2) θW s - ((r0 : ℝ) - H₀) * cliqueInterp d (d - 2) θ₀ s -
          H₀ * cliqueInterp d (d - 1) θ₀ s)) := by
      unfold ZVal at hZ; linarith
    have hF := nonneg_of_mul_nonneg_right hmul (Real.exp_pos _)
    rw [hm1_eq]; push_cast; dsimp only [θ₀, θW, H₀] at hF ⊢; linarith
  have hθ0_le1 : θ₀ ≤ 1 := thetaShiftRat_le_one (by omega) hr1e
  have hθW_le1 : θW ≤ 1 := thetaShiftRat_le_one (by omega) (by omega)
  have hbase0 : 0 ≤ xVal d (d - 2) θ₀ := thetaShiftRat_base_nonneg (by omega)
  have hbaseW : 0 ≤ xVal d (d - 2) θW := thetaShiftRat_base_nonneg (by omega)
  have hG_W_nn : 0 ≤ ZVal d (d - 2) θW s - ZVal d (d - 1) θ₀ s := by
    have hG := (GVal_props (d := d) (m0 := d - 2) hθW_le1 hbaseW).1 (d - 2) le_rfl (by omega) s hs
    rw [GVal_of_lt (by omega), hm1_eq] at hG
    have hpred : ZVal d (d - 1) θW s = ZVal d (d - 1) θ₀ s := by
      unfold ZVal; rw [cliqueInterp_pred_const (by omega) θW θ₀ s]
    linarith
  by_cases hr1_le2 : r1 ≤ 2
  ·
    have hH0_eq : H₀ = min (r0 : ℝ) (e : ℝ) := by
      dsimp only [H₀]; unfold shiftRatH; rw [if_pos (by omega)]
    by_cases hre : r0 ≤ e
    · have hH0 : H₀ = (r0 : ℝ) := by rw [hH0_eq]; exact min_eq_left (Nat.cast_le.mpr hre)
      rw [hH0, sub_self, zero_mul, sub_zero]
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) r0) hG_W_nn; linarith
    · have hH0 : H₀ = (e : ℝ) := by rw [hH0_eq]; exact min_eq_right (Nat.cast_le.mpr (by omega))
      have hθW_le0 : θW ≤ θ₀ := by
        dsimp only [θW, θ₀]; unfold thetaShiftRat; rw [if_pos (by omega), if_pos (by omega)]
        have hHW : shiftRatH d (d - 2) (r1 + c) (r0 + d - 2 - c) (e - c) ≤ ((e - c : ℕ) : ℝ) :=
          le_trans (shiftRatH_le_min d (d - 2) _ _ _) (min_le_right _ _)
        have hsum : ((r1 + c : ℕ) : ℝ) + shiftRatH d (d - 2) (r1 + c) (r0 + d - 2 - c) (e - c) ≤
            (r1 : ℝ) + H₀ := by
          rw [hH0]
          have hadd : ((r1 + c : ℕ) : ℝ) + ((e - c : ℕ) : ℝ) = (r1 : ℝ) + (e : ℝ) := by
            have h : (r1 + c) + (e - c) = r1 + e := by omega
            exact_mod_cast h
          linarith
        exact div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)) _)
          (Nat.cast_nonneg _)
      have hZW_ge := (ZVal_antitone_theta (by omega : d - 2 < d) hθW_le0 hθ0_le1 hbaseW).1
        (d - 2) le_rfl (by omega) s hs
      have hr0_ge : 0 ≤ (r0 : ℝ) - H₀ := by rw [hH0]; have : (e : ℝ) ≤ (r0 : ℝ) := Nat.cast_le.mpr (by omega); linarith
      have h1 := mul_nonneg hr0_ge (sub_nonneg.mpr hZW_ge)
      have h2 := mul_nonneg (shiftRatH_nonneg d (d - 2) r1 r0 e) hG_W_nn
      linarith
  ·
    have hr1_ge3 : 3 ≤ r1 := by omega
    have hr1e2 : r1 + e ≤ 2 * (d - 1) := by
      have h2 : d - (d - 2) = 2 := by omega
      rw [h2] at hr1e; linarith
    let xWs : ℝ := min ((d - 1 : ℕ) : ℝ) (((r1 : ℝ) + (e : ℝ)) / 2)
    let θWs : ℝ := xWs - ((d - 2 : ℕ) : ℝ)
    have hθWs_le1 : θWs ≤ 1 := by
      dsimp only [θWs, xWs]
      have hd12 : ((d - 1 : ℕ) : ℝ) = ((d - 2 : ℕ) : ℝ) + 1 := by
        have h : d - 1 = d - 2 + 1 := by omega
        exact_mod_cast h
      linarith [min_le_left ((d - 1 : ℕ) : ℝ) (((r1 : ℝ) + (e : ℝ)) / 2)]
    have hθW_le_Ws : θW ≤ θWs := by
      dsimp only [θW, θWs, xWs]; unfold thetaShiftRat; rw [if_pos (by omega)]
      have h1 : d - (d - 2) = 2 := by omega
      have h2 : d - 1 - (d - 2) = 1 := by omega
      rw [h1, h2]; simp only [Nat.cast_ofNat, Nat.cast_one, div_one]
      have hHW := le_trans (shiftRatH_le_min d (d - 2) (r1 + c) (r0 + d - 2 - c) (e - c)) (min_le_right _ _)
      have hsum : ((r1 + c : ℕ) : ℝ) + shiftRatH d (d - 2) (r1 + c) (r0 + d - 2 - c) (e - c) ≤ (r1 : ℝ) + (e : ℝ) := by
        have hnat : (r1 + c) + (e - c) = r1 + e := by omega
        have hcast : ((r1 + c : ℕ) : ℝ) + ((e - c : ℕ) : ℝ) = (r1 : ℝ) + (e : ℝ) := by exact_mod_cast hnat
        linarith
      have hdiv2 : (((r1 + c : ℕ) : ℝ) + shiftRatH d (d - 2) (r1 + c) (r0 + d - 2 - c) (e - c)) / 2 ≤
          ((r1 : ℝ) + (e : ℝ)) / 2 := by linarith
      have hdiv1 : (((r1 + c : ℕ) : ℝ) + shiftRatH d (d - 2) (r1 + c) (r0 + d - 2 - c) (e - c)) / 2 ≤ ((d - 1 : ℕ) : ℝ) := by
        have hcast : (r1 : ℝ) + (e : ℝ) ≤ 2 * ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hr1e2
        linarith
      linarith [le_min hdiv1 hdiv2]
    have hZ_Ws := (ZVal_antitone_theta (by omega : d - 2 < d) hθW_le_Ws hθWs_le1 hbaseW).1
      (d - 2) le_rfl (by omega) s hs
    suffices hΔ : 0 ≤ (r0 : ℝ) * ZVal d (d - 2) θWs s - ((r0 : ℝ) - H₀) * ZVal d (d - 2) θ₀ s -
        H₀ * ZVal d (d - 1) θ₀ s by
      have := mul_le_mul_of_nonneg_left hZ_Ws (Nat.cast_nonneg (α := ℝ) r0); linarith
    have hx0_eq : xVal d (d - 2) θ₀ = ((r1 : ℝ) + H₀) / 2 := by
      rw [xVal_thetaShiftRat (by omega)]
      have h2 : d - (d - 2) = 2 := by omega
      rw [h2]; simp [H₀]
    have hxWs_eq : xVal d (d - 2) θWs = xWs := by
      unfold xVal; dsimp only [θWs]
      have h1 : (d : ℝ) - 1 - ((d - 2 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [h1]; ring
    have hx0_gt1 : 1 < xVal d (d - 2) θ₀ := by
      rw [hx0_eq]; have : (3 : ℝ) ≤ (r1 : ℝ) := Nat.cast_le.mpr hr1_ge3
      linarith [shiftRatH_nonneg d (d - 2) r1 r0 e]
    have hxWs_ge_x0 : xVal d (d - 2) θ₀ ≤ xWs := by
      rw [hx0_eq]; dsimp only [xWs]
      have hH := le_trans (shiftRatH_le_min d (d - 2) r1 r0 e) (min_le_right _ _)
      have hcast : (r1 : ℝ) + (e : ℝ) ≤ 2 * ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hr1e2
      exact le_min (by linarith) (by linarith)
    refine ode_nonneg_of_deriv
      (g := fun t => (r0 : ℝ) * ZVal d (d - 2) θWs t - ((r0 : ℝ) - H₀) * ZVal d (d - 2) θ₀ t -
        H₀ * ZVal d (d - 1) θ₀ t)
      (lam := 2 * xWs - 2)
      (by simp [ZVal_zero])
      (fun t _ => (((ZVal_hasDerivAt (by omega : d - 2 < d) θWs t).const_mul (r0 : ℝ)).sub
        ((ZVal_hasDerivAt (by omega : d - 2 < d) θ₀ t).const_mul ((r0 : ℝ) - H₀))).sub
        ((ZVal_hasDerivAt (by omega : d - 1 < d) θ₀ t).const_mul H₀))
      (fun t ht => ?_) hs
    have hmu0 : muRate d (d - 2) θ₀ = 2 * xVal d (d - 2) θ₀ := by
      unfold muRate
      have h2 : d - (d - 2) = 2 := by omega
      rw [h2]; simp
    have hmuWs : muRate d (d - 2) θWs = 2 * xWs := by
      unfold muRate; rw [hxWs_eq]
      have h2 : d - (d - 2) = 2 := by omega
      rw [h2]; simp
    have hmu1 : muRate d (d - 1) θ₀ = ((d - 1 : ℕ) : ℝ) := muRate_pred (by omega) θ₀
    have hb2 : ((d - (d - 2) : ℕ) : ℝ) = 2 := by
      have h : d - (d - 2) = 2 := by omega
      exact_mod_cast h
    have hb1 : ((d - (d - 1) : ℕ) : ℝ) = 1 := by
      have h : d - (d - 1) = 1 := by omega
      exact_mod_cast h
    have hZ_d : ZVal d (d - 1 + 1) θ₀ t = 1 := by rw [show d - 1 + 1 = d by omega, ZVal_d]
    have hZ1_eq : ZVal d (d - 2 + 1) θWs t = ZVal d (d - 1) θ₀ t := by
      rw [hm1_eq]; unfold ZVal; rw [cliqueInterp_pred_const (by omega) θWs θ₀ t]
    have hZ1_eq0 : ZVal d (d - 2 + 1) θ₀ t = ZVal d (d - 1) θ₀ t := by rw [hm1_eq]
    have hG0_eq : ZVal d (d - 2) θ₀ t - ZVal d (d - 1) θ₀ t = GVal d (d - 2) θ₀ t := by
      rw [GVal_of_lt (by omega), hm1_eq]
    have hG1_eq : ZVal d (d - 1) θ₀ t - 1 = GVal d (d - 1) θ₀ t := by
      rw [GVal_of_lt (by omega), show d - 1 + 1 = d by omega, ZVal_d]
    have halg : (((r0 : ℝ) * (-(muRate d (d - 2) θWs - ((d - (d - 2) : ℕ) : ℝ)) * ZVal d (d - 2) θWs t +
            muRate d (d - 2) θWs * ZVal d (d - 2 + 1) θWs t) -
          ((r0 : ℝ) - H₀) * (-(muRate d (d - 2) θ₀ - ((d - (d - 2) : ℕ) : ℝ)) * ZVal d (d - 2) θ₀ t +
            muRate d (d - 2) θ₀ * ZVal d (d - 2 + 1) θ₀ t)) -
          H₀ * (-(muRate d (d - 1) θ₀ - ((d - (d - 1) : ℕ) : ℝ)) * ZVal d (d - 1) θ₀ t +
            muRate d (d - 1) θ₀ * ZVal d (d - 1 + 1) θ₀ t)) +
        (2 * xWs - 2) * ((r0 : ℝ) * ZVal d (d - 2) θWs t - ((r0 : ℝ) - H₀) * ZVal d (d - 2) θ₀ t -
          H₀ * ZVal d (d - 1) θ₀ t) =
        H₀ * (ZVal d (d - 1) θ₀ t + ((d - 1 : ℕ) : ℝ) * GVal d (d - 1) θ₀ t) -
        2 * ((r0 : ℝ) - H₀) * (xWs - xVal d (d - 2) θ₀) * GVal d (d - 2) θ₀ t := by
      rw [hmu0, hmuWs, hmu1, hb2, hb1, hZ_d, hZ1_eq, hZ1_eq0, ← hG0_eq, ← hG1_eq]; ring
    rw [halg]
    have hG'0 := GVal_deriv_nonneg hθ0_le1 hbase0 (d - 2) le_rfl (by omega) t ht
    rw [hmu0, hb2, hm1_eq, hmu1] at hG'0
    have hG0_bound : 2 * (xVal d (d - 2) θ₀ - 1) * GVal d (d - 2) θ₀ t ≤
        ZVal d (d - 1) θ₀ t + ((d - 1 : ℕ) : ℝ) * GVal d (d - 1) θ₀ t := by linarith
    have hr0_H : 0 ≤ (r0 : ℝ) - H₀ := by linarith [le_trans (shiftRatH_le_min d (d - 2) r1 r0 e) (min_le_left _ _)]
    have hcubic : ((r0 : ℝ) - H₀) * (xWs - xVal d (d - 2) θ₀) ≤ H₀ * (xVal d (d - 2) θ₀ - 1) := by
      have hxWs_le : xWs - xVal d (d - 2) θ₀ ≤ ((e : ℝ) - H₀) / 2 := by
        rw [hx0_eq]; linarith [min_le_right ((d - 1 : ℕ) : ℝ) (((r1 : ℝ) + (e : ℝ)) / 2)]
      have hstep1 : ((r0 : ℝ) - H₀) * (xWs - xVal d (d - 2) θ₀) ≤ ((r0 : ℝ) - H₀) * (((e : ℝ) - H₀) / 2) :=
        mul_le_mul_of_nonneg_left hxWs_le hr0_H
      suffices hRineq : (r0 : ℝ) * (e : ℝ) ≤ H₀ * (((r1 : ℝ) - 2) + (r0 : ℝ) + (e : ℝ)) by
        rw [hx0_eq] at hstep1 ⊢
        linarith [show (r0 : ℝ) * (e : ℝ) - H₀ * (((r1 : ℝ) - 2) + (r0 : ℝ) + (e : ℝ)) =
          2 * ((r0 : ℝ) - H₀) * (((e : ℝ) - H₀) / 2) - 2 * H₀ * (((r1 : ℝ) + H₀) / 2 - 1) by ring]
      have hgeR : shiftRatR (5 * (r0 : ℝ) / (5 + shiftRatYs d (d - 2) r1)) (e : ℝ) ≤ H₀ :=
        shiftRatH_ge_R (by omega)
      have hfac_nn : 0 ≤ ((r1 : ℝ) - 2) + (r0 : ℝ) + (e : ℝ) := by
        have h3 : (3 : ℝ) ≤ (r1 : ℝ) := Nat.cast_le.mpr hr1_ge3
        linarith [Nat.cast_nonneg (α := ℝ) r0, Nat.cast_nonneg (α := ℝ) e]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hgeR hfac_nn)
      let ys := shiftRatYs d (d - 2) r1
      let k := 5 + ys
      have hys_eq : ys = ((r1 : ℝ) - 2) / (2 * ((d - 2 : ℕ) : ℝ)) := by
        dsimp only [ys]; unfold shiftRatYs
        have h2 : d - (d - 2) = 2 := by omega
        rw [h2]; simp only [Nat.cast_ofNat]
        have hpos : 0 ≤ ((r1 : ℝ) - 2) / (((d - 2 : ℕ) : ℝ) * 2) :=
          div_nonneg (by have : (3 : ℝ) ≤ (r1 : ℝ) := Nat.cast_le.mpr hr1_ge3; linarith) (by positivity)
        rw [max_eq_right hpos, mul_comm]
      have hys_nn : 0 ≤ ys := shiftRatYs_nonneg d (d - 2) r1
      have hys_le1 : ys ≤ 1 := shiftRatYs_le_one (by omega) (by omega) (by omega)
      have hk_pos : 0 < k := by dsimp only [k]; linarith
      have hr0_p : (0 : ℝ) < (r0 : ℝ) := Nat.cast_pos.mpr hr0_pos
      have he_p : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
      have hA_p : 0 < 5 * (r0 : ℝ) / k + (e : ℝ) := by positivity
      have hden_p : 0 < 5 * (r0 : ℝ) + k * (e : ℝ) := by positivity
      have hR_eq : shiftRatR (5 * (r0 : ℝ) / k) (e : ℝ) =
          5 * (r0 : ℝ) * (e : ℝ) * (25 * (r0 : ℝ) ^ 2 + 15 * k * (r0 : ℝ) * (e : ℝ) + k ^ 2 * (e : ℝ) ^ 2) /
          (5 * (r0 : ℝ) + k * (e : ℝ)) ^ 3 := by
        unfold shiftRatR; rw [if_neg (ne_of_gt hA_p)]
        field_simp [ne_of_gt hk_pos, ne_of_gt hden_p]; ring
      rw [hR_eq, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hden_p 3)]
      have hr1_ys : (r1 : ℝ) - 2 = 2 * ((d - 2 : ℕ) : ℝ) * ys := by
        rw [hys_eq]; have hd2_ne : ((d - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hd2_ne]
      have hpoly : 5 * (r0 : ℝ) * (e : ℝ) * (25 * (r0 : ℝ) ^ 2 + 15 * k * (r0 : ℝ) * (e : ℝ) + k ^ 2 * (e : ℝ) ^ 2) *
          (((r1 : ℝ) - 2) + (r0 : ℝ) + (e : ℝ)) - (r0 : ℝ) * (e : ℝ) * (5 * (r0 : ℝ) + k * (e : ℝ)) ^ 3 =
          (r0 : ℝ) * (e : ℝ) *
            ((125 * (e : ℝ) + 125 * ((r1 : ℝ) - 2)) * (r0 : ℝ) ^ 2 +
             k * (e : ℝ) * ((25 - 10 * ys) * (e : ℝ) + 75 * ((r1 : ℝ) - 2)) * (r0 : ℝ) +
             k ^ 2 * (e : ℝ) ^ 2 * ys * (10 * ((d - 2 : ℕ) : ℝ) - (e : ℝ))) := by
        dsimp only [k]; rw [hr1_ys]; ring
      have he_le : (e : ℝ) ≤ 10 * ((d - 2 : ℕ) : ℝ) := by
        have : e ≤ 2 * d - 5 := by omega
        have : e ≤ 10 * (d - 2) := by omega
        exact_mod_cast this
      have hr1_nn : 0 ≤ (r1 : ℝ) - 2 := by have : (3 : ℝ) ≤ (r1 : ℝ) := Nat.cast_le.mpr hr1_ge3; linarith
      have h25 : 0 ≤ 25 - 10 * ys := by linarith
      have hnn : 0 ≤ (r0 : ℝ) * (e : ℝ) *
            ((125 * (e : ℝ) + 125 * ((r1 : ℝ) - 2)) * (r0 : ℝ) ^ 2 +
             k * (e : ℝ) * ((25 - 10 * ys) * (e : ℝ) + 75 * ((r1 : ℝ) - 2)) * (r0 : ℝ) +
             k ^ 2 * (e : ℝ) ^ 2 * ys * (10 * ((d - 2 : ℕ) : ℝ) - (e : ℝ))) := by
        refine mul_nonneg (mul_nonneg (le_of_lt hr0_p) (le_of_lt he_p)) ?_
        exact add_nonneg (add_nonneg (by positivity) (by positivity)) (mul_nonneg (by positivity) (by linarith))
      exact sub_nonneg.mp (hpoly.symm ▸ hnn)
    have h1 : 2 * ((r0 : ℝ) - H₀) * (xWs - xVal d (d - 2) θ₀) * GVal d (d - 2) θ₀ t ≤
        2 * H₀ * (xVal d (d - 2) θ₀ - 1) * GVal d (d - 2) θ₀ t := by
      have hG0_nn := (GVal_props hθ0_le1 hbase0).1 (d - 2) le_rfl (by omega) t ht
      have hm := mul_le_mul_of_nonneg_right hcubic hG0_nn
      linarith only [hm]
    have h2 : 2 * H₀ * (xVal d (d - 2) θ₀ - 1) * GVal d (d - 2) θ₀ t ≤
        H₀ * (ZVal d (d - 1) θ₀ t + ((d - 1 : ℕ) : ℝ) * GVal d (d - 1) θ₀ t) := by
      have hHnn := shiftRatH_nonneg d (d - 2) r1 r0 e
      have hm := mul_le_mul_of_nonneg_left hG0_bound hHnn
      linarith only [hm]
    linarith only [h1, h2]
theorem modelD_clause4_of_quad {d m r1 r0 e : ℕ}
    (hd8 : 8 ≤ d) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hr1_gt : d - m < r1) (_hr0_pos : 1 ≤ r0) (_he_pos : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (a du w : Fin (d - m) → ℕ)
    (ha_sum : ∑ r, a r = r1) (hw_sum : ∑ r, w r = e)
    (hvec : ∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧
      r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1))
    (c : ℕ) (hc : c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e)
    (Aeff : ℝ) (hAeff_le0 : Aeff ≤ 0)
    (hAeff_le : Aeff ≤ ∑ r : Fin (d - m),
      (a r : ℝ) * (thetaShiftRat d m r1 r0 e -
        thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)))
    (hquad :
      let θ₀ := thetaShiftRat d m r1 r0 e
      let θW := thetaShiftRat d m (r1 + c) (r0 + d - 2 - c) (e - c)
      let H₀ := shiftRatH d m r1 r0 e
      let μ₀ := muRate d m θ₀
      let μW := muRate d m θW
      let μ₁ := muRate d (m + 1) θ₀
      let x₀ := xVal d m θ₀
      let x₁ := xVal d (m + 1) θ₀
      let x₂ := xVal d (m + 2) θ₀
      let B₁ := BStar d (m + 1) θ₀
      let B₂ := BStar d (m + 2) θ₀
      let P₁ := PFactor d (m + 1) θ₀ (max θ₀ θW)
      let c₂ := -Aeff * μ₁ * x₂ * B₂
      let c₁ := Aeff * (μ₁ * x₂ * B₂ + max 0 (max μ₀ μW - μ₁ - 1) * x₁ * B₁ + cCoeff d (m + 1)) +
        H₀ * μ₁ - ((r0 : ℝ) - H₀) * max 0 (μW - μ₀) * (x₁ / (x₀ - 1)) -
        (r0 : ℝ) * max μ₀ μW * (1 - P₁) * x₁
      ∀ g ∈ Set.Icc (0 : ℝ) (1 / x₁), 0 ≤ c₂ * g ^ 2 + c₁ * g + H₀)
    {s : ℝ} (hs : 0 ≤ s) :
    ShiftRatBellmanDeriv d m r1 r0 e a du w c s := by
  let θ₀ := thetaShiftRat d m r1 r0 e
  let θW := thetaShiftRat d m (r1 + c) (r0 + d - 2 - c) (e - c)
  let θWm := max θ₀ θW
  let H₀ := shiftRatH d m r1 r0 e
  have hθ0_le1 : θ₀ ≤ 1 := thetaShiftRat_le_one (by omega) hr1e
  have hθW_le1 : θW ≤ 1 := thetaShiftRat_le_one (by omega) (by omega)
  have hθWm_le1 : θWm ≤ 1 := max_le hθ0_le1 hθW_le1
  have hbase0 : 0 ≤ xVal d m θ₀ := thetaShiftRat_base_nonneg (by omega)
  have hbaseW : 0 ≤ xVal d m θW := thetaShiftRat_base_nonneg (by omega)
  have hx0_gt1 : 1 < xVal d m θ₀ := by
    rw [xVal_thetaShiftRat (by omega)]
    have hb_pos : (0 : ℝ) < ((d - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [one_lt_div hb_pos]
    have : ((d - m : ℕ) : ℝ) < (r1 : ℝ) := Nat.cast_lt.mpr hr1_gt
    linarith [shiftRatH_nonneg d m r1 r0 e]
  have hx1_gt1 : 1 < xVal d (m + 1) θ₀ := lt_of_lt_of_le hx0_gt1 (xVal_mono_k (by omega) hθ0_le1)
  have hx2_gt1 : 1 < xVal d (m + 2) θ₀ := lt_of_lt_of_le hx0_gt1 (xVal_mono_k (by omega) hθ0_le1)
  unfold ShiftRatBellmanDeriv V_shiftRat
  have hmu0 : muRate d m θ₀ = (r1 : ℝ) + H₀ := muRate_thetaShiftRat (by omega)
  rw [show thetaShiftRat d m r1 r0 e = θ₀ from rfl, hmu0]
  suffices hΔ : ∀ t, 0 ≤ t →
      0 ≤ Aeff * WVal d (m + 1) θ₀ t + H₀ * GVal d m θ₀ t - (r0 : ℝ) * (ZVal d m θ₀ t - ZVal d m θWm t) by
    have hΔs := hΔ s hs
    have hZW_ge : ZVal d m θWm s ≤ ZVal d m θW s :=
      (ZVal_antitone_theta (by omega : m < d) (le_max_right θ₀ θW) hθWm_le1 hbaseW).1 m le_rfl (by omega) s hs
    have htan : ∀ r : Fin (d - m),
        (a r : ℝ) * (θ₀ - thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) * WVal d (m + 1) θ₀ s ≤
        (a r : ℝ) * (ZVal d (m + 1) (thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s -
          ZVal d (m + 1) θ₀ s) := by
      intro r
      have hθr1 : thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) ≤ 1 :=
        thetaShiftRat_le_one (by omega) (by have := (hvec r).2.2; rwa [show d - (m + 1) = d - m - 1 by omega])
      have hbr : 0 ≤ xVal d (m + 1) (thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) :=
        thetaShiftRat_base_nonneg (by omega)
      have ht := ZVal_tangent_ge (by omega : m + 1 < d) hθ0_le1 hθr1 (by linarith) hbr (m + 1) le_rfl (by omega) s hs
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
    have hB_sum : Aeff * WVal d (m + 1) θ₀ s ≤
        ∑ r : Fin (d - m), (a r : ℝ) *
          (ZVal d (m + 1) (thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s - ZVal d (m + 1) θ₀ s) := by
      have hWnn := (WVal_props hθ0_le1 hbase0).1 (m + 1) (by omega) (by omega) s hs
      calc Aeff * WVal d (m + 1) θ₀ s
          ≤ (∑ r : Fin (d - m), (a r : ℝ) *
              (θ₀ - thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r))) * WVal d (m + 1) θ₀ s :=
            mul_le_mul_of_nonneg_right hAeff_le hWnn
        _ = ∑ r : Fin (d - m), (a r : ℝ) *
              (θ₀ - thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) * WVal d (m + 1) θ₀ s :=
            Finset.sum_mul _ _ _
        _ ≤ _ := Finset.sum_le_sum fun r _ => htan r
    have hZ_slack : 0 ≤ (∑ r : Fin (d - m), (a r : ℝ) *
          ZVal d (m + 1) (thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s) -
        (r1 : ℝ) * ZVal d (m + 1) θ₀ s +
        H₀ * (ZVal d m θ₀ s - ZVal d (m + 1) θ₀ s) - (r0 : ℝ) * (ZVal d m θ₀ s - ZVal d m θW s) := by
      have hsum_split : ∑ r : Fin (d - m), (a r : ℝ) *
            (ZVal d (m + 1) (thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s - ZVal d (m + 1) θ₀ s) =
          (∑ r : Fin (d - m), (a r : ℝ) *
            ZVal d (m + 1) (thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s) -
          (r1 : ℝ) * ZVal d (m + 1) θ₀ s := by
        simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        have hcast : ∑ r : Fin (d - m), (a r : ℝ) = (r1 : ℝ) := by exact_mod_cast ha_sum
        rw [hcast]
      rw [GVal_of_lt (by omega)] at hΔs
      have hr0_ge := mul_le_mul_of_nonneg_left hZW_ge (Nat.cast_nonneg (α := ℝ) r0)
      linarith
    have hF_mul : 0 ≤ Real.exp ((d : ℝ) * s) *
        (-(((m + r1 + r0 : ℕ) : ℝ)) * cliqueInterp d m θ₀ s +
          ((∑ r : Fin (d - m), (a r : ℝ) * cliqueInterp d (m + 1)
              (thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s) +
           (r0 : ℝ) * cliqueInterp d m θW s) -
          (-(m : ℝ) * cliqueInterp d m θ₀ s +
            ((r1 : ℝ) + H₀) * (cliqueInterp d (m + 1) θ₀ s - cliqueInterp d m θ₀ s))) := by
      unfold ZVal at hZ_slack
      have hsum_e : ∑ r : Fin (d - m), (a r : ℝ) * (Real.exp ((d : ℝ) * s) *
            cliqueInterp d (m + 1) (thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s) =
          Real.exp ((d : ℝ) * s) * ∑ r : Fin (d - m), (a r : ℝ) *
            cliqueInterp d (m + 1) (thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hsum_e] at hZ_slack; push_cast; linarith
    have hF := nonneg_of_mul_nonneg_right hF_mul (Real.exp_pos _)
    dsimp only [θ₀, θW, H₀] at hF ⊢; linarith
  intro t ht
  refine ode_nonneg_of_deriv
    (g := fun u => Aeff * WVal d (m + 1) θ₀ u + H₀ * GVal d m θ₀ u - (r0 : ℝ) * (ZVal d m θ₀ u - ZVal d m θWm u))
    (lam := muRate d m θWm - ((d - m : ℕ) : ℝ))
    (by simp [WVal_zero, GVal_zero, ZVal_zero])
    (fun u _ => (((WVal_hasDerivAt (by omega : m + 1 < d) θ₀ u).const_mul Aeff).add
      ((GVal_hasDerivAt (by omega : m < d) θ₀ u).const_mul H₀)).sub
      (((ZVal_hasDerivAt (by omega : m < d) θ₀ u).sub (ZVal_hasDerivAt (by omega : m < d) θWm u)).const_mul (r0 : ℝ)))
    (fun u hu => ?_) ht
  have hb : ((d - m : ℕ) : ℝ) = ((d - (m + 1) : ℕ) : ℝ) + 1 := by
    have h : d - m = d - (m + 1) + 1 := by omega
    exact_mod_cast h
  have hG0 : ZVal d m θ₀ u - ZVal d (m + 1) θ₀ u = GVal d m θ₀ u := (GVal_of_lt (by omega) θ₀ u).symm
  have halg : (Aeff * (-(muRate d (m + 1) θ₀ - ((d - (m + 1) : ℕ) : ℝ)) * WVal d (m + 1) θ₀ u +
          (muRate d (m + 1) θ₀ * WVal d (m + 1 + 1) θ₀ u + cCoeff d (m + 1) * GVal d (m + 1) θ₀ u)) +
        H₀ * (-(muRate d m θ₀ - ((d - m : ℕ) : ℝ)) * GVal d m θ₀ u +
          (ZVal d (m + 1) θ₀ u + muRate d (m + 1) θ₀ * GVal d (m + 1) θ₀ u)) -
        (r0 : ℝ) * ((-(muRate d m θ₀ - ((d - m : ℕ) : ℝ)) * ZVal d m θ₀ u + muRate d m θ₀ * ZVal d (m + 1) θ₀ u) -
          (-(muRate d m θWm - ((d - m : ℕ) : ℝ)) * ZVal d m θWm u + muRate d m θWm * ZVal d (m + 1) θWm u))) +
      (muRate d m θWm - ((d - m : ℕ) : ℝ)) *
        (Aeff * WVal d (m + 1) θ₀ u + H₀ * GVal d m θ₀ u - (r0 : ℝ) * (ZVal d m θ₀ u - ZVal d m θWm u)) =
      Aeff * (muRate d (m + 1) θ₀ * WVal d (m + 2) θ₀ u +
          (muRate d m θWm - muRate d (m + 1) θ₀ - 1) * WVal d (m + 1) θ₀ u +
          cCoeff d (m + 1) * GVal d (m + 1) θ₀ u) +
      H₀ * (ZVal d (m + 1) θ₀ u + muRate d (m + 1) θ₀ * GVal d (m + 1) θ₀ u) -
      ((r0 : ℝ) - H₀) * (muRate d m θWm - muRate d m θ₀) * GVal d m θ₀ u -
      (r0 : ℝ) * muRate d m θWm * (ZVal d (m + 1) θ₀ u - ZVal d (m + 1) θWm u) := by
    rw [hb, ← hG0]; ring
  rw [halg]
  have hZ1_pos : 0 < ZVal d (m + 1) θ₀ u := lt_of_lt_of_le zero_lt_one (ZVal_ge_one hθ0_le1 hbase0 (by omega) (by omega) hu)
  have hZ2_pos : 0 < ZVal d (m + 2) θ₀ u := lt_of_lt_of_le zero_lt_one (ZVal_ge_one hθ0_le1 hbase0 (by omega) (by omega) hu)
  let g₁ : ℝ := GVal d (m + 1) θ₀ u / ZVal d (m + 1) θ₀ u
  have hg1_nn : 0 ≤ g₁ := div_nonneg ((GVal_props hθ0_le1 hbase0).1 (m + 1) (by omega) (by omega) u hu) (le_of_lt hZ1_pos)
  have hg1_le : g₁ ≤ 1 / xVal d (m + 1) θ₀ := by
    dsimp only [g₁]; rw [div_le_div_iff₀ hZ1_pos (by linarith), one_mul, mul_comm]
    exact (ZVal_gap_bounds hθ0_le1 hbase0 (by omega) (by omega) hu).1
  have hG1_eq : GVal d (m + 1) θ₀ u = g₁ * ZVal d (m + 1) θ₀ u := by
    dsimp only [g₁]; exact (div_mul_cancel₀ _ (ne_of_gt hZ1_pos)).symm
  have hW2_le : WVal d (m + 2) θ₀ u ≤
      xVal d (m + 2) θ₀ * BStar d (m + 2) θ₀ * g₁ * (1 - g₁) * ZVal d (m + 1) θ₀ u := by
    have hT8 := WVal_le_x_mul_BStar_mul_GVal hθ0_le1 hx0_gt1 (m + 2) (by omega) (by omega) u hu
    have hT3 := GVal_div_ZVal_antitone_k hθ0_le1 hbase0 (k := m + 1) (by omega) (by omega) hu
    have hZ2_eq : ZVal d (m + 2) θ₀ u = (1 - g₁) * ZVal d (m + 1) θ₀ u := by
      have hG := GVal_of_lt (by omega : m + 1 < d) θ₀ u
      rw [hG1_eq] at hG; linarith
    have hG2_le : GVal d (m + 2) θ₀ u ≤ g₁ * (1 - g₁) * ZVal d (m + 1) θ₀ u := by
      have h1 : GVal d (m + 2) θ₀ u ≤ g₁ * ZVal d (m + 2) θ₀ u := (div_le_iff₀ hZ2_pos).mp hT3
      rw [hZ2_eq] at h1; linarith
    have hcoef_nn : 0 ≤ xVal d (m + 2) θ₀ * BStar d (m + 2) θ₀ :=
      mul_nonneg (by linarith) (BStar_nonneg (by omega) hθ0_le1 hx0_gt1)
    exact le_trans hT8 (by nlinarith)
  have hW1_nn : 0 ≤ WVal d (m + 1) θ₀ u := (WVal_props hθ0_le1 hbase0).1 (m + 1) (by omega) (by omega) u hu
  have hW1_le : WVal d (m + 1) θ₀ u ≤ xVal d (m + 1) θ₀ * BStar d (m + 1) θ₀ * g₁ * ZVal d (m + 1) θ₀ u := by
    have := WVal_le_x_mul_BStar_mul_GVal hθ0_le1 hx0_gt1 (m + 1) (by omega) (by omega) u hu
    rw [hG1_eq] at this; linarith
  have hGm_le : GVal d m θ₀ u ≤ (xVal d (m + 1) θ₀ / (xVal d m θ₀ - 1)) * g₁ * ZVal d (m + 1) θ₀ u := by
    have hQ := Q_G_nonneg hθ0_le1 hbase0 m le_rfl (by omega) u hu
    rw [hG1_eq] at hQ
    have h1 : GVal d m θ₀ u ≤ xVal d (m + 1) θ₀ * (g₁ * ZVal d (m + 1) θ₀ u) / (xVal d m θ₀ - 1) :=
      (le_div_iff₀' (by linarith)).mpr hQ
    linarith [show xVal d (m + 1) θ₀ * (g₁ * ZVal d (m + 1) θ₀ u) / (xVal d m θ₀ - 1) =
      (xVal d (m + 1) θ₀ / (xVal d m θ₀ - 1)) * g₁ * ZVal d (m + 1) θ₀ u by ring]
  have hv_le : θWm - θ₀ ≤ ((d - 1 : ℕ) : ℝ) / (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ)) := by
    dsimp only [θWm]; rcases le_total θ₀ θW with hle | hle
    · rw [max_eq_right hle]; exact shiftRat_thetaW_step_le (by omega) (by omega) hc.2.1
    · rw [max_eq_left hle, sub_self]; positivity
  have hU1_le : ZVal d (m + 1) θ₀ u - ZVal d (m + 1) θWm u ≤
      (1 - PFactor d (m + 1) θ₀ θWm) * xVal d (m + 1) θ₀ * g₁ * ZVal d (m + 1) θ₀ u := by
    have hA := lemmaA_W_diff_le (by omega) hm1 hm3 (le_max_left θ₀ θW) hθWm_le1 hx1_gt1 hv_le
      (m + 1) le_rfl (by omega) u hu
    rw [hG1_eq] at hA; linarith
  have hmuWm_eq : muRate d m θWm = max (muRate d m θ₀) (muRate d m θW) := by
    dsimp only [θWm]; rcases le_total θ₀ θW with hle | hle
    · rw [max_eq_right hle, max_eq_right (by rw [← sub_nonneg, muRate_sub]; exact mul_nonneg (cCoeff_nonneg (by omega)) (sub_nonneg.mpr hle))]
    · rw [max_eq_left hle, max_eq_left (by rw [← sub_nonneg, muRate_sub]; exact mul_nonneg (cCoeff_nonneg (by omega)) (sub_nonneg.mpr hle))]
  have hmu_diff_eq : muRate d m θWm - muRate d m θ₀ = max 0 (muRate d m θW - muRate d m θ₀) := by
    rw [hmuWm_eq]; rcases le_total (muRate d m θ₀) (muRate d m θW) with hle | hle
    · rw [max_eq_right hle, max_eq_right (sub_nonneg.mpr hle)]
    · rw [max_eq_left hle, sub_self, max_eq_left (sub_nonpos.mpr hle)]
  have hmu_term : (muRate d m θWm - muRate d (m + 1) θ₀ - 1) * WVal d (m + 1) θ₀ u ≤
      max 0 (max (muRate d m θ₀) (muRate d m θW) - muRate d (m + 1) θ₀ - 1) *
        (xVal d (m + 1) θ₀ * BStar d (m + 1) θ₀ * g₁ * ZVal d (m + 1) θ₀ u) := by
    have hle_m : muRate d m θWm - muRate d (m + 1) θ₀ - 1 ≤
        max 0 (max (muRate d m θ₀) (muRate d m θW) - muRate d (m + 1) θ₀ - 1) := by
      rw [hmuWm_eq]; exact le_max_right _ _
    exact le_trans (mul_le_mul_of_nonneg_right hle_m hW1_nn)
      (mul_le_mul_of_nonneg_left hW1_le (le_max_left _ _))
  have hmu1_nn : 0 ≤ muRate d (m + 1) θ₀ := by
    unfold muRate; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hmu0_nn : 0 ≤ muRate d m θ₀ := by
    unfold muRate; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hmuWm_nn : 0 ≤ muRate d m θWm := by
    rw [hmuWm_eq]; exact le_trans hmu0_nn (le_max_left _ _)
  have hr0_H : 0 ≤ (r0 : ℝ) - H₀ := by
    linarith [le_trans (shiftRatH_le_min d m r1 r0 e) (min_le_left _ _)]
  have hA_inner : muRate d (m + 1) θ₀ * WVal d (m + 2) θ₀ u +
        (muRate d m θWm - muRate d (m + 1) θ₀ - 1) * WVal d (m + 1) θ₀ u +
        cCoeff d (m + 1) * GVal d (m + 1) θ₀ u ≤
      (muRate d (m + 1) θ₀ * (xVal d (m + 2) θ₀ * BStar d (m + 2) θ₀ * g₁ * (1 - g₁)) +
        max 0 (max (muRate d m θ₀) (muRate d m θW) - muRate d (m + 1) θ₀ - 1) *
          (xVal d (m + 1) θ₀ * BStar d (m + 1) θ₀ * g₁) +
        cCoeff d (m + 1) * g₁) * ZVal d (m + 1) θ₀ u := by
    have h1 := mul_le_mul_of_nonneg_left hW2_le hmu1_nn
    rw [hG1_eq]; linarith
  have hA_term : Aeff * ((muRate d (m + 1) θ₀ * (xVal d (m + 2) θ₀ * BStar d (m + 2) θ₀ * g₁ * (1 - g₁)) +
        max 0 (max (muRate d m θ₀) (muRate d m θW) - muRate d (m + 1) θ₀ - 1) *
          (xVal d (m + 1) θ₀ * BStar d (m + 1) θ₀ * g₁) +
        cCoeff d (m + 1) * g₁) * ZVal d (m + 1) θ₀ u) ≤
      Aeff * (muRate d (m + 1) θ₀ * WVal d (m + 2) θ₀ u +
        (muRate d m θWm - muRate d (m + 1) θ₀ - 1) * WVal d (m + 1) θ₀ u +
        cCoeff d (m + 1) * GVal d (m + 1) θ₀ u) :=
    mul_le_mul_of_nonpos_left hA_inner hAeff_le0
  have hG_term : ((r0 : ℝ) - H₀) * (muRate d m θWm - muRate d m θ₀) * GVal d m θ₀ u ≤
      ((r0 : ℝ) - H₀) * max 0 (muRate d m θW - muRate d m θ₀) *
        ((xVal d (m + 1) θ₀ / (xVal d m θ₀ - 1)) * g₁ * ZVal d (m + 1) θ₀ u) := by
    rw [hmu_diff_eq]
    exact mul_le_mul_of_nonneg_left hGm_le (mul_nonneg hr0_H (le_max_left _ _))
  have hU_term : (r0 : ℝ) * muRate d m θWm * (ZVal d (m + 1) θ₀ u - ZVal d (m + 1) θWm u) ≤
      (r0 : ℝ) * max (muRate d m θ₀) (muRate d m θW) *
        ((1 - PFactor d (m + 1) θ₀ θWm) * xVal d (m + 1) θ₀ * g₁ * ZVal d (m + 1) θ₀ u) := by
    rw [← hmuWm_eq]
    exact mul_le_mul_of_nonneg_left hU1_le (mul_nonneg (Nat.cast_nonneg _) hmuWm_nn)
  have hquad_u : 0 ≤ ((-Aeff * muRate d (m + 1) θ₀ * xVal d (m + 2) θ₀ * BStar d (m + 2) θ₀) * g₁ ^ 2 +
      (Aeff * (muRate d (m + 1) θ₀ * xVal d (m + 2) θ₀ * BStar d (m + 2) θ₀ +
          max 0 (max (muRate d m θ₀) (muRate d m θW) - muRate d (m + 1) θ₀ - 1) *
            xVal d (m + 1) θ₀ * BStar d (m + 1) θ₀ + cCoeff d (m + 1)) +
        H₀ * muRate d (m + 1) θ₀ -
        ((r0 : ℝ) - H₀) * max 0 (muRate d m θW - muRate d m θ₀) * (xVal d (m + 1) θ₀ / (xVal d m θ₀ - 1)) -
        (r0 : ℝ) * max (muRate d m θ₀) (muRate d m θW) * (1 - PFactor d (m + 1) θ₀ θWm) * xVal d (m + 1) θ₀) * g₁ +
      H₀) * ZVal d (m + 1) θ₀ u :=
    mul_nonneg (hquad g₁ ⟨hg1_nn, hg1_le⟩) (le_of_lt hZ1_pos)
  have hcomb : ((-Aeff * muRate d (m + 1) θ₀ * xVal d (m + 2) θ₀ * BStar d (m + 2) θ₀) * g₁ ^ 2 +
      (Aeff * (muRate d (m + 1) θ₀ * xVal d (m + 2) θ₀ * BStar d (m + 2) θ₀ +
          max 0 (max (muRate d m θ₀) (muRate d m θW) - muRate d (m + 1) θ₀ - 1) *
            xVal d (m + 1) θ₀ * BStar d (m + 1) θ₀ + cCoeff d (m + 1)) +
        H₀ * muRate d (m + 1) θ₀ -
        ((r0 : ℝ) - H₀) * max 0 (muRate d m θW - muRate d m θ₀) * (xVal d (m + 1) θ₀ / (xVal d m θ₀ - 1)) -
        (r0 : ℝ) * max (muRate d m θ₀) (muRate d m θW) * (1 - PFactor d (m + 1) θ₀ θWm) * xVal d (m + 1) θ₀) * g₁ +
      H₀) * ZVal d (m + 1) θ₀ u =
      Aeff * ((muRate d (m + 1) θ₀ * (xVal d (m + 2) θ₀ * BStar d (m + 2) θ₀ * g₁ * (1 - g₁)) +
        max 0 (max (muRate d m θ₀) (muRate d m θW) - muRate d (m + 1) θ₀ - 1) *
          (xVal d (m + 1) θ₀ * BStar d (m + 1) θ₀ * g₁) +
        cCoeff d (m + 1) * g₁) * ZVal d (m + 1) θ₀ u) +
      H₀ * (ZVal d (m + 1) θ₀ u + muRate d (m + 1) θ₀ * GVal d (m + 1) θ₀ u) -
      ((r0 : ℝ) - H₀) * max 0 (muRate d m θW - muRate d m θ₀) *
        ((xVal d (m + 1) θ₀ / (xVal d m θ₀ - 1)) * g₁ * ZVal d (m + 1) θ₀ u) -
      (r0 : ℝ) * max (muRate d m θ₀) (muRate d m θW) *
        ((1 - PFactor d (m + 1) θ₀ θWm) * xVal d (m + 1) θ₀ * g₁ * ZVal d (m + 1) θ₀ u) := by
    rw [hG1_eq]; ring
  linarith
theorem H2_shiftRat_of_gaps
    (hgap1 : ∀ d m r1 r0 e, 8 ≤ d → 1 ≤ m → m + 3 ≤ d → r1 ≤ d - m → 1 ≤ r0 → 1 ≤ e →
      r1 + e ≤ (d - 1) * (d - m) →
      ∀ (a du w : Fin (d - m) → ℕ),
        (∑ r, a r = r1) → (∑ r, w r = e) →
        (∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧
          r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1)) →
      ∀ (c : ℕ), (c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e) →
      ∀ s : ℝ, 0 ≤ s → ShiftRatBellmanDeriv d m r1 r0 e a du w c s)
    (hgap2 : ∀ d m r1 r0 e, 8 ≤ d → 1 ≤ m → m + 3 ≤ d → d - m < r1 → 1 ≤ r0 → 1 ≤ e →
      r1 + e ≤ (d - 1) * (d - m) →
      ∀ (a du w : Fin (d - m) → ℕ),
        (∑ r, a r = r1) → (∑ r, w r = e) →
        (∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧
          r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1)) →
      ∀ (c : ℕ), (c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e) →
      ∀ s : ℝ, 0 ≤ s → ShiftRatBellmanDeriv d m r1 r0 e a du w c s) :
    OMA.R_mo_264127_R1.H2 := by
  intro d hd8 f hf0 hfd hfm
  exact H2_4var_of_deriv (V_shiftRat d)
    (fun m _ _ r1 _ _ r0 => V_shiftRat_continuousOn d m r1 r0 _)
    (fun m _ _ r1 _ _ r0 => by simp [V_shiftRat, cliqueInterp_zero])
    (fun r0 t _ => V_shiftRat_boundary_d d r0 t)
    (fun m hm1 hmd r1 e hr1e r0 t ht => V_shiftRat_antitone_r0 hd8 hm1 hmd hr1e ht)
    (fun m hm1 hmlt r1 e hr1e r0 a du w ha_sum hw_sum hvec c hc s hs => by
      refine ⟨_, cliqueInterp_hasDerivAt hmlt (thetaShiftRat d m r1 r0 e) s, ?_⟩
      by_cases hpred : m = d - 1
      · subst hpred; exact shiftRat_clause4_m_pred (by omega) hr1e a du w ha_sum c (le_of_lt hs)
      by_cases hm2 : m = d - 2
      · subst hm2; exact shiftRat_clause4_m_pred2 (by omega) hr1e a du w ha_sum hw_sum hvec c hc (le_of_lt hs)
      by_cases hr0 : r0 = 0
      · subst hr0; exact shiftRat_clause4_r0_zero (by omega) hm1 hmlt hr1e a du w ha_sum hw_sum hvec c (le_of_lt hs)
      by_cases he0 : e = 0
      · subst he0; exact shiftRat_clause4_e_zero (by omega) hm1 hmlt (by omega) a du w ha_sum hw_sum hvec c hc (le_of_lt hs)
      by_cases hr1 : r1 ≤ d - m
      · exact hgap1 d m r1 r0 e hd8 hm1 (by omega) hr1 (Nat.pos_of_ne_zero hr0) (Nat.pos_of_ne_zero he0)
          hr1e a du w ha_sum hw_sum hvec c hc s (le_of_lt hs)
      · exact hgap2 d m r1 r0 e hd8 hm1 (by omega) (by omega) (Nat.pos_of_ne_zero hr0) (Nat.pos_of_ne_zero he0)
          hr1e a du w ha_sum hw_sum hvec c hc s (le_of_lt hs))
    (fun r1 _ hr1 _ t ht => V_shiftRat_start_m1 hd8 hf0 hfd hfm hr1 ht)
private noncomputable def gap1Theta0 (d m r1 r0 e : ℕ) : ℝ :=
  thetaShiftRat d m r1 r0 e
private noncomputable def gap1ThetaW (d m r1 r0 e : ℕ) : ℝ :=
  min 1 (gap1Theta0 d m r1 r0 e +
    ((d - 2 : ℕ) : ℝ) / (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ)))
private noncomputable def gap1AlphaM (d m : ℕ) : ℝ :=
  2 / (((d - m - 1 : ℕ) : ℝ) * ((d - m - 2 : ℕ) : ℝ))
private noncomputable def gap1ThetaL (d m r1 r0 e : ℕ) : ℝ :=
  gap1Theta0 d m r1 r0 e - ((r1 : ℝ) / ((d - m : ℕ) : ℝ)) * gap1AlphaM d m
private noncomputable def gap1Gam (d m r1 r0 e : ℕ) : ℝ :=
  ((r1 : ℝ) / ((d - m : ℕ) : ℝ)) * gap1AlphaM d m *
    xVal d (m + 1) (gap1Theta0 d m r1 r0 e) * BStar d (m + 1) (gap1Theta0 d m r1 r0 e)
private noncomputable def gap1S (d m k : ℕ) : ℝ :=
  ((d - k - 1 : ℕ) : ℝ) / ((d - m - 1 : ℕ) : ℝ)
private noncomputable def gap1F (s : ℝ) : ℝ :=
  1 - (3 / 10 : ℝ) * s - (7 / 10 : ℝ) * s ^ 3
private noncomputable def gap1C (d m r1 r0 e k : ℕ) : ℝ :=
  gap1Gam d m r1 r0 e + (9 / 10 - gap1Gam d m r1 r0 e) * gap1F (gap1S d m k)
private noncomputable def gap1P (d m r1 r0 e k : ℕ) (t : ℝ) : ℝ :=
  ZVal d k (gap1ThetaW d m r1 r0 e) t - ZVal d (k + 1) (gap1Theta0 d m r1 r0 e) t -
    gap1C d m r1 r0 e k * GVal d (k + 1) (gap1Theta0 d m r1 r0 e) t
private noncomputable def hVal (d k : ℕ) (θ t : ℝ) : ℝ :=
  if k < d then
    Real.exp (((d : ℝ) - 2) * t) * (ZVal d k θ t - xVal d k θ * GVal d k θ t)
  else 1
private noncomputable def rRate (d k : ℕ) (θ : ℝ) : ℝ :=
  ((d - k : ℕ) : ℝ) * (xVal d k θ - 1) - ((d : ℝ) - 2)
private noncomputable def qRate (d k : ℕ) (θ : ℝ) : ℝ :=
  ((d - k - 1 : ℕ) : ℝ) * xVal d k θ
private noncomputable def gap1Eta (d m r1 r0 e k : ℕ) : ℝ :=
  muRate d k (gap1ThetaW d m r1 r0 e) - muRate d (k + 1) (gap1Theta0 d m r1 r0 e)
private noncomputable def gap1M (d m r1 r0 e k : ℕ) : ℝ :=
  muRate d (k + 1) (gap1Theta0 d m r1 r0 e) * gap1C d m r1 r0 e (k + 1) -
    gap1C d m r1 r0 e k * muRate d (k + 2) (gap1Theta0 d m r1 r0 e)
private noncomputable def gap1AlphaLB (d m k : ℕ) : ℝ :=
  1 - 3 * ((d - k - 3 : ℕ) : ℝ) / ((d - m : ℕ) : ℝ) ^ 2
private noncomputable def gap1Lam (d m r1 r0 e k : ℕ) : ℝ :=
  min ((gap1Eta d m r1 r0 e k / xVal d k (gap1ThetaW d m r1 r0 e)) * gap1AlphaLB d m k)
    (gap1M d m r1 r0 e k / xVal d (k + 2) (gap1Theta0 d m r1 r0 e))
private noncomputable def gap1Zub (d m r1 r0 e k : ℕ) : ℝ :=
  if gap1Eta d m r1 r0 e k ≤ xVal d k (gap1ThetaW d m r1 r0 e) then 1
  else (xVal d k (gap1ThetaW d m r1 r0 e) / (xVal d k (gap1ThetaW d m r1 r0 e) - 1)) *
    (xVal d (k + 1) (gap1ThetaW d m r1 r0 e) / (xVal d (k + 1) (gap1ThetaW d m r1 r0 e) - 1))
private noncomputable def gap1TrueAlg (d m r1 r0 e k : ℕ) : ℝ :=
  (1 - gap1Eta d m r1 r0 e k / xVal d k (gap1ThetaW d m r1 r0 e)) * gap1Zub d m r1 r0 e k +
    gap1Lam d m r1 r0 e k - gap1C d m r1 r0 e k
lemma gap1H0_eq {d m r1 r0 e : ℕ} (hr1 : r1 ≤ d - m) :
    shiftRatH d m r1 r0 e = ((min r0 e : ℕ) : ℝ) := by
  unfold shiftRatH
  rw [if_pos hr1, Nat.cast_min]
lemma gap1F_zero : gap1F 0 = 1 := by unfold gap1F; norm_num
lemma gap1F_one : gap1F 1 = 0 := by unfold gap1F; norm_num
lemma gap1F_nonneg_le_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ gap1F s ∧ gap1F s ≤ 1 := by
  unfold gap1F
  have hs3 : s ^ 3 ≤ 1 := by
    have h1 : s ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hs3_nn : 0 ≤ s ^ 3 := pow_nonneg hs0 3
  constructor <;> linarith
lemma gap1F_antitoneOn : AntitoneOn gap1F (Set.Icc 0 1) := by
  intro x hx y hy hxy
  unfold gap1F
  have hdiff : y ^ 3 - x ^ 3 = (y - x) * (y ^ 2 + y * x + x ^ 2) := by ring
  have hnn : 0 ≤ (y - x) * (y ^ 2 + y * x + x ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hxy) (by nlinarith [hx.1, hy.1])
  linarith
lemma gap1S_mem {d m k : ℕ} (hm3 : m + 3 ≤ d) (hmk : m ≤ k) (_hk : k ≤ d - 2) :
    gap1S d m k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold gap1S
  have hden : (0 : ℝ) < ((d - m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hden), (div_le_one hden).mpr ?_⟩
  exact Nat.cast_le.mpr (by omega)
lemma gap1S_m {d m : ℕ} (hm3 : m + 3 ≤ d) : gap1S d m m = 1 := by
  unfold gap1S
  exact div_self (Nat.cast_ne_zero.mpr (by omega))
lemma gap1C_m {d m r1 r0 e : ℕ} (hm3 : m + 3 ≤ d) :
    gap1C d m r1 r0 e m = gap1Gam d m r1 r0 e := by
  unfold gap1C
  rw [gap1S_m hm3, gap1F_one, mul_zero, add_zero]
lemma gap1C_bounds {d m r1 r0 e k : ℕ} (hm3 : m + 3 ≤ d) (hmk : m ≤ k) (hk : k ≤ d - 2)
    (_hgam0 : 0 ≤ gap1Gam d m r1 r0 e) (hgam9 : gap1Gam d m r1 r0 e ≤ 9 / 10) :
    gap1Gam d m r1 r0 e ≤ gap1C d m r1 r0 e k ∧ gap1C d m r1 r0 e k ≤ 9 / 10 := by
  have hs := gap1S_mem hm3 hmk hk
  have hf := gap1F_nonneg_le_one hs.1 hs.2
  unfold gap1C
  constructor <;> nlinarith
lemma gap1C_mono_k {d m r1 r0 e k : ℕ} (hm3 : m + 3 ≤ d) (hmk : m ≤ k) (hk : k + 1 ≤ d - 2)
    (hgam9 : gap1Gam d m r1 r0 e ≤ 9 / 10) :
    gap1C d m r1 r0 e k ≤ gap1C d m r1 r0 e (k + 1) := by
  unfold gap1C
  have hs1 := gap1S_mem hm3 hmk (by omega)
  have hs2 := gap1S_mem hm3 (by omega) hk
  have hs_le : gap1S d m (k + 1) ≤ gap1S d m k := by
    unfold gap1S
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
  have hf_le : gap1F (gap1S d m k) ≤ gap1F (gap1S d m (k + 1)) :=
    gap1F_antitoneOn hs2 hs1 hs_le
  nlinarith
lemma gap1Theta0_le_one {d m r1 r0 e : ℕ} (hm3 : m + 3 ≤ d) (hr1e : r1 + e ≤ (d - 1) * (d - m)) :
    gap1Theta0 d m r1 r0 e ≤ 1 :=
  thetaShiftRat_le_one (by omega) hr1e
lemma gap1Theta0_le_thetaW {d m r1 r0 e : ℕ} (hm3 : m + 3 ≤ d) (hr1e : r1 + e ≤ (d - 1) * (d - m)) :
    gap1Theta0 d m r1 r0 e ≤ gap1ThetaW d m r1 r0 e := by
  unfold gap1ThetaW
  refine le_min (gap1Theta0_le_one hm3 hr1e) ?_
  have hnn : (0 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) / (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ)) := by positivity
  linarith
lemma gap1ThetaW_le_one (d m r1 r0 e : ℕ) : gap1ThetaW d m r1 r0 e ≤ 1 :=
  min_le_left _ _
lemma gap1Theta0_base_nonneg {d m r1 r0 e : ℕ} (hm3 : m + 3 ≤ d) :
    0 ≤ xVal d m (gap1Theta0 d m r1 r0 e) :=
  thetaShiftRat_base_nonneg (by omega)
lemma gap1ThetaW_base_ge_one {d m r1 r0 e : ℕ} (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e) (_hr1e : r1 + e ≤ (d - 1) * (d - m)) :
    1 ≤ xVal d m (gap1ThetaW d m r1 r0 e) := by
  have hb_pos : (0 : ℝ) < ((d - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < ((d - m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast_d1 : (d : ℝ) - 1 - (m : ℝ) = ((d - m - 1 : ℕ) : ℝ) := by
    have h : d - 1 - m = d - m - 1 := by omega
    rw [← h, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  unfold gap1ThetaW
  rcases le_total 1 (gap1Theta0 d m r1 r0 e + ((d - 2 : ℕ) : ℝ) / (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ))) with hle | hle
  · rw [min_eq_left hle]
    unfold xVal
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega : 2 ≤ d)
    linarith
  · rw [min_eq_right hle]
    have hx_eq : xVal d m (gap1Theta0 d m r1 r0 e + ((d - 2 : ℕ) : ℝ) / (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ))) =
        xVal d m (gap1Theta0 d m r1 r0 e) + ((d - 2 : ℕ) : ℝ) / ((d - m : ℕ) : ℝ) := by
      unfold xVal; rw [hcast_d1]; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]; ring
    rw [hx_eq, gap1Theta0, xVal_thetaShiftRat (by omega), gap1H0_eq hr1, ← add_div, one_le_div hb_pos]
    have hnat : d - m ≤ r1 + min r0 e + (d - 2) := by omega
    have hcast : ((d - m : ℕ) : ℝ) ≤ (r1 : ℝ) + ((min r0 e : ℕ) : ℝ) + ((d - 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
lemma gap1ThetaW_xVal_le {d m r1 r0 e : ℕ} (hm3 : m + 3 ≤ d) (hr1 : r1 ≤ d - m) :
    xVal d m (gap1ThetaW d m r1 r0 e) ≤
      ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ) + ((d - 2 : ℕ) : ℝ)) / ((d - m : ℕ) : ℝ) := by
  have hb_pos : (0 : ℝ) < ((d - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < ((d - m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast_d1 : (d : ℝ) - 1 - (m : ℝ) = ((d - m - 1 : ℕ) : ℝ) := by
    have h : d - 1 - m = d - m - 1 := by omega
    rw [← h, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have hle : gap1ThetaW d m r1 r0 e ≤
      gap1Theta0 d m r1 r0 e + ((d - 2 : ℕ) : ℝ) / (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ)) :=
    min_le_right _ _
  have hmono : xVal d m (gap1ThetaW d m r1 r0 e) ≤
      xVal d m (gap1Theta0 d m r1 r0 e + ((d - 2 : ℕ) : ℝ) / (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ))) := by
    unfold xVal; rw [hcast_d1]; nlinarith
  have hx_eq : xVal d m (gap1Theta0 d m r1 r0 e + ((d - 2 : ℕ) : ℝ) / (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ))) =
      ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ) + ((d - 2 : ℕ) : ℝ)) / ((d - m : ℕ) : ℝ) := by
    have h1 : xVal d m (gap1Theta0 d m r1 r0 e + ((d - 2 : ℕ) : ℝ) / (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ))) =
        xVal d m (gap1Theta0 d m r1 r0 e) + ((d - 2 : ℕ) : ℝ) / ((d - m : ℕ) : ℝ) := by
      unfold xVal; rw [hcast_d1]; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]; ring
    rw [h1, gap1Theta0, xVal_thetaShiftRat (by omega), gap1H0_eq hr1, ← add_div]
  linarith
lemma gap1_x1_formula {d m r1 r0 e : ℕ} (hm3 : m + 3 ≤ d) (hr1 : r1 ≤ d - m) :
    ((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ) * xVal d (m + 1) (gap1Theta0 d m r1 r0 e) =
      ((d - m - 2 : ℕ) : ℝ) * ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ)) +
        ((d - m : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) := by
  have hb_ne : ((d - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb1_ne : ((d - m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : d - 1 - m = d - m - 1 := by omega
  have h2 : (d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ) = ((d - m - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have h3 : ((d - 1 : ℕ) : ℝ) = (m : ℝ) + ((d - m - 1 : ℕ) : ℝ) := by
    have h : d - 1 = m + (d - m - 1) := by omega
    exact_mod_cast h
  have h4 : ((d - m - 1 : ℕ) : ℝ) = ((d - m - 2 : ℕ) : ℝ) + 1 := by
    have h : d - m - 1 = d - m - 2 + 1 := by omega
    exact_mod_cast h
  unfold xVal gap1Theta0 thetaShiftRat
  rw [if_pos (by omega), gap1H0_eq hr1, h1, h2]
  field_simp [hb_ne, hb1_ne]
  rw [h3, h4]; push_cast; ring
lemma gap1_u0_gt_five_thirds {d m r1 r0 e : ℕ} (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e) :
    (5 / 3 : ℝ) < xVal d (m + 1) (gap1Theta0 d m r1 r0 e) := by
  have hb_pos : (0 : ℝ) < ((d - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < ((d - m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_pos : 0 < ((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ) := mul_pos hb_pos hb1_pos
  suffices h : (5 / 3 : ℝ) * (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ)) <
      ((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ) * xVal d (m + 1) (gap1Theta0 d m r1 r0 e) by
    nlinarith
  rw [gap1_x1_formula hm3 hr1]
  have h3sum : d + (d - m) + 1 ≤ 3 * (r1 + min r0 e) := by omega
  have h3cast : (d : ℝ) + ((d - m : ℕ) : ℝ) + 1 ≤ 3 * ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ)) := by
    exact_mod_cast h3sum
  have hd1 : ((d - m : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have hb3 : (3 : ℝ) ≤ ((d - m : ℕ) : ℝ) := Nat.cast_le.mpr (by omega : 3 ≤ d - m)
  have hb1 : ((d - m - 1 : ℕ) : ℝ) = ((d - m : ℕ) : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hb2 : ((d - m - 2 : ℕ) : ℝ) = ((d - m : ℕ) : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have hd_ge : 2 * ((d - m : ℕ) : ℝ) + 2 ≤ (d : ℝ) + ((d - m : ℕ) : ℝ) + 1 := by
    have hnat : d - m + 1 ≤ d := by omega
    have hcast : ((d - m : ℕ) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hnat
    linarith
  have hmul1 : ((d - m - 2 : ℕ) : ℝ) * (2 * ((d - m : ℕ) : ℝ) + 2) ≤
      3 * (((d - m - 2 : ℕ) : ℝ) * ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ))) := by
    have := mul_le_mul_of_nonneg_left (le_trans hd_ge h3cast) (Nat.cast_nonneg (α := ℝ) (d - m - 2))
    linarith
  have hmul2 : ((d - m : ℕ) : ℝ) * ((d - m : ℕ) : ℝ) ≤ ((d - m : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hd1 (le_of_lt hb_pos)
  rw [hb2] at hmul1
  rw [hb1, hb2]
  nlinarith
lemma gap1Gam_nonneg {d m r1 r0 e : ℕ} (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e) (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e) :
    0 ≤ gap1Gam d m r1 r0 e := by
  have hu0 := gap1_u0_gt_five_thirds hm1 hm3 hr1 hr0 he hgt
  unfold gap1Gam gap1AlphaM
  have hB := BStar_nonneg (k := m + 1) (m0 := m + 1) le_rfl (gap1Theta0_le_one hm3 hr1e) (by linarith)
  have h1 : (0 : ℝ) ≤ (r1 : ℝ) / ((d - m : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h2 : (0 : ℝ) ≤ 2 / (((d - m - 1 : ℕ) : ℝ) * ((d - m - 2 : ℕ) : ℝ)) := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) (by linarith)) hB
theorem shiftRat_gap1_bellman_to_linear {d m r1 r0 e : ℕ}
    (hd8 : 8 ≤ d) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (a du w : Fin (d - m) → ℕ)
    (ha_sum : ∑ r, a r = r1) (hw_sum : ∑ r, w r = e)
    (hvec : ∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧
      r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1))
    (c : ℕ) (hc : c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e)
    {s : ℝ} (hs : 0 ≤ s)
    (hlin : 0 ≤ ZVal d m (gap1ThetaW d m r1 r0 e) s -
      ZVal d (m + 1) (gap1Theta0 d m r1 r0 e) s -
      ((r1 : ℝ) / ((d - m : ℕ) : ℝ)) * gap1AlphaM d m *
        WVal d (m + 1) (gap1Theta0 d m r1 r0 e) s) :
    ShiftRatBellmanDeriv d m r1 r0 e a du w c s := by
  let b : ℕ := d - m
  let H0n : ℕ := min r0 e
  let θ₀ := gap1Theta0 d m r1 r0 e
  let θW := gap1ThetaW d m r1 r0 e
  let θ'W := thetaShiftRat d m (r1 + c) (r0 + d - 2 - c) (e - c)
  have hb3 : 3 ≤ b := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb2_pos : (0 : ℝ) < ((b - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH0_eq : shiftRatH d m r1 r0 e = (H0n : ℝ) := gap1H0_eq hr1
  have hH0_pos : 1 ≤ H0n := by dsimp only [H0n]; omega
  have hdm1 : d - (m + 1) = b - 1 := by omega
  have hdm2 : d - 1 - (m + 1) = b - 2 := by omega
  have hθ0_le1 : θ₀ ≤ 1 := gap1Theta0_le_one hm3 hr1e
  have hθ0_le_W : θ₀ ≤ θW := gap1Theta0_le_thetaW hm3 hr1e
  have hθW_le1 : θW ≤ 1 := gap1ThetaW_le_one d m r1 r0 e
  have hbase0_m : 0 ≤ xVal d m θ₀ := gap1Theta0_base_nonneg hm3
  have hbase0_m1 : 0 ≤ xVal d (m + 1) θ₀ := le_trans hbase0_m (xVal_mono_k (Nat.le_succ m) hθ0_le1)
  let I : Set ℝ := Set.Icc 0 (r1 : ℝ)
  let Rmax : ℝ → ℝ := fun x =>
    min ((r1 : ℝ) + (H0n : ℝ) + ((d - 1 : ℕ) : ℝ) - 2 * x) (((d - 1) * (b - 1) : ℕ) : ℝ)
  let θmax : ℝ → ℝ := fun x => (Rmax x / ((b - 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) / ((b - 2 : ℕ) : ℝ)
  let θ_base : ℝ := -(((m + 1 : ℕ) : ℝ) / ((b - 2 : ℕ) : ℝ))
  have hbase_bot : 0 ≤ xVal d (m + 1) θ_base := by
    unfold xVal
    have hcast : (d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ) = ((b - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]; dsimp only [θ_base]; rw [neg_mul, div_mul_cancel₀ _ (ne_of_gt hb2_pos)]; linarith
  have hθmax_mem : ∀ x ∈ I, θmax x ∈ Set.Icc θ_base 1 := by
    intro x hx
    have hRnn : 0 ≤ Rmax x := by
      refine le_min ?_ (Nat.cast_nonneg _)
      have hle : r1 ≤ d - 1 := by omega
      have hcast : (r1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle
      have h1 : x ≤ (r1 : ℝ) := hx.2
      linarith [Nat.cast_nonneg (α := ℝ) H0n]
    have hRle : Rmax x ≤ ((d - 1 : ℕ) : ℝ) * ((b - 1 : ℕ) : ℝ) :=
      le_trans (min_le_right _ _) (by rw [Nat.cast_mul])
    constructor
    · dsimp only [θmax, θ_base]; rw [sub_div]
      linarith [div_nonneg (div_nonneg hRnn (le_of_lt hb1_pos)) (le_of_lt hb2_pos)]
    · dsimp only [θmax]; rw [div_le_one hb2_pos]
      have hdiv : Rmax x / ((b - 1 : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := (div_le_iff₀ hb1_pos).mpr hRle
      have hsub : ((d - 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + ((b - 2 : ℕ) : ℝ) := by
        have h : d - 1 = (m + 1) + (b - 2) := by omega
        exact_mod_cast h
      linarith
  have hθmax_anti : Antitone θmax := fun x y hxy =>
    div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right
      (min_le_min (by linarith) le_rfl) (le_of_lt hb1_pos)) _) (le_of_lt hb2_pos)
  have hθmax_concave : ConcaveOn ℝ I θmax := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x _ y _ p q hp hq hpq
    have hq' : q = 1 - p := by linarith
    simp only [smul_eq_mul]
    have hRc : p * Rmax x + q * Rmax y ≤ Rmax (p * x + q * y) := by
      dsimp only [Rmax]
      refine le_min ?_ ?_
      · exact le_trans
          (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hp)
            (mul_le_mul_of_nonneg_left (min_le_left _ _) hq))
          (le_of_eq (by rw [hq']; ring))
      · exact le_trans
          (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hp)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hq))
          (le_of_eq (by rw [hq']; ring))
    dsimp only [θmax]
    have hlin : p * ((Rmax x / ((b - 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) / ((b - 2 : ℕ) : ℝ)) +
        q * ((Rmax y / ((b - 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) / ((b - 2 : ℕ) : ℝ)) =
        ((p * Rmax x + q * Rmax y) / ((b - 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) / ((b - 2 : ℕ) : ℝ) := by
      field_simp [ne_of_gt hb1_pos, ne_of_gt hb2_pos]; rw [hq']; ring
    rw [hlin]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right hRc (le_of_lt hb1_pos)) _)
      (le_of_lt hb2_pos)
  let φ : ℝ → ℝ := fun x => cliqueInterp d (m + 1) (θmax x) s
  have hF_anti : AntitoneOn (fun θ => cliqueInterp d (m + 1) θ s) (Set.Icc θ_base 1) := by
    intro θ₁ h₁ θ₂ h₂ hle
    have hb1 : 0 ≤ xVal d (m + 1) θ₁ := by
      unfold xVal at hbase_bot ⊢
      have hcast : (d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ) = ((b - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast] at hbase_bot ⊢; nlinarith [h₁.1]
    exact cliqueInterp_antitone_theta (by omega : m + 1 < d) hle h₂.2 hb1 le_rfl (by omega) hs
  have hF_conv : ConvexOn ℝ (Set.Icc θ_base 1) (fun θ => cliqueInterp d (m + 1) θ s) :=
    cliqueInterp_convexOn_theta (by omega) hs hbase_bot
  have hφ_mono : MonotoneOn φ I := fun x hx y hy hxy => hF_anti (hθmax_mem y hy) (hθmax_mem x hx) (hθmax_anti hxy)
  have hφ_conv : ConvexOn ℝ I φ := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy p q hp hq hpq
    have hcomb_mem : p * θmax x + q * θmax y ∈ Set.Icc θ_base 1 := by
      simpa only [smul_eq_mul] using (convex_Icc θ_base 1) (hθmax_mem x hx) (hθmax_mem y hy) hp hq hpq
    have h1 : φ (p * x + q * y) ≤ cliqueInterp d (m + 1) (p * θmax x + q * θmax y) s := by
      have hc' := hθmax_concave.2 hx hy hp hq hpq; simp only [smul_eq_mul] at hc'
      have hxy_mem : p * x + q * y ∈ I := by
        simpa only [smul_eq_mul] using (convex_Icc (0 : ℝ) (r1 : ℝ)) hx hy hp hq hpq
      exact hF_anti hcomb_mem (hθmax_mem _ hxy_mem) hc'
    have h2 := hF_conv.2 (hθmax_mem x hx) (hθmax_mem y hy) hp hq hpq
    simp only [smul_eq_mul] at h2 ⊢; exact le_trans h1 h2
  have hh_conv : ConvexOn ℝ I (fun x => x * φ x) :=
    mul_convexOn_of_monotoneOn_convexOn (fun x hx => hx.1) hφ_mono hφ_conv
  have hpt : ∀ r : Fin (d - m), (a r : ℝ) * φ (a r : ℝ) ≤
      (a r : ℝ) * cliqueInterp d (m + 1) (thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s := by
    intro r
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have har_le_r1 : a r ≤ r1 := by rw [← ha_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    have hwr_le_e : w r ≤ e := by rw [← hw_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    have har_mem : (a r : ℝ) ∈ I := ⟨Nat.cast_nonneg _, Nat.cast_le.mpr har_le_r1⟩
    have hH' := shiftRatH_le_min d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)
    have hRle : ((r1 - a r + du r : ℕ) : ℝ) + shiftRatH d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) ≤ Rmax (a r : ℝ) := by
      obtain ⟨h1, _, h3⟩ := hvec r
      dsimp only [Rmax]
      refine le_min ?_ ?_
      · have hsub_cast : ((r1 - a r + du r : ℕ) : ℝ) = (r1 : ℝ) - (a r : ℝ) + (du r : ℝ) := by
          rw [Nat.cast_add, Nat.cast_sub har_le_r1]
        have h1' : (a r : ℝ) + (du r : ℝ) + (w r : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        by_cases hre : r0 ≤ e
        · have hH0_r0 : (H0n : ℝ) = (r0 : ℝ) := by dsimp only [H0n]; rw [min_eq_left hre]
          have hHr0 : shiftRatH d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) ≤ ((r0 + w r : ℕ) : ℝ) :=
            le_trans hH' (min_le_left _ _)
          push_cast at hHr0; linarith
        · have hH0_e : (H0n : ℝ) = (e : ℝ) := by dsimp only [H0n]; rw [min_eq_right (by omega)]
          have hHe : shiftRatH d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) ≤ ((e - w r : ℕ) : ℝ) :=
            le_trans hH' (min_le_right _ _)
          rw [Nat.cast_sub hwr_le_e] at hHe
          linarith [Nat.cast_nonneg (α := ℝ) (w r)]
      · have hHe : shiftRatH d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) ≤ ((e - w r : ℕ) : ℝ) :=
          le_trans hH' (min_le_right _ _)
        have h3' : ((r1 - a r + du r : ℕ) : ℝ) + ((e - w r : ℕ) : ℝ) ≤ (((d - 1) * (b - 1) : ℕ) : ℝ) := by
          exact_mod_cast h3
        linarith
    have hθ_le : thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) ≤ θmax (a r : ℝ) := by
      unfold thetaShiftRat; rw [if_pos (by omega), hdm1, hdm2]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right hRle (le_of_lt hb1_pos)) _)
        (le_of_lt hb2_pos)
    have hθ_ge0 : θ_base ≤ thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) := by
      unfold thetaShiftRat; rw [if_pos (by omega), hdm1, hdm2, sub_div]
      dsimp only [θ_base]
      have hnum_nn : 0 ≤ ((r1 - a r + du r : ℕ) : ℝ) +
          shiftRatH d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) :=
        add_nonneg (Nat.cast_nonneg _) (shiftRatH_nonneg d (m + 1) _ _ _)
      linarith [div_nonneg (div_nonneg hnum_nn (le_of_lt hb1_pos)) (le_of_lt hb2_pos)]
    exact hF_anti ⟨hθ_ge0, le_trans hθ_le (hθmax_mem _ har_mem).2⟩ (hθmax_mem _ har_mem) hθ_le
  have hjensen : (r1 : ℝ) * φ ((r1 : ℝ) / (b : ℝ)) ≤
      ∑ r : Fin (d - m), (a r : ℝ) * φ (a r : ℝ) := by
    have hsum_w : ∑ _r : Fin (d - m), ((1 : ℝ) / (b : ℝ)) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
      exact mul_inv_cancel₀ (ne_of_gt hb_pos)
    have hmem_a : ∀ r ∈ (Finset.univ : Finset (Fin (d - m))), (a r : ℝ) ∈ I := fun r _ => by
      have har_le_r1 : a r ≤ r1 := by rw [← ha_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr har_le_r1⟩
    have havg : ∑ r : Fin (d - m), ((1 : ℝ) / (b : ℝ)) * (a r : ℝ) = (r1 : ℝ) / (b : ℝ) := by
      rw [← Finset.mul_sum]; have hcast : ∑ r : Fin (d - m), (a r : ℝ) = (r1 : ℝ) := by exact_mod_cast ha_sum
      rw [hcast]; ring
    have hj := hh_conv.map_sum_le (fun _ _ => div_nonneg zero_le_one (le_of_lt hb_pos)) hsum_w hmem_a
    simp only [smul_eq_mul] at hj; rw [havg, ← Finset.mul_sum] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt hb_pos)
    have h1 : (b : ℝ) * ((r1 : ℝ) / (b : ℝ) * φ ((r1 : ℝ) / (b : ℝ))) = (r1 : ℝ) * φ ((r1 : ℝ) / (b : ℝ)) := by
      field_simp [ne_of_gt hb_pos]
    have h2 : (b : ℝ) * (1 / (b : ℝ) * ∑ r : Fin (d - m), (a r : ℝ) * φ (a r : ℝ)) =
        ∑ r : Fin (d - m), (a r : ℝ) * φ (a r : ℝ) := by
      field_simp [ne_of_gt hb_pos]
    linarith
  have hmean_mem : (r1 : ℝ) / (b : ℝ) ∈ I :=
    ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hb_pos), div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.mpr (by omega))⟩
  let θBu : ℝ := θmax ((r1 : ℝ) / (b : ℝ))
  have hθBu_mem : θBu ∈ Set.Icc θ_base 1 := hθmax_mem _ hmean_mem
  have hθBu_le : θBu ≤ θ₀ + 2 * (H0n : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ) * ((b - 2 : ℕ) : ℝ)) := by
    have hcons : (((r1 : ℝ) + (H0n : ℝ) + ((d - 1 : ℕ) : ℝ) - 2 * ((r1 : ℝ) / (b : ℝ))) / ((b - 1 : ℕ) : ℝ) -
        ((m + 1 : ℕ) : ℝ)) / ((b - 2 : ℕ) : ℝ) =
        θ₀ + 2 * (H0n : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ) * ((b - 2 : ℕ) : ℝ)) := by
      dsimp only [θ₀]; unfold gap1Theta0 thetaShiftRat
      rw [if_pos (by omega), hH0_eq]
      have hdm1' : ((d - 1 - m : ℕ) : ℝ) = ((b - 1 : ℕ) : ℝ) := by congr 1; omega
      have hd1 : ((d - 1 : ℕ) : ℝ) = (m : ℝ) + ((b - 1 : ℕ) : ℝ) := by
        have h : d - 1 = m + (b - 1) := by omega
        exact_mod_cast h
      have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hb2 : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hdm1']
      change (((r1 : ℝ) + (H0n : ℝ) + ((d - 1 : ℕ) : ℝ) - 2 * ((r1 : ℝ) / (b : ℝ))) / ((b - 1 : ℕ) : ℝ) -
        ((m + 1 : ℕ) : ℝ)) / ((b - 2 : ℕ) : ℝ) =
        (((r1 : ℝ) + (H0n : ℝ)) / (b : ℝ) - (m : ℝ)) / ((b - 1 : ℕ) : ℝ) +
        2 * (H0n : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ) * ((b - 2 : ℕ) : ℝ))
      field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos, ne_of_gt hb2_pos]
      rw [hd1, hb1, hb2]; push_cast; ring
    rw [← hcons]; dsimp only [θBu, θmax]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right (min_le_left _ _) (le_of_lt hb1_pos)) _)
      (le_of_lt hb2_pos)
  have hbase_Bu : 0 ≤ xVal d (m + 1) θBu := by
    unfold xVal at hbase_bot ⊢
    have hcast : (d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ) = ((b - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast] at hbase_bot ⊢; nlinarith [hθBu_mem.1]
  have hZBu_tan : -((H0n : ℝ) * ((r1 : ℝ) / (b : ℝ)) * gap1AlphaM d m * WVal d (m + 1) θ₀ s) ≤
      (r1 : ℝ) * (ZVal d (m + 1) θBu s - ZVal d (m + 1) θ₀ s) := by
    have htan := ZVal_tangent_ge (by omega : m + 1 < d) hθ0_le1 hθBu_mem.2 hbase0_m1 hbase_Bu (m + 1) le_rfl (by omega) s hs
    have hWnn := (WVal_props hθ0_le1 hbase0_m1).1 (m + 1) le_rfl (by omega) s hs
    have hstep : -(2 * (H0n : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ) * ((b - 2 : ℕ) : ℝ))) ≤ θ₀ - θBu := by linarith
    have h1 := mul_le_mul_of_nonneg_right hstep hWnn
    have h2 := mul_le_mul_of_nonneg_left (le_trans h1 htan) (Nat.cast_nonneg (α := ℝ) r1)
    have heq : (r1 : ℝ) * (-(2 * (H0n : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ) * ((b - 2 : ℕ) : ℝ))) * WVal d (m + 1) θ₀ s) =
        -((H0n : ℝ) * ((r1 : ℝ) / (b : ℝ)) * gap1AlphaM d m * WVal d (m + 1) θ₀ s) := by
      unfold gap1AlphaM; dsimp only [b] at hb_pos hb1_pos hb2_pos ⊢
      field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos, ne_of_gt hb2_pos]
    linarith
  have hB_Z : (r1 : ℝ) * ZVal d (m + 1) θBu s ≤
      ∑ r : Fin (d - m), (a r : ℝ) *
        ZVal d (m + 1) (thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s := by
    have hsum_F := le_trans hjensen (Finset.sum_le_sum fun r _ => hpt r)
    have hmul := mul_le_mul_of_nonneg_left hsum_F (le_of_lt (Real.exp_pos ((d : ℝ) * s)))
    rw [Finset.mul_sum] at hmul
    have hrhs : ∑ r : Fin (d - m), Real.exp ((d : ℝ) * s) *
        ((a r : ℝ) * cliqueInterp d (m + 1) (thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s) =
        ∑ r : Fin (d - m), (a r : ℝ) *
          ZVal d (m + 1) (thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s :=
      Finset.sum_congr rfl fun r _ => by unfold ZVal; ring
    have hlhs : Real.exp ((d : ℝ) * s) * ((r1 : ℝ) * φ ((r1 : ℝ) / (b : ℝ))) = (r1 : ℝ) * ZVal d (m + 1) θBu s := by
      unfold ZVal; dsimp only [φ, θBu]; ring
    linarith
  have hW_Z : (H0n : ℝ) * (ZVal d m θW s - ZVal d (m + 1) θ₀ s) ≤
      (r0 : ℝ) * ZVal d m θ'W s - ((r0 : ℝ) - (H0n : ℝ)) * ZVal d m θ₀ s - (H0n : ℝ) * ZVal d (m + 1) θ₀ s := by
    have hbase'W : 0 ≤ xVal d m θ'W := thetaShiftRat_base_nonneg (by omega)
    by_cases hre : r0 ≤ e
    · have hH0_r0 : (H0n : ℝ) = (r0 : ℝ) := by dsimp only [H0n]; rw [min_eq_left hre]
      have hθ'W_le_W : θ'W ≤ θW := by
        dsimp only [θ'W, θW]; unfold gap1ThetaW
        refine le_min (thetaShiftRat_le_one (by omega) (by omega)) ?_
        unfold gap1Theta0 thetaShiftRat; rw [if_pos (by omega), if_pos (by omega), hH0_eq]
        have hHW := le_trans (shiftRatH_le_min d m (r1 + c) (r0 + d - 2 - c) (e - c)) (min_le_left _ _)
        have hdm1' : d - 1 - m = b - 1 := by omega
        have hsum_nat : (r1 + c) + (r0 + d - 2 - c) = r1 + r0 + (d - 2) := by omega
        have hsum_r : ((r1 + c : ℕ) : ℝ) + shiftRatH d m (r1 + c) (r0 + d - 2 - c) (e - c) ≤
            (r1 : ℝ) + (H0n : ℝ) + ((d - 2 : ℕ) : ℝ) := by
          have hcast : ((r1 + c : ℕ) : ℝ) + ((r0 + d - 2 - c : ℕ) : ℝ) =
              (r1 : ℝ) + (r0 : ℝ) + ((d - 2 : ℕ) : ℝ) := by exact_mod_cast hsum_nat
          linarith
        rw [hdm1']
        have hrhs : (((r1 : ℝ) + (H0n : ℝ)) / (b : ℝ) - (m : ℝ)) / ((b - 1 : ℕ) : ℝ) +
            ((d - 2 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ)) =
            (((r1 : ℝ) + (H0n : ℝ) + ((d - 2 : ℕ) : ℝ)) / (b : ℝ) - (m : ℝ)) / ((b - 1 : ℕ) : ℝ) := by
          field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]; ring
        rw [hrhs]
        exact div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right hsum_r (le_of_lt hb_pos)) _)
          (le_of_lt hb1_pos)
      have hZ_ge := (ZVal_antitone_theta (by omega : m < d) hθ'W_le_W hθW_le1 hbase'W).1 m le_rfl (by omega) s hs
      have hmul := mul_le_mul_of_nonneg_left hZ_ge (Nat.cast_nonneg (α := ℝ) r0)
      rw [hH0_r0]; linarith only [hmul]
    · have hH0_e : (H0n : ℝ) = (e : ℝ) := by dsimp only [H0n]; rw [min_eq_right (by omega)]
      have hθ'W_le_0 : θ'W ≤ θ₀ := by
        dsimp only [θ'W, θ₀]; unfold gap1Theta0 thetaShiftRat
        rw [if_pos (by omega), if_pos (by omega), hH0_eq, hH0_e]
        have hHW := le_trans (shiftRatH_le_min d m (r1 + c) (r0 + d - 2 - c) (e - c)) (min_le_right _ _)
        have hsum_nat : (r1 + c) + (e - c) = r1 + e := by omega
        have hsum_r : ((r1 + c : ℕ) : ℝ) + shiftRatH d m (r1 + c) (r0 + d - 2 - c) (e - c) ≤ (r1 : ℝ) + (e : ℝ) := by
          have hcast : ((r1 + c : ℕ) : ℝ) + ((e - c : ℕ) : ℝ) = (r1 : ℝ) + (e : ℝ) := by exact_mod_cast hsum_nat
          linarith only [hHW, hcast]
        exact div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right hsum_r (Nat.cast_nonneg _)) _)
          (Nat.cast_nonneg _)
      have hZ1 := (ZVal_antitone_theta (by omega : m < d) hθ'W_le_0 hθ0_le1 hbase'W).1 m le_rfl (by omega) s hs
      have hZ2 := (ZVal_antitone_theta (by omega : m < d) hθ0_le_W hθW_le1 hbase0_m).1 m le_rfl (by omega) s hs
      have hr0_ge : 0 ≤ (r0 : ℝ) - (H0n : ℝ) := by
        have hle : (e : ℝ) ≤ (r0 : ℝ) := Nat.cast_le.mpr (by omega)
        linarith only [hH0_e, hle]
      have hm1 := mul_le_mul_of_nonneg_left hZ1 hr0_ge
      have hm2 := mul_le_mul_of_nonneg_left (le_trans hZ2 hZ1) (Nat.cast_nonneg (α := ℝ) H0n)
      linarith only [hm1, hm2]
  have hZ_total : 0 ≤
      (∑ r : Fin (d - m), (a r : ℝ) *
        ZVal d (m + 1) (thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s) -
      (r1 : ℝ) * ZVal d (m + 1) θ₀ s +
      (r0 : ℝ) * ZVal d m θ'W s - ((r0 : ℝ) - (H0n : ℝ)) * ZVal d m θ₀ s -
      (H0n : ℝ) * ZVal d (m + 1) θ₀ s := by
    have hH0_nn : (0 : ℝ) ≤ (H0n : ℝ) := Nat.cast_nonneg _
    have hmul := mul_nonneg hH0_nn hlin
    dsimp only [θ₀, θW, b] at hZBu_tan hB_Z hW_Z ⊢
    linarith only [hmul, hZBu_tan, hB_Z, hW_Z]
  unfold ShiftRatBellmanDeriv V_shiftRat
  have hmu0 : muRate d m (thetaShiftRat d m r1 r0 e) = (r1 : ℝ) + (H0n : ℝ) := by
    rw [muRate_thetaShiftRat (by omega), hH0_eq]
  rw [hmu0]
  have hF_mul : 0 ≤ Real.exp ((d : ℝ) * s) *
      (-(((m + r1 + r0 : ℕ) : ℝ)) * cliqueInterp d m θ₀ s +
        ((∑ r : Fin (d - m), (a r : ℝ) * cliqueInterp d (m + 1)
            (thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s) +
         (r0 : ℝ) * cliqueInterp d m θ'W s) -
        (-(m : ℝ) * cliqueInterp d m θ₀ s +
          ((r1 : ℝ) + (H0n : ℝ)) * (cliqueInterp d (m + 1) θ₀ s - cliqueInterp d m θ₀ s))) := by
    unfold ZVal at hZ_total
    have hsum_e : ∑ r : Fin (d - m), (a r : ℝ) * (Real.exp ((d : ℝ) * s) *
          cliqueInterp d (m + 1) (thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s) =
        Real.exp ((d : ℝ) * s) * ∑ r : Fin (d - m), (a r : ℝ) *
          cliqueInterp d (m + 1) (thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) s := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsum_e] at hZ_total
    have hcast : ((m + r1 + r0 : ℕ) : ℝ) = (m : ℝ) + (r1 : ℝ) + (r0 : ℝ) := by push_cast; ring
    rw [hcast]; linarith only [hZ_total]
  have hF := nonneg_of_mul_nonneg_right hF_mul (Real.exp_pos _)
  dsimp only [θ₀, θ'W, gap1Theta0] at hF ⊢; linarith only [hF]
theorem shiftRat_gap1_small_x0 {d m r1 r0 e : ℕ}
    (hd8 : 8 ≤ d) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hsmall : 3 * r1 + min r0 e ≤ m + 2 * (d - m) - 2)
    (a du w : Fin (d - m) → ℕ)
    (ha_sum : ∑ r, a r = r1) (hw_sum : ∑ r, w r = e)
    (hvec : ∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧
      r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1))
    (c : ℕ) (hc : c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e)
    {s : ℝ} (hs : 0 ≤ s) :
    ShiftRatBellmanDeriv d m r1 r0 e a du w c s := by
  refine shiftRat_gap1_bellman_to_linear hd8 hm1 hm3 hr1 hr0 he hr1e a du w ha_sum hw_sum hvec c hc hs ?_
  let b : ℕ := d - m
  let H0n : ℕ := min r0 e
  let θ₀ := gap1Theta0 d m r1 r0 e
  let θW := gap1ThetaW d m r1 r0 e
  let θL := gap1ThetaL d m r1 r0 e
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb2_pos : (0 : ℝ) < ((b - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ0_le1 : θ₀ ≤ 1 := gap1Theta0_le_one hm3 hr1e
  have hθW_le1 : θW ≤ 1 := gap1ThetaW_le_one d m r1 r0 e
  have hθL_le_0 : θL ≤ θ₀ := by
    dsimp only [θL]; unfold gap1ThetaL gap1AlphaM
    have hnn : (0 : ℝ) ≤ ((r1 : ℝ) / (b : ℝ)) * (2 / (((b - 1 : ℕ) : ℝ) * ((b - 2 : ℕ) : ℝ))) := by positivity
    linarith
  have hθL_le1 : θL ≤ 1 := le_trans hθL_le_0 hθ0_le1
  have hbase0_m1 : 0 ≤ xVal d (m + 1) θ₀ :=
    le_trans (gap1Theta0_base_nonneg hm3) (xVal_mono_k (Nat.le_succ m) hθ0_le1)
  have hbaseW_m : 0 ≤ xVal d m θW := le_trans zero_le_one (gap1ThetaW_base_ge_one hm1 hm3 hr1 hr0 he hr1e)
  have hxL_form : (b : ℝ) * ((b - 1 : ℕ) : ℝ) * xVal d (m + 1) θL =
      ((b - 2 : ℕ) : ℝ) * ((r1 : ℝ) + (H0n : ℝ)) + (b : ℝ) * ((d - 1 : ℕ) : ℝ) - 2 * (r1 : ℝ) := by
    have hcast : (d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ) = ((b - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hdiff : xVal d (m + 1) θL = xVal d (m + 1) θ₀ - 2 * (r1 : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ)) := by
      dsimp only [θL, θ₀, b] at hb_pos hb1_pos hb2_pos hcast ⊢
      unfold xVal gap1ThetaL gap1AlphaM
      rw [hcast]; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos, ne_of_gt hb2_pos]; ring
    rw [hdiff, mul_sub, gap1_x1_formula (r0 := r0) (e := e) hm3 hr1]
    dsimp only [b, H0n] at hb_pos hb1_pos ⊢
    field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
  have hxL_gt1 : 1 < xVal d (m + 1) θL := by
    have hprod_pos : 0 < (b : ℝ) * ((b - 1 : ℕ) : ℝ) := mul_pos hb_pos hb1_pos
    suffices h : (b : ℝ) * ((b - 1 : ℕ) : ℝ) < (b : ℝ) * ((b - 1 : ℕ) : ℝ) * xVal d (m + 1) θL by nlinarith
    rw [hxL_form]
    have hd1 : ((d - 1 : ℕ) : ℝ) = (m : ℝ) + ((b - 1 : ℕ) : ℝ) := by
      have h : d - 1 = m + (b - 1) := by omega
      exact_mod_cast h
    have hb2 : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hd1, hb2]
    have hH0_nat : 1 ≤ H0n := by dsimp only [H0n]; omega
    have hH0 : (1 : ℝ) ≤ (H0n : ℝ) := by exact_mod_cast hH0_nat
    by_cases hb4 : 4 ≤ b
    · have hb4r : (4 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb4
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith [Nat.cast_nonneg (α := ℝ) r1]
    · have hb_eq : b = 3 := by omega
      have hm_ge : 5 ≤ m := by omega
      have hbr : (b : ℝ) = 3 := by exact_mod_cast hb_eq
      have hmr : (5 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge
      have hr1r : (r1 : ℝ) ≤ 3 := by exact_mod_cast (by omega : r1 ≤ 3)
      rw [hbr]; linarith
  have hbaseL_m1 : 0 ≤ xVal d (m + 1) θL := by linarith
  suffices hD : ∀ k, m ≤ k → k ≤ d - 1 → ∀ t, 0 ≤ t → 0 ≤ ZVal d k θW t - ZVal d (k + 1) θL t by
    have hDm := hD m le_rfl (by omega) s hs
    have htan := ZVal_tangent_ge (by omega : m + 1 < d) hθ0_le1 hθL_le1 hbase0_m1 hbaseL_m1 (m + 1) le_rfl (by omega) s hs
    have hdiff : θ₀ - θL = ((r1 : ℝ) / (b : ℝ)) * gap1AlphaM d m := by dsimp only [θL]; unfold gap1ThetaL; ring
    rw [hdiff] at htan; linarith
  have hxm_le : xVal d m θW ≤ xVal d (m + 1) θL := by
    have hW_le := gap1ThetaW_xVal_le (r0 := r0) (e := e) hm3 hr1
    refine le_trans hW_le ?_
    have hprod_pos : 0 < (b : ℝ) * ((b - 1 : ℕ) : ℝ) := mul_pos hb_pos hb1_pos
    suffices h : (b : ℝ) * ((b - 1 : ℕ) : ℝ) * (((r1 : ℝ) + (H0n : ℝ) + ((d - 2 : ℕ) : ℝ)) / (b : ℝ)) ≤
        (b : ℝ) * ((b - 1 : ℕ) : ℝ) * xVal d (m + 1) θL by nlinarith
    rw [hxL_form]
    have hmul : (b : ℝ) * ((b - 1 : ℕ) : ℝ) * (((r1 : ℝ) + (H0n : ℝ) + ((d - 2 : ℕ) : ℝ)) / (b : ℝ)) =
        ((b - 1 : ℕ) : ℝ) * ((r1 : ℝ) + (H0n : ℝ) + ((d - 2 : ℕ) : ℝ)) := by field_simp [ne_of_gt hb_pos]
    rw [hmul]
    have hd1 : ((d - 1 : ℕ) : ℝ) = (m : ℝ) + (b : ℝ) - 1 := by
      have h : d - 1 + 1 = m + b := by omega
      have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (m : ℝ) + (b : ℝ) := by exact_mod_cast h
      linarith
    have hd2 : ((d - 2 : ℕ) : ℝ) = (m : ℝ) + (b : ℝ) - 2 := by
      have h : d - 2 + 2 = m + b := by omega
      have hcast : ((d - 2 : ℕ) : ℝ) + 2 = (m : ℝ) + (b : ℝ) := by exact_mod_cast h
      linarith
    have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hb2 : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have hsmall_r : 3 * (r1 : ℝ) + (H0n : ℝ) ≤ (m : ℝ) + 2 * (b : ℝ) - 2 := by
      have h : 3 * r1 + H0n + 2 ≤ m + 2 * b := by omega
      have hcast : 3 * (r1 : ℝ) + (H0n : ℝ) + 2 ≤ (m : ℝ) + 2 * (b : ℝ) := by exact_mod_cast h
      linarith
    rw [hd1, hd2, hb1, hb2]; linarith
  have hxk_le : ∀ k, m ≤ k → k ≤ d - 2 → xVal d k θW ≤ xVal d (k + 1) θL := by
    intro k hmk hk2
    have hd1_le : xVal d (d - 2) θW ≤ xVal d (d - 1) θL := by
      unfold xVal
      have h1 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
      have h2 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [h1, h2]; linarith
    have hlin_W : xVal d k θW = xVal d m θW + ((k - m : ℕ) : ℝ) * (1 - θW) := by
      unfold xVal; rw [Nat.cast_sub hmk]; ring
    have hlin_L : xVal d (k + 1) θL = xVal d (m + 1) θL + ((k - m : ℕ) : ℝ) * (1 - θL) := by
      unfold xVal; rw [Nat.cast_sub hmk]; push_cast; ring
    have hlin_W2 : xVal d (d - 2) θW = xVal d m θW + ((b - 2 : ℕ) : ℝ) * (1 - θW) := by
      unfold xVal
      have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
      have hb2 : ((b - 2 : ℕ) : ℝ) = (d : ℝ) - 2 - (m : ℝ) := by
        dsimp only [b]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hd2, hb2]; ring
    have hlin_L2 : xVal d (d - 1) θL = xVal d (m + 1) θL + ((b - 2 : ℕ) : ℝ) * (1 - θL) := by
      unfold xVal
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hb2 : ((b - 2 : ℕ) : ℝ) = (d : ℝ) - 2 - (m : ℝ) := by
        dsimp only [b]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hd1, hb2]; push_cast; ring
    have hfrac_nn : 0 ≤ ((k - m : ℕ) : ℝ) / ((b - 2 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hb2_pos)
    have hfrac_le1 : ((k - m : ℕ) : ℝ) / ((b - 2 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hb2_pos).mpr (Nat.cast_le.mpr (by omega))
    have hcomb_W : xVal d k θW =
        (1 - ((k - m : ℕ) : ℝ) / ((b - 2 : ℕ) : ℝ)) * xVal d m θW +
        (((k - m : ℕ) : ℝ) / ((b - 2 : ℕ) : ℝ)) * xVal d (d - 2) θW := by
      rw [hlin_W, hlin_W2]; field_simp [ne_of_gt hb2_pos]; ring
    have hcomb_L : xVal d (k + 1) θL =
        (1 - ((k - m : ℕ) : ℝ) / ((b - 2 : ℕ) : ℝ)) * xVal d (m + 1) θL +
        (((k - m : ℕ) : ℝ) / ((b - 2 : ℕ) : ℝ)) * xVal d (d - 1) θL := by
      rw [hlin_L, hlin_L2]; field_simp [ne_of_gt hb2_pos]; ring
    rw [hcomb_W, hcomb_L]
    exact add_le_add (mul_le_mul_of_nonneg_left hxm_le (by linarith))
      (mul_le_mul_of_nonneg_left hd1_le hfrac_nn)
  have haux : ∀ j, j ≤ d - 1 - m → ∀ t, 0 ≤ t → 0 ≤ ZVal d (d - 1 - j) θW t - ZVal d (d - 1 - j + 1) θL t := by
    intro j
    induction j with
    | zero =>
      intro _ t ht
      simp only [Nat.sub_zero, show d - 1 + 1 = d by omega, ZVal_d]
      linarith [ZVal_ge_one hθW_le1 hbaseW_m (by omega : m ≤ d - 1) (by omega) ht]
    | succ j ih =>
      intro hj t ht
      obtain ⟨k, hk⟩ : ∃ k, k = d - 1 - (j + 1) := ⟨_, rfl⟩
      have hmk : m ≤ k := by omega
      have hk2 : k ≤ d - 2 := by omega
      have hsucc : d - 1 - j = k + 1 := by omega
      rw [← hk]; rw [hsucc] at ih
      refine ode_nonneg_of_deriv
        (g := fun u => ZVal d k θW u - ZVal d (k + 1) θL u)
        (lam := muRate d (k + 1) θL - ((d - (k + 1) : ℕ) : ℝ))
        (by simp [ZVal_zero])
        (fun u _ => (ZVal_hasDerivAt (by omega : k < d) θW u).sub (ZVal_hasDerivAt (by omega : k + 1 < d) θL u))
        (fun u hu => ?_) ht
      have hb_k : ((d - k : ℕ) : ℝ) = ((d - (k + 1) : ℕ) : ℝ) + 1 := by
        have h : d - k = d - (k + 1) + 1 := by omega
        exact_mod_cast h
      have hG : ZVal d k θW u - ZVal d (k + 1) θW u = GVal d k θW u := (GVal_of_lt (by omega) θW u).symm
      have halg : ((-(muRate d k θW - ((d - k : ℕ) : ℝ)) * ZVal d k θW u + muRate d k θW * ZVal d (k + 1) θW u) -
            (-(muRate d (k + 1) θL - ((d - (k + 1) : ℕ) : ℝ)) * ZVal d (k + 1) θL u +
              muRate d (k + 1) θL * ZVal d (k + 1 + 1) θL u)) +
          (muRate d (k + 1) θL - ((d - (k + 1) : ℕ) : ℝ)) * (ZVal d k θW u - ZVal d (k + 1) θL u) =
          muRate d (k + 1) θL * (ZVal d (k + 1) θW u - ZVal d (k + 1 + 1) θL u) +
          (ZVal d k θW u - (muRate d k θW - muRate d (k + 1) θL) * GVal d k θW u) := by
        rw [hb_k, ← hG]; ring
      rw [halg]
      have hδ_le : muRate d k θW - muRate d (k + 1) θL ≤ xVal d k θW := by
        unfold muRate; rw [hb_k]
        have hxle := hxk_le k hmk hk2
        have := mul_le_mul_of_nonneg_left hxle (Nat.cast_nonneg (α := ℝ) (d - (k + 1)))
        linarith
      have hGnn := (GVal_props hθW_le1 hbaseW_m).1 k hmk (by omega) u hu
      have hgap := (ZVal_gap_bounds hθW_le1 hbaseW_m hmk (by omega) hu).1
      have hterm2 : 0 ≤ ZVal d k θW u - (muRate d k θW - muRate d (k + 1) θL) * GVal d k θW u := by
        have := mul_le_mul_of_nonneg_right hδ_le hGnn; linarith
      exact add_nonneg (mul_nonneg (muRate_nonneg_of_base (by omega : m + 1 ≤ k + 1) hθL_le1 hbaseL_m1)
        (ih (by omega) u hu)) hterm2
  intro k hmk hk1 t ht
  have h := haux (d - 1 - k) (by omega) t ht
  rwa [show d - 1 - (d - 1 - k) = k by omega] at h
theorem shiftRat_gap1_active_of_Pm {d m r1 r0 e : ℕ}
    (hd8 : 8 ≤ d) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (a du w : Fin (d - m) → ℕ)
    (ha_sum : ∑ r, a r = r1) (hw_sum : ∑ r, w r = e)
    (hvec : ∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧
      r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1))
    (c : ℕ) (hc : c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e)
    {s : ℝ} (hs : 0 ≤ s)
    (hPm : 0 ≤ gap1P d m r1 r0 e m s) :
    ShiftRatBellmanDeriv d m r1 r0 e a du w c s := by
  refine shiftRat_gap1_bellman_to_linear hd8 hm1 hm3 hr1 hr0 he hr1e a du w ha_sum hw_sum hvec c hc hs ?_
  have hu0 : 1 < xVal d (m + 1) (gap1Theta0 d m r1 r0 e) := by
    linarith [gap1_u0_gt_five_thirds hm1 hm3 hr1 hr0 he hgt]
  have hT8 := WVal_le_x_mul_BStar_mul_GVal (gap1Theta0_le_one hm3 hr1e) hu0 (m + 1) le_rfl (by omega) s hs
  have hcoef_nn : 0 ≤ ((r1 : ℝ) / ((d - m : ℕ) : ℝ)) * gap1AlphaM d m := by
    unfold gap1AlphaM; positivity
  have hmul := mul_le_mul_of_nonneg_left hT8 hcoef_nn
  unfold gap1P at hPm
  rw [gap1C_m hm3] at hPm
  unfold gap1Gam at hPm
  linarith
theorem gap1P_terminal_nonneg {d m r1 r0 e : ℕ}
    (hd4 : 4 ≤ d) (_hm3 : m + 3 ≤ d)
    (hc0 : 0 ≤ gap1C d m r1 r0 e (d - 2)) (hc9 : gap1C d m r1 r0 e (d - 2) ≤ 9 / 10)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ gap1P d m r1 r0 e (d - 2) t := by
  let θ₀ := gap1Theta0 d m r1 r0 e
  let θW := gap1ThetaW d m r1 r0 e
  let cEnd := gap1C d m r1 r0 e (d - 2)
  have hθW1 : θW ≤ 1 := gap1ThetaW_le_one d m r1 r0 e
  have hd2_lt : d - 2 < d := by omega
  have hd1_lt : d - 1 < d := by omega
  have hsucc2 : d - 2 + 1 = d - 1 := by omega
  have hsucc1 : d - 1 + 1 = d := by omega
  have hb2 : ((d - (d - 2) : ℕ) : ℝ) = 2 := by
    have h : d - (d - 2) = 2 := by omega
    exact_mod_cast h
  have hb1 : ((d - (d - 1) : ℕ) : ℝ) = 1 := by
    have h : d - (d - 1) = 1 := by omega
    exact_mod_cast h
  have hmu1 : muRate d (d - 1) θW = ((d - 1 : ℕ) : ℝ) := muRate_pred (by omega) θW
  have hmu1_0 : muRate d (d - 1) θ₀ = ((d - 1 : ℕ) : ℝ) := muRate_pred (by omega) θ₀
  have hd1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hZpred : ∀ u, ZVal d (d - 1) θ₀ u = ZVal d (d - 1) θW u := fun u => by
    unfold ZVal; rw [cliqueInterp_pred_const (by omega) θ₀ θW u]
  let Send : ℝ → ℝ := fun u =>
    (d : ℝ) * ZVal d (d - 1) θW u - (muRate d (d - 2) θW - (d : ℝ)) * GVal d (d - 2) θW u -
      ((d : ℝ) - 1) - cEnd
  have hSend_nn : ∀ u, 0 ≤ u → 0 ≤ Send u := by
    intro u hu
    refine ode_nonneg_of_deriv (g := Send) (lam := muRate d (d - 2) θW - 2)
      (by dsimp only [Send]; simp [ZVal_zero, GVal_zero]; linarith)
      (fun s _ => ((((ZVal_hasDerivAt hd1_lt θW s).const_mul (d : ℝ)).sub
        ((GVal_hasDerivAt hd2_lt θW s).const_mul (muRate d (d - 2) θW - (d : ℝ)))).sub
        (hasDerivAt_const s ((d : ℝ) - 1))).sub (hasDerivAt_const s cEnd))
      (fun s _ => ?_) hu
    have hZ_d : ZVal d (d - 1 + 1) θW s = 1 := by rw [hsucc1, ZVal_d]
    have hG1 : GVal d (d - 2 + 1) θW s = ZVal d (d - 1) θW s - 1 := by
      rw [hsucc2, GVal_of_lt hd1_lt, hsucc1, ZVal_d]
    have hZ1 : ZVal d (d - 2 + 1) θW s = ZVal d (d - 1) θW s := by rw [hsucc2]
    have halg : (((d : ℝ) * (-(muRate d (d - 1) θW - ((d - (d - 1) : ℕ) : ℝ)) * ZVal d (d - 1) θW s +
            muRate d (d - 1) θW * ZVal d (d - 1 + 1) θW s) -
          (muRate d (d - 2) θW - (d : ℝ)) *
            (-(muRate d (d - 2) θW - ((d - (d - 2) : ℕ) : ℝ)) * GVal d (d - 2) θW s +
              (ZVal d (d - 2 + 1) θW s + muRate d (d - 2 + 1) θW * GVal d (d - 2 + 1) θW s))) - 0 - 0) +
        (muRate d (d - 2) θW - 2) * Send s =
        2 * ((d : ℝ) - 1) - cEnd * (muRate d (d - 2) θW - 2) := by
      dsimp only [Send]; rw [hG1, hsucc2, hmu1, hb1, hb2, hd1_cast, hZ_d]; ring
    rw [halg]
    have hmu_le : muRate d (d - 2) θW ≤ 2 * ((d : ℝ) - 1) := by
      unfold muRate xVal; rw [hb2]
      have hd2_c : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hd2_c]; nlinarith
    have hd4r : (4 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd4
    rcases le_total 0 (muRate d (d - 2) θW - 2) with hpos | hneg
    · have h1 : cEnd * (muRate d (d - 2) θW - 2) ≤ (9 / 10 : ℝ) * (2 * ((d : ℝ) - 2)) :=
        mul_le_mul hc9 (by linarith) hpos (by norm_num)
      linarith
    · have h1 : cEnd * (muRate d (d - 2) θW - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc0 hneg
      linarith
  refine ode_nonneg_of_deriv (g := gap1P d m r1 r0 e (d - 2)) (lam := (d : ℝ) - 2)
    (by unfold gap1P; simp [ZVal_zero, GVal_zero])
    (fun s _ => ((ZVal_hasDerivAt hd2_lt θW s).sub (ZVal_hasDerivAt (by omega : d - 2 + 1 < d) θ₀ s)).sub
      ((GVal_hasDerivAt (by omega : d - 2 + 1 < d) θ₀ s).const_mul cEnd))
    (fun s hs => ?_) ht
  have hGd : GVal d (d - 2 + 1 + 1) θ₀ s = 0 := GVal_of_ge (by omega) θ₀ s
  have hZd : ZVal d (d - 2 + 1 + 1) θ₀ s = 1 := by rw [show d - 2 + 1 + 1 = d by omega, ZVal_d]
  have hG2 : ZVal d (d - 2) θW s = GVal d (d - 2) θW s + ZVal d (d - 1) θW s := by
    have h := GVal_of_lt hd2_lt θW s; rw [hsucc2] at h; linarith
  have hZ1W : ZVal d (d - 2 + 1) θW s = ZVal d (d - 1) θW s := by rw [hsucc2]
  have hZ10 : ZVal d (d - 2 + 1) θ₀ s = ZVal d (d - 1) θW s := by rw [hsucc2, hZpred]
  have halg : ((-(muRate d (d - 2) θW - ((d - (d - 2) : ℕ) : ℝ)) * ZVal d (d - 2) θW s +
          muRate d (d - 2) θW * ZVal d (d - 2 + 1) θW s) -
        (-(muRate d (d - 2 + 1) θ₀ - ((d - (d - 2 + 1) : ℕ) : ℝ)) * ZVal d (d - 2 + 1) θ₀ s +
          muRate d (d - 2 + 1) θ₀ * ZVal d (d - 2 + 1 + 1) θ₀ s) -
        cEnd * (-(muRate d (d - 2 + 1) θ₀ - ((d - (d - 2 + 1) : ℕ) : ℝ)) * GVal d (d - 2 + 1) θ₀ s +
          (ZVal d (d - 2 + 1 + 1) θ₀ s + muRate d (d - 2 + 1 + 1) θ₀ * GVal d (d - 2 + 1 + 1) θ₀ s))) +
      ((d : ℝ) - 2) * gap1P d m r1 r0 e (d - 2) s = Send s := by
    unfold gap1P; dsimp only [Send, θ₀, θW, cEnd]
    rw [hGd, hZd, hZ1W, hZ10, hsucc2, hmu1_0, hb2, hb1, hd1_cast, hG2]; ring
  rw [halg]
  exact hSend_nn s hs
lemma hVal_zero (d k : ℕ) (θ : ℝ) : hVal d k θ 0 = 1 := by
  unfold hVal; split_ifs <;> simp [ZVal_zero, GVal_zero]
lemma hVal_of_ge {d k : ℕ} (hk : d ≤ k) (θ t : ℝ) : hVal d k θ t = 1 := by
  unfold hVal; rw [if_neg (not_lt.mpr hk)]
lemma hVal_of_lt {d k : ℕ} (hk : k < d) (θ t : ℝ) :
    hVal d k θ t = Real.exp (((d : ℝ) - 2) * t) * (ZVal d k θ t - xVal d k θ * GVal d k θ t) := by
  unfold hVal; rw [if_pos hk]
lemma hVal_pred {d : ℕ} (hd2 : 2 ≤ d) (θ t : ℝ) : hVal d (d - 1) θ t = 1 := by
  have hd1_lt : d - 1 < d := by omega
  have hEq : hVal d (d - 1) θ = fun s =>
      Real.exp (((d : ℝ) - 2) * s) * (ZVal d (d - 1) θ s - xVal d (d - 1) θ * GVal d (d - 1) θ s) :=
    funext (hVal_of_lt hd1_lt θ)
  have hderiv : ∀ s : ℝ, HasDerivAt (hVal d (d - 1) θ) 0 s := by
    intro s
    rw [hEq]
    have h1 : HasDerivAt (fun u => Real.exp (((d : ℝ) - 2) * u))
        (((d : ℝ) - 2) * Real.exp (((d : ℝ) - 2) * s)) s := by
      have := hasDerivAt_exp_mul ((d : ℝ) - 2) s; simpa [mul_comm] using this
    have h2 : HasDerivAt (fun u => ZVal d (d - 1) θ u - xVal d (d - 1) θ * GVal d (d - 1) θ u)
        ((-(muRate d (d - 1) θ - ((d - (d - 1) : ℕ) : ℝ)) * ZVal d (d - 1) θ s +
            muRate d (d - 1) θ * ZVal d (d - 1 + 1) θ s) -
          xVal d (d - 1) θ * (-(muRate d (d - 1) θ - ((d - (d - 1) : ℕ) : ℝ)) * GVal d (d - 1) θ s +
            (ZVal d (d - 1 + 1) θ s + muRate d (d - 1 + 1) θ * GVal d (d - 1 + 1) θ s))) s :=
      (ZVal_hasDerivAt hd1_lt θ s).sub ((GVal_hasDerivAt hd1_lt θ s).const_mul (xVal d (d - 1) θ))
    have hmul : HasDerivAt (fun u => Real.exp (((d : ℝ) - 2) * u) *
        (ZVal d (d - 1) θ u - xVal d (d - 1) θ * GVal d (d - 1) θ u)) _ s := h1.mul h2
    have hsucc : d - 1 + 1 = d := by omega
    have hx1 : xVal d (d - 1) θ = (d : ℝ) - 1 := by
      unfold xVal; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hmu1 : muRate d (d - 1) θ = (d : ℝ) - 1 := by
      rw [muRate_pred (by omega), Nat.cast_sub (by omega)]; simp
    have hb1 : ((d - (d - 1) : ℕ) : ℝ) = 1 := by
      have h : d - (d - 1) = 1 := by omega
      exact_mod_cast h
    have hG1 : GVal d (d - 1) θ s = ZVal d (d - 1) θ s - 1 := by
      rw [GVal_of_lt hd1_lt, hsucc, ZVal_d]
    have hGd : GVal d (d - 1 + 1) θ s = 0 := GVal_of_ge (by omega) θ s
    have hZd : ZVal d (d - 1 + 1) θ s = 1 := by rw [hsucc, ZVal_d]
    have hzero : (((d : ℝ) - 2) * Real.exp (((d : ℝ) - 2) * s)) *
          (ZVal d (d - 1) θ s - xVal d (d - 1) θ * GVal d (d - 1) θ s) +
        Real.exp (((d : ℝ) - 2) * s) *
          ((-(muRate d (d - 1) θ - ((d - (d - 1) : ℕ) : ℝ)) * ZVal d (d - 1) θ s +
              muRate d (d - 1) θ * ZVal d (d - 1 + 1) θ s) -
            xVal d (d - 1) θ * (-(muRate d (d - 1) θ - ((d - (d - 1) : ℕ) : ℝ)) * GVal d (d - 1) θ s +
              (ZVal d (d - 1 + 1) θ s + muRate d (d - 1 + 1) θ * GVal d (d - 1 + 1) θ s))) = 0 := by
      rw [hx1, hmu1, hb1, hG1, hGd, hZd]; ring
    exact hzero ▸ hmul
  have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0
  rw [hconst, hVal_zero]
lemma hVal_hasDerivAt {d k : ℕ} (hk : k + 1 < d) (θ t : ℝ) :
    HasDerivAt (hVal d k θ) (-rRate d k θ * hVal d k θ t + qRate d k θ * hVal d (k + 1) θ t) t := by
  have hk_lt : k < d := by omega
  have hEq : hVal d k θ = fun s =>
      Real.exp (((d : ℝ) - 2) * s) * (ZVal d k θ s - xVal d k θ * GVal d k θ s) :=
    funext (hVal_of_lt hk_lt θ)
  rw [hEq]
  have h1 : HasDerivAt (fun u => Real.exp (((d : ℝ) - 2) * u))
      (((d : ℝ) - 2) * Real.exp (((d : ℝ) - 2) * t)) t := by
    have := hasDerivAt_exp_mul ((d : ℝ) - 2) t; simpa [mul_comm] using this
  have h2 : HasDerivAt (fun u => ZVal d k θ u - xVal d k θ * GVal d k θ u)
      ((-(muRate d k θ - ((d - k : ℕ) : ℝ)) * ZVal d k θ t + muRate d k θ * ZVal d (k + 1) θ t) -
        xVal d k θ * (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * GVal d k θ t +
          (ZVal d (k + 1) θ t + muRate d (k + 1) θ * GVal d (k + 1) θ t))) t :=
    (ZVal_hasDerivAt hk_lt θ t).sub ((GVal_hasDerivAt hk_lt θ t).const_mul (xVal d k θ))
  have hmul : HasDerivAt (fun u => Real.exp (((d : ℝ) - 2) * u) *
      (ZVal d k θ u - xVal d k θ * GVal d k θ u)) _ t := h1.mul h2
  have hb_k : ((d - k : ℕ) : ℝ) = ((d - k - 1 : ℕ) : ℝ) + 1 := by
    have h : d - k = d - k - 1 + 1 := by omega
    exact_mod_cast h
  have hb_k1 : d - (k + 1) = d - k - 1 := by omega
  have heq : (((d : ℝ) - 2) * Real.exp (((d : ℝ) - 2) * t)) * (ZVal d k θ t - xVal d k θ * GVal d k θ t) +
      Real.exp (((d : ℝ) - 2) * t) *
        ((-(muRate d k θ - ((d - k : ℕ) : ℝ)) * ZVal d k θ t + muRate d k θ * ZVal d (k + 1) θ t) -
          xVal d k θ * (-(muRate d k θ - ((d - k : ℕ) : ℝ)) * GVal d k θ t +
            (ZVal d (k + 1) θ t + muRate d (k + 1) θ * GVal d (k + 1) θ t))) =
      -rRate d k θ * (Real.exp (((d : ℝ) - 2) * t) * (ZVal d k θ t - xVal d k θ * GVal d k θ t)) +
        qRate d k θ * hVal d (k + 1) θ t := by
    rw [hVal_of_lt hk θ t]
    unfold rRate qRate muRate
    rw [hb_k1, hb_k]; ring
  exact heq ▸ hmul
lemma qRate_sub_rRate {d k : ℕ} (hk : k + 1 ≤ d) (θ : ℝ) :
    qRate d k θ - rRate d k θ = ((d - k - 1 : ℕ) : ℝ) * (2 - θ) := by
  unfold qRate rRate xVal
  have hb_k : ((d - k : ℕ) : ℝ) = ((d - k - 1 : ℕ) : ℝ) + 1 := by
    have h : d - k = d - k - 1 + 1 := by omega
    exact_mod_cast h
  have hcast : (d : ℝ) - 1 - (k : ℝ) = ((d - k - 1 : ℕ) : ℝ) := by
    have h : d - 1 - k = d - k - 1 := by omega
    rw [← h, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have hd_eq : (d : ℝ) = (k : ℝ) + ((d - k - 1 : ℕ) : ℝ) + 1 := by linarith
  rw [hb_k, hcast, hd_eq]; ring
lemma rRate_factor {d k : ℕ} (hk : k + 1 ≤ d) (θ : ℝ) :
    rRate d k θ = ((d - k - 1 : ℕ) : ℝ) * (((d : ℝ) - 2) - ((d - k : ℕ) : ℝ) * (1 - θ)) := by
  unfold rRate xVal
  have hb_k : ((d - k : ℕ) : ℝ) = ((d - k - 1 : ℕ) : ℝ) + 1 := by
    have h : d - k = d - k - 1 + 1 := by omega
    exact_mod_cast h
  have hcast : (d : ℝ) - 1 - (k : ℝ) = ((d - k - 1 : ℕ) : ℝ) := by
    have h : d - 1 - k = d - k - 1 := by omega
    rw [← h, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have hk_eq : (k : ℝ) = (d : ℝ) - 1 - ((d - k - 1 : ℕ) : ℝ) := by linarith
  rw [hb_k, hcast, hk_eq]; ring
theorem hVal_mono_k {d m0 : ℕ} {θ : ℝ} (hd2 : 2 ≤ d) (hθ1 : θ ≤ 1) (hbase : 0 ≤ xVal d m0 θ) :
    (∀ k, m0 ≤ k → k ≤ d → ∀ t, 0 ≤ t → 1 ≤ hVal d k θ t) ∧
    (∀ k, m0 ≤ k → k < d → ∀ t, 0 ≤ t → hVal d (k + 1) θ t ≤ hVal d k θ t) := by
  have haux : ∀ j, j ≤ d - m0 →
      (∀ t, 0 ≤ t → 1 ≤ hVal d (d - j) θ t) ∧
      (∀ t, 0 ≤ t → hVal d (d - j + 1) θ t ≤ hVal d (d - j) θ t) := by
    intro j
    induction j with
    | zero =>
      intro _; simp only [Nat.sub_zero]
      exact ⟨fun t _ => by rw [hVal_of_ge le_rfl], fun t _ => by rw [hVal_of_ge le_rfl, hVal_of_ge (Nat.le_succ d)]⟩
    | succ j ih =>
      intro hj
      obtain ⟨k, hk⟩ : ∃ k, k = d - (j + 1) := ⟨_, rfl⟩
      have hmk : m0 ≤ k := by omega
      have hsucc : d - j = k + 1 := by omega
      rw [← hk]; rw [hsucc] at ih
      obtain ⟨hge1_next, hmono_next⟩ := ih (by omega)
      by_cases hpred : k = d - 1
      · subst hpred
        have h1 : d - 1 + 1 = d := by omega
        exact ⟨fun t _ => by rw [hVal_pred hd2], fun t _ => by rw [hVal_pred hd2, h1, hVal_of_ge le_rfl]⟩
      · have hk1_lt : k + 1 < d := by omega
        have hdiff : ∀ t, 0 ≤ t → hVal d (k + 1) θ t ≤ hVal d k θ t := by
          intro t ht
          suffices hD : 0 ≤ hVal d k θ t - hVal d (k + 1) θ t by linarith
          by_cases hk2 : k + 1 = d - 1
          · refine ode_nonneg_of_deriv (g := fun s => hVal d k θ s - hVal d (k + 1) θ s)
              (lam := rRate d k θ) (by simp [hVal_zero])
              (fun s _ => (hVal_hasDerivAt hk1_lt θ s).sub (by
                have hEq : hVal d (k + 1) θ = fun _ => 1 := funext fun u => by rw [hk2]; exact hVal_pred hd2 θ u
                rw [hEq]; exact hasDerivAt_const s (1 : ℝ)))
              (fun s _ => ?_) ht
            have h1 : hVal d (k + 1) θ s = 1 := by rw [hk2]; exact hVal_pred hd2 θ s
            have halg : (-rRate d k θ * hVal d k θ s + qRate d k θ * hVal d (k + 1) θ s - 0) +
                rRate d k θ * (hVal d k θ s - hVal d (k + 1) θ s) =
                (qRate d k θ - rRate d k θ) * hVal d (k + 1) θ s := by ring
            rw [halg, qRate_sub_rRate (by omega), h1, mul_one]
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
          · have hk2_lt : k + 2 < d := by omega
            refine ode_nonneg_of_deriv (g := fun s => hVal d k θ s - hVal d (k + 1) θ s)
              (lam := rRate d k θ) (by simp [hVal_zero])
              (fun s _ => (hVal_hasDerivAt hk1_lt θ s).sub (hVal_hasDerivAt hk2_lt θ s))
              (fun s hs => ?_) ht
            have halg : ((-rRate d k θ * hVal d k θ s + qRate d k θ * hVal d (k + 1) θ s) -
                  (-rRate d (k + 1) θ * hVal d (k + 1) θ s + qRate d (k + 1) θ * hVal d (k + 1 + 1) θ s)) +
                rRate d k θ * (hVal d k θ s - hVal d (k + 1) θ s) =
                ((qRate d k θ - rRate d k θ) - (qRate d (k + 1) θ - rRate d (k + 1) θ)) * hVal d (k + 1) θ s +
                qRate d (k + 1) θ * (hVal d (k + 1) θ s - hVal d (k + 1 + 1) θ s) := by ring
            rw [halg, qRate_sub_rRate (by omega), qRate_sub_rRate (by omega)]
            have hb_diff : ((d - k - 1 : ℕ) : ℝ) - ((d - (k + 1) - 1 : ℕ) : ℝ) = 1 := by
              have h : d - k - 1 = d - (k + 1) - 1 + 1 := by omega
              have hcast : ((d - k - 1 : ℕ) : ℝ) = ((d - (k + 1) - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast h
              linarith
            have hq_nn : 0 ≤ qRate d (k + 1) θ := by
              unfold qRate
              exact mul_nonneg (Nat.cast_nonneg _) (le_trans hbase (xVal_mono_k (by omega) hθ1))
            have hterm1 : 0 ≤ (((d - k - 1 : ℕ) : ℝ) * (2 - θ) - ((d - (k + 1) - 1 : ℕ) : ℝ) * (2 - θ)) *
                hVal d (k + 1) θ s := by
              have heq : ((d - k - 1 : ℕ) : ℝ) * (2 - θ) - ((d - (k + 1) - 1 : ℕ) : ℝ) * (2 - θ) = 2 - θ := by
                linear_combination (2 - θ) * hb_diff
              rw [heq]; exact mul_nonneg (by linarith) (le_trans zero_le_one (hge1_next s hs))
            exact add_nonneg hterm1 (mul_nonneg hq_nn (sub_nonneg.mpr (hmono_next s hs)))
        exact ⟨fun t ht => le_trans (hge1_next t ht) (hdiff t ht), hdiff⟩
  exact ⟨fun k hmk hkd t ht => by simpa [Nat.sub_sub_self hkd] using (haux (d - k) (by omega)).1 t ht,
    fun k hmk hkd t ht => by simpa [Nat.sub_sub_self (le_of_lt hkd)] using (haux (d - k) (by omega)).2 t ht⟩
theorem rRate_pos_theta0 {d m r1 r0 e j : ℕ}
    (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d) (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (hj1 : m + 2 ≤ j) (hj2 : j ≤ d - 2) :
    0 < rRate d j (gap1Theta0 d m r1 r0 e) := by
  let b : ℕ := d - m
  let θ₀ := gap1Theta0 d m r1 r0 e
  have hb4 : 4 ≤ b := by omega
  have hθ0_le1 : θ₀ ≤ 1 := gap1Theta0_le_one hm3 hr1e
  rw [rRate_factor (by omega)]
  refine mul_pos (Nat.cast_pos.mpr (by omega)) ?_
  have hbj_le : ((d - j : ℕ) : ℝ) ≤ ((b - 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  suffices hend : ((b - 2 : ℕ) : ℝ) * (1 - θ₀) < (d : ℝ) - 2 by
    have := mul_le_mul_of_nonneg_right hbj_le (sub_nonneg.mpr hθ0_le1); linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_pos : 0 < 3 * (b : ℝ) * ((b - 1 : ℕ) : ℝ) := by positivity
  suffices hscaled : 3 * (b : ℝ) * ((b - 1 : ℕ) : ℝ) * (((b - 2 : ℕ) : ℝ) * (1 - θ₀)) <
      3 * (b : ℝ) * ((b - 1 : ℕ) : ℝ) * ((d : ℝ) - 2) by nlinarith
  have h1_sub : (b : ℝ) * ((b - 1 : ℕ) : ℝ) * (1 - θ₀) =
      (b : ℝ) * ((d - 1 : ℕ) : ℝ) - ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ)) := by
    dsimp only [θ₀]; unfold gap1Theta0 thetaShiftRat
    rw [if_pos (by omega), gap1H0_eq hr1]
    have hdm1 : d - 1 - m = b - 1 := by omega
    have hd1 : ((d - 1 : ℕ) : ℝ) = (m : ℝ) + ((b - 1 : ℕ) : ℝ) := by
      have h : d - 1 = m + (b - 1) := by omega
      exact_mod_cast h
    rw [hdm1]
    change (b : ℝ) * ((b - 1 : ℕ) : ℝ) *
      (1 - (((r1 : ℝ) + ((min r0 e : ℕ) : ℝ)) / (b : ℝ) - (m : ℝ)) / ((b - 1 : ℕ) : ℝ)) = _
    field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]; rw [hd1]; ring
  have h3sum : (d : ℝ) + (b : ℝ) + 1 ≤ 3 * ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ)) := by
    have hnat : d + b + 1 ≤ 3 * (r1 + min r0 e) := by omega
    exact_mod_cast hnat
  have hlhs : 3 * (b : ℝ) * ((b - 1 : ℕ) : ℝ) * (((b - 2 : ℕ) : ℝ) * (1 - θ₀)) =
      ((b - 2 : ℕ) : ℝ) * (3 * (b : ℝ) * ((d - 1 : ℕ) : ℝ) - 3 * ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ))) := by
    linear_combination 3 * ((b - 2 : ℕ) : ℝ) * h1_sub
  rw [hlhs]
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hb2 : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have hb4r : (4 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb4
  have hdb : (b : ℝ) + 1 ≤ (d : ℝ) := by
    have hnat : b + 1 ≤ d := by omega
    exact_mod_cast hnat
  have hstep : ((b - 2 : ℕ) : ℝ) * (3 * (b : ℝ) * ((d - 1 : ℕ) : ℝ) - 3 * ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ))) ≤
      ((b - 2 : ℕ) : ℝ) * (3 * (b : ℝ) * ((d - 1 : ℕ) : ℝ) - ((d : ℝ) + (b : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  suffices hstrict : ((b - 2 : ℕ) : ℝ) * (3 * (b : ℝ) * ((d - 1 : ℕ) : ℝ) - ((d : ℝ) + (b : ℝ) + 1)) <
      3 * (b : ℝ) * ((b - 1 : ℕ) : ℝ) * ((d : ℝ) - 2) by linarith
  rw [hd1, hb1, hb2]
  have h1 : (4 * (b : ℝ) - 2) * ((b : ℝ) + 1) ≤ (4 * (b : ℝ) - 2) * (d : ℝ) :=
    mul_le_mul_of_nonneg_left hdb (by linarith)
  have h2 : 2 * (b : ℝ) ^ 2 + (b : ℝ) + 2 < (4 * (b : ℝ) - 2) * ((b : ℝ) + 1) := by nlinarith
  linarith [show 3 * (b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 2) -
    ((b : ℝ) - 2) * (3 * (b : ℝ) * ((d : ℝ) - 1) - ((d : ℝ) + (b : ℝ) + 1)) =
    (4 * (b : ℝ) - 2) * (d : ℝ) - (2 * (b : ℝ) ^ 2 + (b : ℝ) + 2) by ring]
theorem hVal_ratio_ub {d m2 : ℕ} {θ : ℝ} (hd2 : 2 ≤ d) (hθ1 : θ ≤ 1)
    (hr_pos : ∀ l, m2 ≤ l → l ≤ d - 2 → 0 < rRate d l θ) :
    ∀ j, m2 ≤ j → j ≤ d - 2 → ∀ t, 0 ≤ t →
      hVal d j θ t ≤ (qRate d j θ / rRate d j θ) * hVal d (j + 1) θ t := by
  intro j hmj hj2 t ht
  have hm2 : m2 ≤ d - 2 := le_trans hmj hj2
  have haux : ∀ n, n ≤ d - 2 - m2 → ∀ u, 0 ≤ u →
      let l := d - 2 - n
      0 ≤ (qRate d l θ / rRate d l θ) * hVal d (l + 1) θ u - hVal d l θ u := by
    intro n
    induction n with
    | zero =>
      intro _ u hu
      dsimp only; rw [Nat.sub_zero]
      have hrp := hr_pos (d - 2) hm2 le_rfl
      have hqr : 0 < qRate d (d - 2) θ - rRate d (d - 2) θ := by
        rw [qRate_sub_rRate (by omega)]
        exact mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
      have hM_gt1 : 1 ≤ qRate d (d - 2) θ / rRate d (d - 2) θ := (one_le_div hrp).mpr (by linarith)
      have hpred : ∀ s, hVal d (d - 2 + 1) θ s = 1 := fun s => by
        rw [show d - 2 + 1 = d - 1 by omega]; exact hVal_pred hd2 θ s
      have hd_const : ∀ s, HasDerivAt (fun x => (qRate d (d - 2) θ / rRate d (d - 2) θ) * hVal d (d - 2 + 1) θ x)
          ((qRate d (d - 2) θ / rRate d (d - 2) θ) * 0) s := fun s => by
        have hEq : hVal d (d - 2 + 1) θ = fun _ => 1 := funext hpred
        rw [hEq]; exact (hasDerivAt_const s (1 : ℝ)).const_mul _
      refine ode_nonneg_of_deriv
        (g := fun x => (qRate d (d - 2) θ / rRate d (d - 2) θ) * hVal d (d - 2 + 1) θ x - hVal d (d - 2) θ x)
        (lam := rRate d (d - 2) θ)
        (by simp [hVal_zero]; linarith)
        (fun s _ => (hd_const s).sub (hVal_hasDerivAt (by omega : d - 2 + 1 < d) θ s))
        (fun s _ => ?_) hu
      have hr_ne : rRate d (d - 2) θ ≠ 0 := ne_of_gt hrp
      have halg : (qRate d (d - 2) θ / rRate d (d - 2) θ * 0 -
            (-rRate d (d - 2) θ * hVal d (d - 2) θ s + qRate d (d - 2) θ * hVal d (d - 2 + 1) θ s)) +
          rRate d (d - 2) θ *
            (qRate d (d - 2) θ / rRate d (d - 2) θ * hVal d (d - 2 + 1) θ s - hVal d (d - 2) θ s) = 0 := by
        field_simp [hr_ne]; ring
      rw [halg]
    | succ n ih =>
      intro hn u hu
      dsimp only
      obtain ⟨l, hl⟩ : ∃ l, l = d - 2 - (n + 1) := ⟨_, rfl⟩
      have hml : m2 ≤ l := by omega
      have hl2 : l ≤ d - 2 := by omega
      have hl1_lt : l + 1 < d := by omega
      have hl2_lt : l + 2 < d := by omega
      have hsucc : d - 2 - n = l + 1 := by omega
      rw [← hl]
      have hih := ih (by omega); dsimp only at hih; rw [hsucc] at hih
      have hrp := hr_pos l hml hl2
      have hrp1 := hr_pos (l + 1) (by omega) (by omega)
      have hqr : 0 < qRate d l θ - rRate d l θ := by
        rw [qRate_sub_rRate (by omega)]
        exact mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
      have hM_ge1 : 1 ≤ qRate d l θ / rRate d l θ := (one_le_div hrp).mpr (by linarith)
      refine ode_nonneg_of_deriv
        (g := fun x => (qRate d l θ / rRate d l θ) * hVal d (l + 1) θ x - hVal d l θ x)
        (lam := rRate d l θ)
        (by simp [hVal_zero]; linarith)
        (fun s _ => ((hVal_hasDerivAt hl2_lt θ s).const_mul (qRate d l θ / rRate d l θ)).sub
          (hVal_hasDerivAt hl1_lt θ s))
        (fun s hs => ?_) hu
      have hr_ne : rRate d l θ ≠ 0 := ne_of_gt hrp
      have hr1_ne : rRate d (l + 1) θ ≠ 0 := ne_of_gt hrp1
      have halg : ((qRate d l θ / rRate d l θ) *
            (-rRate d (l + 1) θ * hVal d (l + 1) θ s + qRate d (l + 1) θ * hVal d (l + 1 + 1) θ s) -
          (-rRate d l θ * hVal d l θ s + qRate d l θ * hVal d (l + 1) θ s)) +
          rRate d l θ * ((qRate d l θ / rRate d l θ) * hVal d (l + 1) θ s - hVal d l θ s) =
          (qRate d l θ / rRate d l θ) * rRate d (l + 1) θ *
            ((qRate d (l + 1) θ / rRate d (l + 1) θ) * hVal d (l + 1 + 1) θ s - hVal d (l + 1) θ s) := by
        field_simp [hr_ne, hr1_ne]; ring
      rw [halg]
      exact mul_nonneg (mul_nonneg (le_trans zero_le_one hM_ge1) (le_of_lt hrp1)) (hih s hs)
  have h := haux (d - 2 - j) (by omega) t ht
  dsimp only at h
  rw [show d - 2 - (d - 2 - j) = j by omega] at h
  linarith
theorem rRate_case1_ineq {d m r1 r0 e j : ℕ}
    (hm3 : m + 3 ≤ d) (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hmj : m ≤ j) (hj4 : j + 4 ≤ d)
    (hcase1 : rRate d j (gap1ThetaW d m r1 r0 e) ≤ rRate d (j + 2) (gap1Theta0 d m r1 r0 e)) :
    qRate d (j + 2) (gap1Theta0 d m r1 r0 e) + rRate d j (gap1ThetaW d m r1 r0 e) -
      rRate d (j + 2) (gap1Theta0 d m r1 r0 e) ≤ qRate d j (gap1ThetaW d m r1 r0 e) := by
  let b : ℕ := d - m
  let bj : ℕ := d - j
  let θ₀ := gap1Theta0 d m r1 r0 e
  let θW := gap1ThetaW d m r1 r0 e
  let t0 : ℝ := 1 - θ₀
  let δ : ℝ := θW - θ₀
  have hbj4 : 4 ≤ bj := by omega
  have hbj_le : bj ≤ b := by omega
  have hθ0_le1 : θ₀ ≤ 1 := gap1Theta0_le_one hm3 hr1e
  have hθW_le1 : θW ≤ 1 := gap1ThetaW_le_one d m r1 r0 e
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr (gap1Theta0_le_thetaW hm3 hr1e)
  have hδ_le : δ ≤ ((d - 2 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ)) := by
    dsimp only [δ, θW]; unfold gap1ThetaW
    linarith [min_le_right 1 (θ₀ + ((d - 2 : ℕ) : ℝ) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ)))]
  suffices hgoal : ((bj - 1 : ℕ) : ℝ) * δ ≤ 2 * (1 + t0) by
    have hq1 := qRate_sub_rRate (d := d) (k := j) (by omega) θW
    have hq2 := qRate_sub_rRate (d := d) (k := j + 2) (by omega) θ₀
    have hsub : d - (j + 2) - 1 = bj - 3 := by omega
    have hsub1 : d - j - 1 = bj - 1 := by omega
    rw [hsub1] at hq1; rw [hsub] at hq2
    have hbj13 : ((bj - 1 : ℕ) : ℝ) = ((bj - 3 : ℕ) : ℝ) + 2 := by
      have h : bj - 1 = bj - 3 + 2 := by omega
      exact_mod_cast h
    have heq : (qRate d j θW - rRate d j θW) - (qRate d (j + 2) θ₀ - rRate d (j + 2) θ₀) =
        2 * (1 + t0) - ((bj - 1 : ℕ) : ℝ) * δ := by
      rw [hq1, hq2, hbj13]; dsimp only [t0, δ]; ring
    linarith
  have ht0_lb : ((d - 2 : ℕ) : ℝ) ≤ (2 * (bj : ℝ) - 3) * t0 := by
    rw [rRate_factor (by omega), rRate_factor (by omega)] at hcase1
    have h1 : d - j - 1 = bj - 1 := by omega
    have h2 : d - (j + 2) - 1 = bj - 3 := by omega
    have h3 : d - (j + 2) = bj - 2 := by omega
    rw [h1, h2, h3] at hcase1
    have hbj1 : ((bj - 1 : ℕ) : ℝ) = (bj : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hbj2 : ((bj - 2 : ℕ) : ℝ) = (bj : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have hbj3 : ((bj - 3 : ℕ) : ℝ) = (bj : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
    have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hbj1, hbj2, hbj3] at hcase1
    have hdiff : 2 * (2 * (bj : ℝ) - 3) * t0 - 2 * ((d : ℝ) - 2) =
        (((bj : ℝ) - 3) * (((d : ℝ) - 2) - ((bj : ℝ) - 2) * t0) -
          ((bj : ℝ) - 1) * (((d : ℝ) - 2) - (bj : ℝ) * (1 - θW))) +
        (bj : ℝ) * ((bj : ℝ) - 1) * δ := by
      dsimp only [t0, δ]; ring
    have hnn : 0 ≤ (bj : ℝ) * ((bj : ℝ) - 1) * δ := by
      have h4 : (4 : ℝ) ≤ (bj : ℝ) := Nat.cast_le.mpr hbj4
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hδ_nn
    rw [hd2]; linarith
  have hbj4r : (4 : ℝ) ≤ (bj : ℝ) := Nat.cast_le.mpr hbj4
  have hbj_le_r : (bj : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hbj_le
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : 0 < (2 * (bj : ℝ) - 3) * ((b : ℝ) * ((b - 1 : ℕ) : ℝ)) :=
    mul_pos (by linarith) (mul_pos hb_pos hb1_pos)
  suffices hmul : ((bj - 1 : ℕ) : ℝ) * δ * ((2 * (bj : ℝ) - 3) * ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) ≤
      2 * (1 + t0) * ((2 * (bj : ℝ) - 3) * ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) by nlinarith
  have hbj1 : ((bj - 1 : ℕ) : ℝ) = (bj : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hδ_mul : δ * ((b : ℝ) * ((b - 1 : ℕ) : ℝ)) ≤ ((d - 2 : ℕ) : ℝ) :=
    (le_div_iff₀ (mul_pos hb_pos hb1_pos)).mp hδ_le
  have hlhs_le : ((bj - 1 : ℕ) : ℝ) * δ * ((2 * (bj : ℝ) - 3) * ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) ≤
      ((bj - 1 : ℕ) : ℝ) * (2 * (bj : ℝ) - 3) * ((d - 2 : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hδ_mul (mul_nonneg (Nat.cast_nonneg (α := ℝ) (bj - 1)) (by linarith : 0 ≤ 2 * (bj : ℝ) - 3))
    linarith
  have hrhs_ge : 2 * ((d - 2 : ℕ) : ℝ) * ((b : ℝ) * ((b - 1 : ℕ) : ℝ)) ≤
      2 * (1 + t0) * ((2 * (bj : ℝ) - 3) * ((b : ℝ) * ((b - 1 : ℕ) : ℝ))) := by
    have h1 : ((d - 2 : ℕ) : ℝ) ≤ (1 + t0) * (2 * (bj : ℝ) - 3) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (le_of_lt hb_pos) (le_of_lt hb1_pos))
    linarith
  have hcmp : ((bj - 1 : ℕ) : ℝ) * (2 * (bj : ℝ) - 3) ≤ 2 * ((b : ℝ) * ((b - 1 : ℕ) : ℝ)) := by
    rw [hbj1, hb1]; nlinarith
  have hmul_d : ((bj - 1 : ℕ) : ℝ) * (2 * (bj : ℝ) - 3) * ((d - 2 : ℕ) : ℝ) ≤
      2 * ((b : ℝ) * ((b - 1 : ℕ) : ℝ)) * ((d - 2 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right hcmp (Nat.cast_nonneg _)
  linarith
private lemma bernoulli_sub_le_pow {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]; push_cast
    have h1 := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - x)
    have h2 : 0 ≤ (n : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg x)
    nlinarith
theorem hVal_thetaW_ge_alpha_hVal {d m r1 r0 e : ℕ}
    (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d) (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (hA3_case2 : ∀ j, m ≤ j → j + 4 ≤ d →
      rRate d (j + 2) (gap1Theta0 d m r1 r0 e) < rRate d j (gap1ThetaW d m r1 r0 e) →
      1 - 3 / ((d - m : ℕ) : ℝ) ^ 2 ≤
        (qRate d j (gap1ThetaW d m r1 r0 e) / rRate d j (gap1ThetaW d m r1 r0 e)) /
        (qRate d (j + 2) (gap1Theta0 d m r1 r0 e) / rRate d (j + 2) (gap1Theta0 d m r1 r0 e))) :
    ∀ k, m ≤ k → k ≤ d - 3 → ∀ t, 0 ≤ t →
      gap1AlphaLB d m k * hVal d (k + 2) (gap1Theta0 d m r1 r0 e) t ≤
        hVal d k (gap1ThetaW d m r1 r0 e) t := by
  let b : ℕ := d - m
  let θ₀ := gap1Theta0 d m r1 r0 e
  let θW := gap1ThetaW d m r1 r0 e
  let ρ : ℝ := 1 - 3 / (b : ℝ) ^ 2
  have hb3 : 3 ≤ b := by omega
  have hθ0_le1 : θ₀ ≤ 1 := gap1Theta0_le_one hm3 hr1e
  have hθW_le1 : θW ≤ 1 := gap1ThetaW_le_one d m r1 r0 e
  have hbase0 : 0 ≤ xVal d m θ₀ := gap1Theta0_base_nonneg hm3
  have hbaseW : 0 ≤ xVal d m θW := le_trans zero_le_one (gap1ThetaW_base_ge_one hm1 hm3 hr1 hr0 he hr1e)
  have hρ_nn : 0 ≤ ρ := by
    dsimp only [ρ]
    have hb3r : (3 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb3
    have hsq : (9 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
    have : 3 / (b : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hρ_le1 : ρ ≤ 1 := by
    dsimp only [ρ]
    have hnn : (0 : ℝ) ≤ 3 / (b : ℝ) ^ 2 := by positivity
    linarith
  have hmono0 := hVal_mono_k (by omega : 2 ≤ d) hθ0_le1 hbase0
  have hmonoW := hVal_mono_k (by omega : 2 ≤ d) hθW_le1 hbaseW
  have hr_pos0 : ∀ l, m + 2 ≤ l → l ≤ d - 2 → 0 < rRate d l θ₀ :=
    fun l hl1 hl2 => rRate_pos_theta0 hm1 hm3 hr1 hr0 he hr1e hgt hl1 hl2
  have haux : ∀ n, n ≤ d - 3 - m → ∀ t, 0 ≤ t →
      let k := d - 3 - n
      ρ ^ n * hVal d (k + 2) θ₀ t ≤ hVal d k θW t := by
    intro n
    induction n with
    | zero =>
      intro _ t ht
      dsimp only; rw [Nat.sub_zero, pow_zero, one_mul, show d - 3 + 2 = d - 1 by omega, hVal_pred (by omega)]
      exact hmonoW.1 (d - 3) (by omega) (by omega) t ht
    | succ n ih =>
      intro hn t ht
      dsimp only
      obtain ⟨j, hj⟩ : ∃ j, j = d - 3 - (n + 1) := ⟨_, rfl⟩
      have hmj : m ≤ j := by omega
      have hj4 : j + 4 ≤ d := by omega
      have hsucc : d - 3 - n = j + 1 := by omega
      rw [← hj]
      have hih := ih (by omega); dsimp only at hih; rw [hsucc] at hih
      suffices hD : 0 ≤ hVal d j θW t - ρ ^ (n + 1) * hVal d (j + 2) θ₀ t by linarith
      have hpow_le1 : ρ ^ (n + 1) ≤ 1 := pow_le_one₀ hρ_nn hρ_le1
      have hpow_nn : 0 ≤ ρ ^ n := pow_nonneg hρ_nn n
      refine ode_nonneg_of_deriv
        (g := fun u => hVal d j θW u - ρ ^ (n + 1) * hVal d (j + 2) θ₀ u)
        (lam := rRate d j θW)
        (by simp [hVal_zero]; linarith)
        (fun u _ => (hVal_hasDerivAt (by omega : j + 1 < d) θW u).sub
          ((hVal_hasDerivAt (by omega : j + 2 + 1 < d) θ₀ u).const_mul (ρ ^ (n + 1))))
        (fun u hu => ?_) ht
      have halg : ((-rRate d j θW * hVal d j θW u + qRate d j θW * hVal d (j + 1) θW u) -
            ρ ^ (n + 1) * (-rRate d (j + 2) θ₀ * hVal d (j + 2) θ₀ u +
              qRate d (j + 2) θ₀ * hVal d (j + 2 + 1) θ₀ u)) +
          rRate d j θW * (hVal d j θW u - ρ ^ (n + 1) * hVal d (j + 2) θ₀ u) =
          qRate d j θW * hVal d (j + 1) θW u +
            ρ ^ (n + 1) * (rRate d (j + 2) θ₀ - rRate d j θW) * hVal d (j + 2) θ₀ u -
            ρ ^ (n + 1) * qRate d (j + 2) θ₀ * hVal d (j + 3) θ₀ u := by ring
      rw [halg]
      have hqW_nn : 0 ≤ qRate d j θW := by
        unfold qRate; exact mul_nonneg (Nat.cast_nonneg _) (le_trans hbaseW (xVal_mono_k hmj hθW_le1))
      have hW_step : qRate d j θW * (ρ ^ n * hVal d (j + 3) θ₀ u) ≤ qRate d j θW * hVal d (j + 1) θW u := by
        have h := hih u hu; rw [show j + 1 + 2 = j + 3 by omega] at h
        exact mul_le_mul_of_nonneg_left h hqW_nn
      have hh3_nn : 0 ≤ hVal d (j + 3) θ₀ u := le_trans zero_le_one (hmono0.1 (j + 3) (by omega) (by omega) u hu)
      by_cases hcase1 : rRate d j θW ≤ rRate d (j + 2) θ₀
      ·
        have hstep1 := rRate_case1_ineq hm3 hr1e hmj hj4 hcase1
        have hmono23 : hVal d (j + 3) θ₀ u ≤ hVal d (j + 2) θ₀ u := hmono0.2 (j + 2) (by omega) (by omega) u hu
        have hmid : ρ ^ (n + 1) * (rRate d (j + 2) θ₀ - rRate d j θW) * hVal d (j + 3) θ₀ u ≤
            ρ ^ (n + 1) * (rRate d (j + 2) θ₀ - rRate d j θW) * hVal d (j + 2) θ₀ u :=
          mul_le_mul_of_nonneg_left hmono23 (mul_nonneg (pow_nonneg hρ_nn (n + 1)) (sub_nonneg.mpr hcase1))
        have hpow_le : ρ ^ (n + 1) ≤ ρ ^ n := by rw [pow_succ]; nlinarith
        have hq_ge : ρ ^ (n + 1) * qRate d j θW * hVal d (j + 3) θ₀ u ≤
            qRate d j θW * (ρ ^ n * hVal d (j + 3) θ₀ u) := by
          have := mul_le_mul_of_nonneg_right hpow_le (mul_nonneg hqW_nn hh3_nn); linarith
        have hcomb : 0 ≤ ρ ^ (n + 1) * (qRate d j θW + (rRate d (j + 2) θ₀ - rRate d j θW) - qRate d (j + 2) θ₀) *
            hVal d (j + 3) θ₀ u :=
          mul_nonneg (mul_nonneg (pow_nonneg hρ_nn (n + 1)) (by linarith)) hh3_nn
        linarith
      ·
        have hlt : rRate d (j + 2) θ₀ < rRate d j θW := lt_of_not_ge hcase1
        have hr2_pos : 0 < rRate d (j + 2) θ₀ := hr_pos0 (j + 2) (by omega) (by omega)
        have hrW_pos : 0 < rRate d j θW := lt_trans hr2_pos hlt
        have hq2_pos : 0 < qRate d (j + 2) θ₀ := by
          have := qRate_sub_rRate (d := d) (k := j + 2) (by omega) θ₀
          have hpos : 0 < ((d - (j + 2) - 1 : ℕ) : ℝ) * (2 - θ₀) :=
            mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
          linarith
        have hM2_pos : 0 < qRate d (j + 2) θ₀ / rRate d (j + 2) θ₀ := div_pos hq2_pos hr2_pos
        have hub := hVal_ratio_ub (by omega : 2 ≤ d) hθ0_le1 hr_pos0 (j + 2) (by omega) (by omega) u hu
        rw [show j + 2 + 1 = j + 3 by omega] at hub
        have hmid : ρ ^ (n + 1) * (rRate d j θW - rRate d (j + 2) θ₀) * hVal d (j + 2) θ₀ u ≤
            ρ ^ (n + 1) * (rRate d j θW - rRate d (j + 2) θ₀) *
              ((qRate d (j + 2) θ₀ / rRate d (j + 2) θ₀) * hVal d (j + 3) θ₀ u) :=
          mul_le_mul_of_nonneg_left hub (mul_nonneg (pow_nonneg hρ_nn (n + 1)) (by linarith))
        have hA3 := hA3_case2 j hmj hj4 hlt
        have hfac_ineq : ρ * rRate d j θW * (qRate d (j + 2) θ₀ / rRate d (j + 2) θ₀) ≤ qRate d j θW := by
          have h1 := (le_div_iff₀ hM2_pos).mp hA3
          have h2 := (le_div_iff₀ hrW_pos).mp h1
          linarith
        have hcancel : (rRate d j θW - rRate d (j + 2) θ₀) * (qRate d (j + 2) θ₀ / rRate d (j + 2) θ₀) +
            qRate d (j + 2) θ₀ = rRate d j θW * (qRate d (j + 2) θ₀ / rRate d (j + 2) θ₀) := by
          field_simp [ne_of_gt hr2_pos]; ring
        have hnet : 0 ≤ ρ ^ n * (qRate d j θW - ρ * rRate d j θW * (qRate d (j + 2) θ₀ / rRate d (j + 2) θ₀)) *
            hVal d (j + 3) θ₀ u :=
          mul_nonneg (mul_nonneg hpow_nn (by linarith)) hh3_nn
        have hpow_rw : ρ ^ (n + 1) = ρ ^ n * ρ := pow_succ ρ n
        have halg2 : qRate d j θW * (ρ ^ n * hVal d (j + 3) θ₀ u) -
            ρ ^ (n + 1) * (rRate d j θW - rRate d (j + 2) θ₀) *
              ((qRate d (j + 2) θ₀ / rRate d (j + 2) θ₀) * hVal d (j + 3) θ₀ u) -
            ρ ^ (n + 1) * qRate d (j + 2) θ₀ * hVal d (j + 3) θ₀ u =
            ρ ^ n * (qRate d j θW - ρ * rRate d j θW * (qRate d (j + 2) θ₀ / rRate d (j + 2) θ₀)) *
              hVal d (j + 3) θ₀ u := by
          rw [hpow_rw]
          linear_combination -(ρ ^ n * ρ * hVal d (j + 3) θ₀ u) * hcancel
        linarith
  intro k hmk hk3 t ht
  have h := haux (d - 3 - k) (by omega) t ht
  dsimp only at h
  rw [show d - 3 - (d - 3 - k) = k by omega] at h
  have hbern : gap1AlphaLB d m k ≤ ρ ^ (d - 3 - k) := by
    have hsub : d - k - 3 = d - 3 - k := by omega
    unfold gap1AlphaLB; rw [hsub]
    have h1 := bernoulli_sub_le_pow (x := 3 / (b : ℝ) ^ 2) (by positivity)
      (by
        have hb3r : (3 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb3
        exact (div_le_one (by positivity)).mpr (by nlinarith))
      (d - 3 - k)
    dsimp only [ρ]; linarith [show ((d - 3 - k : ℕ) : ℝ) * (3 / (b : ℝ) ^ 2) =
      3 * ((d - 3 - k : ℕ) : ℝ) / (b : ℝ) ^ 2 by ring]
  have hh2_nn : 0 ≤ hVal d (k + 2) θ₀ t := le_trans zero_le_one (hmono0.1 (k + 2) (by omega) (by omega) t ht)
  exact le_trans (mul_le_mul_of_nonneg_right hbern hh2_nn) h
private lemma sum_Ico_sub_eq {d m : ℕ} (hm3 : m + 3 ≤ d) :
    2 * (∑ j ∈ Finset.Ico (m + 1) (d - 1), ((d - 1 - j : ℕ) : ℝ)) =
      ((d - m - 1 : ℕ) : ℝ) * ((d - m - 2 : ℕ) : ℝ) := by
  have hnat : 2 * (∑ j ∈ Finset.Ico (m + 1) (d - 1), (d - 1 - j)) = (d - m - 1) * (d - m - 2) := by
    have hbij : ∑ j ∈ Finset.Ico (m + 1) (d - 1), (d - 1 - j) =
        ∑ i ∈ Finset.range (d - m - 2), (i + 1) := by
      refine Finset.sum_bij (fun j _ => d - 2 - j)
        (fun j hj => by simp only [Finset.mem_range]; have := Finset.mem_Ico.mp hj; omega)
        (fun j₁ h₁ j₂ h₂ h => by have := Finset.mem_Ico.mp h₁; have := Finset.mem_Ico.mp h₂; omega)
        (fun i hi => ⟨d - 2 - i, Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hi; omega, by have := Finset.mem_range.mp hi; omega⟩, by have := Finset.mem_range.mp hi; omega⟩)
        (fun j hj => by have := Finset.mem_Ico.mp hj; omega)
    rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, mul_add]
    have htri := Finset.sum_range_id_mul_two (d - m - 2)
    have hmul : (d - m - 2) * (d - m - 2 - 1) + 2 * (d - m - 2) = (d - m - 1) * (d - m - 2) := by
      have h1 : d - m - 1 = (d - m - 2 - 1) + 2 := by omega
      rw [h1]; ring
    linarith
  exact_mod_cast hnat
lemma gap1Gam_le_tr_div_u0_sub_one {d m r1 r0 e : ℕ}
    (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d) (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e) :
    gap1Gam d m r1 r0 e ≤
      ((r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (xVal d (m + 1) (gap1Theta0 d m r1 r0 e) - 1) := by
  let θ₀ := gap1Theta0 d m r1 r0 e
  have hθ0_le1 : θ₀ ≤ 1 := gap1Theta0_le_one hm3 hr1e
  have hu0 : 1 < xVal d (m + 1) θ₀ := by linarith [gap1_u0_gt_five_thirds hm1 hm3 hr1 hr0 he hgt]
  have hB_le : BStar d (m + 1) θ₀ ≤
      (((d - m - 1 : ℕ) : ℝ) * ((d - m - 2 : ℕ) : ℝ) / 2) / (xVal d (m + 1) θ₀ * (xVal d (m + 1) θ₀ - 1)) := by
    unfold BStar
    have hpt : ∀ j ∈ Finset.Ico (m + 1) (d - 1),
        ((d - 1 - j : ℕ) : ℝ) / (xVal d j θ₀ * (xVal d j θ₀ - 1)) ≤
        ((d - 1 - j : ℕ) : ℝ) / (xVal d (m + 1) θ₀ * (xVal d (m + 1) θ₀ - 1)) := by
      intro j hj
      have hj1 : m + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hxj : xVal d (m + 1) θ₀ ≤ xVal d j θ₀ := xVal_mono_k hj1 hθ0_le1
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by linarith) (by linarith))
        (mul_le_mul hxj (by linarith) (by linarith) (by linarith))
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.sum_div] at hsum
    have htri := sum_Ico_sub_eq hm3
    have htri' : ∑ j ∈ Finset.Ico (m + 1) (d - 1), ((d - 1 - j : ℕ) : ℝ) =
        ((d - m - 1 : ℕ) : ℝ) * ((d - m - 2 : ℕ) : ℝ) / 2 := by linarith
    rwa [htri'] at hsum
  unfold gap1Gam gap1AlphaM
  have hcoef : 0 ≤ ((r1 : ℝ) / ((d - m : ℕ) : ℝ)) * (2 / (((d - m - 1 : ℕ) : ℝ) * ((d - m - 2 : ℕ) : ℝ))) *
      xVal d (m + 1) θ₀ := by
    have hb_pos : (0 : ℝ) < ((d - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb1_pos : (0 : ℝ) < ((d - m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb2_pos : (0 : ℝ) < ((d - m - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  refine le_trans (mul_le_mul_of_nonneg_left hB_le hcoef) (le_of_eq ?_)
  dsimp only [θ₀] at hu0 ⊢
  have hb1_ne : ((d - m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb2_ne : ((d - m - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu0_ne : xVal d (m + 1) (gap1Theta0 d m r1 r0 e) ≠ 0 := by linarith
  have hu1_ne : xVal d (m + 1) (gap1Theta0 d m r1 r0 e) - 1 ≠ 0 := by linarith
  field_simp [hb1_ne, hb2_ne, hu0_ne, hu1_ne]
theorem gap1Gam_le_ub_of_static {d m r1 r0 e : ℕ}
    (hd8 : 8 ≤ d) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (hA1_small_u0 : 4 ≤ d - m → xVal d (m + 1) (gap1Theta0 d m r1 r0 e) < (d : ℝ) / 4 + 1 →
      gap1Gam d m r1 r0 e ≤ 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ)) :
    gap1Gam d m r1 r0 e ≤ 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have htr_le1 : (r1 : ℝ) / ((d - m : ℕ) : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr hr1)
  have htr_nn : 0 ≤ (r1 : ℝ) / ((d - m : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have htr_ub := gap1Gam_le_tr_div_u0_sub_one hm1 hm3 hr1 hr0 he hr1e hgt
  by_cases hb3 : d - m = 3
  ·
    have hu_lb : (10 * (d : ℝ) - 23) / 18 ≤ xVal d (m + 1) (gap1Theta0 d m r1 r0 e) - 1 := by
      have hf := gap1_x1_formula (r0 := r0) (e := e) hm3 hr1
      rw [hb3] at hf; norm_num at hf
      have h3sum : (d : ℝ) + 4 ≤ 3 * ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ)) := by
        have hnat : d + 4 ≤ 3 * (r1 + min r0 e) := by omega
        exact_mod_cast hnat
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [Nat.cast_min] at h3sum
      rw [hd1] at hf; linarith
    have hden_pos : 0 < (10 * (d : ℝ) - 23) / 18 := by
      have : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8; linarith
    refine le_trans htr_ub (le_trans (div_le_div_of_nonneg_left htr_nn hden_pos hu_lb) ?_)
    rw [div_le_div_iff₀ hden_pos hd_pos]
    have hd8r : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8
    nlinarith
  · by_cases hu_ge : (d : ℝ) / 4 + 1 ≤ xVal d (m + 1) (gap1Theta0 d m r1 r0 e)
    ·
      have hsub_ge : (d : ℝ) / 4 ≤ xVal d (m + 1) (gap1Theta0 d m r1 r0 e) - 1 := by linarith
      refine le_trans htr_ub (le_trans (div_le_div_of_nonneg_left htr_nn (by positivity) hsub_ge) ?_)
      have h1 : ((r1 : ℝ) / ((d - m : ℕ) : ℝ)) / ((d : ℝ) / 4) = 4 * ((r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ) := by
        field_simp [ne_of_gt hd_pos]
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hd_pos)
    · exact hA1_small_u0 (by omega) (lt_of_not_ge hu_ge)
lemma gap1Gam_le_half {d m r1 r0 e : ℕ} (hd8 : 8 ≤ d) (hr1 : r1 ≤ d - m) (hm3 : m + 3 ≤ d)
    (hub : gap1Gam d m r1 r0 e ≤ 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ)) :
    gap1Gam d m r1 r0 e ≤ 1 / 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd8r : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8
  have htr_le1 : (r1 : ℝ) / ((d - m : ℕ) : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr hr1)
  have h1 : 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ) ≤ 4 / (d : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hd_pos)
  have h2 : 4 / (d : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hd_pos (by norm_num)]; linarith
  linarith
theorem gap1M_pos_of_static {d m r1 r0 e k : ℕ}
    (hd8 : 8 ≤ d) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d) (hr1 : r1 ≤ d - m) (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hmk : m ≤ k) (hk3 : k ≤ d - 3)
    (hgam_half : gap1Gam d m r1 r0 e ≤ 1 / 2)
    (hA2_largeS : muRate d (k + 1) (gap1Theta0 d m r1 r0 e) < muRate d (k + 2) (gap1Theta0 d m r1 r0 e) →
      0 < gap1M d m r1 r0 e k) :
    0 < gap1M d m r1 r0 e k := by
  by_cases hlt : muRate d (k + 1) (gap1Theta0 d m r1 r0 e) < muRate d (k + 2) (gap1Theta0 d m r1 r0 e)
  · exact hA2_largeS hlt
  have hge : muRate d (k + 2) (gap1Theta0 d m r1 r0 e) ≤ muRate d (k + 1) (gap1Theta0 d m r1 r0 e) :=
    le_of_not_gt hlt
  let θ₀ := gap1Theta0 d m r1 r0 e
  let b : ℕ := d - m
  let s : ℝ := gap1S d m (k + 1)
  let h : ℝ := 1 / ((b - 1 : ℕ) : ℝ)
  have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsk : gap1S d m k = s + h := by
    dsimp only [s, h]; unfold gap1S
    rw [← add_div]
    congr 1
    have hnat : d - k - 1 = d - (k + 1) - 1 + 1 := by omega
    exact_mod_cast hnat
  have hs_mem := gap1S_mem hm3 (by omega : m ≤ k + 1) (by omega : k + 1 ≤ d - 2)
  have hs_pos : 0 < s := by
    dsimp only [s]; unfold gap1S; exact div_pos (Nat.cast_pos.mpr (by omega)) hb1_pos
  have hh_pos : 0 < h := div_pos zero_lt_one hb1_pos
  have hsh_le1 : s + h ≤ 1 := by rw [← hsk]; exact (gap1S_mem hm3 hmk (by omega)).2
  have hmu1_pos : 0 < muRate d (k + 1) θ₀ := by
    unfold muRate
    have hbase0 := gap1Theta0_base_nonneg (r1 := r1) (r0 := r0) (e := e) hm3
    have hθ0_le1 := gap1Theta0_le_one (r0 := r0) hm3 hr1e
    have hx1 : 0 < xVal d (k + 1) θ₀ := by
      have hm_le := xVal_mono_k (d := d) (m0 := m) (k := k) hmk hθ0_le1
      have hstep : xVal d (k + 1) θ₀ - xVal d k θ₀ = 1 - θ₀ := by unfold xVal; push_cast; ring
      by_cases hθeq : θ₀ = 1
      · unfold xVal; rw [hθeq]; have : (1 : ℝ) ≤ (d : ℝ) - 1 := by have : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8; linarith
        linarith
      · have : θ₀ < 1 := lt_of_le_of_ne hθ0_le1 hθeq
        linarith
    exact mul_pos (Nat.cast_pos.mpr (by omega)) hx1
  have hf_lt : gap1F (s + h) < gap1F s := by
    unfold gap1F
    have hdiff : (s + h) ^ 3 - s ^ 3 = h * (3 * s ^ 2 + 3 * s * h + h ^ 2) := by ring
    have hpos : 0 < h * (3 * s ^ 2 + 3 * s * h + h ^ 2) := by positivity
    linarith
  have hf_sh_nn : 0 ≤ gap1F (s + h) := (gap1F_nonneg_le_one (by linarith [hs_mem.1]) hsh_le1).1
  have hA_pos : 0 < muRate d (k + 1) θ₀ * gap1F s - muRate d (k + 2) θ₀ * gap1F (s + h) := by
    have h1 : muRate d (k + 2) θ₀ * gap1F (s + h) ≤ muRate d (k + 1) θ₀ * gap1F (s + h) :=
      mul_le_mul_of_nonneg_right hge hf_sh_nn
    have h2 : muRate d (k + 1) θ₀ * gap1F (s + h) < muRate d (k + 1) θ₀ * gap1F s :=
      mul_lt_mul_of_pos_left hf_lt hmu1_pos
    linarith
  have hdecomp : gap1M d m r1 r0 e k =
      (9 / 10 - gap1Gam d m r1 r0 e) * (muRate d (k + 1) θ₀ * gap1F s - muRate d (k + 2) θ₀ * gap1F (s + h)) +
      gap1Gam d m r1 r0 e * (muRate d (k + 1) θ₀ - muRate d (k + 2) θ₀) := by
    unfold gap1M gap1C; dsimp only [θ₀]; rw [hsk]; ring
  rw [hdecomp]
  have hgam_nn : 0 ≤ gap1Gam d m r1 r0 e := by
    unfold gap1Gam gap1AlphaM
    have hθ0_le1 := gap1Theta0_le_one (r0 := r0) hm3 hr1e
    have hx1_gt1 : 1 < xVal d (m + 1) θ₀ := by
      have hf := gap1_x1_formula (r0 := r0) (e := e) hm3 hr1
      have hprod_pos : 0 < ((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
      suffices h1 : ((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ) <
          ((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ) * xVal d (m + 1) θ₀ by nlinarith
      rw [hf]
      have hd1 : ((d - m - 1 : ℕ) : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
      have hmul := mul_lt_mul_of_pos_left hd1 (Nat.cast_pos (α := ℝ).mpr (by omega : 0 < d - m))
      have hnn : 0 ≤ ((d - m - 2 : ℕ) : ℝ) * ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ)) := by positivity
      linarith
    have hB := BStar_nonneg (k := m + 1) (m0 := m + 1) le_rfl hθ0_le1 hx1_gt1
    positivity
  have h1 : 0 < (9 / 10 - gap1Gam d m r1 r0 e) *
      (muRate d (k + 1) θ₀ * gap1F s - muRate d (k + 2) θ₀ * gap1F (s + h)) :=
    mul_pos (by linarith) hA_pos
  have h2 : 0 ≤ gap1Gam d m r1 r0 e * (muRate d (k + 1) θ₀ - muRate d (k + 2) θ₀) :=
    mul_nonneg hgam_nn (sub_nonneg.mpr hge)
  linarith
theorem gap1C_le_alphaLB {d m r1 r0 e k : ℕ}
    (hm3 : m + 3 ≤ d) (hmk : m ≤ k) (hk3 : k ≤ d - 3)
    (hgam_half : gap1Gam d m r1 r0 e ≤ 1 / 2) :
    gap1C d m r1 r0 e k ≤ gap1AlphaLB d m k := by
  let b : ℕ := d - m
  let s : ℝ := gap1S d m k
  have hs_mem := gap1S_mem hm3 hmk (by omega)
  have hf_mem := gap1F_nonneg_le_one hs_mem.1 hs_mem.2
  have hc_le : gap1C d m r1 r0 e k ≤ 1 / 2 + (4 / 10 : ℝ) * gap1F s := by
    unfold gap1C; dsimp only [s]; nlinarith
  refine le_trans hc_le ?_
  unfold gap1AlphaLB gap1F
  suffices hgoal : 3 * ((d - k - 3 : ℕ) : ℝ) / (b : ℝ) ^ 2 ≤
      1 / 10 + (3 / 25 : ℝ) * s + (7 / 25 : ℝ) * s ^ 3 by linarith
  by_cases hb30 : 30 ≤ b
  · have hbk_lt : ((d - k - 3 : ℕ) : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (by omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : 3 * ((d - k - 3 : ℕ) : ℝ) / (b : ℝ) ^ 2 ≤ 3 / (b : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hb_pos 2) hb_pos]; nlinarith
    have h2 : 3 / (b : ℝ) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ hb_pos (by norm_num)]
      have : (30 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb30; linarith
    have hs3_nn : 0 ≤ s ^ 3 := pow_nonneg hs_mem.1 3
    linarith [hs_mem.1]
  · by_cases hb6 : 6 ≤ b
    ·
      have hrel : ((d - k - 3 : ℕ) : ℝ) = ((b - 1 : ℕ) : ℝ) * s - 2 := by
        dsimp only [s, b]; unfold gap1S
        have hb1_ne : ((d - m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hnat : d - k - 3 + 2 = d - k - 1 := by omega
        have hcast : ((d - k - 3 : ℕ) : ℝ) + 2 = ((d - k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        field_simp [hb1_ne]; linarith
      rw [hrel]
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ (pow_pos hb_pos 2)]
      have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hb6r : (6 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb6
      rw [hb1]
      have hs3_lb : (3 / 4 : ℝ) * s - 1 / 4 ≤ s ^ 3 := by
        have h1 : 0 ≤ (2 * s - 1) ^ 2 * (s + 1) := mul_nonneg (sq_nonneg _) (by linarith [hs_mem.1])
        linarith [show 4 * s ^ 3 - 3 * s + 1 = (2 * s - 1) ^ 2 * (s + 1) by ring]
      have hlin : (1 / 10 + (3 / 25 : ℝ) * s + (7 / 25 : ℝ) * ((3 / 4 : ℝ) * s - 1 / 4)) * (b : ℝ) ^ 2 ≤
          (1 / 10 + (3 / 25 : ℝ) * s + (7 / 25 : ℝ) * s ^ 3) * (b : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have h0 : 0 ≤ (3 / 100 : ℝ) * (b : ℝ) ^ 2 + 6 := by positivity
      have h1 : 0 ≤ (36 / 100 : ℝ) * (b : ℝ) ^ 2 - 3 * (b : ℝ) + 9 := by
        have hsq := sq_nonneg (6 * (b : ℝ) - 25)
        linarith [show 100 * ((36 / 100 : ℝ) * (b : ℝ) ^ 2 - 3 * (b : ℝ) + 9) =
          (6 * (b : ℝ) - 25) ^ 2 + 275 by ring]
      have hcomb := add_nonneg (mul_nonneg (by linarith [hs_mem.2] : 0 ≤ 1 - s) h0) (mul_nonneg hs_mem.1 h1)
      have heq : (1 / 10 + (3 / 25 : ℝ) * s + (7 / 25 : ℝ) * ((3 / 4 : ℝ) * s - 1 / 4)) * (b : ℝ) ^ 2 -
          3 * (((b : ℝ) - 1) * s - 2) =
          (1 - s) * ((3 / 100 : ℝ) * (b : ℝ) ^ 2 + 6) +
          s * ((36 / 100 : ℝ) * (b : ℝ) ^ 2 - 3 * (b : ℝ) + 9) := by ring
      linarith
    ·
      have hb_cases : b = 3 ∨ b = 4 ∨ b = 5 := by omega
      rcases hb_cases with hb3 | hb4 | hb5
      · have h0 : d - k - 3 = 0 := by omega
        rw [h0]; simp only [Nat.cast_zero, mul_zero, zero_div]
        have := pow_nonneg hs_mem.1 3; linarith [hs_mem.1]
      · have hbk : d - k - 3 = 0 ∨ d - k - 3 = 1 := by omega
        rcases hbk with h0 | h1
        · rw [h0]; simp only [Nat.cast_zero, mul_zero, zero_div]
          have := pow_nonneg hs_mem.1 3; linarith [hs_mem.1]
        · have hs1 : s = 1 := by
            dsimp only [s]; unfold gap1S
            have ha : d - k - 1 = 3 := by omega
            have hb' : d - m - 1 = 3 := by omega
            rw [ha, hb']; norm_num
          rw [h1, hb4, hs1]; norm_num
      · have hbk : d - k - 3 = 0 ∨ d - k - 3 = 1 ∨ d - k - 3 = 2 := by omega
        rcases hbk with h0 | h1 | h2
        · rw [h0]; simp only [Nat.cast_zero, mul_zero, zero_div]
          have := pow_nonneg hs_mem.1 3; linarith [hs_mem.1]
        · have hs34 : s = 3 / 4 := by
            dsimp only [s]; unfold gap1S
            have ha : d - k - 1 = 3 := by omega
            have hb' : d - m - 1 = 4 := by omega
            rw [ha, hb']; norm_num
          rw [h1, hb5, hs34]; norm_num
        · have hs1 : s = 1 := by
            dsimp only [s]; unfold gap1S
            have ha : d - k - 1 = 4 := by omega
            have hb' : d - m - 1 = 4 := by omega
            rw [ha, hb']; norm_num
          rw [h2, hb5, hs1]; norm_num
theorem gap1TrueAlg_nonneg_of_static {d m r1 r0 e k : ℕ}
    (hm3 : m + 3 ≤ d) (hmk : m ≤ k) (hk3 : k ≤ d - 3)
    (hgam_half : gap1Gam d m r1 r0 e ≤ 1 / 2)
    (hM_pos : 0 < gap1M d m r1 r0 e k)
    (hxkW_pos : 0 < xVal d k (gap1ThetaW d m r1 r0 e))
    (hxk2_pos : 0 < xVal d (k + 2) (gap1Theta0 d m r1 r0 e))
    (heta_pos : 0 < gap1Eta d m r1 r0 e k)
    (hA4_hard :
      ¬ (gap1Eta d m r1 r0 e k ≤ xVal d k (gap1ThetaW d m r1 r0 e) ∧
          ((gap1Eta d m r1 r0 e k / xVal d k (gap1ThetaW d m r1 r0 e)) * gap1AlphaLB d m k ≤
            gap1M d m r1 r0 e k / xVal d (k + 2) (gap1Theta0 d m r1 r0 e) ∨
           gap1C d m r1 r0 e k ≤ 1 - gap1Eta d m r1 r0 e k / xVal d k (gap1ThetaW d m r1 r0 e))) →
      0 ≤ gap1TrueAlg d m r1 r0 e k) :
    0 ≤ gap1TrueAlg d m r1 r0 e k := by
  by_cases heasy : gap1Eta d m r1 r0 e k ≤ xVal d k (gap1ThetaW d m r1 r0 e) ∧
      ((gap1Eta d m r1 r0 e k / xVal d k (gap1ThetaW d m r1 r0 e)) * gap1AlphaLB d m k ≤
        gap1M d m r1 r0 e k / xVal d (k + 2) (gap1Theta0 d m r1 r0 e) ∨
       gap1C d m r1 r0 e k ≤ 1 - gap1Eta d m r1 r0 e k / xVal d k (gap1ThetaW d m r1 r0 e))
  · obtain ⟨hp_le, hbr1 | hbr2⟩ := heasy
    ·
      unfold gap1TrueAlg gap1Zub gap1Lam
      rw [if_pos hp_le, mul_one, min_eq_left hbr1]
      have hp_pos : 0 < gap1Eta d m r1 r0 e k / xVal d k (gap1ThetaW d m r1 r0 e) := div_pos heta_pos hxkW_pos
      have hp_le1 : gap1Eta d m r1 r0 e k / xVal d k (gap1ThetaW d m r1 r0 e) ≤ 1 :=
        (div_le_one hxkW_pos).mpr hp_le
      have hα_le1 : gap1AlphaLB d m k ≤ 1 := by
        unfold gap1AlphaLB
        have hnn : (0 : ℝ) ≤ 3 * ((d - k - 3 : ℕ) : ℝ) / ((d - m : ℕ) : ℝ) ^ 2 := by positivity
        linarith
      have hc_le := gap1C_le_alphaLB hm3 hmk hk3 hgam_half
      nlinarith
    ·
      unfold gap1TrueAlg gap1Zub gap1Lam
      rw [if_pos hp_le, mul_one]
      have hα_nn : 0 ≤ gap1AlphaLB d m k := by
        unfold gap1AlphaLB
        have h1 : 3 * ((d - k - 3 : ℕ) : ℝ) ≤ ((d - m : ℕ) : ℝ) ^ 2 := by
          have hb3 : (3 : ℝ) ≤ ((d - m : ℕ) : ℝ) := Nat.cast_le.mpr (by omega : 3 ≤ d - m)
          have hlt : ((d - k - 3 : ℕ) : ℝ) ≤ ((d - m : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          nlinarith
        have h2 : 3 * ((d - k - 3 : ℕ) : ℝ) / ((d - m : ℕ) : ℝ) ^ 2 ≤ 1 :=
          (div_le_one (pow_pos (Nat.cast_pos.mpr (by omega)) 2)).mpr h1
        linarith
      have hlam_nn : 0 ≤ min ((gap1Eta d m r1 r0 e k / xVal d k (gap1ThetaW d m r1 r0 e)) * gap1AlphaLB d m k)
          (gap1M d m r1 r0 e k / xVal d (k + 2) (gap1Theta0 d m r1 r0 e)) :=
        le_min (mul_nonneg (div_nonneg (le_of_lt heta_pos) (le_of_lt hxkW_pos)) hα_nn)
          (div_nonneg (le_of_lt hM_pos) (le_of_lt hxk2_pos))
      linarith
  · exact hA4_hard heasy
theorem gap1P_step_nonneg {d m r1 r0 e k : ℕ}
    (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d) (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (hmk : m ≤ k) (hk3 : k ≤ d - 3)
    (hgam_half : gap1Gam d m r1 r0 e ≤ 1 / 2)
    (hM_pos : 0 < gap1M d m r1 r0 e k)
    (hPnext : ∀ u, 0 ≤ u → 0 ≤ gap1P d m r1 r0 e (k + 1) u)
    (hh_bound : ∀ u, 0 ≤ u →
      gap1AlphaLB d m k * hVal d (k + 2) (gap1Theta0 d m r1 r0 e) u ≤
        hVal d k (gap1ThetaW d m r1 r0 e) u)
    (htrue : 0 < gap1Eta d m r1 r0 e k → 0 ≤ gap1TrueAlg d m r1 r0 e k)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ gap1P d m r1 r0 e k t := by
  let θ₀ := gap1Theta0 d m r1 r0 e
  let θW := gap1ThetaW d m r1 r0 e
  let ck := gap1C d m r1 r0 e k
  let ck1 := gap1C d m r1 r0 e (k + 1)
  have hθ0_le1 : θ₀ ≤ 1 := gap1Theta0_le_one hm3 hr1e
  have hθW_le1 : θW ≤ 1 := gap1ThetaW_le_one d m r1 r0 e
  have hθ0_le_W : θ₀ ≤ θW := gap1Theta0_le_thetaW hm3 hr1e
  have hbase0 : 0 ≤ xVal d m θ₀ := gap1Theta0_base_nonneg hm3
  have hbaseW : 0 ≤ xVal d m θW := le_trans zero_le_one (gap1ThetaW_base_ge_one hm1 hm3 hr1 hr0 he hr1e)
  have hu0 : (5 / 3 : ℝ) < xVal d (m + 1) θ₀ := gap1_u0_gt_five_thirds hm1 hm3 hr1 hr0 he hgt
  have hgam_nn : 0 ≤ gap1Gam d m r1 r0 e := gap1Gam_nonneg hm1 hm3 hr1 hr0 he hr1e hgt
  have hck_le : ck ≤ 9 / 10 := (gap1C_bounds hm3 hmk (by omega) hgam_nn (by linarith)).2
  refine ode_nonneg_of_deriv
    (g := gap1P d m r1 r0 e k)
    (lam := muRate d (k + 1) θ₀ - ((d - (k + 1) : ℕ) : ℝ))
    (by unfold gap1P; simp [ZVal_zero, GVal_zero])
    (fun u _ => ((ZVal_hasDerivAt (by omega : k < d) θW u).sub
      (ZVal_hasDerivAt (by omega : k + 1 < d) θ₀ u)).sub
      ((GVal_hasDerivAt (by omega : k + 1 < d) θ₀ u).const_mul ck))
    (fun u hu => ?_) ht
  have hb_k : ((d - k : ℕ) : ℝ) = ((d - (k + 1) : ℕ) : ℝ) + 1 := by
    have h : d - k = d - (k + 1) + 1 := by omega
    exact_mod_cast h
  have hGkW : ZVal d k θW u - ZVal d (k + 1) θW u = GVal d k θW u := (GVal_of_lt (by omega) θW u).symm
  have halg : ((-(muRate d k θW - ((d - k : ℕ) : ℝ)) * ZVal d k θW u + muRate d k θW * ZVal d (k + 1) θW u) -
        (-(muRate d (k + 1) θ₀ - ((d - (k + 1) : ℕ) : ℝ)) * ZVal d (k + 1) θ₀ u +
          muRate d (k + 1) θ₀ * ZVal d (k + 1 + 1) θ₀ u) -
        ck * (-(muRate d (k + 1) θ₀ - ((d - (k + 1) : ℕ) : ℝ)) * GVal d (k + 1) θ₀ u +
          (ZVal d (k + 1 + 1) θ₀ u + muRate d (k + 1 + 1) θ₀ * GVal d (k + 1 + 1) θ₀ u))) +
      (muRate d (k + 1) θ₀ - ((d - (k + 1) : ℕ) : ℝ)) * gap1P d m r1 r0 e k u =
      muRate d (k + 1) θ₀ * gap1P d m r1 r0 e (k + 1) u +
      (ZVal d k θW u - gap1Eta d m r1 r0 e k * GVal d k θW u - ck * ZVal d (k + 2) θ₀ u +
        gap1M d m r1 r0 e k * GVal d (k + 2) θ₀ u) := by
    unfold gap1P gap1Eta gap1M; dsimp only [θ₀, θW, ck]
    rw [hb_k, ← hGkW]; ring
  rw [halg]
  have hPnext_term : 0 ≤ muRate d (k + 1) θ₀ * gap1P d m r1 r0 e (k + 1) u :=
    mul_nonneg (muRate_nonneg_of_base (by omega) hθ0_le1 hbase0) (hPnext u hu)
  suffices hSclean : 0 ≤ ZVal d k θW u - gap1Eta d m r1 r0 e k * GVal d k θW u -
      ck * ZVal d (k + 2) θ₀ u + gap1M d m r1 r0 e k * GVal d (k + 2) θ₀ u by linarith
  have hZ2_ge1 : 1 ≤ ZVal d (k + 2) θ₀ u := ZVal_ge_one hθ0_le1 hbase0 (by omega) (by omega) hu
  have hGkW_nn : 0 ≤ GVal d k θW u := (GVal_props hθW_le1 hbaseW).1 k hmk (by omega) u hu
  have hGk2_nn : 0 ≤ GVal d (k + 2) θ₀ u := (GVal_props hθ0_le1 hbase0).1 (k + 2) (by omega) (by omega) u hu
  have hZkW_ge_Z2 : ZVal d (k + 2) θ₀ u ≤ ZVal d k θW u := by
    have h1 : ZVal d (k + 1) θW u ≤ ZVal d k θW u := by
      have := hGkW_nn; rw [GVal_of_lt (by omega)] at this; linarith
    have hP1 := hPnext u hu
    unfold gap1P at hP1
    have hc1_nn : 0 ≤ ck1 := le_trans hgam_nn (gap1C_bounds hm3 (by omega) (by omega) hgam_nn (by linarith)).1
    have hG2 := mul_nonneg hc1_nn hGk2_nn
    dsimp only [θ₀, θW, ck1] at hP1 hG2; linarith
  by_cases heta : gap1Eta d m r1 r0 e k ≤ 0
  ·
    have h1 : 0 ≤ -(gap1Eta d m r1 r0 e k * GVal d k θW u) := by
      have := mul_nonpos_of_nonpos_of_nonneg heta hGkW_nn; linarith
    have h2 : 0 ≤ gap1M d m r1 r0 e k * GVal d (k + 2) θ₀ u := mul_nonneg (le_of_lt hM_pos) hGk2_nn
    have h3 : 0 ≤ (1 - ck) * ZVal d (k + 2) θ₀ u := mul_nonneg (by linarith) (le_trans zero_le_one hZ2_ge1)
    nlinarith
  ·
    have heta_pos : 0 < gap1Eta d m r1 r0 e k := lt_of_not_ge heta
    have hxkW_pos : 0 < xVal d k θW := by
      have h1 : 1 ≤ xVal d k θW := le_trans (gap1ThetaW_base_ge_one hm1 hm3 hr1 hr0 he hr1e) (xVal_mono_k hmk hθW_le1)
      linarith
    have hxk2_gt1 : 1 < xVal d (k + 2) θ₀ := lt_of_lt_of_le (by linarith) (xVal_mono_k (by omega : m + 1 ≤ k + 2) hθ0_le1)
    have hxk2_pos : 0 < xVal d (k + 2) θ₀ := by linarith
    have hexp_pos : 0 < Real.exp (((d : ℝ) - 2) * u) := Real.exp_pos _
    have hGkW_eq : GVal d k θW u = (ZVal d k θW u - Real.exp (-(((d : ℝ) - 2) * u)) * hVal d k θW u) / xVal d k θW := by
      rw [hVal_of_lt (by omega : k < d) θW u, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      field_simp [ne_of_gt hxkW_pos]; ring
    have hGk2_eq : GVal d (k + 2) θ₀ u =
        (ZVal d (k + 2) θ₀ u - Real.exp (-(((d : ℝ) - 2) * u)) * hVal d (k + 2) θ₀ u) / xVal d (k + 2) θ₀ := by
      rw [hVal_of_lt (by omega : k + 2 < d) θ₀ u, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      field_simp [ne_of_gt hxk2_pos]; ring
    let lamk := gap1Lam d m r1 r0 e k
    have hlam_le_M : lamk * xVal d (k + 2) θ₀ ≤ gap1M d m r1 r0 e k := by
      have h1 : lamk ≤ gap1M d m r1 r0 e k / xVal d (k + 2) θ₀ := min_le_right _ _
      exact (le_div_iff₀ hxk2_pos).mp h1
    have hlam_le_α : lamk ≤ (gap1Eta d m r1 r0 e k / xVal d k θW) * gap1AlphaLB d m k := min_le_left _ _
    have hM_term : lamk * ZVal d (k + 2) θ₀ u - lamk * Real.exp (-(((d : ℝ) - 2) * u)) * hVal d (k + 2) θ₀ u ≤
        gap1M d m r1 r0 e k * GVal d (k + 2) θ₀ u := by
      have h1 := mul_le_mul_of_nonneg_right hlam_le_M hGk2_nn
      have h2 : lamk * xVal d (k + 2) θ₀ * GVal d (k + 2) θ₀ u =
          lamk * ZVal d (k + 2) θ₀ u - lamk * Real.exp (-(((d : ℝ) - 2) * u)) * hVal d (k + 2) θ₀ u := by
        rw [hGk2_eq]; field_simp [ne_of_gt hxk2_pos]
      linarith only [h1, h2]
    have hη_term : gap1Eta d m r1 r0 e k * GVal d k θW u ≤
        (gap1Eta d m r1 r0 e k / xVal d k θW) * ZVal d k θW u -
        (gap1Eta d m r1 r0 e k / xVal d k θW) * gap1AlphaLB d m k *
          Real.exp (-(((d : ℝ) - 2) * u)) * hVal d (k + 2) θ₀ u := by
      rw [hGkW_eq]
      have h1 := mul_le_mul_of_nonneg_left (hh_bound u hu) (Real.exp_nonneg (-(((d : ℝ) - 2) * u)))
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (le_of_lt heta_pos) (le_of_lt hxkW_pos))
      have heq : gap1Eta d m r1 r0 e k * ((ZVal d k θW u - Real.exp (-(((d : ℝ) - 2) * u)) * hVal d k θW u) / xVal d k θW) =
          (gap1Eta d m r1 r0 e k / xVal d k θW) * ZVal d k θW u -
          (gap1Eta d m r1 r0 e k / xVal d k θW) * (Real.exp (-(((d : ℝ) - 2) * u)) * hVal d k θW u) := by
        field_simp [ne_of_gt hxkW_pos]
      linarith only [h2, heq]
    have hh2_nn : 0 ≤ hVal d (k + 2) θ₀ u :=
      le_trans zero_le_one ((hVal_mono_k (by omega : 2 ≤ d) hθ0_le1 hbase0).1 (k + 2) (by omega) (by omega) u hu)
    have hrem_nn : 0 ≤ Real.exp (-(((d : ℝ) - 2) * u)) *
        ((gap1Eta d m r1 r0 e k / xVal d k θW) * gap1AlphaLB d m k - lamk) * hVal d (k + 2) θ₀ u :=
      mul_nonneg (mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr hlam_le_α)) hh2_nn
    have hZ_term : (1 - gap1Eta d m r1 r0 e k / xVal d k θW) * gap1Zub d m r1 r0 e k * ZVal d (k + 2) θ₀ u ≤
        (1 - gap1Eta d m r1 r0 e k / xVal d k θW) * ZVal d k θW u := by
      unfold gap1Zub
      by_cases hp : gap1Eta d m r1 r0 e k ≤ xVal d k θW
      · rw [if_pos hp, mul_one]
        have h1 : 0 ≤ 1 - gap1Eta d m r1 r0 e k / xVal d k θW := by
          have hdiv := (div_le_one hxkW_pos).mpr hp; linarith only [hdiv]
        exact mul_le_mul_of_nonneg_left hZkW_ge_Z2 h1
      · rw [if_neg hp]
        have hp_gt : xVal d k θW < gap1Eta d m r1 r0 e k := lt_of_not_ge hp
        have h1_neg : 1 - gap1Eta d m r1 r0 e k / xVal d k θW ≤ 0 := by
          have hdiv := (one_lt_div hxkW_pos).mpr hp_gt; linarith only [hdiv]
        have hxkW_gt1 : 1 < xVal d k θW := by
          unfold gap1Eta muRate at hp_gt
          have hb_k : ((d - k : ℕ) : ℝ) = ((d - (k + 1) : ℕ) : ℝ) + 1 := by
            have h : d - k = d - (k + 1) + 1 := by omega
            exact_mod_cast h
          rw [hb_k] at hp_gt
          have hb1_pos : (0 : ℝ) < ((d - (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hxk1_gt1 : 1 < xVal d (k + 1) θ₀ :=
            lt_of_lt_of_le (by linarith only [hu0]) (xVal_mono_k (by omega : m + 1 ≤ k + 1) hθ0_le1)
          have hmul_lt : ((d - (k + 1) : ℕ) : ℝ) * xVal d (k + 1) θ₀ <
              ((d - (k + 1) : ℕ) : ℝ) * xVal d k θW := by
            dsimp only [θ₀, θW] at hp_gt ⊢; linarith only [hp_gt]
          exact lt_trans hxk1_gt1 (lt_of_mul_lt_mul_left hmul_lt (le_of_lt hb1_pos))
        have hxk1W_gt1 : 1 < xVal d (k + 1) θW := lt_of_lt_of_le hxkW_gt1 (xVal_mono_k (Nat.le_succ k) hθW_le1)
        have hgap1 := (ZVal_gap_bounds hθW_le1 hbaseW hmk (by omega) hu).1
        have hgap2 := (ZVal_gap_bounds hθW_le1 hbaseW (by omega : m ≤ k + 1) (by omega) hu).1
        rw [GVal_of_lt (by omega)] at hgap1; rw [GVal_of_lt (by omega)] at hgap2
        have hZ1_le : ZVal d k θW u ≤ (xVal d k θW / (xVal d k θW - 1)) * ZVal d (k + 1) θW u := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hxkW_gt1])]; linarith only [hgap1]
        have hZ2_le : ZVal d (k + 1) θW u ≤ (xVal d (k + 1) θW / (xVal d (k + 1) θW - 1)) * ZVal d (k + 2) θW u := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hxk1W_gt1])]; linarith only [hgap2]
        have hZ2_anti : ZVal d (k + 2) θW u ≤ ZVal d (k + 2) θ₀ u :=
          (ZVal_antitone_theta (by omega : m < d) hθ0_le_W hθW_le1 hbase0).1 (k + 2) (by omega) (by omega) u hu
        have hZkW_ub : ZVal d k θW u ≤
            (xVal d k θW / (xVal d k θW - 1)) * (xVal d (k + 1) θW / (xVal d (k + 1) θW - 1)) *
              ZVal d (k + 2) θ₀ u := by
          have hc1 : 0 ≤ xVal d k θW / (xVal d k θW - 1) := div_nonneg (by linarith only [hxkW_gt1]) (by linarith only [hxkW_gt1])
          have hc2 : 0 ≤ xVal d (k + 1) θW / (xVal d (k + 1) θW - 1) := div_nonneg (by linarith only [hxk1W_gt1]) (by linarith only [hxk1W_gt1])
          have h1 := le_trans hZ1_le (mul_le_mul_of_nonneg_left hZ2_le hc1)
          have h2 := mul_le_mul_of_nonneg_left hZ2_anti (mul_nonneg hc1 hc2)
          linarith only [h1, h2]
        have hmul := mul_le_mul_of_nonpos_left hZkW_ub h1_neg
        dsimp only [θW] at hmul ⊢; linarith only [hmul]
    have hTA := mul_nonneg (htrue heta_pos) (le_trans zero_le_one hZ2_ge1)
    unfold gap1TrueAlg at hTA
    dsimp only [θ₀, θW, ck, lamk] at hTA hM_term hη_term hrem_nn hZ_term ⊢
    linarith only [hTA, hM_term, hη_term, hrem_nn, hZ_term]
theorem hgap1_of_static_A1_A4
    (hA1_small_u0 : ∀ d m r1 r0 e, 8 ≤ d → 1 ≤ m → m + 3 ≤ d → r1 ≤ d - m → 1 ≤ r0 → 1 ≤ e →
      r1 + e ≤ (d - 1) * (d - m) → m + 2 * (d - m) - 2 < 3 * r1 + min r0 e →
      4 ≤ d - m → xVal d (m + 1) (gap1Theta0 d m r1 r0 e) < (d : ℝ) / 4 + 1 →
      gap1Gam d m r1 r0 e ≤ 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ))
    (hA2_largeS : ∀ d m r1 r0 e k, 8 ≤ d → 1 ≤ m → m + 3 ≤ d → r1 ≤ d - m → 1 ≤ r0 → 1 ≤ e →
      r1 + e ≤ (d - 1) * (d - m) → m + 2 * (d - m) - 2 < 3 * r1 + min r0 e →
      m ≤ k → k ≤ d - 3 →
      gap1Gam d m r1 r0 e ≤ 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ) →
      muRate d (k + 1) (gap1Theta0 d m r1 r0 e) < muRate d (k + 2) (gap1Theta0 d m r1 r0 e) →
      0 < gap1M d m r1 r0 e k)
    (hA3_case2 : ∀ d m r1 r0 e j, 8 ≤ d → 1 ≤ m → m + 3 ≤ d → r1 ≤ d - m → 1 ≤ r0 → 1 ≤ e →
      r1 + e ≤ (d - 1) * (d - m) → m + 2 * (d - m) - 2 < 3 * r1 + min r0 e →
      m ≤ j → j + 4 ≤ d →
      rRate d (j + 2) (gap1Theta0 d m r1 r0 e) < rRate d j (gap1ThetaW d m r1 r0 e) →
      1 - 3 / ((d - m : ℕ) : ℝ) ^ 2 ≤
        (qRate d j (gap1ThetaW d m r1 r0 e) / rRate d j (gap1ThetaW d m r1 r0 e)) /
        (qRate d (j + 2) (gap1Theta0 d m r1 r0 e) / rRate d (j + 2) (gap1Theta0 d m r1 r0 e)))
    (hA4_hard : ∀ d m r1 r0 e k, 8 ≤ d → 1 ≤ m → m + 3 ≤ d → r1 ≤ d - m → 1 ≤ r0 → 1 ≤ e →
      r1 + e ≤ (d - 1) * (d - m) → m + 2 * (d - m) - 2 < 3 * r1 + min r0 e →
      m ≤ k → k ≤ d - 3 →
      gap1Gam d m r1 r0 e ≤ 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ) →
      0 < gap1M d m r1 r0 e k →
      0 < gap1Eta d m r1 r0 e k →
      ¬ (gap1Eta d m r1 r0 e k ≤ xVal d k (gap1ThetaW d m r1 r0 e) ∧
          ((gap1Eta d m r1 r0 e k / xVal d k (gap1ThetaW d m r1 r0 e)) * gap1AlphaLB d m k ≤
            gap1M d m r1 r0 e k / xVal d (k + 2) (gap1Theta0 d m r1 r0 e) ∨
           gap1C d m r1 r0 e k ≤ 1 - gap1Eta d m r1 r0 e k / xVal d k (gap1ThetaW d m r1 r0 e))) →
      0 ≤ gap1TrueAlg d m r1 r0 e k) :
    ∀ d m r1 r0 e, 8 ≤ d → 1 ≤ m → m + 3 ≤ d → r1 ≤ d - m → 1 ≤ r0 → 1 ≤ e →
      r1 + e ≤ (d - 1) * (d - m) →
      ∀ (a du w : Fin (d - m) → ℕ),
        (∑ r, a r = r1) → (∑ r, w r = e) →
        (∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧
          r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1)) →
      ∀ (c : ℕ), (c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e) →
      ∀ s : ℝ, 0 ≤ s → ShiftRatBellmanDeriv d m r1 r0 e a du w c s := by
  intro d m r1 r0 e hd8 hm1 hm3 hr1 hr0 he hr1e a du w ha_sum hw_sum hvec c hc s hs
  by_cases hsmall : 3 * r1 + min r0 e ≤ m + 2 * (d - m) - 2
  · exact shiftRat_gap1_small_x0 hd8 hm1 hm3 hr1 hr0 he hr1e hsmall a du w ha_sum hw_sum hvec c hc hs
  · have hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e := lt_of_not_ge hsmall
    refine shiftRat_gap1_active_of_Pm hd8 hm1 hm3 hr1 hr0 he hr1e hgt a du w ha_sum hw_sum hvec c hc hs ?_
    have hgam_ub : gap1Gam d m r1 r0 e ≤ 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ) :=
      gap1Gam_le_ub_of_static hd8 hm1 hm3 hr1 hr0 he hr1e hgt (hA1_small_u0 d m r1 r0 e hd8 hm1 hm3 hr1 hr0 he hr1e hgt)
    have hgam_half : gap1Gam d m r1 r0 e ≤ 1 / 2 := gap1Gam_le_half hd8 hr1 hm3 hgam_ub
    have hgam_nn : 0 ≤ gap1Gam d m r1 r0 e := gap1Gam_nonneg hm1 hm3 hr1 hr0 he hr1e hgt
    have hh_all := hVal_thetaW_ge_alpha_hVal hm1 hm3 hr1 hr0 he hr1e hgt
      (fun j => hA3_case2 d m r1 r0 e j hd8 hm1 hm3 hr1 hr0 he hr1e hgt)
    have haux : ∀ n, n ≤ d - 2 - m → ∀ u, 0 ≤ u → 0 ≤ gap1P d m r1 r0 e (d - 2 - n) u := by
      intro n
      induction n with
      | zero =>
        intro _ u hu
        rw [Nat.sub_zero]
        have hc_b := gap1C_bounds (k := d - 2) hm3 (by omega) le_rfl hgam_nn (by linarith)
        exact gap1P_terminal_nonneg (by omega) hm3 (le_trans hgam_nn hc_b.1) hc_b.2 hu
      | succ n ih =>
        intro hn u hu
        obtain ⟨k, hk⟩ : ∃ k, k = d - 2 - (n + 1) := ⟨_, rfl⟩
        have hmk : m ≤ k := by omega
        have hk3 : k ≤ d - 3 := by omega
        have hsucc : d - 2 - n = k + 1 := by omega
        rw [← hk]; rw [hsucc] at ih
        have hM_pos : 0 < gap1M d m r1 r0 e k :=
          gap1M_pos_of_static hd8 hm1 hm3 hr1 hr1e hmk hk3 hgam_half
            (hA2_largeS d m r1 r0 e k hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmk hk3 hgam_ub)
        have hxkW_pos : 0 < xVal d k (gap1ThetaW d m r1 r0 e) := by
          have h1 := le_trans (gap1ThetaW_base_ge_one hm1 hm3 hr1 hr0 he hr1e)
            (xVal_mono_k hmk (gap1ThetaW_le_one d m r1 r0 e))
          linarith
        have hxk2_pos : 0 < xVal d (k + 2) (gap1Theta0 d m r1 r0 e) := by
          have hu0 := gap1_u0_gt_five_thirds hm1 hm3 hr1 hr0 he hgt
          have h1 := le_trans (le_of_lt hu0) (xVal_mono_k (by omega : m + 1 ≤ k + 2) (gap1Theta0_le_one hm3 hr1e))
          linarith
        exact gap1P_step_nonneg hm1 hm3 hr1 hr0 he hr1e hgt hmk hk3 hgam_half hM_pos
          (ih (by omega)) (hh_all k hmk hk3)
          (fun heta_pos => gap1TrueAlg_nonneg_of_static hm3 hmk hk3 hgam_half hM_pos hxkW_pos hxk2_pos heta_pos
            (hA4_hard d m r1 r0 e k hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmk hk3 hgam_ub hM_pos heta_pos))
          hu
    have hPm := haux (d - 2 - m) le_rfl s hs
    rwa [show d - 2 - (d - 2 - m) = m by omega] at hPm
section CoreDefs
private noncomputable def gap2Y (d m r1 : ℕ) : ℝ :=
  ((r1 : ℝ) - ((d - m : ℕ) : ℝ)) / (((d - 2 : ℕ) : ℝ) * ((d - m : ℕ) : ℝ))
private noncomputable def gap2Z (d m r1 r0 e : ℕ) : ℝ :=
  5 * (r0 : ℝ) / ((5 + gap2Y d m r1) * (e : ℝ))
private noncomputable def gap2Eta (d m e : ℕ) : ℝ :=
  (e : ℝ) / ((d - m : ℕ) : ℝ)
private noncomputable def gap2Abar (d m r1 : ℕ) : ℝ :=
  (r1 : ℝ) / ((d - m : ℕ) : ℝ)
private noncomputable def gap2Q0 (d m r1 r0 e c : ℕ) : ℝ :=
  let θ₀ := thetaShiftRat d m r1 r0 e
  let θW := thetaShiftRat d m (r1 + c) (r0 + d - 2 - c) (e - c)
  let H₀ := shiftRatH d m r1 r0 e
  let μ₀ := muRate d m θ₀
  let μW := muRate d m θW
  let x₀ := xVal d m θ₀
  let P₁ := PFactor d (m + 1) θ₀ (max θ₀ θW)
  H₀ * ((d - m : ℕ) : ℝ) - ((r0 : ℝ) - H₀) * max 0 (μW - μ₀) / (x₀ - 1) -
    (r0 : ℝ) * max μ₀ μW * (1 - P₁)
private noncomputable def gap2Mlin (d m r1 r0 e c : ℕ) : ℝ :=
  let θ₀ := thetaShiftRat d m r1 r0 e
  let θW := thetaShiftRat d m (r1 + c) (r0 + d - 2 - c) (e - c)
  let μ₀ := muRate d m θ₀
  let μW := muRate d m θW
  let μ₁ := muRate d (m + 1) θ₀
  let x₁ := xVal d (m + 1) θ₀
  let B₁ := BStar d (m + 1) θ₀
  max 0 (max μ₀ μW - μ₁ - 1) * B₁ + cCoeff d (m + 1) / x₁
private noncomputable def gap2Mcurv (d m r1 r0 e : ℕ) : ℝ :=
  let θ₀ := thetaShiftRat d m r1 r0 e
  ((d - (m + 1) : ℕ) : ℝ) * xVal d (m + 2) θ₀ * BStar d (m + 2) θ₀
private noncomputable def gap2XB (d m : ℕ) (x₀ : ℝ) : ℝ :=
  ((d - 1 : ℕ) : ℝ) * ((d - m - 2 : ℕ) : ℝ) / (((d - 2 : ℕ) : ℝ) * (x₀ + ((d - 1 : ℕ) : ℝ)))
private noncomputable def gap2RhoCurv (d m : ℕ) (θ : ℝ) : ℝ :=
  ((d - m - 3 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) * xVal d (m + 2) θ /
    (((d - 2 : ℕ) : ℝ) * (xVal d (m + 1) θ + ((d - 1 : ℕ) : ℝ)))
private noncomputable def gap2M0 (d m r1 r0 e : ℕ) : ℝ :=
  min (r0 : ℝ) (e : ℝ) - shiftRatH d m r1 r0 e
private noncomputable def gap2M0Lip (d m r1 r0 e : ℕ) : ℝ :=
  let b : ℝ := ((d - m : ℕ) : ℝ)
  let b₁ : ℝ := ((d - m - 1 : ℕ) : ℝ)
  let y := gap2Y d m r1
  let A₀ := 5 * (r0 : ℝ) / (5 + y)
  (1 - y) * ((1 / (5 * b₁)) * min (r0 : ℝ) (e : ℝ) +
    16 * (min A₀ (e : ℝ) - shiftRatR A₀ (e : ℝ)) / ((16 * y + 1) * (b₁ + 16 * b * y - 16)))
private noncomputable def gap2AlphaUb (d m r1 r0 e : ℕ) (M0t : ℝ) : ℝ :=
  let b : ℝ := ((d - m : ℕ) : ℝ)
  let b₁ : ℝ := ((d - m - 1 : ℕ) : ℝ)
  let b₂ : ℝ := ((d - m - 2 : ℕ) : ℝ)
  let H₀ := shiftRatH d m r1 r0 e
  let abar := gap2Abar d m r1
  (2 * H₀ * abar + b * abar * M0t + b * M0t ^ 2 / 8) / (b₁ * b₂)
lemma gap2Y_eq_shiftRatYs {d m r1 : ℕ} (hd3 : 3 ≤ d) (hm : m < d) (hr1_gt : d - m < r1) :
    shiftRatYs d m r1 = gap2Y d m r1 := by
  unfold shiftRatYs gap2Y
  have hden : 0 < ((d - 2 : ℕ) : ℝ) * ((d - m : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hnum : 0 ≤ (r1 : ℝ) - ((d - m : ℕ) : ℝ) := by
    have : ((d - m : ℕ) : ℝ) < (r1 : ℝ) := Nat.cast_lt.mpr hr1_gt
    linarith
  exact max_eq_right (div_nonneg hnum (le_of_lt hden))
lemma gap2Y_pos_lt_one {d m r1 e : ℕ} (hd4 : 4 ≤ d) (hm : m + 2 ≤ d)
    (hr1_gt : d - m < r1) (he : 1 ≤ e) (hr1e : r1 + e ≤ (d - 1) * (d - m)) :
    0 < gap2Y d m r1 ∧ gap2Y d m r1 < 1 := by
  unfold gap2Y
  have hden : 0 < ((d - 2 : ℕ) : ℝ) * ((d - m : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  constructor
  · apply div_pos _ hden
    have : ((d - m : ℕ) : ℝ) < (r1 : ℝ) := Nat.cast_lt.mpr hr1_gt
    linarith
  · rw [div_lt_one hden]
    have h1 : (r1 : ℝ) + 1 ≤ ((d - 1 : ℕ) : ℝ) * ((d - m : ℕ) : ℝ) := by
      have hnat : r1 + 1 ≤ (d - 1) * (d - m) := by omega
      exact_mod_cast hnat
    have h2 : ((d - 1 : ℕ) : ℝ) = ((d - 2 : ℕ) : ℝ) + 1 := by
      have h : d - 1 = d - 2 + 1 := by omega
      exact_mod_cast h
    rw [h2] at h1; linarith
lemma gap2Z_pos {d m r1 r0 e : ℕ} (hd4 : 4 ≤ d) (hm : m + 2 ≤ d)
    (hr1_gt : d - m < r1) (hr0 : 1 ≤ r0) (he : 1 ≤ e) (hr1e : r1 + e ≤ (d - 1) * (d - m)) :
    0 < gap2Z d m r1 r0 e := by
  have hy := (gap2Y_pos_lt_one hd4 hm hr1_gt he hr1e).1
  unfold gap2Z
  have hr0p : (0 : ℝ) < (r0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hep : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity
lemma gap2Abar_eq_one_add_Dy {d m r1 : ℕ} (hd4 : 4 ≤ d) (hm : m + 2 ≤ d) :
    gap2Abar d m r1 = 1 + ((d - 2 : ℕ) : ℝ) * gap2Y d m r1 := by
  unfold gap2Abar gap2Y
  have hb_ne : ((d - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD_ne : ((d - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hb_ne, hD_ne]; ring
lemma gap2_x0_gt_one {d m r1 r0 e : ℕ} (hm : m + 2 ≤ d) (hr1_gt : d - m < r1) :
    1 < xVal d m (thetaShiftRat d m r1 r0 e) := by
  rw [xVal_thetaShiftRat hm]
  have hb_pos : (0 : ℝ) < ((d - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [one_lt_div hb_pos]
  have : ((d - m : ℕ) : ℝ) < (r1 : ℝ) := Nat.cast_lt.mpr hr1_gt
  linarith [shiftRatH_nonneg d m r1 r0 e]
lemma gap2_x1_gt_one {d m r1 r0 e : ℕ} (hm : m + 3 ≤ d) (hr1_gt : d - m < r1)
    (hr1e : r1 + e ≤ (d - 1) * (d - m)) :
    1 < xVal d (m + 1) (thetaShiftRat d m r1 r0 e) :=
  lt_of_lt_of_le (gap2_x0_gt_one (by omega) hr1_gt)
    (xVal_mono_k (by omega) (thetaShiftRat_le_one (by omega) hr1e))
lemma gap2_H0_pos {d m r1 r0 e : ℕ}
    (hr1_gt : d - m < r1) (hr0 : 1 ≤ r0) (he : 1 ≤ e) :
    0 < shiftRatH d m r1 r0 e := by
  have hge := shiftRatH_ge_R (d := d) (m := m) (r1 := r1) (r0 := r0) (e := e) (by omega)
  have hys := shiftRatYs_nonneg d m r1
  have hA_pos : 0 < 5 * (r0 : ℝ) / (5 + shiftRatYs d m r1) := by
    have : (0 : ℝ) < (r0 : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : 0 < shiftRatR (5 * (r0 : ℝ) / (5 + shiftRatYs d m r1)) (e : ℝ) := by
    unfold shiftRatR
    rw [if_neg (ne_of_gt (add_pos hA_pos he_pos))]
    positivity
  exact lt_of_lt_of_le hR_pos hge
end CoreDefs
section Lemma11_1
lemma gap2_tau_sos_identity {d m r1 r0 e c : ℕ} (hm3 : m + 3 ≤ d)
    (hr1_gt : d - m < r1) (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (α τ : ℝ) :
    let θ₀ := thetaShiftRat d m r1 r0 e
    let θW := thetaShiftRat d m (r1 + c) (r0 + d - 2 - c) (e - c)
    let H₀ := shiftRatH d m r1 r0 e
    let μ₀ := muRate d m θ₀
    let μW := muRate d m θW
    let μ₁ := muRate d (m + 1) θ₀
    let x₀ := xVal d m θ₀
    let x₁ := xVal d (m + 1) θ₀
    let x₂ := xVal d (m + 2) θ₀
    let B₁ := BStar d (m + 1) θ₀
    let B₂ := BStar d (m + 2) θ₀
    let P₁ := PFactor d (m + 1) θ₀ (max θ₀ θW)
    let c₂ := -(-α) * μ₁ * x₂ * B₂
    let c₁ := (-α) * (μ₁ * x₂ * B₂ + max 0 (max μ₀ μW - μ₁ - 1) * x₁ * B₁ + cCoeff d (m + 1)) +
      H₀ * μ₁ - ((r0 : ℝ) - H₀) * max 0 (μW - μ₀) * (x₁ / (x₀ - 1)) -
      (r0 : ℝ) * max μ₀ μW * (1 - P₁) * x₁
    c₂ * (τ / x₁) ^ 2 + c₁ * (τ / x₁) + H₀ =
      (1 - τ) ^ 2 * H₀ +
      τ ^ 2 * (gap2Q0 d m r1 r0 e c - α * (gap2Mlin d m r1 r0 e c + (1 - 1 / x₁) * gap2Mcurv d m r1 r0 e)) +
      τ * (1 - τ) * (H₀ + gap2Q0 d m r1 r0 e c - α * (gap2Mlin d m r1 r0 e c + gap2Mcurv d m r1 r0 e)) := by
  have hx1_pos : 0 < xVal d (m + 1) (thetaShiftRat d m r1 r0 e) :=
    lt_trans zero_lt_one (gap2_x1_gt_one hm3 hr1_gt hr1e)
  have hx1_ne : xVal d (m + 1) (thetaShiftRat d m r1 r0 e) ≠ 0 := ne_of_gt hx1_pos
  have hb_eq : ((d - m : ℕ) : ℝ) = ((d - (m + 1) : ℕ) : ℝ) + 1 := by
    have h : d - m = d - (m + 1) + 1 := by omega
    exact_mod_cast h
  dsimp only [gap2Q0, gap2Mlin, gap2Mcurv, muRate]
  rw [hb_eq]
  field_simp [hx1_ne]
  ring
theorem gap2_quad_of_P1_P2 {d m r1 r0 e c : ℕ} (hm3 : m + 3 ≤ d)
    (hr1_gt : d - m < r1) (hr1e : r1 + e ≤ (d - 1) * (d - m))
    {α : ℝ}
    (hP1 : 0 ≤ gap2Q0 d m r1 r0 e c -
      α * (gap2Mlin d m r1 r0 e c + (1 - 1 / xVal d (m + 1) (thetaShiftRat d m r1 r0 e)) * gap2Mcurv d m r1 r0 e))
    (hP2 : 0 ≤ shiftRatH d m r1 r0 e + gap2Q0 d m r1 r0 e c -
      α * (gap2Mlin d m r1 r0 e c + gap2Mcurv d m r1 r0 e)) :
    let θ₀ := thetaShiftRat d m r1 r0 e
    let θW := thetaShiftRat d m (r1 + c) (r0 + d - 2 - c) (e - c)
    let H₀ := shiftRatH d m r1 r0 e
    let μ₀ := muRate d m θ₀
    let μW := muRate d m θW
    let μ₁ := muRate d (m + 1) θ₀
    let x₀ := xVal d m θ₀
    let x₁ := xVal d (m + 1) θ₀
    let x₂ := xVal d (m + 2) θ₀
    let B₁ := BStar d (m + 1) θ₀
    let B₂ := BStar d (m + 2) θ₀
    let P₁ := PFactor d (m + 1) θ₀ (max θ₀ θW)
    let c₂ := -(-α) * μ₁ * x₂ * B₂
    let c₁ := (-α) * (μ₁ * x₂ * B₂ + max 0 (max μ₀ μW - μ₁ - 1) * x₁ * B₁ + cCoeff d (m + 1)) +
      H₀ * μ₁ - ((r0 : ℝ) - H₀) * max 0 (μW - μ₀) * (x₁ / (x₀ - 1)) -
      (r0 : ℝ) * max μ₀ μW * (1 - P₁) * x₁
    ∀ g ∈ Set.Icc (0 : ℝ) (1 / x₁), 0 ≤ c₂ * g ^ 2 + c₁ * g + H₀ := by
  dsimp only
  intro g ⟨hg0, hg1⟩
  have hx1_pos : 0 < xVal d (m + 1) (thetaShiftRat d m r1 r0 e) :=
    lt_trans zero_lt_one (gap2_x1_gt_one hm3 hr1_gt hr1e)
  let τ : ℝ := g * xVal d (m + 1) (thetaShiftRat d m r1 r0 e)
  have hτ0 : 0 ≤ τ := mul_nonneg hg0 (le_of_lt hx1_pos)
  have hτ1 : τ ≤ 1 := by
    dsimp only [τ]; exact (le_div_iff₀ hx1_pos).mp hg1
  have hg_eq : g = τ / xVal d (m + 1) (thetaShiftRat d m r1 r0 e) := by
    dsimp only [τ]; exact (mul_div_cancel_right₀ g (ne_of_gt hx1_pos)).symm
  have hid := gap2_tau_sos_identity (r0 := r0) (c := c) hm3 hr1_gt hr1e α τ
  dsimp only at hid ⊢
  rw [hg_eq, hid]
  have hH0 : 0 ≤ shiftRatH d m r1 r0 e := shiftRatH_nonneg d m r1 r0 e
  have h1 : 0 ≤ (1 - τ) ^ 2 * shiftRatH d m r1 r0 e := mul_nonneg (sq_nonneg _) hH0
  have h2 : 0 ≤ τ ^ 2 * (gap2Q0 d m r1 r0 e c -
      α * (gap2Mlin d m r1 r0 e c + (1 - 1 / xVal d (m + 1) (thetaShiftRat d m r1 r0 e)) * gap2Mcurv d m r1 r0 e)) :=
    mul_nonneg (sq_nonneg _) hP1
  have h3 : 0 ≤ τ * (1 - τ) * (shiftRatH d m r1 r0 e + gap2Q0 d m r1 r0 e c -
      α * (gap2Mlin d m r1 r0 e c + gap2Mcurv d m r1 r0 e)) :=
    mul_nonneg (mul_nonneg hτ0 (by linarith)) hP2
  linarith
end Lemma11_1
section Lemma11_2
private lemma BStar_le_U_of_theta_nonneg {d : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∀ N : ℕ, N + 1 < d → 1 < xVal d (d - 1 - N - 1) θ →
      BStar d (d - 1 - N) θ ≤
        (N : ℝ) * ((N : ℝ) + 1) * (2 * xVal d (d - 1 - N) θ + (1 - θ) - 1) /
          (2 * xVal d (d - 1 - N) θ * (xVal d (d - 1 - N) θ - 1) *
            (xVal d (d - 1 - N) θ + ((d - 1 : ℕ) : ℝ) - 1)) := by
  intro N
  induction N with
  | zero =>
    intro _ _
    simp only [Nat.sub_zero, BStar_pred, Nat.cast_zero, zero_mul, zero_div, le_refl]
  | succ n ih =>
    intro hN hx0_gt1
    have hk_eq : d - 1 - (n + 1) + 1 = d - 1 - n := by omega
    rw [BStar_succ (by omega : d - 1 - (n + 1) + 1 < d), hk_eq]
    set h : ℝ := 1 - θ
    have hh0 : 0 ≤ h := sub_nonneg.mpr hθ1
    have hh1 : h ≤ 1 := by dsimp only [h]; linarith
    set x0 : ℝ := xVal d (d - 1 - (n + 1) - 1) θ
    set x1 : ℝ := xVal d (d - 1 - (n + 1)) θ
    set x2 : ℝ := xVal d (d - 1 - n) θ
    set A : ℝ := ((d - 1 : ℕ) : ℝ)
    have hstep_x1 : x1 = x0 + h := by
      dsimp only [x0, x1, h]; unfold xVal
      have h1 : ((d - 1 - (n + 1) : ℕ) : ℝ) = ((d - 1 - (n + 1) - 1 : ℕ) : ℝ) + 1 := by
        have hn : d - 1 - (n + 1) = d - 1 - (n + 1) - 1 + 1 := by omega
        exact_mod_cast hn
      rw [h1]; ring
    have hstep_x2 : x2 = x1 + h := by
      dsimp only [x1, x2, h]; unfold xVal
      have h1 : ((d - 1 - n : ℕ) : ℝ) = ((d - 1 - (n + 1) : ℕ) : ℝ) + 1 := by
        have hn : d - 1 - n = d - 1 - (n + 1) + 1 := by omega
        exact_mod_cast hn
      rw [h1]; ring
    have hA_eq : A = x1 + ((n + 1 : ℕ) : ℝ) * h := by
      dsimp only [A, x1, h]; unfold xVal
      have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
      have h2 : ((d - 1 - (n + 1) : ℕ) : ℝ) = (d : ℝ) - 1 - ((n + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [h1, h2]; ring
    have hx1_gt1 : 1 < x1 := by linarith
    have hx2_gt1 : 1 < x2 := by linarith
    have hx1_lt_A : x1 ≤ A := by
      rw [hA_eq]; have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * h := by positivity
      linarith
    have hx2_le_A : x2 ≤ A := by
      rw [hstep_x2, hA_eq]; push_cast
      have : (0 : ℝ) ≤ (n : ℝ) * h := by positivity
      linarith
    have hih := ih (by omega) (by
      have heq : d - 1 - n - 1 = d - 1 - (n + 1) := by omega
      rw [heq]; exact hx1_gt1)
    have hcoeff : ((d - 1 - (d - 1 - (n + 1)) : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      have hn : d - 1 - (d - 1 - (n + 1)) = n + 1 := by omega
      exact_mod_cast hn
    rw [hcoeff]
    have h1 : ((n + 1 : ℕ) : ℝ) / (x1 * (x1 - 1)) + BStar d (d - 1 - n) θ ≤
        ((n + 1 : ℕ) : ℝ) / (x1 * (x1 - 1)) +
          (n : ℝ) * ((n : ℝ) + 1) * (2 * x2 + h - 1) / (2 * x2 * (x2 - 1) * (x2 + A - 1)) :=
      add_le_add le_rfl hih
    refine le_trans h1 ?_
    rw [← sub_nonneg]
    have hrew : ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) * (2 * x1 + h - 1) /
          (2 * x1 * (x1 - 1) * (x1 + A - 1)) -
        (((n + 1 : ℕ) : ℝ) / (x1 * (x1 - 1)) +
          (n : ℝ) * ((n : ℝ) + 1) * (2 * x2 + h - 1) / (2 * x2 * (x2 - 1) * (x2 + A - 1))) =
        ((n : ℝ) + 1) *
          (((n : ℝ) + 2) * (2 * x1 + h - 1) * x2 * (x2 - 1) * (x2 + A - 1) -
            (n : ℝ) * (2 * x2 + h - 1) * x1 * (x1 - 1) * (x1 + A - 1) -
            2 * x2 * (x2 - 1) * (x1 + A - 1) * (x2 + A - 1)) /
          (2 * x1 * (x1 - 1) * x2 * (x2 - 1) * (x1 + A - 1) * (x2 + A - 1)) := by
      push_cast
      field_simp [ne_of_gt (by linarith : 0 < x1), ne_of_gt (by linarith : 0 < x1 - 1),
        ne_of_gt (by linarith : 0 < x2), ne_of_gt (by linarith : 0 < x2 - 1),
        ne_of_gt (by linarith : 0 < x1 + A - 1), ne_of_gt (by linarith : 0 < x2 + A - 1)]
      ring
    rw [hrew]
    have hden_pos : 0 < 2 * x1 * (x1 - 1) * x2 * (x2 - 1) * (x1 + A - 1) * (x2 + A - 1) := by
      have : 0 < x1 + A - 1 := by linarith
      have : 0 < x2 + A - 1 := by linarith
      positivity
    refine div_nonneg (mul_nonneg (by positivity) ?_) (le_of_lt hden_pos)
    set u : ℝ := (n : ℝ)
    set w : ℝ := x0 - 1
    set s : ℝ := θ
    have hu : 0 ≤ u := Nat.cast_nonneg n
    have hw : 0 ≤ w := by dsimp only [w]; linarith
    have hs : 0 ≤ s := hθ0
    have hpoly_exact : ((n : ℝ) + 2) * (2 * x1 + h - 1) * x2 * (x2 - 1) * (x2 + A - 1) -
        (n : ℝ) * (2 * x2 + h - 1) * x1 * (x1 - 1) * (x1 + A - 1) -
        2 * x2 * (x2 - 1) * (x1 + A - 1) * (x2 + A - 1) =
        12 * u * h ^ 4 + 18 * u * s * h ^ 3 + 8 * u * s ^ 2 * h ^ 2 + u * s ^ 3 * h +
        22 * u * w * h ^ 3 + 15 * u * w * s * h ^ 2 + 3 * u * w * s ^ 2 * h +
        12 * u * w ^ 2 * h ^ 2 + 3 * u * w ^ 2 * s * h + 2 * u * w ^ 3 * h +
        2 * u ^ 2 * s * h ^ 3 + u ^ 2 * s ^ 2 * h ^ 2 := by
      rw [hstep_x2, hA_eq, hstep_x1]; push_cast
      have hx0_w : x0 = w + 1 := by dsimp only [w]; ring
      rw [hx0_w]
      have hs_eq : s = 1 - h := by dsimp only [s, h]; ring
      rw [hs_eq]; dsimp only [u]; ring
    rw [hpoly_exact]
    positivity
private lemma BStar_le_XB_of_theta_nonpos {d m : ℕ} {θ : ℝ}
    (hd4 : 4 ≤ d) (_hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hθ0 : θ ≤ 0) (hx0_gt1 : 1 < xVal d m θ) :
    xVal d m θ * BStar d (m + 1) θ / ((d - m - 1 : ℕ) : ℝ) ≤ gap2XB d m (xVal d m θ) := by
  set h : ℝ := 1 - θ
  have hh1 : 1 ≤ h := by dsimp only [h]; linarith
  have hh_pos : 0 < h := by linarith
  set x0 : ℝ := xVal d m θ
  set N : ℕ := d - m - 2
  have hN_pos : 0 < N := by dsimp only [N]; omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hx0_pos : 0 < x0 := lt_trans zero_lt_one hx0_gt1
  have hy_eq : ∀ k : ℕ, k ≤ N + 1 → xVal d (m + k) θ = x0 + (k : ℝ) * h := by
    intro k _
    dsimp only [x0, h]; unfold xVal; push_cast; ring
  have hBStar_reidx : BStar d (m + 1) θ =
      ∑ i ∈ Finset.range N, ((N - i : ℕ) : ℝ) / ((x0 + ((i + 1 : ℕ) : ℝ) * h) * (x0 + ((i + 1 : ℕ) : ℝ) * h - 1)) := by
    unfold BStar
    refine Finset.sum_bij (fun j _ => j - (m + 1)) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; dsimp only [N]; omega
    · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Ico] at hj1 hj2; omega
    · intro i hi; simp only [Finset.mem_range] at hi
      exact ⟨m + 1 + i, Finset.mem_Ico.mpr ⟨by omega, by dsimp only [N] at hi; omega⟩, by omega⟩
    · intro j hj; simp only [Finset.mem_Ico] at hj
      have hj_eq : j = m + (j - (m + 1) + 1) := by omega
      have hsub_eq : d - 1 - j = N - (j - (m + 1)) := by dsimp only [N]; omega
      have hx_j : xVal d j θ = x0 + ((j - (m + 1) + 1 : ℕ) : ℝ) * h := by
        conv_lhs => rw [hj_eq]
        exact hy_eq _ (by dsimp only [N]; omega)
      rw [hsub_eq, hx_j]
  have hterm_le : ∀ i ∈ Finset.range N,
      ((N - i : ℕ) : ℝ) / ((x0 + ((i + 1 : ℕ) : ℝ) * h) * (x0 + ((i + 1 : ℕ) : ℝ) * h - 1)) ≤
      (1 / h) * (((N - i : ℕ) : ℝ) * (1 / (x0 + (i : ℝ) * h) - 1 / (x0 + ((i + 1 : ℕ) : ℝ) * h))) := by
    intro i _
    have hy0_pos : 0 < x0 + (i : ℝ) * h := by positivity
    have hy1_pos : 0 < x0 + ((i + 1 : ℕ) : ℝ) * h := by positivity
    have hy1_sub : x0 + (i : ℝ) * h ≤ x0 + ((i + 1 : ℕ) : ℝ) * h - 1 := by push_cast; linarith
    have hdiff : (1 / h) * (1 / (x0 + (i : ℝ) * h) - 1 / (x0 + ((i + 1 : ℕ) : ℝ) * h)) =
        1 / ((x0 + ((i + 1 : ℕ) : ℝ) * h) * (x0 + (i : ℝ) * h)) := by
      push_cast; field_simp [ne_of_gt hh_pos, ne_of_gt hy0_pos, ne_of_gt hy1_pos]; ring
    have hrew : (1 / h) * (((N - i : ℕ) : ℝ) * (1 / (x0 + (i : ℝ) * h) - 1 / (x0 + ((i + 1 : ℕ) : ℝ) * h))) =
        ((N - i : ℕ) : ℝ) / ((x0 + ((i + 1 : ℕ) : ℝ) * h) * (x0 + (i : ℝ) * h)) := by
      calc (1 / h) * (((N - i : ℕ) : ℝ) * (1 / (x0 + (i : ℝ) * h) - 1 / (x0 + ((i + 1 : ℕ) : ℝ) * h)))
          = ((N - i : ℕ) : ℝ) * ((1 / h) * (1 / (x0 + (i : ℝ) * h) - 1 / (x0 + ((i + 1 : ℕ) : ℝ) * h))) := by ring
        _ = ((N - i : ℕ) : ℝ) * (1 / ((x0 + ((i + 1 : ℕ) : ℝ) * h) * (x0 + (i : ℝ) * h))) := by rw [hdiff]
        _ = _ := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (mul_pos hy1_pos hy0_pos) (mul_le_mul_of_nonneg_left hy1_sub (le_of_lt hy1_pos))
  have habel : ∀ (n : ℕ) (f : ℕ → ℝ),
      ∑ i ∈ Finset.range n, ((n - i : ℕ) : ℝ) * (f i - f (i + 1)) =
        (n : ℝ) * f 0 - ∑ i ∈ Finset.range n, f (i + 1) := by
    intro n f
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsplit : ∑ i ∈ Finset.range k, ((k + 1 - i : ℕ) : ℝ) * (f i - f (i + 1)) =
          (∑ i ∈ Finset.range k, ((k - i : ℕ) : ℝ) * (f i - f (i + 1))) +
            ∑ i ∈ Finset.range k, (f i - f (i + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < k := Finset.mem_range.mp hi
        have h1 : ((k + 1 - i : ℕ) : ℝ) = ((k - i : ℕ) : ℝ) + 1 := by
          have hn : k + 1 - i = k - i + 1 := by omega
          exact_mod_cast hn
        rw [h1]; ring
      have htel : ∑ i ∈ Finset.range k, (f i - f (i + 1)) = f 0 - f k := by
        have := Finset.sum_range_sub' f k
        linarith
      rw [hsplit, ih, htel]
      have hlast : ((k + 1 - k : ℕ) : ℝ) = 1 := by norm_num
      rw [hlast]; push_cast; ring
  have hsum_le : BStar d (m + 1) θ ≤
      (1 / h) * ((N : ℝ) / x0 - ∑ i ∈ Finset.range N, 1 / (x0 + ((i + 1 : ℕ) : ℝ) * h)) := by
    rw [hBStar_reidx]
    calc ∑ i ∈ Finset.range N, ((N - i : ℕ) : ℝ) / ((x0 + ((i + 1 : ℕ) : ℝ) * h) * (x0 + ((i + 1 : ℕ) : ℝ) * h - 1))
        ≤ ∑ i ∈ Finset.range N, (1 / h) * (((N - i : ℕ) : ℝ) * (1 / (x0 + (i : ℝ) * h) - 1 / (x0 + ((i + 1 : ℕ) : ℝ) * h))) :=
          Finset.sum_le_sum hterm_le
      _ = (1 / h) * ∑ i ∈ Finset.range N, ((N - i : ℕ) : ℝ) * (1 / (x0 + (i : ℝ) * h) - 1 / (x0 + ((i + 1 : ℕ) : ℝ) * h)) := by
          rw [← Finset.mul_sum]
      _ = (1 / h) * ((N : ℝ) * (1 / (x0 + ((0 : ℕ) : ℝ) * h)) - ∑ i ∈ Finset.range N, 1 / (x0 + ((i + 1 : ℕ) : ℝ) * h)) := by
          rw [habel N (fun i => 1 / (x0 + (i : ℝ) * h))]
      _ = _ := by simp [div_eq_mul_inv]
  have hsum_y : ∑ i ∈ Finset.range N, (x0 + ((i + 1 : ℕ) : ℝ) * h) =
      (N : ℝ) * (x0 + ((d - 1 : ℕ) : ℝ)) / 2 := by
    have hidx : ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
      have h1 : ∀ k : ℕ, ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
        intro k; induction k with
        | zero => simp
        | succ j ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      exact h1 N
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, hidx]
    have hA_eq : ((d - 1 : ℕ) : ℝ) = x0 + ((N : ℝ) + 1) * h := by
      dsimp only [x0, N, h]; unfold xVal
      have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
      have h2 : ((d - m - 2 : ℕ) : ℝ) + 1 = (d : ℝ) - 1 - (m : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
      rw [h1, h2]; ring
    rw [hA_eq]; ring
  have hsum_y_pos : 0 < ∑ i ∈ Finset.range N, (x0 + ((i + 1 : ℕ) : ℝ) * h) := by
    rw [hsum_y]; positivity
  have hCS : (N : ℝ) ^ 2 / (∑ i ∈ Finset.range N, (x0 + ((i + 1 : ℕ) : ℝ) * h)) ≤
      ∑ i ∈ Finset.range N, 1 / (x0 + ((i + 1 : ℕ) : ℝ) * h) := by
    rw [div_le_iff₀ hsum_y_pos]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun i => Real.sqrt (x0 + ((i + 1 : ℕ) : ℝ) * h))
      (fun i => 1 / Real.sqrt (x0 + ((i + 1 : ℕ) : ℝ) * h))
    have hL : ∑ i ∈ Finset.range N, Real.sqrt (x0 + ((i + 1 : ℕ) : ℝ) * h) *
        (1 / Real.sqrt (x0 + ((i + 1 : ℕ) : ℝ) * h)) = (N : ℝ) := by
      have : ∀ i ∈ Finset.range N, Real.sqrt (x0 + ((i + 1 : ℕ) : ℝ) * h) *
          (1 / Real.sqrt (x0 + ((i + 1 : ℕ) : ℝ) * h)) = 1 := by
        intro i _; have hp : 0 < Real.sqrt (x0 + ((i + 1 : ℕ) : ℝ) * h) := Real.sqrt_pos.mpr (by positivity)
        field_simp [ne_of_gt hp]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range]; simp
    have hR1 : ∑ i ∈ Finset.range N, Real.sqrt (x0 + ((i + 1 : ℕ) : ℝ) * h) ^ 2 =
        ∑ i ∈ Finset.range N, (x0 + ((i + 1 : ℕ) : ℝ) * h) :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (by positivity)
    have hR2 : ∑ i ∈ Finset.range N, (1 / Real.sqrt (x0 + ((i + 1 : ℕ) : ℝ) * h)) ^ 2 =
        ∑ i ∈ Finset.range N, 1 / (x0 + ((i + 1 : ℕ) : ℝ) * h) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    rw [hL, hR1, hR2] at hsq; linarith
  have hcomb : x0 * BStar d (m + 1) θ / ((d - m - 1 : ℕ) : ℝ) ≤ (N : ℝ) / (x0 + ((d - 1 : ℕ) : ℝ)) := by
    have hbm1_eq : ((d - m - 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by
      dsimp only [N]; have hn : d - m - 1 = d - m - 2 + 1 := by omega
      exact_mod_cast hn
    have hA_eq : ((d - 1 : ℕ) : ℝ) - x0 = ((N : ℝ) + 1) * h := by
      dsimp only [x0, N, h]; unfold xVal
      have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
      have h2 : ((d - m - 2 : ℕ) : ℝ) + 1 = (d : ℝ) - 1 - (m : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
      rw [h1, h2]; ring
    have hinner : (N : ℝ) / x0 - ∑ i ∈ Finset.range N, 1 / (x0 + ((i + 1 : ℕ) : ℝ) * h) ≤
        (N : ℝ) * (((d - 1 : ℕ) : ℝ) - x0) / (x0 * (x0 + ((d - 1 : ℕ) : ℝ))) := by
      have h1 : (N : ℝ) / x0 - (N : ℝ) ^ 2 / ((N : ℝ) * (x0 + ((d - 1 : ℕ) : ℝ)) / 2) =
          (N : ℝ) * (((d - 1 : ℕ) : ℝ) - x0) / (x0 * (x0 + ((d - 1 : ℕ) : ℝ))) := by
        field_simp [ne_of_gt hx0_pos, ne_of_gt hNr_pos, ne_of_gt (by positivity : 0 < x0 + ((d - 1 : ℕ) : ℝ))]
        ring
      rw [hsum_y] at hCS; linarith
    have hB_le : BStar d (m + 1) θ ≤
        (1 / h) * ((N : ℝ) * (((d - 1 : ℕ) : ℝ) - x0) / (x0 * (x0 + ((d - 1 : ℕ) : ℝ)))) :=
      le_trans hsum_le (mul_le_mul_of_nonneg_left hinner (by positivity))
    have hrhs_eq : x0 * ((1 / h) * ((N : ℝ) * (((d - 1 : ℕ) : ℝ) - x0) / (x0 * (x0 + ((d - 1 : ℕ) : ℝ))))) /
        ((d - m - 1 : ℕ) : ℝ) = (N : ℝ) / (x0 + ((d - 1 : ℕ) : ℝ)) := by
      rw [hbm1_eq, hA_eq]
      field_simp [ne_of_gt hx0_pos, ne_of_gt hh_pos, ne_of_gt (by positivity : 0 < (N : ℝ) + 1),
        ne_of_gt (by positivity : 0 < x0 + ((d - 1 : ℕ) : ℝ))]
    have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB_le (le_of_lt hx0_pos))
      (Nat.cast_nonneg (α := ℝ) (d - m - 1))
    linarith
  refine le_trans hcomb ?_
  unfold gap2XB
  have hdm2_pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdm1_ge : ((d - 2 : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have h1 : 1 ≤ ((d - 1 : ℕ) : ℝ) / ((d - 2 : ℕ) : ℝ) := (one_le_div hdm2_pos).mpr hdm1_ge
  have hrew : ((d - 1 : ℕ) : ℝ) * ((d - m - 2 : ℕ) : ℝ) / (((d - 2 : ℕ) : ℝ) * (x0 + ((d - 1 : ℕ) : ℝ))) =
      (((d - 1 : ℕ) : ℝ) / ((d - 2 : ℕ) : ℝ)) * ((N : ℝ) / (x0 + ((d - 1 : ℕ) : ℝ))) := by
    dsimp only [N]; rw [mul_div_mul_comm]
  rw [hrew]
  exact le_mul_of_one_le_left (by positivity) h1
theorem gap2_BStar_le_XB {d m : ℕ} {θ : ℝ}
    (hd4 : 4 ≤ d) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hθ1 : θ ≤ 1) (hx0_gt1 : 1 < xVal d m θ) :
    xVal d m θ * BStar d (m + 1) θ / ((d - m - 1 : ℕ) : ℝ) ≤ gap2XB d m (xVal d m θ) := by
  rcases le_or_gt θ 0 with hθ0 | hθ0
  · exact BStar_le_XB_of_theta_nonpos hd4 hm1 hm3 hθ0 hx0_gt1
  ·
    have hU := BStar_le_U_of_theta_nonneg (d := d) (le_of_lt hθ0) hθ1 (d - m - 2) (by omega) (by
      have h1 : d - 1 - (d - m - 2) - 1 = m := by omega
      rw [h1]; exact hx0_gt1)
    have hidx : d - 1 - (d - m - 2) = m + 1 := by omega
    rw [hidx] at hU
    set x0 : ℝ := xVal d m θ
    set x1 : ℝ := xVal d (m + 1) θ
    set h : ℝ := 1 - θ
    set s : ℝ := θ
    have hh0 : 0 ≤ h := sub_nonneg.mpr hθ1
    have hs0 : 0 ≤ s := le_of_lt hθ0
    have hsh : s + h = 1 := by dsimp only [s, h]; ring
    have hx0_pos : 0 < x0 := lt_trans zero_lt_one hx0_gt1
    have hx1_eq : x1 = x0 + h := by
      dsimp only [x0, x1, h]; unfold xVal; push_cast; ring
    have hx1_gt1 : 1 < x1 := by linarith
    have hbm1_eq : ((d - m - 1 : ℕ) : ℝ) = ((d - m - 2 : ℕ) : ℝ) + 1 := by
      have hn : d - m - 1 = d - m - 2 + 1 := by omega
      exact_mod_cast hn
    have hbm1_pos : (0 : ℝ) < ((d - m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hA_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hD_pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep1 : x0 * BStar d (m + 1) θ / ((d - m - 1 : ℕ) : ℝ) ≤
        ((d - m - 2 : ℕ) : ℝ) * x0 * (2 * x1 + h - 1) /
          (2 * x1 * (x1 - 1) * (x1 + ((d - 1 : ℕ) : ℝ) - 1)) := by
      have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU (le_of_lt hx0_pos)) (le_of_lt hbm1_pos)
      refine le_trans hmul ?_
      rw [hbm1_eq]
      have hne : ((d - m - 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]; exact le_rfl
    refine le_trans hstep1 ?_
    unfold gap2XB
    set m1 : ℝ := ((m - 1 : ℕ) : ℝ)
    set b2 : ℝ := ((d - m - 3 : ℕ) : ℝ)
    have hm1_nn : 0 ≤ m1 := Nat.cast_nonneg _
    have hb2_nn : 0 ≤ b2 := Nat.cast_nonneg _
    have hm_eq : (m : ℝ) = 1 + m1 := by
      dsimp only [m1]; have hn : m = 1 + (m - 1) := by omega
      exact_mod_cast hn
    have hbm1_m : ((d - m - 1 : ℕ) : ℝ) = 2 + b2 := by
      dsimp only [b2]; have hn : d - m - 1 = 2 + (d - m - 3) := by omega
      exact_mod_cast hn
    have hA_m : ((d - 1 : ℕ) : ℝ) = 3 + m1 + b2 := by
      dsimp only [m1, b2]; have hn : d - 1 = 3 + (m - 1) + (d - m - 3) := by omega
      exact_mod_cast hn
    have hD_m : ((d - 2 : ℕ) : ℝ) = 2 + m1 + b2 := by
      dsimp only [m1, b2]; have hn : d - 2 = 2 + (m - 1) + (d - m - 3) := by omega
      exact_mod_cast hn
    have hx0_m : x0 = (3 + m1 + b2) * (s + h) - (2 + b2) * h := by
      dsimp only [x0, s, h]; unfold xVal
      have hd1 : (d : ℝ) - 1 = 3 + m1 + b2 := by
        rw [← hA_m, Nat.cast_sub (by omega : 1 ≤ d)]; simp
      rw [hm_eq, hd1]; ring
    have hf3_pos : 0 < x1 + ((d - 1 : ℕ) : ℝ) - 1 := by linarith
    have hg2_pos : 0 < x0 + ((d - 1 : ℕ) : ℝ) := by positivity
    rw [← sub_nonneg]
    have hrew : ((d - 1 : ℕ) : ℝ) * ((d - m - 2 : ℕ) : ℝ) / (((d - 2 : ℕ) : ℝ) * (x0 + ((d - 1 : ℕ) : ℝ))) -
        ((d - m - 2 : ℕ) : ℝ) * x0 * (2 * x1 + h - 1) / (2 * x1 * (x1 - 1) * (x1 + ((d - 1 : ℕ) : ℝ) - 1)) =
        ((d - m - 2 : ℕ) : ℝ) *
          (2 * ((d - 1 : ℕ) : ℝ) * x1 * (x1 - 1) * (x1 + ((d - 1 : ℕ) : ℝ) - 1) -
            ((d - 2 : ℕ) : ℝ) * x0 * (2 * x1 + h - 1) * (x0 + ((d - 1 : ℕ) : ℝ))) /
          (2 * ((d - 2 : ℕ) : ℝ) * (x0 + ((d - 1 : ℕ) : ℝ)) * x1 * (x1 - 1) * (x1 + ((d - 1 : ℕ) : ℝ) - 1)) := by
      field_simp [ne_of_gt hD_pos, ne_of_gt hg2_pos, ne_of_gt (by linarith : 0 < x1),
        ne_of_gt (by linarith : 0 < x1 - 1), ne_of_gt hf3_pos]
    rw [hrew]
    have hden_pos : 0 < 2 * ((d - 2 : ℕ) : ℝ) * (x0 + ((d - 1 : ℕ) : ℝ)) * x1 * (x1 - 1) * (x1 + ((d - 1 : ℕ) : ℝ) - 1) := by
      have : 0 < x1 := by linarith
      have : 0 < x1 - 1 := by linarith
      positivity
    refine div_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (le_of_lt hden_pos)
    have hPXB : 2 * ((d - 1 : ℕ) : ℝ) * x1 * (x1 - 1) * (x1 + ((d - 1 : ℕ) : ℝ) - 1) -
        ((d - 2 : ℕ) : ℝ) * x0 * (2 * x1 + h - 1) * (x0 + ((d - 1 : ℕ) : ℝ)) =
        16 * h ^ 3 + 44 * s * h ^ 2 + 30 * s ^ 2 * h +
        4 * b2 * h ^ 3 + 24 * b2 * s * h ^ 2 + 28 * b2 * s ^ 2 * h +
        3 * b2 ^ 2 * s * h ^ 2 + 9 * b2 ^ 2 * s ^ 2 * h + b2 ^ 3 * s ^ 2 * h +
        32 * m1 * h ^ 3 + 82 * m1 * s * h ^ 2 + 52 * m1 * s ^ 2 * h +
        6 * m1 * b2 * h ^ 3 + 35 * m1 * b2 * s * h ^ 2 + 35 * m1 * b2 * s ^ 2 * h +
        3 * m1 * b2 ^ 2 * s * h ^ 2 + 6 * m1 * b2 ^ 2 * s ^ 2 * h +
        20 * m1 ^ 2 * h ^ 3 + 46 * m1 ^ 2 * s * h ^ 2 + 26 * m1 ^ 2 * s ^ 2 * h +
        2 * m1 ^ 2 * b2 * h ^ 3 + 11 * m1 ^ 2 * b2 * s * h ^ 2 + 9 * m1 ^ 2 * b2 * s ^ 2 * h +
        4 * m1 ^ 3 * h ^ 3 + 8 * m1 ^ 3 * s * h ^ 2 + 4 * m1 ^ 3 * s ^ 2 * h := by
      have hs_eq : s = 1 - h := by dsimp only [s, h]; ring
      rw [hx1_eq, hA_m, hD_m, hx0_m, hs_eq]; ring
    rw [hPXB]; positivity
lemma gap2_BStar2_le_XB {d m : ℕ} {θ : ℝ}
    (hd4 : 4 ≤ d) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hθ1 : θ ≤ 1) (hx1_gt1 : 1 < xVal d (m + 1) θ) :
    xVal d (m + 1) θ * BStar d (m + 2) θ / ((d - m - 2 : ℕ) : ℝ) ≤
      ((d - 1 : ℕ) : ℝ) * ((d - m - 3 : ℕ) : ℝ) / (((d - 2 : ℕ) : ℝ) * (xVal d (m + 1) θ + ((d - 1 : ℕ) : ℝ))) := by
  by_cases hb3 : d - m = 3
  · have hpred : m + 2 = d - 1 := by omega
    have hsub : d - m - 3 = 0 := by omega
    rw [hpred, BStar_pred, hsub]; simp
  · have hm4 : m + 1 + 3 ≤ d := by omega
    have h := gap2_BStar_le_XB (d := d) (m := m + 1) (θ := θ) hd4 (by omega) hm4 hθ1 hx1_gt1
    unfold gap2XB at h
    have h1 : d - (m + 1) - 1 = d - m - 2 := by omega
    have h2 : d - (m + 1) - 2 = d - m - 3 := by omega
    rw [h1, h2] at h; exact h
lemma gap2_Mcurv_le_rho {d m r1 r0 e : ℕ}
    (hd4 : 4 ≤ d) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hr1_gt : d - m < r1) (hr1e : r1 + e ≤ (d - 1) * (d - m)) :
    gap2Mcurv d m r1 r0 e ≤
      gap2RhoCurv d m (thetaShiftRat d m r1 r0 e) *
        (cCoeff d (m + 1) / xVal d (m + 1) (thetaShiftRat d m r1 r0 e)) := by
  set θ₀ := thetaShiftRat d m r1 r0 e
  set x₁ := xVal d (m + 1) θ₀
  set x₂ := xVal d (m + 2) θ₀
  have hθ0_le1 : θ₀ ≤ 1 := thetaShiftRat_le_one (by omega) hr1e
  have hx1_gt1 : 1 < x₁ := gap2_x1_gt_one hm3 hr1_gt hr1e
  have hx2_gt1 : 1 < x₂ := lt_of_lt_of_le hx1_gt1 (xVal_mono_k (by omega) hθ0_le1)
  have hB2 := gap2_BStar2_le_XB hd4 hm1 hm3 hθ0_le1 hx1_gt1
  have hx1_pos : 0 < x₁ := lt_trans zero_lt_one hx1_gt1
  have hb1_pos : (0 : ℝ) < ((d - (m + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb2_eq : (d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ) = ((d - m - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hB2_mul : BStar d (m + 2) θ₀ ≤
      (((d - 1 : ℕ) : ℝ) * ((d - m - 3 : ℕ) : ℝ) / (((d - 2 : ℕ) : ℝ) * (x₁ + ((d - 1 : ℕ) : ℝ)))) *
        (((d - m - 2 : ℕ) : ℝ) / x₁) := by
    have h1 := mul_le_mul_of_nonneg_right hB2 (div_nonneg (Nat.cast_nonneg (d - m - 2)) (le_of_lt hx1_pos))
    have hL : x₁ * BStar d (m + 2) θ₀ / ((d - m - 2 : ℕ) : ℝ) * (((d - m - 2 : ℕ) : ℝ) / x₁) =
        BStar d (m + 2) θ₀ := by
      have hb2_ne : ((d - m - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [ne_of_gt hx1_pos, hb2_ne]
    rwa [hL] at h1
  unfold gap2Mcurv gap2RhoCurv cCoeff; dsimp only
  rw [hb2_eq]
  have hfac : ((d - (m + 1) : ℕ) : ℝ) * x₂ *
      ((((d - 1 : ℕ) : ℝ) * ((d - m - 3 : ℕ) : ℝ) / (((d - 2 : ℕ) : ℝ) * (x₁ + ((d - 1 : ℕ) : ℝ)))) *
        (((d - m - 2 : ℕ) : ℝ) / x₁)) =
      ((d - m - 3 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) * x₂ / (((d - 2 : ℕ) : ℝ) * (x₁ + ((d - 1 : ℕ) : ℝ))) *
        (((d - (m + 1) : ℕ) : ℝ) * ((d - m - 2 : ℕ) : ℝ) / x₁) := by ring
  rw [← hfac]
  exact mul_le_mul_of_nonneg_left hB2_mul (mul_nonneg (le_of_lt hb1_pos) (by linarith))
end Lemma11_2

private lemma srH_eq_shiftRatH {d k a1 a0 ae : ℕ} (hd3 : 3 ≤ d) (hk : k < d) :
    (if a1 ≤ d - k then min (a0 : ℝ) ae else
      let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2) * ↑(d - k))
      let A := 5 * (a0 : ℝ) / (5 + ys)
      let β := 16 * ys / (16 * ys + 1)
      let R := if A + ae = 0 then 0 else A * ae * (A ^ 2 + 3 * A * ae + (ae : ℝ) ^ 2) / (A + ae) ^ 3
      (1 - β) * min A ae + β * R) = shiftRatH d k a1 a0 ae := by
  unfold shiftRatH shiftRatR shiftRatYs
  split_ifs with h1
  · rfl
  · have hden : 0 < ((d - 2 : ℕ) : ℝ) * ((d - k : ℕ) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have hnum : 0 ≤ (a1 : ℝ) - ((d - k : ℕ) : ℝ) := by
      have : ((d - k : ℕ) : ℝ) < (a1 : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith
    have hmax : max 0 (((a1 : ℝ) - ((d - k : ℕ) : ℝ)) / (((d - 2 : ℕ) : ℝ) * ((d - k : ℕ) : ℝ))) =
        ((a1 : ℝ) - ((d - k : ℕ) : ℝ)) / (((d - 2 : ℕ) : ℝ) * ((d - k : ℕ) : ℝ)) :=
      max_eq_right (div_nonneg hnum (le_of_lt hden))
    dsimp only
    rw [hmax]

private lemma th_eq_thetaShiftRat {d k a1 a0 ae : ℕ} (hd3 : 3 ≤ d) (hk : k < d) :
    (if k ≤ d - 2 then (((a1 : ℝ) +
      (if a1 ≤ d - k then min (a0 : ℝ) ae else
        let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2) * ↑(d - k))
        let A := 5 * (a0 : ℝ) / (5 + ys)
        let β := 16 * ys / (16 * ys + 1)
        let R := if A + ae = 0 then 0 else A * ae * (A ^ 2 + 3 * A * ae + (ae : ℝ) ^ 2) / (A + ae) ^ 3
        (1 - β) * min A ae + β * R)) / ↑(d - k) - k) / ↑(d - 1 - k) else 0) =
    thetaShiftRat d k a1 a0 ae := by
  unfold thetaShiftRat
  rw [srH_eq_shiftRatH hd3 hk]

private lemma thetaShiftRat_eq_inline (d m r1 r0 e : ℕ) (hd8 : 8 ≤ d) (hm3 : m + 3 ≤ d)
    (hr1 : r1 ≤ d - m) :
    (((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m) - m) / ↑(d - m - 1) = gap1Theta0 d m r1 r0 e := by
  unfold gap1Theta0 thetaShiftRat shiftRatH
  rw [if_pos (by omega : m ≤ d - 2), if_pos hr1]
  have h1 : d - 1 - m = d - m - 1 := by omega
  rw [h1]; push_cast; rfl

private lemma B1_eq_BStar (d m : ℕ) (θ : ℝ) :
    (∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (((j : ℝ) + θ * ((d : ℝ) - 1 - j)) * ((j : ℝ) + θ * ((d : ℝ) - 1 - j) - 1))) =
    BStar d (m + 1) θ := rfl

private lemma B1_eq_BStar_xVal (d m : ℕ) (θ : ℝ) :
    (∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xVal d j θ * (xVal d j θ - 1))) =
    BStar d (m + 1) θ := rfl

private lemma P1_eq_PFactor_xVal (d m : ℕ) (θ0 θW : ℝ) :
    (∏ j ∈ Finset.Ico (m + 1) (d - 1),
      xVal d j (max θ0 θW) * (xVal d j θ0 - 1) / (xVal d j θ0 * (xVal d j (max θ0 θW) - 1))) =
    PFactor d (m + 1) θ0 (max θ0 θW) := rfl

private lemma rR_eq_rRate_of (d k : ℕ) (hd2 : 2 ≤ d) (θ : ℝ) :
    ↑(d - k) * ((k : ℝ) + θ * ((d : ℝ) - 1 - k) - 1) - ↑(d - 2) = rRate d k θ := by
  unfold rRate xVal
  rw [Nat.cast_sub hd2]; simp

private lemma qR_eq_qRate (d k : ℕ) (θ : ℝ) :
    ↑(d - k - 1) * ((k : ℝ) + θ * ((d : ℝ) - 1 - k)) = qRate d k θ := rfl

private lemma xV_eq_xVal (d k : ℕ) (θ : ℝ) :
    (k : ℝ) + θ * ((d : ℝ) - 1 - k) = xVal d k θ := rfl

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_264127_R1.H2 := by
  intro h1 h2 h3 h4
  refine H2_shiftRat_of_gaps ?_ ?_
  · refine hgap1_of_static_A1_A4 ?_ ?_ ?_ ?_
    · intro d m r1 r0 e hd8 hm1 hm3 hr1 hr0 he hr1e hgt hb4 hu0
      have h := (h1 d m r1 r0 e hd8 hm1 hm3 hr1 hr0 he hr1e hgt).1 hb4
      dsimp only at h
      rw [thetaShiftRat_eq_inline d m r1 r0 e hd8 hm3 hr1] at h
      simp only [B1_eq_BStar] at h
      change xVal d (m + 1) (gap1Theta0 d m r1 r0 e) < ↑d / 4 + 1 → gap1Gam d m r1 r0 e ≤ 2 * (1 + ↑r1 / ↑(d - m)) / ↑d at h
      exact h hu0
    · intro d m r1 r0 e k hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmk hk3 hgam hmu
      have h := (h1 d m r1 r0 e hd8 hm1 hm3 hr1 hr0 he hr1e hgt).2.1 k hmk hk3
      dsimp only at h
      rw [thetaShiftRat_eq_inline d m r1 r0 e hd8 hm3 hr1] at h
      simp only [B1_eq_BStar] at h
      change gap1Gam d m r1 r0 e ≤ 2 * (1 + ↑r1 / ↑(d - m)) / ↑d →
        muRate d (k + 1) (gap1Theta0 d m r1 r0 e) < muRate d (k + 2) (gap1Theta0 d m r1 r0 e) →
        0 < gap1M d m r1 r0 e k at h
      exact h hgam hmu
    · intro d m r1 r0 e j hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmj hj4 hrr
      have h := (h1 d m r1 r0 e hd8 hm1 hm3 hr1 hr0 he hr1e hgt).2.2 j hmj hj4
      dsimp only at h
      rw [thetaShiftRat_eq_inline d m r1 r0 e hd8 hm3 hr1] at h
      have hd2 : 2 ≤ d := by omega
      simp only [rR_eq_rRate_of d _ hd2, qR_eq_qRate] at h
      change rRate d (j + 2) (gap1Theta0 d m r1 r0 e) < rRate d j (gap1ThetaW d m r1 r0 e) → _ at h
      exact h hrr
    · intro d m r1 r0 e k hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmk hk3 hgam hM hη hnt
      have h := h2 d m r1 r0 e k hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmk hk3
      dsimp only at h
      rw [thetaShiftRat_eq_inline d m r1 r0 e hd8 hm3 hr1] at h
      simp only [B1_eq_BStar] at h
      change gap1Gam d m r1 r0 e ≤ 2 * (1 + ↑r1 / ↑(d - m)) / ↑d →
        0 < gap1M d m r1 r0 e k → 0 < gap1Eta d m r1 r0 e k →
        ¬(gap1Eta d m r1 r0 e k ≤ xVal d k (gap1ThetaW d m r1 r0 e) ∧
          (gap1Eta d m r1 r0 e k / xVal d k (gap1ThetaW d m r1 r0 e) * gap1AlphaLB d m k ≤
              gap1M d m r1 r0 e k / xVal d (k + 2) (gap1Theta0 d m r1 r0 e) ∨
            gap1C d m r1 r0 e k ≤ 1 - gap1Eta d m r1 r0 e k / xVal d k (gap1ThetaW d m r1 r0 e))) →
        0 ≤ gap1TrueAlg d m r1 r0 e k at h
      exact h hgam hM hη hnt
  · intro d m r1 r0 e hd8 hm1 hm3 hr1_gt hr0 he hr1e a du w ha_sum hw_sum hvec c hc s hs
    let srH : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
      if a1 ≤ d - k then min (a0 : ℝ) ae else
        let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2) * ↑(d - k))
        let A := 5 * (a0 : ℝ) / (5 + ys)
        let β := 16 * ys / (16 * ys + 1)
        let R := if A + ae = 0 then 0 else A * ae * (A ^ 2 + 3 * A * ae + (ae : ℝ) ^ 2) / (A + ae) ^ 3
        (1 - β) * min A ae + β * R
    let th : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
      if k ≤ d - 2 then (((a1 : ℝ) + srH k a1 a0 ae) / ↑(d - k) - k) / ↑(d - 1 - k) else 0
    have hsr : ∀ k a1 a0 ae, k < d → srH k a1 a0 ae = shiftRatH d k a1 a0 ae :=
      fun k a1 a0 ae hk => srH_eq_shiftRatH (by omega) hk
    have hth : ∀ k a1 a0 ae, k < d → th k a1 a0 ae = thetaShiftRat d k a1 a0 ae :=
      fun k a1 a0 ae hk => th_eq_thetaShiftRat (by omega) hk
    have hdual_of : ∀ α : ℝ,
        (∀ (a du w : Fin (d - m) → ℕ), (∑ r, a r = r1) → (∑ r, w r = e) →
          (∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1)) →
          -α ≤ ∑ r, (a r : ℝ) * (th m r1 r0 e - th (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r))) →
        -α ≤ ∑ r : Fin (d - m), (a r : ℝ) * (thetaShiftRat d m r1 r0 e -
          thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) := by
      intro α hD
      have hD0 := hD a du w ha_sum hw_sum hvec
      refine le_trans hD0 (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
      rw [hth m r1 r0 e (by omega), hth (m + 1) _ _ _ (by omega)]
    have hC1_eq : (↑(d - (m + 1)) : ℝ) * ↑(d - 1 - (m + 1)) = cCoeff d (m + 1) := by
      unfold cCoeff
      rw [Nat.cast_sub (by omega : m + 1 ≤ d - 1), Nat.cast_sub (by omega : 1 ≤ d)]
      push_cast; ring
    obtain ⟨α, hα0, hdual, hP1, hP2⟩ : ∃ α : ℝ, 0 ≤ α ∧
        (-α ≤ ∑ r : Fin (d - m), (a r : ℝ) * (thetaShiftRat d m r1 r0 e -
          thetaShiftRat d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r))) ∧
        0 ≤ gap2Q0 d m r1 r0 e c - α * (gap2Mlin d m r1 r0 e c +
          (1 - 1 / xVal d (m + 1) (thetaShiftRat d m r1 r0 e)) * gap2Mcurv d m r1 r0 e) ∧
        0 ≤ shiftRatH d m r1 r0 e + gap2Q0 d m r1 r0 e c -
          α * (gap2Mlin d m r1 r0 e c + gap2Mcurv d m r1 r0 e) := by
      rcases le_total ((5 + (((r1 : ℝ) - ↑(d - m)) / (↑(d - 2) * ↑(d - m)))) * e) (5 * r0) with hge | hle
      · have hbranch_raw : ∃ α : ℝ, 0 ≤ α ∧
            (∀ (a du w : Fin (d - m) → ℕ), (∑ r, a r = r1) → (∑ r, w r = e) →
              (∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1)) →
              -α ≤ ∑ r, (a r : ℝ) * (th m r1 r0 e - th (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r))) ∧
            (∀ c, c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e →
              let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ) + θ * ((d : ℝ) - 1 - k)
              let θ0 := th m r1 r0 e; let θW := th m (r1 + c) (r0 + d - 2 - c) (e - c)
              let H0 := srH m r1 r0 e; let μ0 := ↑(d - m) * xV m θ0; let μW := ↑(d - m) * xV m θW
              let x1 := xV (m + 1) θ0; let C1 := (↑(d - (m + 1)) : ℝ) * ↑(d - 1 - (m + 1))
              let B1 := ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))
              let P1 := ∏ j ∈ Finset.Ico (m + 1) (d - 1), xV j (max θ0 θW) * (xV j θ0 - 1) / (xV j θ0 * (xV j (max θ0 θW) - 1))
              let Q0 := H0 * ↑(d - m) - (r0 - H0) * max 0 (μW - μ0) / (xV m θ0 - 1) - r0 * max μ0 μW * (1 - P1)
              let Mlin := max 0 (max μ0 μW - ↑(d - (m + 1)) * x1 - 1) * B1 + C1 / x1
              let Mc := ↑(d - m - 3) * ↑(d - 1) * xV (m + 2) θ0 / (↑(d - 2) * (x1 + ↑(d - 1))) * (C1 / x1)
              α * (Mlin + (1 - 1 / x1) * Mc) ≤ Q0 ∧ α * (Mlin + Mc) ≤ H0 + Q0) :=
          h3 d m r1 r0 e hd8 hm1 hm3 hr1_gt hr0 he hr1e hge
        obtain ⟨α, hα0, hD, hP⟩ := hbranch_raw
        refine ⟨α, hα0, hdual_of α hD, ?_⟩
        have hP_inst := hP c hc
        dsimp only at hP_inst
        rw [hsr m r1 r0 e (by omega), hth m r1 r0 e (by omega),
            hth m (r1 + c) (r0 + d - 2 - c) (e - c) (by omega)] at hP_inst
        simp only [xV_eq_xVal, B1_eq_BStar_xVal, P1_eq_PFactor_xVal] at hP_inst
        rw [hC1_eq] at hP_inst
        change α * (gap2Mlin d m r1 r0 e c + (1 - 1 / xVal d (m + 1) (thetaShiftRat d m r1 r0 e)) *
              (gap2RhoCurv d m (thetaShiftRat d m r1 r0 e) * (cCoeff d (m + 1) / xVal d (m + 1) (thetaShiftRat d m r1 r0 e)))) ≤
              gap2Q0 d m r1 r0 e c ∧
            α * (gap2Mlin d m r1 r0 e c +
              gap2RhoCurv d m (thetaShiftRat d m r1 r0 e) * (cCoeff d (m + 1) / xVal d (m + 1) (thetaShiftRat d m r1 r0 e))) ≤
              shiftRatH d m r1 r0 e + gap2Q0 d m r1 r0 e c at hP_inst
        obtain ⟨hP1_ub, hP2_ub⟩ := hP_inst
        have hMcurv := gap2_Mcurv_le_rho (r0 := r0) (by omega) hm1 hm3 hr1_gt hr1e
        have hx1_gt1 := gap2_x1_gt_one (r0 := r0) hm3 hr1_gt hr1e
        have hom_nn : 0 ≤ 1 - 1 / xVal d (m + 1) (thetaShiftRat d m r1 r0 e) := by
          have hx1_pos : 0 < xVal d (m + 1) (thetaShiftRat d m r1 r0 e) := by linarith
          have : 1 / xVal d (m + 1) (thetaShiftRat d m r1 r0 e) ≤ 1 := (div_le_one hx1_pos).mpr (le_of_lt hx1_gt1)
          linarith
        refine ⟨?_, ?_⟩
        · have h1 := mul_le_mul_of_nonneg_left hMcurv hom_nn
          have h2 := mul_le_mul_of_nonneg_left (add_le_add_left h1 (gap2Mlin d m r1 r0 e c)) hα0
          linarith
        · have h2 := mul_le_mul_of_nonneg_left (add_le_add_left hMcurv (gap2Mlin d m r1 r0 e c)) hα0
          linarith
      · have hbranch_raw : ∃ α : ℝ, 0 ≤ α ∧
            (∀ (a du w : Fin (d - m) → ℕ), (∑ r, a r = r1) → (∑ r, w r = e) →
              (∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1)) →
              -α ≤ ∑ r, (a r : ℝ) * (th m r1 r0 e - th (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r))) ∧
            (∀ c, c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e →
              let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ) + θ * ((d : ℝ) - 1 - k)
              let θ0 := th m r1 r0 e; let θW := th m (r1 + c) (r0 + d - 2 - c) (e - c)
              let H0 := srH m r1 r0 e; let μ0 := ↑(d - m) * xV m θ0; let μW := ↑(d - m) * xV m θW
              let x1 := xV (m + 1) θ0; let C1 := (↑(d - (m + 1)) : ℝ) * ↑(d - 1 - (m + 1))
              let B1 := ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))
              let P1 := ∏ j ∈ Finset.Ico (m + 1) (d - 1), xV j (max θ0 θW) * (xV j θ0 - 1) / (xV j θ0 * (xV j (max θ0 θW) - 1))
              let Q0 := H0 * ↑(d - m) - (r0 - H0) * max 0 (μW - μ0) / (xV m θ0 - 1) - r0 * max μ0 μW * (1 - P1)
              let Mlin := max 0 (max μ0 μW - ↑(d - (m + 1)) * x1 - 1) * B1 + C1 / x1
              let Mc := ↑(d - (m + 1)) * xV (m + 2) θ0 *
                ∑ j ∈ Finset.Ico (m + 2) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))
              α * (Mlin + (1 - 1 / x1) * Mc) ≤ Q0 ∧ α * (Mlin + Mc) ≤ H0 + Q0) :=
          h4 d m r1 r0 e hd8 hm1 hm3 hr1_gt hr0 he hr1e hle
        obtain ⟨α, hα0, hD, hP⟩ := hbranch_raw
        refine ⟨α, hα0, hdual_of α hD, ?_⟩
        have hP_inst := hP c hc
        dsimp only at hP_inst
        rw [hsr m r1 r0 e (by omega), hth m r1 r0 e (by omega),
            hth m (r1 + c) (r0 + d - 2 - c) (e - c) (by omega)] at hP_inst
        simp only [xV_eq_xVal, B1_eq_BStar_xVal, P1_eq_PFactor_xVal] at hP_inst
        rw [hC1_eq] at hP_inst
        change α * (gap2Mlin d m r1 r0 e c + (1 - 1 / xVal d (m + 1) (thetaShiftRat d m r1 r0 e)) *
              gap2Mcurv d m r1 r0 e) ≤ gap2Q0 d m r1 r0 e c ∧
            α * (gap2Mlin d m r1 r0 e c + gap2Mcurv d m r1 r0 e) ≤
              shiftRatH d m r1 r0 e + gap2Q0 d m r1 r0 e c at hP_inst
        obtain ⟨hP1_ub, hP2_ub⟩ := hP_inst
        exact ⟨by linarith, by linarith⟩
    exact modelD_clause4_of_quad hd8 hm1 hm3 hr1_gt hr0 he hr1e a du w ha_sum hw_sum hvec c hc
      (-α) (by linarith) hdual (gap2_quad_of_P1_P2 hm3 hr1_gt hr1e hP1 hP2) hs

end OMA.R_mo_264127_R1_H2_R1
