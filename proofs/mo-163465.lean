import OMAStatements.S_mo_163465

/-!
Proof. Write `I = ∫_{x ≥ t} x dP` and `m = E X > 0`; since `X ≥ 0` a.e., `0 ≤ I ≤ m`.
For `0 ≤ a < t` and `x ≥ t` we have `x (t-a)² ≤ t (x-a)²` (the difference vanishes at `x = t` and
is increasing for `x ≥ t`), so `I ≤ t E(X-a)² / (t-a)²`. For `b > t` and `x < t` we have
`x ≤ t (x-b)² / (b-t)²` (`(b-x)² ≥ (b-t)²`, and the right side is nonnegative), so
`m - I = ∫_{x < t} x dP ≤ t E(X-b)² / (b-t)²`. Dividing by `m` gives the three claims.
-/

namespace OMA.S_mo_163465

open MeasureTheory

theorem sq_int (P : Measure ℝ) (hx : Integrable (fun x : ℝ => x) P)
    (hx2 : Integrable (fun x : ℝ => x ^ 2) P) [IsFiniteMeasure P] (c : ℝ) :
    Integrable (fun x : ℝ => (x - c) ^ 2) P := by
  have := (hx2.sub (hx.const_mul (2 * c))).add (integrable_const (c ^ 2))
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]; ring

end OMA.S_mo_163465

open MeasureTheory OMA.S_mo_163465 in
theorem OMA.solution : type_of% @OMA.S_mo_163465.main := by
  intro P _ hpos hx hx2 hm t ht
  set m := mean P with hmdef
  set I := ∫ x in Set.Ici t, x ∂P with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ici (fun x hx => le_trans ht hx)
  have hIm : I ≤ m := setIntegral_le_integral hx hpos
  have hshare : tailShare P t = I / m := rfl
  refine ⟨⟨by rw [hshare]; positivity, by rw [hshare, div_le_one hm]; exact hIm⟩, ?_, ?_⟩
  · intro a ha hat
    have hta : 0 < t - a := by linarith
    have hS := sq_int P hx hx2 a
    have h1 : I ≤ ∫ x in Set.Ici t, t * (x - a) ^ 2 / (t - a) ^ 2 ∂P := by
      apply setIntegral_mono_on hx.integrableOn
        ((hS.const_mul t).div_const _).integrableOn measurableSet_Ici
      intro x hxt
      have hxt' : t ≤ x := hxt
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hxt') (sub_nonneg.2 hxt'), mul_nonneg ha (sub_nonneg.2 hxt'), hat]
    have h2 : ∫ x in Set.Ici t, t * (x - a) ^ 2 / (t - a) ^ 2 ∂P ≤
        ∫ x, t * (x - a) ^ 2 / (t - a) ^ 2 ∂P :=
      setIntegral_le_integral ((hS.const_mul t).div_const _)
        (Filter.Eventually.of_forall fun x => by positivity)
    have h3 : ∫ x, t * (x - a) ^ 2 / (t - a) ^ 2 ∂P = t * secondAbout P a / (t - a) ^ 2 := by
      rw [integral_div, integral_const_mul]; rfl
    rw [hshare, div_le_div_iff₀ hm (by positivity)]
    have := le_trans h1 (le_trans h2 (le_of_eq h3))
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  · intro b htb
    have hbt : 0 < b - t := by linarith
    have hS := sq_int P hx hx2 b
    have hsplit : I + ∫ x in (Set.Ici t)ᶜ, x ∂P = m := integral_add_compl measurableSet_Ici hx
    have h1 : ∫ x in (Set.Ici t)ᶜ, x ∂P ≤ ∫ x in (Set.Ici t)ᶜ, t * (x - b) ^ 2 / (b - t) ^ 2 ∂P := by
      apply setIntegral_mono_on hx.integrableOn
        ((hS.const_mul t).div_const _).integrableOn measurableSet_Ici.compl
      intro x hxt
      have hxt' : x < t := by simpa using hxt
      rw [le_div_iff₀ (by positivity)]
      rcases le_or_gt 0 x with hx0 | hx0
      · have : (b - t) ^ 2 ≤ (x - b) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this ht]
      · nlinarith [sq_nonneg (b - t), sq_nonneg (x - b), mul_nonneg ht (sq_nonneg (x - b))]
    have h2 : ∫ x in (Set.Ici t)ᶜ, t * (x - b) ^ 2 / (b - t) ^ 2 ∂P ≤
        ∫ x, t * (x - b) ^ 2 / (b - t) ^ 2 ∂P :=
      setIntegral_le_integral ((hS.const_mul t).div_const _)
        (Filter.Eventually.of_forall fun x => by positivity)
    have h3 : ∫ x, t * (x - b) ^ 2 / (b - t) ^ 2 ∂P = t * secondAbout P b / (b - t) ^ 2 := by
      rw [integral_div, integral_const_mul]; rfl
    have key : m - I ≤ t * secondAbout P b / (b - t) ^ 2 := by linarith
    rw [hshare, le_div_iff₀ hm]
    have hm' : t * secondAbout P b / ((b - t) ^ 2 * m) * m = t * secondAbout P b / (b - t) ^ 2 := by
      field_simp
    rw [sub_mul, one_mul, hm']
    linarith
