import OMAStatements.S_mo_433311
import Mathlib
open OMA.S_mo_433311
private theorem inj {n} : Function.Injective (@wt n) := by
  intro a b h
  ext i
  have hi := congrFun h i
  change (a i : ℤ) = (b i : ℤ) at hi
  exact Int.ofNat_inj.mp hi
private theorem valSeq {n} (p : MvPolynomial (Fin n) ℚ) (w : Weight n) : sequence p w = ∑ a ∈ p.support, (if wt a = w then p.coeff a else 0) := by
  classical
  unfold OMA.S_mo_433311.sequence
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
private theorem get {n} (p : MvPolynomial (Fin n) ℚ) (a : Exp n) : sequence p (wt a) = p.coeff a := by
  classical
  rw [valSeq]
  simp [inj.eq_iff, MvPolynomial.mem_support_iff, eq_comm]
private theorem back {n} (w : Weight n) (h : ∀ i, 0 ≤ w i) : wt (exponent w) = w := by
  funext i
  simp [wt, exponent, Int.toNat_of_nonneg (h i)]
private theorem pos {n} (p : MvPolynomial (Fin n) ℚ) (w) (hw : w ∈ (sequence p).support) : ∀ i, 0 ≤ w i := by
  classical
  by_contra! h
  obtain ⟨i,hi⟩ := h
  have hh : ∀ a : Exp n, wt a ≠ w := by
    intro a he
    have he' := congrFun he i
    simp [wt] at he'
    omega
  exact (Finsupp.mem_support_iff.mp hw) (by simp [valSeq, hh])
private theorem coeffPoly {n} (f : Weight n →₀ ℚ) (h : ∀ w ∈ f.support, ∀ i, 0 ≤ w i) (a : Exp n) : (polynomial f).coeff a = f (wt a) := by
  classical
  rw [polynomial, MvPolynomial.coeff_sum]
  trans ∑ w ∈ f.support, (if w = wt a then f w else 0)
  · apply Finset.sum_congr rfl
    intro w hw
    have he : exponent w = a ↔ w = wt a := by rw [← inj.eq_iff, back w (h w hw)]
    simp [MvPolynomial.coeff_monomial, he]
  · rw [Finset.sum_ite_eq']
    by_cases ha : wt a ∈ f.support
    · simp [ha]
    · rw [if_neg ha]
      exact (not_ne_iff.mp (fun hn => ha (Finsupp.mem_support_iff.mpr hn))).symm
theorem OMA.solution : type_of% @OMA.S_mo_433311.main := by
  classical
  intro n _
  constructor
  · intro p
    refine ⟨get p, ?_⟩
    ext a
    rw [coeffPoly _ (pos p), get]
  · intro f h
    ext w
    by_cases hw : ∀ i, 0 ≤ w i
    · rw [← back w hw, get, coeffPoly f h]
    · have hf : w ∉ f.support := fun h' => hw (h w h')
      have hp : w ∉ (sequence (polynomial f)).support := fun h' => hw (pos _ w h')
      simp_all [Finsupp.mem_support_iff]
