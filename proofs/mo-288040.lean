import OMAStatements.S_mo_288040
import Mathlib
open MeasureTheory Set OMA.S_mo_288040
open scoped ENNReal
namespace Work
variable {m : ℕ}
noncomputable def e : Fin (m+1) → ℝ := Pi.single 0 1
noncomputable def t (p : E m) := (∑ j, p.2 j) - p.1
noncomputable def f (p : E m) : E m := (Real.cosh (t p), fun j => p.2 j + p.1 * e j)
noncomputable def a (p : E m) := ((∑ j, p.2 j) - Real.arcosh p.1)/2
noncomputable def g (p : E m) : E m := (a p, fun j => p.2 j - a p * e j)
lemma es : ∑ j, (e (m:=m) j) = (1:ℝ) := by simp [e, Pi.single_apply]
end Work
open Work
theorem OMA.solution : type_of% @OMA.S_mo_288040.main := by
  intro m hm
  refine ⟨{p | 0 < t p}, {p | 1 < p.1}, isOpen_lt continuous_const (by unfold t; fun_prop), isOpen_lt continuous_const continuous_fst, fun p h => lt_trans zero_lt_one h, ?_, f, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold hyperVol
    have hv : volume (univ : Set (Fin (m+1) → ℝ)) = ∞ := by simp [volume_pi, Measure.pi_univ, Real.volume_univ]
    apply top_unique
    apply le_trans _ (setLIntegral_le_lintegral (Ioo (1:ℝ) 2) _)
    rw [show (⊤ : ℝ≥0∞) = ∫⁻ y in Ioo (1:ℝ) 2, (⊤ : ℝ≥0∞) by simp [Real.volume_Ioo]]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy
    have hh : {x : Fin (m+1) → ℝ | (y,x) ∈ {p : E m | 1 < p.1}} = univ := by ext; simp [hy.1]
    have hy0 : 0 < y := lt_trans zero_lt_one hy.1
    change ⊤ ≤ ENNReal.ofReal (1/y^(m+2)) * volume _
    simp_all
  · unfold f t; fun_prop
  · intro p hp
    have ha := (Real.contDiffAt_arcosh (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) hp).comp p (contDiffAt_fst (𝕜 := ℝ))
    apply ContDiffAt.contDiffWithinAt
    unfold g a; fun_prop
  · intro p hp; exact Real.one_lt_cosh.mpr (ne_of_gt hp)
  · intro p hp
    change 0 < (∑ j, (p.2 j - a p * e j)) - a p
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, es]; unfold a
    linarith [Real.arcosh_pos hp]
  · intro p hp
    have ha : a (f p) = p.1 := by simp [a,f,Real.arcosh_cosh (show 0 ≤ t p from le_of_lt hp), Finset.sum_add_distrib, ← Finset.mul_sum, es]; unfold t; ring
    apply Prod.ext
    · exact ha
    · funext j; change p.2 j + p.1 * e j - a (f p) * e j = _; rw [ha]; ring
  · intro p hp
    apply Prod.ext
    · change Real.cosh ((∑ j, (p.2 j - a p * e j)) - a p) = p.1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, es]; unfold a
      convert Real.cosh_arcosh (le_of_lt hp) using 2 <;> ring
    · funext j; change p.2 j - a p * e j + a p * e j = _; ring
  · intro p hp i
    let b := axis m i
    let k := t b
    let h := fun j => b.2 j + b.1 * e j
    have eqn : (fun s : ℝ => f (p + s • b)) = fun s => (Real.cosh (t p + s*k), fun j => (f p).2 j + s*h j) := by
      funext s; apply Prod.ext
      · change Real.cosh _ = Real.cosh _; congr 1; change (∑ j, (p.2 j + s*b.2 j)) - (p.1 + s*b.1) = _; rw [Finset.sum_add_distrib, ← Finset.mul_sum]; unfold k t; ring
      · funext j; change p.2 j + s*b.2 j + (p.1+s*b.1)*e j = _; unfold f h; ring
    have hd : HasDerivAt (fun s : ℝ => f (p+s • b)) (Real.sinh (t p)*k,h) 0 := by
      rw [eqn]; apply HasDerivAt.prodMk
      · simpa [Function.comp_def,mul_comm] using (Real.hasDerivAt_cosh (t p + 0*k)).comp 0 ((hasDerivAt_id 0).mul_const k |>.const_add (t p))
      · apply hasDerivAt_pi.mpr; intro j; simpa using ((hasDerivAt_id (0:ℝ)).mul_const (h j) |>.const_add ((f p).2 j))
    dsimp only
    change (deriv (fun s : ℝ => f (p+s • b)) 0).1^2 + (∑ j, ((deriv (fun s : ℝ => f (p+s • b)) 0).2 j)^2) = (Real.cosh (t p))^2
    rw [hd.deriv]
    cases i <;> simp [b,k,h,axis,e,t,Pi.single_apply,ite_pow] <;> linarith [Real.cosh_sq_sub_sinh_sq ((∑ j, p.2 j) - p.1)]
