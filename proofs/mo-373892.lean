import OMAStatements.S_mo_373892
import Mathlib

open Filter Topology OMA.S_mo_373892
open scoped ContDiff
namespace PullExample
private def g : Fin 2 → P → ℝ := ![Prod.fst, Prod.snd]
private def f (t : ℝ) : P := (t*t,0)
private def s : Fin 2 → ℝ → ℝ := ![fun _ => 0, id]
private def r : Fin 2 → P → ℝ := ![fun z => -z.2, Prod.fst]
private theorem rel (y : P) : RelationAt g r y := by
  constructor
  · intro j; fin_cases j <;> simp [r] <;> fun_prop
  · filter_upwards with z
    simp [Fin.sum_univ_two, g, r] <;> ring
private theorem fibers (x : ℝ) : FiberZero g f s x := by
  refine ⟨1, fun _ => x⁻¹, fun _ => r, fun _ => rel _, ?_⟩
  intro j
  fin_cases j <;> simp [g,f,s,r] <;> by_cases h : x = 0 <;> simp [h]
private theorem axis {b : Fin 2 → P → ℝ} (hb : RelationAt g b (f 0)) : b 1 (f 0) = 0 := by
  let v : ℝ → P := fun t => (0,t)
  have hv : ContDiff ℝ ∞ v := by dsimp [v]; fun_prop
  have hv0 : v 0 = f 0 := by simp [v,f]
  have he := (hv.continuous.continuousAt (x := 0)).tendsto
  rw [hv0] at he
  have hE := he.eventually hb.2
  have hEq : (fun t => b 1 (v t) * t) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hE] with t ht
    simpa [g,v, Fin.sum_univ_two] using ht
  have hD : DifferentiableAt ℝ (fun t => b 1 (v t)) 0 := by
    apply DifferentiableAt.comp (g := b 1) (f := v)
    · rw [hv0]; exact (hb.1 1).differentiableAt (by simp)
    · exact hv.differentiable (by simp) 0
  have hz := (hD.hasDerivAt.mul (hasDerivAt_id 0)).congr_of_eventuallyEq hEq.symm
  have hu := hz.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simpa [hv0] using hu
private theorem flat {b : Fin 2 → P → ℝ} (hb : RelationAt g b (f 0)) : HasDerivAt (fun t => b 1 (f t)) 0 0 := by
  have hf : HasDerivAt f (0 : P) 0 := by
    change HasDerivAt (fun x : ℝ => (x*x,(0:ℝ))) ((0:ℝ),(0:ℝ)) 0
    have h := ((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id 0)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    simpa using h
  have hd := ((hb.1 1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hf
  simpa [Function.comp_def] using hd

theorem bad : ¬ GermZero g f s 0 := by
  rintro ⟨n,a,b,h,he⟩
  have hd (i : Fin n) : HasDerivAt (fun t => a i t * b i 1 (f t)) 0 0 := by
    simpa [axis (h i).2] using (((h i).1.differentiableAt (by simp)).hasDerivAt.fun_mul (flat (h i).2))
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)
  have hh := hs.congr_of_eventuallyEq (he 1)
  have hh' := hh.unique (hasDerivAt_id (0 : ℝ))
  simp at hh'
end PullExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373892.main) := by
  intro H
  apply PullExample.bad
  apply H
  · intro j; fin_cases j <;> simp [PullExample.g] <;> fun_prop
  · unfold PullExample.f; fun_prop
  · intro j; fin_cases j <;> simp [PullExample.s] <;> fun_prop
  · exact PullExample.fibers
