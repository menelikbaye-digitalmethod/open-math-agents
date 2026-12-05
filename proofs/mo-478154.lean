-- Credit: @zhibuzhibu
import OMAStatements.S_mo_478154

open Filter Topology
open scoped ContDiff

namespace OMA.Work

-- Taking one partial derivative lowers local regularity by one.
lemma partial_deriv_contDiffAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n m : ℕ∞ω} {f : ℝ × ℝ → F} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ n f x) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m
      (fun p : ℝ × ℝ => deriv (fun s : ℝ => f (p.1, s)) p.2) x := by
  have hj : ContDiffAt ℝ n
      (fun q : (ℝ × ℝ) × ℝ => f (q.1.1, q.2)) (x, x.2) :=
    hf.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)) (x, x.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hd : ContDiffAt ℝ m
      (fun p : ℝ × ℝ => fderiv ℝ (fun s : ℝ => f (p.1, s)) p.2) x :=
    hj.fderiv contDiffAt_snd hmn
  exact hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_478154.main := by
  intro d expP v w h
  let f : ℝ × ℝ → OMA.S_mo_478154.E d :=
    fun p => expP (p.1 • (Real.cos p.2 • v + Real.sin p.2 • w))
  have hp : ContDiffAt ℝ 3
      (fun p : ℝ × ℝ => p.1 • (Real.cos p.2 • v + Real.sin p.2 • w))
      (0, 0) := by
    fun_prop
  have hf : ContDiffAt ℝ 3 f (0, 0) := by
    have he : ContDiffAt ℝ 3 expP
        ((0 : ℝ) • (Real.cos 0 • v + Real.sin 0 • w)) := by
      simpa only [zero_smul] using h
    exact he.comp (0, 0) hp
  have h1 : ContDiffAt ℝ 2
      (fun p : ℝ × ℝ => deriv (fun s : ℝ => f (p.1, s)) p.2) (0, 0) :=
    OMA.Work.partial_deriv_contDiffAt hf (by norm_num)
  have h2 : ContDiffAt ℝ 1
      (fun p : ℝ × ℝ => deriv (fun s : ℝ =>
        deriv (fun u : ℝ => f (p.1, u)) s) p.2) (0, 0) :=
    OMA.Work.partial_deriv_contDiffAt h1 (by norm_num)
  have hg : ContDiffAt ℝ 1
      (fun t : ℝ => deriv (deriv (fun s : ℝ => f (t, s))) 0) 0 :=
    h2.comp (f := fun t : ℝ => (t, (0 : ℝ))) 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hz : deriv (deriv (fun s : ℝ => f (0, s))) 0 = 0 := by
    simp [f]
  simpa only [hz, sub_zero, f] using hg.differentiableAt_one.isBigO_sub
