import OMAStatements.S_mo_346559
import Mathlib
open OMA.S_mo_346559 Filter Topology
open scoped ContDiff
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346559.main) := by
 intro H
 obtain ⟨F,hF,h0,ht⟩ := H Prod.snd (by simp [descends,rot]) contDiff_snd.contDiffOn differentiable_snd.differentiableOn
 let t : ℕ → ℂ := fun n => Complex.ofReal (1 / ((n:ℝ)+1))
 have rad (n : ℕ) (z : ℂ) : radius (t n) z = 1 := by simp only [radius,t,Complex.ofReal_im,mul_zero,zero_mul,Real.exp_zero]
 have lim : Tendsto t atTop (𝓝 0) := by simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).ofReal
 have ev : ∀ᶠ n in atTop, t n ∈ Metric.ball (0:ℂ) 1 := lim.eventually (Metric.ball_mem_nhds _ one_pos)
 have eqs : ∀ᶠ n in atTop, F (t n,(0,(-(1/2):ℂ))) = F (t n,(0,(1/2:ℂ))) := by
  filter_upwards [ev] with n hn
  obtain ⟨hd,hh,hb⟩ := ht _ hn
  simp only [interiorFiber,closedFiber,rad] at hh hb
  have nr : ‖rot (t n)‖ = 1 := by rw [rot,Complex.norm_exp]; simp only [Complex.mul_I_re,Complex.mul_im,Complex.ofReal_im,t,mul_zero,zero_mul,add_zero,neg_zero,Real.exp_zero]
  have step (w : ℂ) (hw : ‖w‖ < 1) : F (t n,(0,rot (t n)*w)) = F (t n,(0,w)) := by
   let v := rot (t n)*w
   have hv : ‖v‖ < 1 := by simpa [v,norm_mul,nr] using hw
   have hol : Differentiable ℂ (fun z : ℂ => F (t n,(z,v))) := by
    intro z
    have ho : IsOpen {p : P | ‖p.2‖ < 1} := isOpen_lt continuous_snd.norm continuous_const
    have hh1 := hh.differentiableAt (ho.mem_nhds (show (z,v) ∈ _ from hv))
    have hh2 : DifferentiableAt ℂ (fun x : ℂ => (x,v)) z := by fun_prop
    have key := hh1.comp z hh2
    exact key
   have bd : Bornology.IsBounded (Set.range (fun z : ℂ => F (t n,(z,v)))) := hb.subset (by rintro _ ⟨z,rfl⟩; exact ⟨(z,v),hv.le,rfl⟩)
   exact (hol.apply_eq_apply_of_bounded bd 0 1).trans (by simpa [v] using (hd 0 w (by rw [rad]; exact hw.le)).1)
  have it (k : ℕ) : F (t n,(0,rot (t n)^k * (1/2))) = F (t n,(0,1/2)) := by
   induction k with
   | zero => simp
   | succ k ih => rw [pow_succ',mul_assoc]; exact (step _ (by norm_num [norm_mul,norm_pow,nr])).trans ih
  have powr : rot (t n)^(n+1) = -1 := by
   rw [rot, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
   congr 1
   dsimp only [t]
   push_cast
   have ne : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by positivity : (n:ℝ)+1 ≠ 0)
   field_simp
   <;> ring
  have it' := it (n+1)
  rw [powr,neg_one_mul] at it'
  exact it'
 have conv (w : ℂ) (hw : ‖w‖ ≤ 1) : Tendsto (fun n => F (t n,(0,w))) atTop (𝓝 w) := by
  have hw0 : (0,w) ∈ closedFiber 0 := by simpa [closedFiber,radius] using hw
  have hx : (0,(0,w)) ∈ total := ⟨Metric.mem_ball_self one_pos,hw0⟩
  have hh := hF.continuousOn _ hx
  have hh' : F (0,(0,w)) = w := h0 (0,w) hw0
  have pairLim : Tendsto (fun n => (t n,((0:ℂ),w))) atTop (𝓝 (0,(0,w))) := lim.prodMk_nhds tendsto_const_nhds
  have incl (n : ℕ) (hn : t n ∈ Metric.ball 0 1) : (t n,(0,w)) ∈ total := ⟨hn,by simpa [closedFiber,rad] using hw⟩
  have fin := hh.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨pairLim,ev.mono incl⟩)
  rwa [hh'] at fin
 have bad := tendsto_nhds_unique ((conv _ (by norm_num : ‖(-(1/2):ℂ)‖ ≤ 1)).congr' eqs) (conv _ (by norm_num : ‖(1/2:ℂ)‖ ≤ 1))
 norm_num at bad
