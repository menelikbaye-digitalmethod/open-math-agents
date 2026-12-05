import OMAStatements.S_mo_212624
import Mathlib
open OMA.S_mo_212624
private theorem contL {f g : ℝ → ℝ} (hf : Continuous (deriv f)) (hg : Continuous (deriv g)) {p : ℝ → ℝ × ℝ} (hp : Continuous p) : Continuous (L f g p) := by
  unfold L
  apply Continuous.prodMk <;> apply intervalIntegral.continuous_primitive <;> intro a b <;> apply Continuous.intervalIntegrable <;> fun_prop
private theorem addL {f g : ℝ → ℝ} (hf : Continuous (deriv f)) (hg : Continuous (deriv g)) {p q : ℝ → ℝ × ℝ} (hp : Continuous p) (hq : Continuous q) : L f g (p+q) = L f g p + L f g q := by
  funext t
  apply Prod.ext <;> simp only [L, Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> rw [← intervalIntegral.integral_add] <;> first | (apply intervalIntegral.integral_congr; intro s _; dsimp; ring) | (apply Continuous.intervalIntegrable; fun_prop)
theorem OMA.solution : type_of% @OMA.S_mo_212624.main := by
  intro f g x y hf hg _ hbase hzero hode
  let P : ℕ → Profile := fun n t => (x n t,y n t)
  have df := hf.differentiable (by norm_num)
  have dg := hg.differentiable (by norm_num)
  have cf := hf.continuous_deriv (by norm_num)
  have cg := hg.continuous_deriv (by norm_num)
  let a : Profile := fun t => (f t,1-f t)
  have ha : P 0 = a := by funext t; exact Prod.ext (hbase t).1 (hbase t).2
  have ca : Continuous a := hf.continuous.prodMk (continuous_const.sub hf.continuous)
  have cp (n) : Continuous (P n) := by
    cases n with
    | zero => rwa [ha]
    | succ n => exact Continuous.prodMk (continuous_iff_continuousAt.mpr fun t => (hode n t).1.continuousAt) (continuous_iff_continuousAt.mpr fun t => (hode n t).2.continuousAt)
  have step (n) : P (n+1) = b f g + L f g (P n) := by
    have cx : Continuous (x n) := continuous_fst.comp (cp n)
    have cy : Continuous (y n) := continuous_snd.comp (cp n)
    funext t
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => ((hode n s).1.add (dg s).hasDerivAt).congr_deriv (by ring : _ = 2 * deriv f s * x n s + deriv g s * (x n s + y n s))) ((((continuous_const.mul cf).mul cx).add (cg.mul (cx.add cy))).intervalIntegrable _ _)
    have J := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => ((hode n s).2.add (df s).hasDerivAt).congr_deriv (by ring : _ = 2 * deriv g s * y n s + deriv f s * (x n s + y n s))) ((((continuous_const.mul cg).mul cy).add (cf.mul (cx.add cy))).intervalIntegrable _ _)
    apply Prod.ext <;> simp only [P,b,L, Pi.add_apply, Prod.fst_add, Prod.snd_add] at H J ⊢ <;> linarith [(hzero (n+1)).1,(hzero (n+1)).2]
  have aux (n) (p : Profile) (hp : Continuous p) : Continuous ((L f g)^[n] p) := by
    induction n with
    | zero => exact hp
    | succ n ih => rw [Function.iterate_succ_apply']; exact contL cf cg ih
  have cb : Continuous (b f g) := (continuous_const.sub (hg.continuous.sub continuous_const)).prodMk (hf.continuous.sub continuous_const).neg
  have cs (n : ℕ) : Continuous (∑ k ∈ Finset.range n, (L f g)^[k] (b f g)) := by
    induction n with
    | zero => rw [Finset.range_zero, Finset.sum_empty]; exact continuous_const
    | succ n ih => rw [Finset.sum_range_succ]; exact ih.add (aux n _ cb)
  have sumL (n) : L f g (∑ k ∈ Finset.range n, (L f g)^[k] (b f g)) = ∑ k ∈ Finset.range n, (L f g)^[k+1] (b f g) := by
    induction n with
    | zero => ext t <;> simp [L]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun k => (L f g)^[k+1] (b f g)), addL cf cg (cs n) (aux n _ cb), ih, Function.iterate_succ_apply' (L f g) n]
  have eqn (n) : P n = (L f g)^[n] a + ∑ k ∈ Finset.range n, (L f g)^[k] (b f g) := by
    induction n with
    | zero => simpa using ha
    | succ n ih => rw [step, ih, addL cf cg (aux n _ ca) (cs n), sumL, Function.iterate_succ_apply' (L f g) n a, Finset.sum_range_succ']; simp only [Function.iterate_zero_apply]; abel
  exact fun n t => congrFun (eqn n) t
