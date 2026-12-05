import OMAStatements.S_mo_482060
import Mathlib

open OMA.S_mo_482060 MeasureTheory ProbabilityTheory

private lemma diffusion (t w : ℝ) : HasDerivAt (F t) (V (F t w)) w := by
  have h := (((hasDerivAt_id w).pow 2).sub_const t).div_const 2
  have he : (F t) = fun x => (id x, ((id ^ 2) x - t) / 2) := rfl
  rw [he]
  convert (hasDerivAt_id w).prodMk h using 1 <;> simp [F, V, id] <;> ring

private lemma drift (t w : ℝ) : deriv (fun u => F u w) t + (1 / 2 : ℝ) • deriv (deriv (F t)) w = 0 := by
  have ht : HasDerivAt (fun u => F u w) ((0, -1 / 2) : ℝ × ℝ) t := by
    convert (hasDerivAt_const t w).prodMk (((hasDerivAt_id t).const_sub (w^2)).div_const 2) using 1 <;> norm_num [F, id]
  have hd : deriv (F t) = fun z => (1, z) := funext fun z => (diffusion t z).deriv
  have hdd : deriv (fun z : ℝ => ((1 : ℝ), z)) w = (0, 1) := ((hasDerivAt_const w (1 : ℝ)).prodMk (hasDerivAt_id w)).deriv
  rw [ht.deriv, hd, hdd]
  ext <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_482060.main := by
  refine ⟨?_, ?_, ?_, ?_, fun t w => ⟨diffusion t w, drift t w⟩, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro p q
    simpa [V, Prod.dist_eq] using (le_max_left (dist p.1 q.1) (dist p.2 q.2))
  · simp [curve, Prod.ext_iff]
  · intro s
    have he : F 0 = curve := by funext x; simp [F, curve]
    simpa [he] using diffusion 0 s
  · unfold Function.uncurry F
    fun_prop
  · intro Ω _ P _ W hW
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
    constructor
    · simp [hω, F, curve]
    · intro t ht hm
      obtain ⟨s, hs⟩ := hm
      have h₁ : s = W t ω := congrArg Prod.fst hs
      have h₂ : s^2 / 2 = ((W t ω)^2 - (t : ℝ)) / 2 := congrArg Prod.snd hs
      rw [h₁] at h₂
      have hp : 0 < (t : ℝ) := ht
      linarith
