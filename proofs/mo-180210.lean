import OMAStatements.S_mo_180210
import Mathlib
open OMA.S_mo_180210 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_180210.main := by
  have hb (F H : ℝ → ℝ) (p : Plane) : bracket (F ∘ Prod.snd) (H ∘ Prod.snd) p = 0 := by
    simp [bracket]
  refine ⟨?_, ?_, fun p => Real.exp_ne_zero _, fun t p => ⟨rfl,rfl⟩, ?_, ?_, hb, id, contDiff_id, hb id, ?_⟩
  · intro t p h
    have ht := congrArg Prod.fst h
    change t + p.1 = p.1 at ht
    linarith
  · let f := fun z : ℝ × Plane => (act z.1 z.2,z.2)
    let g := fun z : Plane × Plane => (z.1.1-z.2.1,z.2)
    have hf : Continuous f := by dsimp [f, act]; fun_prop
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hl : Function.LeftInverse g f := by intro z; simp [g,f,act]
    refine ⟨hl.isEmbedding hg hf, ?_⟩
    have he : Set.range f = {z : Plane × Plane | z.1.2 = z.2.2} := by
      ext z
      constructor
      · rintro ⟨a,rfl⟩; rfl
      · intro h
        exact ⟨g z, by ext <;> simp_all [f,g,act]⟩
    change IsClosed (Set.range f)
    rw [he]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro p
    simp [mu, density, Real.deriv_exp]
  · intro p q
    constructor
    · intro h; exact ⟨q.1-p.1, Prod.ext (sub_add_cancel _ _) h⟩
    · rintro ⟨t,rfl⟩; rfl
  · rintro ⟨A,hA,h⟩
    have he : (fun x : ℝ => A (Real.exp x)) = id := by
      funext x
      exact (h (0,x)).symm
    have ht := (hA.continuous.tendsto 0).comp Real.tendsto_exp_atBot
    change Tendsto (fun x : ℝ => A (Real.exp x)) atBot (𝓝 (A 0)) at ht
    rw [he] at ht
    exact not_tendsto_atBot_of_tendsto_nhds ht tendsto_id
