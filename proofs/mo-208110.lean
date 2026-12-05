import OMAStatements.S_mo_208110
import Mathlib

open OMA.S_mo_208110

private noncomputable def mid : Cut := ⟨1/2, by constructor <;> norm_num⟩
private noncomputable def extra (b : Bit) : Cut := if b = 0 then ⟨1, by simp⟩ else mid
private noncomputable def mask (g : Bit × Bit) (t : Time) := g.1 + pulse (extra g.2) t

private theorem extra_pulse (b : Bit) (t : Time) : pulse (extra b) t = b * pulse mid t := by
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  rcases hb with rfl | rfl
  · rw [extra, if_pos rfl, zero_mul]
    exact if_neg (not_le.mpr t.property.2)
  · rw [extra, if_neg (by decide : (1 : Bit) ≠ 0), one_mul]

private noncomputable def act (g : Bit × Bit) (x : Sphere) : Sphere :=
  ⟨fun t => mask g t + x.val t, by
    obtain ⟨n,b,u,hu⟩ := x.property
    refine ⟨n+1,g.1+b,Fin.snoc u (extra g.2), ?_⟩
    funext t
    simp [hu, mask, trace, Fin.sum_univ_castSucc]
    abel⟩

theorem OMA.solution : type_of% @OMA.S_mo_208110.main := by
  refine ⟨act, ?_, ?_, ?_, ?_⟩
  · intro g
    apply continuous_iSup_dom.mpr
    intro n
    apply continuous_iSup_dom.mpr
    intro b
    apply continuous_coinduced_dom.mpr
    have hc : Continuous (chart (n+1) (g.1+b)) := by
      apply continuous_iSup_rng (i := n+1)
      apply continuous_iSup_rng (i := g.1+b)
      exact continuous_coinduced_rng
    have hs : Continuous (fun u : Fin n → Cut => Fin.snoc (α := fun _ => Cut) u (extra g.2)) := by
      apply continuous_pi
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using (continuous_const : Continuous (fun _ : Fin n → Cut => extra g.2))
      · simpa using (continuous_apply j : Continuous (fun u : Fin n → Cut => u j))
    convert hc.comp hs using 1
    funext u
    apply Subtype.ext
    funext t
    simp [act, mask, chart, trace, Fin.sum_univ_castSucc]
    abel
  · intro x
    apply Subtype.ext
    funext t
    simp [act, mask, extra_pulse]
  · intro g h x
    apply Subtype.ext
    funext t
    simp [act, mask, extra_pulse, add_mul]
    abel
  · intro g x hx
    have hz (t : Time) : g.1 + g.2 * pulse mid t = 0 := by
      have hh := congrArg (fun y : Sphere => y.val t) hx
      change mask g t + x.val t = x.val t at hh
      rw [mask, extra_pulse] at hh
      exact add_right_cancel (hh.trans (zero_add _).symm)
    have h1 := hz ⟨0, by constructor <;> norm_num⟩
    have h2 := hz ⟨1/2, by constructor <;> norm_num⟩
    norm_num [pulse, mid] at h1 h2
    exact Prod.ext h1 (by simpa [h1] using h2)
