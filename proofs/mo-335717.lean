import OMAStatements.S_mo_335717
import Mathlib

open OMA.S_mo_335717

theorem OMA.solution : type_of% @OMA.S_mo_335717.main := by
  intro f
  have height (p : Curve f) : Real.sqrt ‖f p.1.1‖ = ‖p.1.2‖ := by
    rw [← p.property, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  constructor
  · ext w
    constructor
    · rintro ⟨p, rfl⟩
      exact (height p).symm
    · intro hw
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (f w.1) (n := 2) (by decide)
      let p : Curve f := ⟨(w.1,y),hy⟩
      refine ⟨p, Prod.ext rfl ?_⟩
      exact (height p).symm.trans hw.symm
  constructor
  · intro x hx
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (f x) (n := 2) (by decide)
    let p : Curve f := ⟨(x,y),hy⟩
    let q : Curve f := ⟨(x,-y),by simpa using hy⟩
    refine ⟨p,q,rfl,rfl,?_,?_,?_⟩
    · intro h
      have he : y = -y := congrArg (fun r : Curve f => r.1.2) h
      have hz : (2 : ℂ) * y = 0 := by linear_combination he
      have h0 := (mul_eq_zero.mp hz).resolve_left (by norm_num)
      exact hx (by simp [← hy,h0])
    · simp [visual,p,q]
    · intro r hr
      have he : r.1.2 ^ 2 = y ^ 2 := by rw [r.property, hr, hy]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
      · exact Or.inl (Subtype.ext (Prod.ext hr h))
      · exact Or.inr (Subtype.ext (Prod.ext hr h))
  · intro x hx
    refine ⟨⟨(x,0), by simpa using hx.symm⟩, rfl, ?_⟩
    intro p hp
    apply Subtype.ext
    apply Prod.ext hp
    have h := p.property
    rw [hp, hx] at h
    simpa using h
