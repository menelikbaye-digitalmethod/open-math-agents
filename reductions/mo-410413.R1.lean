import OMAStatements.S_mo_410413

/-! Isolate the one-dimensional normal form from the differential recovery
in the original time variable. In the forward implication the same clock is
used for every component, independently of the size of the finite jet. -/
namespace OMA.R_mo_410413_R1

open OMA.S_mo_410413 Set

/-- The noncritical height is ±t. At an interior minimum the signed square
root of g−min(g) gives the increasing coordinate t. -/
def H1 : Prop := ∀ g : ℝ → ℝ, (∀ s ∈ ray, positiveSecond g s) →
  ∃ (J : Set ℝ) (w : ℝ → ℝ) (e : OpenPartialHomeomorph ℝ ℝ),
    Convex ℝ J ∧ clock J w e ∧ height J (g ∘ e)

/-- Pulling a component with slope w*v through the inverse clock divides the
slope by w, and its second derivative is v' divided by w. -/
def H2 : Prop := ∀ (J : Set ℝ) (w : ℝ → ℝ) (e : OpenPartialHomeomorph ℝ ℝ),
  clock J w e → ∀ g v : ℝ → ℝ,
  (∀ t ∈ J, HasDerivAt g (w t*v t) t ∧ ∃ a : ℝ, 0 < a ∧ HasDerivAt v a t) →
  ∀ s ∈ ray, positiveSecond (g ∘ e.symm) s

theorem main : H1 → H2 → type_of% @OMA.S_mo_410413.main := by
  intro normalize recover f n
  constructor
  · rintro ⟨inner, h, hh, curves⟩
    obtain ⟨J,w,e,convex,clk,shape⟩ := normalize (profile f 0 ∘ h) (curves 0 (Nat.zero_le n))
    have bij : BijOn e J ray := by simpa [clk.1, clk.2.1] using e.bijOn
    refine ⟨inner, J, h ∘ e, w, e, convex, hh.comp bij, shape, clk, ?_⟩
    intro k hk
    let G := profile f k ∘ h
    refine ⟨deriv G ∘ e, ?_⟩
    intro t ht
    obtain ⟨a,b,ha,hb,hbpos⟩ := curves k hk (e t) (bij.mapsTo ht)
    obtain ⟨hw,he⟩ := clk.2.2.2.1 t ht
    constructor
    · have h₁ := ha.comp t he
      change HasDerivAt (G ∘ e) (w t * deriv G (e t)) t
      have ha' : deriv G (e t) = a := ha.deriv
      simpa [ha', mul_comm] using h₁
    · exact ⟨b*w t, mul_pos hbpos hw, hb.comp t he⟩
  · rintro ⟨inner,J,σ,w,e,_,bij,_,clk,slopes⟩
    have inverse : BijOn e.symm ray J := by simpa [clk.1, clk.2.1] using e.symm.bijOn
    refine ⟨inner, σ ∘ e.symm, bij.comp inverse, ?_⟩
    intro k hk
    obtain ⟨v,hv⟩ := slopes k hk
    exact recover J w e clk (profile f k ∘ σ) v hv

end OMA.R_mo_410413_R1
