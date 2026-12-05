import OMAStatements.S_mo_248187

namespace OMA.R_mo_248187_R1
open OMA.S_mo_248187
open MeasureTheory Filter
open scoped Topology
def H1 : Prop := ∀ a : ℝ, Tendsto (fun t : ℝ => ∫ x : ℝ, osc t a x) atTop (𝓝 (∫ x : ℝ, model a x))
def H2 : Prop := ∀ a : ℝ, (∫ x : ℝ, model a x) = ∫ y in (-1:ℝ)..1, Complex.exp ((Complex.I * a)*y)
def H3 : Prop := ∀ a : ℝ, (∫ y in (-1:ℝ)..1, Complex.exp ((Complex.I * a)*y)) = ((2*Real.sinc a : ℝ) : ℂ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_248187.main := by
  intro H R E a
  simpa only [R a, E a] using H a

end OMA.R_mo_248187_R1
