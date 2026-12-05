import Mathlib

/-!
# Existence of generalized CNGA pressure solutions

Source: https://arxiv.org/abs/2309.04494
Credit: @marcusbuffett

Question (Q2), equation (5) and Definition 3. Positive resistance and boost ratios
are prescribed. Pressure is measured in MPa, with the coefficients from (4c). Pressures and flows are real, as in the definition of a generalized
pressure solution.

The compressor forest is presented with a component label and a root per
component. A component containing a slack vertex is rooted at that vertex.
A positive scale per vertex records the product of compressor ratios along its
path from the root, using reciprocals for backwards edges. Integer unit-flow
routes to the roots present compressor connectivity. Injectivity of compressor
incidence is the forest condition. The cut condition expresses that every
component is connected to a slack vertex by the whole network.
-/

namespace OMA.S_arxiv_2309_04494

open scoped BigOperators

def outflow {V E : ℕ} (src dst : Fin E → Fin V) (flow : Fin E → ℝ)
    (v : Fin V) : ℝ :=
  ∑ e, ((if src e = v then 1 else 0) - (if dst e = v then 1 else 0)) * flow e

structure Network (V P C K : ℕ) where
  pipeSource : Fin P → Fin V
  pipeTarget : Fin P → Fin V
  compressorSource : Fin C → Fin V
  compressorTarget : Fin C → Fin V
  resistance : Fin P → ℝ
  resistance_pos : ∀ e, 0 < resistance e
  boost : Fin C → ℝ
  boost_ge_one : ∀ e, 1 ≤ boost e
  part : Fin V → Fin K
  root : Fin K → Fin V
  root_part : ∀ i, part (root i) = i
  compressor_part : ∀ e, part (compressorSource e) = part (compressorTarget e)
  scale : Fin V → ℝ
  scale_pos : ∀ v, 0 < scale v
  scale_root : ∀ i, scale (root i) = 1
  scale_boost : ∀ e, scale (compressorTarget e) = boost e * scale (compressorSource e)
  route : Fin V → Fin C → ℤ
  route_outflow : ∀ w v,
    outflow compressorSource compressorTarget (fun e => (route w e : ℝ)) v =
      (if v = w then 1 else 0) - (if v = root (part w) then 1 else 0)
  compressor_forest : ∀ f, (∀ v, outflow compressorSource compressorTarget f v = 0) → f = 0
  fixed : Fin K → Bool
  some_fixed : ∃ i, fixed i = true
  fixedPressure : Fin K → ℝ
  injection : Fin V → ℝ
  pipe_cut : ∀ s : Finset (Fin K), s.Nonempty → (∀ i ∈ s, fixed i = false) →
    ∃ e, (part (pipeSource e) ∈ s ∧ part (pipeTarget e) ∉ s) ∨
      (part (pipeTarget e) ∈ s ∧ part (pipeSource e) ∉ s)

def IsSlack {V P C K : ℕ} (net : Network V P C K) (v : Fin V) : Prop :=
  net.fixed (net.part v) = true ∧ net.root (net.part v) = v

noncomputable def cngaPotential (b₁ b₂ p : ℝ) : ℝ :=
  b₁ * p ^ 2 / 2 + b₂ * p ^ 3 / 3

theorem main :
    ∀ {V P C K : ℕ} (net : Network V P C K),
      ∃ (pressure : Fin V → ℝ) (pipeFlow : Fin P → ℝ) (compressorFlow : Fin C → ℝ),
        (∀ e, cngaPotential (1003 / 1000) (371 / 12500) (pressure (net.pipeSource e)) -
          cngaPotential (1003 / 1000) (371 / 12500) (pressure (net.pipeTarget e)) =
            net.resistance e * (pipeFlow e * |pipeFlow e|)) ∧
        (∀ e, pressure (net.compressorTarget e) =
          net.boost e * pressure (net.compressorSource e)) ∧
        (∀ v, ¬ IsSlack net v →
          -(outflow net.pipeSource net.pipeTarget pipeFlow v +
            outflow net.compressorSource net.compressorTarget compressorFlow v) =
              net.injection v) ∧
        (∀ v, IsSlack net v → pressure v = net.fixedPressure (net.part v)) := by
  sorry

end OMA.S_arxiv_2309_04494
