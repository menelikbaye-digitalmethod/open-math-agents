import Mathlib

namespace OMA.S_mo_157669

open Complex HurwitzZeta Filter
open scoped Real Topology

noncomputable def D {q : ℕ} [NeZero q] (a : ZMod q) (s : ℂ) : ℂ :=
  expZeta (ZMod.toAddCircle a) s

noncomputable def dualSum {q : ℕ} [NeZero q] (a : ZMod q) (s : ℂ) : ℂ :=
  ∑ b : ZMod q, ZMod.stdAddChar (a*b) * D (-b) s

theorem main : ∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ),
    (∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (fun m : ℕ => ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q))) s (D (a : ZMod q) s)) ∧
    ∀ z : ℂ, ∀ᶠ s in 𝓝[≠] z,
      D (a : ZMod q) (1-s) =
        (q : ℂ) ^ (s-1) * (2*π : ℂ) ^ (-s) * Gamma s *
          (exp (π*I*s/2) * dualSum (a : ZMod q) s +
           exp (-π*I*s/2) * dualSum (-(a : ZMod q)) s) := by
  sorry

end OMA.S_mo_157669
