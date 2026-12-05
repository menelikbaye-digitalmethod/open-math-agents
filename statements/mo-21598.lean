import Mathlib

/-!
# The horn torus as a quotient of the ordinary torus

Source: https://mathoverflow.net/questions/21598

Write three-dimensional space as ℂ × ℝ, with the second coordinate the axis of
revolution. The horn torus is obtained by rotating a unit circle tangent to
that axis. It is homeomorphic to the ordinary torus with the circle over
the point -1 of the first factor collapsed to one point.
-/

namespace OMA.S_mo_21598

abbrev UnitCircle := {z : ℂ // ‖z‖ = 1}
abbrev Horn := {p : ℂ × ℝ // (‖p.1‖ - 1) ^ 2 + p.2 ^ 2 = 1}

def collapse : Setoid (UnitCircle × UnitCircle) where
  r p q := p.1 = q.1 ∧ (p.1.1.re = -1 ∨ p.2 = q.2)
  iseqv :=
    ⟨fun _ => ⟨rfl, Or.inr rfl⟩,
      fun {_p _q} h => ⟨h.1.symm, h.2.elim (fun h' => Or.inl (h.1 ▸ h')) (Or.inr ∘ Eq.symm)⟩,
      fun {_p _q _r} h k =>
        ⟨h.1.trans k.1, h.2.elim Or.inl (fun hp =>
          k.2.elim (fun hq => Or.inl (h.1.symm ▸ hq)) (fun hq => Or.inr (hp.trans hq)))⟩⟩

theorem main : Nonempty (Quotient collapse ≃ₜ Horn) := by
  sorry

end OMA.S_mo_21598
