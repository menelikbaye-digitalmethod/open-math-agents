import Mathlib.Data.Real.Basic

/-!
# Trapping light rays with segment mirrors

Joseph O'Rourke asks whether a finite family of disjoint mirrors can trap
every direction from a point source. We state the conjectured negative
answer. The source specifies open reflecting segments with disjoint closures.
Here their endpoints are transparent. A ray travelling along a mirror keeps
its direction. Both faces obey the same specular reflection law.

Source (Joseph O'Rourke, CC BY-SA): https://mathoverflow.net/questions/286155
Related formulation: https://topp.openproblem.net/p31
Credit: @vbasport
-/

namespace OMA.S_mo_286155

abbrev Point := ℝ × ℝ

structure Mirror where
  startPoint : Point
  endPoint : Point
  nondegenerate : startPoint ≠ endPoint

structure Ray where
  origin : Point
  direction : Point

noncomputable def advance (p v : Point) (t : ℝ) : Point :=
  (p.1 + t * v.1, p.2 + t * v.2)

noncomputable def Mirror.tangent (m : Mirror) : Point :=
  (m.endPoint.1 - m.startPoint.1, m.endPoint.2 - m.startPoint.2)

def Mirror.closedSegment (m : Mirror) : Set Point :=
  {p | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ p = advance m.startPoint m.tangent s}

def Mirror.reflectingSegment (m : Mirror) : Set Point :=
  {p | ∃ s : ℝ, 0 < s ∧ s < 1 ∧ p = advance m.startPoint m.tangent s}

noncomputable def dot (u v : Point) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Twice the projection onto the mirror tangent minus the incoming vector. -/
noncomputable def reflected (m : Mirror) (v : Point) : Point :=
  let e := m.tangent
  let k := 2 * dot v e / dot e e
  (k * e.1 - v.1, k * e.2 - v.2)

/-- A transverse meeting with the relative interior of a mirror at positive time. -/
def Hit (r : Ray) (m : Mirror) (t : ℝ) : Prop :=
  0 < t ∧ advance r.origin r.direction t ∈ m.reflectingSegment ∧
    r.direction.1 * m.tangent.2 ≠ r.direction.2 * m.tangent.1

/-- A finite sequence of first-hit reflections followed by an unobstructed
nonzero half-line. Since all mirrors are bounded, this last leg goes to
infinity. Positive hit times exclude the contact just left by the ray. -/
inductive Escapes {n : ℕ} (mirrors : Fin n → Mirror) : Ray → Prop where
  | free (r : Ray) (moving : r.direction ≠ (0, 0))
      (clear : ∀ i t, ¬ Hit r (mirrors i) t) : Escapes mirrors r
  | bounce (r : Ray) (i : Fin n) (t : ℝ) (hit : Hit r (mirrors i) t)
      (firstHit : ∀ j u, u < t → ¬ Hit r (mirrors j) u)
      (outgoing : Escapes mirrors
        ⟨advance r.origin r.direction t, reflected (mirrors i) r.direction⟩) :
      Escapes mirrors r

/-- For any valid mirror configuration and source, some emitted ray escapes. -/
theorem main : ∀ (n : ℕ) (mirrors : Fin n → Mirror) (source : Point),
    (∀ i j, i ≠ j → Disjoint (mirrors i).closedSegment (mirrors j).closedSegment) →
    (∀ i, source ∉ (mirrors i).closedSegment) →
    ∃ direction : Point, direction ≠ (0, 0) ∧ Escapes mirrors ⟨source, direction⟩ := by
  sorry

end OMA.S_mo_286155
