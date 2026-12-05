import Mathlib

/-!
# Are the quadruples abcd and dcba projectively equivalent in every projective plane?

Source: https://mathoverflow.net/questions/468552 (Taras Banakh, 7 April 2024).

In a projective plane over a field, for any four distinct points `a, b, c, d` on a line `L`
there is a line projectivity `L → L` sending `a, b, c, d` to `d, c, b, a` respectively.
The question asks whether this stays true in an arbitrary projective plane, not necessarily
Pappian or Desarguesian.

Definitions, as the asker gives them:
* A line perspectivity between lines `L` and `Λ` is the central projection with a centre `o`
  lying on neither line: a point `x` of `L` goes to the unique point of `Λ` on the line
  through `o` and `x`.
* A line projectivity is a finite composition of line perspectivities.

Formalization:
* The plane is Mathlib's `Configuration.ProjectivePlane P L` (points `P`, lines `L`, incidence
  `p ∈ l`): any two distinct points lie on a unique line `mkLine`, any two distinct lines meet
  in a unique point `mkPoint`, and there are points in general position. No finiteness and no
  Desargues or Pappus condition is assumed.
* `persp o hl hl'` is the perspectivity with centre `o` from the points of `l` to the points of
  `l'`, as a function `{p // p ∈ l} → {p // p ∈ l'}`. For `x` on `l` we have `o ≠ x` (as `o` is
  not on `l`), so the line `mkLine` through `o` and `x` exists; it differs from `l'` because it
  contains `o`, so its intersection point `mkPoint` with `l'` exists.
* `IsProjectivity f` says that `f` is a composition of one or more perspectivities (between
  possibly different lines), built inductively: every perspectivity is a projectivity, and
  composing a projectivity `l → l'` with a projectivity `l' → l''` gives one `l → l''`.
* `main` states the affirmative answer: in every projective plane, for every line `l` and any
  four distinct points `a, b, c, d` on `l`, some projectivity `f` from `l` to itself sends
  `a, b, c, d` to `d, c, b, a`.
-/

namespace OMA.S_mo_468552

universe u v

/-- The perspectivity with centre `o` (on neither `l` nor `l'`) from line `l` to line `l'`:
the point `x` of `l` goes to the intersection of `l'` with the line through `o` and `x`. -/
noncomputable def persp {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    (o : P) {l l' : L} (hl : o ∉ l) (hl' : o ∉ l') (x : {p : P // p ∈ l}) : {p : P // p ∈ l'} :=
  have hox : o ≠ x.1 := fun h => hl (h ▸ x.2)
  have hne : l' ≠ Configuration.HasLines.mkLine hox := fun h =>
    hl' (h ▸ (Configuration.HasLines.mkLine_ax hox).1)
  ⟨Configuration.HasPoints.mkPoint hne, (Configuration.HasPoints.mkPoint_ax hne).1⟩

/-- A projectivity from line `l` to line `l'` is a finite (nonempty) composition of
perspectivities. -/
inductive IsProjectivity {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] :
    {l l' : L} → ({p : P // p ∈ l} → {p : P // p ∈ l'}) → Prop
  | of_persp {l l' : L} (o : P) (hl : o ∉ l) (hl' : o ∉ l') : IsProjectivity (persp o hl hl')
  | comp {l l' l'' : L} {f : {p : P // p ∈ l} → {p : P // p ∈ l'}}
      {g : {p : P // p ∈ l'} → {p : P // p ∈ l''}} :
      IsProjectivity f → IsProjectivity g → IsProjectivity (g ∘ f)

/-- In every projective plane, four distinct points `a, b, c, d` of a line `l` can be sent to
`d, c, b, a` by a projectivity from `l` to itself. -/
theorem main : ∀ (P : Type u) (L : Type v) [Membership P L] [Configuration.ProjectivePlane P L]
    (l : L) (a b c d : P) (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hd : d ∈ l),
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∃ f : {p : P // p ∈ l} → {p : P // p ∈ l}, IsProjectivity f ∧
      f ⟨a, ha⟩ = ⟨d, hd⟩ ∧ f ⟨b, hb⟩ = ⟨c, hc⟩ ∧ f ⟨c, hc⟩ = ⟨b, hb⟩ ∧
        f ⟨d, hd⟩ = ⟨a, ha⟩ := by
  sorry

end OMA.S_mo_468552
