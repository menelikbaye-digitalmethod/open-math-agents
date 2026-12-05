import Mathlib

/-!
# Set-theoretic solutions to the Yang–Baxter equation and racks

Source: https://mathoverflow.net/questions/509988
Credit: @ssepic

The question (as asked): a finite set-theoretic solution of the Yang–Baxter equation is a finite set
`X` with a bijection `r : X × X → X × X` such that
`(id × r)(r × id)(id × r) = (r × id)(id × r)(r × id)`; the braid group `B_n` acts on `X^n`, the
`i`-th generator acting by `r` on the `i`-th and `(i+1)`-st factors. A finite rack is a finite set
with an operation `◁` such that `a ◁ (b ◁ c) = (a ◁ b) ◁ (a ◁ c)` and every left translation
`c ↦ a ◁ c` is bijective; a rack gives a solution of the Yang–Baxter equation. "Let `X` be a finite
set-theoretic solution of the Yang–Baxter equation. Does there exist a finite rack `Y` such that,
for all `n`, every element of the braid group that acts trivially on `Y^n`, with its natural
action, also acts trivially on `X^n`?" `main` states the affirmative answer.

Conventions:
* Braids are given by words in the generators `σ_i^{±1}`; a letter `(i, true)` is `σ_i` (acting by
  `r` on the coordinates `i, i+1`, indexed from `0`), `(i, false)` is `σ_i⁻¹` (acting by `r⁻¹`).
  The action of a braid does not depend on the word representing it, so "the braid acts
  trivially" is "some (equivalently every) word for it acts as the identity". A letter with
  `i + 1 ≥ n` acts as the identity on both sides; such letters change nothing.
* The rack solution: the source writes `r(a, b) = (b ◁ a, b)`, but with the stated
  left-distributive law this map is not a solution in general (it fails the Yang–Baxter equation
  for the dihedral quandle `a ◁ b = 2a - b` on `ℤ/3`). We use the standard rack solution for this
  law, `r(a, b) = (a ◁ b, a)` (the one used in the answer on the page). The other standard choices,
  `(b, b ◁ a)` and inverses, are obtained from it by the automorphisms `σ_i ↦ σ_{n-i}` or
  `σ_i ↦ σ_i⁻¹` of `B_n`, which also permute the solutions `X`; so the truth of `main` does not
  depend on this choice.
-/

namespace OMA.S_mo_509988

/-- The Yang–Baxter (braid) equation for `r : X × X ≃ X × X`. -/
def IsYBE {X : Type} (r : X × X ≃ X × X) : Prop :=
  ∀ a b c : X,
    let r12 : X × X × X → X × X × X := fun t => ((r (t.1, t.2.1)).1, (r (t.1, t.2.1)).2, t.2.2)
    let r23 : X × X × X → X × X × X := fun t => (t.1, (r (t.2.1, t.2.2)).1, (r (t.2.1, t.2.2)).2)
    r23 (r12 (r23 (a, b, c))) = r12 (r23 (r12 (a, b, c)))

/-- One letter of a braid word acting on `X^n`: `(i, true)` applies `r` and `(i, false)` applies
`r⁻¹` to the coordinates `i, i+1`. -/
def step {X : Type} (r : X × X ≃ X × X) (n : ℕ) (g : ℕ × Bool) (x : Fin n → X) : Fin n → X :=
  if h : g.1 + 1 < n then
    let i : Fin n := ⟨g.1, by omega⟩
    let j : Fin n := ⟨g.1 + 1, h⟩
    let p := if g.2 then r (x i, x j) else r.symm (x i, x j)
    Function.update (Function.update x i p.1) j p.2
  else x

/-- The action of a braid word on `X^n`. -/
def act {X : Type} (r : X × X ≃ X × X) (n : ℕ) (w : List (ℕ × Bool)) (x : Fin n → X) :
    Fin n → X :=
  w.foldr (step r n) x

/-- The Yang–Baxter solution `r(a, b) = (a ◁ b, a)` of a rack. -/
noncomputable def rackR {Y : Type} (op : Y → Y → Y) (h : ∀ a, Function.Bijective (op a)) :
    Y × Y ≃ Y × Y :=
  Equiv.ofBijective (fun p => (op p.1 p.2, p.1))
    ⟨fun p q hpq => by
      simp only [Prod.mk.injEq] at hpq
      obtain ⟨h1, h2⟩ := hpq
      rw [h2] at h1
      exact Prod.ext h2 ((h q.1).1 h1),
     fun q => by
      obtain ⟨b, hb⟩ := (h q.2).2 q.1
      exact ⟨(q.2, b), Prod.ext hb rfl⟩⟩

theorem main :
    ∀ (X : Type) [Finite X] (r : X × X ≃ X × X), IsYBE r →
      ∃ (Y : Type) (_ : Finite Y) (op : Y → Y → Y) (h : ∀ a, Function.Bijective (op a)),
        (∀ a b c : Y, op a (op b c) = op (op a b) (op a c)) ∧
        ∀ (n : ℕ) (w : List (ℕ × Bool)),
          (∀ y : Fin n → Y, act (rackR op h) n w y = y) → ∀ x : Fin n → X, act r n w x = x := by
  sorry

end OMA.S_mo_509988
