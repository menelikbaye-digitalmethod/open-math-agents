import Mathlib

/-!
# "Embedding" functions in groups

Source: https://mathoverflow.net/questions/9996
Credit: @jaredwilder

The asker: given a finite set `S` and `f : S × S → S`, when are there an abelian group `(G, +)`
and maps `g : S → G`, `h : G → S` with `f(x, y) = h(g(x) + g(y))`, and (follow-up in the asker's
answer) how to characterize all abelian groups in which `f` embeds. The precise proposition
settled here: such a FINITE abelian group exists if and only if `f` is symmetric.

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- `S` is a finite type, `f` is curried `S → S → S`; one map `g` for both arguments, as in the asker's formula.
- `S` is assumed nonempty: with `S` empty there is no map `h : G → S` from a group, and `f` is vacuous.
- The group is required to be finite (the asker asks for the smallest one), commutative, in `Type`.
- The claim is the characterization of embeddability: it exists iff `f x y = f y x` for all `x y`.
-/

namespace OMA.S_mo_9996

/-- A function `f : S → S → S` embeds in some finite abelian group exactly when it is symmetric. -/
theorem main :
    ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (f : S → S → S),
    (∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (g : S → G) (h : G → S),
        ∀ x y, f x y = h (g x + g y)) ↔
      ∀ x y, f x y = f y x := by
  sorry

end OMA.S_mo_9996
