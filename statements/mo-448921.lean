import Mathlib

/-!
# A difficult coend computation in a CCC

Source: https://mathoverflow.net/questions/448921

The question fixes four sets `A, B, C, D` and the functor
`T : Set^op × Set → Set`, `T (U, V) = [[V × [U × A, C], B], D]`, and looks for the coend of `T`.
It proposes the cowedge `ε : T (W, W) → [[[A, C], B], D]` given by evaluation,
`ε x = fun k => x (fun (u, g) => k (fun z => g (u, z)))`.
The ask, in the words of the question: But now, I have no idea how to prove whether this cowedge is
initial... any clue?

Answer stated here: no, the evaluation cowedge is not initial for all sets `A, B, C, D`. The
statement is the negation of: for all sets `A, B, C, D`, every cowedge `s` of `T` (to any set `X`)
factors through the evaluation cowedge by a unique map.

How the statement reads the question. Sets are types. `tVal A B C D U V` is `T (U, V)`,
`onMaps` is the action of `T` on a pair of maps (contravariant in the first argument and covariant
in the second), and `evalLeg` is the evaluation cowedge of the question. A cowedge to `X` is a
family `s W : T (W, W) → X` with `s U ∘ T (f, 1) = s V ∘ T (1, f)` for every `f : U → V`.

Left out: the requests for similar problems and for intuition, and the value of the coend.

The question had no accepted answer (and no answer at all) when read on 2026-11-29 UTC. Two comments
on the source guess that the cowedge is not initial but give no argument and say they are not sure.
The answer and the proof given for this statement are this submission's own, not taken from the
source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_448921

/-- `T (U, V) = [[V × [U × A, C], B], D]`. -/
def tVal (A B C D U V : Type) : Type :=
  (V × (U × A → C) → B) → D

/-- The action of `T` on maps `f : U' → U` and `g : V → V'`. -/
def onMaps (A B C D : Type) {U V U' V' : Type}
    (f : U' → U) (g : V → V') (x : tVal A B C D U V) : tVal A B C D U' V' :=
  fun k => x (fun p => k (g p.1, fun z => p.2 (f z.1, z.2)))

/-- The evaluation cowedge `T (W, W) → [[[A, C], B], D]` of the question. -/
def evalLeg (A B C D W : Type) (x : tVal A B C D W W) : (((A → C) → B) → D) :=
  fun k => x (fun p => k (fun a => p.2 (p.1, a)))

theorem main : ¬ ∀ (A B C D X : Type) (s : (W : Type) → tVal A B C D W W → X),
    (∀ (U V : Type) (f : U → V) (x : tVal A B C D V U),
      s U (onMaps A B C D f id x) = s V (onMaps A B C D id f x)) →
    ∃! m : (((A → C) → B) → D) → X,
      ∀ (W : Type) (x : tVal A B C D W W), m (evalLeg A B C D W x) = s W x := by
  sorry

end OMA.S_mo_448921
