import Mathlib

/-!
# Abstraction and recursion in total applicative models

Daichi Hayashi, *Theories of Frege structure equivalent to Feferman's system
T₀*, Fact 2.2 (lambda abstraction and recursion).
https://arxiv.org/abs/2404.05899

In any model of the total applicative theory, one can abstract a distinguished
variable from a term using the S and K combinators. A single closed S–K term
provides a fixed point for each element of the model. The S and K equations
are the only axioms of the theory required for these two constructions.
-/

namespace OMA.S_arxiv_2404_05899

/-- Constants represent all atoms other than the distinguished variable. -/
inductive Term (C V : Type*) where
  | const : C → Term C V
  | var : V → Term C V
  | k | s
  | app : Term C V → Term C V → Term C V

def Term.eval {C V A : Type*} (op : A → A → A) (k s : A) (c : C → A)
    (v : V → A) : Term C V → A
  | .const a => c a
  | .var x => v x
  | .k => k
  | .s => s
  | .app t u => op (t.eval op k s c v) (u.eval op k s c v)

structure Applicative (A : Type*) where
  app : A → A → A
  k : A
  s : A
  k_rule : ∀ a b, app (app k a) b = a
  s_rule : ∀ a b c, app (app (app s a) b) c = app (app a c) (app b c)

theorem main :
    (∀ (C : Type) (t : Term C Unit), ∃ u : Term C Empty,
      ∀ (A : Type) (M : Applicative A) (c : C → A) (x : A),
        M.app (u.eval M.app M.k M.s c Empty.elim) x =
          t.eval M.app M.k M.s c (fun _ => x)) ∧
    (∃ r : Term Empty Empty, ∀ (A : Type) (M : Applicative A) (f : A),
      let y := M.app (r.eval M.app M.k M.s Empty.elim Empty.elim) f
      y = M.app f y) := by
  sorry

end OMA.S_arxiv_2404_05899
