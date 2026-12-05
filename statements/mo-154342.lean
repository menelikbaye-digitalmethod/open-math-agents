import Mathlib

/-!
# A.B.'s question on equations forcing a non-group isotope

Source: https://mathoverflow.net/questions/154342 (A.B., 2014; revised question).
A regular identity has the same set of individual variables on both sides. Each
binary operation symbol occurs at most once within a constraint. The symbols in
a system are numbered by natural numbers; only symbols actually used count.
Isotopy to some group is equivalent, by transport, to isotopy to a group law on
the same underlying set. Quasigroups are nonempty.
-/
namespace OMA.S_mo_154342

abbrev Op (S : Type) := S → S → S

def Latin {S : Type} (q : Op S) : Prop :=
  (∀ x, Function.Bijective (q x)) ∧ ∀ y, Function.Bijective (fun x => q x y)

def Isotopic {S : Type} (q r : Op S) : Prop :=
  ∃ a b c : S ≃ S, ∀ x y, c (q x y) = r (a x) (b y)

def GroupIsotope {S : Type} (q : Op S) : Prop := ∃ g : Group S, Isotopic q g.mul

inductive Term where
  | var (i : ℕ)
  | app (i : ℕ) (l r : Term)

def Term.ops : Term → List ℕ
  | .var _ => []
  | .app i l r => i :: (l.ops ++ r.ops)

def Term.vars : Term → Finset ℕ
  | .var i => {i}
  | .app _ l r => l.vars ∪ r.vars

def Term.eval {S : Type} (q : ℕ → Op S) (v : ℕ → S) : Term → S
  | .var i => v i
  | .app i l r => q i (l.eval q v) (r.eval q v)

inductive Constraint where
  | neIso (i j : ℕ)
  | eqn (l r : Term)
  | noCompletion (i j k : ℕ)

def Constraint.ops : Constraint → List ℕ
  | .neIso i j => [i,j]
  | .eqn l r => l.ops ++ r.ops
  | .noCompletion i j k => [i,j,k]

def Constraint.Valid (c : Constraint) : Prop := c.ops.Nodup ∧ match c with
  | .eqn l r => l.vars = r.vars ∧ 3 ≤ c.ops.length
  | _ => True

def Constraint.Holds {S : Type} (q : ℕ → Op S) : Constraint → Prop
  | .neIso i j => ¬ Isotopic (q i) (q j)
  | .eqn l r => ∀ v : ℕ → S, l.eval q v = r.eval q v
  | .noCompletion i j k => ¬ ∃ h : Op S, Latin h ∧ ∀ x y z, h (q i x y) (q j y z) = q k x z

def Models {S : Type} (cs : List Constraint) (q : ℕ → Op S) : Prop :=
  Nonempty S ∧ (∀ i, Latin (q i)) ∧ ∀ c ∈ cs, c.Holds q

theorem main : ∃ cs : List Constraint, (∀ c ∈ cs, c.Valid) ∧
    (∃ (S : Type) (q : ℕ → Op S), Models cs q) ∧
    ∀ (S : Type) (q : ℕ → Op S), Models cs q →
      ∃ c ∈ cs, ∃ i ∈ c.ops, ¬ GroupIsotope (q i) := by
  sorry

end OMA.S_mo_154342
