import Mathlib

/-!
# Oracle separating FIP for bounded-depth Frege from FIP for Frege (and hardness conditions on DDH)

Source: https://mathoverflow.net/questions/70486
Credit: @tempico

The question (posed by Kaveh on MathOverflow 70486): Is there an oracle such that, in the
relativized world, bd-Frege (bounded depth Frege propositional proof system) has FIP
(feasible interpolation property) but Frege does not have FIP?

The source defines FIP in its background section: a propositional proof system P has FIP if
whenever P proves a disjunction φ(x⃗,y⃗) ∨ ψ(x⃗,z⃗), there is a small circuit that, given
values for the shared variables x⃗, tells us which disjunct is true; the source glosses small
as polynomial size (separating two provably disjoint NP sets by polynomial size circuits).
`main` below states exactly the displayed question, for an oracle-relativized world.

Reading conventions and resolutions of ambiguities (kept standard, per the source):

* Relativized world.  An oracle is an arbitrary Boolean function on finite bit-strings.
  Propositional formulas get oracle gates (a gate with children fs queries the oracle at the
  bit-string of the children values, first child first), and so do circuits.  In particular
  the interpolating circuits are oracle circuits too: in a relativized world every
  computational object (formula, proof line, circuit) may access the oracle.  This is the
  standard reading of relativized proof complexity and the one consistent with the source
  comparing against relativized DDH hardness against (relativized) circuits.
* Frege.  We fix one concrete sound and complete Frege system: modus ponens plus all
  substitution instances of the three Łukasiewicz schemes for the negation and implication
  fragment (implication being the usual abbreviation ¬f ∨ g), plus schemes handling the
  unbounded fan-in disjunction of the De Morgan basis (introduction, insertion, case
  analysis to ⊥, the two conversions between ¬f and f → ⊥, and the empty disjunction).
  Oracle gates, conjunctions and the truth constants are treated as atoms by the rules,
  which is how relativized proof systems treat oracle symbols.  Completeness holds by the
  standard Kalmár argument, and any two Frege systems p-simulate each other; feasible
  interpolation transfers along p-simulations in both directions, so fixing one concrete
  system does not change the truth of the statement.
* Bounded depth.  Depth-d Frege is the same system restricted to proofs all of whose lines
  have depth at most d; depth counts every gate level (negation, conjunction, disjunction,
  oracle gate), variables and constants having depth 1.  bd-Frege is the family of all
  depth-d Frege systems, so bd-Frege has FIP means: every member of the family has FIP,
  its polynomial bounds allowed to depend on d.  (The alternative reading, the union of the
  family, collapses to full Frege, since every finite proof already has a bounded line
  depth, so it cannot be the intended one.)
* Small interpolant.  There exist c and k such that the interpolant has at most
  c * (S+1)^k gates, where S is the total symbol size of the proof: the standard
  polynomial-in-the-proof-size formulation.  Only the size is constrained; the circuit may
  depend on the proof.  The interpolant reads exactly the shared variables x⃗ as inputs,
  outputs true only when the first disjunct is satisfiable under the given shared values,
  and false only when the second is (if both disjuncts hold, either answer is correct).
* The variable split of the source notation φ(x⃗,y⃗), ψ(x⃗,z⃗) is made explicit: x, y, z
  are lists of pairwise distinct variable indices, all variables of φ occur in x ++ y and
  all variables of ψ occur in x ++ z.

A second question in the source, stated as a condition that such an oracle will need to
satisfy, asks whether there is an oracle relative to which DDH_n has subexponential
2^{O(n^{1/d})} size circuits but no polynomial size ones.  That side question is not
formalized here: the source does not specify which relativized group instance DDH_n refers
to and leaves its parameter d unresolved, so a faithful encoding would need substantial
cryptographic machinery for choices the source leaves open.  The central question above
is formalized in full.
-/

namespace OMA.S_mo_70486

/-- An oracle: an arbitrary Boolean function on finite bit-strings. -/
abbrev Oracle : Type := List Bool → Bool

/-- Propositional formulas of the relativized world: variables indexed by natural numbers,
the truth constants, negation, unbounded fan-in conjunction and disjunction (the De Morgan
basis used for bounded-depth Frege), and oracle gates. -/
inductive OForm : Type
  | var (v : ℕ)
  | tt
  | ff
  | neg (f : OForm)
  | andL (fs : List OForm)
  | orL (fs : List OForm)
  | gate (fs : List OForm)

mutual
/-- Truth value of a formula under a variable assignment α, in the world of the oracle O. -/
def evalF (O : Oracle) (α : ℕ → Bool) : OForm → Bool
  | .var v => α v
  | .tt => true
  | .ff => false
  | .neg f => !(evalF O α f)
  | .andL fs => evalAnd O α fs
  | .orL fs => evalOr O α fs
  | .gate fs => O (evalBits O α fs)

/-- Conjunction of a list of formula values. -/
def evalAnd (O : Oracle) (α : ℕ → Bool) : List OForm → Bool
  | [] => true
  | f :: fs => evalF O α f && evalAnd O α fs

/-- Disjunction of a list of formula values. -/
def evalOr (O : Oracle) (α : ℕ → Bool) : List OForm → Bool
  | [] => false
  | f :: fs => evalF O α f || evalOr O α fs

/-- The bit-string formed by the values of the children of an oracle gate. -/
def evalBits (O : Oracle) (α : ℕ → Bool) : List OForm → List Bool
  | [] => []
  | f :: fs => evalF O α f :: evalBits O α fs
end

/-- Maximum of two natural numbers (self-contained helper). -/
def maxN : ℕ → ℕ → ℕ
  | a, b => if a ≤ b then b else a

mutual
/-- Symbol size of a formula: each constructor occurrence counts one, plus the sizes of the
children. -/
def sizeF : OForm → ℕ
  | .var _ => 1
  | .tt => 1
  | .ff => 1
  | .neg f => 1 + sizeF f
  | .andL fs => 1 + sizesL fs
  | .orL fs => 1 + sizesL fs
  | .gate fs => 1 + sizesL fs

/-- Sum of the sizes of a list of formulas. -/
def sizesL : List OForm → ℕ
  | [] => 0
  | f :: fs => sizeF f + sizesL fs
end

mutual
/-- Depth of a formula: every gate level (negation, conjunction, disjunction, oracle gate)
counts one; variables and constants have depth one. -/
def depthF : OForm → ℕ
  | .var _ => 1
  | .tt => 1
  | .ff => 1
  | .neg f => 1 + depthF f
  | .andL fs => 1 + depthsL fs
  | .orL fs => 1 + depthsL fs
  | .gate fs => 1 + depthsL fs

/-- Maximal depth of a list of formulas (zero for the empty list). -/
def depthsL : List OForm → ℕ
  | [] => 0
  | f :: fs => maxN (depthF f) (depthsL fs)
end

mutual
/-- The variable indices occurring in a formula (with repetitions). -/
def varsF : OForm → List ℕ
  | .var v => [v]
  | .tt => []
  | .ff => []
  | .neg f => varsF f
  | .andL fs => varsL fs
  | .orL fs => varsL fs
  | .gate fs => varsL fs

/-- The variable indices occurring in a list of formulas. -/
def varsL : List OForm → List ℕ
  | [] => []
  | f :: fs => varsF f ++ varsL fs
end

/-- Implication as the usual abbreviation. -/
def imp (f g : OForm) : OForm := OForm.orL [OForm.neg f, g]

/-- The axiom schemes of the Frege system: all substitution instances of these schemes are
axioms.  The first three are the Łukasiewicz schemes for classical propositional logic
(with implication the abbreviation above); the next five handle the unbounded fan-in
disjunction: introduction at the head, insertion, case analysis to ⊥, the conversions
between ¬f and f → ⊥, and the empty disjunction; the last five handle conjunction and
truth: elimination of the head and of the tail of a conjunction list, introduction by
cons, and the two conversions between the empty conjunction and ⊤.  Together with modus
ponens this axiomatization is sound and complete for the full language above (conjunction
and truth are derived connectives, reducible to ¬ and ∨ by the schemes; oracle gates are
the only atoms the rules do not analyze, as is standard for relativized proof
systems). -/
def IsAxiom (F : OForm) : Prop :=
  (∃ f g : OForm, F = imp f (imp g f)) ∨
    (∃ f g h : OForm, F = imp (imp f (imp g h)) (imp (imp f g) (imp f h))) ∨
    (∃ f g : OForm, F = imp (imp (OForm.neg f) (OForm.neg g)) (imp g f)) ∨
    (∃ (f : OForm) (fs : List OForm), F = imp f (OForm.orL (f :: fs))) ∨
    (∃ (f : OForm) (fs : List OForm), F = imp (OForm.orL fs) (OForm.orL (f :: fs))) ∨
    (∃ (f : OForm) (fs : List OForm),
        F = imp (OForm.orL (f :: fs))
            (imp (imp f OForm.ff) (imp (imp (OForm.orL fs) OForm.ff) OForm.ff))) ∨
    (∃ f : OForm, F = imp (imp f OForm.ff) (OForm.neg f)) ∨
    (∃ f : OForm, F = imp (OForm.neg f) (imp f OForm.ff)) ∨
    F = imp (OForm.orL []) OForm.ff ∨
    (∃ (f : OForm) (fs : List OForm), F = imp (OForm.andL (f :: fs)) f) ∨
    (∃ (f : OForm) (fs : List OForm), F = imp (OForm.andL (f :: fs)) (OForm.andL fs)) ∨
    (∃ (f : OForm) (fs : List OForm),
        F = imp f (imp (OForm.andL fs) (OForm.andL (f :: fs)))) ∨
    F = imp (OForm.andL []) OForm.tt ∨
    F = imp OForm.tt (OForm.andL [])

/-- Proof steps: a line is either an axiom instance, or follows by modus ponens from two
earlier lines (from A and A → B, infer B). -/
inductive Step : Type
  | ax
  | mp (i j : ℕ)

/-- Safe lookup in a list. -/
def nthOpt {α : Type} : List α → ℕ → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, n + 1 => nthOpt as n

/-- The line f is justified by the step s, given the earlier lines prev. -/
def stepOK (prev : List (OForm × Step)) (f : OForm) (s : Step) : Prop :=
  match s with
  | Step.ax => IsAxiom f
  | Step.mp i j =>
      ∃ (a : OForm) (s₁ s₂ : Step),
        nthOpt prev i = some (a, s₁) ∧ nthOpt prev j = some (imp a f, s₂)

/-- Every line of the first list is justified using only the lines that precede it (the
second list is the accumulator of earlier lines). -/
def stepsOK : List (OForm × Step) → List (OForm × Step) → Prop
  | [], _ => True
  | (f, s) :: rest, prev => stepOK prev f s ∧ stepsOK rest ((f, s) :: prev)

/-- The last line of the proof list is F (in particular the list is nonempty). -/
def lastIs (F : OForm) : List (OForm × Step) → Prop
  | [] => False
  | [(f, _)] => f = F
  | _ :: rest => lastIs F rest

/-- A Frege proof of F: a nonempty list of lines, each an axiom instance or obtained by
modus ponens from two earlier lines, whose last line is F. -/
def IsProof (p : List (OForm × Step)) (F : OForm) : Prop :=
  stepsOK p [] ∧ lastIs F p

/-- The size of a proof: the total symbol size of its lines. -/
def sizeP : List (OForm × Step) → ℕ
  | [] => 0
  | (f, _) :: rest => sizeF f + sizeP rest

/-- Gates of a relativized circuit, as a straight-line list of gates, each referring only
to earlier gates.  Input gates fetch the i-th input bit; oracle gates apply the oracle to
the bit-string of the values of the earlier gates they point to. -/
inductive CGate : Type
  | input (i : ℕ)
  | tt
  | ff
  | neg (g : ℕ)
  | andG (gs : List ℕ)
  | orG (gs : List ℕ)
  | oracleG (gs : List ℕ)

/-- Safe lookup of a Boolean value in a list of values. -/
def boolAt : List Bool → ℕ → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, n + 1 => boolAt bs n

/-- Safe lookup of a variable index in a list of variables. -/
def natAt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | v :: _, 0 => v
  | _ :: vs, n + 1 => natAt vs n

/-- Conjunction of a list of Boolean values. -/
def andAll : List Bool → Bool
  | [] => true
  | b :: bs => b && andAll bs

/-- Disjunction of a list of Boolean values. -/
def orAny : List Bool → Bool
  | [] => false
  | b :: bs => b || orAny bs

/-- Value of one gate, given the input bits and the values of the earlier gates. -/
def evalGate (O : Oracle) (inp : ℕ → Bool) (prev : List Bool) : CGate → Bool
  | .input i => inp i
  | .tt => true
  | .ff => false
  | .neg g => !(boolAt prev g)
  | .andG gs => andAll (gs.map (fun g => boolAt prev g))
  | .orG gs => orAny (gs.map (fun g => boolAt prev g))
  | .oracleG gs => O (gs.map (fun g => boolAt prev g))

/-- The values of all gates of a circuit, in order (each computed from the values of the
earlier gates). -/
def evalCirc (O : Oracle) (inp : ℕ → Bool) : List CGate → List Bool
  | [] => []
  | g :: gs =>
      let vs := evalCirc O inp gs
      evalGate O inp vs g :: vs

/-- The output of a circuit: the value of its last gate (false for the empty circuit). -/
def circOut (O : Oracle) (inp : ℕ → Bool) (cs : List CGate) : Bool :=
  match evalCirc O inp cs with
  | [] => false
  | v :: _ => v

/-- The input bits of an interpolant circuit: the values of the shared variables x under
the assignment α.  Inputs beyond the end of x are constantly false (relevant only for
malformed circuits). -/
def inpOf (α : ℕ → Bool) (x : List ℕ) : ℕ → Bool :=
  fun i => if i < x.length then α (natAt x i) else false

/-- Feasible interpolation for the proof system whose proofs are the Frege proofs
satisfying the extra condition `extra` (the constantly-true condition is unrestricted
Frege; for depth-d Frege the condition requires every line to have depth at most d).

There are c and k such that: whenever the system proves the disjunction φ(x,y) ∨ ψ(x,z),
where x, y, z are pairwise distinct lists of variables, all variables of φ occur in
x ++ y and all variables of ψ occur in x ++ z, by a proof p of total size S, there is a
circuit with at most c * (S+1)^k gates which, on input the values of the shared variables
x, outputs true only if φ is satisfiable under those shared values, and false only if ψ is
satisfiable under those shared values. -/
def FIP (O : Oracle) (extra : List (OForm × Step) → Prop) : Prop :=
  ∃ c k : ℕ,
    ∀ (φ ψ : OForm) (x y z : List ℕ),
      (x ++ y ++ z).Nodup →
        (∀ v ∈ varsF φ, v ∈ x ++ y) →
          (∀ v ∈ varsF ψ, v ∈ x ++ z) →
            ∀ p : List (OForm × Step),
              IsProof p (OForm.orL [φ, ψ]) →
                extra p →
                  ∃ cs : List CGate,
                    cs.length ≤ c * (sizeP p + 1) ^ k ∧
                      ∀ α : ℕ → Bool,
                        (circOut O (inpOf α x) cs = true →
                            ∃ β : ℕ → Bool,
                              (∀ i < x.length, β (natAt x i) = α (natAt x i)) ∧
                                evalF O β φ = true) ∧
                          (circOut O (inpOf α x) cs = false →
                            ∃ γ : ℕ → Bool,
                              (∀ i < x.length, γ (natAt x i) = α (natAt x i)) ∧
                                evalF O γ ψ = true)

/-- Unrestricted (full) Frege, in the world of the oracle O, has feasible interpolation. -/
def fregeHasFIP (O : Oracle) : Prop := FIP O (fun _ => True)

/-- Bounded-depth Frege, in the world of the oracle O, has feasible interpolation:
every member of the family, the depth-d Frege system for any depth bound d, has it. -/
def bdFregeHasFIP (O : Oracle) : Prop :=
  ∀ d : ℕ, FIP O (fun p => ∀ q ∈ p, depthF q.1 ≤ d)

/-- The question of MathOverflow 70486: is there an oracle such that, in the relativized
world, bd-Frege (bounded-depth Frege) has FIP while Frege does not have FIP? -/
theorem main : ∃ O : Oracle, bdFregeHasFIP O ∧ ¬fregeHasFIP O := by
  sorry

end OMA.S_mo_70486
