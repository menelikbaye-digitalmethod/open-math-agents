import OMAReductions.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1
import Mathlib
-- Model.lean
section

namespace OAI

namespace MaxCutGames.BinaryFormula

structure Literal where
  name : Nat
  positive : Bool
  deriving DecidableEq

def Literal.eval (literal : Literal) (assignment : Nat → Bool) : Bool :=
  if literal.positive then assignment literal.name else !(assignment literal.name)

abbrev Clause := Vector Literal 3

def Clause.eval (clause : Clause) (assignment : Nat → Bool) : Bool :=
  (clause[0].eval assignment || clause[1].eval assignment) || clause[2].eval assignment

/-- An ordinary conjunction of three-slot clauses with sparse variable names.
Repeated names and repeated literals are permitted in every clause. -/
structure Formula where
  clauses : List Clause

def Formula.Satisfiable (F : Formula) : Prop :=
  ∃ assignment : Nat → Bool, ∀ clause ∈ F.clauses, clause.eval assignment = true

end MaxCutGames.BinaryFormula

namespace MaxCutGames.BinaryEncoding

open BinaryFormula

def bitsValue : List Bool → Nat
  | [] => 0
  | b :: bits => Nat.bit b (bitsValue bits)

/-- Prefix-free framing on the two-symbol input alphabet. -/
def frame : List Bool → List Bool
  | [] => [false]
  | b :: bits => true :: b :: frame bits

def parseFrame : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: rest => do
      let (bits, trailing) ← parseFrame rest
      return (b :: bits, trailing)
  | _ => none

def nameBits (name : Nat) : List Bool := frame name.bits

/-- Equality with the canonical digits rejects alternate padded encodings. -/
def parseName (input : List Bool) : Option (Nat × List Bool) := do
  let (digits, rest) ← parseFrame input
  let name := bitsValue digits
  if digits = name.bits then some (name, rest) else none

def parseLiteral : List Bool → Option (Literal × List Bool)
  | sign :: input => do
      let (name, rest) ← parseName input
      return (⟨name, sign⟩, rest)
  | [] => none

def parseClause (input : List Bool) : Option (Clause × List Bool) := do
  let (a, input) ← parseLiteral input
  let (b, input) ← parseLiteral input
  let (c, rest) ← parseLiteral input
  return (#v[a, b, c], rest)

/-- Fuel bounds the number of clause iterations, not the size of any name. -/
def parseClauses : Nat → List Bool → Option (List Clause × List Bool)
  | 0, _ => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: input => do
      let (clause, input) ← parseClause input
      let (clauses, rest) ← parseClauses fuel input
      return (clause :: clauses, rest)
  | _ + 1, [] => none

def decodeFormula (input : List Bool) : Option Formula := do
  let (clauses, rest) ← parseClauses (input.length + 1) input
  if rest = [] then some ⟨clauses⟩ else none

end MaxCutGames.BinaryEncoding

namespace OptimalMaxCut

open scoped BigOperators

/-- The exact Goemans–Williamson ratio, as an infimum over -1 ≤ ρ < 1. -/
noncomputable def alphaGW : ℝ :=
  sInf ((fun ρ : ℝ => 2 * Real.arccos ρ / (Real.pi * (1 - ρ))) ''
    Set.Ico (-1 : ℝ) 1)

/-- The ordinary binary 3SAT language, including rejection of malformed words. -/
def binary3SAT (input : List Bool) : Prop :=
  ∃ formula, MaxCutGames.BinaryEncoding.decodeFormula input = some formula ∧
    formula.Satisfiable

/-- A finite simple unweighted graph with its full Boolean adjacency table. -/
structure Graph where
  vertices : ℕ
  adj : Fin vertices → Fin vertices → Bool
  symmetric : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Each unordered distinct edge crossing the cut is counted exactly once. -/
def Graph.cutSize (G : Graph) (cut : Fin G.vertices → Bool) : ℕ :=
  ∑ u : Fin G.vertices, ∑ v : Fin G.vertices,
    if u < v ∧ G.adj u v = true ∧ cut u ≠ cut v then 1 else 0

/-- The maximum over all Boolean cuts of the finite vertex set. -/
def Graph.maxCut (G : Graph) : ℕ :=
  (Finset.univ.image G.cutSize).sup id

/-- The positive integer scale Q is part of the output. It need not equal the
number of graph edges. -/
structure ScaledGraph where
  graph : Graph
  scale : ℕ
  scale_pos : 0 < scale

/-- Canonical delimited binary vertex count and scale, followed by the full
adjacency table in lexicographic order. -/
def ScaledGraph.bits (G : ScaledGraph) : List Bool :=
  MaxCutGames.BinaryEncoding.nameBits G.graph.vertices ++
  MaxCutGames.BinaryEncoding.nameBits G.scale ++
  (List.finRange G.graph.vertices).flatMap (fun u =>
    (List.finRange G.graph.vertices).map (fun v => G.graph.adj u v))

/-- The rational gap bounds and the finite machine are fixed before the input.
The bounds compare the maximum cut divided by the positive output scale. -/
structure GapReduction (α : ℝ) where
  yesBound : ℚ
  noBound : ℚ
  yes_pos : 0 < yesBound
  no_nonneg : 0 ≤ noBound
  gap : (noBound : ℝ) < α * (yesBound : ℝ)
  construct : List Bool → ScaledGraph
  computation : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    ScaledGraph.bits construct
  finiteAlphabet : ∀ k, Finite (computation.tm.Γ k)
  completeness : ∀ input, binary3SAT input →
    (yesBound : ℝ) ≤ ((construct input).graph.maxCut : ℝ) / (construct input).scale
  soundness : ∀ input, ¬ binary3SAT input →
    ((construct input).graph.maxCut : ℝ) / (construct input).scale ≤ (noBound : ℝ)

def MainStatement : Prop :=
  ∀ α : ℝ, alphaGW < α → α ≤ 1 → Nonempty (GapReduction α)

end OptimalMaxCut

end OAI

end

-- Contract.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/

namespace OAI

namespace MaxCutGames.Foundations.Target

/-- Finite forward and inverse tables make totality and invertibility explicit.
An eventual external encoding only needs to serialize the forward table. -/
structure PermutationTable (alphabet : Nat) where
  images : Vector (Fin alphabet) alphabet
  inverseImages : Vector (Fin alphabet) alphabet
  leftInverse : ∀ label : Fin alphabet, inverseImages[images[label]] = label
  rightInverse : ∀ label : Fin alphabet, images[inverseImages[label]] = label

structure Constraint (vertices alphabet : Nat) where
  source : Fin vertices
  target : Fin vertices
  permutation : PermutationTable alphabet

def Constraint.satisfied {n q : Nat} (constraint : Constraint n q)
    (labeling : Fin n → Fin q) : Bool :=
  decide (constraint.permutation.images[labeling constraint.source] = labeling constraint.target)

/-- Constraint occurrences are list entries, so repeated parallel edges retain
their multiplicity. No weights are hidden in this representation. -/
structure Instance (alphabet : Nat) where
  vertices : Nat
  constraints : List (Constraint vertices alphabet)
  nonempty : constraints ≠ []

def countSatisfied {n q : Nat} (labeling : Fin n → Fin q) :
    List (Constraint n q) → Nat
  | [] => 0
  | constraint :: rest =>
      (if constraint.satisfied labeling then 1 else 0) + countSatisfied labeling rest

theorem Instance.constraintCount_positive {q : Nat} (game : Instance q) :
    0 < game.constraints.length := by
  cases h : game.constraints with
  | nil => exact False.elim (game.nonempty h)
  | cons constraint rest => simp

end MaxCutGames.Foundations.Target


namespace MaxCutGames.BinaryLanguage
open MaxCutGames.Foundations

def language (input : List Bool) : Prop :=
  ∃ formula, BinaryEncoding.decodeFormula input = some formula ∧ formula.Satisfiable

end MaxCutGames.BinaryLanguage

namespace MaxCutGames.Integration.BinaryLinear

abbrev F2 := ZMod 2

abbrev Vector (n : Nat) := Fin n → F2

end MaxCutGames.Integration.BinaryLinear

namespace MaxCutGames.Integration.TranslationTarget

open MaxCutGames.Foundations
open Target

def IsTranslationInstance {q s : Nat} (coordinates : Fin q ≃ BinaryLinear.Vector s)
    (g : Instance q) : Prop :=
  ∀ constraint ∈ g.constraints, ∃ shift : BinaryLinear.Vector s,
    ∀ label : Fin q,
      coordinates (constraint.permutation.images[label]) = coordinates label + shift

end MaxCutGames.Integration.TranslationTarget

namespace MaxCutGames.Foundations.Complexity

def encodeWord (n : Nat) : List Bool := List.replicate n true ++ [false]

def encodeWords : List Nat → List Bool
  | [] => []
  | n :: ns => encodeWord n ++ encodeWords ns

end MaxCutGames.Foundations.Complexity

namespace MaxCutGames.Foundations.Complexity

open Target

def tableWords {q : Nat} (table : PermutationTable q) : List Nat :=
  table.images.toList.map Fin.val

def constraintWords {n q : Nat} (constraint : Constraint n q) : List Nat :=
  [constraint.source.val, constraint.target.val] ++ tableWords constraint.permutation

def gameWords {q : Nat} (game : Instance q) : List Nat :=
  [game.vertices, q, game.constraints.length] ++ game.constraints.flatMap constraintWords

def gameBits {q : Nat} (game : Instance q) : List Bool := encodeWords (gameWords game)

end MaxCutGames.Foundations.Complexity

namespace MaxCutGames.Foundations.Complexity.MachineFiniteAlphabet

open Turing

/-- Every physical tape has a finite alphabet. Together with `M.kFin`, this
also makes the disjoint union of all physical tape alphabets finite. -/
def FiniteAlphabet (M : FinTM2) : Prop := ∀ k, Finite (M.Γ k)

end MaxCutGames.Foundations.Complexity.MachineFiniteAlphabet

namespace MaxCutGames.Explicit.MachineOutputContract

open MaxCutGames.Foundations
open Target
open scoped BigOperators

/-- A canonical orientation from the false side to the true side. Injectivity
is on occurrence indices, so two distinct list entries cannot be parallel even
when their constraint tables are different. -/
structure SimpleBipartite {q : Nat} (game : Instance q) where
  side : Fin game.vertices → Bool
  sourceSide : ∀ i : Fin game.constraints.length,
    side game.constraints[i].source = false
  targetSide : ∀ i : Fin game.constraints.length,
    side game.constraints[i].target = true
  endpoints_injective : Function.Injective (fun i : Fin game.constraints.length =>
    (game.constraints[i].source, game.constraints[i].target))

/-- Every parameter, coordinate identification, program, and polynomial is
fixed before the input quantifier. The identity input encoding measures runtime
in the original raw bit length, including sparse binary variable names. -/
structure BinaryGapReduction (ε δ : ℝ) where
  alphabet : Nat
  alphabetAtLeastTwo : 2 ≤ alphabet
  dimension : Nat
  dimensionPositive : 1 ≤ dimension
  coordinates : Fin alphabet ≃ Integration.BinaryLinear.Vector dimension
  construct : List Bool → Instance alphabet
  simpleBipartite : ∀ input, SimpleBipartite (construct input)
  translations : ∀ input,
    Integration.TranslationTarget.IsTranslationInstance coordinates (construct input)
  computation : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    Complexity.gameBits construct
  finiteAlphabet : Complexity.MachineFiniteAlphabet.FiniteAlphabet computation.tm
  completeness : ∀ input, BinaryLanguage.language input →
    ∃ labeling, 1 - ε ≤
      (countSatisfied labeling (construct input).constraints : ℝ) /
        (construct input).constraints.length
  soundness : ∀ input, ¬BinaryLanguage.language input →
    ∀ labeling, (countSatisfied labeling (construct input).constraints : ℝ) /
      (construct input).constraints.length ≤ δ

end MaxCutGames.Explicit.MachineOutputContract

end OAI

end

-- Adapter.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/
namespace OAI
namespace OptimalMaxCut.LongCode
open scoped BigOperators
abbrev Cube (I : Type*) := I → Bool
structure Law (I : Type*) [Fintype I] where
  weight : I → ℚ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

namespace Law
variable {I J : Type*} [Fintype I] [Fintype J]

def avg (p : Law I) (f : I → ℝ) : ℝ := ∑ i, (p.weight i : ℝ) * f i
end Law
structure Game (X Y E : Type*) [Fintype X] [Fintype Y] [Fintype E] (q : ℕ) where
  rightLaw : Law Y
  edgeLaw : Y → Law E
  source : E → X
  permutation : E → Equiv.Perm (Fin q)

namespace Game
variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E] {q : ℕ}

noncomputable def satisfied (G : Game X Y E q) (lx : X → Fin q) (ly : Y → Fin q) : ℝ :=
  G.rightLaw.avg (fun y => (G.edgeLaw y).avg (fun e =>
    if G.permutation e (lx (G.source e)) = ly y then 1 else 0))

/-- A semantic bound on this *input* game, not a hypothesis asserting NP-hardness
or an assumed Max-Cut reduction. -/
def Sound (G : Game X Y E q) (δ : ℝ) : Prop := ∀ lx ly, G.satisfied lx ly ≤ δ

end Game
end OptimalMaxCut.LongCode
namespace MaxCutGames.Explicit.MachineOutputContract
open MaxCutGames.Foundations.Target
def permutationEquiv {q : Nat} (table : PermutationTable q) : Equiv.Perm (Fin q) where
  toFun label := table.images[label]
  invFun label := table.inverseImages[label]
  left_inv := table.leftInverse
  right_inv := table.rightInverse
end MaxCutGames.Explicit.MachineOutputContract
namespace OptimalMaxCut.LongCode
open scoped BigOperators
open Finset
namespace Law
open scoped Classical
variable {E Y : Type} [Fintype E] [Fintype Y] [Nonempty E]
noncomputable def fiberSize (r : E → Y) (y : Y) : ℕ := by
  classical
  exact (univ.filter (fun e => r e = y)).card

omit [Fintype Y] [Nonempty E] in
 theorem fiberSize_eq_sum (r : E → Y) (y : Y) :
    fiberSize r y = ∑ e, if r e = y then 1 else 0 := by
  classical
  simp only [fiberSize, Finset.card_filter]

omit [Nonempty E] in
 theorem sum_fiberSize (r : E → Y) : ∑ y, fiberSize r y = Fintype.card E := by
  classical
  simp_rw [fiberSize_eq_sum]
  rw [sum_comm]
  simp

omit [Fintype Y] [Nonempty E] in
 theorem fiberSize_pos (r : E → Y) (e : E) : 0 < fiberSize r (r e) := by
  classical
  exact card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

noncomputable def fiberMarginal (r : E → Y) : Law Y where
  weight y := fiberSize r y / (Fintype.card E : ℚ)
  nonneg y := by positivity
  total := by
    rw [← sum_div, ← Nat.cast_sum, sum_fiberSize]
    exact div_self (by exact_mod_cast Fintype.card_ne_zero)

noncomputable def fiberConditional (r : E → Y) (y : Y) : Law E := by
  classical
  exact {
    weight e := if fiberSize r y = 0 then 1 / (Fintype.card E : ℚ)
      else if r e = y then 1 / (fiberSize r y : ℚ) else 0
    nonneg e := by split_ifs <;> positivity
    total := by
      by_cases h : fiberSize r y = 0
      · simp [h, div_eq_mul_inv]
      · simp only [h, ↓reduceIte]
        rw [← sum_filter]
        simp only [sum_const, nsmul_eq_mul]
        change (fiberSize r y : ℚ) * (1 / (fiberSize r y : ℚ)) = 1
        exact mul_one_div_cancel (by exact_mod_cast h) }

 theorem fiber_joint (r : E → Y) (y : Y) (e : E) :
    (fiberMarginal r).weight y * (fiberConditional r y).weight e =
      if r e = y then 1 / (Fintype.card E : ℚ) else 0 := by
  classical
  dsimp [fiberMarginal, fiberConditional]
  by_cases h : fiberSize r y = 0
  · have hx : r e ≠ y := by
      intro he
      have hp := fiberSize_pos r e
      rw [he, h] at hp
      omega
    simp [h, hx]
  · have hr : (fiberSize r y : ℚ) ≠ 0 := by exact_mod_cast h
    split_ifs <;> field_simp ; simp_all

 theorem fiber_average (r : E → Y) (f : Y → E → ℝ) :
    (fiberMarginal r).avg (fun y => (fiberConditional r y).avg (f y)) =
      (∑ e, f (r e) e) / Fintype.card E := by
  classical
  simp only [avg, mul_sum, ← mul_assoc, ← Rat.cast_mul, fiber_joint]
  rw [sum_comm]
  simp only [apply_ite (fun z : ℚ => (z : ℝ)), Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast, Rat.cast_zero, ite_mul, zero_mul]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  rw [← mul_sum]
  ring
end Law
end OptimalMaxCut.LongCode

namespace OptimalMaxCut.LongCode.InstanceAdapter
open scoped BigOperators
open Finset MaxCutGames.Foundations.Target
open MaxCutGames.Explicit.MachineOutputContract
open scoped Classical

variable {q : ℕ}
noncomputable def ofInstance (g : Instance q) :
    Game (Fin g.vertices) (Fin g.vertices) (Fin g.constraints.length) q := by
  letI : Nonempty (Fin g.constraints.length) := Fin.pos_iff_nonempty.mp g.constraintCount_positive
  exact {
    rightLaw := Law.fiberMarginal (fun e : Fin g.constraints.length => g.constraints[e].target)
    edgeLaw := Law.fiberConditional (fun e : Fin g.constraints.length => g.constraints[e].target)
    source e := g.constraints[e].source
    permutation e := permutationEquiv g.constraints[e].permutation }

 theorem satisfaction_formula (g : Instance q) (lx ly : Fin g.vertices → Fin q) :
    (ofInstance g).satisfied lx ly =
      (∑ e : Fin g.constraints.length,
        if g.constraints[e].permutation.images[lx g.constraints[e].source] =
          ly g.constraints[e].target then (1 : ℝ) else 0) / g.constraints.length := by
  let : Nonempty (Fin g.constraints.length) := Fin.pos_iff_nonempty.mp g.constraintCount_positive
  unfold Game.satisfied ofInstance
  rw [Law.fiber_average]
  simp only [Fintype.card_fin, permutationEquiv, Equiv.coe_fn_mk]
  congr 1

/-- Occurrences retain their list identity: no parallel edge or denominator is
silently discarded in the adapter. -/
 theorem count_as_sum {n : ℕ} (cs : List (Constraint n q)) (l : Fin n → Fin q) :
    (countSatisfied l cs : ℝ) =
      ∑ e : Fin cs.length, if cs[e].permutation.images[l cs[e].source] =
        l cs[e].target then (1 : ℝ) else 0 := by
  induction cs with
  | nil => simp [countSatisfied]
  | cons c cs ih =>
    simp only [List.length_cons, Fin.sum_univ_succ]
    simp only [countSatisfied, Nat.cast_add, ih, Constraint.satisfied,

      ]
    congr 1
    split_ifs <;> simp_all

 theorem satisfaction_diagonal (g : Instance q) (l : Fin g.vertices → Fin q) :
    (ofInstance g).satisfied l l = (countSatisfied l g.constraints : ℝ) / g.constraints.length := by
  rw [satisfaction_formula, count_as_sum]

noncomputable def merge (g : Instance q) (b : SimpleBipartite g)
    (lx ly : Fin g.vertices → Fin q) : Fin g.vertices → Fin q :=
  fun v => if b.side v then ly v else lx v

 theorem satisfaction_merge (g : Instance q) (b : SimpleBipartite g)
    (lx ly : Fin g.vertices → Fin q) :
    (ofInstance g).satisfied lx ly =
      (countSatisfied (merge g b lx ly) g.constraints : ℝ) / g.constraints.length := by
  rw [satisfaction_formula, count_as_sum]
  congr 1
  apply sum_congr rfl
  intro e _
  simp only [merge, b.sourceSide, b.targetSide, Bool.false_eq_true, ↓reduceIte]

 theorem complete (g : Instance q) (ε : ℝ)
    (h : ∃ l, 1 - ε ≤ (countSatisfied l g.constraints : ℝ) / g.constraints.length) :
    ∃ lx ly, 1 - ε ≤ (ofInstance g).satisfied lx ly := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l, l, (satisfaction_diagonal g l).symm ▸ hl⟩

 theorem sound (g : Instance q) (b : SimpleBipartite g) (δ : ℝ)
    (h : ∀ l, (countSatisfied l g.constraints : ℝ) / g.constraints.length ≤ δ) :
    (ofInstance g).Sound δ := by
  intro lx ly
  rw [satisfaction_merge g b lx ly]
  exact h _
end OptimalMaxCut.LongCode.InstanceAdapter
namespace OptimalMaxCut.LongCode.InstanceAdapter
open scoped BigOperators
open MaxCutGames.Foundations.Target

/-- Fixed binary radix indexing, rather than a chosen `Fintype.equivFin`. -/
def cubeEquiv (q : ℕ) : Cube (Fin q) ≃ Fin (2 ^ q) :=
  (Equiv.arrowCongr (Equiv.refl (Fin q)) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- Row-major indexing before the explicit finite-field blowup. -/
def vertexEquiv (n q : ℕ) : (Fin n × Cube (Fin q)) ≃ Fin (n * 2 ^ q) :=
  (Equiv.prodCongr (Equiv.refl (Fin n)) (cubeEquiv q)).trans finProdFinEquiv

def anchor {q : ℕ} (g : Instance q) : Fin (g.vertices*2^q) :=
  vertexEquiv g.vertices q (g.constraints[0]'(g.constraintCount_positive) |>.source, fun _ => false)

end OptimalMaxCut.LongCode.InstanceAdapter
end OAI

end

-- Blowup.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/
namespace OAI

namespace OptimalMaxCut.Unweighted

open Finset
open scoped BigOperators ComplexConjugate

abbrev Vec (p : ℕ) := Fin 6 → ZMod p

def dot {p : ℕ} (x y : Vec p) : ZMod p := ∑ i, x i * y i

variable {p : ℕ} [Fact p.Prime]

theorem dot_comm (x y : Vec p) : dot x y = dot y x := by
  simp [dot, mul_comm]

def residueSet (w : ℚ) : Finset (ZMod p) :=
  (range ⌊(p : ℚ) * w⌋₊).image (fun j : ℕ => (j : ZMod p))
def vecEquiv : Vec p ≃ Fin (p ^ 6) :=
  (Equiv.arrowCongr (Equiv.refl (Fin 6)) (ZMod.finEquiv p).symm.toEquiv).trans
    finFunctionFinEquiv

/-- Explicit lexicographic indexing of all Np^6 output vertices. -/
def vertexEquiv (N : ℕ) : (Fin N × Vec p) ≃ Fin (N * p ^ 6) :=
  (Equiv.prodCongr (Equiv.refl (Fin N)) vecEquiv).trans finProdFinEquiv
def blowupGraph {N : ℕ} (w : Fin N → Fin N → ℚ) (hw : ∀ u v, w u v = w v u) : Graph where
  vertices := N * p ^ 6
  adj i j :=
    let a := (vertexEquiv N).symm i
    let b := (vertexEquiv N).symm j
    decide (a.1 ≠ b.1 ∧ dot a.2 b.2 ∈ residueSet (w a.1 b.1))
  symmetric i j := by
    dsimp only
    rw [dot_comm, hw]
    simp only [ne_comm]
  loopless i := by simp

/-- The scale is p^12, not the output number of edges. -/
def blowupOutput {N : ℕ} (w : Fin N → Fin N → ℚ) (hw : ∀ u v, w u v = w v u) : ScaledGraph where
  graph := blowupGraph (p := p) w hw
  scale := p ^ 12
  scale_pos := pow_pos (Fact.out : p.Prime).pos _
def searchPrime (m : ℕ) : ℕ :=
  ((List.range (2 * (m + 1) + 1)).find? (fun q => decide (m + 1 < q ∧ q.Prime))).getD 2

theorem searchPrime_spec (m : ℕ) :
    (searchPrime m).Prime ∧ m < searchPrime m ∧ searchPrime m ≤ 2 * (m + 1) := by
  obtain ⟨q, hq, hmq, hqbound⟩ := Nat.exists_prime_lt_and_le_two_mul (m + 1) (by omega)
  have hs : ((List.range (2 * (m + 1) + 1)).find?
      (fun q => decide (m + 1 < q ∧ q.Prime))).isSome := by
    apply List.find?_isSome.mpr
    exact ⟨q, List.mem_range.mpr (by omega), by simp [hmq, hq]⟩
  cases hf : ((List.range (2 * (m + 1) + 1)).find?
      (fun q => decide (m + 1 < q ∧ q.Prime))) with
  | none =>
    rw [hf] at hs
    contradiction
  | some q =>
    have hq' : m + 1 < q ∧ q.Prime := by simpa using List.find?_some hf
    have hq'' := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    simpa only [searchPrime, hf, Option.getD_some] using
      (show q.Prime ∧ m < q ∧ q ≤ 2 * (m + 1) from ⟨hq'.2, by omega, by omega⟩)

def deterministicOutput {N : ℕ} (K : ℕ) (w : Fin N → Fin N → ℚ)
    (hw : ∀ u v, w u v = w v u) : ScaledGraph :=
  let p := searchPrime (K * (N + 1) ^ 2)
  haveI : Fact p.Prime := ⟨(searchPrime_spec _).1⟩
  blowupOutput (p := p) w hw
end OptimalMaxCut.Unweighted
end OAI

end

-- Sampling.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/
namespace OAI.OptimalMaxCut.LongCode
open Finset
noncomputable section
noncomputable def cubePerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Cube (Fin n)) where
  toFun x := fun i => x (π i)
  invFun x := fun i => x (π.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
noncomputable def antipode {n : ℕ} (x : Cube (Fin n)) : Cube (Fin n) := fun i => !(x i)
def bitPairWeightQ (t : ℚ) (a b : Bool) : ℚ :=
  (1 + t * (if a then -1 else 1) * (if b then -1 else 1)) / 4

def corrAverageQ (t : ℚ) : (n : ℕ) → (Cube (Fin n) → Cube (Fin n) → ℚ) → ℚ
  | 0, F => F default default
  | n + 1, F => corrAverageQ t n (fun x y =>
      ∑ a : Bool, ∑ b : Bool, bitPairWeightQ t a b * F (Fin.cons a x) (Fin.cons b y))
theorem corrAverageQ_const (t : ℚ) (n : ℕ) (a : ℚ) : corrAverageQ t n (fun _ _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change corrAverageQ t n _ = _
    convert ih using 2 <;> simp [Fintype.sum_bool, bitPairWeightQ] <;> ring

theorem corrAverageQ_nonneg {t : ℚ} (ht : t ∈ Set.Icc (-1 : ℚ) 1) (n : ℕ)
    (F : Cube (Fin n) → Cube (Fin n) → ℚ) (hF : ∀ x y, 0 ≤ F x y) : 0 ≤ corrAverageQ t n F := by
  induction n with
  | zero => exact hF _ _
  | succ n ih =>
    apply ih; intro x y
    apply sum_nonneg; intro a _; apply sum_nonneg; intro b _; apply mul_nonneg _ (hF _ _)
    cases a <;> cases b <;> simp [bitPairWeightQ] <;> linarith [ht.1, ht.2]

theorem corrAverageQ_sum {I : Type*} [Fintype I] (t : ℚ) (n : ℕ)
    (F : I → Cube (Fin n) → Cube (Fin n) → ℚ) :
    corrAverageQ t n (fun x y => ∑ i, F i x y) = ∑ i, corrAverageQ t n (F i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [corrAverageQ, mul_sum]; rw [← ih]; congr 1; funext x y
    simp only [Fintype.sum_bool, sum_add_distrib]
def jointLaw (t : ℚ) (ht : t ∈ Set.Icc (-1 : ℚ) 1) (n : ℕ) : Law (Cube (Fin n) × Cube (Fin n)) where
  weight p := corrAverageQ t n (fun x y => if (x, y) = p then 1 else 0)
  nonneg p := corrAverageQ_nonneg ht n _ (fun _ _ => by split_ifs <;> norm_num)
  total := by
    rw [← corrAverageQ_sum]
    simpa using corrAverageQ_const t n 1
namespace Law
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Finite conditional sampling; both the law and all output masses are rational. -/
def bind (p : Law I) (q : I → Law J) : Law (I × J) where
  weight x := p.weight x.1 * (q x.1).weight x.2
  nonneg x := mul_nonneg (p.nonneg _) ((q _).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, Law.total, mul_one]

end Law

namespace Game
variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E] {q : ℕ}

/-- Every atom records exactly the finite random choices made by the long-code
Max-Cut test. In particular no real random numbers occur in the construction. -/
def sampleLaw (G : Game X Y E q) (t : ℚ) (ht : t ∈ Set.Icc (-1 : ℚ) 1) :
    Law (Y × (E × (E × (Cube (Fin q) × Cube (Fin q))))) :=
  G.rightLaw.bind (fun y => (G.edgeLaw y).bind (fun _ =>
    (G.edgeLaw y).bind (fun _ => jointLaw t ht q)))

/-- The two actual graph vertices queried at each test atom. -/
def queries (G : Game X Y E q)
    (a : Y × (E × (E × (Cube (Fin q) × Cube (Fin q))))) :
    (X × Cube (Fin q)) × (X × Cube (Fin q)) :=
  ((G.source a.2.1, cubePerm (G.permutation a.2.1) a.2.2.2.1),
   (G.source a.2.2.1, cubePerm (G.permutation a.2.2.1) (antipode a.2.2.2.2)))
end Game
end
end OAI.OptimalMaxCut.LongCode

end

-- Grid.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/
namespace OAI
noncomputable section
namespace OptimalMaxCut.LongCode
open Finset
namespace Law
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Exact aggregation of rational masses; all collisions are added, not
silently treated as different edges. -/
def push (p : Law I) (f : I → J) : Law J where
  weight j := ∑ i, if f i = j then p.weight i else 0
  nonneg j := sum_nonneg (fun i _ => by split_ifs; exact p.nonneg i; exact le_refl 0)
  total := by
    rw [sum_comm]
    simpa using p.total

end Law

/-- A general finite rational law of ordered test endpoints becomes an ordinary
symmetric rational graph by adding both orientations and deleting loops. -/
def aggregate {N : ℕ} (p : Law (Fin N × Fin N)) (u v : Fin N) : ℚ :=
  if u = v then 0 else p.weight (u,v) + p.weight (v,u)

 theorem aggregate_symm {N : ℕ} (p : Law (Fin N × Fin N)) (u v : Fin N) :
    aggregate p u v = aggregate p v u := by
  simp only [aggregate]
  by_cases h : u = v <;> simp [h, eq_comm, add_comm]
namespace Law
variable {I : Type} [Fintype I]

/-- Downward rounding is performed BEFORE aggregation. Thus every output mass
has the same polynomially sized integer denominator; no product of all input
vertex degrees has to be represented as a unary integer. -/
noncomputable def gridWeight (P : ℕ) (a : ℚ) : ℚ := (⌊(P : ℚ) * a⌋₊ : ℚ) / P

 theorem gridWeight_nonneg (P : ℕ) (a : ℚ) : 0 ≤ gridWeight P a := by
  unfold gridWeight; positivity

 theorem gridWeight_le (P : ℕ) (hP : 0 < P) (a : ℚ) (ha : 0 ≤ a) :
    gridWeight P a ≤ a := by
  have hPr : (0 : ℚ) < P := by exact_mod_cast hP
  rw [gridWeight, div_le_iff₀ hPr]
  simpa [mul_comm] using Nat.floor_le (mul_nonneg hPr.le ha)
noncomputable def grid (p : Law I) (P : ℕ) (hP : 0 < P) : Law (Option I) where
  weight
    | none => 1 - ∑ i, gridWeight P (p.weight i)
    | some i => gridWeight P (p.weight i)
  nonneg
    | none => by
        have h := sum_le_sum (fun i (_ : i ∈ (univ : Finset I)) =>
          gridWeight_le P hP (p.weight i) (p.nonneg i))
        rw [p.total] at h
        linarith
    | some i => gridWeight_nonneg _ _
  total := by simp [Fintype.sum_option]
end Law

/-- Lost mass becomes a loop, which is deleted by exactly the original
aggregation. It is never renormalized into non-loop edges. -/
noncomputable def roundedWeights {I : Type} [Fintype I] {N : ℕ}
    (p : Law I) (endpoints : I → Fin N × Fin N) (v0 : Fin N)
    (P : ℕ) (hP : 0 < P) : Fin N → Fin N → ℚ :=
  aggregate ((p.grid P hP).push (fun
    | none => (v0,v0)
    | some i => endpoints i))
namespace Game
open scoped BigOperators
open Finset
open OptimalMaxCut.Unweighted
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E] {q N : ℕ}

abbrev Sample (Y E : Type) (q : ℕ) := Y × (E × (E × (Cube (Fin q) × Cube (Fin q))))

/-- One input-size polynomial denominator, rather than a product of all
vertex degrees. Both grid and unweighting error are uniform over all cuts. -/
def gridSize (Y E : Type) [Fintype Y] [Fintype E] (q K : ℕ) :=
  (K+1) * (Fintype.card (Sample Y E q)+1)

 theorem gridSize_pos (K : ℕ) : 0 < gridSize Y E q K := by
  unfold gridSize; positivity

noncomputable def gridWeights (G : Game X Y E q) (t : ℚ) (ht : t ∈ Set.Icc (-1 : ℚ) 1)
    (enum : X × Cube (Fin q) ≃ Fin N) (anchor : Fin N) (K : ℕ) : Fin N → Fin N → ℚ :=
  roundedWeights (G.sampleLaw t ht) (fun a => (enum (G.queries a).1, enum (G.queries a).2))
    anchor (gridSize Y E q K) (gridSize_pos K)
noncomputable def gridOutput (G : Game X Y E q) (t : ℚ) (ht : t ∈ Set.Icc (-1 : ℚ) 1)
    (enum : X × Cube (Fin q) ≃ Fin N) (anchor : Fin N) (K : ℕ) : ScaledGraph :=
  deterministicOutput (K+1) (G.gridWeights t ht enum anchor K) (aggregate_symm _)
end Game
end OptimalMaxCut.LongCode
namespace OptimalMaxCut.LongCode.InstanceAdapter
open MaxCutGames.Foundations.Target
noncomputable def gridGraph {q : ℕ} (g : Instance q) (t : ℚ)
    (ht : t ∈ Set.Icc (-1:ℚ) 1) (K : ℕ) : ScaledGraph :=
  (ofInstance g).gridOutput t ht (vertexEquiv g.vertices q) (anchor g) K
end OptimalMaxCut.LongCode.InstanceAdapter
end
end OAI

end

-- Runtime.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/

namespace OAI

/-!
Stack-length bounds derived from actual machine transitions. A finite program
has a maximum number of pushes in any one statement. Iterating its transitions
therefore bounds output length by input length plus that constant times elapsed
steps. This proves a consequence of a runtime certificate, not its converse.
-/

namespace MaxCutGames.Foundations.Complexity.Runtime

def statementPushBound {K : Type} {Γ : K → Type} {Λ σ : Type} :
    Turing.TM2.Stmt Γ Λ σ → Nat
  | .push _ _ next => statementPushBound next + 1
  | .peek _ _ next => statementPushBound next
  | .pop _ _ next => statementPushBound next
  | .load _ next => statementPushBound next
  | .branch _ yes no => max (statementPushBound yes) (statementPushBound no)
  | .goto _ => 0
  | .halt => 0

def maxLabelPushes {K : Type} {Γ : K → Type} {Λ σ : Type}
    (program : Λ → Turing.TM2.Stmt Γ Λ σ) : List Λ → Nat
  | [] => 0
  | label :: rest => max (statementPushBound (program label)) (maxLabelPushes program rest)

theorem maxLabelPushes_ge {K : Type} {Γ : K → Type} {Λ σ : Type}
    (program : Λ → Turing.TM2.Stmt Γ Λ σ) (labels : List Λ) (label : Λ)
    (member : label ∈ labels) :
    statementPushBound (program label) ≤ maxLabelPushes program labels := by
  induction labels with
  | nil => simp at member
  | cons first rest ih =>
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih member) (Nat.le_max_right _ _)

/-- The finite maximum is a proof-bound constant, not an operation of the
machine being analyzed. -/
noncomputable def programPushBound (tm : Turing.FinTM2) : Nat :=
  maxLabelPushes tm.m tm.ΛFin.elems.toList

theorem statement_le_programPushBound (tm : Turing.FinTM2) (label : tm.Λ) :
    statementPushBound (tm.m label) ≤ programPushBound tm := by
  apply maxLabelPushes_ge
  simpa using tm.ΛFin.complete label

theorem stepAuxStackLength {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]
    (stmt : Turing.TM2.Stmt Γ Λ σ) (state : σ) (tapes : ∀ k, List (Γ k)) (k : K) :
    ((Turing.TM2.stepAux stmt state tapes).stk k).length ≤
      (tapes k).length + statementPushBound stmt := by
  induction stmt generalizing state tapes with
  | push j f next ih =>
      have changed : ((Function.update tapes j (f state :: tapes j)) k).length ≤
          (tapes k).length + 1 := by
        by_cases same : k = j
        · subst k; simp
        · simp [Function.update, same]
      have h := ih state (Function.update tapes j (f state :: tapes j))
      simp only [Turing.TM2.stepAux, statementPushBound]
      omega
  | peek j f next ih =>
      simpa only [Turing.TM2.stepAux, statementPushBound] using
        ih (f state (tapes j).head?) tapes
  | pop j f next ih =>
      have changed : ((Function.update tapes j (tapes j).tail) k).length ≤
          (tapes k).length := by
        by_cases same : k = j
        · subst k; simp
        · simp [Function.update, same]
      have h := ih (f state (tapes j).head?) (Function.update tapes j (tapes j).tail)
      simp only [Turing.TM2.stepAux, statementPushBound]
      omega
  | load f next ih =>
      simpa only [Turing.TM2.stepAux, statementPushBound] using ih (f state) tapes
  | branch condition yes no ihYes ihNo =>
      cases decision : condition state with
      | false =>
          have h := ihNo state tapes
          have hm := Nat.le_max_right (statementPushBound yes) (statementPushBound no)
          simp only [Turing.TM2.stepAux, statementPushBound, decision, Bool.cond_false]
          omega
      | true =>
          have h := ihYes state tapes
          have hm := Nat.le_max_left (statementPushBound yes) (statementPushBound no)
          simp only [Turing.TM2.stepAux, statementPushBound, decision, Bool.cond_true]
          omega
  | goto f => simp [Turing.TM2.stepAux, statementPushBound]
  | halt => simp [Turing.TM2.stepAux, statementPushBound]

private theorem iterateSizeBound_inline_Runtime {α : Type} (f : α → α) (size : α → Nat) (C : Nat)
    (oneStep : ∀ x, size (f x) ≤ size x + C) (n : Nat) (x : α) :
    size ((f^[n]) x) ≤ size x + n * C := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hs := oneStep ((f^[n]) x)
      have bound : size (f ((f^[n]) x)) ≤ size x + (n + 1) * C := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      simpa only [Function.iterate_succ_apply'] using bound

/-- Resource growth along the actual iterated transition witness. -/
theorem executionSizeBound {σ : Type} (step : σ → Option σ) (size : σ → Nat) (C : Nat)
    (oneStep : ∀ a b, step a = some b → size b ≤ size a + C)
    {start finish : σ} {budget : Nat}
    (execution : StateTransition.EvalsToInTime step start (some finish) budget) :
    size finish ≤ size start + budget * C := by
  let liftedSize : Option σ → Nat := fun state => (state.map size).getD 0
  have liftedStep : ∀ state : Option σ,
      liftedSize (state.bind step) ≤ liftedSize state + C := by
    intro state
    cases state with
    | none => simp [liftedSize]
    | some a =>
        cases transition : step a with
        | none => simp [liftedSize, transition]
        | some b => simpa [liftedSize, transition] using oneStep a b transition
  have bound := iterateSizeBound_inline_Runtime (fun state : Option σ => state.bind step)
    liftedSize C liftedStep execution.steps (some start)
  change liftedSize ((flip bind step)^[execution.steps] (some start)) ≤ _ at bound
  rw [execution.evals_in_steps] at bound
  simp only [liftedSize, Option.map_some, Option.getD_some] at bound
  exact Nat.le_trans bound (Nat.add_le_add_left
    (Nat.mul_le_mul_right C execution.steps_le_m) _)

theorem stepStackLength (tm : Turing.FinTM2) (k : tm.K) (a b : tm.Cfg)
    (transition : tm.step a = some b) :
    (b.stk k).length ≤ (a.stk k).length + programPushBound tm := by
  cases a with
  | mk label state tapes =>
      cases label with
      | none => simp [Turing.FinTM2.step, Turing.TM2.step] at transition
      | some label =>
          have result := Option.some.inj transition
          rw [← result]
          exact Nat.le_trans (stepAuxStackLength _ _ _ _)
            (Nat.add_le_add_left (statement_le_programPushBound tm label) _)

theorem initialStackLength (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((Turing.initList tm input).stk k).length ≤ input.length := by
  simp only [Turing.initList]
  split
  next same => subst k; exact Nat.le_refl _
  next _ => simp

@[simp] theorem haltedOutputLength (tm : Turing.FinTM2) (output : List (tm.Γ tm.k₁)) :
    ((Turing.haltList tm output).stk tm.k₁).length = output.length := by
  simp [Turing.haltList]

theorem outputLength_le (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀))
    (output : List (tm.Γ tm.k₁)) (budget : Nat)
    (execution : Turing.TM2OutputsInTime tm input (some output) budget) :
    output.length ≤ input.length + budget * programPushBound tm := by
  have bound := executionSizeBound tm.step (fun cfg => (cfg.stk tm.k₁).length)
    (programPushBound tm) (stepStackLength tm tm.k₁) execution
  calc
    output.length = ((Turing.haltList tm output).stk tm.k₁).length := (haltedOutputLength tm output).symm
    _ ≤ ((Turing.initList tm input).stk tm.k₁).length + budget * programPushBound tm := bound
    _ ≤ input.length + budget * programPushBound tm :=
      Nat.add_le_add_right (initialStackLength tm input tm.k₁) _

/-- Polynomial-time computation implies a polynomial bound on serialized
output length. This direction is used for intermediate data in composition. -/
theorem encodedOutputLength {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (certificate : Turing.TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤
      (Polynomial.X + Polynomial.C (programPushBound certificate.tm) * certificate.time).eval
        (ea a).length := by
  have bound := outputLength_le certificate.tm _ _ _ (certificate.outputsFun a)
  simpa only [List.length_map, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, Nat.mul_comm] using bound

end MaxCutGames.Foundations.Complexity.Runtime

/-! Exact embedding of a finite-stack program into disjoint stacks and labels.
An original halt can either halt or enter an explicit continuation label.
The simulation preserves all extra stacks and the second state component. -/

namespace MaxCutGames.Foundations.Complexity.MachineEmbedding

open Turing.TM2

variable {K E Λ Λextra σ τ : Type} {Γ : K → Type} {Δ : E → Type}

abbrev Alphabet (Γ : K → Type) (Δ : E → Type) : K ⊕ E → Type
  | .inl k => Γ k
  | .inr e => Δ e

def tapes (source : ∀ k, List (Γ k)) (extra : ∀ e, List (Δ e)) :
    ∀ j, List (Alphabet Γ Δ j)
  | .inl k => source k
  | .inr e => extra e

@[simp] theorem tapes_inl (source : ∀ k, List (Γ k)) (extra : ∀ e, List (Δ e))
    (k : K) : tapes source extra (.inl k) = source k := rfl

@[simp] theorem tapes_inr (source : ∀ k, List (Γ k)) (extra : ∀ e, List (Δ e))
    (e : E) : tapes source extra (.inr e) = extra e := rfl

def label (haltTarget : Option (Λ ⊕ Λextra)) : Option Λ → Option (Λ ⊕ Λextra)
  | none => haltTarget
  | some l => some (.inl l)

def configuration (haltTarget : Option (Λ ⊕ Λextra)) (extraState : τ)
    (extraTapes : ∀ e, List (Δ e)) (c : Cfg Γ Λ σ) :
    Cfg (Alphabet Γ Δ) (Λ ⊕ Λextra) (σ × τ) where
  l := label haltTarget c.l
  var := (c.var, extraState)
  stk := tapes c.stk extraTapes

def statement (haltTarget : Option (Λ ⊕ Λextra)) :
    Stmt Γ Λ σ → Stmt (Alphabet Γ Δ) (Λ ⊕ Λextra) (σ × τ)
  | .push k f next => .push (.inl k) (fun st => f st.1) (statement haltTarget next)
  | .peek k f next => .peek (.inl k) (fun st v => (f st.1 v, st.2))
      (statement haltTarget next)
  | .pop k f next => .pop (.inl k) (fun st v => (f st.1 v, st.2))
      (statement haltTarget next)
  | .load f next => .load (fun st => (f st.1, st.2)) (statement haltTarget next)
  | .branch f yes no => .branch (fun st => f st.1)
      (statement haltTarget yes) (statement haltTarget no)
  | .goto f => .goto (fun st => .inl (f st.1))
  | .halt => match haltTarget with
      | none => .halt
      | some l => .goto (fun _ => l)

variable [DecidableEq K] [DecidableEq E]

theorem tapes_update (source : ∀ k, List (Γ k)) (extra : ∀ e, List (Δ e))
    (k : K) (value : List (Γ k)) :
    tapes (Function.update source k value) extra =
      Function.update (tapes source extra) (.inl k) value := by
  funext j
  cases j with
  | inl j =>
    by_cases h : j = k
    · subst j
      simp [Function.update]
    · simp [Function.update, h]
  | inr e => simp [Function.update]

/-- One finite statement executes identically on the original stacks and state.
The entire statement is simulated in exactly one TM2 transition. -/
theorem stepAux_simulation (haltTarget : Option (Λ ⊕ Λextra))
    (extraState : τ) (extraTapes : ∀ e, List (Δ e))
    (q : Stmt Γ Λ σ) (state : σ) (source : ∀ k, List (Γ k)) :
    stepAux (statement haltTarget q) (state, extraState) (tapes source extraTapes) =
      configuration haltTarget extraState extraTapes (stepAux q state source) := by
  induction q generalizing state source with
  | push k f next ih =>
    simp only [statement, stepAux, tapes_inl]
    rw [← tapes_update]
    exact ih state (Function.update source k (f state :: source k))
  | peek k f next ih =>
    simpa only [statement, stepAux, tapes_inl] using
      ih (f state (source k).head?) source
  | pop k f next ih =>
    simp only [statement, stepAux, tapes_inl]
    rw [← tapes_update]
    exact ih (f state (source k).head?) (Function.update source k (source k).tail)
  | load f next ih =>
    simpa only [statement, stepAux] using ih (f state) source
  | branch f yes no ihYes ihNo =>
    cases h : f state with
    | false => simpa only [statement, stepAux, h, Bool.cond_false] using ihNo state source
    | true => simpa only [statement, stepAux, h, Bool.cond_true] using ihYes state source
  | goto f => rfl
  | halt => cases haltTarget <;> rfl

theorem stepAux_preserves_extra_state (haltTarget : Option (Λ ⊕ Λextra))
    (extraState : τ) (extraTapes : ∀ e, List (Δ e))
    (q : Stmt Γ Λ σ) (state : σ) (source : ∀ k, List (Γ k)) :
    (stepAux (statement haltTarget q) (state, extraState)
      (tapes source extraTapes)).var.2 = extraState := by
  rw [stepAux_simulation]
  rfl

theorem stepAux_preserves_extra_tape (haltTarget : Option (Λ ⊕ Λextra))
    (extraState : τ) (extraTapes : ∀ e, List (Δ e))
    (q : Stmt Γ Λ σ) (state : σ) (source : ∀ k, List (Γ k)) (e : E) :
    (stepAux (statement haltTarget q) (state, extraState)
      (tapes source extraTapes)).stk (.inr e) = extraTapes e := by
  rw [stepAux_simulation]
  rfl

def program (haltTarget : Option (Λ ⊕ Λextra)) (source : Λ → Stmt Γ Λ σ)
    (extra : Λextra → Stmt (Alphabet Γ Δ) (Λ ⊕ Λextra) (σ × τ)) :
    Λ ⊕ Λextra → Stmt (Alphabet Γ Δ) (Λ ⊕ Λextra) (σ × τ)
  | .inl l => statement haltTarget (source l)
  | .inr l => extra l

theorem step_running (haltTarget : Option (Λ ⊕ Λextra))
    (extraState : τ) (extraTapes : ∀ e, List (Δ e))
    (source : Λ → Stmt Γ Λ σ)
    (extra : Λextra → Stmt (Alphabet Γ Δ) (Λ ⊕ Λextra) (σ × τ))
    (l : Λ) (state : σ) (sourceTapes : ∀ k, List (Γ k)) :
    step (program haltTarget source extra)
      (configuration haltTarget extraState extraTapes ⟨some l, state, sourceTapes⟩) =
      some (configuration haltTarget extraState extraTapes
        (stepAux (source l) state sourceTapes)) := by
  change some (stepAux (statement haltTarget (source l)) (state, extraState)
    (tapes sourceTapes extraTapes)) = _
  rw [stepAux_simulation]

theorem step_simulation (haltTarget : Option (Λ ⊕ Λextra))
    (extraState : τ) (extraTapes : ∀ e, List (Δ e))
    (source : Λ → Stmt Γ Λ σ)
    (extra : Λextra → Stmt (Alphabet Γ Δ) (Λ ⊕ Λextra) (σ × τ))
    (a b : Cfg Γ Λ σ) (h : step source a = some b) :
    step (program haltTarget source extra)
      (configuration haltTarget extraState extraTapes a) =
      some (configuration haltTarget extraState extraTapes b) := by
  cases a with
  | mk l state sourceTapes =>
    cases l with
    | none => simp [step] at h
    | some l =>
      have hb : stepAux (source l) state sourceTapes = b := Option.some.inj h
      rw [← hb]
      exact step_running haltTarget extraState extraTapes source extra l state sourceTapes

end MaxCutGames.Foundations.Complexity.MachineEmbedding

/-!
Execution transport and polynomial budget arithmetic for genuine TM2 sequential
composition. These lemmas preserve actual transition witnesses. The four-phase
lemma requires all phases to be executions of the same combined program; it is
not a replacement for constructing that program and proving its tape handoffs.
-/

namespace MaxCutGames.Foundations.Complexity.MachineComposition

def advance {σ : Type} (step : σ → Option σ) (state : Option σ) : Option σ :=
  state.bind step

@[simp] theorem advance_none {σ : Type} (step : σ → Option σ) :
    advance step none = none := rfl

@[simp] theorem advance_some {σ : Type} (step : σ → Option σ) (state : σ) :
    advance step (some state) = step state := rfl

@[simp] theorem advance_iterate_none {σ : Type} (step : σ → Option σ) (n : Nat) :
    (advance step)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, advance_none]

theorem liftSuccessfulTrace {σ τ : Type} (source : σ → Option σ)
    (target : τ → Option τ) (embed : σ → τ)
    (simulation : ∀ a b, source a = some b → target (embed a) = some (embed b))
    (n : Nat) (start finish : σ)
    (trace : (advance source)^[n] (some start) = some finish) :
    (advance target)^[n] (some (embed start)) = some (embed finish) := by
  induction n generalizing start with
  | zero =>
      have same := Option.some.inj trace
      cases same
      rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply] at trace ⊢
      change (advance source)^[n] (source start) = some finish at trace
      change (advance target)^[n] (target (embed start)) = some (embed finish)
      cases firstStep : source start with
      | none =>
          rw [firstStep, advance_iterate_none] at trace
          contradiction
      | some intermediate =>
          rw [firstStep] at trace
          rw [simulation start intermediate firstStep]
          exact ih intermediate trace

def liftExecutionInTime {σ τ : Type} (source : σ → Option σ)
    (target : τ → Option τ) (embed : σ → τ)
    (simulation : ∀ a b, source a = some b → target (embed a) = some (embed b))
    {start finish : σ} {budget : Nat}
    (execution : StateTransition.EvalsToInTime source start (some finish) budget) :
    StateTransition.EvalsToInTime target (embed start) (some (embed finish)) budget where
  steps := execution.steps
  evals_in_steps := by
    have sourceTrace := execution.evals_in_steps
    change (advance source)^[execution.steps] (some start) = some finish at sourceTrace
    change (advance target)^[execution.steps] (some (embed start)) = some (embed finish)
    exact liftSuccessfulTrace source target embed simulation execution.steps start finish sourceTrace
  steps_le_m := execution.steps_le_m

@[simp] theorem liftExecutionInTime_steps {σ τ : Type} (source : σ → Option σ)
    (target : τ → Option τ) (embed : σ → τ)
    (simulation : ∀ a b, source a = some b → target (embed a) = some (embed b))
    {start finish : σ} {budget : Nat}
    (execution : StateTransition.EvalsToInTime source start (some finish) budget) :
    (liftExecutionInTime source target embed simulation execution).steps = execution.steps := rfl

/-- The checked disjoint-stack embedding transports a complete successful run
with no additional transitions, including its final jump to a bridge label. -/
def embeddedExecution {K E Λ Λextra σ τ : Type} {Γ : K → Type} {Δ : E → Type}
    [DecidableEq K] [DecidableEq E]
    (haltTarget : Option (Λ ⊕ Λextra)) (extraState : τ)
    (extraTapes : ∀ e, List (Δ e))
    (source : Λ → Turing.TM2.Stmt Γ Λ σ)
    (extra : Λextra → Turing.TM2.Stmt (MachineEmbedding.Alphabet Γ Δ)
      (Λ ⊕ Λextra) (σ × τ))
    {start finish : Turing.TM2.Cfg Γ Λ σ} {budget : Nat}
    (execution : StateTransition.EvalsToInTime (Turing.TM2.step source)
      start (some finish) budget) :
    StateTransition.EvalsToInTime (Turing.TM2.step (MachineEmbedding.program haltTarget source extra))
      (MachineEmbedding.configuration haltTarget extraState extraTapes start)
      (some (MachineEmbedding.configuration haltTarget extraState extraTapes finish)) budget :=
  liftExecutionInTime (Turing.TM2.step source)
    (Turing.TM2.step (MachineEmbedding.program haltTarget source extra))
    (MachineEmbedding.configuration haltTarget extraState extraTapes)
    (MachineEmbedding.step_simulation haltTarget extraState extraTapes source extra) execution

theorem natPolynomial_eval_mono (p : Polynomial Nat) {a b : Nat} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial degree coefficient =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left coefficient (Nat.pow_le_pow_left h degree)

/-- Two reversal transfers each consume `intermediateLength + 1` transitions. -/
noncomputable def compositionPolynomial (first second intermediate : Polynomial Nat) : Polynomial Nat :=
  first + Polynomial.C 2 * (intermediate + 1) + second.comp intermediate

theorem compositionBudget_le (first second intermediate : Polynomial Nat)
    (inputLength intermediateLength : Nat)
    (intermediateBound : intermediateLength ≤ intermediate.eval inputLength) :
    first.eval inputLength + 2 * (intermediateLength + 1) + second.eval intermediateLength ≤
      (compositionPolynomial first second intermediate).eval inputLength := by
  have secondBound := natPolynomial_eval_mono second intermediateBound
  have transferBound := Nat.mul_le_mul_left 2 (Nat.add_le_add_right intermediateBound 1)
  simp only [compositionPolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_comp]
  omega

def fourPhaseExecution {σ : Type} (step : σ → Option σ)
    (start afterFirst afterTransfer₁ afterTransfer₂ : σ) (finish : Option σ)
    (first second intermediate : Polynomial Nat) (inputLength intermediateLength : Nat)
    (intermediateBound : intermediateLength ≤ intermediate.eval inputLength)
    (runFirst : StateTransition.EvalsToInTime step start (some afterFirst) (first.eval inputLength))
    (transfer₁ : StateTransition.EvalsToInTime step afterFirst (some afterTransfer₁)
      (intermediateLength + 1))
    (transfer₂ : StateTransition.EvalsToInTime step afterTransfer₁ (some afterTransfer₂)
      (intermediateLength + 1))
    (runSecond : StateTransition.EvalsToInTime step afterTransfer₂ finish
      (second.eval intermediateLength)) :
    StateTransition.EvalsToInTime step start finish
      ((compositionPolynomial first second intermediate).eval inputLength) := by
  let firstTwo := StateTransition.EvalsToInTime.trans step _ _ start afterFirst
    (some afterTransfer₁) runFirst transfer₁
  let firstThree := StateTransition.EvalsToInTime.trans step _ _ start afterTransfer₁
    (some afterTransfer₂) firstTwo transfer₂
  let allFour := StateTransition.EvalsToInTime.trans step _ _ start afterTransfer₂
    finish firstThree runSecond
  refine {
    toEvalsTo := allFour.toEvalsTo
    steps_le_m := Nat.le_trans allFour.steps_le_m ?_
  }
  have bounded := compositionBudget_le first second intermediate inputLength intermediateLength
    intermediateBound
  omega

end MaxCutGames.Foundations.Complexity.MachineComposition

/-!
# Certified reversal and relabeling between finite alphabets

The actual TM2 machine transfers a list over a finite alphabet `α` to a second
stack over `β`, reverses its order, and applies a fixed map `f : α → β` to each
symbol. The trace has exactly `input.length + 1` transitions. An explicit
fallback symbol makes the push expression total, including the unused branch
where the internal register is empty.

This primitive supports machine composition when intermediate stack alphabets
differ. It does not yet implement the Unique Games reduction.
-/

namespace MaxCutGames.Reduction.MachineTransfer

open Turing

abbrev alphabet (α β : Type) : Bool → Type
  | false => α
  | true => β

variable {α β : Type} [Fintype α] [Fintype β]

def loop (f : α → β) (fallback : β) :
    TM2.Stmt (alphabet α β) Unit (Option β) :=
  .pop false (fun _ head => head.map f)
    (.branch Option.isSome
      (.push true (fun state => state.getD fallback) (.goto fun _ => ()))
      .halt)

def machine (f : α → β) (fallback : β) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := alphabet α β
  Λ := Unit
  main := ()
  σ := Option β
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype α)
  m _ := loop f fallback

def tapeStacks (input : List α) (output : List β) :
    (side : Bool) → List (alphabet α β side)
  | false => input
  | true => output

def running (f : α → β) (fallback : β) (input : List α) (output : List β)
    (state : Option β) : (machine f fallback).Cfg :=
  ⟨some (), state, tapeStacks input output⟩

def halted (f : α → β) (fallback : β) (output : List β) : (machine f fallback).Cfg :=
  ⟨none, none, tapeStacks (α := α) [] output⟩

omit [Fintype α] [Fintype β] in
private theorem update_input_inline_MachineTransfer (input replacement : List α) (output : List β) :
    Function.update (tapeStacks input output) false replacement = tapeStacks replacement output := by
  funext side
  cases side <;> rfl

omit [Fintype α] [Fintype β] in
private theorem update_output_inline_MachineTransfer (input : List α) (output replacement : List β) :
    Function.update (tapeStacks input output) true replacement = tapeStacks input replacement := by
  funext side
  cases side <;> rfl

theorem step_empty (f : α → β) (fallback : β) (output : List β) (state : Option β) :
    (machine f fallback).step (running f fallback [] output state) =
      some (halted f fallback output) := by
  change some (TM2.stepAux (loop f fallback) state (tapeStacks (α := α) [] output)) = _
  simp [loop, TM2.stepAux, tapeStacks, halted, Function.update]
  rw [update_input_inline_MachineTransfer]
  rfl

theorem step_cons (f : α → β) (fallback : β) (head : α) (input : List α)
    (output : List β) (state : Option β) :
    (machine f fallback).step (running f fallback (head :: input) output state) =
      some (running f fallback input (f head :: output) (some (f head))) := by
  change some (TM2.stepAux (loop f fallback) state (tapeStacks (head :: input) output)) = _
  simp [loop, TM2.stepAux, tapeStacks, running, Function.update]
  rw [update_input_inline_MachineTransfer, update_output_inline_MachineTransfer]
  rfl

def next (f : α → β) (fallback : β) (configuration : Option (machine f fallback).Cfg) :
    Option (machine f fallback).Cfg := configuration.bind (machine f fallback).step

/-- Exact actual-machine trace, for any accumulator and internal register. -/
theorem transfer_steps (f : α → β) (fallback : β) (input : List α) (output : List β)
    (state : Option β) :
    (next f fallback)^[input.length + 1] (some (running f fallback input output state)) =
      some (halted f fallback (input.reverse.map f ++ output)) := by
  induction input generalizing output state with
  | nil =>
    simpa only [List.length_nil, Nat.zero_add, Function.iterate_one, next,
      Option.bind_some, List.reverse_nil, List.map_nil, List.nil_append]
      using step_empty f fallback output state
  | cons head input ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (next f fallback)^[input.length + 1]
      ((machine f fallback).step (running f fallback (head :: input) output state)) = _
    rw [step_cons, ih]
    simp only [List.reverse_cons, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append]

theorem initList_eq (f : α → β) (fallback : β) (input : List α) :
    initList (machine f fallback) input = running f fallback input [] none := by
  unfold initList running
  congr 1
  funext side
  cases side <;> rfl

theorem haltList_eq (f : α → β) (fallback : β) (output : List β) :
    haltList (machine f fallback) output = halted f fallback output := by
  unfold haltList halted
  congr 1
  funext side
  cases side <;> rfl

theorem transfer_init_steps (f : α → β) (fallback : β) (input : List α) :
    (next f fallback)^[input.length + 1] (some (initList (machine f fallback) input)) =
      some (haltList (machine f fallback) (input.reverse.map f)) := by
  erw [initList_eq, haltList_eq]
  simpa only [List.append_nil] using! transfer_steps f fallback input [] none

def outputsInTime (f : α → β) (fallback : β) (input : List α) :
    TM2OutputsInTime (machine f fallback) input (some (input.reverse.map f))
      (input.length + 1) where
  steps := input.length + 1
  evals_in_steps := transfer_init_steps f fallback input
  steps_le_m := Nat.le_refl _

@[simp] theorem outputsInTime_steps (f : α → β) (fallback : β) (input : List α) :
    (outputsInTime f fallback input).steps = input.length + 1 := rfl

/-- A genuine finite-machine certificate with identity encodings and bound `X+1`. -/
noncomputable def computableInPolyTime (f : α → β) (fallback : β) :
    TM2ComputableInPolyTime (id : List α → List α) (id : List β → List β)
      (fun input => input.reverse.map f) where
  tm := machine f fallback
  inputAlphabet := Equiv.refl α
  outputAlphabet := Equiv.refl β
  time := Polynomial.X + 1
  outputsFun input := by
    change TM2OutputsInTime (machine f fallback) (input.map id)
      (some ((input.reverse.map f).map id))
      ((Polynomial.X + 1 : Polynomial Nat).eval input.length)
    have hi := @List.map_id ((machine f fallback).Γ (machine f fallback).k₀) input
    have ho := @List.map_id ((machine f fallback).Γ (machine f fallback).k₁) (input.reverse.map f)
    erw [hi, ho]
    simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      using outputsInTime f fallback input

variable {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]

def exitAt (dst : K) (exit : Option Λ) : TM2.Stmt Γ Λ (σ × Option (Γ dst)) :=
  match exit with
  | none => .halt
  | some label => .goto fun _ => label

def loopAt (src dst : K) (f : Γ src → Γ dst) (fallback : Γ dst)
    (loopLabel : Λ) (exit : Option Λ) : TM2.Stmt Γ Λ (σ × Option (Γ dst)) :=
  .pop src (fun state head => (state.1, head.map f))
    (.branch (fun state => state.2.isSome)
      (.push dst (fun state => state.2.getD fallback) (.goto fun _ => loopLabel))
      (exitAt dst exit))

def tapesAt (src dst : K) (base : (k : K) → List (Γ k))
    (input : List (Γ src)) (output : List (Γ dst)) : (k : K) → List (Γ k) :=
  Function.update (Function.update base src input) dst output

@[simp] theorem tapesAt_src (src dst : K) (distinct : src ≠ dst)
    (base : (k : K) → List (Γ k)) (input : List (Γ src)) (output : List (Γ dst)) :
    tapesAt src dst base input output src = input := by
  simp [tapesAt, distinct]

@[simp] theorem tapesAt_dst (src dst : K)
    (base : (k : K) → List (Γ k)) (input : List (Γ src)) (output : List (Γ dst)) :
    tapesAt src dst base input output dst = output := by
  simp [tapesAt]

theorem tapesAt_other (src dst k : K) (notSrc : k ≠ src) (notDst : k ≠ dst)
    (base : (k : K) → List (Γ k)) (input : List (Γ src)) (output : List (Γ dst)) :
    tapesAt src dst base input output k = base k := by
  simp [tapesAt, notSrc, notDst]

@[simp] theorem tapesAt_self (src dst : K) (base : (k : K) → List (Γ k)) :
    tapesAt src dst base (base src) (base dst) = base := by
  simp [tapesAt]

private theorem update_tapesAt_src_inline_MachineTransfer (src dst : K) (distinct : src ≠ dst)
    (base : (k : K) → List (Γ k)) (input replacement : List (Γ src))
    (output : List (Γ dst)) :
    Function.update (tapesAt src dst base input output) src replacement =
      tapesAt src dst base replacement output := by
  funext k
  by_cases hs : k = src
  · subst k
    simp [tapesAt, distinct]
  · by_cases hd : k = dst
    · subst k
      simp [tapesAt, Ne.symm distinct]
    · simp [tapesAt, hs, hd]

private theorem update_tapesAt_dst_inline_MachineTransfer (src dst : K)
    (base : (k : K) → List (Γ k)) (input : List (Γ src))
    (output replacement : List (Γ dst)) :
    Function.update (tapesAt src dst base input output) dst replacement =
      tapesAt src dst base input replacement := by
  funext k
  by_cases hd : k = dst
  · subst k
    simp [tapesAt]
  · simp [tapesAt, hd]

def nextAt (dst : K) (program : Λ → TM2.Stmt Γ Λ (σ × Option (Γ dst)))
    (configuration : Option (TM2.Cfg Γ Λ (σ × Option (Γ dst)))) :
    Option (TM2.Cfg Γ Λ (σ × Option (Γ dst))) :=
  configuration.bind (TM2.step program)

theorem stepAt_empty (src dst : K) (distinct : src ≠ dst)
    (f : Γ src → Γ dst) (fallback : Γ dst) (loopLabel : Λ) (exit : Option Λ)
    (program : Λ → TM2.Stmt Γ Λ (σ × Option (Γ dst)))
    (atLoop : program loopLabel = loopAt src dst f fallback loopLabel exit)
    (base : (k : K) → List (Γ k)) (output : List (Γ dst))
    (ambient : σ) (register : Option (Γ dst)) :
    TM2.step program ⟨some loopLabel, (ambient, register), tapesAt src dst base [] output⟩ =
      some ⟨exit, (ambient, none), tapesAt src dst base [] output⟩ := by
  change some (TM2.stepAux (program loopLabel) (ambient, register)
    (tapesAt src dst base [] output)) = _
  rw [atLoop]
  cases exit <;>
    simp [loopAt, exitAt, TM2.stepAux, tapesAt_src, distinct, update_tapesAt_src_inline_MachineTransfer]

theorem stepAt_cons (src dst : K) (distinct : src ≠ dst)
    (f : Γ src → Γ dst) (fallback : Γ dst) (loopLabel : Λ) (exit : Option Λ)
    (program : Λ → TM2.Stmt Γ Λ (σ × Option (Γ dst)))
    (atLoop : program loopLabel = loopAt src dst f fallback loopLabel exit)
    (base : (k : K) → List (Γ k)) (head : Γ src) (input : List (Γ src))
    (output : List (Γ dst)) (ambient : σ) (register : Option (Γ dst)) :
    TM2.step program
      ⟨some loopLabel, (ambient, register), tapesAt src dst base (head :: input) output⟩ =
      some ⟨some loopLabel, (ambient, some (f head)),
        tapesAt src dst base input (f head :: output)⟩ := by
  change some (TM2.stepAux (program loopLabel) (ambient, register)
    (tapesAt src dst base (head :: input) output)) = _
  rw [atLoop]
  simp [loopAt, TM2.stepAux, tapesAt_src, tapesAt_dst, distinct,
    update_tapesAt_src_inline_MachineTransfer, update_tapesAt_dst_inline_MachineTransfer]

/-- Placement-aware exact transfer, preserving all ambient state and other tapes.
The optional exit label is reached in the same final empty-pop transition. -/
theorem transferAt_steps (src dst : K) (distinct : src ≠ dst)
    (f : Γ src → Γ dst) (fallback : Γ dst) (loopLabel : Λ) (exit : Option Λ)
    (program : Λ → TM2.Stmt Γ Λ (σ × Option (Γ dst)))
    (atLoop : program loopLabel = loopAt src dst f fallback loopLabel exit)
    (base : (k : K) → List (Γ k)) (input : List (Γ src)) (output : List (Γ dst))
    (ambient : σ) (register : Option (Γ dst)) :
    (nextAt dst program)^[input.length + 1]
      (some ⟨some loopLabel, (ambient, register), tapesAt src dst base input output⟩) =
      some ⟨exit, (ambient, none), tapesAt src dst base [] (input.reverse.map f ++ output)⟩ := by
  induction input generalizing output register with
  | nil =>
    simpa only [List.length_nil, Nat.zero_add, Function.iterate_one, nextAt,
      Option.bind_some, List.reverse_nil, List.map_nil, List.nil_append]
      using stepAt_empty src dst distinct f fallback loopLabel exit program atLoop base output
        ambient register
  | cons head input ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (nextAt dst program)^[input.length + 1]
      (TM2.step program
        ⟨some loopLabel, (ambient, register), tapesAt src dst base (head :: input) output⟩) = _
    rw [stepAt_cons src dst distinct f fallback loopLabel exit program atLoop, ih]
    simp only [List.reverse_cons, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append]

/-- The same trace starting with an arbitrary actual ambient tape family. -/
theorem transferAt_fromTapes (src dst : K) (distinct : src ≠ dst)
    (f : Γ src → Γ dst) (fallback : Γ dst) (loopLabel : Λ) (exit : Option Λ)
    (program : Λ → TM2.Stmt Γ Λ (σ × Option (Γ dst)))
    (atLoop : program loopLabel = loopAt src dst f fallback loopLabel exit)
    (base : (k : K) → List (Γ k)) (ambient : σ) (register : Option (Γ dst)) :
    (nextAt dst program)^[(base src).length + 1]
      (some ⟨some loopLabel, (ambient, register), base⟩) =
      some ⟨exit, (ambient, none),
        tapesAt src dst base [] ((base src).reverse.map f ++ base dst)⟩ := by
  simpa only [tapesAt_self] using
    transferAt_steps src dst distinct f fallback loopLabel exit program atLoop base
      (base src) (base dst) ambient register

/-- A timed execution witness suitable for composing this bridge with other
phases of the same actual transition system. -/
def transferAtInTime (src dst : K) (distinct : src ≠ dst)
    (f : Γ src → Γ dst) (fallback : Γ dst) (loopLabel : Λ) (exit : Option Λ)
    (program : Λ → TM2.Stmt Γ Λ (σ × Option (Γ dst)))
    (atLoop : program loopLabel = loopAt src dst f fallback loopLabel exit)
    (base : (k : K) → List (Γ k)) (ambient : σ) (register : Option (Γ dst)) :
    StateTransition.EvalsToInTime (TM2.step program)
      ⟨some loopLabel, (ambient, register), base⟩
      (some ⟨exit, (ambient, none),
        tapesAt src dst base [] ((base src).reverse.map f ++ base dst)⟩)
      ((base src).length + 1) where
  steps := (base src).length + 1
  evals_in_steps := transferAt_fromTapes src dst distinct f fallback loopLabel exit
    program atLoop base ambient register
  steps_le_m := Nat.le_refl _

end MaxCutGames.Reduction.MachineTransfer

end OAI

end

-- Control.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/
namespace OAI
namespace MaxCutGames.Foundations.Complexity.MachineControl

open Turing.TM2

variable {K Λ Λ' σ σ' : Type} {Γ : K → Type}

def configuration (labels : Λ → Λ') (states : σ ≃ σ') (c : Cfg Γ Λ σ) :
    Cfg Γ Λ' σ' where
  l := c.l.map labels
  var := states c.var
  stk := c.stk

def statement (labels : Λ → Λ') (states : σ ≃ σ') : Stmt Γ Λ σ → Stmt Γ Λ' σ'
  | .push k f next => .push k (fun st => f (states.symm st)) (statement labels states next)
  | .peek k f next => .peek k (fun st v => states (f (states.symm st) v))
      (statement labels states next)
  | .pop k f next => .pop k (fun st v => states (f (states.symm st) v))
      (statement labels states next)
  | .load f next => .load (fun st => states (f (states.symm st)))
      (statement labels states next)
  | .branch f yes no => .branch (fun st => f (states.symm st))
      (statement labels states yes) (statement labels states no)
  | .goto f => .goto (fun st => labels (f (states.symm st)))
  | .halt => .halt

variable [DecidableEq K]

theorem stepAux_simulation (labels : Λ → Λ') (states : σ ≃ σ')
    (q : Stmt Γ Λ σ) (state : σ) (tapes : ∀ k, List (Γ k)) :
    stepAux (statement labels states q) (states state) tapes =
      configuration labels states (stepAux q state tapes) := by
  induction q generalizing state tapes with
  | push k f next ih =>
    simpa only [statement, stepAux, Equiv.symm_apply_apply] using
      ih state (Function.update tapes k (f state :: tapes k))
  | peek k f next ih =>
    simpa only [statement, stepAux, Equiv.symm_apply_apply] using
      ih (f state (tapes k).head?) tapes
  | pop k f next ih =>
    simpa only [statement, stepAux, Equiv.symm_apply_apply] using
      ih (f state (tapes k).head?) (Function.update tapes k (tapes k).tail)
  | load f next ih =>
    simpa only [statement, stepAux, Equiv.symm_apply_apply] using ih (f state) tapes
  | branch f yes no ihYes ihNo =>
    cases h : f state with
    | false =>
      simpa only [statement, stepAux, Equiv.symm_apply_apply, h, Bool.cond_false] using
        ihNo state tapes
    | true =>
      simpa only [statement, stepAux, Equiv.symm_apply_apply, h, Bool.cond_true] using
        ihYes state tapes
  | goto f => simp [statement, stepAux, configuration]
  | halt => rfl

def program (labels : Λ ≃ Λ') (states : σ ≃ σ') (source : Λ → Stmt Γ Λ σ) :
    Λ' → Stmt Γ Λ' σ' := fun l => statement labels states (source (labels.symm l))

/-- The renamed program is conjugate to the original transition function,
including the halted configuration. -/
theorem step_simulation (labels : Λ ≃ Λ') (states : σ ≃ σ')
    (source : Λ → Stmt Γ Λ σ) (c : Cfg Γ Λ σ) :
    step (program labels states source) (configuration labels states c) =
      (step source c).map (configuration labels states) := by
  cases c with
  | mk l state tapes =>
    cases l with
    | none => rfl
    | some l =>
      change some (stepAux (statement labels states (source (labels.symm (labels l))))
        (states state) tapes) = _
      rw [Equiv.symm_apply_apply, stepAux_simulation]
      rfl

end MaxCutGames.Foundations.Complexity.MachineControl

/-! Static exchange of the first two groups of stacks. Symbol types and stack
contents are retained exactly; no machine transition is spent on this layout
change. This aligns the two component machines in sequential composition. -/

namespace MaxCutGames.Foundations.Complexity.MachineStackSwap

open Turing.TM2

variable {A B C Λ σ : Type}
  {ΓA : A → Type} {ΓB : B → Type} {ΓC : C → Type}

abbrev Alphabet (ΓA : A → Type) (ΓB : B → Type) (ΓC : C → Type) :=
  MachineEmbedding.Alphabet ΓA (MachineEmbedding.Alphabet ΓB ΓC)

def tapes (source : ∀ k, List (Alphabet ΓA ΓB ΓC k)) :
    ∀ j, List (Alphabet ΓB ΓA ΓC j)
  | .inl b => source (.inr (.inl b))
  | .inr (.inl a) => source (.inl a)
  | .inr (.inr c) => source (.inr (.inr c))

@[simp] theorem tapes_first (source : ∀ k, List (Alphabet ΓA ΓB ΓC k)) (a : A) :
    tapes source (.inr (.inl a)) = source (.inl a) := rfl
@[simp] theorem tapes_second (source : ∀ k, List (Alphabet ΓA ΓB ΓC k)) (b : B) :
    tapes source (.inl b) = source (.inr (.inl b)) := rfl
@[simp] theorem tapes_third (source : ∀ k, List (Alphabet ΓA ΓB ΓC k)) (c : C) :
    tapes source (.inr (.inr c)) = source (.inr (.inr c)) := rfl

theorem tapes_involutive (source : ∀ k, List (Alphabet ΓA ΓB ΓC k)) :
    tapes (tapes source) = source := by
  funext k
  rcases k with a | b | c <;> rfl

def configuration (c : Cfg (Alphabet ΓA ΓB ΓC) Λ σ) :
    Cfg (Alphabet ΓB ΓA ΓC) Λ σ where
  l := c.l
  var := c.var
  stk := tapes c.stk

def statement : Stmt (Alphabet ΓA ΓB ΓC) Λ σ → Stmt (Alphabet ΓB ΓA ΓC) Λ σ
  | .push (.inl a) f next => .push (.inr (.inl a)) f (statement next)
  | .push (.inr (.inl b)) f next => .push (.inl b) f (statement next)
  | .push (.inr (.inr c)) f next => .push (.inr (.inr c)) f (statement next)
  | .peek (.inl a) f next => .peek (.inr (.inl a)) f (statement next)
  | .peek (.inr (.inl b)) f next => .peek (.inl b) f (statement next)
  | .peek (.inr (.inr c)) f next => .peek (.inr (.inr c)) f (statement next)
  | .pop (.inl a) f next => .pop (.inr (.inl a)) f (statement next)
  | .pop (.inr (.inl b)) f next => .pop (.inl b) f (statement next)
  | .pop (.inr (.inr c)) f next => .pop (.inr (.inr c)) f (statement next)
  | .load f next => .load f (statement next)
  | .branch f yes no => .branch f (statement yes) (statement no)
  | .goto f => .goto f
  | .halt => .halt

variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem tapes_update_first (source : ∀ k, List (Alphabet ΓA ΓB ΓC k))
    (a : A) (value : List (ΓA a)) :
    tapes (Function.update source (.inl a) value) =
      Function.update (tapes source) (.inr (.inl a)) value := by
  funext j
  rcases j with b | a' | c
  · simp [Function.update]
  · by_cases h : a' = a
    · subst a'; simp [Function.update]
    · simp [Function.update, h]
  · simp [Function.update]

theorem tapes_update_second (source : ∀ k, List (Alphabet ΓA ΓB ΓC k))
    (b : B) (value : List (ΓB b)) :
    tapes (Function.update source (.inr (.inl b)) value) =
      Function.update (tapes source) (.inl b) value := by
  funext j
  rcases j with b' | a | c
  · by_cases h : b' = b
    · subst b'; simp [Function.update]
    · simp [Function.update, h]
  · simp [Function.update]
  · simp [Function.update]

theorem tapes_update_third (source : ∀ k, List (Alphabet ΓA ΓB ΓC k))
    (c : C) (value : List (ΓC c)) :
    tapes (Function.update source (.inr (.inr c)) value) =
      Function.update (tapes source) (.inr (.inr c)) value := by
  funext j
  rcases j with b | a | c'
  · simp [Function.update]
  · simp [Function.update]
  · by_cases h : c' = c
    · subst c'; simp [Function.update]
    · simp [Function.update, h]

theorem stepAux_simulation (q : Stmt (Alphabet ΓA ΓB ΓC) Λ σ)
    (state : σ) (source : ∀ k, List (Alphabet ΓA ΓB ΓC k)) :
    stepAux (statement q) state (tapes source) =
      configuration (stepAux q state source) := by
  induction q generalizing state source with
  | push k f next ih =>
    rcases k with a | b | c
    · simp only [statement, stepAux, tapes_first]
      rw [← tapes_update_first]
      exact ih state (Function.update source (.inl a) (f state :: source (.inl a)))
    · simp only [statement, stepAux, tapes_second]
      rw [← tapes_update_second]
      exact ih state (Function.update source (.inr (.inl b))
        (f state :: source (.inr (.inl b))))
    · simp only [statement, stepAux, tapes_third]
      rw [← tapes_update_third]
      exact ih state (Function.update source (.inr (.inr c))
        (f state :: source (.inr (.inr c))))
  | peek k f next ih =>
    rcases k with a | b | c
    · simpa only [statement, stepAux, tapes_first] using
        ih (f state (source (.inl a)).head?) source
    · simpa only [statement, stepAux, tapes_second] using
        ih (f state (source (.inr (.inl b))).head?) source
    · simpa only [statement, stepAux, tapes_third] using
        ih (f state (source (.inr (.inr c))).head?) source
  | pop k f next ih =>
    rcases k with a | b | c
    · simp only [statement, stepAux, tapes_first]
      rw [← tapes_update_first]
      exact ih (f state (source (.inl a)).head?)
        (Function.update source (.inl a) (source (.inl a)).tail)
    · simp only [statement, stepAux, tapes_second]
      rw [← tapes_update_second]
      exact ih (f state (source (.inr (.inl b))).head?)
        (Function.update source (.inr (.inl b)) (source (.inr (.inl b))).tail)
    · simp only [statement, stepAux, tapes_third]
      rw [← tapes_update_third]
      exact ih (f state (source (.inr (.inr c))).head?)
        (Function.update source (.inr (.inr c)) (source (.inr (.inr c))).tail)
  | load f next ih => simpa only [statement, stepAux] using ih (f state) source
  | branch f yes no ihYes ihNo =>
    cases h : f state with
    | false => simpa only [statement, stepAux, h, Bool.cond_false] using ihNo state source
    | true => simpa only [statement, stepAux, h, Bool.cond_true] using ihYes state source
  | goto f => rfl
  | halt => rfl

def program (source : Λ → Stmt (Alphabet ΓA ΓB ΓC) Λ σ) :
    Λ → Stmt (Alphabet ΓB ΓA ΓC) Λ σ := fun l => statement (source l)

theorem step_simulation (source : Λ → Stmt (Alphabet ΓA ΓB ΓC) Λ σ)
    (c : Cfg (Alphabet ΓA ΓB ΓC) Λ σ) :
    step (program source) (configuration c) = (step source c).map configuration := by
  cases c with
  | mk l state sourceTapes =>
    cases l with
    | none => rfl
    | some l =>
      change some (stepAux (statement (source l)) state (tapes sourceTapes)) = _
      rw [stepAux_simulation]
      rfl

end MaxCutGames.Foundations.Complexity.MachineStackSwap
end OAI

end

-- Sequential.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/
namespace OAI

/-!
A concrete sequential composition of two finite TM2 programs. The first output
is transferred to a temporary stack and then to the second input. Both loops
execute actual transitions and reset their shared register on exit. Static
renaming changes neither a stack word nor the number of executed transitions.
-/

namespace MaxCutGames.Foundations.Complexity.MachineSequential

open Turing

abbrev Tape (first second : FinTM2) := first.K ⊕ (second.K ⊕ Unit)
abbrev Symbols (first second : FinTM2) : Tape first second → Type :=
  MachineEmbedding.Alphabet first.Γ
    (MachineEmbedding.Alphabet second.Γ (fun _ : Unit => second.Γ second.k₀))
abbrev Label (first second : FinTM2) := first.Λ ⊕ (Bool ⊕ second.Λ)
abbrev Register (second : FinTM2) := Option (second.Γ second.k₀)
abbrev State (first second : FinTM2) := (first.σ × second.σ) × Register second

def firstStates (first second : FinTM2) :
    first.σ × (second.σ × Register second) ≃ State first second where
  toFun st := ((st.1, st.2.1), st.2.2)
  invFun st := (st.1.1, (st.1.2, st.2))
  left_inv _ := rfl
  right_inv _ := rfl

def secondStates (first second : FinTM2) :
    second.σ × (first.σ × Register second) ≃ State first second where
  toFun st := ((st.2.1, st.1), st.2.2)
  invFun st := (st.1.2, (st.1.1, st.2))
  left_inv _ := rfl
  right_inv _ := rfl

def secondLabels (first second : FinTM2) :
    second.Λ ⊕ (Bool ⊕ first.Λ) → Label first second
  | .inl label => .inr (.inr label)
  | .inr (.inl bit) => .inr (.inl bit)
  | .inr (.inr label) => .inl label

def bridgeLabel (first second : FinTM2) (bit : Bool) : Label first second :=
  .inr (.inl bit)

def firstStatement (first second : FinTM2) (q : first.Stmt) :
    TM2.Stmt (Symbols first second) (Label first second) (State first second) :=
  MachineControl.statement id (firstStates first second)
    (MachineEmbedding.statement (some (bridgeLabel first second false)) q)

def secondStatement (first second : FinTM2) (q : second.Stmt) :
    TM2.Stmt (Symbols first second) (Label first second) (State first second) :=
  MachineControl.statement (secondLabels first second) (secondStates first second)
    (MachineStackSwap.statement
      (MachineEmbedding.statement
        (Δ := MachineEmbedding.Alphabet first.Γ (fun _ : Unit => second.Γ second.k₀))
        (Λextra := Bool ⊕ first.Λ) none q))

def program (first second : FinTM2)
    (relabel : first.Γ first.k₁ → second.Γ second.k₀)
    (fallback : second.Γ second.k₀) :
    Label first second → TM2.Stmt (Symbols first second) (Label first second)
      (State first second)
  | .inl label => firstStatement first second (first.m label)
  | .inr (.inr label) => secondStatement first second (second.m label)
  | .inr (.inl false) =>
      Reduction.MachineTransfer.loopAt (Γ := Symbols first second)
        (.inl first.k₁) (.inr (.inr ())) relabel fallback
        (bridgeLabel first second false) (some (bridgeLabel first second true))
  | .inr (.inl true) =>
      Reduction.MachineTransfer.loopAt (Γ := Symbols first second)
        (.inr (.inr ())) (.inr (.inl second.k₀)) id fallback
        (bridgeLabel first second true) (some (.inr (.inr second.main)))

def machine (first second : FinTM2)
    (relabel : first.Γ first.k₁ → second.Γ second.k₀)
    (fallback : second.Γ second.k₀) : FinTM2 where
  K := Tape first second
  kFin := by
    letI := first.kFin
    letI := second.kFin
    exact inferInstanceAs (Fintype (first.K ⊕ (second.K ⊕ Unit)))
  k₀ := .inl first.k₀
  k₁ := .inr (.inl second.k₁)
  Γ := Symbols first second
  Λ := Label first second
  ΛFin := by
    letI := first.ΛFin
    letI := second.ΛFin
    exact inferInstanceAs (Fintype (first.Λ ⊕ (Bool ⊕ second.Λ)))
  main := .inl first.main
  σ := State first second
  σFin := by
    letI := first.σFin
    letI := second.σFin
    letI := second.Γk₀Fin
    exact inferInstanceAs (Fintype ((first.σ × second.σ) × Option (second.Γ second.k₀)))
  initialState := ((first.initialState, second.initialState), none)
  Γk₀Fin := first.Γk₀Fin
  m := program first second relabel fallback

def firstConfiguration (first second : FinTM2) (c : first.Cfg) :
    TM2.Cfg (Symbols first second) (Label first second) (State first second) :=
  MachineControl.configuration id (firstStates first second)
    (MachineEmbedding.configuration (some (bridgeLabel first second false))
      (second.initialState, (none : Register second)) (fun _ => []) c)

def secondConfiguration (first second : FinTM2) (c : second.Cfg) :
    TM2.Cfg (Symbols first second) (Label first second) (State first second) :=
  MachineControl.configuration (secondLabels first second) (secondStates first second)
    (MachineStackSwap.configuration
      (MachineEmbedding.configuration
        (Δ := MachineEmbedding.Alphabet first.Γ (fun _ : Unit => second.Γ second.k₀))
        (Λextra := Bool ⊕ first.Λ) none
        (first.initialState, (none : Register second)) (fun _ => []) c))

theorem firstStep (first second : FinTM2)
    (relabel : first.Γ first.k₁ → second.Γ second.k₀)
    (fallback : second.Γ second.k₀) (a b : first.Cfg)
    (transition : first.step a = some b) :
    (machine first second relabel fallback).step (firstConfiguration first second a) =
      some (firstConfiguration first second b) := by
  cases a with
  | mk label state tapes =>
    cases label with
    | none => cases transition
    | some label =>
      have hb := Option.some.inj transition
      subst b
      change some (TM2.stepAux
        (MachineControl.statement id (firstStates first second)
          (MachineEmbedding.statement (some (bridgeLabel first second false)) (first.m label)))
        ((firstStates first second) (state, (second.initialState, none)))
        (MachineEmbedding.tapes tapes (fun _ => []))) = _
      have controlled := MachineControl.stepAux_simulation id (firstStates first second)
        (MachineEmbedding.statement
          (Δ := MachineEmbedding.Alphabet second.Γ (fun _ : Unit => second.Γ second.k₀))
          (some (bridgeLabel first second false)) (first.m label))
        (state, (second.initialState, none)) (MachineEmbedding.tapes tapes (fun _ => []))
      have embedded := MachineEmbedding.stepAux_simulation
        (Δ := MachineEmbedding.Alphabet second.Γ (fun _ : Unit => second.Γ second.k₀))
        (some (bridgeLabel first second false)) (second.initialState, (none : Register second))
        (fun _ => []) (first.m label) state tapes
      exact congrArg some (controlled.trans
        (congrArg (MachineControl.configuration id (firstStates first second)) embedded))

theorem secondStep (first second : FinTM2)
    (relabel : first.Γ first.k₁ → second.Γ second.k₀)
    (fallback : second.Γ second.k₀) (a b : second.Cfg)
    (transition : second.step a = some b) :
    (machine first second relabel fallback).step (secondConfiguration first second a) =
      some (secondConfiguration first second b) := by
  cases a with
  | mk label state tapes =>
    cases label with
    | none => cases transition
    | some label =>
      have hb := Option.some.inj transition
      subst b
      change some (TM2.stepAux
        (MachineControl.statement (secondLabels first second) (secondStates first second)
          (MachineStackSwap.statement
            (MachineEmbedding.statement
              (Δ := MachineEmbedding.Alphabet first.Γ (fun _ : Unit => second.Γ second.k₀))
              (Λextra := Bool ⊕ first.Λ) none (second.m label))))
        ((secondStates first second) (state, (first.initialState, none)))
        (MachineStackSwap.tapes (MachineEmbedding.tapes tapes (fun _ => [])))) = _
      rw [MachineControl.stepAux_simulation, MachineStackSwap.stepAux_simulation,
        MachineEmbedding.stepAux_simulation]
      rfl

theorem firstConfiguration_init (first second : FinTM2)
    (relabel : first.Γ first.k₁ → second.Γ second.k₀)
    (fallback : second.Γ second.k₀) (input : List (first.Γ first.k₀)) :
    firstConfiguration first second (initList first input) =
      initList (machine first second relabel fallback) input := by
  unfold firstConfiguration MachineControl.configuration MachineEmbedding.configuration initList
  congr 1
  funext k
  rcases k with k | k | k
  · by_cases h : k = first.k₀
    · subst k
      simp [machine, MachineEmbedding.tapes]; rfl
    · simp [machine, MachineEmbedding.tapes, h]
  · simp [machine, MachineEmbedding.tapes]
  · simp [machine, MachineEmbedding.tapes]

theorem secondConfiguration_halt (first second : FinTM2)
    (relabel : first.Γ first.k₁ → second.Γ second.k₀)
    (fallback : second.Γ second.k₀) (output : List (second.Γ second.k₁)) :
    secondConfiguration first second (haltList second output) =
      haltList (machine first second relabel fallback) output := by
  unfold secondConfiguration MachineControl.configuration MachineStackSwap.configuration
    MachineEmbedding.configuration haltList
  congr 1
  funext k
  rcases k with k | k | k
  · simp [machine, MachineStackSwap.tapes, MachineEmbedding.tapes]
  · by_cases h : k = second.k₁
    · subst k
      simp [machine, MachineStackSwap.tapes, MachineEmbedding.tapes]; rfl
    · simp [machine, MachineStackSwap.tapes, MachineEmbedding.tapes, h]
  · simp [machine, MachineStackSwap.tapes, MachineEmbedding.tapes]

def temporaryTapes (first second : FinTM2) (word : List (second.Γ second.k₀)) :
    ∀ k, List (Symbols first second k)
  | .inl _ => []
  | .inr (.inl _) => []
  | .inr (.inr _) => word

def temporaryConfiguration (first second : FinTM2) (word : List (second.Γ second.k₀)) :
    TM2.Cfg (Symbols first second) (Label first second) (State first second) :=
  ⟨some (bridgeLabel first second true),
    ((first.initialState, second.initialState), none), temporaryTapes first second word⟩

theorem firstTransfer_tapes (first second : FinTM2)
    (relabel : first.Γ first.k₁ → second.Γ second.k₀)
    (word : List (first.Γ first.k₁)) :
    Reduction.MachineTransfer.tapesAt (.inl first.k₁) (.inr (.inr ()))
      (firstConfiguration first second (haltList first word)).stk [] (word.reverse.map relabel) =
        temporaryTapes first second (word.reverse.map relabel) := by
  funext k
  rcases k with k | k | k
  · by_cases h : k = first.k₁
    · subst k
      simp [Reduction.MachineTransfer.tapesAt, temporaryTapes]
    · simp [Reduction.MachineTransfer.tapesAt, temporaryTapes, firstConfiguration,
        MachineControl.configuration, MachineEmbedding.configuration, MachineEmbedding.tapes,
        haltList, h]
  · simp [Reduction.MachineTransfer.tapesAt, temporaryTapes, firstConfiguration,
      MachineControl.configuration, MachineEmbedding.configuration, MachineEmbedding.tapes]
  · cases k
    simp [Reduction.MachineTransfer.tapesAt, temporaryTapes]

theorem secondTransfer_tapes (first second : FinTM2) (word : List (second.Γ second.k₀)) :
    Reduction.MachineTransfer.tapesAt (Γ := Symbols first second)
      (.inr (.inr ())) (.inr (.inl second.k₀))
      (temporaryTapes first second word) [] word.reverse =
        (secondConfiguration first second (initList second word.reverse)).stk := by
  funext k
  rcases k with k | k | k
  · simp [Reduction.MachineTransfer.tapesAt, temporaryTapes, secondConfiguration,
      MachineControl.configuration, MachineStackSwap.configuration, MachineStackSwap.tapes,
      MachineEmbedding.configuration, MachineEmbedding.tapes]
  · by_cases h : k = second.k₀
    · subst k
      simp [Reduction.MachineTransfer.tapesAt, secondConfiguration,
        MachineControl.configuration, MachineStackSwap.configuration, MachineStackSwap.tapes,
        MachineEmbedding.configuration, MachineEmbedding.tapes, initList]
    · simp [Reduction.MachineTransfer.tapesAt, temporaryTapes, secondConfiguration,
        MachineControl.configuration, MachineStackSwap.configuration, MachineStackSwap.tapes,
        MachineEmbedding.configuration, MachineEmbedding.tapes, initList, h]
  · cases k
    simp [Reduction.MachineTransfer.tapesAt, secondConfiguration,
      MachineControl.configuration, MachineStackSwap.configuration, MachineStackSwap.tapes,
      MachineEmbedding.configuration, MachineEmbedding.tapes]

def firstTransfer (first second : FinTM2)
    (relabel : first.Γ first.k₁ → second.Γ second.k₀)
    (fallback : second.Γ second.k₀) (word : List (first.Γ first.k₁)) :
    StateTransition.EvalsToInTime (machine first second relabel fallback).step
      (firstConfiguration first second (haltList first word))
      (some (temporaryConfiguration first second (word.reverse.map relabel)))
      (word.length + 1) := by
  let run := Reduction.MachineTransfer.transferAtInTime
    (.inl first.k₁ : Tape first second) (.inr (.inr ())) (by intro h; cases h)
    relabel fallback (bridgeLabel first second false)
    (some (bridgeLabel first second true)) (program first second relabel fallback) rfl
    (firstConfiguration first second (haltList first word)).stk
    (first.initialState, second.initialState) none
  have inputTape : (firstConfiguration first second (haltList first word)).stk (.inl first.k₁) =
      word := by simp [firstConfiguration, MachineControl.configuration,
        MachineEmbedding.configuration, MachineEmbedding.tapes, haltList]
  have outputTape :
      (firstConfiguration first second (haltList first word)).stk (.inr (.inr ())) = [] := rfl
  rw [inputTape, outputTape, List.append_nil, firstTransfer_tapes] at run
  exact run

def secondTransfer (first second : FinTM2)
    (relabel : first.Γ first.k₁ → second.Γ second.k₀)
    (fallback : second.Γ second.k₀) (word : List (second.Γ second.k₀)) :
    StateTransition.EvalsToInTime (machine first second relabel fallback).step
      (temporaryConfiguration first second word)
      (some (secondConfiguration first second (initList second word.reverse)))
      (word.length + 1) := by
  let run := Reduction.MachineTransfer.transferAtInTime
    (.inr (.inr ()) : Tape first second) (.inr (.inl second.k₀)) (by intro h; cases h)
    id fallback (bridgeLabel first second true) (some (.inr (.inr second.main)))
    (program first second relabel fallback) rfl (temporaryTapes first second word)
    (first.initialState, second.initialState) none
  simp only [temporaryTapes, List.map_id, List.append_nil] at run
  rw [secondTransfer_tapes] at run
  exact run

/-- An execution of each component yields an actual execution of the combined
machine. The two transfer loops add exactly twice the intermediate length plus two. -/
def execute (first second : FinTM2)
    (relabel : first.Γ first.k₁ → second.Γ second.k₀)
    (fallback : second.Γ second.k₀)
    (input : List (first.Γ first.k₀)) (middle : List (first.Γ first.k₁))
    (output : List (second.Γ second.k₁)) (firstBudget secondBudget : Nat)
    (runFirst : TM2OutputsInTime first input (some middle) firstBudget)
    (runSecond : TM2OutputsInTime second (middle.map relabel) (some output) secondBudget) :
    TM2OutputsInTime (machine first second relabel fallback) input (some output)
      (firstBudget + 2 * (middle.length + 1) + secondBudget) := by
  let start := MachineComposition.liftExecutionInTime first.step
    (machine first second relabel fallback).step (firstConfiguration first second)
    (firstStep first second relabel fallback) runFirst
  let bridge₁ := firstTransfer first second relabel fallback middle
  have bridge₂ := secondTransfer first second relabel fallback (middle.reverse.map relabel)
  have reversal : (middle.reverse.map relabel).reverse = middle.map relabel := by
    simp only [List.map_reverse, List.reverse_reverse]
  rw [reversal] at bridge₂
  simp only [List.length_map, List.length_reverse] at bridge₂
  let finish := MachineComposition.liftExecutionInTime second.step
    (machine first second relabel fallback).step (secondConfiguration first second)
    (secondStep first second relabel fallback) runSecond
  let phase₁₂ := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ start bridge₁
  let phase₁₂₃ := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ phase₁₂ bridge₂
  have full := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ phase₁₂₃ finish
  rw [firstConfiguration_init, secondConfiguration_halt] at full
  exact {
    toEvalsTo := full.toEvalsTo
    steps_le_m := by have h := full.steps_le_m; omega
  }

/-- General sequential composition with an explicit symbol of the intermediate
alphabet to totalize the bridge's unused empty-register expression. Its time
polynomial uses the transition-derived output-length bound of the first machine. -/
noncomputable def compose {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (first : TM2ComputableInPolyTime ea eb f)
    (second : TM2ComputableInPolyTime eb ec g) (fallback : βΓ) :
    TM2ComputableInPolyTime ea ec (fun a => g (f a)) := by
  let relabel : first.tm.Γ first.tm.k₁ → second.tm.Γ second.tm.k₀ :=
    fun symbol => second.inputAlphabet.symm (first.outputAlphabet symbol)
  let defaultSymbol := second.inputAlphabet.symm fallback
  let intermediate : Polynomial Nat := Polynomial.X +
    Polynomial.C (Runtime.programPushBound first.tm) * first.time
  refine {
    tm := machine first.tm second.tm relabel defaultSymbol
    inputAlphabet := first.inputAlphabet
    outputAlphabet := second.outputAlphabet
    time := MachineComposition.compositionPolynomial first.time second.time intermediate
    outputsFun := ?_
  }
  intro a
  let input := (ea a).map first.inputAlphabet.invFun
  let middle := (eb (f a)).map first.outputAlphabet.invFun
  let output := (ec (g (f a))).map second.outputAlphabet.invFun
  have handoff : middle.map relabel = (eb (f a)).map second.inputAlphabet.invFun := by
    dsimp only [middle, relabel]
    simp only [List.map_map]
    apply List.map_congr_left
    intro symbol _
    exact congrArg second.inputAlphabet.symm (first.outputAlphabet.apply_symm_apply symbol)
  have runSecond : TM2OutputsInTime second.tm (middle.map relabel) (some output)
      (second.time.eval (eb (f a)).length) := by
    rw [handoff]
    exact second.outputsFun (f a)
  have full := execute first.tm second.tm relabel defaultSymbol input middle output
    (first.time.eval (ea a).length) (second.time.eval (eb (f a)).length)
    (first.outputsFun a) runSecond
  have intermediateBound : (eb (f a)).length ≤ intermediate.eval (ea a).length :=
    Runtime.encodedOutputLength first a
  have totalBound := MachineComposition.compositionBudget_le first.time second.time
    intermediate (ea a).length (eb (f a)).length intermediateBound
  have middleLength : middle.length = (eb (f a)).length := by simp only [middle, List.length_map]
  exact {
    toEvalsTo := full.toEvalsTo
    steps_le_m := by
      apply Nat.le_trans full.steps_le_m
      simpa only [middleLength] using totalBound
  }

noncomputable def composeBits {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ}
    (first : TM2ComputableInPolyTime ea eb f)
    (second : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (fun a => g (f a)) :=
  compose first second false

end MaxCutGames.Foundations.Complexity.MachineSequential
end OAI

end

-- FiniteSeq.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/
namespace OAI
namespace MaxCutGames.Foundations.Complexity.MachineFiniteAlphabet

open Turing
/-- This one alphabet is already finite in the underlying machine record. -/
theorem input_finite (M : FinTM2) : Finite (M.Γ M.k₀) := by
  let := M.Γk₀Fin
  infer_instance

theorem of_homogeneous (M : FinTM2) {α : Type} [Finite α]
    (alphabet : ∀ k, M.Γ k = α) : FiniteAlphabet M := by
  intro k
  rw [alphabet k]
  infer_instance

/-- All concrete Boolean-stack machines satisfy the stronger alphabet condition. -/
theorem of_bool (M : FinTM2) (alphabet : ∀ k, M.Γ k = Bool) : FiniteAlphabet M :=
  of_homogeneous M alphabet

theorem of_equiv (M : FinTM2) {α : Type} [Finite α]
    (alphabet : ∀ k, M.Γ k ≃ α) : FiniteAlphabet M := by
  intro k
  exact Finite.of_equiv α (alphabet k).symm

theorem symbols_finite (M : FinTM2) (finiteAlphabet : FiniteAlphabet M) :
    Finite (Σ k, M.Γ k) := by
  let := M.kFin
  let : ∀ k, Finite (M.Γ k) := finiteAlphabet
  infer_instance

/-- The first two tape groups retain their original alphabets. The sole new
bridge tape uses the second machine's already finite input alphabet. -/
theorem sequential_machine (first second : FinTM2)
    (relabel : first.Γ first.k₁ → second.Γ second.k₀)
    (fallback : second.Γ second.k₀)
    (hfirst : FiniteAlphabet first) (hsecond : FiniteAlphabet second) :
    FiniteAlphabet (MachineSequential.machine first second relabel fallback) := by
  intro tape
  rcases tape with tape | tape | tape
  · exact hfirst tape
  · exact hsecond tape
  · exact input_finite second

/-- Preservation for the machine actually stored in the polynomial-time
composition certificate, with its actual relabeling bridge. -/
theorem compose {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (first : TM2ComputableInPolyTime ea eb f)
    (second : TM2ComputableInPolyTime eb ec g) (fallback : βΓ)
    (hfirst : FiniteAlphabet first.tm) (hsecond : FiniteAlphabet second.tm) :
    FiniteAlphabet (MachineSequential.compose first second fallback).tm := by
  exact sequential_machine first.tm second.tm
    (fun symbol => second.inputAlphabet.symm (first.outputAlphabet symbol))
    (second.inputAlphabet.symm fallback) hfirst hsecond

theorem composeBits {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ}
    (first : TM2ComputableInPolyTime ea eb f)
    (second : TM2ComputableInPolyTime eb ec g)
    (hfirst : FiniteAlphabet first.tm) (hsecond : FiniteAlphabet second.tm) :
    FiniteAlphabet (MachineSequential.composeBits first second).tm :=
  compose first second false hfirst hsecond

end MaxCutGames.Foundations.Complexity.MachineFiniteAlphabet
end OAI

end

-- Layer.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/
namespace OAI
namespace OptimalMaxCut.CounterMachine.Expr
def unaryWords (words : List ℕ) : List Bool := words.flatMap (fun n => List.replicate n true ++ [false])
end OptimalMaxCut.CounterMachine.Expr
namespace OptimalMaxCut.LongCode.InstanceAdapter
open MaxCutGames.Foundations.Target CounterMachine.Expr
def rowWords {n q : ℕ} (c : Constraint n q) : List ℕ :=
  [c.source.val,c.target.val] ++ c.permutation.images.toList.map Fin.val
def words {q : ℕ} (g : Instance q) : List ℕ :=
  [g.vertices,q,g.constraints.length] ++ g.constraints.flatMap rowWords
def bits {q : ℕ} (g : Instance q) : List Bool := unaryWords (words g)
open MaxCutGames.Foundations.Target MaxCutGames.Foundations.Complexity

theorem bits_eq_gameBits {q : ℕ} (g : Instance q) : bits g = gameBits g := by
  have hw (l : List ℕ) : CounterMachine.Expr.unaryWords l = encodeWords l := by
    induction l with
    | nil => rfl
    | cons n l ih =>
      simp only [CounterMachine.Expr.unaryWords,List.flatMap_cons,encodeWords,encodeWord] at *
      rw [ih]
  unfold bits gameBits
  rw [hw]
  rfl

def EncodedPrinter : Prop := ∀ (q : ℕ) (t : ℚ) (ht : t ∈ Set.Icc (-1:ℚ) 1) (K : ℕ),
    ∃ pc : Turing.TM2ComputableInPolyTime (gameBits : Instance q → List Bool) ScaledGraph.bits
      (fun g => gridGraph g t ht K), MachineFiniteAlphabet.FiniteAlphabet pc.tm
def RawPrinter : Prop := ∀ (q : ℕ) (t : ℚ) (ht : t ∈ Set.Icc (-1:ℚ) 1) (K : ℕ),
    ∃ pc : Turing.TM2ComputableInPolyTime (bits : Instance q → List Bool) ScaledGraph.bits
      (fun g => gridGraph g t ht K), MachineFiniteAlphabet.FiniteAlphabet pc.tm
theorem reencode (h : RawPrinter) : EncodedPrinter := by
  intro q t ht K
  obtain ⟨pc,hpc⟩ := h q t ht K
  let pc' : Turing.TM2ComputableInPolyTime (gameBits : Instance q → List Bool) ScaledGraph.bits
      (fun g => gridGraph g t ht K) := {
    tm := pc.tm
    inputAlphabet := pc.inputAlphabet
    outputAlphabet := pc.outputAlphabet
    time := pc.time
    outputsFun := fun g => by simpa only [bits_eq_gameBits] using pc.outputsFun g }
  exact ⟨pc',hpc⟩
end OptimalMaxCut.LongCode.InstanceAdapter
namespace OptimalMaxCut
open LongCode LongCode.InstanceAdapter MaxCutGames.Foundations.Target MaxCutGames.Foundations.Complexity
def GridGap : Prop := ∀ (α : ℝ), alphaGW < α → α ≤ 1 →
    ∃ (t ε y n : ℚ) (δ : ℝ) (K : ℕ) (ht : t ∈ Set.Icc (-1 : ℚ) 1),
      0 < t ∧ t < 1 ∧ 0 < ε ∧ (ε:ℝ) < 1/2 ∧ 0 < δ ∧ δ < 1/2 ∧
      0 < y ∧ 0 ≤ n ∧ (n:ℝ) < α*(y:ℝ) ∧
      (∀ {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E] {q N : ℕ}
        (G : Game X Y E q) (enum : X × Cube (Fin q) ≃ Fin N) (anchor : Fin N),
        (∃ lx ly, 1-(ε:ℝ) ≤ G.satisfied lx ly) →
        (y:ℝ) ≤ ((G.gridOutput t ht enum anchor K).graph.maxCut : ℝ) /
          (G.gridOutput t ht enum anchor K).scale) ∧
      (∀ {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E] {q N : ℕ}
        (_hq : 0 < q) (G : Game X Y E q) (enum : X × Cube (Fin q) ≃ Fin N) (anchor : Fin N),
        G.Sound δ → ((G.gridOutput t ht enum anchor K).graph.maxCut : ℝ) /
          (G.gridOutput t ht enum anchor K).scale ≤ (n:ℝ))
def SourceUG : Prop := ∀ ε δ : ℝ, 0 < ε → ε < 1/2 → 0 < δ → δ < 1/2 → Nonempty (MaxCutGames.Explicit.MachineOutputContract.BinaryGapReduction ε δ)
theorem mainOfEncoded (gapPr : GridGap) (ugPr : SourceUG) (pr : EncodedPrinter) : MainStatement := by
  intro α ha ha1
  obtain ⟨t,ε,y,n,δ,K,ht,ht0,ht1,hε,hεhalf,hδ,hδhalf,hy,hn,hgap,hcomplete,hsound⟩ :=
    gapPr α ha ha1
  obtain ⟨ug⟩ := ugPr (ε : ℝ) δ (by exact_mod_cast hε)
    hεhalf hδ hδhalf
  obtain ⟨pc,hpc⟩ := pr ug.alphabet t ht K
  refine ⟨{
    yesBound := y
    noBound := n
    yes_pos := hy
    no_nonneg := hn
    gap := hgap
    construct := fun input => gridGraph (ug.construct input) t ht K
    computation := MachineSequential.composeBits ug.computation pc
    finiteAlphabet := MachineFiniteAlphabet.composeBits ug.computation pc ug.finiteAlphabet hpc
    completeness := ?_
    soundness := ?_ }⟩
  · intro input hin
    exact hcomplete (ofInstance (ug.construct input)) (vertexEquiv _ _) (anchor _)
      (InstanceAdapter.complete _ _ (ug.completeness input hin))
  · intro input hin
    exact hsound (by have := ug.alphabetAtLeastTwo; omega)
      (ofInstance (ug.construct input)) (vertexEquiv _ _) (anchor _)
      (InstanceAdapter.sound _ (ug.simpleBipartite input) _ (ug.soundness input hin))

theorem mainOfSource (a : GridGap) (b : SourceUG) (c : RawPrinter) : MainStatement := mainOfEncoded a b (reencode c)
end OptimalMaxCut
end OAI

end

-- R1.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6 (lean/OAI/Computability/MaxCut). See LICENSE.openai. -/
namespace OAI
noncomputable section
-- source: Estimates/Sample.lean lines 122-774
namespace OptimalMaxCut.CounterMachine
open Turing

inductive Tape (R : Type) where
  | input | backup | output | reg (r : R)
  deriving DecidableEq, Fintype

inductive Instruction (R L : Type) where
  | inc (r : R) (next : L)
  | dec (r : R) (positive zero : L)
  | test (r : R) (zero positive : L)
  | read (one zero empty : L)
  | back (nonempty empty : L)
  | write (b : Bool) (next : L)
  | discard (next : L)
  | jump (next : L)
  | halt

structure Data (R : Type) where
  reg : R → ℕ
  input : List Bool
  backup : List Bool
  output : List Bool

structure Configuration (R L : Type) extends Data R where
  label : Option L

variable {R L : Type} [DecidableEq R]

def Instruction.execute (i : Instruction R L) (d : Data R) : Configuration R L :=
  match i with
  | .inc r next => ⟨{ d with reg := Function.update d.reg r (d.reg r + 1) }, some next⟩
  | .dec r positive zero =>
    ⟨{ d with reg := Function.update d.reg r (d.reg r - 1) },
      some (if d.reg r = 0 then zero else positive)⟩
  | .test r zero positive => ⟨d, some (if d.reg r = 0 then zero else positive)⟩
  | .read one zero empty =>
    ⟨{ d with input := d.input.tail, backup := d.input.take 1 ++ d.backup }, some (match d.input with
      | [] => empty | true :: _ => one | false :: _ => zero)⟩
  | .back nonempty empty =>
    ⟨{ d with input := d.backup.take 1 ++ d.input, backup := d.backup.tail },
      some (if d.backup = [] then empty else nonempty)⟩
  | .write b next => ⟨{ d with output := b :: d.output }, some next⟩
  | .discard next => ⟨{d with input := d.input.tail}, some next⟩
  | .jump next => ⟨d, some next⟩
  | .halt => ⟨d, none⟩

def step (p : L → Instruction R L) (c : Configuration R L) : Option (Configuration R L) :=
  c.label.map (fun l => (p l).execute c.toData)

def tapes (d : Data R) : Tape R → List Bool
  | .input => d.input
  | .backup => d.backup
  | .output => d.output
  | .reg r => List.replicate (d.reg r) true

def embed (c : Configuration R L) : TM2.Cfg (fun _ : Tape R => Bool) L (Option Bool) :=
  ⟨c.label, none, tapes c.toData⟩

def goto (l : L) : TM2.Stmt (fun _ : Tape R => Bool) L (Option Bool) :=
  .load (fun _ => none) (.goto (fun _ => l))

def Instruction.code : Instruction R L → TM2.Stmt (fun _ : Tape R => Bool) L (Option Bool)
  | .inc r next => .push (.reg r) (fun _ => true) (goto next)
  | .dec r positive zero => .pop (.reg r) (fun _ b => b)
      (.branch (fun b => b.isSome) (goto positive) (goto zero))
  | .test r zero positive => .peek (.reg r) (fun _ b => b)
      (.branch (fun b => b.isSome) (goto positive) (goto zero))
  | .read one zero empty => .pop .input (fun _ b => b)
      (.branch (fun b => b.isSome)
        (.push .backup (fun b => b.getD false)
          (.branch (fun b => b.getD false) (goto one) (goto zero))) (goto empty))
  | .back nonempty empty => .pop .backup (fun _ b => b)
      (.branch (fun b => b.isSome)
        (.push .input (fun b => b.getD false) (goto nonempty)) (goto empty))
  | .write b next => .push .output (fun _ => b) (goto next)
  | .discard next => .pop .input (fun _ _ => none) (goto next)
  | .jump next => goto next
  | .halt => .halt

 theorem tapes_inc (d : Data R) (r : R) :
    tapes { d with reg := Function.update d.reg r (d.reg r + 1) } =
      Function.update (tapes d) (.reg r) (true :: tapes d (.reg r)) := by
  funext k
  cases k with
  | input => simp [tapes]
  | output => simp [tapes]
  | backup => simp [tapes]
  | reg s => by_cases h : s = r <;> simp [tapes, h, List.replicate_succ]

 theorem tapes_dec (d : Data R) (r : R) :
    tapes { d with reg := Function.update d.reg r (d.reg r - 1) } =
      Function.update (tapes d) (.reg r) (tapes d (.reg r)).tail := by
  funext k
  cases k with
  | input => simp [tapes]
  | output => simp [tapes]
  | backup => simp [tapes]
  | reg s => by_cases h : s = r <;> simp [tapes, h]

 theorem tapes_read (d : Data R) :
    tapes { d with input := d.input.tail, backup := d.input.take 1 ++ d.backup } =
      Function.update (Function.update (tapes d) .input d.input.tail) .backup
        (d.input.take 1 ++ d.backup) := by
  funext k; cases k <;> simp [tapes]

 theorem tapes_back (d : Data R) :
    tapes { d with input := d.backup.take 1 ++ d.input, backup := d.backup.tail } =
      Function.update (Function.update (tapes d) .backup d.backup.tail) .input
        (d.backup.take 1 ++ d.input) := by
  funext k; cases k <;> simp [tapes]

 theorem tapes_write (d : Data R) (b : Bool) :
    tapes { d with output := b :: d.output } =
      Function.update (tapes d) .output (b :: d.output) := by
  funext k; cases k <;> simp [tapes]

 theorem instruction_simulation (i : Instruction R L) (d : Data R) :
    TM2.stepAux i.code none (tapes d) = embed (i.execute d) := by
  cases i with
  | inc r next => simp [Instruction.code, Instruction.execute, goto, TM2.stepAux, embed, tapes_inc]
  | dec r pos zero =>
    cases h : d.reg r with
    | zero =>
      simp [Instruction.code, Instruction.execute, goto, TM2.stepAux, embed, tapes, h]
      simpa [h, tapes] using (tapes_dec d r).symm
    | succ n =>
      simp [Instruction.code, Instruction.execute, goto, TM2.stepAux, embed,
        tapes, h, List.replicate_succ]
      simpa [h, tapes] using (tapes_dec d r).symm
  | test r zero pos =>
    cases h : d.reg r <;>
      simp [Instruction.code, Instruction.execute, goto, TM2.stepAux, embed, tapes, h, List.replicate_succ]
  | read one zero empty =>
    cases h : d.input with
    | nil =>
      simp [Instruction.code, Instruction.execute, goto, TM2.stepAux, embed, tapes, h]
      funext k; cases k <;> simp [tapes]
    | cons b rest =>
      cases b <;>
        simp [Instruction.code, Instruction.execute, goto, TM2.stepAux, embed, tapes, h] <;>
        simpa [h] using (tapes_read d).symm
  | back nonempty empty =>
    cases h : d.backup with
    | nil =>
      simp [Instruction.code, Instruction.execute, goto, TM2.stepAux, embed, tapes, h]
      funext k; cases k <;> simp [tapes]
    | cons b rest =>
      cases b <;>
        simp [Instruction.code, Instruction.execute, goto, TM2.stepAux, embed, tapes, h] <;>
        simpa [h] using (tapes_back d).symm
  | write b next =>
    simp [Instruction.code, Instruction.execute, goto, TM2.stepAux, embed, tapes_write, tapes]
  | discard next =>
    simp [Instruction.code, Instruction.execute, goto, TM2.stepAux, embed]
    funext k; cases k <;> simp [tapes]
  | jump next => rfl
  | halt => rfl

 theorem step_simulation (p : L → Instruction R L) (c : Configuration R L) :
    TM2.step (fun l => (p l).code) (embed c) = (step p c).map embed := by
  cases c with
  | mk d l =>
    cases l with
    | none => rfl
    | some l => simpa [TM2.step, step, embed] using congrArg some (instruction_simulation (p l) d)

/-- No semantic atomic arithmetic operation is being charged unit time: only
unary increment/decrement, one input/output bit, and finite jumps are atomic. -/
def machine [Fintype R] [Fintype L] (p : L → Instruction R L) (main : L) : FinTM2 where
  K := Tape R
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := L
  main := main
  σ := Option Bool
  initialState := none
  m l := (p l).code

 theorem finite_tape_alphabet [Fintype R] [Fintype L]
    (p : L → Instruction R L) (main : L) (k : (machine p main).K) :
    Finite ((machine p main).Γ k) := inferInstanceAs (Finite Bool)

end OptimalMaxCut.CounterMachine

namespace OptimalMaxCut.CounterMachine
variable {R L : Type} [DecidableEq R]

/-- A structured program still has only finitely many syntactic labels.
`loop r c` tests/decrements its own unary counter, then runs `c`. It is a genuine
while loop: no claim of termination is built into the syntax. -/
inductive Command (R : Type) where
  | skip
  | inc (r : R)
  | dec (r : R)
  | write (b : Bool)
  | discard
  | rewind
  | seq (first second : Command R)
  | test (r : R) (zero positive : Command R)
  | read (one zero empty : Command R)
  | loop (r : R) (body : Command R)

namespace Command

def Label : Command R → Type
  | .skip | .inc _ | .dec _ | .write _ | .discard | .rewind => Unit
  | .seq a b => Label a ⊕ Label b
  | .test _ a b => Unit ⊕ Label a ⊕ Label b
  | .read a b c => Unit ⊕ Label a ⊕ Label b ⊕ Label c
  | .loop _ b => Unit ⊕ Label b

noncomputable instance labelFintype (c : Command R) : Fintype (Label c) := by
  induction c with
  | skip | inc | dec | write | discard | rewind => exact inferInstanceAs (Fintype Unit)
  | seq a b ia ib => exact inferInstanceAs (Fintype (Label a ⊕ Label b))
  | test r a b ia ib => exact inferInstanceAs (Fintype (Unit ⊕ Label a ⊕ Label b))
  | read a b c ia ib ic => exact inferInstanceAs (Fintype (Unit ⊕ Label a ⊕ Label b ⊕ Label c))
  | loop r b ib => exact inferInstanceAs (Fintype (Unit ⊕ Label b))

def entry : (c : Command R) → Label c
  | .skip | .inc _ | .dec _ | .write _ | .discard | .rewind => ()
  | .seq a _ => .inl a.entry
  | .test _ _ _ | .read _ _ _ | .loop _ _ => .inl ()

def code : (c : Command R) → (Label c → L) → L → Label c → Instruction R L
  | .skip, _, exit, _ => .jump exit
  | .inc r, _, exit, _ => .inc r exit
  | .dec r, _, exit, _ => .dec r exit exit
  | .write b, _, exit, _ => .write b exit
  | .discard, _, exit, _ => .discard exit
  | .rewind, labels, exit, _ => .back (labels ()) exit
  | .seq a b, labels, _exit, .inl l =>
      a.code (fun l => labels (.inl l)) (labels (.inr b.entry)) l
  | .seq _a b, labels, exit, .inr l => b.code (fun l => labels (.inr l)) exit l
  | .test r a b, labels, _, .inl _ =>
      .test r (labels (.inr (.inl a.entry))) (labels (.inr (.inr b.entry)))
  | .test _ a _, labels, exit, .inr (.inl l) =>
      a.code (fun l => labels (.inr (.inl l))) exit l
  | .test _ _ b, labels, exit, .inr (.inr l) =>
      b.code (fun l => labels (.inr (.inr l))) exit l
  | .read a b c, labels, _, .inl _ =>
      .read (labels (.inr (.inl a.entry))) (labels (.inr (.inr (.inl b.entry))))
        (labels (.inr (.inr (.inr c.entry))))
  | .read a _ _, labels, exit, .inr (.inl l) =>
      a.code (fun l => labels (.inr (.inl l))) exit l
  | .read _ b _, labels, exit, .inr (.inr (.inl l)) =>
      b.code (fun l => labels (.inr (.inr (.inl l)))) exit l
  | .read _ _ c, labels, exit, .inr (.inr (.inr l)) =>
      c.code (fun l => labels (.inr (.inr (.inr l)))) exit l
  | .loop r b, labels, exit, .inl _ => .dec r (labels (.inr b.entry)) exit
  | .loop _ b, labels, _, .inr l => b.code (fun l => labels (.inr l)) (labels (.inl ())) l

def incData (d : Data R) (r : R) : Data R :=
  { d with reg := Function.update d.reg r (d.reg r + 1) }
def decData (d : Data R) (r : R) : Data R :=
  { d with reg := Function.update d.reg r (d.reg r - 1) }
def readData (d : Data R) : Data R :=
  { d with input := d.input.tail, backup := d.input.take 1 ++ d.backup }
def backData (d : Data R) : Data R :=
  { d with input := d.backup.take 1 ++ d.input, backup := d.backup.tail }
def discardData (d : Data R) : Data R := {d with input := d.input.tail}
def writeData (d : Data R) (b : Bool) : Data R := { d with output := b :: d.output }

/-- Timed operational semantics. Loop termination and the number of iterations
must be proved by the caller; there is no hidden bounded-search oracle. -/
inductive Evaluates : Command R → Data R → Data R → ℕ → Prop
  | skip (d) : Evaluates .skip d d 1
  | inc (d r) : Evaluates (.inc r) d (incData d r) 1
  | dec (d r) : Evaluates (.dec r) d (decData d r) 1
  | write (d b) : Evaluates (.write b) d (writeData d b) 1
  | discard (d) : Evaluates .discard d (discardData d) 1
  | rewind_empty {d} : d.backup = [] → Evaluates .rewind d d 1
  | rewind_cons {d e n b rest} : d.backup = b :: rest →
      Evaluates .rewind (backData d) e n → Evaluates .rewind d e (1 + n)
  | seq {a b d e f n m} : Evaluates a d e n → Evaluates b e f m →
      Evaluates (.seq a b) d f (n + m)
  | test_zero {r a b d e n} : d.reg r = 0 → Evaluates a d e n →
      Evaluates (.test r a b) d e (1 + n)
  | test_pos {r a b d e n} : d.reg r ≠ 0 → Evaluates b d e n →
      Evaluates (.test r a b) d e (1 + n)
  | read_one {a b c d e n rest} : d.input = true :: rest →
      Evaluates a (readData d) e n → Evaluates (.read a b c) d e (1 + n)
  | read_zero {a b c d e n rest} : d.input = false :: rest →
      Evaluates b (readData d) e n → Evaluates (.read a b c) d e (1 + n)
  | read_empty {a b c d e n} : d.input = [] →
      Evaluates c (readData d) e n → Evaluates (.read a b c) d e (1 + n)
  | loop_zero {r b d} : d.reg r = 0 → Evaluates (.loop r b) d d 1
  | loop_pos {r b d e f n m} : d.reg r ≠ 0 →
      Evaluates b (decData d r) e n → Evaluates (.loop r b) e f m →
      Evaluates (.loop r b) d f (1 + n + m)

end Command

/-- Propagation through halt is explicit, as in the supplied TM2 support. -/
def advance (p : L → Instruction R L) : Option (Configuration R L) → Option (Configuration R L) :=
  fun c => c.bind (step p)

def atCfg (l : L) (d : Data R) : Option (Configuration R L) := some ⟨d, some l⟩

def Runs (p : L → Instruction R L) (n : ℕ) (l : L) (d : Data R) (l' : L) (d' : Data R) : Prop :=
  (advance p)^[n] (atCfg l d) = atCfg l' d'

 theorem runs_one (p : L → Instruction R L) (l : L) (d : Data R) (l' : L) (d' : Data R)
    (h : (p l).execute d = ⟨d', some l'⟩) : Runs p 1 l d l' d' := by
  simpa [Runs, advance, atCfg, step] using congrArg some h

 theorem Runs.trans {p : L → Instruction R L} {n m : ℕ} {l l' l'' : L} {d e f : Data R}
    (h : Runs p n l d l' e) (h' : Runs p m l' e l'' f) : Runs p (n + m) l d l'' f := by
  unfold Runs at *
  rw [Nat.add_comm n m, Function.iterate_add_apply, h, h']

namespace Command
 theorem trace {c : Command R} {d d' : Data R} {n : ℕ} (h : Evaluates c d d' n)
    (p : L → Instruction R L) (labels : c.Label → L) (exit : L)
    (atLabels : ∀ l, p (labels l) = c.code labels exit l) :
    Runs p n (labels c.entry) d exit d' := by
  induction h generalizing L with
  | skip d =>
    apply runs_one
    rw [atLabels]; rfl
  | inc d r =>
    apply runs_one
    rw [atLabels]; rfl
  | dec d r =>
    apply runs_one
    rw [atLabels]
    simp [code, Instruction.execute, decData]
  | write d b =>
    apply runs_one
    rw [atLabels]; rfl
  | discard d =>
    apply runs_one
    rw [atLabels]; rfl
  | @rewind_empty d hd =>
    apply runs_one
    rw [atLabels]
    simp [code, Instruction.execute, hd]
    cases d; simp_all
  | @rewind_cons d e n b rest hd he ih =>
    refine Runs.trans (runs_one p _ _ _ _ ?_) (ih p labels exit atLabels)
    rw [atLabels]
    simp [code, entry, Instruction.execute, backData, hd]
  | @seq a b d e f n m h h' ih ih' =>
    exact Runs.trans
      (ih p (fun l => labels (.inl l)) (labels (.inr b.entry)) (fun l => atLabels (.inl l)))
      (ih' p (fun l => labels (.inr l)) exit (fun l => atLabels (.inr l)))
  | @test_zero r a b d e n hr h ih =>
    refine Runs.trans (runs_one p _ _ _ _ ?_) (ih p _ exit (fun l => atLabels (.inr (.inl l))))
    rw [atLabels]
    simp [code, entry, Instruction.execute, hr]
  | @test_pos r a b d e n hr h ih =>
    refine Runs.trans (runs_one p _ _ _ _ ?_) (ih p _ exit (fun l => atLabels (.inr (.inr l))))
    rw [atLabels]
    simp [code, entry, Instruction.execute, hr]
  | @read_one a b c d e n rest hin h ih =>
    refine Runs.trans (runs_one p _ _ _ _ ?_) (ih p _ exit (fun l => atLabels (.inr (.inl l))))
    rw [atLabels]
    simp [code, entry, Instruction.execute, readData, hin]
  | @read_zero a b c d e n rest hin h ih =>
    refine Runs.trans (runs_one p _ _ _ _ ?_) (ih p _ exit (fun l => atLabels (.inr (.inr (.inl l)))))
    rw [atLabels]
    simp [code, entry, Instruction.execute, readData, hin]
  | @read_empty a b c d e n hin h ih =>
    refine Runs.trans (runs_one p _ _ _ _ ?_) (ih p _ exit (fun l => atLabels (.inr (.inr (.inr l)))))
    rw [atLabels]
    simp [code, entry, Instruction.execute, readData, hin]
  | @loop_zero r b d hr =>
    apply runs_one
    rw [atLabels]
    simp [code, entry, Instruction.execute, hr]
    rw [← hr, Function.update_eq_self]
  | @loop_pos r b d e f n m hr h h' ih ih' =>
    refine Runs.trans (Runs.trans (runs_one p _ _ _ _ ?_)
      (ih p (fun l => labels (.inr l)) (labels (.inl ())) (fun l => atLabels (.inr l))))
        (ih' p labels exit atLabels)
    rw [atLabels]
    simp [code, entry, Instruction.execute, decData, hr]
end Command
end OptimalMaxCut.CounterMachine

namespace OptimalMaxCut.CounterMachine
open Turing
variable {R L : Type} [DecidableEq R]

 theorem advance_simulation (p : L → Instruction R L) (a : Option (Configuration R L)) :
    (a.map embed).bind (TM2.step (fun l => (p l).code)) = (advance p a).map embed := by
  cases a with
  | none => rfl
  | some c => exact step_simulation p c

 theorem iterate_simulation (p : L → Instruction R L) (n : ℕ)
    (a : Option (Configuration R L)) :
    (fun a => a.bind (TM2.step (fun l => (p l).code)))^[n] (a.map embed) =
      ((advance p)^[n] a).map embed := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, advance_simulation, Function.iterate_succ_apply']

namespace Command

abbrev FinalLabel (c : Command R) := c.Label ⊕ Unit

def finalCode (c : Command R) : c.FinalLabel → Instruction R c.FinalLabel
  | .inl l => c.code Sum.inl (.inr ()) l
  | .inr _ => .halt

def initial (input : List Bool) : Data R :=
  ⟨fun _ => 0, input, [], []⟩

noncomputable def finiteMachine [Fintype R] (c : Command R) : FinTM2 :=
  machine c.finalCode (.inl c.entry)

 theorem finiteMachine_initial [Fintype R] (c : Command R) (input : List Bool) :
    initList c.finiteMachine input = embed ⟨initial input, some (.inl c.entry)⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> simp [finiteMachine, machine, tapes, initial]
  rfl

/-- Every derived structured evaluation is an actual finite-alphabet execution,
including the final halt transition. No arithmetic oracle is added. -/
 noncomputable def machine_run [Fintype R] {c : Command R} {input : List Bool} {out : Data R} {n : ℕ}
    (h : Evaluates c (initial input) out n) :
    StateTransition.EvalsToInTime c.finiteMachine.step (initList c.finiteMachine input)
      (some (embed ⟨out, none⟩)) (n + 1) := by
  have hr := trace h c.finalCode Sum.inl (.inr ()) (fun _ => rfl)
  have hi := iterate_simulation c.finalCode n (atCfg (.inl c.entry) (initial input))
  have hit : (fun a : Option (Configuration R c.FinalLabel) => advance c.finalCode a)^[n + 1]
      (atCfg (.inl c.entry) (initial input)) = some ⟨out, none⟩ := by
    rw [Function.iterate_succ_apply', hr]
    rfl
  refine ⟨⟨n + 1, ?_⟩, le_rfl⟩
  rw [finiteMachine_initial]
  change (fun a => a.bind (TM2.step (fun l => (c.finalCode l).code)))^[n + 1]
      ((atCfg (.inl c.entry) (initial input)).map embed) = _
  rw [iterate_simulation, hit]
  rfl

 theorem finiteMachine_finite_alphabet [Fintype R] (c : Command R)
    (k : c.finiteMachine.K) : Finite (c.finiteMachine.Γ k) := inferInstanceAs (Finite Bool)

end Command
end OptimalMaxCut.CounterMachine

namespace OptimalMaxCut.CounterMachine
open scoped BigOperators
variable {R : Type} [DecidableEq R]

namespace Data

def set (d : Data R) (r : R) (v : ℕ) : Data R :=
  { d with reg := Function.update d.reg r v }

@[simp] theorem set_self (d : Data R) (r : R) : d.set r (d.reg r) = d := by
  simp [set]

@[simp] theorem set_set (d : Data R) (r : R) (v w : ℕ) :
    (d.set r v).set r w = d.set r w := by simp [set]

@[simp] theorem set_reg_same (d : Data R) (r : R) (v : ℕ) :
    (d.set r v).reg r = v := by simp [set]

@[simp] theorem set_reg_ne (d : Data R) (r s : R) (v : ℕ) (h : s ≠ r) :
    (d.set r v).reg s = d.reg s := by simp [set, h]

 theorem set_comm (d : Data R) (r s : R) (v w : ℕ) (h : r ≠ s) :
    (d.set r v).set s w = (d.set s w).set r v := by
  simp only [set]
  congr 1
  exact Function.update_comm h v w d.reg

end Data

namespace Command

def clear (r : R) : Command R := .loop r .skip

def move (r s : R) : Command R := .loop r (.inc s)

 theorem clear_evaluates (d : Data R) (r : R) :
    Evaluates (clear r) d (d.set r 0) (2 * d.reg r + 1) := by
  generalize hn : d.reg r = n
  induction n generalizing d with
  | zero =>
    have hs : d.set r 0 = d := by rw [← hn, Data.set_self]
    simpa [clear, hs] using (Evaluates.loop_zero (b := .skip) hn)
  | succ n ih =>
    have hr : d.reg r ≠ 0 := by omega
    have hd : (decData d r).reg r = n := by simp [decData, hn]
    have he := ih (decData d r) hd
    have hf : (decData d r).set r 0 = d.set r 0 := by simp [decData, Data.set]
    have ht : 1 + 1 + (2 * n + 1) = 2 * (n + 1) + 1 := by omega
    simpa only [clear, hf, ht] using
      (Evaluates.loop_pos hr (Evaluates.skip (decData d r)) he)

 theorem move_evaluates (d : Data R) (r s : R) (hrs : r ≠ s) :
    Evaluates (move r s) d ((d.set r 0).set s (d.reg s + d.reg r))
      (2 * d.reg r + 1) := by
  generalize hn : d.reg r = n
  induction n generalizing d with
  | zero =>
    have hz : d.set r 0 = d := by rw [← hn, Data.set_self]
    simpa [move, hz] using (Evaluates.loop_zero (b := .inc s) hn)
  | succ n ih =>
    have hr : d.reg r ≠ 0 := by omega
    let e := incData (decData d r) s
    have er : e.reg r = n := by simp [e, incData, decData, hrs, hn]
    have es : e.reg s = d.reg s + 1 := by simp [e, incData, decData, Ne.symm hrs]
    have he := ih e er
    have hf : (e.set r 0).set s (e.reg s + n) =
        (d.set r 0).set s (d.reg s + (n + 1)) := by
      simp only [es]
      have hc : e.set r 0 = (d.set r 0).set s (d.reg s + 1) := by
        dsimp [e, incData, decData, Data.set]
        congr 1
        ext t
        by_cases ht : t = r <;> by_cases hs : t = s <;> simp_all
      rw [hc, Data.set_set]
      congr 1
      omega
    have ht : 1 + 1 + (2 * n + 1) = 2 * (n + 1) + 1 := by omega
    simpa only [move, hf, ht] using (Evaluates.loop_pos hr (Evaluates.inc (decData d r) s) he)

/-- A definite cutoff clock for an actually terminating command, not an
assumed machine-computability predicate. -/
def Within (c : Command R) (d e : Data R) (B : ℕ) : Prop :=
  ∃ n ≤ B, Evaluates c d e n

 theorem Within.seq {a b : Command R} {d e f : Data R} {B C : ℕ}
    (h : Within a d e B) (h' : Within b e f C) : Within (.seq a b) d f (B + C) := by
  obtain ⟨n, hn, he⟩ := h
  obtain ⟨m, hm, hf⟩ := h'
  exact ⟨n + m, Nat.add_le_add hn hm, Evaluates.seq he hf⟩

 theorem Within.mono {c : Command R} {d e : Data R} {B C : ℕ}
    (h : Within c d e B) (hBC : B ≤ C) : Within c d e C := by
  obtain ⟨n, hn, he⟩ := h
  exact ⟨n, hn.trans hBC, he⟩

end Command
end OptimalMaxCut.CounterMachine

namespace OptimalMaxCut.CounterMachine
open scoped BigOperators
variable {R : Type} [DecidableEq R]

omit [DecidableEq R] in
theorem Data.ext {d e : Data R} (hr : d.reg = e.reg)
    (hi : d.input = e.input) (hb : d.backup = e.backup) (ho : d.output = e.output) : d = e := by
  cases d; cases e; simp_all

namespace Command

theorem Within.loop (r : R) (b : Command R) (state : ℕ → Data R) (n B : ℕ)
    (hr : ∀ i ≤ n, (state i).reg r = i)
    (hb : ∀ i < n, Within b (decData (state (i+1)) r) (state i) B) :
    Within (.loop r b) (state n) (state 0) (n * (B + 1) + 1) := by
  induction n with
  | zero => exact ⟨1, by omega, Evaluates.loop_zero (hr 0 le_rfl)⟩
  | succ n ih =>
    obtain ⟨a, ha, ea⟩ := hb n (by omega)
    obtain ⟨b', hb', eb⟩ := ih (fun i hi => hr i (by omega)) (fun i hi => hb i (by omega))
    refine ⟨1 + a + b', ?_, Evaluates.loop_pos (by rw [hr (n+1) le_rfl]; omega) ea eb⟩
    nlinarith

 theorem Within.inc (d : Data R) (r : R) : Within (.inc r) d (incData d r) 1 :=
  ⟨1, le_rfl, Evaluates.inc d r⟩
 theorem Within.dec (d : Data R) (r : R) : Within (.dec r) d (decData d r) 1 :=
  ⟨1, le_rfl, Evaluates.dec d r⟩
 theorem Within.skip (d : Data R) : Within (.skip : Command R) d d 1 :=
  ⟨1, le_rfl, Evaluates.skip d⟩
 theorem Within.clear (d : Data R) (r : R) :
    Within (clear r) d (d.set r 0) (2*d.reg r+1) :=
  ⟨_, le_rfl, clear_evaluates d r⟩
 theorem Within.move (d : Data R) (r s : R) (h : r ≠ s) :
    Within (move r s) d ((d.set r 0).set s (d.reg s+d.reg r)) (2*d.reg r+1) :=
  ⟨_, le_rfl, move_evaluates d r s h⟩

/-- Copy without destruction using a disjoint zeroed backup register. -/
def copy (r s t : R) : Command R :=
  .seq (.loop r (.seq (.inc s) (.inc t))) (move t r)

 theorem copy_evaluates (d : Data R) (r s t : R)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (ht : d.reg t = 0) :
    Within (copy r s t) d (d.set s (d.reg s + d.reg r)) (5*d.reg r+2) := by
  let n := d.reg r
  let state : ℕ → Data R := fun i => ((d.set r i).set s (d.reg s+n-i)).set t (n-i)
  have hn : state n = d := by
    apply Data.ext <;> first | rfl | funext u <;> simp [state, Data.set, n]
    by_cases hu : u = r <;> by_cases hs : u = s <;> by_cases ht' : u = t <;> simp_all
  have hloop : Within (.loop r (.seq (.inc s) (.inc t))) (state n) (state 0) (n*3+1) := by
    apply Within.loop r _ state n 2
    · intro i hi; simp [state, Data.set, hrs, hrt]
    · intro i hi
      have he := (Within.inc (decData (state (i+1)) r) s).seq
        (Within.inc (incData (decData (state (i+1)) r) s) t)
      have hout : incData (incData (decData (state (i+1)) r) s) t = state i := by
        apply Data.ext <;> first | rfl | funext u <;> simp only [incData, decData, state, Data.set]
        by_cases hu : u = r <;> by_cases hs : u = s <;> by_cases ht' : u = t <;>
          simp [hu, hs, ht', hrs, hrt, hst, Ne.symm hrs, Ne.symm hrt, Ne.symm hst] <;> omega
      simpa only [hout] using he
  rw [hn] at hloop
  have hm := Within.move (state 0) t r (Ne.symm hrt)
  have hout : ((state 0).set t 0).set r ((state 0).reg r + (state 0).reg t) =
      d.set s (d.reg s + d.reg r) := by
    apply Data.ext <;> first | rfl | funext u <;> simp only [state, Data.set]
    by_cases hu : u = r <;> by_cases hs : u = s <;> by_cases ht' : u = t <;>
      simp [hu, hs, ht', hrs, hrt, hst, Ne.symm hrs, Ne.symm hrt, Ne.symm hst, ht, n]
  have ht' : (state 0).reg t = n := by simp [state, Data.set]
  have h := hloop.seq hm
  rw [hout, ht'] at h
  convert h using 1 <;> dsimp [copy, n] ; omega

def mulAdd (count source target backup : R) : Command R :=
  .loop count (copy source target backup)

 theorem mulAdd_evaluates (d : Data R) (c r s t : R)
    (hcr : c ≠ r) (hcs : c ≠ s) (hct : c ≠ t)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (ht : d.reg t = 0) :
    Within (mulAdd c r s t) d ((d.set c 0).set s (d.reg s+d.reg c*d.reg r))
      (d.reg c*(5*d.reg r+3)+1) := by
  let n := d.reg c
  let state : ℕ → Data R := fun i => (d.set c i).set s (d.reg s+(n-i)*d.reg r)
  have hn : state n = d := by
    simp [state, n]
  have hloop : Within (.loop c (copy r s t)) (state n) (state 0)
      (n*(5*d.reg r+3)+1) := by
    apply Within.loop c _ state n (5*d.reg r+2)
    · intro i hi; simp [state, Data.set, hcs]
    · intro i hi
      have hr' : (decData (state (i+1)) c).reg r = d.reg r := by
        simp [state, decData, Data.set, Ne.symm hcr, hrs]
      have ht' : (decData (state (i+1)) c).reg t = 0 := by
        simp [state, decData, Data.set, Ne.symm hct, Ne.symm hst, ht]
      have h := copy_evaluates (decData (state (i+1)) c) r s t hrs hrt hst ht'
      rw [hr'] at h
      have hout : (decData (state (i+1)) c).set s
          ((decData (state (i+1)) c).reg s + d.reg r) = state i := by
        have hh : (n-(i+1))*d.reg r+d.reg r = (n-i)*d.reg r := by
          have : n-i = n-(i+1)+1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        apply Data.ext <;> first | rfl | funext u <;> simp only [decData, state, Data.set]
        by_cases hu : u = c <;> by_cases hs : u = s <;>
          simp [hu, hs, hcs, Ne.symm hcs, Nat.add_assoc] ; omega
      simpa only [hout] using h
  simpa [mulAdd, hn, state, n] using hloop

end Command
end OptimalMaxCut.CounterMachine
end
end OAI

end

-- R2.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6 (lean/OAI/Computability/MaxCut). See LICENSE.openai. -/
-- source: Estimates/Put.lean

namespace OAI

noncomputable section
namespace OptimalMaxCut.CounterMachine
variable {R : Type} [DecidableEq R]
namespace Command

def put (r : R) : ℕ → Command R
  | 0 => .skip
  | n+1 => .seq (.inc r) (put r n)

 theorem put_evaluates (d : Data R) (r : R) (n : ℕ) :
    Within (put r n) d (d.set r (d.reg r+n)) (n+1) := by
  induction n generalizing d with
  | zero => simpa [put] using Within.skip d
  | succ n ih =>
    have h := (Within.inc d r).seq (ih (incData d r))
    have he : (incData d r).set r ((incData d r).reg r+n) = d.set r (d.reg r+(n+1)) := by
      simp [incData, Data.set, Nat.add_assoc, Nat.add_comm]
    rw [he] at h
    simpa only [put, show 1+(n+1) = n+1+1 by omega] using h

 def subFrom (r s : R) : Command R := .loop r (.dec s)

 theorem subFrom_evaluates (d : Data R) (r s : R) (h : r ≠ s) :
    Within (subFrom r s) d ((d.set r 0).set s (d.reg s-d.reg r)) (2*d.reg r+1) := by
  let n := d.reg r
  let state : ℕ → Data R := fun i => (d.set r i).set s (d.reg s-(n-i))
  have hn : state n = d := by simp [state, n]
  have hl : Within (.loop r (.dec s)) (state n) (state 0) (n*2+1) := by
    apply Within.loop r _ state n 1
    · intro i hi; simp [state, Data.set, h]
    · intro i hi
      have he : decData (decData (state (i+1)) r) s = state i := by
        apply Data.ext <;> first | rfl | funext u <;> simp only [decData, state, Data.set]
        by_cases hu : u = r <;> by_cases hs : u = s <;>
          simp [hu, hs, h, Ne.symm h] ; omega
      simpa only [he] using Within.dec (decData (state (i+1)) r) s
  simpa [subFrom, state, n, hn, Nat.mul_comm] using hl

 theorem rewind_evaluates (d : Data R) :
    Within (.rewind : Command R) d {d with input := d.backup.reverse++d.input, backup := []}
      (d.backup.length+1) := by
  generalize he : d.backup = xs
  induction xs generalizing d with
  | nil =>
    have hd : {d with input := [].reverse++d.input, backup := []} = d := by
      cases d; simp_all
    exact ⟨1, by simp, by rw [hd]; exact Evaluates.rewind_empty he⟩
  | cons b rest ih =>
    have hb : (backData d).backup = rest := by simp [backData, he]
    obtain ⟨n, hn, h⟩ := ih (backData d) hb
    have hout : {backData d with input := rest.reverse++(backData d).input, backup := []} =
        {d with input := (b::rest).reverse++d.input, backup := []} := by
      simp [backData, he, List.reverse_cons, List.append_assoc]
    rw [hout] at h
    exact ⟨1+n, by simp; omega, Evaluates.rewind_cons he h⟩

/-- Skip exactly the prescribed number of attempted reads, recording only real
bits on the backup. EOF is handled by a genuine branch. -/
def skipInput (r : R) : Command R := .loop r (.read .skip .skip .skip)

 theorem skipInput_evaluates (d : Data R) (r : R) :
    Within (skipInput r) d
      {(d.set r 0) with input := d.input.drop (d.reg r), backup := (d.input.take (d.reg r)).reverse++d.backup}
      (3*d.reg r+1) := by
  generalize hn : d.reg r = n
  induction n generalizing d with
  | zero =>
    have he : {d.set r 0 with input := d.input.drop 0, backup := (d.input.take 0).reverse++d.backup} = d := by
      simp only [List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append]
      rw [← hn, Data.set_self]
    rw [he]
    exact ⟨1, by omega, Evaluates.loop_zero hn⟩
  | succ n ih =>
    let e := readData (decData d r)
    have he : e.reg r = n := by simp [e, readData, decData, hn]
    obtain ⟨a, ha, hr⟩ := ih e he
    have hb : Evaluates (.read .skip .skip .skip) (decData d r) e 2 := by
      cases hinput : d.input with
      | nil => exact Evaluates.read_empty (d := decData d r) hinput (Evaluates.skip _)
      | cons b rest =>
        cases b
        · exact Evaluates.read_zero (d := decData d r) hinput (Evaluates.skip _)
        · exact Evaluates.read_one (d := decData d r) hinput (Evaluates.skip _)
    have hout : {e.set r 0 with input := e.input.drop n, backup := (e.input.take n).reverse++e.backup} =
        {d.set r 0 with input := d.input.drop (n+1), backup := (d.input.take (n+1)).reverse++d.backup} := by
      cases hi : d.input with
      | nil => simp [e, readData, decData, Data.set, hi]
      | cons b rest => simp [e, readData, decData, Data.set, hi, List.reverse_cons, List.append_assoc]
    rw [hout] at hr
    refine ⟨1+2+a, by omega, Evaluates.loop_pos (by omega) hb hr⟩

/-- Read one bit at a unary index; a missing bit is false. Input is restored. -/
def inputBit (index result : R) : Command R :=
  .seq (skipInput index) (.seq (.read (.inc result) .skip .skip) .rewind)

 theorem inputBit_evaluates (d : Data R) (i r : R) (hir : i ≠ r)
    (hb : d.backup = []) (hr : d.reg r = 0) :
    Within (inputBit i r) d ((d.set i 0).set r (if d.input[d.reg i]?.getD false then 1 else 0))
      (3*d.reg i+d.input.length+4) := by
  let e : Data R := {d.set i 0 with input := d.input.drop (d.reg i), backup := (d.input.take (d.reg i)).reverse++d.backup}
  have he := skipInput_evaluates d i
  let bit := (d.input[d.reg i]?).getD false
  let f : Data R := (readData e).set r (if bit then 1 else 0)
  have hread : Within (.read (.inc r) .skip .skip) e f 2 := by
    have er : e.reg r = 0 := by simp [e, Data.set, Ne.symm hir, hr]
    have bit_head : (e.input.head?).getD false = bit := by
      simp [e, bit, List.head?_drop]
    cases hi : e.input with
    | nil =>
      have hbit : bit = false := by simpa [hi] using bit_head.symm
      have hf : f = readData e := by simp [f, hbit, readData, ← er]
      exact ⟨2, le_rfl, by rw [hf]; exact Evaluates.read_empty hi (Evaluates.skip _)⟩
    | cons b rest =>
      cases b
      · have hbit : bit = false := by simpa [hi] using bit_head.symm
        have hf : f = readData e := by simp [f, hbit, readData, ← er]
        exact ⟨2, le_rfl, by rw [hf]; exact Evaluates.read_zero hi (Evaluates.skip _)⟩
      · have hbit : bit = true := by simpa [hi] using bit_head.symm
        have hf : f = incData (readData e) r := by simp [f, hbit, incData, Data.set, readData, er]
        exact ⟨2, le_rfl, by rw [hf]; exact Evaluates.read_one hi (Evaluates.inc _ _)⟩
  have hrew := rewind_evaluates f
  have restored : {f with input := f.backup.reverse++f.input, backup := []} =
      (d.set i 0).set r (if bit then 1 else 0) := by
    have heq : e.backup.reverse ++ e.input = d.input := by
      simp [e, hb]
    have heq' : (readData e).backup.reverse ++ (readData e).input = d.input := by
      rw [readData]
      simp only [List.reverse_append, List.reverse_take]
      cases hi : e.input <;> simpa [hi, List.append_assoc] using heq
    apply Data.ext
    · rfl
    · exact heq'
    · exact hb.symm
    · rfl
  have size : f.backup.length ≤ d.input.length := by
    dsimp [f, Data.set, readData, e]
    simp only [List.length_append, List.length_take, List.length_reverse, hb, List.length_nil,
      add_zero, List.length_drop]
    omega
  have hh := he.seq (hread.seq hrew)
  rw [restored] at hh
  exact hh.mono (by omega)

end Command
end OptimalMaxCut.CounterMachine

namespace OptimalMaxCut.CounterMachine
variable {R : Type} [DecidableEq R]
namespace Command

def lengthLoop (guard result : R) : Command R :=
  .loop guard (.read (.seq (.inc guard) (.inc result)) (.seq (.inc guard) (.inc result)) .skip)

 theorem lengthLoop_evaluates (d : Data R) (g r : R) (hgr : g ≠ r) (hg : d.reg g = 1) :
    Within (lengthLoop g r) d
      {((d.set g 0).set r (d.reg r+d.input.length)) with
        input := [], backup := d.input.reverse++d.backup}
      (4*d.input.length+4) := by
  generalize hx : d.input = xs
  induction xs generalizing d with
  | nil =>
    have he : readData (decData d g) = d.set g 0 := by
      simp [readData, decData, Data.set, hx, hg]
    have hread : Evaluates (.read (.seq (.inc g) (.inc r)) (.seq (.inc g) (.inc r)) .skip)
        (decData d g) (d.set g 0) 2 := by
      rw [← he]
      exact Evaluates.read_empty (d := decData d g) hx (Evaluates.skip _)
    have hloop : Evaluates (lengthLoop g r) d (d.set g 0) 4 :=
      Evaluates.loop_pos (by omega) hread (Evaluates.loop_zero (by simp))
    have hf : {((d.set g 0).set r (d.reg r + ([] : List Bool).length)) with input := [], backup := [].reverse++d.backup} = d.set g 0 := by
      apply Data.ext
      · simp [Data.set, Ne.symm hgr]
      · exact hx.symm
      · simp [Data.set]
      · rfl
    exact ⟨4, by simp, by rw [hf]; exact hloop⟩
  | cons b xs ih =>
    let e := incData (incData (readData (decData d g)) g) r
    have eg : e.reg g = 1 := by simp [e, incData, decData, readData, hgr, hg]
    have ei : e.input = xs := by simp [e, incData, decData, readData, hx]
    obtain ⟨n, hn, he⟩ := ih e eg ei
    have hread : Evaluates (.read (.seq (.inc g) (.inc r)) (.seq (.inc g) (.inc r)) .skip)
        (decData d g) e 3 := by
      have hi := Evaluates.seq (Evaluates.inc (readData (decData d g)) g)
        (Evaluates.inc (incData (readData (decData d g)) g) r)
      cases b
      · exact Evaluates.read_zero (d := decData d g) hx hi
      · exact Evaluates.read_one (d := decData d g) hx hi
    have heq : {((e.set g 0).set r (e.reg r+xs.length)) with input := [], backup := xs.reverse++e.backup} =
        {((d.set g 0).set r (d.reg r+(b::xs).length)) with input := [], backup := (b::xs).reverse++d.backup} := by
      apply Data.ext
      · ext u
        by_cases hu : u = g <;> by_cases hr : u = r <;>
          simp [e, incData, decData, readData, Data.set, hu, hr,
            hgr, Ne.symm hgr, hg, Nat.add_assoc, Nat.add_comm]
      · rfl
      · simp [e, incData, decData, readData, hx, List.reverse_cons, List.append_assoc]
      · rfl
    rw [heq] at he
    exact ⟨1+3+n, by simp; omega, Evaluates.loop_pos (by omega) hread he⟩

 def inputLength (g r : R) : Command R := .seq (.inc g) (.seq (lengthLoop g r) .rewind)

 theorem inputLength_evaluates (d : Data R) (g r : R) (hgr : g ≠ r)
    (hg : d.reg g = 0) (hr : d.reg r = 0) (hb : d.backup = []) :
    Within (inputLength g r) d (d.set r d.input.length) (5*d.input.length+6) := by
  have he := lengthLoop_evaluates (incData d g) g r hgr (by simp [incData, hg])
  obtain ⟨n,hn,h⟩ := he
  let e : Data R := {((incData d g).set g 0).set r ((incData d g).reg r+d.input.length)
    with input := [], backup := d.input.reverse++d.backup}
  have he' : Within (lengthLoop g r) (incData d g) e (4*d.input.length+4) := ⟨n,hn,h⟩
  have hw := rewind_evaluates e
  have hout : {e with input := e.backup.reverse++e.input, backup := []} = d.set r d.input.length := by
    apply Data.ext
    · ext u
      by_cases hu : u = g <;> by_cases hu' : u = r <;>
        simp [e, incData, Data.set, hu, hu', hgr, Ne.symm hgr, hg, hr]
    · simp [e, hb, Data.set]
    · exact hb.symm
    · rfl
  have size : e.backup.length = d.input.length := by simp [e, hb]
  have hfull := (Within.inc d g).seq (he'.seq hw)
  rw [hout, size] at hfull
  exact hfull.mono (by omega)

end Command
end OptimalMaxCut.CounterMachine

namespace OptimalMaxCut.CounterMachine
open scoped BigOperators
open Finset

/-- Polynomially bounded arithmetic expressions with finite bounded summation.
The only inspection of the input is by actual bit-read or length macros above.
Bounded sums suffice for divisions, remainder, bounded minimization and every
finite loop in the rounded long-code graph printer. -/
inductive Expr where
  | const (n : ℕ)
  | arg (i : ℕ)
  | length
  | bit (index : Expr)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | zero (a : Expr)
  | sum (bound body : Expr)

namespace Expr

def bind (v : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => v n

 def eval (input : List Bool) (args : ℕ → ℕ) : Expr → ℕ
  | .const n => n
  | .arg i => args i
  | .length => input.length
  | .bit e => if (input[eval input args e]?).getD false then 1 else 0
  | .add a b => eval input args a + eval input args b
  | .sub a b => eval input args a - eval input args b
  | .mul a b => eval input args a * eval input args b
  | .zero a => if eval input args a = 0 then 1 else 0
  | .sum b f => ∑ i ∈ range (eval input args b), eval input (bind args i) f

 def valueBudget : Expr → ℕ → ℕ
  | .const n, _ => n
  | .arg _, M => M
  | .length, M => M
  | .bit _, _ => 1
  | .add a b, M => valueBudget a M + valueBudget b M
  | .sub a _, M => valueBudget a M
  | .mul a b, M => valueBudget a M * valueBudget b M
  | .zero _, _ => 1
  | .sum b f, M => valueBudget b M * valueBudget f (M+valueBudget b M)

 theorem eval_le (e : Expr) (input : List Bool) (args : ℕ → ℕ) (M : ℕ)
    (hi : input.length ≤ M) (ha : ∀ i, args i ≤ M) :
    e.eval input args ≤ e.valueBudget M := by
  induction e generalizing args M with
  | const n => exact le_rfl
  | arg i => exact ha i
  | length => exact hi
  | bit e ih => simp only [eval, valueBudget]; split_ifs <;> omega
  | zero e ih => simp only [eval, valueBudget]; split_ifs <;> omega
  | add a b ia ib => exact Nat.add_le_add (ia _ _ hi ha) (ib _ _ hi ha)
  | sub a b ia ib => exact (Nat.sub_le _ _).trans (ia _ _ hi ha)
  | mul a b ia ib => exact Nat.mul_le_mul (ia _ _ hi ha) (ib _ _ hi ha)
  | sum b f ib iF =>
    have hb := ib args M hi ha
    calc
      _ ≤ ∑ _ ∈ range (eval input args b), f.valueBudget (M+b.valueBudget M) := by
        apply sum_le_sum; intro i hi'
        apply iF
        · omega
        · intro j
          cases j with
          | zero => dsimp [bind]; have := mem_range.mp hi'; omega
          | succ j => exact (ha j).trans (by omega)
      _ = eval input args b * f.valueBudget (M+b.valueBudget M) := by simp
      _ ≤ b.valueBudget M * f.valueBudget (M+b.valueBudget M) := Nat.mul_le_mul_right _ hb

 def timeBudget : Expr → ℕ → ℕ
  | .const n, _ => n+1
  | .arg _, M => 5*M+2
  | .length, M => 5*M+6
  | .bit e, M => timeBudget e M+3*valueBudget e M+M+7
  | .add a b, M | .sub a b, M => timeBudget a M+timeBudget b M+2*valueBudget b M+1
  | .mul a b, M => timeBudget a M+timeBudget b M+
      valueBudget b M*(5*valueBudget a M+3)+1+2*valueBudget a M+1+
      2*(valueBudget a M*valueBudget b M)+1
  | .zero a, M => timeBudget a M+2*valueBudget a M+2
  | .sum b f, M => timeBudget b M+valueBudget b M*
      (timeBudget f (M+valueBudget b M)+2*valueBudget f (M+valueBudget b M)+3)+2*valueBudget b M+2

 def compile (vars : ℕ → ℕ) (k : ℕ) : Expr → Command ℕ
  | .const n => Command.put k n
  | .arg i => Command.copy (vars i) k (k+1)
  | .length => Command.inputLength (k+1) k
  | .bit e => .seq (compile vars k e)
      (.seq (Command.inputBit k (k+1)) (Command.move (k+1) k))
  | .add a b => .seq (compile vars k a) (.seq (compile vars (k+1) b) (Command.move (k+1) k))
  | .sub a b => .seq (compile vars k a) (.seq (compile vars (k+1) b) (Command.subFrom (k+1) k))
  | .mul a b => .seq (compile vars k a) (.seq (compile vars (k+1) b)
      (.seq (Command.mulAdd (k+1) k (k+2) (k+3))
        (.seq (Command.clear k) (Command.move (k+2) k))))
  | .zero a => .seq (compile vars k a) (.test k (.inc k) (Command.clear k))
  | .sum b f => .seq (compile vars (k+1) b)
      (.seq (.loop (k+1) (.seq (compile (bind vars (k+2)) (k+3) f)
        (.seq (Command.move (k+3) k) (.inc (k+2))))) (Command.clear (k+2)))

end Expr
namespace Data

def Clean (d : Data ℕ) (k : ℕ) : Prop := ∀ r, k ≤ r → d.reg r = 0

 theorem Clean.mono {d : Data ℕ} {k l : ℕ} (hc : d.Clean k) (h : k ≤ l) : d.Clean l :=
  fun r hr => hc r (h.trans hr)

 theorem Clean.set_succ {d : Data ℕ} {k : ℕ} (hc : d.Clean k) (v : ℕ) :
    (d.set k v).Clean (k+1) := by
  intro r hr
  rw [set_reg_ne _ _ _ _ (by omega)]
  exact hc r (by omega)

 theorem set_args (d : Data ℕ) (vars : ℕ → ℕ) (k v : ℕ) (h : ∀ i, vars i < k) :
    (fun i => (d.set k v).reg (vars i)) = (fun i => d.reg (vars i)) := by
  funext i
  exact set_reg_ne _ _ _ _ (by have := h i; omega)

 theorem set_clean_zero {d : Data ℕ} {k r : ℕ} (hc : d.Clean k) (h : k ≤ r) :
    d.set r 0 = d := by rw [← hc r h, set_self]

end Data
end OptimalMaxCut.CounterMachine

namespace OptimalMaxCut.CounterMachine.Expr
open scoped BigOperators
open Finset Command

/-- Exact operational contract: all scratch counters are returned to zero,
original arguments and input are preserved, and a fixed explicit clock holds. -/
def Correct (e : Expr) : Prop := ∀ (vars : ℕ → ℕ) (k : ℕ) (d : Data ℕ) (M : ℕ),
    (∀ i, vars i < k) → d.Clean k → d.backup = [] → d.input.length ≤ M →
    (∀ i, d.reg (vars i) ≤ M) →
    Within (e.compile vars k) d (d.set k (e.eval d.input (fun i => d.reg (vars i)))) (e.timeBudget M)

 theorem correct_const (n : ℕ) : Correct (.const n) := by
  intro vars k d M hv hc hb hi ha
  simpa [compile, eval, timeBudget, hc k le_rfl] using put_evaluates d k n

 theorem correct_arg (i : ℕ) : Correct (.arg i) := by
  intro vars k d M hv hc hb hi ha
  have he := copy_evaluates d (vars i) k (k+1) (by have := hv i; omega)
    (by have := hv i; omega) (by omega) (hc _ (by omega))
  simp only [hc k le_rfl, zero_add] at he
  exact he.mono (by dsimp [timeBudget]; have := ha i; omega)

 theorem correct_length : Correct .length := by
  intro vars k d M hv hc hb hi ha
  exact (inputLength_evaluates d (k+1) k (by omega) (hc _ (by omega)) (hc _ le_rfl) hb).mono
    (by dsimp [timeBudget]; omega)

 theorem binary_start {a b : Expr} (hca : Correct a) (hcb : Correct b)
    (vars : ℕ → ℕ) (k : ℕ) (d : Data ℕ) (M : ℕ)
    (hv : ∀ i, vars i < k) (hc : d.Clean k) (hb : d.backup = []) (hi : d.input.length ≤ M)
    (ha : ∀ i, d.reg (vars i) ≤ M) :
    Within (.seq (a.compile vars k) (b.compile vars (k+1))) d
      ((d.set k (a.eval d.input (fun i => d.reg (vars i)))).set (k+1)
        (b.eval d.input (fun i => d.reg (vars i))))
      (a.timeBudget M+b.timeBudget M) := by
  have h1 := hca vars k d M hv hc hb hi ha
  let A := a.eval d.input (fun i => d.reg (vars i))
  have h2 := hcb vars (k+1) (d.set k A) M (fun i => by have := hv i; omega)
    (hc.set_succ A) hb hi (fun i => by
      rw [Data.set_reg_ne d k (vars i) A (Nat.ne_of_lt (hv i))]
      exact ha i)
  rw [Data.set_args d vars k A hv] at h2
  exact h1.seq h2

 theorem correct_add {a b : Expr} (hca : Correct a) (hcb : Correct b) : Correct (.add a b) := by
  intro vars k d M hv hc hb hi ha
  let A := a.eval d.input (fun i => d.reg (vars i))
  let B := b.eval d.input (fun i => d.reg (vars i))
  let e := (d.set k A).set (k+1) B
  have hs := binary_start hca hcb vars k d M hv hc hb hi ha
  have hm := Within.move e (k+1) k (by omega)
  have hout : (e.set (k+1) 0).set k (e.reg k+e.reg (k+1)) = d.set k (A+B) := by
    have hz := hc (k+1) (by omega)
    apply Data.ext
    · ext u
      by_cases hu : u = k <;> by_cases hu' : u = k+1 <;>
        simp [e, Data.set, hu, hu', hz]
    all_goals rfl
  have hm' : Within (move (k+1) k) e (d.set k (A+B)) (2*B+1) := by
    rw [hout] at hm
    simpa only [show e.reg (k+1) = B by simp [e]] using hm
  obtain ⟨s, hsb, hse⟩ := hs
  cases hse with
  | seq h1 h2 =>
    have hh := (show Within _ _ _ _ from ⟨_,le_rfl,h1⟩).seq
      ((show Within _ _ _ _ from ⟨_,le_rfl,h2⟩).seq hm')
    exact hh.mono (by have hB := b.eval_le d.input _ M hi ha; dsimp [timeBudget, B] at *; omega)

 theorem correct_sub {a b : Expr} (hca : Correct a) (hcb : Correct b) : Correct (.sub a b) := by
  intro vars k d M hv hc hb hi ha
  let A := a.eval d.input (fun i => d.reg (vars i))
  let B := b.eval d.input (fun i => d.reg (vars i))
  let e := (d.set k A).set (k+1) B
  have hs := binary_start hca hcb vars k d M hv hc hb hi ha
  have hm := subFrom_evaluates e (k+1) k (by omega)
  have hout : (e.set (k+1) 0).set k (e.reg k-e.reg (k+1)) = d.set k (A-B) := by
    have hz := hc (k+1) (by omega)
    apply Data.ext
    · ext u
      by_cases hu : u = k <;> by_cases hu' : u = k+1 <;>
        simp [e, Data.set, hu, hu', hz]
    all_goals rfl
  have hm' : Within (subFrom (k+1) k) e (d.set k (A-B)) (2*B+1) := by
    rw [hout] at hm
    simpa only [show e.reg (k+1) = B by simp [e]] using hm
  obtain ⟨s, hsb, hse⟩ := hs
  cases hse with
  | seq h1 h2 =>
    have hh := (show Within _ _ _ _ from ⟨_,le_rfl,h1⟩).seq
      ((show Within _ _ _ _ from ⟨_,le_rfl,h2⟩).seq hm')
    exact hh.mono (by have hB := b.eval_le d.input _ M hi ha; dsimp [timeBudget, B] at *; omega)

 theorem correct_zero {a : Expr} (hca : Correct a) : Correct (.zero a) := by
  intro vars k d M hv hc hb hi ha
  let A := a.eval d.input (fun i => d.reg (vars i))
  have h1 := hca vars k d M hv hc hb hi ha
  have h2 : Within (.test k (.inc k) (clear k)) (d.set k A)
      (d.set k (if A=0 then 1 else 0)) (2*A+2) := by
    by_cases hA : A=0
    · refine ⟨2, by omega, Evaluates.test_zero (r := k) (n := 1) (d := d.set k A) (by simp [hA]) ?_⟩
      simpa [hA, incData, Data.set] using Evaluates.inc (d.set k A) k
    · refine ⟨1+(2*A+1), by omega, Evaluates.test_pos (r := k) (d := d.set k A) (by simpa using hA) ?_⟩
      simpa [hA] using clear_evaluates (d.set k A) k
  have h := h1.seq h2
  exact h.mono (by dsimp [timeBudget]; have := a.eval_le d.input _ M hi ha; dsimp [A] at *; omega)

 theorem correct_bit {a : Expr} (hca : Correct a) : Correct (.bit a) := by
  intro vars k d M hv hc hb hi ha
  let A := a.eval d.input (fun i => d.reg (vars i))
  let B := if (d.input[A]?).getD false then 1 else 0
  have h1 := hca vars k d M hv hc hb hi ha
  have h2 := inputBit_evaluates (d.set k A) k (k+1) (by omega) hb
    (by rw [Data.set_reg_ne _ _ _ _ (by omega)]; exact hc _ (by omega))
  have hout2 : ((d.set k A).set k 0).set (k+1) B = d.set (k+1) B := by
    rw [Data.set_set, Data.set_clean_zero hc le_rfl]
  simp only [Data.set_reg_same] at h2
  change Within (inputBit k (k+1)) (d.set k A)
    (((d.set k A).set k 0).set (k+1) B) (3*A+d.input.length+4) at h2
  rw [hout2] at h2
  have h3 := Within.move (d.set (k+1) B) (k+1) k (by omega)
  have hout3 : ((d.set (k+1) B).set (k+1) 0).set k
      ((d.set (k+1) B).reg k+(d.set (k+1) B).reg (k+1)) = d.set k B := by
    simp only [Data.set_set]
    rw [Data.set_clean_zero hc (by omega)]
    simp [Data.set, hc k le_rfl]
  have h3' : Within (move (k+1) k) (d.set (k+1) B) (d.set k B) (2*B+1) := by
    rw [hout3] at h3
    simpa only [Data.set_reg_same] using h3
  have h := h1.seq (h2.seq h3')
  have hB : B ≤ 1 := by dsimp [B]; split_ifs <;> omega
  exact h.mono (by have hA := a.eval_le d.input _ M hi ha; dsimp [timeBudget, A] at *; omega)

end OptimalMaxCut.CounterMachine.Expr

namespace OptimalMaxCut.CounterMachine.Command
variable {R : Type} [DecidableEq R]
 theorem Within.assoc {a b c : Command R} {d e : Data R} {B : ℕ}
    (h : Within (.seq (.seq a b) c) d e B) : Within (.seq a (.seq b c)) d e B := by
  obtain ⟨n, hn, he⟩ := h
  cases he with
  | seq hab hc =>
    cases hab with
    | seq ha hb =>
      exact ⟨_, by omega, Evaluates.seq ha (Evaluates.seq hb hc)⟩
end OptimalMaxCut.CounterMachine.Command
namespace OptimalMaxCut.CounterMachine.Expr
open Command

 theorem correct_mul {a b : Expr} (hca : Correct a) (hcb : Correct b) : Correct (.mul a b) := by
  intro vars k d M hv hc hb hi ha
  let A := a.eval d.input (fun i => d.reg (vars i))
  let B := b.eval d.input (fun i => d.reg (vars i))
  let e := (d.set k A).set (k+1) B
  have hs := binary_start hca hcb vars k d M hv hc hb hi ha
  have hz1 := hc (k+1) (by omega)
  have hz2 := hc (k+2) (by omega)
  have hz3 := hc (k+3) (by omega)
  have hm := mulAdd_evaluates e (k+1) k (k+2) (k+3) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by simp [e, hz3, Data.set])
  have hout : (e.set (k+1) 0).set (k+2) (e.reg (k+2)+e.reg (k+1)*e.reg k) =
      (d.set k A).set (k+2) (A*B) := by
    apply Data.ext
    · ext u
      by_cases h0 : u = k <;> by_cases h1 : u = k+1 <;> by_cases h2 : u = k+2 <;>
        simp [e, Data.set, h0, h1, h2, hz1, hz2, Nat.mul_comm]
    all_goals rfl
  rw [hout] at hm
  have hm' : Within (mulAdd (k+1) k (k+2) (k+3)) e ((d.set k A).set (k+2) (A*B))
      (B*(5*A+3)+1) := by simpa [e, Data.set] using hm
  let f := (d.set k A).set (k+2) (A*B)
  have hf := Within.clear f k
  have houtf : f.set k 0 = d.set (k+2) (A*B) := by
    change (((d.set k A).set (k+2) (A*B)).set k 0) = _
    rw [Data.set_comm _ k (k+2) _ _ (by omega)]
    rw [Data.set_set]
    rw [Data.set_comm _ (k+2) k _ _ (by omega), Data.set_clean_zero hc le_rfl]
  rw [houtf] at hf
  have hf' : Within (clear k) f (d.set (k+2) (A*B)) (2*A+1) := by
    simpa [f, Data.set] using hf
  have hg := Within.move (d.set (k+2) (A*B)) (k+2) k (by omega)
  have houtg : ((d.set (k+2) (A*B)).set (k+2) 0).set k
      ((d.set (k+2) (A*B)).reg k+(d.set (k+2) (A*B)).reg (k+2)) = d.set k (A*B) := by
    rw [Data.set_set, Data.set_clean_zero hc (by omega)]
    simp [Data.set, hc k le_rfl]
  rw [houtg] at hg
  have hg' : Within (move (k+2) k) (d.set (k+2) (A*B)) (d.set k (A*B)) (2*(A*B)+1) := by
    simpa only [Data.set_reg_same] using hg
  have hh := (hs.seq (hm'.seq (hf'.seq hg'))).assoc
  apply hh.mono
  have hA := a.eval_le d.input _ M hi ha
  have hB := b.eval_le d.input _ M hi ha
  change a.timeBudget M+b.timeBudget M+(B*(5*A+3)+1+(2*A+1+(2*(A*B)+1))) ≤ _
  change A ≤ a.valueBudget M at hA
  change B ≤ b.valueBudget M at hB
  dsimp only [timeBudget]
  calc
    _ ≤ a.timeBudget M+b.timeBudget M+
        (b.valueBudget M*(5*a.valueBudget M+3)+1+
          (2*a.valueBudget M+1+(2*(a.valueBudget M*b.valueBudget M)+1))) := by gcongr
    _ = _ := by omega

end OptimalMaxCut.CounterMachine.Expr

end

end OAI
-- source: Gadgets/ValuePolynomial.lean

namespace OAI

noncomputable section
namespace OptimalMaxCut.CounterMachine.Expr
open Polynomial

 noncomputable def valuePolynomial : Expr → Polynomial ℕ
  | .const n => C n
  | .arg _ | .length => X
  | .bit _ | .zero _ => 1
  | .add a b => valuePolynomial a+valuePolynomial b
  | .sub a _ => valuePolynomial a
  | .mul a b => valuePolynomial a*valuePolynomial b
  | .sum b f => valuePolynomial b*(valuePolynomial f).comp (X+valuePolynomial b)

 theorem valuePolynomial_eval (e : Expr) (M : ℕ) :
    e.valuePolynomial.eval M = e.valueBudget M := by
  induction e generalizing M <;>
    simp_all [valuePolynomial, valueBudget, Polynomial.eval_comp]

 noncomputable def timePolynomial : Expr → Polynomial ℕ
  | .const n => C (n+1)
  | .arg _ => 5*X+2
  | .length => 5*X+6
  | .bit e => timePolynomial e+3*valuePolynomial e+X+7
  | .add a b | .sub a b => timePolynomial a+timePolynomial b+2*valuePolynomial b+1
  | .mul a b => timePolynomial a+timePolynomial b+
      valuePolynomial b*(5*valuePolynomial a+3)+1+2*valuePolynomial a+1+
      2*(valuePolynomial a*valuePolynomial b)+1
  | .zero a => timePolynomial a+2*valuePolynomial a+2
  | .sum b f => timePolynomial b+valuePolynomial b*
      ((timePolynomial f).comp (X+valuePolynomial b)+
        2*(valuePolynomial f).comp (X+valuePolynomial b)+3)+2*valuePolynomial b+2

 theorem timePolynomial_eval (e : Expr) (M : ℕ) :
    e.timePolynomial.eval M = e.timeBudget M := by
  induction e generalizing M <;>
    simp_all [timePolynomial, timeBudget, valuePolynomial_eval, Polynomial.eval_comp]

end OptimalMaxCut.CounterMachine.Expr

end

end OAI
-- source: Estimates/CorrectSum.lean

namespace OAI

noncomputable section
namespace OptimalMaxCut.CounterMachine.Expr
open scoped BigOperators
open Finset Command

 theorem correct_sum {b f : Expr} (hcb : Correct b) (hcf : Correct f) : Correct (.sum b f) := by
  intro vars k d M hv hc hb hi ha
  let args := fun i => d.reg (vars i)
  let B := b.eval d.input args
  let F := fun i => f.eval d.input (bind args i)
  let V := b.valueBudget M
  let W := f.valueBudget (M+V)
  let T := f.timeBudget (M+V)
  have hB : B ≤ V := b.eval_le d.input args M hi ha
  have hF : ∀ i < B, F i ≤ W := by
    intro i hi'
    apply f.eval_le
    · omega
    · intro j; cases j with
      | zero => dsimp [bind]; omega
      | succ j => exact (ha j).trans (by omega)
  let state : ℕ → Data ℕ := fun i =>
    ((d.set k (∑ j ∈ range (B-i), F j)).set (k+1) i).set (k+2) (B-i)
  have hz : ∀ r, k ≤ r → d.reg r = 0 := hc
  have hbnd := hcb vars (k+1) d M (fun i => by have := hv i; omega)
    (hc.mono (by omega)) hb hi ha
  have hstart : state B = d.set (k+1) B := by
    simp only [state, Nat.sub_self, range_zero, sum_empty]
    rw [Data.set_clean_zero hc le_rfl]
    exact Data.set_clean_zero ((hc.mono (by omega)).set_succ B) le_rfl
  have hloop : Within (.loop (k+1) (.seq (compile (bind vars (k+2)) (k+3) f)
      (.seq (move (k+3) k) (.inc (k+2))))) (state B) (state 0) (B*(T+2*W+3)+1) := by
    apply (Within.loop (k+1) _ state B (T+2*W+2))
    · intro i hi'
      simp [state, Data.set]
    · intro i hi'
      let j := B-(i+1)
      let e := decData (state (i+1)) (k+1)
      have hj : j < B := by dsimp [j]; omega
      have hindex : B-i = j+1 := by dsimp [j]; omega
      have heclean : e.Clean (k+3) := by
        intro r hr
        have h0 : r ≠ k := by omega
        have h1 : r ≠ k+1 := by omega
        have h2 : r ≠ k+2 := by omega
        simp [e, decData, state, Data.set, h0, h1, h2, hc r (by omega)]
      have henv : (fun u => e.reg (bind vars (k+2) u)) = bind args j := by
        funext u
        cases u with
        | zero => simp [e, decData, state, Data.set, bind, j]
        | succ u =>
          have h0 : vars u ≠ k := by have := hv u; omega
          have h1 : vars u ≠ k+1 := by have := hv u; omega
          have h2 : vars u ≠ k+2 := by have := hv u; omega
          simp [e, decData, state, Data.set, bind, args, h0, h1, h2]
      have heargs : ∀ u, e.reg (bind vars (k+2) u) ≤ M+V := by
        intro u
        change (fun u => e.reg (bind vars (k+2) u)) u ≤ M+V
        rw [henv]
        cases u with
        | zero => dsimp [bind]; omega
        | succ u => exact (ha u).trans (by omega)
      have hf := hcf (bind vars (k+2)) (k+3) e (M+V)
        (fun u => by cases u with
          | zero => dsimp [bind]; omega
          | succ u => dsimp [bind]; have := hv u; omega) heclean hb (by exact hi.trans (by omega)) heargs
      rw [henv] at hf
      change Within _ e (e.set (k+3) (F j)) T at hf
      have hm := Within.move (e.set (k+3) (F j)) (k+3) k (by omega)
      let out := (((e.set (k+3) (F j)).set (k+3) 0).set k
        ((e.set (k+3) (F j)).reg k+(e.set (k+3) (F j)).reg (k+3)))
      have hh := hf.seq (hm.seq (Within.inc out (k+2)))
      have hsum : (∑ u ∈ range (B-i), F u) = (∑ u ∈ range j, F u)+F j := by
        rw [hindex, sum_range_succ]
      have hout : incData out (k+2) = state i := by
        apply Data.ext
        · ext u
          have hz3 := hc (k+3) (by omega)
          by_cases h0 : u = k <;> by_cases h1 : u = k+1 <;>
            by_cases h2 : u = k+2 <;> by_cases h3 : u = k+3 <;>
            simp [out, e, state, Data.set, incData, decData,
              h0, h1, h2, h3, j, hsum, hz3] <;> omega
        all_goals rfl
      rw [hout] at hh
      apply hh.mono
      simp only [Data.set_reg_same]
      have := hF j hj
      omega
  rw [hstart] at hloop
  have hclear := Within.clear (state 0) (k+2)
  have hout : (state 0).set (k+2) 0 = d.set k (∑ j ∈ range B, F j) := by
    dsimp only [state]
    rw [Data.set_set]
    apply Data.ext
    · ext u
      have hz1 := hc (k+1) (by omega)
      have hz2 := hc (k+2) (by omega)
      by_cases h0 : u = k <;> by_cases h1 : u = k+1 <;> by_cases h2 : u = k+2 <;>
        simp [Data.set, h0, h1, h2, hz1, hz2]
    all_goals rfl
  rw [hout] at hclear
  have hclear' : Within (clear (k+2)) (state 0) (d.set k (∑ j ∈ range B, F j)) (2*B+1) := by
    simpa [state, Data.set] using hclear
  have hh := hbnd.seq (hloop.seq hclear')
  apply hh.mono

  change _ ≤ b.timeBudget M+V*(T+2*W+3)+2*V+2
  have ht := Nat.mul_le_mul_right (T+2*W+3) hB
  omega

 theorem correct (e : Expr) : Correct e := by
  induction e with
  | const n => exact correct_const n
  | arg i => exact correct_arg i
  | length => exact correct_length
  | bit a ih => exact correct_bit ih
  | add a b ia ib => exact correct_add ia ib
  | sub a b ia ib => exact correct_sub ia ib
  | mul a b ia ib => exact correct_mul ia ib
  | zero a ih => exact correct_zero ih
  | sum b f ib iF => exact correct_sum ib iF

end OptimalMaxCut.CounterMachine.Expr

namespace OptimalMaxCut.CounterMachine

 def Data.restrict (N : ℕ) (d : Data ℕ) : Data (Fin N) :=
  ⟨fun r => d.reg r.val, d.input, d.backup, d.output⟩

namespace Command

 def Bounded (N : ℕ) : Command ℕ → Prop
  | .skip | .write _ | .discard | .rewind => True
  | .inc r | .dec r => r < N
  | .seq a b => Bounded N a ∧ Bounded N b
  | .test r a b => r < N ∧ Bounded N a ∧ Bounded N b
  | .read a b c => Bounded N a ∧ Bounded N b ∧ Bounded N c
  | .loop r b => r < N ∧ Bounded N b

 def regCount : Command ℕ → ℕ
  | .skip | .write _ | .discard | .rewind => 0
  | .inc r | .dec r => r+1
  | .seq a b => max a.regCount b.regCount
  | .test r a b => max (r+1) (max a.regCount b.regCount)
  | .read a b c => max a.regCount (max b.regCount c.regCount)
  | .loop r b => max (r+1) b.regCount

 theorem bounded_of_count (c : Command ℕ) (N : ℕ) (h : c.regCount ≤ N) : c.Bounded N := by
  induction c <;> simp_all [Bounded, regCount]

 def restrict (N : ℕ) : (c : Command ℕ) → Bounded N c → Command (Fin N)
  | .skip, _ => .skip
  | .inc r, h => .inc ⟨r,h⟩
  | .dec r, h => .dec ⟨r,h⟩
  | .write b, _ => .write b
  | .discard, _ => .discard
  | .rewind, _ => .rewind
  | .seq a b, h => .seq (restrict N a h.1) (restrict N b h.2)
  | .test r a b, h => .test ⟨r,h.1⟩ (restrict N a h.2.1) (restrict N b h.2.2)
  | .read a b c, h => .read (restrict N a h.1) (restrict N b h.2.1) (restrict N c h.2.2)
  | .loop r b, h => .loop ⟨r,h.1⟩ (restrict N b h.2)

 theorem restrict_inc (N : ℕ) (d : Data ℕ) (r : ℕ) (h : r<N) :
    (incData d r).restrict N = incData (d.restrict N) ⟨r,h⟩ := by
  apply Data.ext
  · ext u
    simp only [Data.restrict, incData]
    by_cases hu : u.val = r
    · have he : u = ⟨r,h⟩ := Fin.ext hu
      simp [he]
    · have he : u ≠ ⟨r,h⟩ := fun he => hu (congrArg Fin.val he)
      simp [hu, he]
  all_goals rfl

 theorem restrict_dec (N : ℕ) (d : Data ℕ) (r : ℕ) (h : r<N) :
    (decData d r).restrict N = decData (d.restrict N) ⟨r,h⟩ := by
  apply Data.ext
  · ext u
    simp only [Data.restrict, decData]
    by_cases hu : u.val = r
    · have he : u = ⟨r,h⟩ := Fin.ext hu
      simp [he]
    · have he : u ≠ ⟨r,h⟩ := fun he => hu (congrArg Fin.val he)
      simp [hu, he]
  all_goals rfl

 theorem Evaluates.restrict {c : Command ℕ} {d e : Data ℕ} {n : ℕ}
    (he : Evaluates c d e n) (N : ℕ) (h : Bounded N c) :
    Evaluates (c.restrict N h) (d.restrict N) (e.restrict N) n := by
  induction he with
  | skip d => exact Evaluates.skip _
  | inc d r => simpa only [Command.restrict, restrict_inc N d r h] using Evaluates.inc (d.restrict N) ⟨r,h⟩
  | dec d r => simpa only [Command.restrict, restrict_dec N d r h] using Evaluates.dec (d.restrict N) ⟨r,h⟩
  | write d b => exact Evaluates.write _ _
  | discard d => exact Evaluates.discard _
  | rewind_empty hh => exact Evaluates.rewind_empty hh
  | rewind_cons hh he ih => exact Evaluates.rewind_cons hh (ih trivial)
  | seq h1 h2 i1 i2 => exact (i1 h.1).seq (i2 h.2)
  | test_zero hr he ih => exact Evaluates.test_zero hr (ih h.2.1)
  | test_pos hr he ih => exact Evaluates.test_pos hr (ih h.2.2)
  | read_one hr he ih => exact Evaluates.read_one hr (ih h.1)
  | read_zero hr he ih => exact Evaluates.read_zero hr (ih h.2.1)
  | read_empty hr he ih => exact Evaluates.read_empty hr (ih h.2.2)
  | loop_zero hr => exact Evaluates.loop_zero hr
  | @loop_pos r b d e f n m hr h1 h2 i1 i2 =>
    exact Evaluates.loop_pos hr (by simpa only [restrict_dec N d r h.1] using i1 h.2) (i2 h)

 def finite (c : Command ℕ) : Command (Fin c.regCount) :=
  c.restrict c.regCount (c.bounded_of_count _ le_rfl)

 theorem finite_evaluates {c : Command ℕ} {d e : Data ℕ} {n : ℕ}
    (h : Evaluates c d e n) : Evaluates c.finite (d.restrict c.regCount) (e.restrict c.regCount) n :=
  h.restrict _ _

end Command

open scoped BigOperators
open Command

/-- A bit table specified by two bounded-arithmetic expressions. These are
syntax, not assumed computable functions or unit-time arithmetic oracles. -/
def table (len bit : Expr) (input : List Bool) : List Bool :=
  List.ofFn (fun i : Fin (len.eval input (fun _ => 0)) =>
    decide (bit.eval input (fun _ => i.val) ≠ 0))

 def emit (r : ℕ) : Command ℕ := .test r (.write false) (.seq (clear r) (.write true))

 theorem emit_evaluates (d : Data ℕ) (r : ℕ) :
    Within (emit r) d (writeData (d.set r 0) (decide (d.reg r ≠ 0))) (2*d.reg r+3) := by
  by_cases hr : d.reg r = 0
  · refine ⟨2, by omega, ?_⟩
    have h := Evaluates.test_zero (r := r) (b := .seq (clear r) (.write true)) hr
      (Evaluates.write d false)
    have hd : d.set r 0 = d := by rw [← hr, Data.set_self]
    simpa [emit, hr, hd] using h
  · have h := Evaluates.test_pos (a := .write false) hr
      ((clear_evaluates d r).seq (Evaluates.write (d.set r 0) true))
    exact ⟨1+(2*d.reg r+1+1), by omega, by simpa [emit, hr] using h⟩

 def print (len bit : Expr) : Command ℕ :=
  .seq (len.compile (fun _ => 0) 1)
    (.loop 1 (.seq (bit.compile (fun _ => 1) 2) (emit 2)))

 theorem print_evaluates (len bit : Expr) (input : List Bool) :
    Within (print len bit) (initial input)
      {initial input with output := table len bit input}
      (len.timeBudget input.length+len.valueBudget input.length*
        (bit.timeBudget (input.length+len.valueBudget input.length)+
          2*bit.valueBudget (input.length+len.valueBudget input.length)+4)+1) := by
  let d : Data ℕ := initial input
  let L := len.eval input (fun _ => 0)
  let V := len.valueBudget input.length
  let M := input.length+V
  let T := bit.timeBudget M
  let W := bit.valueBudget M
  let out := table len bit input
  have hL : L ≤ V := len.eval_le input _ _ le_rfl (by simp)
  have holen : out.length = L := by simp [out, table, L]
  let state : ℕ → Data ℕ := fun i => {d.set 1 i with output := out.drop i}
  have hlen := len.correct (fun _ => 0) 1 d input.length (by omega)
    (by intro r hr; rfl) rfl le_rfl (by simp [d, initial])
  have hstart : state L = d.set 1 L := by
    simp [state, ← holen, d, initial, Data.set]
  have hloop : Within (.loop 1 (.seq (bit.compile (fun _ => 1) 2) (emit 2)))
      (state L) (state 0) (L*(T+2*W+4)+1) := by
    apply Within.loop 1 _ state L (T+2*W+3)
    · intro i hi; simp [state]
    · intro i hi
      let e := decData (state (i+1)) 1
      have heReg : e.reg = Function.update (fun _ => 0) 1 i := by
        simp [e, state, decData, Data.set, d, initial]
      have heClean : e.Clean 2 := by
        intro r hr
        rw [heReg]
        simp [show r ≠ 1 by omega]
      have heAt : e.reg 1 = i := by simp [heReg]
      have heArg : (fun u : ℕ => e.reg ((fun _ => 1) u)) = (fun _ => i) := by
        funext u; simp [heReg]
      have hc := bit.correct (fun _ => 1) 2 e M (by omega) heClean rfl
        (by change input.length ≤ M; dsimp [M]; omega)
        (by intro u; rw [heAt]; dsimp [M]; omega)
      rw [heArg] at hc
      let B := bit.eval input (fun _ => i)
      change Within _ e (e.set 2 B) T at hc
      have hemit := emit_evaluates (e.set 2 B) 2
      have hd : (e.set 2 B).set 2 0 = e := by
        rw [Data.set_set, Data.set_clean_zero heClean le_rfl]
      simp only [hd, Data.set_reg_same] at hemit
      have hh := hc.seq hemit
      have hdrop : decide (B ≠ 0) :: out.drop (i+1) = out.drop i := by
        have hi' : i < out.length := by omega
        rw [← List.getElem_cons_drop hi']
        congr 1
        simp [out, table, B]
      have hout : writeData e (decide (B ≠ 0)) = state i := by
        apply Data.ext
        · simp [writeData, heReg, state, d, initial, Data.set]
        · rfl
        · rfl
        · exact hdrop
      rw [hout] at hh
      apply hh.mono
      have hB : B ≤ W := bit.eval_le input _ M (by dsimp [M]; omega) (by intro u; dsimp [M]; omega)
      omega
  rw [hstart] at hloop
  have zend : state 0 = {initial input with output := table len bit input} := by
    simp [state, d, Data.set, initial, out]
  rw [zend] at hloop
  exact (hlen.seq hloop).mono (by

    change _ ≤ len.timeBudget input.length+V*(T+2*W+4)+1
    have := Nat.mul_le_mul_right (T+2*W+4) hL
    omega)

/-- Required cleanup before Mathlib's exact halt-list convention. -/
def eraseInput : Command ℕ := .seq (inputLength 1 0) (.loop 0 .discard)

 theorem eraseInput_evaluates (d : Data ℕ) (hz : d.Clean 0) (hb : d.backup = []) :
    Within eraseInput d {d with input := []} (7*d.input.length+7) := by
  have hl := inputLength_evaluates d 1 0 (by omega) (hz 1 (by omega)) (hz 0 le_rfl) hb
  let state : ℕ → Data ℕ := fun i => {d.set 0 i with input := d.input.drop (d.input.length-i)}
  have hs : state d.input.length = d.set 0 d.input.length := by simp [state, Data.set]
  have hf : state 0 = {d with input := []} := by
    simp [state, Data.set_clean_zero hz le_rfl]
  have hloop : Within (.loop 0 .discard) (state d.input.length) (state 0) (2*d.input.length+1) := by
    have h := Within.loop 0 (.discard : Command ℕ) state d.input.length 1
    have heq : 2*d.input.length+1 = d.input.length*(1+1)+1 := by omega
    rw [heq]
    apply h
    · intro i hi; simp [state]
    · intro i hi
      have he : discardData (decData (state (i+1)) 0) = state i := by
        apply Data.ext
        · simp [state, discardData, decData, Data.set]
        · simp only [discardData, decData, state, Data.set]
          rw [List.tail_drop]
          congr 1
          omega
        all_goals rfl
      exact ⟨1,le_rfl, by rw [← he]; exact Evaluates.discard _⟩
  rw [hs, hf] at hloop
  exact (hl.seq hloop).mono (by omega)

end OptimalMaxCut.CounterMachine

end

end OAI
-- source: Machines/Printer.lean

namespace OAI

noncomputable section
namespace OptimalMaxCut.CounterMachine
open Turing Polynomial Command

def printer (len bit : Expr) : Command ℕ := .seq (print len bit) eraseInput

noncomputable def printerTime (len bit : Expr) : Polynomial ℕ :=
  len.timePolynomial+len.valuePolynomial*
    (bit.timePolynomial.comp (X+len.valuePolynomial)+
      2*bit.valuePolynomial.comp (X+len.valuePolynomial)+4)+1+7*X+8

 theorem printer_evaluates (len bit : Expr) (input : List Bool) :
    Within (printer len bit) (initial input)
      ⟨fun _ => 0, [], [], table len bit input⟩ ((printerTime len bit).eval input.length-1) := by
  have hp := print_evaluates len bit input
  have he := eraseInput_evaluates {initial input with output := table len bit input}
    (by intro r hr; rfl) rfl
  have h := hp.seq he
  apply h.mono
  simp only [printerTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp, Expr.timePolynomial_eval, Expr.valuePolynomial_eval]

  simp only [initial] at *
  omega

 theorem halted_eq {R : Type} [DecidableEq R] [Fintype R] (c : Command R) (out : List Bool) :
    embed (⟨⟨fun _ => 0, [], [], out⟩, none⟩ : Configuration R c.FinalLabel) =
      haltList c.finiteMachine out := by
  unfold embed haltList
  congr 1
  funext k
  cases k <;> simp [tapes, finiteMachine, machine]
  rfl

/-- A genuine polynomial-time finite Boolean-tape Turing machine for any closed
bounded-arithmetic bit table. This is an operational theorem, not a closure
axiom or a unit-cost machine convention. -/
noncomputable def tableComputer (len bit : Expr) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) id (table len bit) where
  tm := (printer len bit).finite.finiteMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := printerTime len bit
  outputsFun input := by
    let h := printer_evaluates len bit input
    let n := Classical.choose h
    have hn := Classical.choose_spec h
    have he := Command.finite_evaluates hn.2
    change Evaluates _ (initial input) ⟨fun _ => 0, [], [], table len bit input⟩ n at he
    have run := machine_run he
    have hout := halted_eq (printer len bit).finite (table len bit input)
    have run' : StateTransition.EvalsToInTime (printer len bit).finite.finiteMachine.step
        (initList (printer len bit).finite.finiteMachine input)
        (some (haltList (printer len bit).finite.finiteMachine (table len bit input))) (n+1) := by
      convert run using 1
      congr 1
      unfold haltList embed
      congr 1
      funext k
      cases k <;> simp [tapes, finiteMachine, machine]
      rfl
    let run := run'
    refine ⟨⟨run.steps, ?_⟩, ?_⟩
    · change (flip Option.bind (printer len bit).finite.finiteMachine.step)^[run.steps]
        (some (initList (printer len bit).finite.finiteMachine (input.map (id : Bool → Bool)))) =
        some (haltList (printer len bit).finite.finiteMachine ((table len bit input).map (id : Bool → Bool)))
      erw [List.map_id, List.map_id]
      exact run.evals_in_steps
    · have hs := run.steps_le_m
      have hb := hn.1
      have hp : 0 < (printerTime len bit).eval input.length := by
        simp only [printerTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp, Expr.timePolynomial_eval, Expr.valuePolynomial_eval]
        omega
      change run.steps ≤ (printerTime len bit).eval input.length
      omega

 theorem tableComputer_finiteAlphabet (len bit : Expr) (k : (tableComputer len bit).tm.K) :
    Finite ((tableComputer len bit).tm.Γ k) := inferInstanceAs (Finite Bool)

end OptimalMaxCut.CounterMachine

end

end OAI

end

-- R3.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6 (lean/OAI/Computability/MaxCut). See LICENSE.openai. -/
-- source: Estimates/Rename.lean

namespace OAI

noncomputable section
namespace OptimalMaxCut.CounterMachine.Expr
open scoped BigOperators
open Finset

def rename (ρ : ℕ → ℕ) : Expr → Expr
  | .const n => .const n
  | .arg i => .arg (ρ i)
  | .length => .length
  | .bit e => .bit (rename ρ e)
  | .add a b => .add (rename ρ a) (rename ρ b)
  | .sub a b => .sub (rename ρ a) (rename ρ b)
  | .mul a b => .mul (rename ρ a) (rename ρ b)
  | .zero a => .zero (rename ρ a)
  | .sum b f => .sum (rename ρ b) (rename (bind (fun i => ρ i+1) 0) f)

@[simp] theorem rename_eval (e : Expr) (ρ : ℕ → ℕ) (input : List Bool) (args : ℕ → ℕ) :
    (e.rename ρ).eval input args = e.eval input (fun i => args (ρ i)) := by
  induction e generalizing ρ args <;> simp only [rename, eval] at *
  all_goals try simp_all
  case sum b f ib iF =>
    apply sum_congr rfl
    intro i hi
    congr 1
    funext j
    cases j <;> rfl

def bindExpr (σ : ℕ → Expr) (e : Expr) : ℕ → Expr
  | 0 => e
  | i+1 => σ i

def subst (σ : ℕ → Expr) : Expr → Expr
  | .const n => .const n
  | .arg i => σ i
  | .length => .length
  | .bit e => .bit (subst σ e)
  | .add a b => .add (subst σ a) (subst σ b)
  | .sub a b => .sub (subst σ a) (subst σ b)
  | .mul a b => .mul (subst σ a) (subst σ b)
  | .zero a => .zero (subst σ a)
  | .sum b f => .sum (subst σ b) (subst (bindExpr (fun i => (σ i).rename Nat.succ) (.arg 0)) f)

@[simp] theorem subst_eval (e : Expr) (σ : ℕ → Expr) (input : List Bool) (args : ℕ → ℕ) :
    (e.subst σ).eval input args = e.eval input (fun i => (σ i).eval input args) := by
  induction e generalizing σ args <;> simp only [subst, eval] at *
  all_goals try simp_all
  case sum b f ib iF =>
    apply sum_congr rfl
    intro i hi
    congr 1
    funext j
    cases j with
    | zero => rfl
    | succ j => simp [bindExpr, bind]

def positive (a : Expr) : Expr := .zero (.zero a)
def equal (a b : Expr) : Expr := .zero (.add (.sub a b) (.sub b a))
def le (a b : Expr) : Expr := .zero (.sub a b)
def lt (a b : Expr) : Expr := le (.add a (.const 1)) b

@[simp] theorem positive_eval (a : Expr) (input : List Bool) (args : ℕ → ℕ) :
    (positive a).eval input args = if a.eval input args ≠ 0 then 1 else 0 := by
  simp [positive, eval]

@[simp] theorem equal_eval (a b : Expr) (input : List Bool) (args : ℕ → ℕ) :
    (equal a b).eval input args = if a.eval input args = b.eval input args then 1 else 0 := by
  by_cases h : a.eval input args = b.eval input args
  · simp only [equal, eval, h, Nat.sub_self, Nat.zero_add, ↓reduceIte]
  · have hn : a.eval input args-b.eval input args+(b.eval input args-a.eval input args) ≠ 0 := by omega
    simp only [equal, eval, if_neg h]
    exact if_neg hn

@[simp] theorem le_eval (a b : Expr) (input : List Bool) (args : ℕ → ℕ) :
    (le a b).eval input args = if a.eval input args ≤ b.eval input args then 1 else 0 := by
  simp [le, eval, Nat.sub_eq_zero_iff_le]

@[simp] theorem lt_eval (a b : Expr) (input : List Bool) (args : ℕ → ℕ) :
    (lt a b).eval input args = if a.eval input args < b.eval input args then 1 else 0 := by
  simp [lt, eval]

def cond (c a b : Expr) : Expr := .add (.mul (positive c) a) (.mul (.zero c) b)
@[simp] theorem cond_eval (c a b : Expr) (input : List Bool) (args : ℕ → ℕ) :
    (cond c a b).eval input args = if c.eval input args ≠ 0 then a.eval input args else b.eval input args := by
  simp only [cond, eval, positive_eval]; split_ifs <;> simp_all

def quotient (a b : Expr) : Expr :=
  .mul (positive b) (.sum a (le (.mul (.add (.arg 0) (.const 1)) (b.rename Nat.succ)) (a.rename Nat.succ)))

 theorem quotient_sum (a b : ℕ) (hb : 0 < b) :
    (∑ i ∈ range a, if (i+1)*b ≤ a then (1:ℕ) else 0) = a/b := by
  have hcond (i : ℕ) : (i+1)*b ≤ a ↔ i < a/b := by
    rw [← Nat.le_div_iff_mul_le hb, Nat.add_one_le_iff]
  simp_rw [hcond]
  rw [sum_boole]
  have hs : {i ∈ range a | i < a/b} = range (a/b) := by
    ext i; simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp (fun hi => hi.trans_le (Nat.div_le_self _ _))
  simp only [hs, card_range, Nat.cast_id]

@[simp] theorem quotient_eval (a b : Expr) (input : List Bool) (args : ℕ → ℕ) :
    (quotient a b).eval input args = a.eval input args / b.eval input args := by
  simp only [quotient, eval, positive_eval, le_eval, rename_eval, bind]
  by_cases hb : b.eval input args = 0
  · simp [hb]
  · simp only [hb, ne_eq, not_false_eq_true, ↓reduceIte, one_mul]
    simpa using quotient_sum (a.eval input args) (b.eval input args) (by omega)

def remainder (a b : Expr) : Expr := .sub a (.mul (quotient a b) b)
@[simp] theorem remainder_eval (a b : Expr) (input : List Bool) (args : ℕ → ℕ) :
    (remainder a b).eval input args = a.eval input args % b.eval input args := by
  simp only [remainder, eval, quotient_eval]
  exact Nat.mod_eq_sub_div_mul.symm

def power (a : Expr) : ℕ → Expr
  | 0 => .const 1
  | n+1 => .mul (power a n) a
@[simp] theorem power_eval (a : Expr) (n : ℕ) (input : List Bool) (args : ℕ → ℕ) :
    (power a n).eval input args = (a.eval input args)^n := by
  induction n <;> simp [power, eval, pow_succ, *]

end OptimalMaxCut.CounterMachine.Expr

end

end OAI
-- source: Encoding/BitValue.lean

namespace OAI

noncomputable section
namespace OptimalMaxCut.CounterMachine.Expr
open scoped BigOperators
open Finset

def bitValue (input : List Bool) (i : ℕ) : ℕ := if (input[i]?).getD false then 1 else 0

def zeroPrefix (input : List Bool) (i : ℕ) : ℕ :=
  ∑ j ∈ range i, (1-bitValue input j)

def wordValue (input : List Bool) (k : ℕ) : ℕ :=
  ∑ i ∈ range input.length, bitValue input i * (if zeroPrefix input i = k then 1 else 0)

def prefixZeros (i : Expr) : Expr := .sum i (.zero (.bit (.arg 0)))
def word (k : Expr) : Expr := .sum .length
  (.mul (.bit (.arg 0)) (equal (prefixZeros (.arg 0)) (k.rename Nat.succ)))

@[simp] theorem prefixZeros_eval (i : Expr) (input : List Bool) (args : ℕ → ℕ) :
    (prefixZeros i).eval input args = zeroPrefix input (i.eval input args) := by
  simp only [prefixZeros, eval, bind, zeroPrefix, bitValue]
  apply sum_congr rfl
  intro j hj
  by_cases h : (input[j]?).getD false = true <;> simp [h]

@[simp] theorem word_eval (k : Expr) (input : List Bool) (args : ℕ → ℕ) :
    (word k).eval input args = wordValue input (k.eval input args) := by
  simp [word, eval, prefixZeros_eval, equal_eval, wordValue, bitValue, bind]
  rfl

@[simp] theorem bitValue_cons_zero (a : Bool) (s : List Bool) :
    bitValue (a::s) 0 = if a then 1 else 0 := by simp [bitValue]
@[simp] theorem bitValue_cons_succ (a : Bool) (s : List Bool) (i : ℕ) :
    bitValue (a::s) (i+1) = bitValue s i := by simp [bitValue]
@[simp] theorem zeroPrefix_zero (input : List Bool) : zeroPrefix input 0 = 0 := by simp [zeroPrefix]
@[simp] theorem zeroPrefix_cons_succ (a : Bool) (s : List Bool) (i : ℕ) :
    zeroPrefix (a::s) (i+1) = (if a then 0 else 1)+zeroPrefix s i := by
  rw [zeroPrefix, sum_range_succ']
  simp only [bitValue_cons_zero, bitValue_cons_succ, zeroPrefix]
  cases a <;> simp [add_comm]

@[simp] theorem wordValue_nil (k : ℕ) : wordValue [] k = 0 := by simp [wordValue]

 theorem wordValue_true (s : List Bool) (k : ℕ) :
    wordValue (true::s) k = (if k=0 then 1 else 0)+wordValue s k := by
  rw [wordValue, List.length_cons, sum_range_succ']
  simp [wordValue, eq_comm, add_comm]

@[simp] theorem wordValue_false_zero (s : List Bool) : wordValue (false::s) 0 = 0 := by
  rw [wordValue, List.length_cons, sum_range_succ']
  simp

 theorem wordValue_false_succ (s : List Bool) (k : ℕ) :
    wordValue (false::s) (k+1) = wordValue s k := by
  rw [wordValue, List.length_cons, sum_range_succ']
  simp [wordValue, Nat.add_comm 1]

 theorem wordValue_block_zero (n : ℕ) (s : List Bool) :
    wordValue (List.replicate n true ++ false::s) 0 = n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ, List.cons_append, wordValue_true, ↓reduceIte, ih]; omega

 theorem wordValue_block_succ (n k : ℕ) (s : List Bool) :
    wordValue (List.replicate n true ++ false::s) (k+1) = wordValue s k := by
  induction n with
  | zero => simpa using wordValue_false_succ s k
  | succ n ih => simp [List.replicate_succ, wordValue_true, ih]

-- unaryWords: provided by Layer (identical definition)

 theorem wordValue_encoded (words : List ℕ) (k : ℕ) :
    wordValue (unaryWords words) k = (words[k]?).getD 0 := by
  induction words generalizing k with
  | nil => simp [unaryWords]
  | cons n words ih =>
    cases k with
    | zero => simpa [unaryWords, List.append_assoc] using wordValue_block_zero n (unaryWords words)
    | succ k =>
      simp only [unaryWords, List.flatMap_cons, List.append_assoc, List.singleton_append]
      change wordValue (List.replicate n true ++ false :: unaryWords words) (k+1) = _
      rw [wordValue_block_succ, ih]
      simp

end OptimalMaxCut.CounterMachine.Expr

end

end OAI
-- source: Estimates/Divides.lean

namespace OAI

noncomputable section
namespace OptimalMaxCut.CounterMachine.Expr
open scoped BigOperators
open Finset
open scoped Classical

theorem indicator_and (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1:ℕ) else 0)*(if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP,hQ]

def divides (a b : Expr) : Expr := .zero (remainder b a)
@[simp] theorem divides_eval (a b : Expr) (input : List Bool) (args : ℕ → ℕ) :
    (divides a b).eval input args = if a.eval input args ∣ b.eval input args then 1 else 0 := by
  simp [divides, eval, Nat.dvd_iff_mod_eq_zero]

def prime (n : Expr) : Expr := .mul (le (.const 2) n)
  (.zero (.sum n (.mul (le (.const 2) (.arg 0)) (divides (.arg 0) (n.rename Nat.succ)))))

@[simp] theorem prime_eval (n : Expr) (input : List Bool) (args : ℕ → ℕ) :
    (prime n).eval input args = if (n.eval input args).Prime then 1 else 0 := by
  simp only [prime, eval, le_eval, divides_eval, rename_eval, bind]
  have h : (∑ i ∈ range (n.eval input args),
      (if 2 ≤ i then 1 else 0) * (if i ∣ n.eval input args then 1 else 0) : ℕ) = 0 ↔
      ∀ i, 2 ≤ i → i < n.eval input args → ¬ i ∣ n.eval input args := by
    rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    constructor
    · intro h i hi hn hd
      have hh := h i (mem_range.mpr hn)
      simp [hi, hd] at hh
    · intro h i hi
      by_cases h2 : 2 ≤ i
      · simp [h2, h i h2 (mem_range.mp hi)]
      · simp [h2]
  have hx : (if 2 ≤ n.eval input args then 1 else 0) *
      (if (∑ i ∈ range (n.eval input args),
        (if 2 ≤ i then 1 else 0)*(if i ∣ n.eval input args then 1 else 0) : ℕ)=0 then 1 else 0) =
        (if (n.eval input args).Prime then 1 else 0) := by
    simp only [h]
    exact (indicator_and _ _).trans (by simp only [Nat.prime_def_lt'])
  exact hx

def powTwo (n : Expr) : Expr := .mul (positive n)
  (.zero (.sum (.add n (.const 1))
    (.mul (prime (.arg 0)) (.mul (divides (.arg 0) (n.rename Nat.succ))
      (.zero (equal (.arg 0) (.const 2)))))))

@[simp] theorem powTwo_eval (n : Expr) (input : List Bool) (args : ℕ → ℕ) :
    (powTwo n).eval input args = if ∃ k : ℕ, n.eval input args = 2^k then 1 else 0 := by
  let N := n.eval input args
  have h : (∑ i ∈ range (N+1), (if i.Prime then 1 else 0)*
      ((if i ∣ N then 1 else 0)*(if (if i=2 then 1 else 0)=0 then 1 else 0)) : ℕ) = 0 ↔
      ∀ i ≤ N, i.Prime → i ∣ N → i=2 := by
    rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    constructor
    · intro h i hi hp hd
      have hh := h i (mem_range.mpr (by omega))
      by_contra hn
      simp [hp,hd,hn] at hh
    · intro h i hi
      by_cases hp : i.Prime <;> by_cases hd : i ∣ N <;> simp_all
      exact h i (by omega) hp hd
  have hh : (N ≠ 0 ∧ ∀ i ≤ N, i.Prime → i ∣ N → i=2) ↔ ∃ k : ℕ, N=2^k := by
    constructor
    · rintro ⟨hn,hp⟩
      exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn (fun {d} hd hdn => hp d (Nat.le_of_dvd (by omega) hdn) hd hdn)⟩
    · rintro ⟨k,hk⟩
      rw [hk]
      refine ⟨by positivity, ?_⟩
      intro i hi hp hd
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
  simp only [powTwo, eval, positive_eval, prime_eval, divides_eval, equal_eval, rename_eval, bind]
  change (if N ≠ 0 then 1 else 0)*(if _=0 then 1 else 0) = if ∃ k, N=2^k then 1 else 0
  have hx : (if N ≠ 0 then 1 else 0)*(if
      (∑ i ∈ range (N+1), (if i.Prime then 1 else 0)*
      ((if i ∣ N then 1 else 0)*(if (if i=2 then 1 else 0)=0 then 1 else 0)) : ℕ) = 0
      then 1 else 0) = (if ∃ k, N=2^k then 1 else 0) := by
    simp only [h]
    exact (indicator_and _ _).trans (by simp only [hh])
  exact hx

/-- Cardinality of powers of two not exceeding an integer, hence its bit length. -/
def size (n : Expr) : Expr := .sum (.add n (.const 1)) (powTwo (.arg 0))

 theorem count_powers (N : ℕ) :
    (∑ i ∈ range (N+1), if ∃ k : ℕ, i=2^k then (1:ℕ) else 0) = N.size := by
  rw [sum_boole]
  have hb : {i ∈ range (N+1) | ∃ k : ℕ, i=2^k} = (range N.size).image (fun k => 2^k) := by
    ext i
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hi,k,rfl⟩
      exact ⟨k, Nat.lt_size.mpr (by omega), rfl⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨by have := Nat.lt_size.mp hk; omega, k, rfl⟩
  rw [hb, card_image_of_injective _ (by intro a b h; exact (Nat.pow_right_injective (by omega : 2 ≤ 2)) h), card_range, Nat.cast_id]

@[simp] theorem size_eval (n : Expr) (input : List Bool) (args : ℕ → ℕ) :
    (size n).eval input args = (n.eval input args).size := by
  simp only [size, eval, powTwo_eval, bind]
  exact count_powers (n.eval input args)

/-- Locate the unique power of two having the requested binary digit index.
Search is bounded by n+1; no exponentially large unary number is ever built. -/
def digitPower (n i : Expr) : Expr := .sum (.add n (.const 1))
  (.mul (.arg 0) (.mul (powTwo (.arg 0))
    (equal (size (.arg 0)) (.add (i.rename Nat.succ) (.const 1)))))

 theorem digitPower_eval (n i : Expr) (input : List Bool) (args : ℕ → ℕ)
    (hi : i.eval input args < (n.eval input args).size) :
    (digitPower n i).eval input args = 2^(i.eval input args) := by
  simp only [digitPower, eval, powTwo_eval, size_eval, equal_eval, rename_eval, bind]
  let N := n.eval input args
  let I := i.eval input args
  have hpow : 2^I ∈ range (N+1) := mem_range.mpr (by have hh := Nat.lt_size.mp hi; change 2^I ≤ N at hh; omega)
  rw [sum_eq_single_of_mem (2^I) hpow]
  · simp [Nat.size_pow, I]
  · intro b hb hne
    by_cases hp : ∃ k : ℕ, b=2^k
    · obtain ⟨k,rfl⟩ := hp
      have hk : k ≠ I := by rintro rfl; exact hne rfl
      simp only [Nat.size_pow, Nat.add_right_cancel_iff]
      have hk' : k ≠ i.eval input (fun j => args j) := hk
      simp [hk']
    · simp [hp]

def digit (n i : Expr) : Expr := remainder (quotient n (digitPower n i)) (.const 2)

 theorem digit_eval (n i : Expr) (input : List Bool) (args : ℕ → ℕ)
    (hi : i.eval input args < (n.eval input args).size) :
    (digit n i).eval input args = n.eval input args / 2^(i.eval input args) % 2 := by
  simp [digit, eval, digitPower_eval n i input args hi]

end OptimalMaxCut.CounterMachine.Expr

end

end OAI
-- source: Estimates/ListSum.lean

namespace OAI

noncomputable section
namespace OptimalMaxCut.CounterMachine.Expr
open scoped BigOperators
open Finset
open scoped Classical

def listSum {I : Type} (l : List I) (f : I → Expr) : Expr :=
  l.foldr (fun i s => .add (f i) s) (.const 0)
@[simp] theorem listSum_eval {I : Type} (l : List I) (f : I → Expr)
    (input : List Bool) (args : ℕ → ℕ) :
    (listSum l f).eval input args = (l.map (fun i => (f i).eval input args)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (f i).eval input args + (listSum l f).eval input args = _
    simp [ih]

noncomputable def finiteSum {I : Type} [Fintype I] (f : I → Expr) : Expr :=
  listSum Finset.univ.toList f
@[simp] theorem finiteSum_eval {I : Type} [Fintype I] (f : I → Expr)
    (input : List Bool) (args : ℕ → ℕ) :
    (finiteSum f).eval input args = ∑ i, (f i).eval input args := by
  simp [finiteSum]

/-- First successful bounded index. All searches are expanded into finite
counter loops, so the certificate does not postulate a search operation. -/
def least (bound predicate : Expr) : Expr :=
  .sum bound (.mul (.arg 0) (.mul (positive predicate)
    (.zero (.sum (.arg 0) (positive (predicate.rename (fun
      | 0 => 0
      | j+1 => j+2)))))))

 theorem least_eval (bound predicate : Expr) (input : List Bool) (args : ℕ → ℕ) :
    (least bound predicate).eval input args =
      ∑ i ∈ range (bound.eval input args),
        if predicate.eval input (bind args i) ≠ 0 ∧
          ∀ j < i, predicate.eval input (bind args j) = 0 then i else 0 := by
  have hb (i j : ℕ) : (fun k => bind (bind args i) j (match k with
      | 0 => 0
      | k+1 => k+2)) = bind args j := by
    funext k; cases k <;> rfl
  simp only [least, eval, positive_eval, rename_eval, hb]
  apply sum_congr rfl
  intro i hi
  have hz : (∑ j ∈ range i,
      if predicate.eval input (bind args j) ≠ 0 then (1:ℕ) else 0) = 0 ↔
      ∀ j < i, predicate.eval input (bind args j)=0 := by
    simp only [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), mem_range]
    simp
  change i * ((if predicate.eval input (bind args i) ≠ 0 then 1 else 0) *
    (if (∑ j ∈ range i, if predicate.eval input (bind args j) ≠ 0 then (1:ℕ) else 0)=0 then 1 else 0)) = _
  simp only [hz]
  rw [indicator_and]
  split_ifs <;> simp

end OptimalMaxCut.CounterMachine.Expr

namespace OptimalMaxCut.CounterMachine.Expr
open scoped BigOperators
open Finset
open scoped Classical

theorem least_eq (bound predicate : Expr) (input : List Bool) (args : ℕ → ℕ) (k : ℕ)
    (hk : k < bound.eval input args)
    (hp : predicate.eval input (bind args k) ≠ 0)
    (he : ∀ j < k, predicate.eval input (bind args j) = 0) :
    (least bound predicate).eval input args = k := by
  rw [least_eval, sum_eq_single_of_mem k (mem_range.mpr hk)]
  · exact if_pos ⟨hp, he⟩
  · intro j hj hne
    by_cases h : j < k
    · simp [he j h]
    · have hkj : k < j := by omega
      split_ifs with hgood
      · exact False.elim (hp (hgood.2 k hkj))
      · rfl

end OptimalMaxCut.CounterMachine.Expr
namespace OptimalMaxCut.CounterMachine.Expr
open scoped BigOperators
open Finset
open scoped Classical

def Represented (f : List Bool → (ℕ → ℕ) → ℕ) : Prop :=
  ∃ e : Expr, ∀ input args, e.eval input args = f input args

namespace Represented
variable {f g h : List Bool → (ℕ → ℕ) → ℕ}
theorem const (n : ℕ) : Represented (fun _ _ => n) := ⟨.const n, by intros; rfl⟩
theorem arg (k : ℕ) : Represented (fun _ a => a k) := ⟨.arg k, by intros; rfl⟩
theorem word (hf : Represented f) : Represented (fun s a => wordValue s (f s a)) := by
  obtain ⟨e,he⟩ := hf; exact ⟨Expr.word e, by intros; simp [he]⟩
theorem add (hf : Represented f) (hg : Represented g) : Represented (fun s a => f s a+g s a) := by
  obtain ⟨e,he⟩ := hf; obtain ⟨d,hd⟩ := hg; exact ⟨.add e d, by intros; simp [eval,he,hd]⟩
theorem sub (hf : Represented f) (hg : Represented g) : Represented (fun s a => f s a-g s a) := by
  obtain ⟨e,he⟩ := hf; obtain ⟨d,hd⟩ := hg; exact ⟨.sub e d, by intros; simp [eval,he,hd]⟩
theorem mul (hf : Represented f) (hg : Represented g) : Represented (fun s a => f s a*g s a) := by
  obtain ⟨e,he⟩ := hf; obtain ⟨d,hd⟩ := hg; exact ⟨.mul e d, by intros; simp [eval,he,hd]⟩
theorem div (hf : Represented f) (hg : Represented g) : Represented (fun s a => f s a/g s a) := by
  obtain ⟨e,he⟩ := hf; obtain ⟨d,hd⟩ := hg; exact ⟨quotient e d, by intros; simp [he,hd]⟩
theorem mod (hf : Represented f) (hg : Represented g) : Represented (fun s a => f s a%g s a) := by
  obtain ⟨e,he⟩ := hf; obtain ⟨d,hd⟩ := hg; exact ⟨remainder e d, by intros; simp [he,hd]⟩
theorem pow (hf : Represented f) (n : ℕ) : Represented (fun s a => f s a^n) := by
  obtain ⟨e,he⟩ := hf; exact ⟨power e n, by intros; simp [he]⟩
theorem eq (hf : Represented f) (hg : Represented g) :
    Represented (fun s a => if f s a=g s a then 1 else 0) := by
  obtain ⟨e,he⟩ := hf; obtain ⟨d,hd⟩ := hg; exact ⟨equal e d, by intros; simp [he,hd]⟩
theorem lt (hf : Represented f) (hg : Represented g) :
    Represented (fun s a => if f s a<g s a then 1 else 0) := by
  obtain ⟨e,he⟩ := hf; obtain ⟨d,hd⟩ := hg; exact ⟨Expr.lt e d, by intros; simp [he,hd]⟩
theorem cond (hf : Represented f) (hg : Represented g) (hh : Represented h) :
    Represented (fun s a => if f s a ≠ 0 then g s a else h s a) := by
  obtain ⟨e,he⟩ := hf; obtain ⟨d,hd⟩ := hg; obtain ⟨c,hc⟩ := hh
  exact ⟨Expr.cond e d c, by intros; simp [he,hd,hc]⟩
theorem sum (hf : Represented f) (hg : Represented g) :
    Represented (fun s a => ∑ i ∈ range (f s a), g s (bind a i)) := by
  obtain ⟨e,he⟩ := hf; obtain ⟨d,hd⟩ := hg
  exact ⟨.sum e d, by intros; simp [eval,he,hd]⟩
theorem finiteSum {I : Type} [Fintype I] {f : I → List Bool → (ℕ → ℕ) → ℕ}
    (hf : ∀ i, Represented (f i)) : Represented (fun s a => ∑ i, f i s a) := by
  choose e he using hf
  exact ⟨Expr.finiteSum e, by intros; simp [he]⟩
theorem rename (hf : Represented f) (r : ℕ → ℕ) :
    Represented (fun s a => f s (fun k => a (r k))) := by
  obtain ⟨e,he⟩ := hf
  exact ⟨e.rename r, by intros; simp [he]⟩
theorem subst (hf : Represented f) {v : ℕ → List Bool → (ℕ → ℕ) → ℕ}
    (hv : ∀ k, Represented (v k)) : Represented (fun s a => f s (fun k => v k s a)) := by
  obtain ⟨e,he⟩ := hf; choose d hd using hv
  exact ⟨e.subst d, by intros; simp [he,hd]⟩
theorem congr (hf : Represented f) (h : ∀ s a, f s a=g s a) : Represented g := by
  obtain ⟨e,he⟩ := hf; exact ⟨e, fun s a => (he s a).trans (h s a)⟩
end Represented
end OptimalMaxCut.CounterMachine.Expr
namespace OptimalMaxCut.LongCode
open scoped BigOperators
open Finset
open OptimalMaxCut.Unweighted
open scoped Classical

 theorem roundedWeights_integer {I : Type} [Fintype I] {N : ℕ}
    (p : Law I) (endpoints : I → Fin N × Fin N) (v0 : Fin N)
    (P : ℕ) (hP : 0 < P) (u v : Fin N) :
    roundedWeights p endpoints v0 P hP u v =
      if u=v then 0 else
        ((∑ i : I, ((if endpoints i = (u,v) then ⌊(P:ℚ)*p.weight i⌋₊ else 0) +
          (if endpoints i = (v,u) then ⌊(P:ℚ)*p.weight i⌋₊ else 0)) : ℕ) : ℚ) / P := by
  by_cases huv : u=v
  · simp [roundedWeights, aggregate, huv]
  · simp only [roundedWeights, aggregate, huv, ↓reduceIte, Law.push, Fintype.sum_option,
      Law.grid, Law.gridWeight]
    have hn : (v0,v0) ≠ (u,v) := by rintro ⟨⟩; exact huv rfl
    have hn' : (v0,v0) ≠ (v,u) := by rintro ⟨⟩; exact huv rfl
    simp only [hn, hn', ↓reduceIte, zero_add, Nat.cast_sum, Nat.cast_add]
    rw [Finset.sum_add_distrib, add_div, Finset.sum_div, Finset.sum_div]
    congr 1 <;> (apply Finset.sum_congr rfl; intro i hi; split_ifs <;> simp)

namespace InstanceAdapter
variable {q : ℕ}

def degree (g : MaxCutGames.Foundations.Target.Instance q) (y : Fin g.vertices) : ℕ :=
  ∑ e : Fin g.constraints.length, if g.constraints[e].target = y then 1 else 0

 theorem degree_eq (g : MaxCutGames.Foundations.Target.Instance q) (y : Fin g.vertices) :
    degree g y = Law.fiberSize (fun e : Fin g.constraints.length => g.constraints[e].target) y := by
  let : Nonempty (Fin g.constraints.length) := Fin.pos_iff_nonempty.mp g.constraintCount_positive
  simp only [degree, Law.fiberSize_eq_sum, Fin.getElem_fin]
  apply Finset.sum_congr rfl
  intro e he
  split_ifs <;> simp_all

 theorem sampleLaw_weight (g : MaxCutGames.Foundations.Target.Instance q) (t : ℚ)
    (ht : t ∈ Set.Icc (-1:ℚ) 1) (y : Fin g.vertices) (e f : Fin g.constraints.length)
    (x z : Cube (Fin q)) :
    ((ofInstance g).sampleLaw t ht).weight (y,e,f,x,z) =
      if g.constraints[e].target=y ∧ g.constraints[f].target=y then
        (degree g y : ℚ) * (jointLaw t ht q).weight (x,z) /
          ((g.constraints.length:ℚ)*(degree g y:ℚ)^2)
      else 0 := by
  let : Nonempty (Fin g.constraints.length) := Fin.pos_iff_nonempty.mp g.constraintCount_positive
  simp only [Game.sampleLaw, Law.bind, ofInstance, Law.fiberMarginal, Law.fiberConditional,
    Fintype.card_fin, ← degree_eq]
  simp only [Fin.getElem_fin] at *
  by_cases hd : degree g y = 0
  · simp [hd]
  · have hdQ : (degree g y:ℚ) ≠ 0 := by exact_mod_cast hd
    by_cases he : g.constraints[e.val].target=y <;> by_cases hf : g.constraints[f.val].target=y <;>
      simp [hd,he,hf] ; field_simp

end InstanceAdapter
end OptimalMaxCut.LongCode
namespace OptimalMaxCut.LongCode.InstanceAdapter
open scoped BigOperators
open Finset MaxCutGames.Foundations.Target
open CounterMachine.Expr
open scoped Classical

/-- Exact unary game codec used by the supplied binary reduction. -/
-- rowWords, words, bits: provided by Layer (identical definitions)

@[simp] theorem rowWords_length {n q : ℕ} (c : Constraint n q) :
    (rowWords c).length = q+2 := by simp [rowWords]

theorem flatMap_getD {A B : Type} (l : List A) (f : A → List B) (d : B) (r : ℕ)
    (hf : ∀ a ∈ l, (f a).length=r) (e : Fin l.length) (j : ℕ) (hj : j<r) :
    ((l.flatMap f)[e.val*r+j]?).getD d = ((f l[e])[j]?).getD d := by
  induction l with
  | nil => exact e.elim0
  | cons a l ih =>
    rcases e with ⟨e,he⟩
    simp only [Fin.getElem_fin] at *
    cases e with
    | zero => simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
              rw [List.getElem?_append_left (by simpa [hf a (by simp)] using hj)]
    | succ e =>
      have ha := hf a (by simp)
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by rw [ha]; nlinarith)]
      have hx : (e+1)*r+j-(f a).length=e*r+j := by rw [ha, Nat.add_mul]; omega
      rw [hx]
      exact ih (fun b hb => hf b (by simp [hb])) ⟨e,by simpa using he⟩

theorem word_header {q : ℕ} (g : Instance q) :
    wordValue (bits g) 0 = g.vertices ∧ wordValue (bits g) 1 = q ∧
      wordValue (bits g) 2 = g.constraints.length := by
  simp [bits,wordValue_encoded,words]

theorem word_row {q : ℕ} (g : Instance q) (e : Fin g.constraints.length)
    (j : ℕ) (hj : j<q+2) :
    wordValue (bits g) (3+e.val*(q+2)+j) = ((rowWords g.constraints[e])[j]?).getD 0 := by
  rw [bits, wordValue_encoded]
  simp only [words, List.cons_append, List.nil_append]
  have hx : 3+e.val*(q+2)+j = (e.val*(q+2)+j)+1+1+1 := by omega
  rw [hx]
  simp only [List.getElem?_cons_succ]
  exact flatMap_getD g.constraints rowWords 0 (q+2) (by intros; simp) e j hj

 theorem row_source {q : ℕ} (g : Instance q) (e : Fin g.constraints.length) :
    wordValue (bits g) (3+e.val*(q+2)) = g.constraints[e].source.val := by
  simpa [rowWords] using word_row g e 0 (by omega)
 theorem row_target {q : ℕ} (g : Instance q) (e : Fin g.constraints.length) :
    wordValue (bits g) (3+e.val*(q+2)+1) = g.constraints[e].target.val := by
  simpa [rowWords] using word_row g e 1 (by omega)
 theorem row_image {q : ℕ} (g : Instance q) (e : Fin g.constraints.length) (i : Fin q) :
    wordValue (bits g) (3+e.val*(q+2)+(2+i.val)) = g.constraints[e].permutation.images[i].val := by
  have h := word_row g e (2+i.val) (by omega)
  simpa [rowWords, Nat.add_comm 2] using h

end OptimalMaxCut.LongCode.InstanceAdapter
namespace OptimalMaxCut.CounterMachine.Expr.Represented
open scoped BigOperators
open Finset
open scoped Classical
variable {f g h j : List Bool → (ℕ → ℕ) → ℕ}
theorem iteEq (hf : Represented f) (hg : Represented g) (hh : Represented h) (hj : Represented j) :
    Represented (fun s a => if f s a=g s a then h s a else j s a) := by
  exact (cond (eq hf hg) hh hj).congr (by intros; split_ifs <;> simp_all)
theorem iteAndEq {v w : List Bool → (ℕ → ℕ) → ℕ}
    (hf : Represented f) (hg : Represented g) (hh : Represented h) (hj : Represented j)
    (hv : Represented v) (hw : Represented w) :
    Represented (fun s a => if f s a=g s a ∧ h s a=j s a then v s a else w s a) := by
  exact (cond ((eq hf hg).mul (eq hh hj)) hv hw).congr (by intros; split_ifs <;> simp_all)
theorem indicatorAnd {P Q : List Bool → (ℕ → ℕ) → Prop}
    (hp : Represented (fun s a => if P s a then 1 else 0))
    (hq : Represented (fun s a => if Q s a then 1 else 0)) :
    Represented (fun s a => if P s a ∧ Q s a then 1 else 0) :=
  (hp.mul hq).congr (fun _ _ => indicator_and _ _)
theorem iteProp {P : List Bool → (ℕ → ℕ) → Prop}
    (hp : Represented (fun s a => if P s a then 1 else 0))
    (hh : Represented h) (hj : Represented j) :
    Represented (fun s a => if P s a then h s a else j s a) := by
  exact (cond hp hh hj).congr (by intros; split_ifs <;> simp_all)
theorem bounded {F : List Bool → (ℕ → ℕ) → ℕ → ℕ}
    (hb : Represented f)
    (hF : Represented (fun s a => F s (fun k => a (k+1)) (a 0))) :
    Represented (fun s a => ∑ i ∈ range (f s a), F s a i) := by
  exact (sum hb hF).congr (by intros; rfl)
end OptimalMaxCut.CounterMachine.Expr.Represented

namespace OptimalMaxCut.RawGrid
open scoped BigOperators
open Finset
open CounterMachine.Expr LongCode
open scoped Classical

def vertices (s : List Bool) : ℕ := wordValue s 0
def edges (s : List Bool) : ℕ := wordValue s 2
def row (q : ℕ) (s : List Bool) (e j : ℕ) := wordValue s (3+e*(q+2)+j)
def degree (q : ℕ) (s : List Bool) (y : ℕ) :=
  ∑ e ∈ range (edges s), if row q s e 1=y then 1 else 0
def lookup {q : ℕ} (x : Cube (Fin q)) (j : ℕ) : ℕ :=
  ∑ i : Fin q, if i.val=j then (finTwoEquiv.symm (x i)).val else 0
def permCode {q : ℕ} (s : List Bool) (e : ℕ) (x : Cube (Fin q)) : ℕ :=
  ∑ i : Fin q, lookup x (row q s e (2+i.val)) * 2^i.val
def query {q : ℕ} (s : List Bool) (e : ℕ) (x : Cube (Fin q)) : ℕ :=
  permCode s e x+2^q*row q s e 0
def gridSize (q K : ℕ) (s : List Bool) : ℕ :=
  (K+1)*(vertices s * (edges s * (edges s * (2^q*2^q)))+1)
def atom {q : ℕ} (t : ℚ) (ht : t ∈ Set.Icc (-1:ℚ) 1) (K : ℕ)
    (s : List Bool) (y e f : ℕ) (x z : Cube (Fin q)) : ℕ :=
  if row q s e 1=y ∧ row q s f 1=y then
    gridSize q K s*degree q s y*((jointLaw t ht q).weight (x,z)).num.toNat /
     (((jointLaw t ht q).weight (x,z)).den*edges s*(degree q s y)^2)
  else 0

noncomputable def weights (q : ℕ) (t : ℚ) (ht : t ∈ Set.Icc (-1:ℚ) 1) (K : ℕ)
    (s : List Bool) (u v : ℕ) : ℕ :=
  if u=v then 0 else
    ∑ y ∈ range (vertices s), ∑ e ∈ range (edges s), ∑ f ∈ range (edges s),
      ∑ x : Cube (Fin q), ∑ z : Cube (Fin q),
        ((if query s e x=u ∧ query s f (antipode z)=v then atom t ht K s y e f x z else 0)+
        (if query s e x=v ∧ query s f (antipode z)=u then atom t ht K s y e f x z else 0))

namespace Rep
open CounterMachine.Expr.Represented
variable {f g h : List Bool → (ℕ → ℕ) → ℕ}
theorem vertices : Represented (fun s _ => RawGrid.vertices s) := word (Represented.const 0)
theorem edges : Represented (fun s _ => RawGrid.edges s) := word (Represented.const 2)
theorem row (q : ℕ) (hf : Represented f) (hg : Represented g) :
    Represented (fun s a => RawGrid.row q s (f s a) (g s a)) :=
  word (((Represented.const 3).add (hf.mul (Represented.const (q+2)))).add hg)
theorem degree (q : ℕ) (hy : Represented f) : Represented (fun s a => RawGrid.degree q s (f s a)) := by
  apply bounded edges
  exact eq (row q (Represented.arg 0) (Represented.const 1)) (hy.rename Nat.succ)
theorem lookup {q : ℕ} (x : Cube (Fin q)) (hj : Represented f) :
    Represented (fun s a => RawGrid.lookup x (f s a)) := by
  exact Represented.finiteSum (fun i => iteEq (Represented.const i.val) hj (Represented.const (finTwoEquiv.symm (x i)).val) (Represented.const 0))
theorem permCode {q : ℕ} (x : Cube (Fin q)) (he : Represented f) :
    Represented (fun s a => RawGrid.permCode s (f s a) x) := by
  exact Represented.finiteSum (fun i => (lookup x (row q he (Represented.const (2+i.val)))).mul (Represented.const (2^i.val)))
theorem query {q : ℕ} (x : Cube (Fin q)) (he : Represented f) :
    Represented (fun s a => RawGrid.query s (f s a) x) :=
  (permCode x he).add ((Represented.const (2^q)).mul (row q he (Represented.const 0)))
theorem gridSize (q K : ℕ) : Represented (fun s _ => RawGrid.gridSize q K s) :=
  (Represented.const (K+1)).mul ((vertices.mul (edges.mul (edges.mul (Represented.const (2^q*2^q))))).add (Represented.const 1))
theorem atom {q : ℕ} (t : ℚ) (ht : t ∈ Set.Icc (-1:ℚ) 1) (K : ℕ)
    (x z : Cube (Fin q)) (hy : Represented f) (he : Represented g) (hf : Represented h) :
    Represented (fun s a => RawGrid.atom t ht K s (f s a) (g s a) (h s a) x z) := by
  refine iteAndEq (row q he (Represented.const 1)) hy (row q hf (Represented.const 1)) hy ?_ (Represented.const 0)
  exact ((gridSize q K).mul (degree q hy) |>.mul (Represented.const ((jointLaw t ht q).weight (x,z)).num.toNat)).div
    (((Represented.const ((jointLaw t ht q).weight (x,z)).den).mul edges).mul ((degree q hy).pow 2))

theorem weights (q : ℕ) (t : ℚ) (ht : t ∈ Set.Icc (-1:ℚ) 1) (K : ℕ)
    (hu : Represented f) (hv : Represented g) :
    Represented (fun s a => RawGrid.weights q t ht K s (f s a) (g s a)) := by
  refine iteEq hu hv (Represented.const 0) ?_
  apply bounded vertices
  apply bounded edges
  apply bounded edges
  apply Represented.finiteSum
  intro x
  apply Represented.finiteSum
  intro z
  let hu' := hu.rename (fun j => j+3)
  let hv' := hv.rename (fun j => j+3)
  have hA := atom t ht K x z (Represented.arg 2) (Represented.arg 1) (Represented.arg 0)
  exact (iteAndEq (query x (Represented.arg 1)) hu' (query (antipode z) (Represented.arg 0)) hv' hA (Represented.const 0)).add
    (iteAndEq (query x (Represented.arg 1)) hv' (query (antipode z) (Represented.arg 0)) hu' hA (Represented.const 0))
end Rep
end OptimalMaxCut.RawGrid

end

end OAI

end

-- R4.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6 (lean/OAI/Computability/MaxCut). See LICENSE.openai. -/
-- source: Encoding/InputEncoding.lean lines 35-49 (frame_length, nameBits_length)
namespace OAI
namespace MaxCutGames.BinaryEncoding
@[simp] theorem frame_length (bits : List Bool) :
    (frame bits).length = 2 * bits.length + 1 := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp [frame, ih]; omega

@[simp] theorem nameBits_length (name : Nat) :
    (nameBits name).length = 2 * name.size + 1 := by
  simp [nameBits, Nat.size_eq_bits_len]
end MaxCutGames.BinaryEncoding
end OAI
-- source: Encoding/VerticesBits.lean

namespace OAI

noncomputable section
namespace OptimalMaxCut.RawGrid
open scoped BigOperators
open Finset MaxCutGames.Foundations.Target
open LongCode LongCode.InstanceAdapter CounterMachine.Expr
open scoped Classical

@[simp] theorem vertices_bits {q : ℕ} (g : Instance q) : vertices (bits g) = g.vertices := (word_header g).1
@[simp] theorem edges_bits {q : ℕ} (g : Instance q) : edges (bits g) = g.constraints.length := (word_header g).2.2
@[simp] theorem row_source {q : ℕ} (g : Instance q) (e : Fin g.constraints.length) :
    row q (bits g) e 0 = g.constraints[e].source.val := by
  simpa [row] using InstanceAdapter.row_source g e
@[simp] theorem row_target {q : ℕ} (g : Instance q) (e : Fin g.constraints.length) :
    row q (bits g) e 1 = g.constraints[e].target.val := InstanceAdapter.row_target g e
@[simp] theorem row_image {q : ℕ} (g : Instance q) (e : Fin g.constraints.length) (i : Fin q) :
    row q (bits g) e (2+i.val) = g.constraints[e].permutation.images[i].val := InstanceAdapter.row_image g e i

@[simp] theorem degree_bits {q : ℕ} (g : Instance q) (y : Fin g.vertices) :
    degree q (bits g) y = InstanceAdapter.degree g y := by
  rw [degree, edges_bits, ← Fin.sum_univ_eq_sum_range]
  unfold InstanceAdapter.degree
  apply sum_congr rfl
  intro e he
  rw [row_target]
  simp only [Fin.val_inj]

@[simp] theorem lookup_fin {q : ℕ} (x : Cube (Fin q)) (i : Fin q) :
    lookup x i.val = (finTwoEquiv.symm (x i)).val := by
  simp [lookup, Fin.val_inj]

@[simp] theorem permCode_bits {q : ℕ} (g : Instance q) (e : Fin g.constraints.length)
    (x : Cube (Fin q)) :
    permCode (bits g) e x = (cubeEquiv q (cubePerm (MaxCutGames.Explicit.MachineOutputContract.permutationEquiv g.constraints[e].permutation) x)).val := by
  simp only [permCode, row_image, lookup_fin, cubeEquiv, Equiv.trans_apply, finFunctionFinEquiv_apply]
  rfl

@[simp] theorem query_bits {q : ℕ} (g : Instance q) (e : Fin g.constraints.length)
    (x : Cube (Fin q)) :
    query (bits g) e x = (vertexEquiv g.vertices q
      (g.constraints[e].source,cubePerm (MaxCutGames.Explicit.MachineOutputContract.permutationEquiv g.constraints[e].permutation) x)).val := by
  simp only [query, permCode_bits, row_source]
  rfl

@[simp] theorem gridSize_bits {q : ℕ} (g : Instance q) (K : ℕ) :
    gridSize q K (bits g) = Game.gridSize (Fin g.vertices) (Fin g.constraints.length) q K := by
  simp [gridSize, Game.gridSize, Game.Sample, vertices_bits, edges_bits]

 theorem rational_floor (c : ℚ) (hc : 0 ≤ c) (P d m : ℕ) :
    ⌊(P:ℚ)*((d:ℚ)*c/((m:ℚ)*(d:ℚ)^2))⌋₊ =
      P*d*c.num.toNat/(c.den*m*d^2) := by
  have hn : ((c.num.toNat:ℕ):ℚ) = (c.num:ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hc)
  have hc' : c = ((c.num.toNat:ℕ):ℚ)/c.den := by rw [hn, Rat.num_div_den]
  conv_lhs => rw [hc']
  have he : (P:ℚ)*((d:ℚ)*(((c.num.toNat:ℕ):ℚ)/c.den)/((m:ℚ)*(d:ℚ)^2)) =
      ((P*d*c.num.toNat:ℕ):ℚ)/((c.den*m*d^2:ℕ):ℚ) := by
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he, Nat.floor_div_natCast, Nat.floor_natCast]

@[simp] theorem atom_bits {q : ℕ} (g : Instance q) (t : ℚ)
    (ht : t ∈ Set.Icc (-1:ℚ) 1) (K : ℕ) (y : Fin g.vertices)
    (e f : Fin g.constraints.length) (x z : Cube (Fin q)) :
    atom t ht K (bits g) y e f x z =
      ⌊(Game.gridSize (Fin g.vertices) (Fin g.constraints.length) q K:ℚ)*
        ((ofInstance g).sampleLaw t ht).weight (y,e,f,x,z)⌋₊ := by
  rw [InstanceAdapter.sampleLaw_weight]
  simp only [atom, row_target, Fin.val_inj, gridSize_bits, degree_bits, edges_bits]
  split_ifs
  · exact (rational_floor _ ((jointLaw t ht q).nonneg _) _ _ _).symm
  · simp

/-- Byte-oriented integer aggregation is exactly the rational rounded law.
This identity is independent of computational complexity assumptions. -/
theorem weights_bits {q : ℕ} (g : Instance q) (t : ℚ)
    (ht : t ∈ Set.Icc (-1:ℚ) 1) (K : ℕ)
    (anchor : Fin (g.vertices*2^q)) (u v : Fin (g.vertices*2^q)) :
    (ofInstance g).gridWeights t ht (vertexEquiv g.vertices q) anchor K u v =
      (weights q t ht K (bits g) u.val v.val : ℚ) / gridSize q K (bits g) := by
  rw [Game.gridWeights, roundedWeights_integer, gridSize_bits]
  by_cases huv : u=v
  · subst v; simp [weights]
  · have hval : u.val ≠ v.val := fun h => huv (Fin.ext h)
    simp only [huv, ↓reduceIte, weights, hval, vertices_bits, edges_bits]
    congr 2
    rw [Fintype.sum_prod_type]
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro y hy
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro e he
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro f hf
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro z hz
    simp only [query_bits, atom_bits, Game.queries, ofInstance, Prod.mk.injEq, ← Fin.val_inj]

end OptimalMaxCut.RawGrid

end

end OAI
-- source: Machines/FramedLen.lean

namespace OAI

noncomputable section
namespace OptimalMaxCut.CounterMachine
open scoped BigOperators
namespace Expr

def framedLen (n : Expr) : Expr := .add (.mul (.const 2) (size n)) (.const 1)
def framedBit (n i : Expr) : Expr := cond (lt i (.mul (.const 2) (size n)))
  (cond (equal (remainder i (.const 2)) (.const 0)) (.const 1)
    (digit n (quotient i (.const 2)))) (.const 0)

@[simp] theorem framedLen_eval (n : Expr) (input : List Bool) (args : ℕ → ℕ) :
    (framedLen n).eval input args = 2*(n.eval input args).size+1 := by
  simp [framedLen, eval]

 theorem framedBit_eval (n i : Expr) (input : List Bool) (args : ℕ → ℕ) :
    (framedBit n i).eval input args =
      if i.eval input args < 2*(n.eval input args).size then
        if i.eval input args % 2 = 0 then 1 else n.eval input args / 2^(i.eval input args/2) % 2
      else 0 := by
  simp only [framedBit, cond_eval, lt_eval, eval, equal_eval, remainder_eval, size_eval]
  by_cases hi : i.eval input args < 2*(n.eval input args).size
  · simp only [hi, ↓reduceIte]
    by_cases h2 : i.eval input args % 2 = 0
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      have hsmall : (quotient i (.const 2)).eval input args < (n.eval input args).size := by
        simp only [quotient_eval, eval]; omega
      simpa [quotient_eval, eval] using digit_eval n (quotient i (.const 2)) input args hsmall
  · simp [hi]
end Expr

def frame : List Bool → List Bool
  | [] => [false]
  | b::s => true::b::frame s

@[simp] theorem frame_length (s : List Bool) : (frame s).length = 2*s.length+1 := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [frame, ih]; omega

 theorem frame_get (s : List Bool) (i : ℕ) :
    ((frame s)[i]?).getD false =
      if i<2*s.length then if i%2=0 then true else (s[i/2]?).getD false else false := by
  induction s generalizing i with
  | nil => simp [frame]
  | cons b s ih =>
    rcases i with _|_ | i
    · simp [frame]
    · simp [frame]; omega
    · simp only [frame, List.getElem?_cons_succ, ih, List.length_cons]
      have hdiv : (i+1+1)/2 = i/2+1 := by omega
      have hmod : (i+1+1)%2 = i%2 := by omega
      have hlt : i+1+1 < 2*(s.length+1) ↔ i<2*s.length := by omega
      simp only [hdiv,hmod,hlt,List.getElem?_cons_succ]

 theorem frame_bits_get (n i : ℕ) :
    ((frame n.bits)[i]?).getD false =
      decide ((if i<2*n.size then if i%2=0 then 1 else n/2^(i/2)%2 else 0 : ℕ) ≠ 0) := by
  rw [frame_get, Nat.size_eq_bits_len]
  by_cases hi : i<2*n.size <;> by_cases h2 : i%2=0 <;> simp only [hi,h2,↓reduceIte]
  · rfl
  · change n.bits.getI (i/2) = _
    rw [← Nat.testBit_eq_inth, Nat.testBit_eq_decide_div_mod_eq]
    simp only [Nat.mod_two_ne_zero]
  · rfl
  · rfl

end OptimalMaxCut.CounterMachine

end

end OAI
-- source: Arithmetic/Prime.lean

namespace OAI

noncomputable section
namespace OptimalMaxCut.CounterMachine.Expr.Represented
open scoped BigOperators
open Finset
open scoped Classical
variable {f g : List Bool → (ℕ → ℕ) → ℕ}
theorem prime (hf : Represented f) : Represented (fun s a => if (f s a).Prime then 1 else 0) := by
  obtain ⟨e,he⟩ := hf; exact ⟨Expr.prime e, by intros; simp [he]⟩
theorem framedLen (hf : Represented f) : Represented (fun s a => 2*(f s a).size+1) := by
  obtain ⟨e,he⟩ := hf; exact ⟨Expr.framedLen e, by intros; simp [he]⟩
theorem framedBit (hf : Represented f) (hg : Represented g) :
    Represented (fun s a => if g s a < 2*(f s a).size then
      if g s a % 2=0 then 1 else f s a / 2^(g s a/2)%2 else 0) := by
  obtain ⟨e,he⟩ := hf; obtain ⟨d,hd⟩ := hg
  exact ⟨Expr.framedBit e d, by intros; simp [Expr.framedBit_eval,he,hd]⟩
theorem iteLt {h j : List Bool → (ℕ → ℕ) → ℕ}
    (hf : Represented f) (hg : Represented g) (hh : Represented h) (hj : Represented j) :
    Represented (fun s a => if f s a<g s a then h s a else j s a) := by
  exact (cond (lt hf hg) hh hj).congr (by intros; split_ifs <;> simp_all)
theorem searchPrime (hf : Represented f) : Represented (fun s a => Unweighted.searchPrime (f s a)) := by
  obtain ⟨e,he⟩ := hf
  let b : Expr := .add (.mul (.const 2) (.add e (.const 1))) (.const 1)
  let p : Expr := .mul (Expr.lt (.add (e.rename Nat.succ) (.const 1)) (.arg 0)) (Expr.prime (.arg 0))
  refine ⟨least b p, ?_⟩
  intro s a
  let m := f s a
  have hs : ((List.range (2*(m+1)+1)).find? (fun q => decide (m+1<q ∧ q.Prime))).isSome := by
    obtain ⟨q,hq,hm,hb⟩ := Nat.exists_prime_lt_and_le_two_mul (m+1) (by omega)
    exact List.find?_isSome.mpr ⟨q,List.mem_range.mpr (by omega),by simp [hm,hq]⟩
  cases hh : ((List.range (2*(m+1)+1)).find? (fun q => decide (m+1<q ∧ q.Prime))) with
  | none => rw [hh] at hs; contradiction
  | some k =>
    have hp := List.find?_eq_some_iff_getElem.mp hh
    obtain ⟨i,hi,hik,hmin⟩ := hp.2
    have hik' : i=k := by simpa using hik
    subst i
    have hk : k<2*(m+1)+1 := by simpa using hi
    have hp' : m+1<k ∧ k.Prime := by simpa using hp.1
    change (least b p).eval s a = Unweighted.searchPrime m
    rw [Unweighted.searchPrime, hh]
    apply least_eq
    · simpa [b,eval,he,m] using hk
    · simp [p,eval,lt_eval,prime_eval,rename_eval,bind,he,hp',m]
    · intro j hj
      have hmin' : ¬ (m+1<j ∧ j.Prime) := by
        intro hbad
        have hh' := hmin j hj
        simp [hbad] at hh'
      simp only [p,eval,lt_eval,prime_eval,rename_eval,bind,he]
      by_cases hl : m+1<j <;> by_cases hp : j.Prime <;> simp_all [m]

end OptimalMaxCut.CounterMachine.Expr.Represented

end

end OAI
-- source: Estimates/Param.lean

namespace OAI

noncomputable section
namespace OptimalMaxCut.RawGrid
open scoped BigOperators
open Finset CounterMachine.Expr
open scoped Classical

def param (q K : ℕ) (s : List Bool) : ℕ := Unweighted.searchPrime (K*(vertices s*2^q+1)^2)
def size (q K : ℕ) (s : List Bool) : ℕ := vertices s*2^q*(param q K s)^6
def scale (q K : ℕ) (s : List Bool) : ℕ := (param q K s)^12
def coordinate (p i k : ℕ) : ℕ := (i % p^6)/p^k % p
def pairing (p i j : ℕ) : ℕ := (∑ k : Fin 6, coordinate p i k.val * coordinate p j k.val)%p
noncomputable def adjacency (q : ℕ) (t : ℚ) (ht : t ∈ Set.Icc (-1:ℚ) 1) (K L : ℕ)
    (s : List Bool) (i j : ℕ) : ℕ :=
  let p := param q L s
  if i/p^6=j/p^6 then 0 else
    ∑ r ∈ range (p*weights q t ht K s (i/p^6) (j/p^6)/gridSize q K s),
      if r%p=pairing p i j then 1 else 0

def frameValue (n i : ℕ) : ℕ :=
  if i<2*n.size then if i%2=0 then 1 else n/2^(i/2)%2 else 0
def length (q L : ℕ) (s : List Bool) : ℕ :=
  (2*(size q L s).size+1)+(2*(scale q L s).size+1)+(size q L s)^2
noncomputable def entry (q : ℕ) (t : ℚ) (ht : t ∈ Set.Icc (-1:ℚ) 1) (K L : ℕ)
    (s : List Bool) (i : ℕ) : ℕ :=
  let n := size q L s
  let d := 2*n.size+1
  let e := 2*(scale q L s).size+1
  if i<d then frameValue n i else if i<d+e then frameValue (scale q L s) (i-d) else
    adjacency q t ht K L s ((i-d-e)/n) ((i-d-e)%n)

namespace Rep
open CounterMachine.Expr.Represented
variable {f g h : List Bool → (ℕ → ℕ) → ℕ}
theorem param (q K : ℕ) : Represented (fun s _ => RawGrid.param q K s) :=
  searchPrime ((Represented.const K).mul (((vertices.mul (Represented.const (2^q))).add (Represented.const 1)).pow 2))
theorem size (q K : ℕ) : Represented (fun s _ => RawGrid.size q K s) :=
  (vertices.mul (Represented.const (2^q))).mul ((param q K).pow 6)
theorem scale (q K : ℕ) : Represented (fun s _ => RawGrid.scale q K s) := (param q K).pow 12
theorem coordinate (k : ℕ) (hp : Represented f) (hi : Represented g) :
    Represented (fun s a => RawGrid.coordinate (f s a) (g s a) k) :=
  ((hi.mod (hp.pow 6)).div (hp.pow k)).mod hp
theorem pairing (hp : Represented f) (hi : Represented g) (hj : Represented h) :
    Represented (fun s a => RawGrid.pairing (f s a) (g s a) (h s a)) :=
  (Represented.finiteSum (fun k : Fin 6 => (coordinate k.val hp hi).mul (coordinate k.val hp hj))).mod hp
theorem adjacency (q : ℕ) (t : ℚ) (ht : t ∈ Set.Icc (-1:ℚ) 1) (K L : ℕ)
    (hi : Represented f) (hj : Represented g) :
    Represented (fun s a => RawGrid.adjacency q t ht K L s (f s a) (g s a)) := by
  let hp := param q L
  let hu := hi.div (hp.pow 6)
  let hv := hj.div (hp.pow 6)
  apply iteEq hu hv (Represented.const 0)
  apply bounded ((hp.mul (weights q t ht K hu hv)).div (gridSize q K))
  exact eq ((Represented.arg 0).mod hp) (pairing hp (hi.rename Nat.succ) (hj.rename Nat.succ))
theorem frameValue (hn : Represented f) (hi : Represented g) :
    Represented (fun s a => RawGrid.frameValue (f s a) (g s a)) := framedBit hn hi
theorem length (q L : ℕ) : Represented (fun s _ => RawGrid.length q L s) :=
  ((framedLen (size q L)).add (framedLen (scale q L))).add ((size q L).pow 2)
theorem entry (q : ℕ) (t : ℚ) (ht : t ∈ Set.Icc (-1:ℚ) 1) (K L : ℕ)
    (hi : Represented f) : Represented (fun s a => RawGrid.entry q t ht K L s (f s a)) := by
  let hn := size q L
  let hd := framedLen hn
  let he := framedLen (scale q L)
  apply iteLt hi hd (frameValue hn hi)
  apply iteLt hi (hd.add he) (frameValue (scale q L) (hi.sub hd))
  exact adjacency q t ht K L (((hi.sub hd).sub he).div hn) (((hi.sub hd).sub he).mod hn)
end Rep
end OptimalMaxCut.RawGrid

end

end OAI
-- source: Estimates/VecEquivSymmVal.lean

namespace OAI

noncomputable section
namespace OptimalMaxCut.Unweighted
open scoped BigOperators
open Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
 theorem vecEquiv_symm_val (x : Fin (p^6)) (k : Fin 6) :
    ((vecEquiv (p := p)).symm x k).val = x.val / p^k.val % p := by
  change ((ZMod.finEquiv p) ((finFunctionFinEquiv (m := p) (n := 6)).symm x k)).val = _
  cases p with
  | zero => exact False.elim (Nat.not_prime_zero Fact.out)
  | succ p => rfl
 theorem vertexEquiv_symm_first {N : ℕ} (i : Fin (N*p^6)) :
    ((vertexEquiv N).symm i).1.val = i.val / p^6 := rfl
 theorem vertexEquiv_symm_second {N : ℕ} (i : Fin (N*p^6)) (k : Fin 6) :
    (((vertexEquiv N).symm i).2 k).val = RawGrid.coordinate p i.val k.val := by
  exact vecEquiv_symm_val _ _
 theorem dot_val (x y : Vec p) : (dot x y).val = (∑ k : Fin 6, (x k).val*(y k).val)%p := by
  have he : dot x y = ((∑ k : Fin 6, (x k).val*(y k).val : ℕ) : ZMod p) := by
    simp only [Nat.cast_sum,Nat.cast_mul,ZMod.natCast_zmod_val,dot]
  rw [he, ZMod.val_natCast]
 theorem residue_membership (a : ZMod p) (w : ℚ) :
    a ∈ residueSet w ↔ ∃ r < ⌊(p:ℚ)*w⌋₊, r%p=a.val := by
  simp only [residueSet,mem_image,mem_range]
  constructor
  · rintro ⟨r,hr,he⟩
    exact ⟨r,hr,by simpa only [ZMod.val_natCast] using congrArg ZMod.val he⟩
  · rintro ⟨r,hr,he⟩
    exact ⟨r,hr,ZMod.val_injective p (by simpa only [ZMod.val_natCast] using he)⟩
end OptimalMaxCut.Unweighted

end

end OAI
-- source: Encoding/AdjacencyBits.lean

namespace OAI

noncomputable section
namespace OptimalMaxCut.RawGrid
open scoped BigOperators
open Finset MaxCutGames.Foundations.Target
open LongCode LongCode.InstanceAdapter CounterMachine.Expr
open scoped Classical

 theorem adjacency_bits {q : ℕ} (g : Instance q) (t : ℚ)
    (ht : t ∈ Set.Icc (-1:ℚ) 1) (K L : ℕ)
    (anchor : Fin (g.vertices*2^q))
    (i j : Fin ((g.vertices*2^q)*(Unweighted.searchPrime (L*(g.vertices*2^q+1)^2))^6)) :
    let w := (ofInstance g).gridWeights t ht (vertexEquiv g.vertices q) anchor K
    let out := Unweighted.deterministicOutput L w (aggregate_symm _)
    out.graph.adj i j = decide (adjacency q t ht K L (bits g) i.val j.val ≠ 0) := by
  dsimp only
  let p := Unweighted.searchPrime (L*(g.vertices*2^q+1)^2)
  let : Fact p.Prime := ⟨(Unweighted.searchPrime_spec _).1⟩
  have hparam : param q L (bits g) = p := by simp [param,p]
  change decide (_ ∧ _ ∈ _) = _
  apply Bool.decide_congr
  rw [Unweighted.residue_membership]
  rw [weights_bits]
  have hf : ⌊(p:ℚ)*((weights q t ht K (bits g) (i.val/p^6) (j.val/p^6):ℕ):ℚ)/
      (gridSize q K (bits g):ℚ)⌋₊ = p*weights q t ht K (bits g) (i.val/p^6) (j.val/p^6)/gridSize q K (bits g) := by
    rw [← Nat.cast_mul,Nat.floor_div_natCast,Nat.floor_natCast]
  have hd : (Unweighted.dot ((Unweighted.vertexEquiv (g.vertices*2^q)).symm i).2
      ((Unweighted.vertexEquiv (g.vertices*2^q)).symm j).2).val = pairing p i.val j.val := by
    rw [Unweighted.dot_val]
    simp only [Unweighted.vertexEquiv_symm_second,pairing]
    rfl
  simp only [mul_div_assoc, Unweighted.vertexEquiv_symm_first] at *
  rw [hf,hd]
  have hne : ((Unweighted.vertexEquiv (g.vertices*2^q)).symm i).1 ≠
      ((Unweighted.vertexEquiv (g.vertices*2^q)).symm j).1 ↔ i.val/p^6 ≠ j.val/p^6 := by
    rw [ne_eq, Fin.ext_iff]
    rfl
  rw [hne]
  unfold adjacency
  rw [hparam]
  change (_ ∧ _) ↔ ((if i.val/p^6=j.val/p^6 then 0 else _) ≠ 0)
  by_cases hij : i.val/p^6=j.val/p^6
  · simp [hij]
  · simp only [ne_eq,hij,not_false_eq_true,true_and,ite_false]
    simp only [sum_eq_zero_iff,mem_range,ite_eq_right_iff,one_ne_zero,imp_false,not_forall,not_not]
    constructor
    · rintro ⟨r,hr,he⟩; exact ⟨r,hr,he⟩
    · rintro ⟨r,hr,he⟩; exact ⟨r,hr,he⟩
end OptimalMaxCut.RawGrid

end

end OAI
-- source: Estimates/Anchor.lean

namespace OAI

noncomputable section
namespace OptimalMaxCut
open scoped BigOperators
open LongCode.InstanceAdapter CounterMachine
open scoped Classical

@[simp] theorem nameBits_length_exact (n : ℕ) :
    (MaxCutGames.BinaryEncoding.nameBits n).length = 2*n.size+1 := by
  exact MaxCutGames.BinaryEncoding.nameBits_length n

theorem nameBits_getD (n i : ℕ) :
    ((MaxCutGames.BinaryEncoding.nameBits n)[i]?).getD false =
      decide (RawGrid.frameValue n i ≠ 0) := by
  have he (s : List Bool) : MaxCutGames.BinaryEncoding.frame s = CounterMachine.frame s := by
    induction s with
    | nil => rfl
    | cons b s ih => simp only [MaxCutGames.BinaryEncoding.frame,CounterMachine.frame,ih]
  unfold MaxCutGames.BinaryEncoding.nameBits
  rw [he]
  exact CounterMachine.frame_bits_get n i

@[simp] theorem Graph.table_length (G : Graph) :
    ((List.finRange G.vertices).flatMap (fun u =>
      (List.finRange G.vertices).map (fun v => G.adj u v))).length = G.vertices^2 := by
  simp [List.length_flatMap, pow_two]

theorem Graph.table_getD (G : Graph) (i j : ℕ) (hi : i<G.vertices) (hj : j<G.vertices) :
    (((List.finRange G.vertices).flatMap (fun u =>
      (List.finRange G.vertices).map (fun v => G.adj u v)))[i*G.vertices+j]?).getD false =
      G.adj ⟨i,hi⟩ ⟨j,hj⟩ := by
  have h := flatMap_getD (List.finRange G.vertices)
    (fun u => (List.finRange G.vertices).map (fun v => G.adj u v)) false G.vertices
    (by intros; simp) ⟨i,by simpa using hi⟩ j hj
  simpa [Fin.getElem_fin, List.getElem?_eq_getElem, hj] using h

@[simp] theorem ScaledGraph.bits_length_exact (G : ScaledGraph) :
    G.bits.length = (2*G.graph.vertices.size+1)+(2*G.scale.size+1)+G.graph.vertices^2 := by
  simp only [ScaledGraph.bits,List.length_append,nameBits_length_exact,Graph.table_length]

namespace LongCode.InstanceAdapter
open MaxCutGames.Foundations.Target

-- anchor, gridGraph: provided by Layer imports (identical definitions)
end LongCode.InstanceAdapter

namespace RawGrid
open LongCode.InstanceAdapter MaxCutGames.Foundations.Target
@[simp] theorem size_bits {q : ℕ} (g : Instance q) (L : ℕ) :
    size q L (bits g) = g.vertices*2^q*(Unweighted.searchPrime (L*(g.vertices*2^q+1)^2))^6 := by
  simp [size,param]

 theorem graph_size {q : ℕ} (g : Instance q) (t : ℚ) (ht : t ∈ Set.Icc (-1:ℚ) 1) (K : ℕ) :
    (gridGraph g t ht K).graph.vertices = size q (K+1) (bits g) := by
  simp [gridGraph,LongCode.Game.gridOutput,Unweighted.deterministicOutput,
    Unweighted.blowupOutput,Unweighted.blowupGraph]

 theorem graph_scale {q : ℕ} (g : Instance q) (t : ℚ) (ht : t ∈ Set.Icc (-1:ℚ) 1) (K : ℕ) :
    (gridGraph g t ht K).scale = scale q (K+1) (bits g) := by
  simp [gridGraph,LongCode.Game.gridOutput,Unweighted.deterministicOutput,
    Unweighted.blowupOutput,scale,param]

 theorem bits_length {q : ℕ} (g : Instance q) (t : ℚ) (ht : t ∈ Set.Icc (-1:ℚ) 1) (K : ℕ) :
    (gridGraph g t ht K).bits.length = length q (K+1) (bits g) := by
  rw [ScaledGraph.bits_length_exact, graph_size, graph_scale]; rfl

 theorem graph_adj {q : ℕ} (g : Instance q) (t : ℚ) (ht : t ∈ Set.Icc (-1:ℚ) 1) (K : ℕ)
    (i j : Fin (gridGraph g t ht K).graph.vertices) :
    (gridGraph g t ht K).graph.adj i j =
      decide (adjacency q t ht K (K+1) (bits g) i.val j.val ≠ 0) :=
  adjacency_bits g t ht K (K+1) (anchor g) i j

 theorem bits_getD {q : ℕ} (g : Instance q) (t : ℚ) (ht : t ∈ Set.Icc (-1:ℚ) 1) (K : ℕ)
    (i : ℕ) (hi : i<length q (K+1) (bits g)) :
    (((gridGraph g t ht K).bits)[i]?).getD false =
      decide (entry q t ht K (K+1) (bits g) i ≠ 0) := by
  let G := gridGraph g t ht K
  let d := 2*(size q (K+1) (bits g)).size+1
  let e := 2*(scale q (K+1) (bits g)).size+1
  have hd : (MaxCutGames.BinaryEncoding.nameBits G.graph.vertices).length = d := by
    rw [nameBits_length_exact,graph_size]
  have he : (MaxCutGames.BinaryEncoding.nameBits G.scale).length = e := by
    rw [nameBits_length_exact,graph_scale]
  simp only [ScaledGraph.bits, List.append_assoc]
  unfold entry
  by_cases hid : i<d
  · rw [List.getElem?_append_left (by rwa [hd]), nameBits_getD, graph_size]
    simp only [show i<2*(size q (K+1) (bits g)).size+1 from hid,↓reduceIte]
  · rw [List.getElem?_append_right (by rw [hd]; omega),hd]
    by_cases hie : i<d+e
    · rw [List.getElem?_append_left (by rw [he]; omega),nameBits_getD,graph_scale]
      simp only [show ¬i<2*(size q (K+1) (bits g)).size+1 from hid,↓reduceIte,
        show i<(2*(size q (K+1) (bits g)).size+1)+(2*(scale q (K+1) (bits g)).size+1) from hie,↓reduceIte]
      rfl
    · rw [List.getElem?_append_right (by rw [he]; omega),he]
      simp only [show ¬i<2*(size q (K+1) (bits g)).size+1 from hid,↓reduceIte,
        show ¬i<(2*(size q (K+1) (bits g)).size+1)+(2*(scale q (K+1) (bits g)).size+1) from hie,↓reduceIte]
      have hlen : i-d-e < G.graph.vertices^2 := by
        rw [graph_size]; dsimp [length,d,e] at *; omega
      have hn : 0<G.graph.vertices := by nlinarith
      have hij : i-d-e < G.graph.vertices*G.graph.vertices := by simpa only [pow_two] using hlen
      have hrow := (Nat.div_lt_iff_lt_mul hn).mpr hij
      have hcol := Nat.mod_lt (i-d-e) hn
      have h := G.graph.table_getD ((i-d-e)/G.graph.vertices) ((i-d-e)%G.graph.vertices) hrow hcol
      rw [Nat.mul_comm ((i-d-e)/G.graph.vertices) _, Nat.div_add_mod] at h
      rw [h,graph_adj]
      simp only [G,graph_size,d,e]
end RawGrid
end OptimalMaxCut

end

end OAI
-- source: Arithmetic/GridComputer.lean

namespace OAI

noncomputable section
namespace OptimalMaxCut.LongCode.InstanceAdapter
open scoped BigOperators
open MaxCutGames.Foundations.Target CounterMachine Turing
open scoped Classical

theorem exists_gridComputer (q : ℕ) (t : ℚ) (ht : t ∈ Set.Icc (-1:ℚ) 1) (K : ℕ) :
    ∃ pc : TM2ComputableInPolyTime (bits : Instance q → List Bool) ScaledGraph.bits
      (fun g => gridGraph g t ht K), ∀ k, Finite (pc.tm.Γ k) := by
  obtain ⟨len,hlen⟩ := RawGrid.Rep.length q (K+1)
  obtain ⟨bit,hbit⟩ := RawGrid.Rep.entry q t ht K (K+1) (Expr.Represented.arg 0)
  have htable (g : Instance q) : table len bit (bits g) = (gridGraph g t ht K).bits := by
    apply List.ext_getElem
    · simp only [table,List.length_ofFn,hlen,RawGrid.bits_length]
    · intro i hi hj
      have hi' : i<RawGrid.length q (K+1) (bits g) := by
        simpa only [RawGrid.bits_length] using hj
      have hh := RawGrid.bits_getD g t ht K i hi'
      rw [List.getElem?_eq_getElem hj] at hh
      simp only [Option.getD_some] at hh
      simp only [table,List.getElem_ofFn,hbit]
      exact hh.symm
  let first := tableComputer len bit
  let pc : TM2ComputableInPolyTime (bits : Instance q → List Bool) ScaledGraph.bits
      (fun g => gridGraph g t ht K) := {
    tm := first.tm
    inputAlphabet := first.inputAlphabet
    outputAlphabet := first.outputAlphabet
    time := first.time
    outputsFun := fun g => by
      have hh := first.outputsFun (bits g)
      change TM2OutputsInTime first.tm ((bits g).map first.inputAlphabet.symm)
        (some ((table len bit (bits g)).map first.outputAlphabet.symm)) _ at hh
      rw [htable] at hh
      exact hh }
  exact ⟨pc, tableComputer_finiteAlphabet len bit⟩

end OptimalMaxCut.LongCode.InstanceAdapter

end

end OAI

end

-- Printer.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6
   (lean/OAI/Computability/MaxCut/Arithmetic/GridComputer.lean:13-42). See LICENSE.openai. -/
namespace OAI.OptimalMaxCut.LongCode.InstanceAdapter

theorem rawPrinter : RawPrinter := by
  intro q t ht K
  exact exists_gridComputer q t ht K

end OAI.OptimalMaxCut.LongCode.InstanceAdapter

namespace OAI.OptimalMaxCut
open LongCode.InstanceAdapter in
theorem mainOfGapUG (a : GridGap) (b : SourceUG) : MainStatement := mainOfSource a b rawPrinter
end OAI.OptimalMaxCut


end


-- Numeric.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/
namespace OAI.OptimalMaxCut
noncomputable def gwRatio (ρ : ℝ) : ℝ :=
  2 * Real.arccos ρ / (Real.pi * (1 - ρ))

noncomputable def borellCurve (t : ℝ) : ℝ := 2 / Real.pi * Real.arcsin t

lemma borellCurve_le (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) : borellCurve t ≤ t := by
  have h := Real.mul_le_sin (Real.arcsin_nonneg.mpr ht) (Real.arcsin_le_pi_div_two t)
  rwa [Real.sin_arcsin (by linarith) ht1] at h

lemma gwRatio_nonneg {ρ : ℝ} (hρ : ρ < 1) : 0 ≤ gwRatio ρ := by
  unfold gwRatio
  exact div_nonneg (mul_nonneg (by norm_num) (Real.arccos_nonneg _))
    (mul_nonneg Real.pi_pos.le (sub_pos.mpr hρ).le)

lemma gwRatio_neg_identity (t : ℝ) :
    gwRatio (-t) = (1 + borellCurve t) / (1 + t) := by
  unfold gwRatio borellCurve
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_neg]
  field_simp
  ring

lemma gwRatio_ge_one_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    1 ≤ gwRatio ρ := by
  have hb := borellCurve_le ρ hρ hρ1.le
  unfold borellCurve at hb
  have hb' : 2 * Real.arcsin ρ ≤ Real.pi * ρ := by
    have hmul := (mul_le_mul_of_nonneg_right hb Real.pi_pos.le)
    field_simp at hmul
    nlinarith
  unfold gwRatio
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  apply (le_div_iff₀ (mul_pos Real.pi_pos (sub_pos.mpr hρ1))).mpr
  nlinarith

@[simp] lemma gwRatio_neg_one : gwRatio (-1) = 1 := by
  simp [gwRatio, Real.arccos_neg_one]
  field_simp
  ring

@[simp] lemma gwRatio_zero : gwRatio 0 = 1 := by
  simp only [gwRatio, Real.arccos_zero, sub_zero, mul_one]
  field_simp

lemma borellCurve_half : borellCurve (1 / 2) = 1 / 3 := by
  have ha : Real.arcsin (1 / 2) = Real.pi / 6 :=
    Real.arcsin_eq_of_sin_eq Real.sin_pi_div_six ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩
  unfold borellCurve
  rw [ha]
  field_simp
  ring

lemma gwRatio_neg_half : gwRatio (-(1 / 2)) = 8 / 9 := by
  rw [gwRatio_neg_identity, borellCurve_half]
  norm_num

theorem alphaGW_attained :
    ∃ ρ : ℝ, -1 < ρ ∧ ρ < 0 ∧ alphaGW = gwRatio ρ ∧
      ∀ x : ℝ, -1 ≤ x → x < 1 → gwRatio ρ ≤ gwRatio x := by
  have hc : ContinuousOn gwRatio (Set.Icc (-1 : ℝ) 0) := by
    unfold gwRatio
    apply (continuous_const.mul Real.continuous_arccos).continuousOn.div
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
    intro x hx
    apply ne_of_gt
    change 0 < Real.pi * (1 - x)
    exact mul_pos Real.pi_pos (by linarith [hx.2])
  obtain ⟨ρ, hρ, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num)) hc
  have hless : gwRatio ρ < 1 := by
    have hx := hmin (show (-(1 / 2) : ℝ) ∈ Set.Icc (-1 : ℝ) 0 by constructor <;> norm_num)
    change gwRatio ρ ≤ gwRatio (-(1 / 2)) at hx
    rw [gwRatio_neg_half] at hx
    linarith
  have hleft : -1 < ρ := lt_of_le_of_ne hρ.1 (by
    intro heq
    have : ρ = -1 := heq.symm
    subst ρ
    simp at hless)
  have hright : ρ < 0 := lt_of_le_of_ne hρ.2 (by
    intro heq
    subst ρ
    simp at hless)
  have hglobal : ∀ x : ℝ, -1 ≤ x → x < 1 → gwRatio ρ ≤ gwRatio x := by
    intro x hx hx1
    by_cases hx0 : x ≤ 0
    · exact hmin ⟨hx, hx0⟩
    · exact hless.le.trans (gwRatio_ge_one_of_nonneg (by linarith) hx1)
  have hne : ((fun x : ℝ => gwRatio x) '' Set.Ico (-1 : ℝ) 1).Nonempty :=
    ⟨gwRatio 0, 0, by norm_num, rfl⟩
  have hbd : BddBelow ((fun x : ℝ => gwRatio x) '' Set.Ico (-1 : ℝ) 1) := by
    refine ⟨0, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    exact gwRatio_nonneg hx.2
  refine ⟨ρ, hleft, hright, le_antisymm ?_ ?_, hglobal⟩
  · exact csInf_le hbd ⟨ρ, ⟨hleft.le, by linarith⟩, rfl⟩
  · apply le_csInf hne
    rintro z ⟨x, hx, rfl⟩
    exact hglobal x hx.1 hx.2

/-- Positivity of the exact attained GW constant. -/
theorem alphaGW_pos : 0 < alphaGW := by
  obtain ⟨ρ, hρ, hρ0, heq, _⟩ := alphaGW_attained
  rw [heq]
  unfold gwRatio
  exact div_pos (mul_pos (by norm_num) (Real.arccos_pos.mpr (by linarith)))
    (mul_pos Real.pi_pos (by linarith))

theorem exists_rational_test_correlation (α : ℝ) (hα : alphaGW < α) :
    ∃ t : ℚ, 0 < t ∧ t < 1 ∧
      (1 + borellCurve t) / 2 < α * ((1 + (t : ℝ)) / 2) := by
  obtain ⟨ρ, hρ, hρ0, heq, _⟩ := alphaGW_attained
  have hid := gwRatio_neg_identity (-ρ)
  simp only [neg_neg] at hid
  have hratio : (1 + borellCurve (-ρ)) / (1 + -ρ) < α := by
    rw [← hid, ← heq]
    exact hα
  have hgap : (1 + borellCurve (-ρ)) / 2 < α * ((1 + -ρ) / 2) := by
    have hm := (div_lt_iff₀ (show 0 < 1 + -ρ by linarith)).mp hratio
    linarith
  let S : Set ℝ := Set.Ioo 0 1 ∩
    {t | (1 + borellCurve t) / 2 < α * ((1 + t) / 2)}
  have hopen : IsOpen S := by
    apply isOpen_Ioo.inter
    apply isOpen_lt
    · unfold borellCurve
      fun_prop
    · fun_prop
  have hne : S.Nonempty := ⟨-ρ, ⟨by linarith, by linarith⟩, hgap⟩
  obtain ⟨t, ht⟩ := Rat.denseRange_cast.exists_mem_open hopen hne
  refine ⟨t, ?_, ?_, ht.2⟩
  · exact_mod_cast ht.1.1
  · exact_mod_cast ht.1.2

/-- Final numerical parameter selection in the proof of `thm:main`.
The eps below is used independently for the weighted gap and the unweighting
error. The YES threshold is rational exactly, and the NO threshold is chosen
strictly above the analytic upper bound and below alpha times the YES bound.
This is NOT a hardness theorem or an assumed reduction. -/
theorem exists_main_gap_parameters (α : ℝ) (hα : alphaGW < α) (hα1 : α ≤ 1) :
    ∃ t ε y n : ℚ, 0 < t ∧ t < 1 ∧ 0 < ε ∧
      (ε : ℝ) < ((t : ℝ) - borellCurve t) / 4 ∧
      y = (1 + t) / 2 - 2 * ε ∧ 0 < y ∧ 0 ≤ n ∧
      (1 + borellCurve t) / 2 + 2 * ε < (n : ℝ) ∧
      (n : ℝ) < α * (y : ℝ) := by
  obtain ⟨t, ht, ht1, hgap⟩ := exists_rational_test_correlation α hα
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have hαpos : 0 < α := lt_trans alphaGW_pos hα
  have hb : 0 ≤ borellCurve t := by
    unfold borellCurve
    exact mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr htR.le)
  have htb : borellCurve t < (t : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hα1 (show 0 ≤ (1 + (t : ℝ)) / 2 by positivity)
    linarith
  let d : ℝ := α * ((1 + (t : ℝ)) / 2) - (1 + borellCurve t) / 2
  have hd : 0 < d := sub_pos.mpr hgap
  obtain ⟨ε, hε0, hε⟩ := exists_rat_btwn
    (show (0 : ℝ) < min (((t : ℝ) - borellCurve t) / 4) (d / 4) by
      exact lt_min (by linarith) (by positivity))
  have hεr : 0 < ε := by exact_mod_cast hε0
  have hεb : (ε : ℝ) < ((t : ℝ) - borellCurve t) / 4 := lt_of_lt_of_le hε (min_le_left _ _)
  have hεd : (ε : ℝ) < d / 4 := lt_of_lt_of_le hε (min_le_right _ _)
  let y : ℚ := (1 + t) / 2 - 2 * ε
  have hy : (y : ℝ) = (1 + (t : ℝ)) / 2 - 2 * ε := by
    simp [y]
  have hstrict : (1 + borellCurve t) / 2 + 2 * ε < α * (y : ℝ) := by
    rw [hy]
    dsimp [d] at hεd
    nlinarith
  have hypos : 0 < y := by
    have : 0 < (y : ℝ) := by
      have hprod : 0 < α * (y : ℝ) := by linarith
      exact (mul_pos_iff.mp hprod).elim (fun h => h.2) (fun h => False.elim ((not_lt.mpr hαpos.le) h.1))
    exact_mod_cast this
  obtain ⟨n, hnlo, hnhi⟩ := exists_rat_btwn hstrict
  have hn : 0 ≤ n := by
    have : 0 ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  exact ⟨t, ε, y, n, ht, ht1, hεr, hεb, rfl, hypos, hn, hnlo, hnhi⟩

end OAI.OptimalMaxCut

end

-- GapStep.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/
namespace OAI.OptimalMaxCut
namespace Unweighted
open Finset
def weightedCut {N : ℕ} (w : Fin N → Fin N → ℝ) (σ : Fin N → Bool) : ℝ :=
  ∑ u, ∑ v, if u < v ∧ σ u ≠ σ v then w u v else 0

noncomputable def weightedMax {N : ℕ} (w : Fin N → Fin N → ℝ) : ℝ :=
  (univ.image (weightedCut w)).max' (univ_nonempty.image _)
end Unweighted
namespace LongCode.Game
open Unweighted
section
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E] {q N : ℕ}
noncomputable def edgeDistribution (G : Game X Y E q) (t : ℚ) (ht : t ∈ Set.Icc (-1 : ℚ) 1)
    (enum : X × Cube (Fin q) ≃ Fin N) : Law (Fin N × Fin N) :=
  (G.sampleLaw t ht).push (fun a => (enum (G.queries a).1, enum (G.queries a).2))

noncomputable def weights (G : Game X Y E q) (t : ℚ) (ht : t ∈ Set.Icc (-1 : ℚ) 1)
    (enum : X × Cube (Fin q) ≃ Fin N) : Fin N → Fin N → ℚ :=
  aggregate (G.edgeDistribution t ht enum)
end
def SoundNode : Prop := ∀ (t : ℚ) (ht : 0 < t) (ht1 : t < 1) (ξ : ℝ) (hξ : 0 < ξ) ,
    ∃ δ : ℝ, 0 < δ ∧ ∀ {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
      {q N : ℕ} (_hq : 0 < q) (G : Game X Y E q)
      (enum : X × Cube (Fin q) ≃ Fin N), G.Sound δ →
      weightedMax (fun u v => (G.weights t ⟨by linarith, ht1.le⟩ enum u v : ℝ)) ≤
        (1 + 2 / Real.pi * Real.arcsin t) / 2 + ξ
def CompleteNode : Prop := ∀ {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E] {q N : ℕ} (G : Game X Y E q) (t : ℚ) (ht : t ∈ Set.Icc (-1 : ℚ) 1)
    (enum : X × Cube (Fin q) ≃ Fin N) (lx : X → Fin q) (ly : Y → Fin q) ,
    (1 + (t : ℝ)) / 2 - 2 * (1 - G.satisfied lx ly) ≤
      weightedMax (fun u v => (G.weights t ht enum u v : ℝ))
def RoundNode : Prop := ∀ {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E] {q N : ℕ} (G : Game X Y E q) (t : ℚ) (ht : t ∈ Set.Icc (-1 : ℚ) 1)
    (enum : X × Cube (Fin q) ≃ Fin N) (anchor : Fin N) (K : ℕ) ,
    weightedMax (fun u v => (G.gridWeights t ht enum anchor K u v : ℝ)) ≤
      weightedMax (fun u v => (G.weights t ht enum u v : ℝ)) ∧
    weightedMax (fun u v => (G.weights t ht enum u v : ℝ)) -
      weightedMax (fun u v => (G.gridWeights t ht enum anchor K u v : ℝ)) ≤ 1/(K+1 : ℝ)
def OutputNode : Prop := ∀ {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E] {q N : ℕ} (G : Game X Y E q) (t : ℚ) (ht : t ∈ Set.Icc (-1 : ℚ) 1)
    (enum : X × Cube (Fin q) ≃ Fin N) (anchor : Fin N) (K : ℕ) ,
    |((G.gridOutput t ht enum anchor K).graph.maxCut : ℝ) / (G.gridOutput t ht enum anchor K).scale -
      weightedMax (fun u v => (G.gridWeights t ht enum anchor K u v : ℝ))| ≤ 2/(K+1 : ℝ)
theorem makeGap (snd : SoundNode) (cmp : CompleteNode) (rnd : RoundNode) (out : OutputNode) : GridGap := by
  intro α hα hα1
  obtain ⟨t, η, y, n, ht0, ht1, hη, hηb, hy, hypos, hn, hnlo, hgap⟩ :=
    exists_main_gap_parameters α hα hα1
  have hηr : 0 < (η:ℝ) := by exact_mod_cast hη
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht0
  have htR1 : (t:ℝ) < 1 := by exact_mod_cast ht1
  have hb : 0 ≤ borellCurve t := mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr htR.le)
  have hηsmall : (η:ℝ) < 1/4 := by linarith
  obtain ⟨δ,hδ,hsound⟩ := snd t ht0 ht1 (η:ℝ) hηr
  obtain ⟨K,hlarge⟩ := exists_nat_gt (3/(η:ℝ))
  have hK : (0:ℝ) < K+1 := by positivity
  have hsmall : 3/(K+1:ℝ) ≤ (η:ℝ) := by
    have hm := (div_lt_iff₀ hηr).mp hlarge
    apply (div_le_iff₀ hK).mpr; nlinarith
  have hsmaller : 2/(K+1:ℝ) ≤ (η:ℝ) := by
    exact (div_le_div_of_nonneg_right (by norm_num) hK.le).trans hsmall
  let ht : t ∈ Set.Icc (-1:ℚ) 1 := ⟨by linarith, ht1.le⟩
  refine ⟨t,η/4,y,n,min δ (1/4),K,ht,ht0,ht1,by positivity,?_,
    lt_min hδ (by norm_num),?_,hypos,hn,hgap,?_,?_⟩
  · push_cast; linarith
  · exact (min_le_right _ _).trans_lt (by norm_num)
  · intro X Y E _ _ _ q N G enum anchor hyes
    obtain ⟨lx,ly,hsat⟩ := hyes
    have hc := cmp G t ht enum lx ly
    have he := rnd G t ht enum anchor K
    have hg := abs_le.mp (out G t ht enum anchor K)
    have hadd : (3 : ℝ)/(K+1) = 1/(K+1) + 2/(K+1) := by ring
    have hyR : (y:ℝ) = (1+(t:ℝ))/2-2*(η:ℝ) := by exact_mod_cast hy
    push_cast at hsat; linarith
  · intro X Y E _ _ _ q N hq G enum anchor hs
    have hs' : G.Sound δ := fun lx ly => (hs lx ly).trans (min_le_left _ _)
    have h := hsound hq G enum hs'
    have he := rnd G t ht enum anchor K
    have hg := abs_le.mp (out G t ht enum anchor K)
    change (1+2/Real.pi*Real.arcsin (t:ℝ))/2+2*(η:ℝ) < (n:ℝ) at hnlo
    linarith
end LongCode.Game
end OAI.OptimalMaxCut

end

-- Round.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/
namespace OAI.OptimalMaxCut
open Finset
namespace Unweighted
theorem weightedCut_le_max {N : ℕ} (w : Fin N → Fin N → ℝ) (σ : Fin N → Bool) :
    weightedCut w σ ≤ weightedMax w := by
  exact (univ.image (weightedCut w)).le_max' _ (mem_image.mpr ⟨σ, mem_univ _, rfl⟩)

theorem weightedMax_attained {N : ℕ} (w : Fin N → Fin N → ℝ) :
    ∃ σ : Fin N → Bool, weightedCut w σ = weightedMax w := by
  have hm := (univ.image (weightedCut w)).max'_mem (univ_nonempty.image _)
  obtain ⟨σ, hσ, he⟩ := mem_image.mp hm
  exact ⟨σ, he⟩
end Unweighted
namespace LongCode
open Unweighted
namespace Law
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
 theorem push_average (p : Law I) (f : I → J) (g : J → ℝ) :
    (p.push f).avg g = p.avg (fun i => g (f i)) := by
  simp only [avg, push, Rat.cast_sum, apply_ite Rat.cast, Rat.cast_zero, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [ite_mul]

end Law
 theorem upper_triangle_symmetrize {N : ℕ} (a : Fin N → Fin N → ℝ) :
    (∑ u, ∑ v, if u < v then a u v + a v u else 0) =
      ∑ u, ∑ v, if u ≠ v then a u v else 0 := by
  have he (u v : Fin N) : (if u ≠ v then a u v else 0) =
      (if u < v then a u v else 0) + (if v < u then a u v else 0) := by
    rcases lt_trichotomy u v with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_ge h.le]
    · simp [h]
    · simp [h, ne_of_gt h, not_lt_of_ge h.le]
  have hs (u v : Fin N) : (if u < v then a u v + a v u else 0) =
      (if u < v then a u v else 0) + (if u < v then a v u else 0) := by
    split_ifs <;> ring
  conv_lhs => simp only [hs, sum_add_distrib]
  conv_rhs => simp only [he, sum_add_distrib]
  congr 1
  rw [sum_comm]

 theorem aggregate_cut {N : ℕ} (p : Law (Fin N × Fin N)) (σ : Fin N → Bool) :
    weightedCut (fun u v => (aggregate p u v : ℝ)) σ =
      p.avg (fun e => if σ e.1 ≠ σ e.2 then 1 else 0) := by
  have h (u v : Fin N) :
      (if u < v ∧ σ u ≠ σ v then (aggregate p u v : ℝ) else 0) =
      (if u < v then (if σ u ≠ σ v then (p.weight (u,v) : ℝ) else 0) +
        (if σ v ≠ σ u then (p.weight (v,u) : ℝ) else 0) else 0) := by
    by_cases hlt : u < v <;> by_cases hs : σ u = σ v <;>
      simp [aggregate, hlt, hs, eq_comm, ne_of_lt, Rat.cast_add]
  simp only [weightedCut, h, upper_triangle_symmetrize, Law.avg, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  by_cases huv : u = v <;> by_cases hs : σ u = σ v <;> simp [huv, hs]
namespace Law
variable {I : Type} [Fintype I]
 theorem gridWeight_error (P : ℕ) (hP : 0 < P) (a : ℚ) :
    a - gridWeight P a ≤ 1 / (P : ℚ) := by
  have hPr : (0 : ℚ) < P := by exact_mod_cast hP
  have h := Nat.lt_floor_add_one ((P : ℚ) * a)
  unfold gridWeight
  apply (le_div_iff₀ hPr).mpr
  rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hPr)]
  nlinarith
 theorem grid_average (p : Law I) (P : ℕ) (hP : 0 < P) (f : Option I → ℝ)
    (hzero : f none = 0) :
    (p.grid P hP).avg f = ∑ i, (gridWeight P (p.weight i) : ℝ) * f (some i) := by
  simp only [avg, Fintype.sum_option, grid, hzero, mul_zero, zero_add]

 theorem grid_average_bounds (p : Law I) (P : ℕ) (hP : 0 < P) (f : I → ℝ)
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) :
    let rounded := ∑ i, (gridWeight P (p.weight i) : ℝ) * f i
    rounded ≤ p.avg f ∧ p.avg f - rounded ≤ Fintype.card I / (P : ℝ) := by
  dsimp only
  have hw (i : I) : (gridWeight P (p.weight i) : ℝ) ≤ (p.weight i : ℝ) := by
    exact_mod_cast gridWeight_le P hP _ (p.nonneg i)
  have he (i : I) : (p.weight i : ℝ) - (gridWeight P (p.weight i) : ℝ) ≤ 1 / (P : ℝ) := by
    have hh : ((p.weight i - gridWeight P (p.weight i) : ℚ) : ℝ) ≤
        ((1 / (P : ℚ) : ℚ) : ℝ) := by exact_mod_cast gridWeight_error P hP (p.weight i)
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hh
  constructor
  · exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hw i) (hf0 i))
  · rw [avg, ← sum_sub_distrib]
    calc
      _ ≤ ∑ _ : I, 1 / (P : ℝ) := sum_le_sum (fun i _ => by
        have h := mul_le_of_le_one_right (sub_nonneg.mpr (hw i)) (hf1 i)
        nlinarith [he i])
      _ = _ := by simp [div_eq_mul_inv]

end Law
 theorem roundedWeights_cut_error {I : Type} [Fintype I] {N : ℕ}
    (p : Law I) (query : I → Fin N × Fin N) (v0 : Fin N)
    (P : ℕ) (hP : 0 < P) (σ : Fin N → Bool) :
    let w := aggregate (p.push query)
    let w' := roundedWeights p query v0 P hP
    weightedCut (fun u v => (w' u v : ℝ)) σ ≤ weightedCut (fun u v => (w u v : ℝ)) σ ∧
      weightedCut (fun u v => (w u v : ℝ)) σ -
        weightedCut (fun u v => (w' u v : ℝ)) σ ≤ Fintype.card I / (P : ℝ) := by
  dsimp only
  rw [aggregate_cut, Law.push_average, roundedWeights, aggregate_cut, Law.push_average,
    Law.grid_average _ _ _ _ (by simp)]
  exact Law.grid_average_bounds p P hP (fun i => if σ (query i).1 ≠ σ (query i).2 then 1 else 0)
    (fun i => by split_ifs <;> norm_num) (fun i => by split_ifs <;> norm_num)

 theorem roundedWeights_max_error {I : Type} [Fintype I] {N : ℕ}
    (p : Law I) (query : I → Fin N × Fin N) (v0 : Fin N)
    (P : ℕ) (hP : 0 < P) :
    let w := aggregate (p.push query)
    let w' := roundedWeights p query v0 P hP
    weightedMax (fun u v => (w' u v : ℝ)) ≤ weightedMax (fun u v => (w u v : ℝ)) ∧
      weightedMax (fun u v => (w u v : ℝ)) -
        weightedMax (fun u v => (w' u v : ℝ)) ≤ Fintype.card I / (P : ℝ) := by
  dsimp only
  obtain ⟨σ, hσ⟩ := weightedMax_attained (fun u v =>
    (roundedWeights p query v0 P hP u v : ℝ))
  obtain ⟨τ, hτ⟩ := weightedMax_attained (fun u v => (aggregate (p.push query) u v : ℝ))
  constructor
  · have h := (roundedWeights_cut_error p query v0 P hP σ).1
    exact hσ.symm.trans_le (h.trans (weightedCut_le_max _ _))
  · have h := (roundedWeights_cut_error p query v0 P hP τ).2
    have h' := weightedCut_le_max (fun u v => (roundedWeights p query v0 P hP u v : ℝ)) τ
    rw [hτ] at h
    linarith
namespace Game
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E] {q N : ℕ}
 theorem gridWeights_error (G : Game X Y E q) (t : ℚ) (ht : t ∈ Set.Icc (-1 : ℚ) 1)
    (enum : X × Cube (Fin q) ≃ Fin N) (anchor : Fin N) (K : ℕ) :
    weightedMax (fun u v => (G.gridWeights t ht enum anchor K u v : ℝ)) ≤
      weightedMax (fun u v => (G.weights t ht enum u v : ℝ)) ∧
    weightedMax (fun u v => (G.weights t ht enum u v : ℝ)) -
      weightedMax (fun u v => (G.gridWeights t ht enum anchor K u v : ℝ)) ≤ 1/(K+1 : ℝ) := by
  have h := roundedWeights_max_error (G.sampleLaw t ht)
    (fun a => (enum (G.queries a).1, enum (G.queries a).2)) anchor
    (gridSize Y E q K) (gridSize_pos K)
  have hb : (Fintype.card (Sample Y E q) : ℝ) / gridSize Y E q K ≤ 1/(K+1 : ℝ) := by
    have hK : (0 : ℝ) < K+1 := by positivity
    have hC : (0 : ℝ) < Fintype.card (Sample Y E q)+1 := by positivity
    rw [gridSize, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    apply (div_le_div_iff₀ (mul_pos hK hC) hK).mpr
    nlinarith
  exact ⟨h.1, h.2.trans hb⟩
theorem roundClosed : RoundNode := @gridWeights_error
theorem gapAfterRound (snd : SoundNode) (cmp : CompleteNode) (out : OutputNode) : GridGap := makeGap snd cmp roundClosed out
end Game
end LongCode
end OAI.OptimalMaxCut

end

-- GGOutput.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6, Estimates/Vec.lean,
   Estimates/Dictator.lean and Estimates/Sample.lean. See LICENSE.openai. -/

namespace OAI

namespace OptimalMaxCut.Unweighted

open Finset
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

@[simp] theorem card_vec : Fintype.card (Vec p) = p ^ 6 := by
  simp [Vec]

@[simp] theorem dot_add_right (x y z : Vec p) :
    dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, sum_add_distrib]

@[simp] theorem dot_sub_left (x y z : Vec p) :
    dot (x - y) z = dot x z - dot y z := by
  simp [dot, sub_mul, sum_sub_distrib]

@[simp] theorem dot_zero_right (x : Vec p) : dot x 0 = 0 := by simp [dot]

noncomputable def dotChar (h : ZMod p) (x : Vec p) : AddChar (Vec p) ℂ where
  toFun y := ZMod.stdAddChar (h * dot x y)
  map_zero_eq_one' := by simp
  map_add_eq_mul' y z := by simp [mul_add, AddChar.map_add_eq_mul]

@[simp] theorem norm_stdChar (a : ZMod p) : ‖ZMod.stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem dotChar_ne_one (h : ZMod p) (hh : h ≠ 0) (x : Vec p) (hx : x ≠ 0) :
    dotChar h x ≠ 1 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hn
    exact hx (funext hn)
  apply AddChar.ne_one_iff.mpr
  refine ⟨Pi.single i 1, ?_⟩
  change ZMod.stdAddChar (h * dot x (Pi.single i 1)) ≠ 1
  have hd : dot x (Pi.single i 1) = x i := by simp [dot, Pi.single_apply]
  rw [hd, ← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
  exact fun he => (mul_ne_zero hh hi) (ZMod.injective_stdAddChar he)

theorem sum_dotChar (h : ZMod p) (hh : h ≠ 0) (x : Vec p) :
    ∑ y : Vec p, ZMod.stdAddChar (h * dot x y) =
      if x = 0 then (p : ℂ) ^ 6 else 0 := by
  split_ifs with hx
  · subst x
    simp [dot]
  · exact AddChar.sum_eq_zero_of_ne_one (dotChar_ne_one h hh x hx)

@[simp] theorem conj_stdChar (a : ZMod p) :
    conj (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [← Complex.inv_eq_conj (norm_stdChar a), AddChar.map_neg_eq_inv]

theorem orthogonality (h : ZMod p) (hh : h ≠ 0) (x z : Vec p) :
    ∑ y : Vec p, ZMod.stdAddChar (h * dot x y) *
      conj (ZMod.stdAddChar (h * dot z y)) =
      if x = z then (p : ℂ) ^ 6 else 0 := by
  simp_rw [conj_stdChar, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg,
    ← mul_sub, ← dot_sub_left]
  rw [sum_dotChar h hh]
  simp only [sub_eq_zero]

theorem rectangle_energy (h : ZMod p) (hh : h ≠ 0) (T : Finset (Vec p)) :
    ∑ x : Vec p, ‖∑ y ∈ T, ZMod.stdAddChar (h * dot x y)‖ ^ 2 =
      (p : ℝ) ^ 6 * T.card := by
  have he : (∑ x : Vec p, (‖∑ y ∈ T, ZMod.stdAddChar (h * dot x y)‖ ^ 2 : ℝ) : ℂ) =
      (p : ℂ) ^ 6 * T.card := by
    push_cast
    simp_rw [← Complex.mul_conj', map_sum, sum_mul, mul_sum]
    rw [sum_comm]
    apply Eq.trans (sum_congr rfl (fun y hy => sum_comm ..))
    simp_rw [dot_comm (_ : Vec p), orthogonality h hh]
    simp [mul_comm]
  exact_mod_cast he

theorem rectangle_character_bound (h : ZMod p) (hh : h ≠ 0)
    (S T : Finset (Vec p)) :
    ‖∑ x ∈ S, ∑ y ∈ T, ZMod.stdAddChar (h * dot x y)‖ ≤ (p : ℝ) ^ 9 := by
  let f (x : Vec p) := ‖∑ y ∈ T, ZMod.stdAddChar (h * dot x y)‖
  have htriangle : ‖∑ x ∈ S, ∑ y ∈ T, ZMod.stdAddChar (h * dot x y)‖ ≤ ∑ x ∈ S, f x :=
    norm_sum_le _ _
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := f)
  have henergy : ∑ x ∈ S, f x ^ 2 ≤ (p : ℝ) ^ 6 * T.card := by
    rw [← rectangle_energy h hh T]
    exact sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have hS : (S.card : ℝ) ≤ (p : ℝ) ^ 6 := by
    exact_mod_cast (S.card_le_univ.trans_eq card_vec)
  have hT : (T.card : ℝ) ≤ (p : ℝ) ^ 6 := by
    exact_mod_cast (T.card_le_univ.trans_eq card_vec)
  have hbound : (∑ x ∈ S, f x) ^ 2 ≤ (p : ℝ) ^ 18 := by
    calc
      _ ≤ S.card * ∑ x ∈ S, f x ^ 2 := hcs
      _ ≤ S.card * ((p : ℝ) ^ 6 * T.card) :=
        mul_le_mul_of_nonneg_left henergy (by positivity)
      _ ≤ (p : ℝ) ^ 6 * ((p : ℝ) ^ 6 * (p : ℝ) ^ 6) :=
        mul_le_mul hS (mul_le_mul_of_nonneg_left hT (by positivity))
          (by positivity) (by positivity)
      _ = _ := by ring
  have hnonneg : 0 ≤ ∑ x ∈ S, f x := sum_nonneg (fun _ _ => norm_nonneg _)
  have hpower : (p : ℝ) ^ 18 = ((p : ℝ) ^ 9) ^ 2 := by ring
  rw [hpower] at hbound
  have happ : ∑ x ∈ S, f x ≤ (p : ℝ) ^ 9 :=
    (sq_le_sq₀ hnonneg (by positivity)).mp hbound
  exact htriangle.trans happ

/-- Fourier coefficient of the residue indicator, probability normalization. -/
noncomputable def beta (I : Finset (ZMod p)) (h : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ a ∈ I, ZMod.stdAddChar (-(h * a))

@[simp] theorem beta_zero (I : Finset (ZMod p)) :
    beta I 0 = (I.card : ℂ) / p := by simp [beta, div_eq_mul_inv, mul_comm]

theorem beta_norm_le_one (I : Finset (ZMod p)) (h : ZMod p) : ‖beta I h‖ ≤ 1 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc : (I.card : ℝ) ≤ p := by
    exact_mod_cast (show I.card ≤ p by simpa using I.card_le_univ)
  calc
    _ = (p : ℝ)⁻¹ * ‖∑ a ∈ I, ZMod.stdAddChar (-(h * a))‖ := by
      simp [beta]
    _ ≤ (p : ℝ)⁻¹ * ∑ a ∈ I, ‖ZMod.stdAddChar (-(h * a))‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = (p : ℝ)⁻¹ * I.card := by simp
    _ ≤ (p : ℝ)⁻¹ * p := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 1 := inv_mul_cancel₀ hp.ne'

theorem residue_fourier (I : Finset (ZMod p)) (a : ZMod p) :
    (if a ∈ I then (1 : ℂ) else 0) =
      ∑ h : ZMod p, beta I h * ZMod.stdAddChar (h * a) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  symm
  simp_rw [beta, mul_assoc, sum_mul, ← AddChar.map_add_eq_mul]
  rw [← mul_sum, sum_comm]
  have hin (b : ZMod p) :
      ∑ h : ZMod p, ZMod.stdAddChar (-(h * b) + h * a) =
        if a = b then (p : ℂ) else 0 := by
    simp_rw [show ∀ h : ZMod p, -(h * b) + h * a = h * (a - b) by intro; ring]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
    simp [sub_eq_zero]
  simp_rw [hin]
  by_cases ha : a ∈ I
  · simp [ha, inv_mul_cancel₀ hp]
  · simp [ha]

def rectangleCount (I : Finset (ZMod p)) (S T : Finset (Vec p)) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ T, if dot x y ∈ I then 1 else 0

/-- Isolate the zero frequency in the rectangle count. -/
theorem rectangle_fourier (I : Finset (ZMod p)) (S T : Finset (Vec p)) :
    (rectangleCount I S T : ℂ) - (I.card : ℂ) / p * S.card * T.card =
      ∑ h ∈ (univ : Finset (ZMod p)).erase 0,
        beta I h * ∑ x ∈ S, ∑ y ∈ T, ZMod.stdAddChar (h * dot x y) := by
  have hfull : (rectangleCount I S T : ℂ) =
      ∑ h : ZMod p, beta I h * ∑ x ∈ S, ∑ y ∈ T, ZMod.stdAddChar (h * dot x y) := by
    simp only [rectangleCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    simp_rw [residue_fourier]
    calc
      _ = ∑ x ∈ S, ∑ h : ZMod p, ∑ y ∈ T,
          beta I h * ZMod.stdAddChar (h * dot x y) := by
        apply sum_congr rfl
        intro x hx
        rw [sum_comm]
      _ = ∑ h : ZMod p, ∑ x ∈ S, ∑ y ∈ T,
          beta I h * ZMod.stdAddChar (h * dot x y) := by rw [sum_comm]
      _ = _ := by simp_rw [mul_sum]
  rw [hfull, ← sum_erase_add _ _ (mem_univ (0 : ZMod p))]
  simp [mul_assoc]

/-- Absolute discrepancy in edge counts before dividing by Q=p^12. -/
theorem rectangle_discrepancy_count (I : Finset (ZMod p)) (S T : Finset (Vec p)) :
    |(rectangleCount I S T : ℝ) - (I.card : ℝ) / p * S.card * T.card| ≤ (p : ℝ) ^ 10 := by
  have hr : (rectangleCount I S T : ℂ) - (I.card : ℂ) / p * S.card * T.card =
      ((rectangleCount I S T : ℝ) - (I.card : ℝ) / p * S.card * T.card : ℝ) := by
    push_cast
    rfl
  have hbound : ‖(rectangleCount I S T : ℂ) - (I.card : ℂ) / p * S.card * T.card‖ ≤
      (p : ℝ) ^ 10 := by
    rw [rectangle_fourier]
    calc
      _ ≤ ∑ h ∈ (univ : Finset (ZMod p)).erase 0,
          ‖beta I h * ∑ x ∈ S, ∑ y ∈ T, ZMod.stdAddChar (h * dot x y)‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ (univ : Finset (ZMod p)).erase 0, (p : ℝ) ^ 9 := by
        apply sum_le_sum
        intro h hh
        rw [norm_mul]
        exact (mul_le_mul (beta_norm_le_one I h)
          (rectangle_character_bound h (mem_erase.mp hh).1 S T)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ ≤ ∑ _ : ZMod p, (p : ℝ) ^ 9 :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
      _ = (p : ℝ) ^ 10 := by simp [pow_succ, mul_comm]
  rw [hr, Complex.norm_real, Real.norm_eq_abs] at hbound
  exact hbound

theorem card_residueSet (w : ℚ) (_hw : 0 ≤ w) (hw1 : w ≤ 1) :
    (residueSet (p := p) w).card = ⌊(p : ℚ) * w⌋₊ := by
  have hn : ⌊(p : ℚ) * w⌋₊ ≤ p :=
    Nat.floor_le_of_le (by nlinarith [show (0 : ℚ) ≤ p by positivity])
  rw [residueSet, card_image_of_injOn]
  · exact card_range _
  · intro a ha b hb hab
    have ha' : a < p := (mem_range.mp ha).trans_le hn
    have hb' : b < p := (mem_range.mp hb).trans_le hn
    have h := congrArg ZMod.val hab
    simpa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] using h

/-- The exact rounding loss uses the original rational weight, not a renormalized one. -/
theorem residue_density_error (w : ℚ) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    |((residueSet (p := p) w).card : ℝ) / p - w| ≤ 1 / (p : ℝ) := by
  rw [card_residueSet w hw hw1]
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hfloor : ((⌊(p : ℚ) * w⌋₊ : ℕ) : ℝ) ≤ (p : ℝ) * (w : ℝ) := by
    exact_mod_cast (Nat.floor_le (show 0 ≤ (p : ℚ) * w by positivity))
  have hfloor' : (p : ℝ) * (w : ℝ) < (⌊(p : ℚ) * w⌋₊ : ℕ) + (1 : ℝ) := by
    exact_mod_cast (Nat.lt_floor_add_one ((p : ℚ) * w))
  have hlo : (⌊(p : ℚ) * w⌋₊ : ℝ) / p ≤ (w : ℝ) :=
    (div_le_iff₀ hp).mpr (by nlinarith)
  have hhi : (w : ℝ) < ((⌊(p : ℚ) * w⌋₊ : ℝ) + 1) / p :=
    (lt_div_iff₀ hp).mpr (by nlinarith)
  rw [add_div] at hhi
  exact abs_le.mpr ⟨by linarith, by linarith [show (0 : ℝ) ≤ 1 / p by positivity]⟩

theorem rectangle_discrepancy (w : ℚ) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (S T : Finset (Vec p)) :
    |(rectangleCount (residueSet w) S T : ℝ) / (p : ℝ) ^ 12 -
      w * ((S.card : ℝ) / (p : ℝ) ^ 6) * ((T.card : ℝ) / (p : ℝ) ^ 6)| ≤
      1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let q : ℝ := (p : ℝ) ^ 6
  have hq : 0 < q := by dsimp [q]; positivity
  have hS : (S.card : ℝ) / q ≤ 1 := by
    apply (div_le_one hq).mpr
    dsimp [q]
    exact_mod_cast (S.card_le_univ.trans_eq card_vec)
  have hT : (T.card : ℝ) / q ≤ 1 := by
    apply (div_le_one hq).mpr
    dsimp [q]
    exact_mod_cast (T.card_le_univ.trans_eq card_vec)
  have hfrac : 0 ≤ (S.card : ℝ) / q * ((T.card : ℝ) / q) := by positivity
  have hfrac1 : (S.card : ℝ) / q * ((T.card : ℝ) / q) ≤ 1 := by
    nlinarith [show (0 : ℝ) ≤ S.card / q by positivity,
      show (0 : ℝ) ≤ T.card / q by positivity]
  have hfirst : |(rectangleCount (residueSet w) S T : ℝ) / (p : ℝ) ^ 12 -
      ((residueSet (p := p) w).card : ℝ) / p * (S.card / q) * (T.card / q)| ≤
      1 / (p : ℝ) ^ 2 := by
    have heq : (rectangleCount (residueSet w) S T : ℝ) / (p : ℝ) ^ 12 -
        ((residueSet (p := p) w).card : ℝ) / p * (S.card / q) * (T.card / q) =
        ((rectangleCount (residueSet w) S T : ℝ) -
          ((residueSet (p := p) w).card : ℝ) / p * S.card * T.card) / (p : ℝ) ^ 12 := by
      dsimp [q]
      field_simp

    rw [heq, abs_div, abs_of_pos (pow_pos hp _)]
    apply (div_le_iff₀ (pow_pos hp _)).mpr
    calc
      _ ≤ (p : ℝ) ^ 10 := rectangle_discrepancy_count _ S T
      _ = 1 / (p : ℝ) ^ 2 * (p : ℝ) ^ 12 := by field_simp
  have hsecond : |(((residueSet (p := p) w).card : ℝ) / p - w) *
      (S.card / q * (T.card / q))| ≤ 1 / (p : ℝ) := by
    rw [abs_mul, abs_of_nonneg hfrac]
    exact (mul_le_mul (residue_density_error w hw hw1) hfrac1 hfrac (by positivity)).trans_eq
      (mul_one _)
  have heq : (rectangleCount (residueSet w) S T : ℝ) / (p : ℝ) ^ 12 -
      w * ((S.card : ℝ) / (p : ℝ) ^ 6) * ((T.card : ℝ) / (p : ℝ) ^ 6) =
      ((rectangleCount (residueSet w) S T : ℝ) / (p : ℝ) ^ 12 -
        ((residueSet (p := p) w).card : ℝ) / p * (S.card / q) * (T.card / q)) +
        (((residueSet (p := p) w).card : ℝ) / p - w) * (S.card / q * (T.card / q)) := by
    dsimp [q]
    ring
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add hfirst hsecond).trans_eq (add_comm _ _))

section Rounding

variable {V : Type*} [Fintype V] [DecidableEq V]

def cutMass (a : V → ℝ) (σ : V → Bool) : ℝ :=
  ∏ i, if σ i then a i else 1 - a i

@[simp] theorem sum_cutMass (a : V → ℝ) : ∑ σ : V → Bool, cutMass a σ = 1 := by
  simp_rw [cutMass]
  rw [← Fintype.prod_sum (fun (i : V) (b : Bool) => if b then a i else 1 - a i)]
  simp []

omit [DecidableEq V] in
theorem cutMass_nonneg (a : V → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (σ : V → Bool) :
    0 ≤ cutMass a σ := by
  apply prod_nonneg
  intro i hi
  exact ite_nonneg (ha i).1 (sub_nonneg.mpr (ha i).2)

/-- Two distinct coordinates of a product law, proved by finite product expansion. -/
theorem independent_pair (f : V → Bool → ℝ) (hf : ∀ i, ∑ b : Bool, f i b = 1)
    (u v : V) (huv : u ≠ v) (g k : Bool → ℝ) :
    ∑ σ : V → Bool, (∏ i, f i (σ i)) * g (σ u) * k (σ v) =
      (∑ b : Bool, f u b * g b) * (∑ b : Bool, f v b * k b) := by
  let F (i : V) (b : Bool) := f i b * (if i = u then g b else 1) *
    (if i = v then k b else 1)
  have hmul (σ : V → Bool) : (∏ i, f i (σ i)) * g (σ u) * k (σ v) = ∏ i, F i (σ i) := by
    dsimp only [F]
    simp only [prod_mul_distrib]
    simp
  simp_rw [hmul]
  rw [← Fintype.prod_sum]
  have hF (i : V) : (∑ b : Bool, F i b) =
      (if i = u then (∑ b : Bool, f u b * g b) else 1) *
      (if i = v then (∑ b : Bool, f v b * k b) else 1) := by
    by_cases hiu : i = u
    · subst i
      simp [F, huv]
    · by_cases hiv : i = v
      · subst i
        simp [F, Ne.symm huv]
      · simpa [F, hiu, hiv] using hf i
  simp_rw [hF]
  rw [prod_mul_distrib]
  simp

/-- Probability that two distinct vertices receive different cut signs. -/
theorem cutMass_crossing (a : V → ℝ) (u v : V) (huv : u ≠ v) :
    ∑ σ : V → Bool, cutMass a σ * (if σ u ≠ σ v then 1 else 0) =
      a u * (1 - a v) + (1 - a u) * a v := by
  let f (i : V) (b : Bool) : ℝ := if b then a i else 1 - a i
  let g (b : Bool) : ℝ := if b then 1 else 0
  let k (b : Bool) : ℝ := if b then 0 else 1
  have hf (i : V) : ∑ b : Bool, f i b = 1 := by simp [f]
  have hcross (σ : V → Bool) : (if σ u ≠ σ v then (1 : ℝ) else 0) =
      g (σ u) * k (σ v) + k (σ u) * g (σ v) := by
    cases hu : σ u <;> cases hv : σ v <;> simp [g, k]
  simp_rw [hcross, mul_add, ← mul_assoc]
  rw [sum_add_distrib]
  change (∑ σ : V → Bool, (∏ i, f i (σ i)) * g (σ u) * k (σ v)) +
    (∑ σ : V → Bool, (∏ i, f i (σ i)) * k (σ u) * g (σ v)) = _
  rw [independent_pair f hf u v huv, independent_pair f hf u v huv]
  simp [f, g, k]

end Rounding

/-- Expected cut weight under independent randomized rounding. -/
def fractionalCut {N : ℕ} (w : Fin N → Fin N → ℝ) (a : Fin N → ℝ) : ℝ :=
  ∑ u, ∑ v, if u < v then w u v * (a u * (1 - a v) + (1 - a u) * a v) else 0

theorem fractionalCut_expectation {N : ℕ} (w : Fin N → Fin N → ℝ) (a : Fin N → ℝ) :
    fractionalCut w a = ∑ σ : Fin N → Bool, cutMass a σ * weightedCut w σ := by
  unfold fractionalCut weightedCut
  symm
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  by_cases huv : u < v
  · simp only [huv, true_and, ite_true]
    have h (σ : Fin N → Bool) : cutMass a σ * (if σ u ≠ σ v then w u v else 0) =
        w u v * (cutMass a σ * (if σ u ≠ σ v then 1 else 0)) := by
      split_ifs <;> ring
    simp_rw [h]
    rw [← mul_sum, cutMass_crossing a u v (ne_of_lt huv)]
  · simp [huv]

/-- Rounding cannot exceed an actual integral maximum cut. -/
theorem fractionalCut_le_max {N : ℕ} (w : Fin N → Fin N → ℝ) (a : Fin N → ℝ)
    (ha : ∀ u, 0 ≤ a u ∧ a u ≤ 1) : fractionalCut w a ≤ weightedMax w := by
  rw [fractionalCut_expectation]
  calc
    _ ≤ ∑ σ : Fin N → Bool, cutMass a σ * weightedMax w :=
      sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left (weightedCut_le_max w σ)
        (cutMass_nonneg a ha σ))
    _ = weightedMax w := by rw [← sum_mul, sum_cutMass, one_mul]

@[simp] theorem vertexEquiv_val {N : ℕ} (u : Fin N) (x : Vec p) :
    (vertexEquiv N (u, x) : ℕ) = (vecEquiv x : ℕ) + p ^ 6 * (u : ℕ) := rfl

theorem vertexEquiv_lt_of_lt {N : ℕ} (u v : Fin N) (x y : Vec p) (huv : u < v) :
    vertexEquiv N (u, x) < vertexEquiv N (v, y) := by
  change (vecEquiv x : ℕ) + p ^ 6 * (u : ℕ) < (vecEquiv y : ℕ) + p ^ 6 * (v : ℕ)
  have h := Nat.mul_le_mul_left (p ^ 6) (show (u : ℕ) + 1 ≤ (v : ℕ) from huv)
  have hx := (vecEquiv x).isLt
  nlinarith

theorem vertexEquiv_lt_iff_of_ne {N : ℕ} (u v : Fin N) (x y : Vec p) (huv : u ≠ v) :
    vertexEquiv N (u, x) < vertexEquiv N (v, y) ↔ u < v := by
  constructor
  · intro h
    rcases lt_or_gt_of_ne huv with huv' | hvu'
    · exact huv'
    · exact False.elim (lt_asymm h (vertexEquiv_lt_of_lt v u y x hvu'))
  · exact vertexEquiv_lt_of_lt u v x y

@[simp] theorem blowup_adj {N : ℕ} (w : Fin N → Fin N → ℚ)
    (hw : ∀ u v, w u v = w v u) (u v : Fin N) (x y : Vec p) :
    (blowupGraph w hw).adj (vertexEquiv N (u, x)) (vertexEquiv N (v, y)) =
      decide (u ≠ v ∧ dot x y ∈ residueSet (w u v)) := by
  simp [blowupGraph]

/-- A cut expressed in cluster coordinates. -/
def clusterCutCount {N : ℕ} (w : Fin N → Fin N → ℚ) (σ : Fin N → Vec p → Bool) : ℕ :=
  ∑ u, ∑ v, if u < v then
    ∑ x, ∑ y, if dot x y ∈ residueSet (w u v) ∧ σ u x ≠ σ v y then 1 else 0
    else 0

theorem blowup_cutSize {N : ℕ} (w : Fin N → Fin N → ℚ)
    (hw : ∀ u v, w u v = w v u) (cut : Fin (N * p ^ 6) → Bool) :
    (blowupGraph w hw).cutSize cut =
      clusterCutCount w (fun u x => cut (vertexEquiv N (u, x))) := by
  change (∑ u : Fin (N * p ^ 6), ∑ v : Fin (N * p ^ 6),
    if u < v ∧ (blowupGraph (p := p) w hw).adj u v = true ∧ cut u ≠ cut v
      then (1 : ℕ) else 0) = _
  rw [← Equiv.sum_comp (vertexEquiv N)]
  simp_rw [← Equiv.sum_comp (vertexEquiv N)]
  simp only [Fintype.sum_prod_type]
  unfold clusterCutCount
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  by_cases huv : u < v
  · simp only [huv, ite_true]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    simp [blowup_adj, vertexEquiv_lt_of_lt u v x y huv, ne_of_lt huv]
  · simp only [huv, ite_false]
    apply sum_eq_zero
    intro x hx
    apply sum_eq_zero
    intro y hy
    by_cases heq : u = v
    · subst v
      simp
    · have hn : ¬ vertexEquiv N (u, x) < vertexEquiv N (v, y) :=
        fun h => huv ((vertexEquiv_lt_iff_of_ne u v x y heq).mp h)
      simp [hn]

/-- Either side of a cut inside one cluster. -/
def cutSet (σ : Vec p → Bool) (b : Bool) : Finset (Vec p) :=
  univ.filter (fun x => σ x = b)

@[simp] theorem mem_cutSet (σ : Vec p → Bool) (b : Bool) (x : Vec p) :
    x ∈ cutSet σ b ↔ σ x = b := by simp [cutSet]

theorem cutSet_card_partition (σ : Vec p → Bool) :
    (cutSet σ true).card + (cutSet σ false).card = p ^ 6 := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Vec p)))
    (fun x => σ x = true)
  simpa [cutSet] using h

/-- Fraction of a cluster on the positive side, on the exact p^6 scale. -/
noncomputable def cutFraction (σ : Vec p → Bool) : ℝ := (cutSet σ true).card / (p : ℝ) ^ 6

theorem cutFraction_mem (σ : Vec p → Bool) :
    0 ≤ cutFraction σ ∧ cutFraction σ ≤ 1 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  constructor
  · unfold cutFraction; positivity
  · unfold cutFraction
    apply (div_le_one (pow_pos hp _)).mpr
    exact_mod_cast ((cutSet σ true).card_le_univ.trans_eq card_vec)

theorem cutFraction_false (σ : Vec p → Bool) :
    ((cutSet σ false).card : ℝ) / (p : ℝ) ^ 6 = 1 - cutFraction σ := by
  have hp : (p : ℝ) ^ 6 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hc : ((cutSet σ true).card : ℝ) + (cutSet σ false).card = (p : ℝ) ^ 6 := by
    exact_mod_cast cutSet_card_partition σ
  have h : cutFraction σ + ((cutSet σ false).card : ℝ) / (p : ℝ) ^ 6 = 1 := by
    rw [cutFraction, ← add_div, hc, div_self hp]
  linarith

/-- The exact edge count crossing between two distinct clusters. -/
def pairCutCount (w : ℚ) (σ τ : Vec p → Bool) : ℕ :=
  ∑ x, ∑ y, if dot x y ∈ residueSet w ∧ σ x ≠ τ y then 1 else 0

theorem rectangle_cutSet (I : Finset (ZMod p)) (σ τ : Vec p → Bool) (b c : Bool) :
    rectangleCount I (cutSet σ b) (cutSet τ c) =
      ∑ x, ∑ y, if σ x = b ∧ τ y = c ∧ dot x y ∈ I then 1 else 0 := by
  simp only [rectangleCount, cutSet, sum_filter]
  apply sum_congr rfl
  intro x hx
  by_cases hb : σ x = b
  · simp only [hb, ite_true, true_and]
    apply sum_congr rfl
    intro y hy
    by_cases hc : τ y = c <;> simp [hc]
  · simp [hb]

theorem pairCutCount_rectangles (w : ℚ) (σ τ : Vec p → Bool) :
    pairCutCount w σ τ =
      rectangleCount (residueSet w) (cutSet σ true) (cutSet τ false) +
      rectangleCount (residueSet w) (cutSet σ false) (cutSet τ true) := by
  rw [rectangle_cutSet, rectangle_cutSet, ← sum_add_distrib]
  unfold pairCutCount
  apply sum_congr rfl
  intro x hx
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  cases hσ : σ x <;> cases hτ : τ y <;> simp []

theorem pairCutCount_discrepancy (w : ℚ) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (σ τ : Vec p → Bool) :
    |(pairCutCount w σ τ : ℝ) / (p : ℝ) ^ 12 -
      w * (cutFraction σ * (1 - cutFraction τ) + (1 - cutFraction σ) * cutFraction τ)| ≤
      2 * (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) := by
  have h₁ := rectangle_discrepancy w hw hw1 (cutSet σ true) (cutSet τ false)
  have h₂ := rectangle_discrepancy w hw hw1 (cutSet σ false) (cutSet τ true)
  rw [cutFraction_false] at h₁ h₂
  change |(rectangleCount _ _ _ : ℝ) / (p : ℝ) ^ 12 -
    w * cutFraction σ * (1 - cutFraction τ)| ≤ _ at h₁
  change |(rectangleCount _ _ _ : ℝ) / (p : ℝ) ^ 12 -
    w * (1 - cutFraction σ) * cutFraction τ| ≤ _ at h₂
  rw [pairCutCount_rectangles, Nat.cast_add, add_div]
  calc
    _ = |((rectangleCount (residueSet w) (cutSet σ true) (cutSet τ false) : ℝ) /
          (p : ℝ) ^ 12 - w * cutFraction σ * (1 - cutFraction τ)) +
        ((rectangleCount (residueSet w) (cutSet σ false) (cutSet τ true) : ℝ) /
          (p : ℝ) ^ 12 - w * (1 - cutFraction σ) * cutFraction τ)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- Twice the number of unordered distinct pairs, including N=0 and N=1. -/
theorem twice_pair_count (N : ℕ) :
    (∑ u : Fin N, ∑ v : Fin N, if u < v then (2 : ℝ) else 0) =
      (N : ℝ) * ((N : ℝ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Fin.sum_univ_succ, Fin.not_lt_zero, ite_false, Fin.succ_pos,
      ite_true, sum_const, card_fin, nsmul_eq_mul, zero_add, Fin.succ_lt_succ_iff,
      ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Summing the exact pair loss on the common unnormalized scale. -/
theorem clusterCutCount_discrepancy {N : ℕ} (w : Fin N → Fin N → ℚ)
    (hbound : ∀ u v, u < v → 0 ≤ w u v ∧ w u v ≤ 1)
    (σ : Fin N → Vec p → Bool) :
    |(clusterCutCount w σ : ℝ) / (p : ℝ) ^ 12 -
      fractionalCut (fun u v => (w u v : ℝ)) (fun u => cutFraction (σ u))| ≤
      (N : ℝ) * ((N : ℝ) - 1) * (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) := by
  change |((∑ u, ∑ v, if u < v then pairCutCount (w u v) (σ u) (σ v) else 0 : ℕ) : ℝ) /
    (p : ℝ) ^ 12 - ∑ u, ∑ v, if u < v then
      (w u v : ℝ) * (cutFraction (σ u) * (1 - cutFraction (σ v)) +
        (1 - cutFraction (σ u)) * cutFraction (σ v)) else 0| ≤ _
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, sum_div]
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ u, ∑ v,
        |(if u < v then (pairCutCount (w u v) (σ u) (σ v) : ℝ) else 0) /
          (p : ℝ) ^ 12 - (if u < v then
          (w u v : ℝ) * (cutFraction (σ u) * (1 - cutFraction (σ v)) +
            (1 - cutFraction (σ u)) * cutFraction (σ v)) else 0)| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun u _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ u, ∑ v, if u < v then 2 * (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) else 0 := by
      apply sum_le_sum
      intro u hu
      apply sum_le_sum
      intro v hv
      by_cases huv : u < v
      · simpa only [huv, ite_true] using
          pairCutCount_discrepancy (w u v) (hbound u v huv).1 (hbound u v huv).2 (σ u) (σ v)
      · simp [huv]
    _ = _ := by
      have he (u v : Fin N) :
          (if u < v then 2 * (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) else 0) =
          (if u < v then (2 : ℝ) else 0) * (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) := by
        split_ifs <;> ring
      simp_rw [he, ← sum_mul]
      rw [twice_pair_count]

/-- Every cut lies below the finite unweighted optimum. -/
theorem graph_cut_le_max (G : Graph) (σ : Fin G.vertices → Bool) :
    G.cutSize σ ≤ G.maxCut := by
  unfold Graph.maxCut
  exact le_sup (s := univ.image G.cutSize) (f := id) (mem_image.mpr ⟨σ, mem_univ _, rfl⟩)

/-- The finite unweighted optimum is attained by an actual cut. -/
theorem graph_max_attained (G : Graph) : ∃ σ, G.cutSize σ = G.maxCut := by
  have h := sup_mem_of_nonempty (s := (univ : Finset (Fin G.vertices → Bool)))
    (f := G.cutSize) univ_nonempty
  obtain ⟨σ, hσ, he⟩ := h
  refine ⟨σ, ?_⟩
  simpa [Graph.maxCut, sup_image, Function.comp_def] using he

@[simp] theorem cutFraction_const (b : Bool) :
    cutFraction (p := p) (fun _ => b) = if b then 1 else 0 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  cases b <;> simp [cutFraction, cutSet, hp]

theorem fractionalCut_integral {N : ℕ} (w : Fin N → Fin N → ℝ) (σ : Fin N → Bool) :
    fractionalCut w (fun u => if σ u then 1 else 0) = weightedCut w σ := by
  unfold fractionalCut weightedCut
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  cases hσ : σ u <;> cases hτ : σ v <;> simp [hσ, hτ]

/-- Full optimum comparison for the actual simple finite graph.
No complexity certificate is asserted in this analytic/combinatorial theorem. -/
theorem blowup_maxCut_error {N : ℕ} (w : Fin N → Fin N → ℚ)
    (hw : ∀ u v, w u v = w v u)
    (hbound : ∀ u v, u < v → 0 ≤ w u v ∧ w u v ≤ 1) :
    |((blowupGraph (p := p) w hw).maxCut : ℝ) / (p : ℝ) ^ 12 -
      weightedMax (fun u v => (w u v : ℝ))| ≤
      (N : ℝ) * ((N : ℝ) - 1) * (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  apply abs_le.mpr
  constructor
  · obtain ⟨σ, hσ⟩ := weightedMax_attained (fun u v => (w u v : ℝ))
    let cut : Fin (N * p ^ 6) → Bool := fun i => σ ((vertexEquiv N).symm i).1
    have he : (blowupGraph (p := p) w hw).cutSize cut =
        clusterCutCount w (fun u (_ : Vec p) => σ u) := by
      rw [blowup_cutSize]
      simp only [cut, Equiv.symm_apply_apply]
    have hc := clusterCutCount_discrepancy w hbound (fun u (_ : Vec p) => σ u)
    simp only [cutFraction_const, fractionalCut_integral, hσ] at hc
    have hmax := div_le_div_of_nonneg_right
      (show ((blowupGraph (p := p) w hw).cutSize cut : ℝ) ≤
        (blowupGraph (p := p) w hw).maxCut from by exact_mod_cast graph_cut_le_max (blowupGraph (p := p) w hw) cut)
      (le_of_lt (pow_pos hp 12))
    rw [he] at hmax
    linarith [(abs_le.mp hc).1]
  · obtain ⟨cut, hcut⟩ := graph_max_attained (blowupGraph (p := p) w hw)
    have hc := clusterCutCount_discrepancy w hbound
      (fun u x => cut (vertexEquiv N (u, x)))
    rw [← blowup_cutSize w hw cut, hcut] at hc
    have hf := fractionalCut_le_max (fun u v => (w u v : ℝ))
      (fun u => cutFraction (fun x => cut (vertexEquiv N (u, x))))
      (fun u => cutFraction_mem _)
    linarith [(abs_le.mp hc).2]

def totalWeight {N : ℕ} (w : Fin N → Fin N → ℚ) : ℚ :=
  ∑ u, ∑ v, if u < v then w u v else 0

theorem normalized_pair_bound {N : ℕ} (w : Fin N → Fin N → ℚ)
    (hnonneg : ∀ u v, u < v → 0 ≤ w u v) (hscale : totalWeight w ≤ 1) :
    ∀ u v, u < v → 0 ≤ w u v ∧ w u v ≤ 1 := by
  intro u v huv
  refine ⟨hnonneg u v huv, ?_⟩
  have hx (u v : Fin N) : 0 ≤ (if u < v then w u v else 0) := by
    split_ifs with h
    · exact hnonneg u v h
    · exact le_rfl
  have h₁ := single_le_sum (fun v (_ : v ∈ (univ : Finset (Fin N))) => hx u v) (mem_univ v)
  have h₂ : (∑ v, if u < v then w u v else 0) ≤ totalWeight w := by
    unfold totalWeight
    apply single_le_sum (s := univ) (a := u)
    · intro u hu
      exact sum_nonneg (fun v _ => hx u v)
    · exact mem_univ _
  have h₁' : w u v ≤ ∑ v, if u < v then w u v else 0 := by
    simpa only [huv, ite_true] using h₁
  exact h₁'.trans (h₂.trans hscale)

theorem selected_prime_error (N K : ℕ) (hK : 0 < K) :
    let p := searchPrime (K * (N + 1) ^ 2)
    (N : ℝ) * ((N : ℝ) - 1) * (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) ≤ 2 / (K : ℝ) := by
  dsimp only
  let p := searchPrime (K * (N + 1) ^ 2)
  have hp : 0 < (p : ℝ) := by exact_mod_cast (searchPrime_spec _).1.pos
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (searchPrime_spec _).1.one_lt.le
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
  have hN : 0 ≤ (N : ℝ) := by positivity
  have hlarge : (K : ℝ) * ((N : ℝ) + 1) ^ 2 ≤ (p : ℝ) := by
    exact_mod_cast (searchPrime_spec (K * (N + 1) ^ 2)).2.1.le
  have hpair : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) := by
    rw [← twice_pair_count]
    apply sum_nonneg
    intro u hu
    apply sum_nonneg
    intro v hv
    split_ifs <;> norm_num
  have hr : 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 ≤ 2 / (p : ℝ) := by
    have hh := one_div_le_one_div_of_le hp (show (p : ℝ) ≤ (p : ℝ) ^ 2 by nlinarith)
    calc
      _ ≤ 1 / (p : ℝ) + 1 / (p : ℝ) := add_le_add (le_refl _) hh
      _ = 2 / (p : ℝ) := by ring
  calc
    _ ≤ (N : ℝ) * ((N : ℝ) - 1) * (2 / (p : ℝ)) := mul_le_mul_of_nonneg_left hr hpair
    _ ≤ ((N : ℝ) + 1) ^ 2 * (2 / (p : ℝ)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ ≤ 2 / (K : ℝ) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hp hK').mpr
      nlinarith

theorem deterministicOutput_error {N : ℕ} (K : ℕ) (hK : 0 < K)
    (w : Fin N → Fin N → ℚ) (hw : ∀ u v, w u v = w v u)
    (hnonneg : ∀ u v, u < v → 0 ≤ w u v) (hscale : totalWeight w ≤ 1) :
    |((deterministicOutput K w hw).graph.maxCut : ℝ) / (deterministicOutput K w hw).scale -
      weightedMax (fun u v => (w u v : ℝ))| ≤ 2 / (K : ℝ) := by
  let p := searchPrime (K * (N + 1) ^ 2)
  have : Fact p.Prime := ⟨(searchPrime_spec _).1⟩
  have h := blowup_maxCut_error (p := p) w hw (normalized_pair_bound w hnonneg hscale)
  have he := h.trans (selected_prime_error N K hK)
  simpa only [deterministicOutput, blowupOutput, Nat.cast_pow] using he

/-- Explicit polynomial vertex bound for fixed K. It is a size bound, not
by itself a certificate of polynomial running time. -/
theorem deterministicOutput_vertex_bound {N : ℕ} (K : ℕ)
    (w : Fin N → Fin N → ℚ) (hw : ∀ u v, w u v = w v u) :
    (deterministicOutput K w hw).graph.vertices ≤ N * (2 * (K * (N + 1) ^ 2 + 1)) ^ 6 := by
  exact Nat.mul_le_mul_left N (Nat.pow_le_pow_left (searchPrime_spec _).2.2 6)

theorem deterministicOutput_scale_bound {N : ℕ} (K : ℕ)
    (w : Fin N → Fin N → ℚ) (hw : ∀ u v, w u v = w v u) :
    (deterministicOutput K w hw).scale ≤ (2 * (K * (N + 1) ^ 2 + 1)) ^ 12 := by
  exact Nat.pow_le_pow_left (searchPrime_spec _).2.2 12

theorem unweighted_finite_error (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ (N : ℕ) (w : Fin N → Fin N → ℚ)
      (hw : ∀ u v, w u v = w v u)
      (_hnonneg : ∀ u v, u < v → 0 ≤ w u v) (_hscale : totalWeight w ≤ 1),
      |((deterministicOutput K w hw).graph.maxCut : ℝ) / (deterministicOutput K w hw).scale -
        weightedMax (fun u v => (w u v : ℝ))| ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  have hK' : 0 < (K : ℝ) := (div_pos (by norm_num) hε).trans hK
  have hKpos : 0 < K := by exact_mod_cast hK'
  have he : 2 / (K : ℝ) ≤ ε := by
    apply le_of_lt
    apply (div_lt_iff₀ hK').mpr
    have h := (div_lt_iff₀ hε).mp hK
    nlinarith
  refine ⟨K, hKpos, ?_⟩
  intro N w hw hnonneg hscale
  exact (deterministicOutput_error K hKpos w hw hnonneg hscale).trans he

end OptimalMaxCut.Unweighted

/-! Exact tree gate and slice symmetry. Sign values are encoded in ZMod 2:
b encodes (-1)^b. -/

end OAI

namespace OAI.OptimalMaxCut.LongCode
open Finset Unweighted

namespace Law
variable {I : Type*} [Fintype I]
theorem weight_nonneg (p : Law I) (i : I) : 0 ≤ (p.weight i : ℝ) := by
  exact_mod_cast p.nonneg i
theorem total_real (p : Law I) : ∑ i, (p.weight i : ℝ) = 1 := by
  exact_mod_cast p.total
end Law

theorem aggregate_nonneg {N : ℕ} (p : Law (Fin N × Fin N)) (u v : Fin N) :
    0 ≤ aggregate p u v := by
  unfold aggregate
  split_ifs
  · exact le_refl 0
  · exact add_nonneg (p.nonneg _) (p.nonneg _)

theorem aggregate_total {N : ℕ} (p : Law (Fin N × Fin N)) : totalWeight (aggregate p) ≤ 1 := by
  have he : ((totalWeight (aggregate p) : ℚ) : ℝ) =
      ∑ u, ∑ v, if u ≠ v then (p.weight (u,v) : ℝ) else 0 := by
    simp only [totalWeight, Rat.cast_sum, apply_ite Rat.cast, Rat.cast_zero]
    have hh (u v : Fin N) : (if u < v then (aggregate p u v : ℝ) else 0) =
        if u < v then (p.weight (u,v) : ℝ) + (p.weight (v,u) : ℝ) else 0 := by
      by_cases h : u < v
      · simp [h, aggregate, ne_of_lt h]
      · simp [h]
    simp only [hh, upper_triangle_symmetrize]
  have hle : (∑ u, ∑ v, if u ≠ v then (p.weight (u,v) : ℝ) else 0) ≤ 1 := by
    calc
      _ ≤ ∑ u, ∑ v, (p.weight (u,v) : ℝ) := by
        apply sum_le_sum; intro u _
        apply sum_le_sum; intro v _
        split_ifs
        · exact le_refl _
        · exact p.weight_nonneg _
      _ = 1 := by simpa only [Fintype.sum_prod_type] using p.total_real
  rw [← he] at hle
  exact_mod_cast hle

namespace Game
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E] {q N : ℕ}

theorem gridOutput_error (G : Game X Y E q) (t : ℚ) (ht : t ∈ Set.Icc (-1 : ℚ) 1)
    (enum : X × Cube (Fin q) ≃ Fin N) (anchor : Fin N) (K : ℕ) :
    |((G.gridOutput t ht enum anchor K).graph.maxCut : ℝ) / (G.gridOutput t ht enum anchor K).scale -
      weightedMax (fun u v => (G.gridWeights t ht enum anchor K u v : ℝ))| ≤ 2/(K+1 : ℝ) := by
  simpa only [gridOutput, gridWeights, roundedWeights, Nat.cast_add, Nat.cast_one] using
    deterministicOutput_error (K+1) (by omega) _ (aggregate_symm _)
      (fun u v _ => aggregate_nonneg _ u v) (aggregate_total _)

theorem outputClosed : OutputNode := @gridOutput_error
end Game
end OAI.OptimalMaxCut.LongCode

end

-- Compat.lean
section
/- Compatibility shims: pinned OpenAI sources target Lean v4.34.1; FC 9097e2f is v4.33.1.
Placed in namespace OAISrc (the renamed source root) so they cannot clash with FC/Layer names. -/
namespace OAISrc
theorem ite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort*} {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α} (h : c) : dite c t e = t h := dif_pos h
end OAISrc

end

-- ContextLoad.lean
section
namespace OAISrc
noncomputable section

namespace MaxCutGames.Foundations.Hastad

open scoped BigOperators
open Finset

abbrev Cube (I : Type*) := I → Bool

def bitSign (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem bitSign_sq (b : Bool) : bitSign b ^ 2 = 1 := by
  cases b <;> norm_num [bitSign]

theorem bitSign_xor (b c : Bool) :
    bitSign (b ^^ c) = bitSign b * bitSign c := by
  cases b <;> cases c <;> norm_num [bitSign]

def cubeXor {I : Type*} (x y : Cube I) : Cube I := fun i => x i ^^ y i

def walsh {I : Type*} [Fintype I] [DecidableEq I] (s x : Cube I) : ℝ :=
  ∏ i, bitSign (s i && x i)

theorem walsh_symm {I : Type*} [Fintype I] [DecidableEq I] (s x : Cube I) :
    walsh s x = walsh x s := by
  simp [walsh, Bool.and_comm]

@[simp] theorem walsh_sq {I : Type*} [Fintype I] [DecidableEq I] (s x : Cube I) :
    walsh s x ^ 2 = 1 := by
  simp [walsh, ← Finset.prod_pow]

theorem walsh_xor {I : Type*} [Fintype I] [DecidableEq I] (s x y : Cube I) :
    walsh s (cubeXor x y) = walsh s x * walsh s y := by
  simp only [walsh, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [cubeXor]
  cases s i <;> cases x i <;> cases y i <;> norm_num [bitSign]

theorem coordinate_orthogonality (s t : Bool) :
    (∑ x : Bool, bitSign (s && x) * bitSign (t && x)) =
      if s = t then 2 else 0 := by
  cases s <;> cases t <;> norm_num [bitSign, Fintype.sum_bool]

theorem walsh_sum_orthogonality {I : Type*} [Fintype I] [DecidableEq I]
    (s t : Cube I) :
    (∑ x, walsh s x * walsh t x) =
      if s = t then (Fintype.card (Cube I) : ℝ) else 0 := by
  classical
  simp only [walsh, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : I) (b : Bool) =>
    bitSign (s i && b) * bitSign (t i && b))]
  simp only [coordinate_orthogonality]
  by_cases h : s = t
  · subst t
    simp []
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact ite_eq_right hi

theorem walsh_orthogonality {I : Type*} [Fintype I] [DecidableEq I]
    (s t : Cube I) :
    (𝔼 x, walsh s x * walsh t x) = if s = t then 1 else 0 := by
  classical
  rw [Fintype.expect_eq_sum_div_card, walsh_sum_orthogonality]
  split_ifs <;> simp

def coefficient {I : Type*} [Fintype I] [DecidableEq I] (f : Cube I → ℝ) (s : Cube I) : ℝ :=
  𝔼 x, f x * walsh s x

theorem walsh_inversion {I : Type*} [Fintype I] [DecidableEq I] (f : Cube I → ℝ) (x : Cube I) :
    (∑ s, coefficient f s * walsh s x) = f x := by
  classical
  unfold coefficient
  simp_rw [Finset.expect_mul]
  rw [← Finset.expect_sum_comm]
  have h (y : Cube I) :
      (∑ s, (f y * walsh s y) * walsh s x) =
        f y * (if y = x then (Fintype.card (Cube I) : ℝ) else 0) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [walsh_symm (x := y), walsh_symm (x := x)]
    exact walsh_sum_orthogonality y x
  simp_rw [h]
  rw [Fintype.expect_eq_sum_div_card]
  simp

theorem walsh_inner {I : Type*} [Fintype I] [DecidableEq I] (f g : Cube I → ℝ) :
    (∑ s, coefficient f s * coefficient g s) = 𝔼 x, f x * g x := by
  classical
  unfold coefficient
  simp_rw [Finset.mul_expect]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro x _
  have h : (∑ s, (𝔼 y, f y * walsh s y) * (g x * walsh s x)) =
      g x * (∑ s, coefficient f s * walsh s x) := by
    simp only [Finset.mul_sum, coefficient]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [h, walsh_inversion]
  ring

theorem walsh_parseval {I : Type*} [Fintype I] [DecidableEq I] (f : Cube I → ℝ) :
    (∑ s, coefficient f s ^ 2) = 𝔼 x, f x ^ 2 := by
  simpa [pow_two] using walsh_inner f f

theorem sign_parseval {I : Type*} [Fintype I] [DecidableEq I] (f : Cube I → Bool) :
    (∑ s, coefficient (fun x => bitSign (f x)) s ^ 2) = 1 := by
  rw [walsh_parseval]
  simp

end MaxCutGames.Foundations.Hastad
end

end OAISrc

end

noncomputable abbrev OAISrc.OptimalMaxCut.alphaGW := OAI.OptimalMaxCut.alphaGW
-- Degree.lean
section

namespace OAISrc

/-! Real Walsh analysis on finite Boolean cubes. The basis and inversion
identities are proved from the explicit coordinate characters. -/

noncomputable section

namespace OptimalMaxCut.Analytic

open scoped BigOperators
open Finset MaxCutGames.Foundations.Hastad

/-- Frequency degree: cardinality of the set of selected Boolean coordinates. -/
def degree {I : Type*} [Fintype I] (s : Cube I) : ℕ :=
  (Finset.univ.filter fun i => s i = true).card

noncomputable def stability {I : Type*} [Fintype I] [DecidableEq I]
    (t : ℝ) (f : Cube I → ℝ) : ℝ :=
  ∑ s, t ^ degree s * coefficient f s ^ 2

/-- Full influence, with the same probability normalization. -/
noncomputable def influence {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) (f : Cube I → ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Cube I => s i = true), coefficient f s ^ 2

noncomputable def cutoffInfluence {I : Type*} [Fintype I] [DecidableEq I]
    (K : ℕ) (i : I) (f : Cube I → ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Cube I => s i = true ∧ degree s ≤ K),
    coefficient f s ^ 2

/-- Ordinary Boolean noise in its exact Walsh multiplier representation.
Range/mean preservation must be proved, not imposed as assumptions. -/
noncomputable def noise {I : Type*} [Fintype I] [DecidableEq I]
    (u : ℝ) (f : Cube I → ℝ) (x : Cube I) : ℝ :=
  ∑ s, (u ^ degree s * coefficient f s) * walsh s x

def MajorityIsStablest : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ∀ ξ : ℝ, 0 < ξ →
    ∃ K : ℕ, 1 ≤ K ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ (n : ℕ) (h : Cube (Fin n) → ℝ),
        (∀ x, -1 ≤ h x ∧ h x ≤ 1) → (𝔼 x, h x) = 0 →
        (∀ i, cutoffInfluence K i h < τ) →
        stability t h ≤ 2 / Real.pi * Real.arcsin t + ξ

def UntruncatedMajorityIsStablest : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ∀ ξ : ℝ, 0 < ξ →
    ∃ τ : ℝ, 0 < τ ∧
      ∀ (n : ℕ) (h : Cube (Fin n) → ℝ),
        (∀ x, -1 ≤ h x ∧ h x ≤ 1) → (𝔼 x, h x) = 0 →
        (∀ i, influence i h < τ) →
        stability t h ≤ 2 / Real.pi * Real.arcsin t + ξ

section NoiseIdentities

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact diagonalization of ordinary bit noise. -/
theorem coefficient_noise (u : ℝ) (f : Cube I → ℝ) (a : Cube I) :
    coefficient (noise u f) a = u ^ degree a * coefficient f a := by
  classical
  unfold coefficient noise
  simp only [Finset.sum_mul]
  rw [Finset.expect_sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_expect, walsh_orthogonality]
  simp [coefficient]

/-- The finite energy bound used for the dimension-independent cutoff step. -/
theorem spectral_energy_le_one (f : Cube I → ℝ)
    (hf : ∀ x, -1 ≤ f x ∧ f x ≤ 1) :
    (∑ s, coefficient f s ^ 2) ≤ 1 := by
  rw [walsh_parseval]
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  obtain ⟨hl, hu⟩ := hf x
  nlinarith

theorem stability_noise (t u : ℝ) (f : Cube I → ℝ) :
    stability t (noise u f) =
      ∑ s, t ^ degree s * u ^ (2 * degree s) * coefficient f s ^ 2 := by
  classical
  unfold stability
  simp_rw [coefficient_noise, mul_pow, pow_mul]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Noise only decreases nonnegative stability (`lem:mis`, first inequality). -/
theorem stability_noise_le (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (f : Cube I → ℝ) : stability t (noise u f) ≤ stability t f := by
  classical
  rw [stability_noise, stability]
  apply Finset.sum_le_sum
  intro s _
  have hp : u ^ (2 * degree s) ≤ 1 := pow_le_one₀ hu hu1
  have hn : 0 ≤ t ^ degree s * coefficient f s ^ 2 := by positivity
  nlinarith

/-- The exact error integrand, before replacing it by any uniform bound. -/
theorem stability_sub_noise (t u : ℝ) (f : Cube I → ℝ) :
    stability t f - stability t (noise u f) =
      ∑ s, (t ^ degree s * (1 - u ^ (2 * degree s))) * coefficient f s ^ 2 := by
  classical
  rw [stability_noise, stability, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- A uniform multiplier bound gives a dimension-independent stability error. -/
theorem stability_sub_noise_le (t u η : ℝ) (f : Cube I → ℝ)
    (hf : ∀ x, -1 ≤ f x ∧ f x ≤ 1) (hη : 0 ≤ η)
    (h : ∀ j : ℕ, t ^ j * (1 - u ^ (2 * j)) ≤ η) :
    stability t f - stability t (noise u f) ≤ η := by
  rw [stability_sub_noise]
  calc
    _ ≤ ∑ s, η * coefficient f s ^ 2 :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (h _) (sq_nonneg _)
    _ = η * ∑ s, coefficient f s ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ η * 1 := mul_le_mul_of_nonneg_left (spectral_energy_le_one f hf) hη
    _ = η := mul_one _

@[simp] theorem walsh_zero (x : Cube I) : walsh (fun _ => false) x = 1 := by
  simp [walsh, bitSign]

omit [DecidableEq I] in
@[simp] theorem degree_zero : degree (fun _ : I => false) = 0 := by
  simp [degree]

@[simp] theorem coefficient_one (a : Cube I) :
    coefficient (fun _ : Cube I => (1 : ℝ)) a =
      if a = (fun _ => false) then 1 else 0 := by
  simpa [coefficient] using walsh_orthogonality a (fun _ => false)

@[simp] theorem noise_one (u : ℝ) (x : Cube I) :
    noise u (fun _ => (1 : ℝ)) x = 1 := by
  classical
  simp [noise]

/-- Exactly preservation of the probability-normalized mean. -/
theorem noise_mean (u : ℝ) (f : Cube I → ℝ) :
    (𝔼 x, noise u f x) = 𝔼 x, f x := by
  simpa [coefficient] using coefficient_noise u f (fun _ => false)

omit [DecidableEq I] in
lemma pow_degree (u : ℝ) (s : Cube I) :
    u ^ degree s = ∏ i, if s i = true then u else 1 := by
  classical
  simp [Finset.prod_ite, degree]

/-- The product kernel of independent bit noise, not an assumed operator. -/
theorem walsh_noise_kernel (u : ℝ) (x y : Cube I) :
    (∑ s, u ^ degree s * walsh s x * walsh s y) =
      ∏ i, (1 + u * bitSign (x i) * bitSign (y i)) := by
  classical
  have hs (s : Cube I) : u ^ degree s * walsh s x * walsh s y =
      ∏ i, if s i = true then u * bitSign (x i) * bitSign (y i) else 1 := by
    rw [pow_degree, walsh, walsh, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases h : s i <;> simp [bitSign]
  simp_rw [hs]
  rw [← Fintype.prod_sum (fun (i : I) (b : Bool) =>
    if b = true then u * bitSign (x i) * bitSign (y i) else 1)]
  apply Finset.prod_congr rfl
  intro i _
  simp [add_comm]

theorem noise_kernel (u : ℝ) (f : Cube I → ℝ) (x : Cube I) :
    noise u f x =
      𝔼 y, f y * ∏ i, (1 + u * bitSign (y i) * bitSign (x i)) := by
  classical
  unfold noise coefficient
  simp_rw [Finset.mul_expect, Finset.expect_mul]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro y _
  calc
    _ = f y * (∑ s, u ^ degree s * walsh s y * walsh s x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = _ := by rw [walsh_noise_kernel]

/-- Normalization of the actual bit-noise kernel, for every real multiplier. -/
theorem noise_kernel_mass (u : ℝ) (x : Cube I) :
    (𝔼 y : Cube I, ∏ i, (1 + u * bitSign (y i) * bitSign (x i))) = 1 := by
  have h := noise_kernel u (fun _ : Cube I => (1 : ℝ)) x
  simpa using h.symm

omit [DecidableEq I] in
/-- The positivity restriction needed to make the kernel a probability law. -/
theorem noise_kernel_nonneg (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (x y : Cube I) : 0 ≤ ∏ i, (1 + u * bitSign (y i) * bitSign (x i)) := by
  apply Finset.prod_nonneg
  intro i _
  cases hx : x i <;> cases hy : y i <;> simp [bitSign] <;> linarith

theorem noise_bounded (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (f : Cube I → ℝ) (hf : ∀ x, -1 ≤ f x ∧ f x ≤ 1) :
    ∀ x, -1 ≤ noise u f x ∧ noise u f x ≤ 1 := by
  intro x
  rw [noise_kernel]
  have hmass := noise_kernel_mass u x
  constructor
  · calc
      -1 = 𝔼 y, (-1 : ℝ) * ∏ i, (1 + u * bitSign (y i) * bitSign (x i)) := by
        rw [← Finset.mul_expect, hmass, mul_one]
      _ ≤ _ := Finset.expect_le_expect fun y _ =>
        mul_le_mul_of_nonneg_right (hf y).1 (noise_kernel_nonneg u hu hu1 x y)
  · calc
      _ ≤ 𝔼 y, (1 : ℝ) * ∏ i, (1 + u * bitSign (y i) * bitSign (x i)) :=
        Finset.expect_le_expect fun y _ =>
          mul_le_mul_of_nonneg_right (hf y).2 (noise_kernel_nonneg u hu hu1 x y)
      _ = 1 := by simpa using hmass

theorem influence_noise_le (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (K : ℕ) (i : I) (f : Cube I → ℝ) :
    influence i (noise u f) ≤ cutoffInfluence K i f +
      u ^ (2 * (K + 1)) * (∑ s, coefficient f s ^ 2) := by
  classical
  simp only [influence, cutoffInfluence, Finset.sum_filter, coefficient_noise,
    mul_pow, ← pow_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  by_cases hi : s i = true
  · simp only [hi, true_and, ite_true]
    by_cases hd : degree s ≤ K
    · rw [ite_eq_left hd]
      have hp : u ^ (degree s * 2) ≤ 1 := pow_le_one₀ hu hu1
      have hb : 0 ≤ u ^ (2 * (K + 1)) * coefficient f s ^ 2 := by positivity
      have hm := mul_le_mul_of_nonneg_right hp (sq_nonneg (coefficient f s))
      nlinarith
    · rw [ite_eq_right hd]
      have hkd : 2 * (K + 1) ≤ degree s * 2 := by omega
      have hp := pow_le_pow_of_le_one hu hu1 hkd
      simpa using mul_le_mul_of_nonneg_right hp (sq_nonneg (coefficient f s))
  · simp only [hi]
    positivity

/-- The normalized form actually used in `lem:mis`. -/
theorem influence_noise_le_of_bounded (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (K : ℕ) (i : I) (f : Cube I → ℝ) (hf : ∀ x, -1 ≤ f x ∧ f x ≤ 1) :
    influence i (noise u f) ≤ cutoffInfluence K i f + u ^ (2 * (K + 1)) := by
  calc
    _ ≤ cutoffInfluence K i f + u ^ (2 * (K + 1)) * (∑ s, coefficient f s ^ 2) :=
      influence_noise_le u hu hu1 K i f
    _ ≤ cutoffInfluence K i f + u ^ (2 * (K + 1)) * 1 :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (spectral_energy_le_one f hf)
        (pow_nonneg hu _))
    _ = _ := by rw [mul_one]

end NoiseIdentities

theorem nat_mul_pow_mul_one_sub_le_one (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (j : ℕ) : (j : ℝ) * t ^ j * (1 - t) ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : t ^ (j + 1) ≤ 1 := pow_le_one₀ ht ht1
    calc
      ((j + 1 : ℕ) : ℝ) * t ^ (j + 1) * (1 - t) =
          t * ((j : ℝ) * t ^ j * (1 - t)) + t ^ (j + 1) * (1 - t) := by
            push_cast
            rw [pow_succ]
            ring
      _ ≤ t * 1 + 1 * (1 - t) := add_le_add
        (mul_le_mul_of_nonneg_left ih ht)
        (mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr ht1))
      _ = 1 := by ring

/-- Explicit control of the entire noise-stability multiplier sequence. -/
theorem multiplier_le (t u : ℝ) (ht : 0 ≤ t) (ht1 : t < 1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (j : ℕ) :
    t ^ j * (1 - u ^ (2 * j)) ≤ 2 * (1 - u) / (1 - t) := by
  have hber := one_add_mul_sub_le_pow (show -1 ≤ u by linarith) (2 * j)
  have hbern : 1 - u ^ (2 * j) ≤ (2 * (j : ℝ)) * (1 - u) := by
    push_cast at hber
    nlinarith
  have htp : 0 ≤ t ^ j := pow_nonneg ht j
  have hju := nat_mul_pow_mul_one_sub_le_one t ht ht1.le j
  have htm : 0 < 1 - t := sub_pos.mpr ht1
  apply (le_div_iff₀ htm).mpr
  calc
    t ^ j * (1 - u ^ (2 * j)) * (1 - t) ≤
        t ^ j * (2 * (j : ℝ) * (1 - u)) * (1 - t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbern htp) htm.le
    _ = (2 * (1 - u)) * ((j : ℝ) * t ^ j * (1 - t)) := by ring
    _ ≤ (2 * (1 - u)) * 1 := mul_le_mul_of_nonneg_left hju (by linarith)
    _ = 2 * (1 - u) := by ring

theorem exists_uniform_noise_error (t ξ : ℝ) (ht : 0 ≤ t) (ht1 : t < 1)
    (hξ : 0 < ξ) : ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      ∀ j : ℕ, t ^ j * (1 - u ^ (2 * j)) ≤ ξ / 2 := by
  let e : ℝ := min (1 / 2) (ξ * (1 - t) / 4)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have hehalf : e ≤ 1 / 2 := min_le_left _ _
  have heξ : e ≤ ξ * (1 - t) / 4 := min_le_right _ _
  refine ⟨1 - e, by linarith, by linarith, ?_⟩
  intro j
  calc
    _ ≤ 2 * (1 - (1 - e)) / (1 - t) :=
      multiplier_le t (1 - e) ht ht1 (by linarith) (by linarith) j
    _ ≤ ξ / 2 := by
      apply (div_le_iff₀ (sub_pos.mpr ht1)).mpr
      linarith

/-- Degree cutoff for the influence tail, with no dimension dependence. -/
theorem exists_influence_tail_cutoff (u δ : ℝ) (hu : 0 ≤ u) (hu1 : u < 1)
    (hδ : 0 < δ) : ∃ K : ℕ, 1 ≤ K ∧ u ^ (2 * (K + 1)) ≤ δ / 2 := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 2 by positivity) hu1
  refine ⟨N + 1, by omega, ?_⟩
  exact le_trans (pow_le_pow_of_le_one hu hu1.le (by omega : N ≤ 2 * (N + 1 + 1)))
    hN.le

/-- All of the uniform smoothing preparation in `lem:mis`, independently of
(the still unproved) Majority Is Stablest inequality. Both K and u precede
n, and the range and centered-mean conclusions are proved from the kernel. -/
theorem uniform_noise_preparation (t ξ : ℝ) (ht : 0 ≤ t) (ht1 : t < 1)
    (hξ : 0 < ξ) : ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      (∀ (n : ℕ) (f : Cube (Fin n) → ℝ),
        (∀ x, -1 ≤ f x ∧ f x ≤ 1) → (𝔼 x, f x) = 0 →
        (∀ x, -1 ≤ noise u f x ∧ noise u f x ≤ 1) ∧
        (𝔼 x, noise u f x) = 0 ∧
        0 ≤ stability t f - stability t (noise u f) ∧
        stability t f - stability t (noise u f) ≤ ξ / 2) ∧
      (∀ δ : ℝ, 0 < δ → ∃ K : ℕ, 1 ≤ K ∧
        ∀ (n : ℕ) (f : Cube (Fin n) → ℝ),
          (∀ x, -1 ≤ f x ∧ f x ≤ 1) →
          (∀ i, cutoffInfluence K i f < δ / 2) →
          ∀ i, influence i (noise u f) < δ) := by
  obtain ⟨u, hu, hu1, herr⟩ := exists_uniform_noise_error t ξ ht ht1 hξ
  refine ⟨u, hu, hu1, ?_, ?_⟩
  · intro n f hf hm
    refine ⟨noise_bounded u hu.le hu1.le f hf, ?_, ?_, ?_⟩
    · rw [noise_mean, hm]
    · exact sub_nonneg.mpr (stability_noise_le t u ht hu.le hu1.le f)
    · exact stability_sub_noise_le t u (ξ / 2) f hf (by positivity) herr
  · intro δ hδ
    obtain ⟨K, hK, htail⟩ := exists_influence_tail_cutoff u δ hu.le hu1 hδ
    refine ⟨K, hK, ?_⟩
    intro n f hf hi i
    have hbound := influence_noise_le_of_bounded u hu.le hu1.le K i f hf
    have hsmall := hi i
    linarith

end OptimalMaxCut.Analytic

namespace OptimalMaxCut

noncomputable def gwRatio (ρ : ℝ) : ℝ :=
  2 * Real.arccos ρ / (Real.pi * (1 - ρ))

noncomputable def borellCurve (t : ℝ) : ℝ := 2 / Real.pi * Real.arcsin t

lemma borellCurve_le (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) : borellCurve t ≤ t := by
  have h := Real.mul_le_sin (Real.arcsin_nonneg.mpr ht) (Real.arcsin_le_pi_div_two t)
  rwa [Real.sin_arcsin (by linarith) ht1] at h

lemma gwRatio_nonneg {ρ : ℝ} (hρ : ρ < 1) : 0 ≤ gwRatio ρ := by
  unfold gwRatio
  exact div_nonneg (mul_nonneg (by norm_num) (Real.arccos_nonneg _))
    (mul_nonneg Real.pi_pos.le (sub_pos.mpr hρ).le)

lemma gwRatio_neg_identity (t : ℝ) :
    gwRatio (-t) = (1 + borellCurve t) / (1 + t) := by
  unfold gwRatio borellCurve
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_neg]
  field_simp
  ring

lemma gwRatio_ge_one_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    1 ≤ gwRatio ρ := by
  have hb := borellCurve_le ρ hρ hρ1.le
  unfold borellCurve at hb
  have hb' : 2 * Real.arcsin ρ ≤ Real.pi * ρ := by
    have hmul := (mul_le_mul_of_nonneg_right hb Real.pi_pos.le)
    field_simp at hmul
    nlinarith
  unfold gwRatio
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  apply (le_div_iff₀ (mul_pos Real.pi_pos (sub_pos.mpr hρ1))).mpr
  nlinarith

@[simp] lemma gwRatio_neg_one : gwRatio (-1) = 1 := by
  simp [gwRatio, Real.arccos_neg_one]
  field_simp
  ring

@[simp] lemma gwRatio_zero : gwRatio 0 = 1 := by
  simp only [gwRatio, Real.arccos_zero, sub_zero, mul_one]
  field_simp

lemma borellCurve_half : borellCurve (1 / 2) = 1 / 3 := by
  have ha : Real.arcsin (1 / 2) = Real.pi / 6 :=
    Real.arcsin_eq_of_sin_eq Real.sin_pi_div_six ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩
  unfold borellCurve
  rw [ha]
  field_simp
  ring

lemma gwRatio_neg_half : gwRatio (-(1 / 2)) = 8 / 9 := by
  rw [gwRatio_neg_identity, borellCurve_half]
  norm_num

theorem alphaGW_attained :
    ∃ ρ : ℝ, -1 < ρ ∧ ρ < 0 ∧ alphaGW = gwRatio ρ ∧
      ∀ x : ℝ, -1 ≤ x → x < 1 → gwRatio ρ ≤ gwRatio x := by
  have hc : ContinuousOn gwRatio (Set.Icc (-1 : ℝ) 0) := by
    unfold gwRatio
    apply (continuous_const.mul Real.continuous_arccos).continuousOn.div
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
    intro x hx
    apply ne_of_gt
    change 0 < Real.pi * (1 - x)
    exact mul_pos Real.pi_pos (by linarith [hx.2])
  obtain ⟨ρ, hρ, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num)) hc
  have hless : gwRatio ρ < 1 := by
    have hx := hmin (show (-(1 / 2) : ℝ) ∈ Set.Icc (-1 : ℝ) 0 by constructor <;> norm_num)
    change gwRatio ρ ≤ gwRatio (-(1 / 2)) at hx
    rw [gwRatio_neg_half] at hx
    linarith
  have hleft : -1 < ρ := lt_of_le_of_ne hρ.1 (by
    intro heq
    have : ρ = -1 := heq.symm
    subst ρ
    simp at hless)
  have hright : ρ < 0 := lt_of_le_of_ne hρ.2 (by
    intro heq
    subst ρ
    simp at hless)
  have hglobal : ∀ x : ℝ, -1 ≤ x → x < 1 → gwRatio ρ ≤ gwRatio x := by
    intro x hx hx1
    by_cases hx0 : x ≤ 0
    · exact hmin ⟨hx, hx0⟩
    · exact hless.le.trans (gwRatio_ge_one_of_nonneg (by linarith) hx1)
  have hne : ((fun x : ℝ => gwRatio x) '' Set.Ico (-1 : ℝ) 1).Nonempty :=
    ⟨gwRatio 0, 0, by norm_num, rfl⟩
  have hbd : BddBelow ((fun x : ℝ => gwRatio x) '' Set.Ico (-1 : ℝ) 1) := by
    refine ⟨0, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    exact gwRatio_nonneg hx.2
  refine ⟨ρ, hleft, hright, le_antisymm ?_ ?_, hglobal⟩
  · exact csInf_le hbd ⟨ρ, ⟨hleft.le, by linarith⟩, rfl⟩
  · apply le_csInf hne
    rintro z ⟨x, hx, rfl⟩
    exact hglobal x hx.1 hx.2

/-- Positivity of the exact attained GW constant. -/
theorem alphaGW_pos : 0 < alphaGW := by
  obtain ⟨ρ, hρ, hρ0, heq, _⟩ := alphaGW_attained
  rw [heq]
  unfold gwRatio
  exact div_pos (mul_pos (by norm_num) (Real.arccos_pos.mpr (by linarith)))
    (mul_pos Real.pi_pos (by linarith))

theorem exists_rational_test_correlation (α : ℝ) (hα : alphaGW < α) :
    ∃ t : ℚ, 0 < t ∧ t < 1 ∧
      (1 + borellCurve t) / 2 < α * ((1 + (t : ℝ)) / 2) := by
  obtain ⟨ρ, hρ, hρ0, heq, _⟩ := alphaGW_attained
  have hid := gwRatio_neg_identity (-ρ)
  simp only [neg_neg] at hid
  have hratio : (1 + borellCurve (-ρ)) / (1 + -ρ) < α := by
    rw [← hid, ← heq]
    exact hα
  have hgap : (1 + borellCurve (-ρ)) / 2 < α * ((1 + -ρ) / 2) := by
    have hm := (div_lt_iff₀ (show 0 < 1 + -ρ by linarith)).mp hratio
    linarith
  let S : Set ℝ := Set.Ioo 0 1 ∩
    {t | (1 + borellCurve t) / 2 < α * ((1 + t) / 2)}
  have hopen : IsOpen S := by
    apply isOpen_Ioo.inter
    apply isOpen_lt
    · unfold borellCurve
      fun_prop
    · fun_prop
  have hne : S.Nonempty := ⟨-ρ, ⟨by linarith, by linarith⟩, hgap⟩
  obtain ⟨t, ht⟩ := Rat.denseRange_cast.exists_mem_open hopen hne
  refine ⟨t, ?_, ?_, ht.2⟩
  · exact_mod_cast ht.1.1
  · exact_mod_cast ht.1.2

/-- Final numerical parameter selection in the proof of `thm:main`.
The eps below is used independently for the weighted gap and the unweighting
error. The YES threshold is rational exactly, and the NO threshold is chosen
strictly above the analytic upper bound and below alpha times the YES bound.
This is NOT a hardness theorem or an assumed reduction. -/
theorem exists_main_gap_parameters (α : ℝ) (hα : alphaGW < α) (hα1 : α ≤ 1) :
    ∃ t ε y n : ℚ, 0 < t ∧ t < 1 ∧ 0 < ε ∧
      (ε : ℝ) < ((t : ℝ) - borellCurve t) / 4 ∧
      y = (1 + t) / 2 - 2 * ε ∧ 0 < y ∧ 0 ≤ n ∧
      (1 + borellCurve t) / 2 + 2 * ε < (n : ℝ) ∧
      (n : ℝ) < α * (y : ℝ) := by
  obtain ⟨t, ht, ht1, hgap⟩ := exists_rational_test_correlation α hα
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have hαpos : 0 < α := lt_trans alphaGW_pos hα
  have hb : 0 ≤ borellCurve t := by
    unfold borellCurve
    exact mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr htR.le)
  have htb : borellCurve t < (t : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hα1 (show 0 ≤ (1 + (t : ℝ)) / 2 by positivity)
    linarith
  let d : ℝ := α * ((1 + (t : ℝ)) / 2) - (1 + borellCurve t) / 2
  have hd : 0 < d := sub_pos.mpr hgap
  obtain ⟨ε, hε0, hε⟩ := exists_rat_btwn
    (show (0 : ℝ) < min (((t : ℝ) - borellCurve t) / 4) (d / 4) by
      exact lt_min (by linarith) (by positivity))
  have hεr : 0 < ε := by exact_mod_cast hε0
  have hεb : (ε : ℝ) < ((t : ℝ) - borellCurve t) / 4 := lt_of_lt_of_le hε (min_le_left _ _)
  have hεd : (ε : ℝ) < d / 4 := lt_of_lt_of_le hε (min_le_right _ _)
  let y : ℚ := (1 + t) / 2 - 2 * ε
  have hy : (y : ℝ) = (1 + (t : ℝ)) / 2 - 2 * ε := by
    simp [y]
  have hstrict : (1 + borellCurve t) / 2 + 2 * ε < α * (y : ℝ) := by
    rw [hy]
    dsimp [d] at hεd
    nlinarith
  have hypos : 0 < y := by
    have : 0 < (y : ℝ) := by
      have hprod : 0 < α * (y : ℝ) := by linarith
      exact (mul_pos_iff.mp hprod).elim (fun h => h.2) (fun h => False.elim ((not_lt.mpr hαpos.le) h.1))
    exact_mod_cast this
  obtain ⟨n, hnlo, hnhi⟩ := exists_rat_btwn hstrict
  have hn : 0 ≤ n := by
    have : 0 ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  exact ⟨t, ε, y, n, ht, ht1, hεr, hεb, rfl, hypos, hn, hnlo, hnhi⟩

end OptimalMaxCut

end -- noncomputable Walsh/analytic section

end OAISrc

end

-- Polynomial.lean
section

namespace OAISrc

noncomputable section
namespace OptimalMaxCut.BooleanFourthMoment
open scoped BigOperators
open Finset MaxCutGames.Foundations.Hastad

 theorem sum_cube_succ {n : ℕ} (F : Cube (Fin (n + 1)) → ℝ) :
    ∑ x, F x = ∑ b : Bool, ∑ y : Cube (Fin n), F (Fin.cons b y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
  exact Fintype.sum_prod_type _

 theorem expect_cube_succ {n : ℕ} (F : Cube (Fin (n + 1)) → ℝ) :
    (𝔼 x, F x) = 𝔼 b : Bool, 𝔼 y : Cube (Fin n), F (Fin.cons b y) := by
  calc
    _ = 𝔼 p : Bool × Cube (Fin n), F (Fin.cons p.1 p.2) :=
      (Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) _ F (fun _ => rfl)).symm
    _ = _ := by rw [← Finset.univ_product_univ, Finset.expect_product]

 theorem expect_bool (F : Bool → ℝ) : (𝔼 b, F b) = (F false + F true) / 2 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [add_comm]

noncomputable def polynomial {I : Type*} [Fintype I] [DecidableEq I]
    (c : Cube I → ℝ) (x : Cube I) : ℝ := ∑ s, c s * walsh s x

noncomputable def energy {I : Type*} [Fintype I] [DecidableEq I]
    (c : Cube I → ℝ) : ℝ :=
  ∑ s, (∏ i, if s i then (3 : ℝ) else 1) * c s ^ 2

 theorem energy_nonneg {I : Type*} [Fintype I] [DecidableEq I] (c : Cube I → ℝ) :
    0 ≤ energy c := by
  apply Finset.sum_nonneg
  intro s _
  apply mul_nonneg _ (sq_nonneg _)
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> norm_num

 theorem walsh_cons {n : ℕ} (s x : Cube (Fin n)) (a b : Bool) :
    walsh (Fin.cons a s) (Fin.cons b x) = (if a then bitSign b else 1) * walsh s x := by
  cases a <;> simp [walsh, Fin.prod_univ_succ, bitSign]

 theorem polynomial_cons {n : ℕ} (c : Cube (Fin (n + 1)) → ℝ) (x : Cube (Fin n)) (b : Bool) :
    polynomial c (Fin.cons b x) = polynomial (fun s => c (Fin.cons false s)) x +
      bitSign b * polynomial (fun s => c (Fin.cons true s)) x := by
  unfold polynomial
  rw [sum_cube_succ, Fintype.sum_bool]
  simp only [walsh_cons, Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [Finset.mul_sum, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  ring

 theorem energy_cons {n : ℕ} (c : Cube (Fin (n + 1)) → ℝ) :
    energy c = energy (fun s => c (Fin.cons false s)) +
      3 * energy (fun s => c (Fin.cons true s)) := by
  unfold energy
  rw [sum_cube_succ, Fintype.sum_bool]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ↓reduceIte,
    one_mul, mul_assoc]
  rw [← Finset.mul_sum]
  ring

 theorem fourth_moment_cons {n : ℕ} (c : Cube (Fin (n + 1)) → ℝ) :
    (𝔼 x, polynomial c x ^ 4) =
      (𝔼 x, polynomial (fun s => c (Fin.cons false s)) x ^ 4) +
      6 * (𝔼 x, polynomial (fun s => c (Fin.cons false s)) x ^ 2 *
        polynomial (fun s => c (Fin.cons true s)) x ^ 2) +
      (𝔼 x, polynomial (fun s => c (Fin.cons true s)) x ^ 4) := by
  rw [expect_cube_succ, Finset.expect_comm]
  simp_rw [expect_bool]
  simp only [polynomial_cons, bitSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
  simp_rw [show ∀ a b : ℝ, ((a + b) ^ 4 + (a + -b) ^ 4) / 2 = a ^ 4 + 6 * (a ^ 2 * b ^ 2) + b ^ 4 by
    intro a b; ring]
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, ← Finset.mul_expect]

 theorem fourth_moment_bound (n : ℕ) (c : Cube (Fin n) → ℝ) :
    (𝔼 x, polynomial c x ^ 4) ≤ energy c ^ 2 := by
  induction n with
  | zero => simp [polynomial, energy, walsh]; exact le_of_eq (by ring)
  | succ n ih =>
    let c₀ : Cube (Fin n) → ℝ := fun s => c (Fin.cons false s)
    let c₁ : Cube (Fin n) → ℝ := fun s => c (Fin.cons true s)
    have h₀ := ih c₀
    have h₁ := ih c₁
    have he₀ := energy_nonneg c₀
    have he₁ := energy_nonneg c₁
    have hm₀ : 0 ≤ 𝔼 x, polynomial c₀ x ^ 4 := by positivity
    have hm₁ : 0 ≤ 𝔼 x, polynomial c₁ x ^ 4 := by positivity
    have hc := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
      (fun x => polynomial c₀ x ^ 2) (fun x => polynomial c₁ x ^ 2)
    simp only [← pow_mul, Nat.reduceMul] at hc
    have hc' : (𝔼 x, polynomial c₀ x ^ 2 * polynomial c₁ x ^ 2) ^ 2 ≤
        (energy c₀ * energy c₁) ^ 2 := by
      calc _ ≤ _ := hc
           _ ≤ energy c₀ ^ 2 * energy c₁ ^ 2 := mul_le_mul h₀ h₁ hm₁ (sq_nonneg _)
           _ = _ := by ring
    have hc'' : (𝔼 x, polynomial c₀ x ^ 2 * polynomial c₁ x ^ 2) ≤ energy c₀ * energy c₁ :=
      (sq_le_sq₀ (by positivity) (mul_nonneg he₀ he₁)).mp hc'
    rw [fourth_moment_cons, energy_cons]
    change (𝔼 x, polynomial c₀ x ^ 4) +
      6 * (𝔼 x, polynomial c₀ x ^ 2 * polynomial c₁ x ^ 2) +
      (𝔼 x, polynomial c₁ x ^ 4) ≤ (energy c₀ + 3 * energy c₁) ^ 2
    nlinarith [sq_nonneg (energy c₁)]

 theorem weight_eq_degree {I : Type*} [Fintype I] [DecidableEq I] (s : Cube I) :
    (∏ i, if s i then (3 : ℝ) else 1) = 3 ^ Analytic.degree s := by
  simp [Finset.prod_ite, Analytic.degree]

 theorem energy_truncated {I : Type*} [Fintype I] [DecidableEq I]
    (K : ℕ) (c : Cube I → ℝ) (hc : ∀ s, K < Analytic.degree s → c s = 0) :
    energy c ≤ 3 ^ K * ∑ s, c s ^ 2 := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [weight_eq_degree]
  by_cases hs : Analytic.degree s ≤ K
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (sq_nonneg _)
  · rw [hc s (lt_of_not_ge hs)]; simp

 theorem coefficient_polynomial {I : Type*} [Fintype I] [DecidableEq I]
    (c : Cube I → ℝ) (a : Cube I) : coefficient (polynomial c) a = c a := by
  unfold coefficient polynomial
  simp only [Finset.sum_mul]
  rw [Finset.expect_sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_expect, walsh_orthogonality]
  simp

 theorem polynomial_second_moment {I : Type*} [Fintype I] [DecidableEq I] (c : Cube I → ℝ) :
    (𝔼 x, polynomial c x ^ 2) = ∑ s, c s ^ 2 := by
  rw [← walsh_parseval]
  simp only [coefficient_polynomial]

 theorem degree_fourth_moment_bound {n K : ℕ} (c : Cube (Fin n) → ℝ)
    (hc : ∀ s, K < Analytic.degree s → c s = 0) :
    (𝔼 x, polynomial c x ^ 4) ≤ (3 ^ K * (𝔼 x, polynomial c x ^ 2)) ^ 2 := by
  rw [polynomial_second_moment]
  exact (fourth_moment_bound n c).trans
    ((sq_le_sq₀ (energy_nonneg c) (by positivity)).mpr (energy_truncated K c hc))

 theorem degree_third_moment_bound {n K : ℕ} (c : Cube (Fin n) → ℝ)
    (hc : ∀ s, K < Analytic.degree s → c s = 0) {τ : ℝ} (hτ : 0 ≤ τ)
    (hsmall : (𝔼 x, polynomial c x ^ 2) ≤ τ ^ 2) :
    (𝔼 x, |polynomial c x| ^ 3) ≤ 3 ^ K * τ * (𝔼 x, polynomial c x ^ 2) := by
  have hsecond : 0 ≤ 𝔼 x, polynomial c x ^ 2 := by positivity
  have hfourth := degree_fourth_moment_bound c hc
  have hCS := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => |polynomial c x|) (fun x => polynomial c x ^ 2)
  have hp (a : ℝ) : |a| * a ^ 2 = |a| ^ 3 := by rw [← sq_abs]; ring
  simp_rw [hp, sq_abs, ← pow_mul, Nat.reduceMul] at hCS
  have hbound : (𝔼 x, |polynomial c x| ^ 3) ^ 2 ≤
      (3 ^ K * τ * (𝔼 x, polynomial c x ^ 2)) ^ 2 := by
    calc
      _ ≤ (𝔼 x, polynomial c x ^ 2) * (𝔼 x, polynomial c x ^ 4) := hCS
      _ ≤ (𝔼 x, polynomial c x ^ 2) * (3 ^ K * (𝔼 x, polynomial c x ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hfourth hsecond
      _ = (3 ^ K * (𝔼 x, polynomial c x ^ 2)) ^ 2 * (𝔼 x, polynomial c x ^ 2) := by ring
      _ ≤ (3 ^ K * (𝔼 x, polynomial c x ^ 2)) ^ 2 * τ ^ 2 :=
        mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
      _ = _ := by ring
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hbound

 theorem walsh_flip {I : Type*} [Fintype I] [DecidableEq I]
    (s x : Cube I) (i : I) :
    walsh s (Function.update x i (!x i)) = (if s i then -1 else 1) * walsh s x := by
  classical
  have hp (j : I) : bitSign (s j && Function.update x i (!x i) j) =
      (if j = i then (if s i then (-1 : ℝ) else 1) else 1) * bitSign (s j && x j) := by
    by_cases h : j = i
    · subst j; cases s i <;> cases x i <;> simp [bitSign]
    · simp [h]
  simp only [walsh, hp, Finset.prod_mul_distrib]
  simp

noncomputable def discreteDiff {I : Type*} [Fintype I] [DecidableEq I]
    (f : Cube I → ℝ) (i : I) (x : Cube I) : ℝ := (f x - f (Function.update x i (!x i))) / 2

 theorem polynomial_diff {I : Type*} [Fintype I] [DecidableEq I]
    (c : Cube I → ℝ) (i : I) :
    discreteDiff (polynomial c) i = polynomial (fun s => if s i then c s else 0) := by
  funext x
  simp only [discreteDiff, polynomial, walsh_flip, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  cases s i <;> simp

 theorem total_diff_second {I : Type*} [Fintype I] [DecidableEq I]
    (c : Cube I → ℝ) :
    (∑ i, 𝔼 x, discreteDiff (polynomial c) i x ^ 2) =
      ∑ s, (Analytic.degree s : ℝ) * c s ^ 2 := by
  simp only [polynomial_diff, polynomial_second_moment]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp only [ite_pow, zero_pow (by omega : 2 ≠ 0)]
  rw [← Finset.sum_filter]
  simp [Analytic.degree]

 theorem total_diff_second_truncated {I : Type*} [Fintype I] [DecidableEq I]
    (K : ℕ) (c : Cube I → ℝ) (hc : ∀ s, K < Analytic.degree s → c s = 0) :
    (∑ i, 𝔼 x, discreteDiff (polynomial c) i x ^ 2) ≤
      K * (𝔼 x, polynomial c x ^ 2) := by
  rw [total_diff_second, polynomial_second_moment, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : Analytic.degree s ≤ K
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg _)
  · rw [hc s (lt_of_not_ge hs)]; simp

 theorem total_diff_third_truncated {n K : ℕ} (c : Cube (Fin n) → ℝ)
    (hc : ∀ s, K < Analytic.degree s → c s = 0) {τ : ℝ} (hτ : 0 ≤ τ)
    (hsmall : ∀ i, (𝔼 x, discreteDiff (polynomial c) i x ^ 2) ≤ τ ^ 2) :
    (∑ i, 𝔼 x, |discreteDiff (polynomial c) i x| ^ 3) ≤
      3 ^ K * τ * K * (𝔼 x, polynomial c x ^ 2) := by
  calc
    _ ≤ ∑ i, 3 ^ K * τ * (𝔼 x, discreteDiff (polynomial c) i x ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := hsmall i
      rw [polynomial_diff] at hi ⊢
      exact degree_third_moment_bound _ (fun s hs => by rw [hc s hs]; split_ifs <;> rfl)
        hτ hi
    _ = 3 ^ K * τ * (∑ i, 𝔼 x, discreteDiff (polynomial c) i x ^ 2) := by rw [Finset.mul_sum]
    _ ≤ 3 ^ K * τ * (K * (𝔼 x, polynomial c x ^ 2)) :=
      mul_le_mul_of_nonneg_left (total_diff_second_truncated K c hc) (by positivity)
    _ = _ := by ring

end OptimalMaxCut.BooleanFourthMoment

end

end OAISrc

end

-- Density.lean
section

namespace OAISrc

noncomputable section
namespace OptimalMaxCut.GaussianBellman

open scoped Real Topology NNReal ContDiff
open Set Filter MeasureTheory
open ProbabilityTheory

noncomputable def density (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

noncomputable def cdf (x : ℝ) : ℝ := (1 / 2 : ℝ) + ∫ t in (0 : ℝ)..x, density t

 theorem density_pos (x : ℝ) : 0 < density x := gaussianPDFReal_pos 0 1 x (by norm_num)
 theorem density_nonneg (x : ℝ) : 0 ≤ density x := (density_pos x).le
 theorem density_continuous : Continuous density := by
  unfold density gaussianPDFReal
  fun_prop

 theorem density_integrable : Integrable density := integrable_gaussianPDFReal 0 1

 theorem density_neg (x : ℝ) : density (-x) = density x := by
  simp [density, gaussianPDFReal]

 theorem density_deriv (x : ℝ) : HasDerivAt density (-x * density x) x := by
  unfold density gaussianPDFReal
  convert (HasDerivAt.const_mul (√(2 * Real.pi * (1 : ℝ≥0) : ℝ))⁻¹
    (((hasDerivAt_id x).pow 2).neg.div_const (2 * (1 : ℝ≥0))).exp) using 1 <;>
    norm_num
  all_goals first | rfl | ring

 theorem cdf_deriv (x : ℝ) : HasDerivAt cdf (density x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (density_continuous.intervalIntegrable 0 x)
    density_continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    density_continuous.continuousAt
  -- v4.33.1 compat: `convert ... using 1` leaves an instance goal here.
  exact h.const_add (1 / 2 : ℝ)

 theorem cdf_continuous : Continuous cdf := continuous_iff_continuousAt.mpr
  (fun x => (cdf_deriv x).continuousAt)

 theorem cdf_strictMono : StrictMono cdf := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(cdf_deriv x).deriv]
  exact density_pos x

@[simp] theorem cdf_zero : cdf 0 = 1 / 2 := by simp [cdf]

 theorem integral_density : ∫ x, density x = 1 :=
  integral_gaussianPDFReal_eq_one 0 (by norm_num : (1 : ℝ≥0) ≠ 0)

 theorem half_integral : ∫ x in Iic (0 : ℝ), density x = 1 / 2 := by
  have he : (∫ x in Iic (0 : ℝ), density x) = ∫ x in Ioi (0 : ℝ), density x := by
    simpa only [density_neg, neg_zero] using integral_comp_neg_Iic 0 density
  have h := intervalIntegral.integral_Iic_add_Ioi (b := 0)
    density_integrable.integrableOn density_integrable.integrableOn
  rw [integral_density, ← he] at h
  linarith

 theorem cdf_eq_integral (x : ℝ) : cdf x = ∫ t in Iic x, density t := by
  have h := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := x)
    density_integrable.integrableOn density_integrable.integrableOn
  rw [half_integral] at h
  unfold cdf
  linarith

 theorem cdf_mem_Ioo (x : ℝ) : cdf x ∈ Ioo (0 : ℝ) 1 := by
  have h0 (y : ℝ) : 0 ≤ cdf y := by
    rw [cdf_eq_integral]
    exact integral_nonneg density_nonneg
  have h1 (y : ℝ) : cdf y ≤ 1 := by
    rw [cdf_eq_integral]
    have h := intervalIntegral.integral_Iic_add_Ioi (b := y)
      density_integrable.integrableOn density_integrable.integrableOn
    rw [integral_density] at h
    have hn : 0 ≤ ∫ t in Ioi y, density t := integral_nonneg density_nonneg
    linarith
  exact ⟨(h0 (x - 1)).trans_lt (cdf_strictMono (by linarith)),
    (cdf_strictMono (show x < x + 1 by linarith)).trans_le (h1 (x + 1))⟩

 theorem cdf_neg (x : ℝ) : cdf (-x) = 1 - cdf x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) density
  simp only [density_neg, neg_zero] at h
  have h' : (∫ t in (0 : ℝ)..-x, density t) = -(∫ t in (0 : ℝ)..x, density t) := by
    rw [intervalIntegral.integral_symm, ← h]
  dsimp [cdf]
  rw [h']
  ring

 theorem cdf_tendsto_atBot : Tendsto cdf atBot (𝓝 0) := by
  convert (tendsto_integral_Iic_zero (f := density) (μ := volume) tendsto_id) using 1
  funext x
  exact cdf_eq_integral x

 theorem cdf_tendsto_atTop : Tendsto cdf atTop (𝓝 1) := by
  have h := cdf_tendsto_atBot.comp tendsto_neg_atTop_atBot
  have h' := h.const_sub 1
  simpa only [Function.comp_def, cdf_neg, sub_sub_cancel, sub_zero] using h'

 theorem cdf_range : range cdf = Ioo (0 : ℝ) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩; exact cdf_mem_Ioo x
  · have h := isPreconnected_univ.intermediate_value_Ioo
      (l₁ := atBot) (l₂ := atTop) (by simp) (by simp)
      cdf_continuous.continuousOn cdf_tendsto_atBot cdf_tendsto_atTop
    simpa only [image_univ] using h

noncomputable def quantile : ℝ → ℝ := Function.invFun cdf

@[simp] theorem quantile_cdf (x : ℝ) : quantile (cdf x) = x :=
  Function.leftInverse_invFun cdf_strictMono.injective x

 theorem cdf_quantile {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : cdf (quantile x) = x := by
  obtain ⟨y, rfl⟩ : x ∈ range cdf := cdf_range.symm ▸ hx
  exact congrArg cdf (quantile_cdf y)

 theorem quantile_strictMonoOn : StrictMonoOn quantile (Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  apply cdf_strictMono.lt_iff_lt.mp
  rwa [cdf_quantile ha, cdf_quantile hb]

 theorem quantile_image : quantile '' Ioo (0 : ℝ) 1 = univ := by
  apply eq_univ_of_forall
  intro x
  exact ⟨cdf x, cdf_mem_Ioo x, quantile_cdf x⟩

 theorem quantile_continuousAt {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt quantile x := by
  apply quantile_strictMonoOn.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hx)
  rw [quantile_image]
  exact univ_mem

 theorem quantile_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt quantile (density (quantile x))⁻¹ x := by
  apply HasDerivAt.of_local_left_inverse (quantile_continuousAt hx)
    (cdf_deriv (quantile x)) (ne_of_gt (density_pos _))
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact cdf_quantile hy

@[simp] theorem quantile_half : quantile (1 / 2) = 0 := by
  simpa only [cdf_zero] using quantile_cdf 0

/-- Differentiation under a finite integral using the actual compact uniform
bound, to be applied to the Plackett integrand below. -/
 theorem integral_hasDerivAt_compact {F F' : ℝ → ℝ → ℝ} {a b u v x : ℝ}
    (hx : x ∈ Ioo u v) (hab : a ≤ b)
    (hc : ContinuousOn (Function.uncurry F) (Icc u v ×ˢ Icc a b))
    (hc' : ContinuousOn (Function.uncurry F') (Icc u v ×ˢ Icc a b))
    (hd : ∀ z ∈ Icc u v, ∀ t ∈ Icc a b, HasDerivAt (F · t) (F' z t) z) :
    HasDerivAt (fun z => ∫ t in a..b, F z t) (∫ t in a..b, F' x t) x := by
  have section_cont {H : ℝ → ℝ → ℝ}
      (hh : ContinuousOn (Function.uncurry H) (Icc u v ×ˢ Icc a b))
      {z : ℝ} (hz : z ∈ Icc u v) : ContinuousOn (H z) (Icc a b) := by
    exact hh.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hz, ht⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc'
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc a b)) (F := F) (F' := F') (bound := fun _ => C)
    (Icc_mem_nhds hx.1 hx.2)
    (show ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (F z) (volume.restrict (Ioc a b)) from by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz
      exact ((section_cont hc hz).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (((section_cont hc ⟨hx.1.le, hx.2.le⟩).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (((section_cont hc' ⟨hx.1.le, hx.2.le⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc)
    (show ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ z ∈ Icc u v, ‖F' z t‖ ≤ C from by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
      exact hC (z, t) ⟨hz, Ioc_subset_Icc_self ht⟩)
    (integrable_const C)
    (show ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ z ∈ Icc u v,
      HasDerivAt (F · t) (F' z t) z from by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
      exact hd z hz t (Ioc_subset_Icc_self ht))
  simpa only [intervalIntegral.integral_of_le hab] using h.2

noncomputable def sigma (t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2)
noncomputable def conditionalArg (t u v : ℝ) : ℝ := (v - t * u) / sigma t
noncomputable def plackett (t u v : ℝ) : ℝ :=
  density u * density (conditionalArg t u v) / sigma t
noncomputable def kernel (t x y : ℝ) : ℝ :=
  x * y + ∫ r in (0 : ℝ)..t, plackett r (quantile x) (quantile y)

 theorem sigma_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < sigma t := by
  apply Real.sqrt_pos.mpr
  nlinarith [ht.1, ht.2]

 theorem sigma_sq {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : (sigma t) ^ 2 = 1 - t ^ 2 := by
  apply Real.sq_sqrt
  nlinarith [ht.1, ht.2]

 theorem sigma_continuous : Continuous sigma := by unfold sigma; fun_prop

 theorem sigma_deriv {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt sigma (-t / sigma t) t := by
  have h := ((hasDerivAt_id t).pow 2).const_sub 1
  convert h.sqrt (ne_of_gt (show 0 < 1 - t ^ 2 by nlinarith [ht.1, ht.2])) using 1 <;>
    first | rfl | (dsimp [sigma]; ring)

 theorem plackett_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (u v : ℝ) :
    0 < plackett t u v := div_pos (mul_pos (density_pos _) (density_pos _)) (sigma_pos ht)

 theorem conditionalArg_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => conditionalArg p.1 p.2.1 p.2.2)
      {p | p.1 ∈ Ioo (-1 : ℝ) 1} := by
  unfold conditionalArg
  exact ((continuous_snd.snd.sub (continuous_fst.mul continuous_snd.fst)).continuousOn).div
    (sigma_continuous.comp continuous_fst).continuousOn (fun p hp => ne_of_gt (sigma_pos hp))

 theorem plackett_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => plackett p.1 p.2.1 p.2.2)
      {p | p.1 ∈ Ioo (-1 : ℝ) 1} := by
  unfold plackett
  exact ((density_continuous.comp continuous_snd.fst).continuousOn.mul
    (density_continuous.comp_continuousOn conditionalArg_continuousOn)).div
    (sigma_continuous.comp continuous_fst).continuousOn (fun p hp => ne_of_gt (sigma_pos hp))

 theorem kernel_ge_product {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x y : ℝ) :
    x * y ≤ kernel t x y := by
  have h : 0 ≤ ∫ r in (0 : ℝ)..t, plackett r (quantile x) (quantile y) := by
    apply intervalIntegral.integral_nonneg ht.1
    intro r hr
    exact (plackett_pos ⟨by linarith [hr.1], hr.2.trans_lt ht.2⟩ _ _).le
  exact le_add_of_nonneg_right h

 theorem density_mul (u v : ℝ) : density u * density v =
    density 0 ^ 2 * Real.exp (-u ^ 2 / 2 + -v ^ 2 / 2) := by
  simp only [density, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero, Real.exp_add]
  ring

 theorem density_zero_sq : density 0 ^ 2 = (2 * Real.pi)⁻¹ := by
  have h : (Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  simp only [density, gaussianPDFReal, NNReal.coe_one, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
    neg_zero, zero_div, Real.exp_zero, mul_one, inv_pow, h]

 theorem plackett_symm {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (u v : ℝ) :
    plackett t u v = plackett t v u := by
  have hn := ne_of_gt (sigma_pos ht)
  have he : -u ^ 2 / 2 + -(conditionalArg t u v) ^ 2 / 2 =
      -v ^ 2 / 2 + -(conditionalArg t v u) ^ 2 / 2 := by
    unfold conditionalArg
    calc
      _ = -(u ^ 2 * sigma t ^ 2 + (v - t * u) ^ 2) / (2 * sigma t ^ 2) := by
        field_simp; ring
      _ = -(v ^ 2 * sigma t ^ 2 + (u - t * v) ^ 2) / (2 * sigma t ^ 2) := by
        rw [sigma_sq ht]; ring
      _ = _ := by field_simp; ring
  unfold plackett
  rw [density_mul, density_mul, he]

 theorem kernel_symm {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x y : ℝ) :
    kernel t x y = kernel t y x := by
  unfold kernel
  rw [mul_comm x y]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  exact plackett_symm ⟨by linarith [hr.1], hr.2.trans_lt ht.2⟩ _ _

 theorem kernel_half {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    kernel t (1 / 2) (1 / 2) = 1 / 4 + Real.arcsin t / (2 * Real.pi) := by
  have hi : IntervalIntegrable (fun r => 1 / sigma r) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div sigma_continuous.continuousOn (fun r hr => by
      rw [uIcc_of_le ht.1] at hr
      exact ne_of_gt (sigma_pos ⟨by linarith [hr.1], hr.2.trans_lt ht.2⟩))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f := Real.arcsin) (f' := fun r => 1 / sigma r)
    (fun r hr => by
      rw [uIcc_of_le ht.1] at hr
      exact Real.hasDerivAt_arcsin (by linarith [hr.1]) (ne_of_lt (hr.2.trans_lt ht.2))) hi
  simp only [kernel, quantile_half, plackett, conditionalArg, mul_zero, sub_zero, zero_div,
    ← pow_two, density_zero_sq]
  simp only [div_eq_mul_inv, one_mul, intervalIntegral.integral_const_mul] at h ⊢
  rw [h, Real.arcsin_zero, sub_zero]
  ring

 theorem conditionalArg_deriv_u (t u v : ℝ) :
    HasDerivAt (fun z => conditionalArg t z v) (-t / sigma t) u := by
  convert (((hasDerivAt_id u).const_mul t).const_sub v).div_const (sigma t) using 1 <;>
    first | rfl | simp

 theorem conditionalArg_deriv_v (t u v : ℝ) :
    HasDerivAt (conditionalArg t u) (1 / sigma t) v := by
  -- v4.33.1 compat: `convert ... using 1` leaves an instance goal here.
  exact ((hasDerivAt_id v).sub_const (t * u)).div_const (sigma t)

 theorem conditionalArg_deriv_t {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (u v : ℝ) :
    HasDerivAt (fun r => conditionalArg r u v) ((t * v - u) / sigma t ^ 3) t := by
  have hn := ne_of_gt (sigma_pos ht)
  have he : ((-u) * sigma t - (v - t * u) * (-t / sigma t)) / sigma t ^ 2 =
      (t * v - u) / sigma t ^ 3 := by
    field_simp
    rw [sigma_sq ht]
    ring
  convert (((hasDerivAt_id t).mul_const u).const_sub v).div (sigma_deriv ht) hn using 1 <;> try rfl
  simpa only [id_eq, one_mul] using he.symm

 theorem plackett_deriv_u {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (u v : ℝ) :
    HasDerivAt (fun z => plackett t z v)
      (density u * density (conditionalArg t u v) * (t * v - u) / sigma t ^ 3) u := by
  have hn := ne_of_gt (sigma_pos ht)
  have hd := ((density_deriv u).mul
    ((density_deriv (conditionalArg t u v)).comp u (conditionalArg_deriv_u t u v))).div_const
      (sigma t)
  convert hd using 1 <;> try rfl
  dsimp only [Function.comp_apply]
  unfold conditionalArg
  field_simp
  rw [sigma_sq ht]
  ring

 theorem plackett_quantile_deriv_x {t x : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun z => plackett t (quantile z) (quantile y))
      (density (conditionalArg t (quantile x) (quantile y)) *
        (t * quantile y - quantile x) / sigma t ^ 3) x := by
  convert (plackett_deriv_u ht (quantile x) (quantile y)).comp x (quantile_deriv hx) using 1 <;> try rfl
  field_simp [ne_of_gt (density_pos (quantile x))]

 theorem conditionalCDF_deriv_t {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (u v : ℝ) :
    HasDerivAt (fun r => cdf (conditionalArg r u v))
      (density (conditionalArg t u v) * (t * v - u) / sigma t ^ 3) t := by
  convert (cdf_deriv (conditionalArg t u v)).comp t (conditionalArg_deriv_t ht u v) using 1 <;> try rfl
  ring

noncomputable def flux (t u v : ℝ) : ℝ :=
  density (conditionalArg t u v) * (t * v - u) / sigma t ^ 3

 theorem flux_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => flux p.1 p.2.1 p.2.2)
      {p | p.1 ∈ Ioo (-1 : ℝ) 1} := by
  unfold flux
  exact ((density_continuous.comp_continuousOn conditionalArg_continuousOn).mul
    ((continuous_fst.mul continuous_snd.snd).sub continuous_snd.fst).continuousOn).div
    ((sigma_continuous.comp continuous_fst).pow 3).continuousOn
    (fun p hp => pow_ne_zero _ (ne_of_gt (sigma_pos hp)))

 theorem quantile_continuousOn : ContinuousOn quantile (Ioo (0 : ℝ) 1) :=
  fun _ hx => (quantile_continuousAt hx).continuousWithinAt

 theorem kernel_deriv_x {t x y : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun z => kernel t z y) (cdf (conditionalArg t (quantile x) (quantile y))) x := by
  let u := x / 2
  let v := (x + 1) / 2
  have huxv : x ∈ Ioo u v := by dsimp [u, v]; constructor <;> linarith [hx.1, hx.2]
  have huv : Icc u v ⊆ Ioo (0 : ℝ) 1 := by
    intro z hz; dsimp [u, v] at hz; constructor <;> linarith [hx.1, hx.2, hz.1, hz.2]
  have hrt : Icc (0 : ℝ) t ⊆ Ioo (-1 : ℝ) 1 := by
    intro r hr; exact ⟨by linarith [hr.1], hr.2.trans_lt ht.2⟩
  have hm : ContinuousOn (fun p : ℝ × ℝ => (p.2, quantile p.1, quantile y))
      (Icc u v ×ˢ Icc (0 : ℝ) t) := by
    apply continuous_snd.continuousOn.prodMk
    exact (quantile_continuousOn.comp continuous_fst.continuousOn
      (fun p hp => huv hp.1)).prodMk continuousOn_const
  have hc := plackett_continuousOn.comp hm (fun p hp => hrt hp.2)
  have hc' := flux_continuousOn.comp hm (fun p hp => hrt hp.2)
  have hd := integral_hasDerivAt_compact (F := fun z r => plackett r (quantile z) (quantile y))
    (F' := fun z r => flux r (quantile z) (quantile y)) huxv ht.1 hc hc'
    (fun z hz r hr => plackett_quantile_deriv_x (hrt hr) (huv hz) y)
  have hint : (∫ r in (0 : ℝ)..t, flux r (quantile x) (quantile y)) =
      cdf (conditionalArg t (quantile x) (quantile y)) - y := by
    have hfc : ContinuousOn (fun r => flux r (quantile x) (quantile y)) (uIcc 0 t) := by
      apply flux_continuousOn.comp
        (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
      intro r hr
      rw [uIcc_of_le ht.1] at hr
      exact hrt hr
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun r hr => conditionalCDF_deriv_t (hrt (by rwa [uIcc_of_le ht.1] at hr))
        (quantile x) (quantile y)) hfc.intervalIntegrable
    simpa only [flux, conditionalArg, sigma, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
      Real.sqrt_one, zero_mul, div_one, cdf_quantile hy] using hh
  convert ((hasDerivAt_id x).mul_const y).add hd using 1 <;> try rfl
  simp only [one_mul]
  rw [hint]
  ring

 theorem kernel_deriv_y {t x y : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (kernel t x) (cdf (conditionalArg t (quantile y) (quantile x))) y := by
  have h := kernel_deriv_x ht hy hx
  have he : (fun z => kernel t z x) = kernel t x := by
    funext z; exact kernel_symm ht z x
  rwa [he] at h

noncomputable def kernelX (t x y : ℝ) : ℝ := cdf (conditionalArg t (quantile x) (quantile y))
noncomputable def kernelXX (t x y : ℝ) : ℝ :=
  -t * plackett t (quantile x) (quantile y) / density (quantile x) ^ 2
noncomputable def kernelXY (t x y : ℝ) : ℝ :=
  plackett t (quantile x) (quantile y) / (density (quantile x) * density (quantile y))

 theorem kernelX_deriv_x {t x y : ℝ} (_ht : t ∈ Ico (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun z => kernelX t z y) (kernelXX t x y) x := by
  have h := (cdf_deriv (conditionalArg t (quantile x) (quantile y))).comp x
    ((conditionalArg_deriv_u t (quantile x) (quantile y)).comp x (quantile_deriv hx))
  convert h using 1 <;> try rfl
  unfold kernelXX plackett
  field_simp [ne_of_gt (density_pos (quantile x))]

 theorem kernelX_deriv_y {t x y : ℝ} (_ht : t ∈ Ico (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (kernelX t x) (kernelXY t x y) y := by
  have h := (cdf_deriv (conditionalArg t (quantile x) (quantile y))).comp y
    ((conditionalArg_deriv_v t (quantile x) (quantile y)).comp y (quantile_deriv hy))
  convert h using 1 <;> try rfl
  unfold kernelXY plackett
  field_simp [ne_of_gt (density_pos (quantile x)), ne_of_gt (density_pos (quantile y))]

 theorem kernel_weighted_hessian {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x y a b : ℝ) :
    kernelXX t x y * a ^ 2 + 2 * t * kernelXY t x y * a * b + kernelXX t y x * b ^ 2 =
      -t * plackett t (quantile x) (quantile y) *
        (a / density (quantile x) - b / density (quantile y)) ^ 2 := by
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  unfold kernelXX kernelXY
  rw [plackett_symm ht' (quantile y) (quantile x)]
  field_simp [ne_of_gt (density_pos (quantile x)), ne_of_gt (density_pos (quantile y))]
  ring

 theorem kernel_weighted_hessian_nonpos {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x y a b : ℝ) :
    kernelXX t x y * a ^ 2 + 2 * t * kernelXY t x y * a * b + kernelXX t y x * b ^ 2 ≤ 0 := by
  rw [kernel_weighted_hessian ht]
  apply mul_nonpos_of_nonpos_of_nonneg
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.1])
      (plackett_pos ⟨by linarith [ht.1], ht.2⟩ _ _).le
  · exact sq_nonneg _

 theorem density_contDiff (n : ℕ∞ω) : ContDiff ℝ n density := by
  unfold density gaussianPDFReal
  fun_prop

 theorem cdf_contDiff (n : ℕ) : ContDiff ℝ n cdf := by
  cases n with
  | zero => exact contDiff_zero.mpr cdf_continuous
  | succ n =>
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp, contDiff_succ_iff_deriv]
    refine ⟨fun x => (cdf_deriv x).differentiableAt, by simp, ?_⟩
    have he : deriv cdf = density := funext (fun x => (cdf_deriv x).deriv)
    rw [he]
    exact density_contDiff n

 theorem quantile_contDiffOn (n : ℕ) : ContDiffOn ℝ n quantile (Ioo (0 : ℝ) 1) := by
  induction n with
  | zero => exact contDiffOn_zero.mpr quantile_continuousOn
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x hx => (quantile_deriv hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have h : ContDiffOn ℝ n (fun x => (density (quantile x))⁻¹) (Ioo (0 : ℝ) 1) := by
      exact ((density_contDiff n).comp_contDiffOn ih).inv (fun _ _ => ne_of_gt (density_pos _))
    apply h.congr
    intro x hx
    exact (quantile_deriv hx).deriv

 theorem kernelX_contDiffOn {t : ℝ} (n : ℕ) :
    ContDiffOn ℝ n (Function.uncurry (kernelX t)) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  have hx : ContDiffOn ℝ n (fun p : ℝ × ℝ => quantile p.1)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    (quantile_contDiffOn n).comp contDiffOn_fst (fun _ hp => hp.1)
  have hy : ContDiffOn ℝ n (fun p : ℝ × ℝ => quantile p.2)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    (quantile_contDiffOn n).comp contDiffOn_snd (fun _ hp => hp.2)
  exact (cdf_contDiff n).comp_contDiffOn ((hy.sub (contDiffOn_const.mul hx)).div_const (sigma t))

noncomputable def kernelD (t : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  kernelX t p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
  kernelX t p.2 p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ

 theorem kernelD_contDiffOn (t : ℝ) (n : ℕ) :
    ContDiffOn ℝ n (kernelD t) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  have hswap : ContDiffOn ℝ n (fun p : ℝ × ℝ => kernelX t p.2 p.1)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    (kernelX_contDiffOn n).comp (contDiffOn_snd.prodMk contDiffOn_fst)
      (fun _ hp => ⟨hp.2, hp.1⟩)
  exact ((kernelX_contDiffOn n).smul_const _).add (hswap.smul_const _)

 theorem kernel_fderiv {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    HasFDerivAt (Function.uncurry (kernel t)) (kernelD t p) p := by
  have hn := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp
  have hc : ContinuousAt (Function.uncurry (kernelX t)) p :=
    (kernelX_contDiffOn 0).continuousOn.continuousAt hn
  have hswap : ContDiffOn ℝ 0 (fun q : ℝ × ℝ => kernelX t q.2 q.1)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    (kernelX_contDiffOn 0).comp (contDiffOn_snd.prodMk contDiffOn_fst)
      (fun _ hq => ⟨hq.2, hq.1⟩)
  have hcs : ContinuousAt (fun q : ℝ × ℝ => kernelX t q.2 q.1) p :=
    hswap.continuousOn.continuousAt hn
  have hf := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (f := kernel t)
    (f₁ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (kernelX t x y))
    (f₂ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (kernelX t y x))
    (Filter.mem_of_superset hn (fun q hq => (kernel_deriv_x ht hq.1 hq.2).hasFDerivAt))
    (Filter.mem_of_superset hn (fun q hq => (kernel_deriv_y ht hq.1 hq.2).hasFDerivAt))
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp hc)
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp hcs)
  convert hf.hasFDerivAt using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro q
  change kernelX t p.1 p.2 * q.1 + kernelX t p.2 p.1 * q.2 =
    q.1 * kernelX t p.1 p.2 + q.2 * kernelX t p.2 p.1
  ring

 theorem kernel_contDiffOn {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    ContDiffOn ℝ n (Function.uncurry (kernel t)) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  cases n with
  | zero =>
    apply contDiffOn_zero.mpr
    intro p hp
    exact (kernel_fderiv ht hp).continuousAt.continuousWithinAt
  | succ n =>
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioo)]
    refine ⟨fun p hp => (kernel_fderiv ht hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    apply (kernelD_contDiffOn t n).congr
    intro p hp
    exact (kernel_fderiv ht hp).fderiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

 theorem affinePath_deriv (p d : E) (u : ℝ) :
    HasDerivAt (fun v : ℝ => p + v • d) d u := by
  simpa using ((hasDerivAt_id u).smul_const d).const_add p

 theorem affinePath_iterated_two (p d : E) (u : ℝ) :
    iteratedDeriv 2 (fun v : ℝ => p + v • d) u = 0 := by
  rw [iteratedDeriv_const_add (by norm_num),
    iteratedDeriv_smul_const (f := fun v : ℝ => v) (contDiffAt_id : ContDiffAt ℝ 2 _ _)]
  simp [iteratedDeriv_fun_id]

 theorem affinePath_iterated_three (p d : E) (u : ℝ) :
    iteratedDeriv 3 (fun v : ℝ => p + v • d) u = 0 := by
  rw [iteratedDeriv_const_add (by norm_num),
    iteratedDeriv_smul_const (f := fun v : ℝ => v) (contDiffAt_id : ContDiffAt ℝ 3 _ _)]
  simp [iteratedDeriv_fun_id]

 theorem iteratedDeriv_affinePath_two {F : E → ℝ} {p d : E} {u : ℝ}
    (hf : ContDiffAt ℝ 2 F (p + u • d)) :
    iteratedDeriv 2 (fun v : ℝ => F (p + v • d)) u =
      iteratedFDeriv ℝ 2 F (p + u • d) (fun _ => d) := by
  have h := iteratedDeriv_vcomp_two hf
    (show ContDiffAt ℝ 2 (fun v : ℝ => p + v • d) u by fun_prop)
  simpa [Function.comp_def, (affinePath_deriv p d u).deriv,
    affinePath_iterated_two] using h

 theorem iteratedDeriv_affinePath_three {F : E → ℝ} {p d : E} {u : ℝ}
    (hf : ContDiffAt ℝ 3 F (p + u • d)) :
    iteratedDeriv 3 (fun v : ℝ => F (p + v • d)) u =
      iteratedFDeriv ℝ 3 F (p + u • d) (fun _ => d) := by
  have h := iteratedDeriv_vcomp_three hf
    (show ContDiffAt ℝ 3 (fun v : ℝ => p + v • d) u by fun_prop)
  have hz₀ := (iteratedFDeriv ℝ 2 F (p + u • d)).map_coord_zero
    (m := ![0, d]) 0 (by simp)
  have hz₁ := (iteratedFDeriv ℝ 2 F (p + u • d)).map_coord_zero
    (m := ![d, 0]) 1 (by simp)
  simpa [Function.comp_def, (affinePath_deriv p d u).deriv,
    affinePath_iterated_two, affinePath_iterated_three, hz₀, hz₁] using h

 theorem compact_third_derivative_bound {O K : Set E} (hO : IsOpen O)
    (hK : IsCompact K) (hKO : K ⊆ O) {F : E → ℝ} (hf : ContDiffOn ℝ 3 F O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ‖iteratedFDeriv ℝ 3 F p‖ ≤ C := by
  have hc : ContinuousOn (iteratedFDeriv ℝ 3 F) O := by
    apply (hf.continuousOn_iteratedFDerivWithin (by norm_num) hO.uniqueDiffOn).congr
    intro p hp
    exact (iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn
      (hf.contDiffAt (hO.mem_nhds hp)) hp).symm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKO)
  refine ⟨max 0 C, le_max_left _ _, fun p hp => (hC p hp).trans (le_max_right _ _)⟩

 theorem compact_cubic_taylor_bound {O K : Set E} (hO : IsOpen O)
    (hK : IsCompact K) (hcv : Convex ℝ K) (hKO : K ⊆ O)
    {F : E → ℝ} (hf : ContDiffOn ℝ 3 F O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ q ∈ K,
      |F q - F p - fderiv ℝ F p (q - p) -
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 F p (fun _ => q - p)| ≤ C * ‖q - p‖ ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := compact_third_derivative_bound hO hK hKO hf
  refine ⟨C, hC0, ?_⟩
  intro p hp q hq
  let d := q - p
  let g : ℝ → ℝ := fun u => F (p + u • d)
  have hpath (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : p + u • d ∈ K :=
    hcv.add_smul_sub_mem hp hq hu
  have hF (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 3 F (p + u • d) :=
    hf.contDiffAt (hO.mem_nhds (hKO (hpath u hu)))
  have hg (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 3 g u :=
    (hF u hu).comp u (by fun_prop)
  have hthird (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin 3 g (Icc 0 1) u‖ ≤ C * ‖d‖ ^ 3 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) (hg u hu) hu]
    change ‖iteratedDeriv 3 (fun v => F (p + v • d)) u‖ ≤ _
    rw [iteratedDeriv_affinePath_three (hF u hu)]
    simpa using (iteratedFDeriv ℝ 3 F (p + u • d)).le_of_opNorm_le
      (hC _ (hpath u hu)) (fun _ => d)
  have hb := taylor_mean_remainder_bound (n := 2) (a := (0 : ℝ)) (b := 1)
    (x := 1) (by norm_num) (fun u hu => (hg u hu).contDiffWithinAt)
    (by constructor <;> norm_num) hthird
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hg0 : ContDiffAt ℝ 3 g 0 := hg 0 h0
  have hg1 : deriv g 0 = fderiv ℝ F p d := by
    have hh := (hf.contDiffAt (hO.mem_nhds (hKO hp))).differentiableAt (by norm_num)
    have hh' : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • d) := by simpa using hh.hasFDerivAt
    simpa [g, Function.comp_def] using (hh'.comp_hasDerivAt 0 (affinePath_deriv p d 0)).deriv
  have hg2 : iteratedDeriv 2 g 0 = iteratedFDeriv ℝ 2 F p (fun _ => d) := by
    simpa [g] using iteratedDeriv_affinePath_two ((hF 0 h0).of_le (by norm_num))
  have ht : taylorWithinEval g 2 (Icc 0 1) 0 1 =
      F p + fderiv ℝ F p d + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 F p (fun _ => d) := by
    rw [taylorWithinEval_succ g 1, taylorWithinEval_succ g 0, taylor_within_zero_eval]
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
        (hg0.of_le (by norm_num)) h0,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
        (hg0.of_le (by norm_num)) h0]
    simp only [hg2]
    norm_num [g]
    exact hg1
  rw [ht] at hb
  have hg_end : g 1 = F q := by simp [g, d]
  rw [hg_end] at hb
  norm_num at hb
  calc
    _ = |F q - (F p + fderiv ℝ F p d +
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 F p (fun _ => d))| := by congr 1; dsimp [d]; ring
    _ ≤ C * ‖d‖ ^ 3 / 2 := hb
    _ ≤ C * ‖q - p‖ ^ 3 := div_le_self (by positivity) (by norm_num)

 theorem kernelX_line_deriv {t x y a b u : ℝ} (_ht : t ∈ Ico (0 : ℝ) 1)
    (hx : x + u * a ∈ Ioo (0 : ℝ) 1) (hy : y + u * b ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun v : ℝ => kernelX t (x + v * a) (y + v * b))
      (kernelXX t (x + u * a) (y + u * b) * a +
        kernelXY t (x + u * a) (y + u * b) * b) u := by
  have hqx := (quantile_deriv hx).comp u (((hasDerivAt_id u).mul_const a).const_add x)
  have hqy := (quantile_deriv hy).comp u (((hasDerivAt_id u).mul_const b).const_add y)
  have h := (cdf_deriv (conditionalArg t (quantile (x + u * a)) (quantile (y + u * b)))).comp u
    ((hqy.sub (hqx.const_mul t)).div_const (sigma t))
  convert h using 1 <;> try rfl
  unfold kernelXX kernelXY plackett
  field_simp [ne_of_gt (density_pos (quantile (x + u * a))),
    ne_of_gt (density_pos (quantile (y + u * b)))]
  ring

 theorem kernel_line_deriv {t x y a b u : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hx : x + u * a ∈ Ioo (0 : ℝ) 1) (hy : y + u * b ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun v : ℝ => kernel t (x + v * a) (y + v * b))
      (kernelX t (x + u * a) (y + u * b) * a +
        kernelX t (y + u * b) (x + u * a) * b) u := by
  have hline : HasDerivAt (fun v : ℝ => (x + v * a, y + v * b)) (a, b) u :=
    by simpa using ((((hasDerivAt_id u).mul_const a).const_add x).prodMk
      (((hasDerivAt_id u).mul_const b).const_add y))
  simpa [Function.comp_def, kernelD] using (kernel_fderiv ht ⟨hx, hy⟩).comp_hasDerivAt u hline

 theorem kernel_line_second {t x y a b : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (fun v : ℝ => kernel t (x + v * a) (y + v * b)) 0 =
      kernelXX t x y * a ^ 2 + 2 * kernelXY t x y * a * b + kernelXX t y x * b ^ 2 := by
  have hx' : x + (0 : ℝ) * a ∈ Ioo (0 : ℝ) 1 := by simpa using hx
  have hy' : y + (0 : ℝ) * b ∈ Ioo (0 : ℝ) 1 := by simpa using hy
  have hne : ∀ᶠ v : ℝ in 𝓝 0, x + v * a ∈ Ioo (0 : ℝ) 1 ∧
      y + v * b ∈ Ioo (0 : ℝ) 1 := by
    have hc : ContinuousAt (fun v : ℝ => (x + v * a, y + v * b)) 0 := by fun_prop
    exact hc.preimage_mem_nhds ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx', hy'⟩)
  have he : deriv (fun v : ℝ => kernel t (x + v * a) (y + v * b)) =ᶠ[𝓝 0]
      (fun v => kernelX t (x + v * a) (y + v * b) * a +
        kernelX t (y + v * b) (x + v * a) * b) := by
    filter_upwards [hne] with v hv
    exact (kernel_line_deriv ht hv.1 hv.2).deriv
  have hd := ((kernelX_line_deriv ht hx' hy').mul_const a).add
    ((kernelX_line_deriv ht hy' hx').mul_const b)
  have heq : kernelXY t y x = kernelXY t x y := by
    unfold kernelXY
    rw [plackett_symm ⟨by linarith [ht.1], ht.2⟩ (quantile y) (quantile x), mul_comm]
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  have hdd := hd.deriv
  simp only [zero_mul, add_zero, heq] at hdd
  -- v4.33.1 compat: `convert hdd using 1` produces a non-ring residual goal here.
  exact hdd.trans (by ring)

 theorem kernel_second_diagonal {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (d : ℝ × ℝ) :
    iteratedFDeriv ℝ 2 (Function.uncurry (kernel t)) p (fun _ => d) =
      kernelXX t p.1 p.2 * d.1 ^ 2 + 2 * kernelXY t p.1 p.2 * d.1 * d.2 +
        kernelXX t p.2 p.1 * d.2 ^ 2 := by
  have hf : ContDiffAt ℝ 2 (Function.uncurry (kernel t)) (p + (0 : ℝ) • d) := by
    simpa using (kernel_contDiffOn ht 2).contDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
  have he := iteratedDeriv_affinePath_two hf
  simp only [zero_smul, add_zero] at he
  rw [← he]
  exact kernel_line_second ht hp.1 hp.2

 theorem norm_pair_cube_le (a b : ℝ) : ‖(a, b)‖ ^ 3 ≤ |a| ^ 3 + |b| ^ 3 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |a| |b| with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

 theorem kernel_uniform_cubic {t η : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hη : 0 < η) (_hη' : η ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Icc η (1 - η) ×ˢ Icc η (1 - η),
      ∀ q ∈ Icc η (1 - η) ×ˢ Icc η (1 - η),
      |kernel t q.1 q.2 - kernel t p.1 p.2 -
        (kernelX t p.1 p.2 * (q.1 - p.1) + kernelX t p.2 p.1 * (q.2 - p.2)) -
        (1 / 2 : ℝ) * (kernelXX t p.1 p.2 * (q.1 - p.1) ^ 2 +
          2 * kernelXY t p.1 p.2 * (q.1 - p.1) * (q.2 - p.2) +
          kernelXX t p.2 p.1 * (q.2 - p.2) ^ 2)| ≤
      C * (|q.1 - p.1| ^ 3 + |q.2 - p.2| ^ 3) := by
  have hsub : Icc η (1 - η) ×ˢ Icc η (1 - η) ⊆
      Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    intro p hp
    exact ⟨⟨hη.trans_le hp.1.1, by linarith [hp.1.2]⟩,
      ⟨hη.trans_le hp.2.1, by linarith [hp.2.2]⟩⟩
  obtain ⟨C, hC0, hC⟩ := compact_cubic_taylor_bound (isOpen_Ioo.prod isOpen_Ioo)
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc η (1 - η)).prod (convex_Icc η (1 - η)))
    hsub (kernel_contDiffOn ht 3)
  refine ⟨C, hC0, ?_⟩
  intro p hp q hq
  have hb := hC p hp q hq
  rw [(kernel_fderiv ht (hsub hp)).fderiv, kernel_second_diagonal ht (hsub hp)] at hb
  change |kernel t q.1 q.2 - kernel t p.1 p.2 -
    (kernelX t p.1 p.2 * (q.1 - p.1) + kernelX t p.2 p.1 * (q.2 - p.2)) -
    (1 / 2 : ℝ) * (kernelXX t p.1 p.2 * (q.1 - p.1) ^ 2 +
      2 * kernelXY t p.1 p.2 * (q.1 - p.1) * (q.2 - p.2) +
      kernelXX t p.2 p.1 * (q.2 - p.2) ^ 2)| ≤ C * ‖q - p‖ ^ 3 at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (norm_pair_cube_le (q.1 - p.1) (q.2 - p.2)) hC0)

def sign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def bitPairWeight (t : ℝ) (a b : Bool) : ℝ := (1 + t * sign a * sign b) / 4

 theorem bitPairWeight_nonneg {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (a b : Bool) :
    0 ≤ bitPairWeight t a b := by
  cases a <;> cases b <;> simp [bitPairWeight, sign] <;> linarith [ht.1, ht.2]

 theorem bitPairWeight_mass (t : ℝ) : ∑ a : Bool, ∑ b : Bool, bitPairWeight t a b = 1 := by
  simp [bitPairWeight, sign]; ring

 theorem bitPairWeight_marginal (t : ℝ) (a : Bool) : ∑ b : Bool, bitPairWeight t a b = 1 / 2 := by
  cases a <;> simp [bitPairWeight, sign] <;> ring

 theorem bitPairWeight_symm (t : ℝ) (a b : Bool) : bitPairWeight t a b = bitPairWeight t b a := by
  unfold bitPairWeight; ring

 theorem kernel_one_bit {t η : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y a b : ℝ,
      (∀ e : Bool, x + sign e * a ∈ Icc η (1 - η)) →
      (∀ e : Bool, y + sign e * b ∈ Icc η (1 - η)) →
      (∑ e : Bool, ∑ f : Bool, bitPairWeight t e f *
        kernel t (x + sign e * a) (y + sign f * b)) ≤
      kernel t x y + C * (|a| ^ 3 + |b| ^ 3) := by
  obtain ⟨C, hC0, hC⟩ := kernel_uniform_cubic ht hη hη'
  refine ⟨C, hC0, ?_⟩
  intro x y a b hx hy
  have hxp : x ∈ Icc η (1 - η) := by
    have hx0 := hx false; have hx1 := hx true
    simp [sign] at hx0 hx1
    constructor <;> linarith [hx0.1, hx0.2, hx1.1, hx1.2]
  have hyp : y ∈ Icc η (1 - η) := by
    have hy0 := hy false; have hy1 := hy true
    simp [sign] at hy0 hy1
    constructor <;> linarith [hy0.1, hy0.2, hy1.1, hy1.2]
  let Q : Bool → Bool → ℝ := fun e f => kernel t x y +
    (kernelX t x y * (sign e * a) + kernelX t y x * (sign f * b)) +
    (1 / 2 : ℝ) * (kernelXX t x y * (sign e * a) ^ 2 +
      2 * kernelXY t x y * (sign e * a) * (sign f * b) +
      kernelXX t y x * (sign f * b) ^ 2) + C * (|a| ^ 3 + |b| ^ 3)
  have hpoint (e f : Bool) : kernel t (x + sign e * a) (y + sign f * b) ≤ Q e f := by
    have hb := (hC (x, y) ⟨hxp, hyp⟩ (x + sign e * a, y + sign f * b) ⟨hx e, hy f⟩)
    simp only [add_sub_cancel_left] at hb
    have he : |sign e * a| = |a| := by cases e <;> simp [sign]
    have hf : |sign f * b| = |b| := by cases f <;> simp [sign]
    rw [he, hf] at hb
    have hb' := (abs_le.mp hb).2
    dsimp [Q]
    linarith
  have hsum : (∑ e : Bool, ∑ f : Bool, bitPairWeight t e f *
      kernel t (x + sign e * a) (y + sign f * b)) ≤
      ∑ e : Bool, ∑ f : Bool, bitPairWeight t e f * Q e f := by
    apply Finset.sum_le_sum
    intro e _
    apply Finset.sum_le_sum
    intro f _
    exact mul_le_mul_of_nonneg_left (hpoint e f)
      (bitPairWeight_nonneg ⟨by linarith [ht.1], ht.2.le⟩ e f)
  have halg : (∑ e : Bool, ∑ f : Bool, bitPairWeight t e f * Q e f) =
      kernel t x y + (1 / 2 : ℝ) *
        (kernelXX t x y * a ^ 2 + 2 * t * kernelXY t x y * a * b + kernelXX t y x * b ^ 2) +
      C * (|a| ^ 3 + |b| ^ 3) := by
    simp only [Fintype.sum_bool, Q, bitPairWeight, sign, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [halg] at hsum
  linarith [kernel_weighted_hessian_nonpos ht x y a b]

 theorem kernel_lipschitz_x {t x x' y : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx' : x' ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    |kernel t x' y - kernel t x y| ≤ |x' - x| := by
  have hb := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun z => kernel t z y) (C := 1)
    (fun z hz => (kernel_deriv_x ht hz hy).differentiableAt)
    (fun z hz => by
      rw [(kernel_deriv_x ht hz hy).deriv, Real.norm_eq_abs,
        abs_of_pos (cdf_mem_Ioo _).1]
      exact (cdf_mem_Ioo _).2.le)
    (convex_Ioo (0 : ℝ) 1) hx hx'
  simpa only [Real.norm_eq_abs, one_mul] using hb

 theorem kernel_lipschitz {t x x' y y' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx' : x' ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hy' : y' ∈ Ioo (0 : ℝ) 1) :
    |kernel t x' y' - kernel t x y| ≤ |x' - x| + |y' - y| := by
  have h1 := kernel_lipschitz_x ht hx hx' hy'
  have h2 := kernel_lipschitz_x ht hy hy' hx
  rw [kernel_symm ht y' x, kernel_symm ht y x] at h2
  calc
    _ = |(kernel t x' y' - kernel t x y') + (kernel t x y' - kernel t x y)| := by congr 1; ring
    _ ≤ |kernel t x' y' - kernel t x y'| + |kernel t x y' - kernel t x y| := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2

end OptimalMaxCut.GaussianBellman

end

end OAISrc

end

-- BitCube.lean
section

namespace OAISrc

noncomputable section
namespace OptimalMaxCut.GaussianBellman
open scoped BigOperators
open Set Finset
abbrev BitCube (n : ℕ) := Fin n → Bool

noncomputable def corrAverage (t : ℝ) : (n : ℕ) → (BitCube n → BitCube n → ℝ) → ℝ
  | 0, F => F default default
  | n + 1, F => corrAverage t n (fun x y =>
      ∑ a : Bool, ∑ b : Bool, bitPairWeight t a b * F (Fin.cons a x) (Fin.cons b y))

noncomputable def midpointSection {n : ℕ} (f : BitCube (n + 1) → ℝ) (x : BitCube n) : ℝ :=
  (f (Fin.cons false x) + f (Fin.cons true x)) / 2

noncomputable def slopeSection {n : ℕ} (f : BitCube (n + 1) → ℝ) (x : BitCube n) : ℝ :=
  (f (Fin.cons false x) - f (Fin.cons true x)) / 2

 theorem section_decomposition {n : ℕ} (f : BitCube (n + 1) → ℝ) (x : BitCube n) (a : Bool) :
    f (Fin.cons a x) = midpointSection f x + sign a * slopeSection f x := by
  cases a <;> simp only [midpointSection, slopeSection, sign, Bool.false_eq_true, ↓reduceIte] <;> ring

 theorem midpointSection_mem {n : ℕ} {f : BitCube (n + 1) → ℝ} {l u : ℝ}
    (hf : ∀ x, f x ∈ Icc l u) (x : BitCube n) : midpointSection f x ∈ Icc l u := by
  have h0 := hf (Fin.cons false x)
  have h1 := hf (Fin.cons true x)
  dsimp [midpointSection]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

 theorem expect_section {n : ℕ} (f : BitCube (n + 1) → ℝ) :
    (𝔼 x, f x) = 𝔼 x, midpointSection f x := by
  have he := (Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))
    (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)).symm
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm] at he
  rw [he]
  apply Finset.expect_congr rfl
  intro x _
  rw [Fintype.expect_eq_sum_div_card]
  simp [midpointSection, add_comm]

 theorem corrAverage_mono {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (n : ℕ)
    {F G : BitCube n → BitCube n → ℝ} (h : ∀ x y, F x y ≤ G x y) :
    corrAverage t n F ≤ corrAverage t n G := by
  induction n with
  | zero => exact h _ _
  | succ n ih =>
    apply ih
    intro x y
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    exact mul_le_mul_of_nonneg_left (h _ _) (bitPairWeight_nonneg ht a b)

 theorem corrAverage_add (t : ℝ) (n : ℕ) (F G : BitCube n → BitCube n → ℝ) :
    corrAverage t n (fun x y => F x y + G x y) = corrAverage t n F + corrAverage t n G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [corrAverage, mul_add, Finset.sum_add_distrib, ih]

 theorem corrAverage_mul_const (t c : ℝ) (n : ℕ) (F : BitCube n → BitCube n → ℝ) :
    corrAverage t n (fun x y => F x y * c) = corrAverage t n F * c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [corrAverage, ← mul_assoc, ← Finset.sum_mul, ih]

 theorem corrAverage_const_mul (t c : ℝ) (n : ℕ) (F : BitCube n → BitCube n → ℝ) :
    corrAverage t n (fun x y => c * F x y) = c * corrAverage t n F := by
  simpa only [mul_comm] using corrAverage_mul_const t c n F

 theorem expect_zero_cube (f : BitCube 0 → ℝ) : (𝔼 x, f x) = f default := by
  have hf : f = fun _ => f default := funext (fun x => congrArg f (Subsingleton.elim x default))
  rw [hf, Fintype.expect_const]

 theorem corrAverage_fst (t : ℝ) (n : ℕ) (f : BitCube n → ℝ) :
    corrAverage t n (fun x _ => f x) = 𝔼 x, f x := by
  induction n with
  | zero => exact (expect_zero_cube f).symm
  | succ n ih =>
    have hp (x : BitCube n) :
        (∑ a : Bool, ∑ b : Bool, bitPairWeight t a b * f (Fin.cons a x)) = midpointSection f x := by
      simp only [Fintype.sum_bool, bitPairWeight, sign, Bool.false_eq_true, ↓reduceIte, midpointSection]
      ring
    simp only [corrAverage, hp]
    rw [ih, expect_section]

 theorem corrAverage_snd (t : ℝ) (n : ℕ) (f : BitCube n → ℝ) :
    corrAverage t n (fun _ y => f y) = 𝔼 y, f y := by
  induction n with
  | zero => exact (expect_zero_cube f).symm
  | succ n ih =>
    have hp (y : BitCube n) :
        (∑ a : Bool, ∑ b : Bool, bitPairWeight t a b * f (Fin.cons b y)) = midpointSection f y := by
      simp only [Fintype.sum_bool, bitPairWeight, sign, Bool.false_eq_true, ↓reduceIte, midpointSection]
      ring
    simp only [corrAverage, hp]
    rw [ih, expect_section]

noncomputable def cubicCost : (n : ℕ) → (BitCube n → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, f => (𝔼 x, |slopeSection f x| ^ 3) + cubicCost n (midpointSection f)

 theorem finite_bellman_tensorization {t C l u : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (J : ℝ → ℝ → ℝ)
    (hJ : ∀ x y a b : ℝ,
      (∀ e : Bool, x + sign e * a ∈ Icc l u) →
      (∀ e : Bool, y + sign e * b ∈ Icc l u) →
      (∑ e : Bool, ∑ f : Bool, bitPairWeight t e f * J (x + sign e * a) (y + sign f * b)) ≤
      J x y + C * (|a| ^ 3 + |b| ^ 3))
    (n : ℕ) (f g : BitCube n → ℝ) (hf : ∀ x, f x ∈ Icc l u) (hg : ∀ x, g x ∈ Icc l u) :
    corrAverage t n (fun x y => J (f x) (g y)) ≤
      J (𝔼 x, f x) (𝔼 y, g y) + C * (cubicCost n f + cubicCost n g) := by
  induction n with
  | zero => simp only [corrAverage, cubicCost, expect_zero_cube, add_zero, mul_zero, le_refl]
  | succ n ih =>
    have hlocal (x y : BitCube n) :
        (∑ a : Bool, ∑ b : Bool, bitPairWeight t a b * J (f (Fin.cons a x)) (g (Fin.cons b y))) ≤
        J (midpointSection f x) (midpointSection g y) +
          C * (|slopeSection f x| ^ 3 + |slopeSection g y| ^ 3) := by
      simpa only [← section_decomposition] using hJ (midpointSection f x) (midpointSection g y)
        (slopeSection f x) (slopeSection g y)
        (fun e => by rw [← section_decomposition]; exact hf _)
        (fun e => by rw [← section_decomposition]; exact hg _)
    have hb := corrAverage_mono ht n hlocal
    rw [corrAverage_add, corrAverage_const_mul, corrAverage_add, corrAverage_fst, corrAverage_snd] at hb
    have hi := ih (midpointSection f) (midpointSection g) (midpointSection_mem hf) (midpointSection_mem hg)
    rw [expect_section f, expect_section g]
    simp only [corrAverage, cubicCost]
    linarith

noncomputable def gradient {n : ℕ} (f : BitCube n → ℝ) (i : Fin n) (x : BitCube n) : ℝ :=
  (f x - f (Function.update x i (!x i))) / 2

 theorem gradient_cons_zero {n : ℕ} (f : BitCube (n + 1) → ℝ) (a : Bool) (x : BitCube n) :
    gradient f 0 (Fin.cons a x) = sign a * slopeSection f x := by
  cases a <;> simp [gradient, sign, slopeSection] ; ring

 theorem gradient_midpoint {n : ℕ} (f : BitCube (n + 1) → ℝ) (i : Fin n) (x : BitCube n) :
    gradient (midpointSection f) i x = midpointSection (gradient f i.succ) x := by
  simp only [gradient, midpointSection, Fin.cons_succ, ← Fin.cons_update]
  ring

 theorem abs_midpoint_cube_le (a b : ℝ) :
    |(a + b) / 2| ^ 3 ≤ (|a| ^ 3 + |b| ^ 3) / 2 := by
  have h := abs_add_le a b
  have hpow : |a + b| ^ 3 ≤ (|a| + |b|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h 3
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_pow]
  have hm := mul_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg b)) (sq_nonneg (|a| - |b|))
  nlinarith

 theorem midpoint_cubic_contract {n : ℕ} (f : BitCube (n + 1) → ℝ) :
    (𝔼 x, |midpointSection f x| ^ 3) ≤ 𝔼 x, |f x| ^ 3 := by
  rw [expect_section (fun x => |f x| ^ 3)]
  apply Finset.expect_le_expect
  intro x _
  exact abs_midpoint_cube_le _ _

 theorem gradient_zero_cubic {n : ℕ} (f : BitCube (n + 1) → ℝ) :
    (𝔼 x, |gradient f 0 x| ^ 3) = 𝔼 x, |slopeSection f x| ^ 3 := by
  rw [expect_section]
  apply Finset.expect_congr rfl
  intro x _
  simp [midpointSection, gradient_cons_zero, sign]

 theorem cubicCost_le_gradients (n : ℕ) (f : BitCube n → ℝ) :
    cubicCost n f ≤ ∑ i, 𝔼 x, |gradient f i x| ^ 3 := by
  induction n with
  | zero => simp [cubicCost]
  | succ n ih =>
    rw [cubicCost, Fin.sum_univ_succ, gradient_zero_cubic]
    apply add_le_add le_rfl
    calc
      _ ≤ ∑ i, 𝔼 x, |gradient (midpointSection f) i x| ^ 3 := ih _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        simp only [gradient_midpoint]
        exact midpoint_cubic_contract _

 theorem gradient_lipschitz {n : ℕ} (F : ℝ → ℝ)
    (hF : ∀ a b, |F a - F b| ≤ |a - b|) (f : BitCube n → ℝ) (i : Fin n) (x : BitCube n) :
    |gradient (fun x => F (f x)) i x| ≤ |gradient f i x| := by
  simp only [gradient, abs_div]
  exact div_le_div_of_nonneg_right (hF _ _) (abs_nonneg _)

end OptimalMaxCut.GaussianBellman

end

end OAISrc

end

-- Clip.lean
section

namespace OAISrc

noncomputable section
namespace OptimalMaxCut.MISProof
open scoped BigOperators
open Finset Set MaxCutGames.Foundations.Hastad Analytic BooleanFourthMoment GaussianBellman

 theorem degree_cons {n : ℕ} (a : Bool) (s : Cube (Fin n)) :
    degree (Fin.cons a s) = degree s + if a then 1 else 0 := by
  simp only [degree, Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  cases a <;> simp [Nat.add_comm]

 theorem corrAverage_sum {ι : Type*} (S : Finset ι) (t : ℝ) (n : ℕ)
    (F : ι → BitCube n → BitCube n → ℝ) :
    corrAverage t n (fun x y => ∑ i ∈ S, F i x y) = ∑ i ∈ S, corrAverage t n (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using corrAverage_fst t n (fun _ => 0)
  | @insert a S ha ih => simp only [Finset.sum_insert ha, corrAverage_add, ih]

 theorem corrAverage_walsh (t : ℝ) (n : ℕ) (s r : Cube (Fin n)) :
    corrAverage t n (fun x y => walsh s x * walsh r y) =
      if s = r then t ^ degree s else 0 := by
  induction n with
  | zero => simp [corrAverage, walsh, degree, Subsingleton.elim s r]
  | succ n ih =>
    obtain ⟨⟨a, s⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).surjective s
    obtain ⟨⟨b, r⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).surjective r
    change corrAverage t (n + 1) (fun x y => walsh (Fin.cons a s) x * walsh (Fin.cons b r) y) =
      if (Fin.cons a s : Cube (Fin (n + 1))) = Fin.cons b r then t ^ degree (Fin.cons a s) else 0
    have hp (x y : Cube (Fin n)) :
        (∑ e : Bool, ∑ f : Bool, bitPairWeight t e f *
          (walsh (Fin.cons a s) (Fin.cons e x) * walsh (Fin.cons b r) (Fin.cons f y))) =
        (if a = b then (if a then t else 1) else 0) * (walsh s x * walsh r y) := by
      cases a <;> cases b <;>
        simp only [Fintype.sum_bool, bitPairWeight, sign, walsh_cons, bitSign,
          Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;> ring
    simp only [corrAverage, hp, corrAverage_const_mul, ih, Fin.cons_inj, degree_cons]
    cases a <;> cases b <;> by_cases h : s = r <;> simp [h, pow_succ, mul_comm]

 theorem corrAverage_polynomial (t : ℝ) (n : ℕ) (c d : Cube (Fin n) → ℝ) :
    corrAverage t n (fun x y => polynomial c x * polynomial d y) =
      ∑ s, t ^ degree s * c s * d s := by
  have hp (x y : Cube (Fin n)) : polynomial c x * polynomial d y =
      ∑ s, ∑ r, (c s * d r) * (walsh s x * walsh r y) := by
    simp only [polynomial]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro r _
    ring
  simp only [hp, corrAverage_sum, corrAverage_const_mul, corrAverage_walsh]
  apply Finset.sum_congr rfl
  intro s _
  simp [mul_ite]
  ring

 theorem corrAverage_stability (t : ℝ) (n : ℕ) (f : Cube (Fin n) → ℝ) :
    corrAverage t n (fun x y => f x * f y) = stability t f := by
  have hf : polynomial (coefficient f) = f := funext (walsh_inversion f)
  rw [← hf, corrAverage_polynomial]
  simp only [stability, coefficient_polynomial]
  apply Finset.sum_congr rfl
  intro s _
  ring

noncomputable def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

 theorem clip_mem (x : ℝ) : clip x ∈ Icc (-1 : ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

 theorem clip_eq {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : clip x = x := by
  rw [clip, min_eq_right hx.2, max_eq_right hx.1]

 theorem clip_lipschitz (a b : ℝ) : |clip a - clip b| ≤ |a - b| := by
  have h1 := le_abs_self (a - b)
  have h2 := neg_le_abs (a - b)
  unfold clip
  simp only [max_def, min_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

noncomputable def interiorClip (η x : ℝ) : ℝ := η + (1 - 2 * η) * (clip x + 1) / 2

 theorem interiorClip_mem {η : ℝ} (_hη : 0 ≤ η) (hη' : η ≤ 1 / 2) (x : ℝ) :
    interiorClip η x ∈ Icc η (1 - η) := by
  have hx := clip_mem x
  have hl := mul_nonneg (by linarith : 0 ≤ 1 - 2 * η) (by linarith [hx.1] : 0 ≤ clip x + 1)
  have hu := mul_le_mul_of_nonneg_left (by linarith [hx.2] : clip x + 1 ≤ 2)
    (by linarith : 0 ≤ 1 - 2 * η)
  unfold interiorClip
  constructor <;> linarith

 theorem interiorClip_lipschitz {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1 / 2) (a b : ℝ) :
    |interiorClip η a - interiorClip η b| ≤ |a - b| := by
  have hc : 0 ≤ (1 - 2 * η) / 2 := by linarith
  have hc' : (1 - 2 * η) / 2 ≤ 1 := by linarith
  have he : interiorClip η a - interiorClip η b = (1 - 2 * η) / 2 * (clip a - clip b) := by
    unfold interiorClip; ring
  rw [he, abs_mul, abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left (clip_lipschitz a b) hc).trans
    (by simpa using mul_le_mul_of_nonneg_right hc' (abs_nonneg (a - b)))

 theorem interiorClip_approx {η b : ℝ} (hη : 0 ≤ η) (hb : b ∈ Icc (-1 : ℝ) 1) (a : ℝ) :
    |interiorClip η a - (b + 1) / 2| ≤ |a - b| + η := by
  have he : interiorClip η a - (b + 1) / 2 = (clip a - b) / 2 + (-η * clip a) := by
    unfold interiorClip; ring
  have hc : |clip a| ≤ 1 := abs_le.mpr (clip_mem a)
  have hab : |clip a - b| ≤ |a - b| := by
    simpa only [clip_eq hb] using clip_lipschitz a b
  rw [he]
  calc
    _ ≤ |(clip a - b) / 2| + |-η * clip a| := abs_add_le _ _
    _ = |clip a - b| / 2 + η * |clip a| := by
      rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hη]; norm_num
    _ ≤ |a - b| / 2 + η * 1 := add_le_add (by linarith) (mul_le_mul_of_nonneg_left hc hη)
    _ ≤ _ := by linarith [abs_nonneg (a - b)]

 theorem mean_abs_diff_le {n : ℕ} (f g : BitCube n → ℝ) :
    |(𝔼 x, f x) - (𝔼 x, g x)| ≤ 𝔼 x, |f x - g x| := by
  rw [← Finset.expect_sub_distrib]
  apply abs_le.mpr
  constructor
  · rw [← Finset.expect_neg_distrib]
    exact Finset.expect_le_expect (fun x _ => neg_le_of_abs_le (le_refl |f x - g x|))
  · exact Finset.expect_le_expect (fun x _ => le_abs_self _)

 theorem correlation_diff_le {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) {n : ℕ}
    (f g : BitCube n → ℝ) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    corrAverage t n (fun x y => f x * f y) ≤
      corrAverage t n (fun x y => g x * g y) + 2 * (𝔼 x, |f x - g x|) := by
  have hp (x y : BitCube n) : f x * f y ≤ g x * g y + |f x - g x| + |f y - g y| := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self (f x - g x)) (hf y).1
    have h2 := mul_le_mul_of_nonneg_left (hf y).2 (abs_nonneg (f x - g x))
    have h3 := mul_le_mul_of_nonneg_left (le_abs_self (f y - g y)) (hg x).1
    have h4 := mul_le_mul_of_nonneg_right (hg x).2 (abs_nonneg (f y - g y))
    nlinarith
  have hh := corrAverage_mono ht n hp
  rw [corrAverage_add, corrAverage_add, corrAverage_fst, corrAverage_snd] at hh
  linarith

 theorem centered_half_correlation (t : ℝ) (n : ℕ) (h : BitCube n → ℝ) (hm : (𝔼 x, h x) = 0) :
    4 * corrAverage t n (fun x y => ((h x + 1) / 2) * ((h y + 1) / 2)) - 1 = stability t h := by
  have hp (x y : BitCube n) : ((h x + 1) / 2) * ((h y + 1) / 2) =
      (h x * h y + h x + h y + 1) * (1 / 4) := by ring
  simp_rw [hp]
  rw [corrAverage_mul_const, corrAverage_add, corrAverage_add, corrAverage_add,
    corrAverage_fst, corrAverage_fst, corrAverage_snd, corrAverage_stability, hm,
    Fintype.expect_const]
  ring

noncomputable def smoothedTruncCoeff {n : ℕ} (K : ℕ) (u : ℝ) (h : BitCube n → ℝ)
    (s : BitCube n) : ℝ := if degree s ≤ K then u ^ degree s * coefficient h s else 0

 theorem smoothedTrunc_high {n K : ℕ} (u : ℝ) (h : BitCube n → ℝ)
    (s : BitCube n) (hs : K < degree s) : smoothedTruncCoeff K u h s = 0 := by
  simp [smoothedTruncCoeff, not_le.mpr hs]

 theorem smoothedTrunc_sq_le {n K : ℕ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : BitCube n → ℝ) (s : BitCube n) : smoothedTruncCoeff K u h s ^ 2 ≤ coefficient h s ^ 2 := by
  unfold smoothedTruncCoeff
  split_ifs
  · rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (pow_nonneg hu.1 _) (pow_le_one₀ hu.1 hu.2))
      (sq_nonneg _)).trans_eq (one_mul _)
  · simpa only [zero_pow (by omega : 2 ≠ 0)] using sq_nonneg (coefficient h s)

 theorem smoothedTrunc_second_le {n K : ℕ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : BitCube n → ℝ) (hh : ∀ x, h x ∈ Icc (-1 : ℝ) 1) :
    (𝔼 x, polynomial (smoothedTruncCoeff K u h) x ^ 2) ≤ 1 := by
  rw [polynomial_second_moment]
  exact (Finset.sum_le_sum (fun s _ => smoothedTrunc_sq_le hu h s)).trans (spectral_energy_le_one h hh)

 theorem smoothedTrunc_diff_second {n K : ℕ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : BitCube n → ℝ) (i : Fin n) :
    (𝔼 x, discreteDiff (polynomial (smoothedTruncCoeff K u h)) i x ^ 2) ≤ cutoffInfluence K i h := by
  rw [polynomial_diff, polynomial_second_moment]
  unfold cutoffInfluence
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro s _
  by_cases hi : s i = true
  · simp only [hi, ↓reduceIte, true_and]
    by_cases hs : degree s ≤ K
    · rw [ite_eq_left hs]; exact smoothedTrunc_sq_le hu h s
    · simp [smoothedTruncCoeff, hs]
  · simp [hi]

 theorem coefficient_sub {n : ℕ} (f g : BitCube n → ℝ) (s : BitCube n) :
    coefficient (fun x => f x - g x) s = coefficient f s - coefficient g s := by
  simp only [coefficient, sub_mul, Finset.expect_sub_distrib]

 theorem smoothedTrunc_tail_second {n K : ℕ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : BitCube n → ℝ) (hh : ∀ x, h x ∈ Icc (-1 : ℝ) 1) :
    (𝔼 x, (polynomial (smoothedTruncCoeff K u h) x - noise u h x) ^ 2) ≤ u ^ (2 * (K + 1)) := by
  rw [← walsh_parseval]
  simp only [coefficient_sub, coefficient_polynomial, coefficient_noise]
  calc
    _ ≤ ∑ s, u ^ (2 * (K + 1)) * coefficient h s ^ 2 := by
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : degree s ≤ K
      · simp only [smoothedTruncCoeff, ite_eq_left hs, sub_self, zero_pow (by omega : 2 ≠ 0)]
        exact mul_nonneg (pow_nonneg hu.1 _) (sq_nonneg _)
      · have hd : 2 * (K + 1) ≤ degree s * 2 := by omega
        have hp := pow_le_pow_of_le_one hu.1 hu.2 hd
        simp only [smoothedTruncCoeff, ite_eq_right hs, zero_sub, neg_sq, mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    _ = u ^ (2 * (K + 1)) * ∑ s, coefficient h s ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ u ^ (2 * (K + 1)) * 1 := mul_le_mul_of_nonneg_left (spectral_energy_le_one h hh) (pow_nonneg hu.1 _)
    _ = _ := mul_one _

 theorem mean_abs_le_of_second {n : ℕ} (f : BitCube n → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : (𝔼 x, f x ^ 2) ≤ ε ^ 2) : (𝔼 x, |f x|) ≤ ε := by
  have hCS := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun x => |f x|) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sq_abs, Fintype.expect_const] at hCS
  exact (sq_le_sq₀ (by positivity) hε).mp (hCS.trans hf)

 theorem smoothedTrunc_tail_first {n K : ℕ} {u ε : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hε : 0 ≤ ε) (htail : u ^ (2 * (K + 1)) ≤ ε ^ 2)
    (h : BitCube n → ℝ) (hh : ∀ x, h x ∈ Icc (-1 : ℝ) 1) :
    (𝔼 x, |polynomial (smoothedTruncCoeff K u h) x - noise u h x|) ≤ ε :=
  mean_abs_le_of_second _ hε ((smoothedTrunc_tail_second hu h hh).trans htail)

 theorem clipped_polynomial_bellman {t η : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n K : ℕ) (c : BitCube n → ℝ) (τ : ℝ), 0 ≤ τ →
      (∀ s, K < degree s → c s = 0) →
      (𝔼 x, polynomial c x ^ 2) ≤ 1 →
      (∀ i, (𝔼 x, discreteDiff (polynomial c) i x ^ 2) ≤ τ ^ 2) →
      corrAverage t n (fun x y => interiorClip η (polynomial c x) * interiorClip η (polynomial c y)) ≤
        kernel t (𝔼 x, interiorClip η (polynomial c x)) (𝔼 x, interiorClip η (polynomial c x)) +
          2 * C * (3 ^ K * τ * K) := by
  obtain ⟨C, hC0, hC⟩ := kernel_one_bit ht hη hη'
  refine ⟨C, hC0, ?_⟩
  intro n K c τ hτ hc hsecond hsmall
  let F : BitCube n → ℝ := fun x => interiorClip η (polynomial c x)
  have hcost : cubicCost n F ≤ 3 ^ K * τ * K := by
    calc
      _ ≤ ∑ i, 𝔼 x, |gradient F i x| ^ 3 := cubicCost_le_gradients n F
      _ ≤ ∑ i, 𝔼 x, |discreteDiff (polynomial c) i x| ^ 3 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.expect_le_expect
        intro x _
        exact pow_le_pow_left₀ (abs_nonneg _)
          (gradient_lipschitz (interiorClip η) (interiorClip_lipschitz hη.le hη') (polynomial c) i x) 3
      _ ≤ 3 ^ K * τ * K * (𝔼 x, polynomial c x ^ 2) := total_diff_third_truncated c hc hτ hsmall
      _ ≤ 3 ^ K * τ * K * 1 := mul_le_mul_of_nonneg_left hsecond (by positivity)
      _ = _ := mul_one _
  have hF (x : BitCube n) : F x ∈ Icc η (1 - η) := interiorClip_mem hη.le hη' _
  have htt : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.le⟩
  have hb := finite_bellman_tensorization htt (kernel t) hC n F F hF hF
  have hm := corrAverage_mono htt n (fun x y => kernel_ge_product ht (F x) (F y))
  have he := mul_le_mul_of_nonneg_left hcost hC0
  change corrAverage t n (fun x y => F x * F y) ≤
    kernel t (𝔼 x, F x) (𝔼 x, F x) + 2 * C * (3 ^ K * τ * K)
  linarith

 theorem mean_mem_Icc {n : ℕ} {l u : ℝ} (f : BitCube n → ℝ) (hf : ∀ x, f x ∈ Icc l u) :
    (𝔼 x, f x) ∈ Icc l u :=
  ⟨Finset.le_expect Finset.univ_nonempty (fun x _ => (hf x).1),
    Finset.expect_le Finset.univ_nonempty (fun x _ => (hf x).2)⟩

 theorem smoothed_stability_bellman {t η u τ C : ℝ} {n K : ℕ}
    (ht : t ∈ Ico (0 : ℝ) 1) (hη : 0 < η) (hη' : η ≤ 1 / 2)
    (hu : u ∈ Icc (0 : ℝ) 1)
    (h : BitCube n → ℝ) (hh : ∀ x, h x ∈ Icc (-1 : ℝ) 1) (hm : (𝔼 x, h x) = 0)
    (htail : u ^ (2 * (K + 1)) ≤ η ^ 2)
    (hb : corrAverage t n (fun x y =>
        interiorClip η (polynomial (smoothedTruncCoeff K u h) x) *
          interiorClip η (polynomial (smoothedTruncCoeff K u h) y)) ≤
      kernel t (𝔼 x, interiorClip η (polynomial (smoothedTruncCoeff K u h) x))
        (𝔼 x, interiorClip η (polynomial (smoothedTruncCoeff K u h) x)) + 2 * C * (3 ^ K * τ * K)) :
    stability t (noise u h) ≤ 2 / Real.pi * Real.arcsin t + 32 * η + 8 * C * (3 ^ K * τ * K) := by
  let P := polynomial (smoothedTruncCoeff K u h)
  let F : BitCube n → ℝ := fun x => interiorClip η (P x)
  let G : BitCube n → ℝ := fun x => (noise u h x + 1) / 2
  have hnoise := noise_bounded u hu.1 hu.2 h hh
  have hmean : (𝔼 x, G x) = 1 / 2 := by
    change (𝔼 x, ((noise u h x + 1) / 2)) = 1 / 2
    rw [← Finset.expect_div, Finset.expect_add_distrib, noise_mean, hm, Fintype.expect_const]
    ring
  have hF (x : BitCube n) : F x ∈ Icc η (1 - η) := interiorClip_mem hη.le hη' _
  have hF01 (x : BitCube n) : F x ∈ Icc (0 : ℝ) 1 := by
    have hhx := hF x
    constructor <;> linarith [hhx.1, hhx.2]
  have hG01 (x : BitCube n) : G x ∈ Icc (0 : ℝ) 1 := by
    dsimp [G]
    constructor <;> linarith [(hnoise x).1, (hnoise x).2]
  have hdiff : (𝔼 x, |F x - G x|) ≤ 2 * η := by
    calc
      _ ≤ 𝔼 x, (|P x - noise u h x| + η) :=
        Finset.expect_le_expect (fun x _ => interiorClip_approx hη.le (hnoise x) (P x))
      _ = (𝔼 x, |P x - noise u h x|) + η := by rw [Finset.expect_add_distrib, Fintype.expect_const]
      _ ≤ 2 * η := by linarith [smoothedTrunc_tail_first hu hη.le htail h hh]
  have hmeanF : (𝔼 x, F x) ∈ Ioo (0 : ℝ) 1 := by
    have hhF := mean_mem_Icc F hF
    constructor <;> linarith [hhF.1, hhF.2]
  have hmeanDiff : |(𝔼 x, F x) - (1 / 2 : ℝ)| ≤ 2 * η := by
    have hbnd := (mean_abs_diff_le F G).trans hdiff
    rwa [hmean] at hbnd
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hk := kernel_lipschitz ht hhalf hmeanF hhalf hmeanF
  have hk' := (abs_le.mp hk).2
  rw [kernel_half ht] at hk'
  have hcorr := correlation_diff_le ⟨by linarith [ht.1], ht.2.le⟩ G F hG01 hF01
  have heq : (𝔼 x, |G x - F x|) = 𝔼 x, |F x - G x| := by simp only [abs_sub_comm]
  rw [heq] at hcorr
  have hnmean : (𝔼 x, noise u h x) = 0 := (noise_mean u h).trans hm
  have hid := centered_half_correlation t n (noise u h) hnmean
  change 4 * corrAverage t n (fun x y => G x * G y) - 1 = stability t (noise u h) at hid
  change corrAverage t n (fun x y => F x * F y) ≤
    kernel t (𝔼 x, F x) (𝔼 x, F x) + 2 * C * (3 ^ K * τ * K) at hb
  have halg : 4 * (Real.arcsin t / (2 * Real.pi)) = 2 / Real.pi * Real.arcsin t := by ring
  linarith

 theorem majority_is_stablest : MajorityIsStablest := by
  intro t ht ht1 ξ hξ
  obtain ⟨u, hu, hu1, huerr⟩ := exists_uniform_noise_error t ξ ht.le ht1 hξ
  let η : ℝ := min (1 / 4) (ξ / 128)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηsmall : η ≤ 1 / 4 := min_le_left _ _
  have hηξ : η ≤ ξ / 128 := min_le_right _ _
  have hηhalf : η ≤ 1 / 2 := by linarith
  obtain ⟨C, hC0, hC⟩ := clipped_polynomial_bellman ⟨ht.le, ht1⟩ hη hηhalf
  obtain ⟨K, hK, htail⟩ := exists_influence_tail_cutoff u (2 * η ^ 2) hu.le hu1 (by positivity)
  have htail' : u ^ (2 * (K + 1)) ≤ η ^ 2 := by linarith
  let D : ℝ := 8 * C * 3 ^ K * K
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let r : ℝ := (ξ / 4) / (D + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrEq : (D + 1) * r = ξ / 4 := by
    dsimp [r]
    field_simp
  have herr : D * r ≤ ξ / 4 := by nlinarith
  refine ⟨K, hK, r ^ 2, sq_pos_of_pos hr, ?_⟩
  intro n h hh hm hi
  have hsmall (i : Fin n) :
      (𝔼 x, discreteDiff (polynomial (smoothedTruncCoeff K u h)) i x ^ 2) ≤ r ^ 2 :=
    (smoothedTrunc_diff_second ⟨hu.le, hu1.le⟩ h i).trans (hi i).le
  have hb := hC n K (smoothedTruncCoeff K u h) r hr.le
    (smoothedTrunc_high u h) (smoothedTrunc_second_le ⟨hu.le, hu1.le⟩ h hh) hsmall
  have hst := smoothed_stability_bellman ⟨ht.le, ht1⟩ hη hηhalf ⟨hu.le, hu1.le⟩ h hh hm htail' hb
  have hsmooth := stability_sub_noise_le t u (ξ / 2) h hh (by positivity) huerr
  have halg : 8 * C * (3 ^ K * r * K) = D * r := by dsimp [D]; ring
  rw [halg] at hst
  linarith

 theorem cutoffInfluence_le_influence {n : ℕ} (K : ℕ) (i : Fin n) (h : BitCube n → ℝ) :
    cutoffInfluence K i h ≤ influence i h := by
  unfold cutoffInfluence influence
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact hs.1
  · intro s _ _; exact sq_nonneg _

 theorem untruncated_majority_is_stablest : UntruncatedMajorityIsStablest := by
  intro t ht ht1 ξ hξ
  obtain ⟨K, _, τ, hτ, hbound⟩ := majority_is_stablest t ht ht1 ξ hξ
  refine ⟨τ, hτ, ?_⟩
  intro n h hh hm hi
  exact hbound n h hh hm (fun i => (cutoffInfluence_le_influence K i h).trans_lt (hi i))

end OptimalMaxCut.MISProof

namespace OptimalMaxCut.LongCode

open scoped BigOperators
open Finset MaxCutGames.Foundations.Hastad OptimalMaxCut.Analytic
open OptimalMaxCut.GaussianBellman OptimalMaxCut.MISProof

/-- Explicit rational finite probability law. The weighted test below is a
finite rational graph construction, not an oracle distribution. -/
structure Law (I : Type*) [Fintype I] where
  weight : I → ℚ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

namespace Law
variable {I J : Type*} [Fintype I] [Fintype J]

def avg (p : Law I) (f : I → ℝ) : ℝ := ∑ i, (p.weight i : ℝ) * f i

theorem weight_nonneg (p : Law I) (i : I) : 0 ≤ (p.weight i : ℝ) := by
  exact_mod_cast p.nonneg i

theorem total_real (p : Law I) : ∑ i, (p.weight i : ℝ) = 1 := by
  exact_mod_cast p.total

@[simp] theorem avg_const (p : Law I) (a : ℝ) : p.avg (fun _ => a) = a := by
  simp [avg, ← sum_mul, total_real]

theorem avg_mono (p : Law I) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : p.avg f ≤ p.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.weight_nonneg i)

theorem avg_nonneg (p : Law I) {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ p.avg f := by
  simpa using p.avg_mono h

@[simp] theorem avg_add (p : Law I) (f g : I → ℝ) :
    p.avg (fun i => f i + g i) = p.avg f + p.avg g := by simp [avg, mul_add, sum_add_distrib]

@[simp] theorem avg_sub (p : Law I) (f g : I → ℝ) :
    p.avg (fun i => f i - g i) = p.avg f - p.avg g := by simp [avg, mul_sub, sum_sub_distrib]

@[simp] theorem avg_mul (p : Law I) (f : I → ℝ) (a : ℝ) :
    p.avg (fun i => f i * a) = p.avg f * a := by simp [avg, sum_mul, mul_assoc]

@[simp] theorem avg_smul (p : Law I) (f : I → ℝ) (a : ℝ) :
    p.avg (fun i => a * f i) = a * p.avg f := by simp [avg, mul_left_comm, mul_sum]

@[simp] theorem avg_div (p : Law I) (f : I → ℝ) (a : ℝ) :
    p.avg (fun i => f i / a) = p.avg f / a := by simp [div_eq_mul_inv]

theorem avg_sum (p : Law I) (f : J → I → ℝ) :
    p.avg (fun i => ∑ j, f j i) = ∑ j, p.avg (f j) := by
  simp_rw [avg, mul_sum]
  rw [sum_comm]

theorem avg_avg (p : Law I) (q : Law J) (f : I → J → ℝ) :
    p.avg (fun i => q.avg (f i)) = q.avg (fun j => p.avg (fun i => f i j)) := by
  simp_rw [avg, mul_sum]
  rw [sum_comm]
  simp_rw [mul_left_comm]

theorem avg_sq_le (p : Law I) (f : I → ℝ) : p.avg f ^ 2 ≤ p.avg (fun i => f i ^ 2) := by
  have h := p.avg_nonneg (fun i => sq_nonneg (f i - p.avg f))
  have he : p.avg (fun i => (f i - p.avg f) ^ 2) = p.avg (fun i => f i ^ 2) - p.avg f ^ 2 := by
    simp_rw [sub_sq]
    rw [avg_add, avg_sub, avg_mul, avg_smul, avg_const]
    ring
  rw [he] at h
  linarith

theorem avg_mem (p : Law I) {f : I → ℝ} {a b : ℝ} (h : ∀ i, f i ∈ Set.Icc a b) :
    p.avg f ∈ Set.Icc a b := by
  constructor
  · simpa using p.avg_mono (fun i => (h i).1)
  · simpa using p.avg_mono (fun i => (h i).2)

 theorem avg_expect {n : ℕ} (p : Law I) (f : I → Cube (Fin n) → ℝ) :
    (𝔼 x, p.avg (fun i => f i x)) = p.avg (fun i => 𝔼 x, f i x) := by
  simp_rw [avg, Finset.expect_sum_comm, ← Finset.mul_expect]

 theorem coefficient_avg {n : ℕ} (p : Law I) (f : I → Cube (Fin n) → ℝ)
    (s : Cube (Fin n)) :
    coefficient (fun x => p.avg (fun i => f i x)) s = p.avg (fun i => coefficient (f i) s) := by
  simp_rw [coefficient, avg, sum_mul, mul_assoc, Finset.expect_sum_comm, ← Finset.mul_expect]

 theorem cutoffInfluence_avg {n : ℕ} (p : Law I) (f : I → Cube (Fin n) → ℝ)
    (K : ℕ) (a : Fin n) :
    cutoffInfluence K a (fun x => p.avg (fun i => f i x)) ≤
      p.avg (fun i => cutoffInfluence K a (f i)) := by
  unfold cutoffInfluence
  simp_rw [coefficient_avg]
  calc
    _ ≤ ∑ s ∈ univ.filter (fun s : Cube (Fin n) => s a = true ∧ degree s ≤ K),
        p.avg (fun i => coefficient (f i) s ^ 2) := sum_le_sum fun s _ => p.avg_sq_le _
    _ = _ := by simp_rw [avg, mul_sum]; rw [sum_comm]

end Law

/-- The generative presentation of a finite rational weighted Unique Game:
choose a right question, then an incident edge. All actual games have this
presentation after deleting zero-marginal right questions. -/
structure Game (X Y E : Type*) [Fintype X] [Fintype Y] [Fintype E] (q : ℕ) where
  rightLaw : Law Y
  edgeLaw : Y → Law E
  source : E → X
  permutation : E → Equiv.Perm (Fin q)

namespace Game
variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E] {q : ℕ}

noncomputable def satisfied (G : Game X Y E q) (lx : X → Fin q) (ly : Y → Fin q) : ℝ :=
  G.rightLaw.avg (fun y => (G.edgeLaw y).avg (fun e =>
    if G.permutation e (lx (G.source e)) = ly y then 1 else 0))

/-- A semantic bound on this *input* game, not a hypothesis asserting NP-hardness
or an assumed Max-Cut reduction. -/
def Sound (G : Game X Y E q) (δ : ℝ) : Prop := ∀ lx ly, G.satisfied lx ly ≤ δ

end Game

noncomputable def antipode {n : ℕ} (x : Cube (Fin n)) : Cube (Fin n) := fun i => !(x i)

 theorem antipode_involutive {n : ℕ} : Function.Involutive (@antipode n) := by
  intro x
  funext i
  simp [antipode]

noncomputable def oddPart {n : ℕ} (f : Cube (Fin n) → ℝ) (x : Cube (Fin n)) : ℝ :=
  (f x - f (antipode x)) / 2
noncomputable def evenPart {n : ℕ} (f : Cube (Fin n) → ℝ) (x : Cube (Fin n)) : ℝ :=
  (f x + f (antipode x)) / 2

 theorem oddPart_bounded {n : ℕ} (f : Cube (Fin n) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) (x : Cube (Fin n)) :
    oddPart f x ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 := hf x
  have h2 := hf (antipode x)
  constructor <;> dsimp [oddPart] <;> linarith [h1.1,h1.2,h2.1,h2.2]

 theorem oddPart_mean {n : ℕ} (f : Cube (Fin n) → ℝ) : (𝔼 x, oddPart f x) = 0 := by
  have he : (𝔼 x, f (antipode x)) = 𝔼 x, f x := by
    exact Fintype.expect_equiv antipode_involutive.toPerm _ _ (fun _ => rfl)
  simp_rw [oddPart]
  rw [← Finset.expect_div, Finset.expect_sub_distrib, he]
  ring

 theorem sum_cutoffInfluences {n : ℕ} (K : ℕ) (f : Cube (Fin n) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) :
    (∑ i, cutoffInfluence K i f) ≤ K := by
  classical
  have hiden : (∑ i, cutoffInfluence K i f) =
      ∑ s : Cube (Fin n), if degree s ≤ K then (degree s : ℝ) * coefficient f s ^ 2 else 0 := by
    unfold cutoffInfluence
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    by_cases hs : degree s ≤ K
    · simp only [hs, and_true, ↓reduceIte]
      rw [← sum_filter]
      simp [degree, sum_const, nsmul_eq_mul]
    · simp [hs]
  rw [hiden]
  calc
    _ ≤ ∑ s : Cube (Fin n), (K : ℝ) * coefficient f s ^ 2 := by
      apply sum_le_sum
      intro s _
      split_ifs with hs
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg _)
      · positivity
    _ = (K : ℝ) * ∑ s, coefficient f s ^ 2 := (mul_sum _ _ _).symm
    _ ≤ (K : ℝ) * 1 := mul_le_mul_of_nonneg_left (spectral_energy_le_one f hf) (Nat.cast_nonneg _)
    _ = _ := mul_one _

end OptimalMaxCut.LongCode

end

end OAISrc

end

-- CubePerm.lean
section

namespace OAISrc

noncomputable section
namespace OptimalMaxCut.LongCode
open scoped BigOperators
open Finset MaxCutGames.Foundations.Hastad OptimalMaxCut.Analytic

noncomputable def cubePerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Cube (Fin n)) where
  toFun x := fun i => x (π i)
  invFun x := fun i => x (π.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

@[simp] theorem cubePerm_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Cube (Fin n)) (i : Fin n) :
    cubePerm π x i = x (π i) := rfl

 theorem degree_cubePerm {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Cube (Fin n)) :
    degree (cubePerm π s) = degree s := by
  unfold degree
  simp only [card_eq_sum_ones, sum_filter]
  exact Fintype.sum_equiv π _ _ (fun _ => rfl)

 theorem walsh_cubePerm {n : ℕ} (π : Equiv.Perm (Fin n)) (s x : Cube (Fin n)) :
    walsh (cubePerm π s) (cubePerm π x) = walsh s x := by
  unfold walsh
  exact Fintype.prod_equiv π _ _ (fun _ => rfl)

noncomputable def reindex {n : ℕ} (π : Equiv.Perm (Fin n)) (f : Cube (Fin n) → ℝ)
    (x : Cube (Fin n)) : ℝ := f (cubePerm π x)

 theorem coefficient_reindex {n : ℕ} (π : Equiv.Perm (Fin n)) (f : Cube (Fin n) → ℝ)
    (s : Cube (Fin n)) : coefficient (reindex π f) s = coefficient f (cubePerm π s) := by
  unfold coefficient reindex
  apply Fintype.expect_equiv (cubePerm π)
  intro x
  rw [walsh_cubePerm]

 theorem mean_reindex {n : ℕ} (π : Equiv.Perm (Fin n)) (f : Cube (Fin n) → ℝ) :
    (𝔼 x, reindex π f x) = 𝔼 x, f x :=
  Fintype.expect_equiv (cubePerm π) _ _ (fun _ => rfl)

 theorem cutoffInfluence_reindex {n : ℕ} (π : Equiv.Perm (Fin n)) (f : Cube (Fin n) → ℝ)
    (K : ℕ) (i : Fin n) :
    cutoffInfluence K i (reindex π f) = cutoffInfluence K (π.symm i) f := by
  classical
  unfold cutoffInfluence
  simp only [sum_filter, coefficient_reindex]
  apply Fintype.sum_equiv (cubePerm π)
  intro s
  simp [degree_cubePerm]

 theorem cutoffInfluence_nonneg {n : ℕ} (K : ℕ) (i : Fin n) (f : Cube (Fin n) → ℝ) :
    0 ≤ cutoffInfluence K i f :=
  sum_nonneg (fun _ _ => sq_nonneg _)

namespace Game
variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E] {q : ℕ}

/-- A real weighted averaging of all pulled-back odd long codes at a right
question. The graph/test itself uses only rational probabilities. -/
noncomputable def averageCode (G : Game X Y E q) (f : X → Cube (Fin q) → ℝ)
    (y : Y) (z : Cube (Fin q)) : ℝ :=
  (G.edgeLaw y).avg (fun e => reindex (G.permutation e) (f (G.source e)) z)

 theorem averageCode_bounded (G : Game X Y E q) (f : X → Cube (Fin q) → ℝ)
    (hf : ∀ x z, f x z ∈ Set.Icc (-1 : ℝ) 1) (y : Y) (z : Cube (Fin q)) :
    G.averageCode f y z ∈ Set.Icc (-1 : ℝ) 1 :=
  (G.edgeLaw y).avg_mem (fun e => hf (G.source e) _)

 theorem averageCode_mean (G : Game X Y E q) (f : X → Cube (Fin q) → ℝ)
    (hf : ∀ x, (𝔼 z, f x z) = 0) (y : Y) : (𝔼 z, G.averageCode f y z) = 0 := by
  unfold averageCode
  rw [Law.avg_expect]
  simp_rw [mean_reindex, hf]
  exact Law.avg_const _ _

 theorem averageCode_influence (G : Game X Y E q) (f : X → Cube (Fin q) → ℝ)
    (K : ℕ) (y : Y) (i : Fin q) :
    cutoffInfluence K i (G.averageCode f y) ≤ (G.edgeLaw y).avg (fun e =>
      cutoffInfluence K ((G.permutation e).symm i) (f (G.source e))) := by
  apply (Law.cutoffInfluence_avg (G.edgeLaw y) _ K i).trans_eq
  simp_rw [cutoffInfluence_reindex]

/-- Low-degree Fourier influence decodes an actual labeling. There is no
assumed decoder or hardness assertion in this inequality. -/
 theorem decoding_bound (G : Game X Y E q) (hq : 0 < q) (K : ℕ)
    (f : X → Cube (Fin q) → ℝ) (hf : ∀ x z, f x z ∈ Set.Icc (-1 : ℝ) 1)
    (δ : ℝ) (hsound : G.Sound δ) (ly : Y → Fin q) :
    G.rightLaw.avg (fun y => (G.edgeLaw y).avg (fun e =>
      cutoffInfluence K ((G.permutation e).symm (ly y)) (f (G.source e)))) ≤ (K : ℝ) * δ := by
  classical
  let : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let P (x : X) (i : Fin q) : ℝ := cutoffInfluence K i (f x)
  let score (x : X) (i : Fin q) : ℝ := G.rightLaw.avg (fun y =>
    (G.edgeLaw y).avg (fun e => if G.source e = x then
      (if G.permutation e i = ly y then 1 else 0) else 0))
  have hP (x : X) (i : Fin q) : 0 ≤ P x i := cutoffInfluence_nonneg _ _ _
  have hPsum (x : X) : (∑ i, P x i) ≤ (K : ℝ) := sum_cutoffInfluences K (f x) (hf x)
  have hscore (x : X) (i : Fin q) : 0 ≤ score x i := by
    apply Law.avg_nonneg
    intro y
    apply Law.avg_nonneg
    intro e
    split_ifs <;> norm_num
  have hmax (x : X) : ∃ i : Fin q, ∀ j, score x j ≤ score x i := by
    obtain ⟨i, _, hi⟩ := exists_max_image univ (score x) univ_nonempty
    exact ⟨i, fun j => hi j (mem_univ _)⟩
  choose lx hlx using hmax
  have hweighted (x : X) : (∑ i, P x i * score x i) ≤ (K : ℝ) * score x (lx x) := by
    calc
      _ ≤ ∑ i, P x i * score x (lx x) :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hlx x i) (hP x i))
      _ = (∑ i, P x i) * score x (lx x) := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hPsum x) (hscore x (lx x))
  have htotal : (∑ x, score x (lx x)) = G.satisfied lx ly := by
    dsimp [score, satisfied]
    simp_rw [← Law.avg_sum]
    congr 1
    funext y
    congr 1
    funext e
    simp
  have hinfluence : (∑ x, ∑ i, P x i * score x i) =
      G.rightLaw.avg (fun y => (G.edgeLaw y).avg (fun e =>
        P (G.source e) ((G.permutation e).symm (ly y)))) := by
    calc
      _ = ∑ x, ∑ i, G.rightLaw.avg (fun y => (G.edgeLaw y).avg (fun e =>
          P x i * (if G.source e = x then (if G.permutation e i = ly y then 1 else 0) else 0))) := by
        simp only [Law.avg_smul, score]
      _ = G.rightLaw.avg (fun y => (G.edgeLaw y).avg (fun e =>
          ∑ x, ∑ i, P x i * (if G.source e = x then (if G.permutation e i = ly y then 1 else 0) else 0))) := by
        simp_rw [Law.avg_sum]
      _ = _ := by
        congr 1
        funext y
        congr 1
        funext e
        simp only [← Equiv.eq_symm_apply, mul_ite, mul_one, mul_zero]
        simp
  change G.rightLaw.avg (fun y => (G.edgeLaw y).avg (fun e =>
    P (G.source e) ((G.permutation e).symm (ly y)))) ≤ _
  rw [← hinfluence]
  calc
    _ ≤ ∑ x, (K : ℝ) * score x (lx x) := sum_le_sum (fun x _ => hweighted x)
    _ = (K : ℝ) * G.satisfied lx ly := by rw [← mul_sum, htotal]
    _ ≤ (K : ℝ) * δ := mul_le_mul_of_nonneg_left (hsound lx ly) (Nat.cast_nonneg _)

end Game
end OptimalMaxCut.LongCode

end

end OAISrc

end

-- TestCut.lean
section

namespace OAISrc

noncomputable section
namespace OptimalMaxCut.LongCode
open scoped BigOperators
open Finset MaxCutGames.Foundations.Hastad OptimalMaxCut.Analytic
open OptimalMaxCut.GaussianBellman OptimalMaxCut.MISProof

 theorem stability_nonneg {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (f : Cube (Fin n) → ℝ) :
    0 ≤ stability t f := by
  exact sum_nonneg (fun s _ => mul_nonneg (pow_nonneg ht _) (sq_nonneg _))

 theorem stability_le_one {n : ℕ} (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (f : Cube (Fin n) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) :
    stability t f ≤ 1 := by
  apply le_trans _ (spectral_energy_le_one f hf)
  apply sum_le_sum
  intro s _
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ht.1 ht.2)

 theorem corrAverage_sub (t : ℝ) (n : ℕ) (F G : BitCube n → BitCube n → ℝ) :
    corrAverage t n (fun x y => F x y - G x y) = corrAverage t n F - corrAverage t n G := by
  have he (x y : BitCube n) : F x y - G x y = F x y + G x y * (-1) := by ring
  simp_rw [he, corrAverage_add, corrAverage_mul_const]
  ring

 theorem corrAverage_swap (t : ℝ) (n : ℕ) (F : BitCube n → BitCube n → ℝ) :
    corrAverage t n (fun x y => F y x) = corrAverage t n F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [corrAverage]
    rw [ih]
    congr 1
    funext x y
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    congr 1
    simp only [bitPairWeight]
    ring

 theorem correlation_antipode (t : ℝ) {n : ℕ} (f : Cube (Fin n) → ℝ) :
    corrAverage t n (fun x y => f x * f (antipode y)) =
      stability t (evenPart f) - stability t (oddPart f) := by
  have hp (x y : Cube (Fin n)) : f x * f (antipode y) =
      (evenPart f x * evenPart f y - oddPart f x * oddPart f y) +
        (oddPart f x * evenPart f y - evenPart f x * oddPart f y) := by
    unfold evenPart oddPart
    ring
  have hs : corrAverage t n (fun x y => oddPart f x * evenPart f y) =
      corrAverage t n (fun x y => evenPart f x * oddPart f y) := by
    simpa only [mul_comm] using corrAverage_swap t n (fun x y => evenPart f x * oddPart f y)
  simp_rw [hp]
  rw [corrAverage_add, corrAverage_sub, corrAverage_sub, hs,
    corrAverage_stability, corrAverage_stability]
  ring

namespace Game
variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E] {q : ℕ}

 theorem oddPart_averageCode (G : Game X Y E q) (f : X → Cube (Fin q) → ℝ) (y : Y) :
    oddPart (G.averageCode f y) = G.averageCode (fun x => oddPart (f x)) y := by
  funext z
  simp only [oddPart, averageCode, reindex, Law.avg_div, Law.avg_sub]
  rfl

/-- Value of the usual correlated long-code Max-Cut test, before aggregating
its finite rational outcomes into graph weights. -/
noncomputable def testCut (G : Game X Y E q) (t : ℝ) (f : X → Cube (Fin q) → ℝ) : ℝ :=
  G.rightLaw.avg (fun y => (1 - corrAverage t q (fun z z' =>
    G.averageCode f y z * G.averageCode f y (antipode z'))) / 2)

 theorem testCut_stability (G : Game X Y E q) (t : ℝ) (f : X → Cube (Fin q) → ℝ) :
    G.testCut t f = 1 / 2 +
      G.rightLaw.avg (fun y => stability t (G.averageCode (fun x => oddPart (f x)) y)) / 2 -
      G.rightLaw.avg (fun y => stability t (evenPart (G.averageCode f y))) / 2 := by
  unfold testCut
  simp_rw [correlation_antipode, oddPart_averageCode]
  simp only [Law.avg_div, Law.avg_sub, Law.avg_const]
  ring

 theorem testCut_le_stability (G : Game X Y E q) (t : ℝ) (ht : 0 ≤ t)
    (f : X → Cube (Fin q) → ℝ) :
    G.testCut t f ≤ (1 +
      G.rightLaw.avg (fun y => stability t (G.averageCode (fun x => oddPart (f x)) y))) / 2 := by
  rw [testCut_stability]
  have h : 0 ≤ G.rightLaw.avg (fun y => stability t (evenPart (G.averageCode f y))) :=
    G.rightLaw.avg_nonneg (fun _ => stability_nonneg t ht _)
  linarith

/-- Dimension-uniform soundness, with an actual Fourier-influence decoding
proof. Every input game soundness bound feeds the finite long-code cut test. -/
 theorem stability_soundness (G : Game X Y E q) (hq : 0 < q)
    {t ξ τ : ℝ} {K : ℕ} (ht : 0 < t) (ht1 : t < 1) (hξ : 0 < ξ) (hτ : 0 < τ)
    (hMIS : ∀ (n : ℕ) (h : Cube (Fin n) → ℝ),
      (∀ x, -1 ≤ h x ∧ h x ≤ 1) → (𝔼 x, h x) = 0 →
      (∀ i, cutoffInfluence K i h < τ) → stability t h ≤ 2 / Real.pi * Real.arcsin t + ξ)
    (f : X → Cube (Fin q) → ℝ) (hf : ∀ x z, f x z ∈ Set.Icc (-1 : ℝ) 1)
    (hm : ∀ x, (𝔼 z, f x z) = 0) (δ : ℝ) (hsound : G.Sound δ) :
    G.rightLaw.avg (fun y => stability t (G.averageCode f y)) ≤
      2 / Real.pi * Real.arcsin t + ξ + (K : ℝ) * δ / τ := by
  classical
  let : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hp (y : Y) : ∃ i : Fin q, ∀ j,
      cutoffInfluence K j (G.averageCode f y) ≤ cutoffInfluence K i (G.averageCode f y) := by
    obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => cutoffInfluence K i (G.averageCode f y)) univ_nonempty
    exact ⟨i, fun j => hi j (mem_univ _)⟩
  choose ly hly using hp
  have hB : 0 ≤ 2 / Real.pi * Real.arcsin t + ξ := by
    have h := Real.arcsin_nonneg.mpr ht.le
    positivity
  have hy (y : Y) : stability t (G.averageCode f y) ≤ 2 / Real.pi * Real.arcsin t + ξ +
      cutoffInfluence K (ly y) (G.averageCode f y) / τ := by
    by_cases h : ∀ i, cutoffInfluence K i (G.averageCode f y) < τ
    · have hmis := hMIS q (G.averageCode f y) (G.averageCode_bounded f hf y)
        (G.averageCode_mean f hm y) h
      have hnon : 0 ≤ cutoffInfluence K (ly y) (G.averageCode f y) / τ :=
        div_nonneg (cutoffInfluence_nonneg _ _ _) hτ.le
      linarith
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hmτ := hi.trans (hly y i)
      have hratio : 1 ≤ cutoffInfluence K (ly y) (G.averageCode f y) / τ :=
        (le_div_iff₀ hτ).mpr (by simpa using hmτ)
      have hstab := stability_le_one t ⟨ht.le, ht1.le⟩ (G.averageCode f y) (G.averageCode_bounded f hf y)
      linarith
  calc
    _ ≤ G.rightLaw.avg (fun y => 2 / Real.pi * Real.arcsin t + ξ +
        cutoffInfluence K (ly y) (G.averageCode f y) / τ) := G.rightLaw.avg_mono hy
    _ = 2 / Real.pi * Real.arcsin t + ξ +
        G.rightLaw.avg (fun y => cutoffInfluence K (ly y) (G.averageCode f y)) / τ := by
      rw [Law.avg_add, Law.avg_const, Law.avg_div]
    _ ≤ 2 / Real.pi * Real.arcsin t + ξ +
        G.rightLaw.avg (fun y => (G.edgeLaw y).avg (fun e =>
          cutoffInfluence K ((G.permutation e).symm (ly y)) (f (G.source e)))) / τ := by
      gcongr
      exact G.rightLaw.avg_mono (fun y => G.averageCode_influence f K y (ly y))
    _ ≤ _ := by
      gcongr
      exact G.decoding_bound hq K f hf δ hsound ly

/-- The MIS threshold and low-degree cutoff are actually proved, not supplied
as assumptions. This theorem is the soundness component of the main reduction. -/
 theorem exists_test_soundness (t ξ : ℝ) (ht : 0 < t) (ht1 : t < 1) (hξ : 0 < ξ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
      (q : ℕ) (_hq : 0 < q) (G : Game X Y E q), G.Sound δ →
      ∀ f : X → Cube (Fin q) → ℝ, (∀ x z, f x z ∈ Set.Icc (-1 : ℝ) 1) →
        G.testCut t f ≤ (1 + 2 / Real.pi * Real.arcsin t) / 2 + ξ := by
  obtain ⟨K, hK, τ, hτ, hMIS⟩ := majority_is_stablest t ht ht1 ξ hξ
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  refine ⟨ξ * τ / K, by positivity, ?_⟩
  intro X Y E _ _ _ q hq G hs f hf
  have ho (x : X) (z : Cube (Fin q)) := oddPart_bounded (f x) (hf x) z
  have hb := G.stability_soundness hq ht ht1 hξ hτ hMIS (fun x => oddPart (f x)) ho
    (fun x => oddPart_mean (f x)) (ξ * τ / K) hs
  have he : (K : ℝ) * (ξ * τ / K) / τ = ξ := by field_simp
  rw [he] at hb
  have hc := G.testCut_le_stability t ht.le f
  linarith

end Game
end OptimalMaxCut.LongCode

end

end OAISrc

end

-- BitPairWeightQ.lean
section

namespace OAISrc

noncomputable section
namespace OptimalMaxCut.LongCode
open scoped BigOperators
open Finset MaxCutGames.Foundations.Hastad
open OptimalMaxCut.GaussianBellman OptimalMaxCut.MISProof

def bitPairWeightQ (t : ℚ) (a b : Bool) : ℚ :=
  (1 + t * (if a then -1 else 1) * (if b then -1 else 1)) / 4

def corrAverageQ (t : ℚ) : (n : ℕ) → (Cube (Fin n) → Cube (Fin n) → ℚ) → ℚ
  | 0, F => F default default
  | n + 1, F => corrAverageQ t n (fun x y =>
      ∑ a : Bool, ∑ b : Bool, bitPairWeightQ t a b * F (Fin.cons a x) (Fin.cons b y))

 theorem bitPairWeightQ_cast (t : ℚ) (a b : Bool) : (bitPairWeightQ t a b : ℝ) = bitPairWeight t a b := by
  cases a <;> cases b <;> simp [bitPairWeightQ, bitPairWeight, sign]

 theorem corrAverageQ_cast (t : ℚ) (n : ℕ) (F : Cube (Fin n) → Cube (Fin n) → ℚ) :
    (corrAverageQ t n F : ℝ) = corrAverage t n (fun x y => (F x y : ℝ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [corrAverageQ, ih, Rat.cast_sum, Rat.cast_mul, bitPairWeightQ_cast, corrAverage]

 theorem corrAverageQ_const (t : ℚ) (n : ℕ) (a : ℚ) : corrAverageQ t n (fun _ _ => a) = a := by
  apply Rat.cast_injective (α := ℝ)
  rw [corrAverageQ_cast, corrAverage_fst, Fintype.expect_const]

 theorem corrAverageQ_nonneg {t : ℚ} (ht : t ∈ Set.Icc (-1 : ℚ) 1) (n : ℕ)
    (F : Cube (Fin n) → Cube (Fin n) → ℚ) (hF : ∀ x y, 0 ≤ F x y) :
    0 ≤ corrAverageQ t n F := by
  have ht' : (t : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩
  have hh : corrAverage (t : ℝ) n (fun _ _ => (0 : ℝ)) ≤
      corrAverage t n (fun x y => (F x y : ℝ)) :=
    corrAverage_mono ht' n (fun x y => by exact_mod_cast hF x y)
  rw [corrAverage_fst, Fintype.expect_const, ← corrAverageQ_cast] at hh
  exact_mod_cast hh

 theorem corrAverageQ_sum {I : Type*} [Fintype I] (t : ℚ) (n : ℕ)
    (F : I → Cube (Fin n) → Cube (Fin n) → ℚ) :
    corrAverageQ t n (fun x y => ∑ i, F i x y) = ∑ i, corrAverageQ t n (F i) := by
  apply Rat.cast_injective (α := ℝ)
  simp only [Rat.cast_sum, corrAverageQ_cast, corrAverage_sum]

/-- The joint law of all paired cube inputs, with actual rational point masses. -/
def jointLaw (t : ℚ) (ht : t ∈ Set.Icc (-1 : ℚ) 1) (n : ℕ) : Law (Cube (Fin n) × Cube (Fin n)) where
  weight p := corrAverageQ t n (fun x y => if (x, y) = p then 1 else 0)
  nonneg p := corrAverageQ_nonneg ht n _ (fun _ _ => by split_ifs <;> norm_num)
  total := by
    rw [← corrAverageQ_sum]
    simpa using corrAverageQ_const t n 1

 theorem jointLaw_average (t : ℚ) (ht : t ∈ Set.Icc (-1 : ℚ) 1) (n : ℕ)
    (F : Cube (Fin n) → Cube (Fin n) → ℝ) :
    (jointLaw t ht n).avg (fun p => F p.1 p.2) = corrAverage t n F := by
  unfold Law.avg jointLaw
  simp only [corrAverageQ_cast, apply_ite Rat.cast, Rat.cast_one, Rat.cast_zero]
  calc
    _ = ∑ p : Cube (Fin n) × Cube (Fin n), corrAverage t n (fun x y =>
        (if (x, y) = p then (1 : ℝ) else 0) * F p.1 p.2) := by
      simp only [corrAverage_mul_const]
    _ = corrAverage t n (fun x y => ∑ p : Cube (Fin n) × Cube (Fin n),
        (if (x, y) = p then (1 : ℝ) else 0) * F p.1 p.2) := (corrAverage_sum _ _ _ _).symm
    _ = _ := by simp

namespace Law
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Finite conditional sampling; both the law and all output masses are rational. -/
def bind (p : Law I) (q : I → Law J) : Law (I × J) where
  weight x := p.weight x.1 * (q x.1).weight x.2
  nonneg x := mul_nonneg (p.nonneg _) ((q _).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, Law.total, mul_one]

 theorem bind_average (p : Law I) (q : I → Law J) (F : I × J → ℝ) :
    (p.bind q).avg F = p.avg (fun i => (q i).avg (fun j => F (i,j))) := by
  simp only [avg, bind, Rat.cast_mul, Fintype.sum_prod_type, mul_sum, mul_assoc]

 theorem corrAverage_avg (p : Law I) (t : ℝ) (n : ℕ)
    (F : I → Cube (Fin n) → Cube (Fin n) → ℝ) :
    corrAverage t n (fun x y => p.avg (fun i => F i x y)) = p.avg (fun i => corrAverage t n (F i)) := by
  simp only [avg, corrAverage_sum, corrAverage_const_mul]

end Law

namespace Game
variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E] {q : ℕ}

/-- Every atom records exactly the finite random choices made by the long-code
Max-Cut test. In particular no real random numbers occur in the construction. -/
def sampleLaw (G : Game X Y E q) (t : ℚ) (ht : t ∈ Set.Icc (-1 : ℚ) 1) :
    Law (Y × (E × (E × (Cube (Fin q) × Cube (Fin q))))) :=
  G.rightLaw.bind (fun y => (G.edgeLaw y).bind (fun _ =>
    (G.edgeLaw y).bind (fun _ => jointLaw t ht q)))

/-- The two actual graph vertices queried at each test atom. -/
def queries (G : Game X Y E q)
    (a : Y × (E × (E × (Cube (Fin q) × Cube (Fin q))))) :
    (X × Cube (Fin q)) × (X × Cube (Fin q)) :=
  ((G.source a.2.1, cubePerm (G.permutation a.2.1) a.2.2.2.1),
   (G.source a.2.2.1, cubePerm (G.permutation a.2.2.1) (antipode a.2.2.2.2)))

 theorem testCut_expanded (G : Game X Y E q) (t : ℝ) (f : X → Cube (Fin q) → ℝ) :
    G.testCut t f = G.rightLaw.avg (fun y => (G.edgeLaw y).avg (fun e =>
      (G.edgeLaw y).avg (fun e' => corrAverage t q (fun z z' =>
        (1 - f (G.source e) (cubePerm (G.permutation e) z) *
          f (G.source e') (cubePerm (G.permutation e') (antipode z'))) / 2)))) := by
  have hp : ∀ y z z', G.averageCode f y z * G.averageCode f y (antipode z') =
      (G.edgeLaw y).avg (fun e => (G.edgeLaw y).avg (fun e' =>
      f (G.source e) (cubePerm (G.permutation e) z) *
        f (G.source e') (cubePerm (G.permutation e') (antipode z')))) := by
    intro y z z'
    simp only [averageCode, reindex, Law.avg_mul, Law.avg_smul]
  unfold testCut
  simp_rw [hp, Law.corrAverage_avg]
  simp_rw [div_eq_mul_inv, corrAverage_mul_const, corrAverage_sub,
    corrAverage_fst, Fintype.expect_const, Law.avg_mul, Law.avg_sub, Law.avg_const]

/-- The analytic test value is exactly the expectation over explicit rational
atoms. This identity will be used to aggregate a genuine finite graph. -/
 theorem testCut_sampleLaw (G : Game X Y E q) (t : ℚ) (ht : t ∈ Set.Icc (-1 : ℚ) 1)
    (f : X → Cube (Fin q) → ℝ) :
    G.testCut t f = (G.sampleLaw t ht).avg (fun a =>
      (1 - f (G.queries a).1.1 (G.queries a).1.2 *
        f (G.queries a).2.1 (G.queries a).2.2) / 2) := by
  rw [testCut_expanded]
  simp only [sampleLaw, Law.bind_average, queries]
  congr 1; funext y
  congr 1; funext e
  congr 1; funext e'
  exact (jointLaw_average t ht q _).symm

end Game
end OptimalMaxCut.LongCode

end

end OAISrc

end

-- GridChecked.lean
section
/- Adapted from OpenAI, math 3344da59991ed94f9ba711217b29c1d760badfa6,
   Estimates/Dictator.lean (dictator completeness and weighted soundness/completeness).
   See LICENSE.openai. The pinned source closure of Graphs/TestCut.lean and
   Encoding/BitPairWeightQ.lean is compiled unchanged except for the root namespace
   OAI -> OAISrc and three Lean v4.33.1 compatibility shims (OAI/Compat.lean). -/

namespace OAISrc
noncomputable section
namespace OptimalMaxCut.LongCode
open scoped BigOperators
open Finset MaxCutGames.Foundations.Hastad
open OptimalMaxCut.GaussianBellman OptimalMaxCut.MISProof

 theorem bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> norm_num [bitSign]

 theorem corrAverage_coordinate (t : ℝ) {n : ℕ} (i : Fin n) :
    corrAverage t n (fun x y => bitSign (x i) * bitSign (y i)) = t := by
  classical
  let s : Cube (Fin n) := fun j => decide (j = i)
  have hw (x : Cube (Fin n)) : walsh s x = bitSign (x i) := by
    have he (j : Fin n) : bitSign (s j && x j) = if j = i then bitSign (x i) else 1 := by
      by_cases h : j = i <;> simp [s, h, bitSign]
    simp only [walsh, he]
    simp
  have hd : Analytic.degree s = 1 := by
    have hs : univ.filter (fun j => s j = true) = {i} := by ext j; simp [s]
    rw [Analytic.degree, hs, card_singleton]
  simpa [hw, hd] using corrAverage_walsh t n s s

namespace Game
variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E] {q : ℕ}

/-- The honest assignment is an actual Boolean cut (coordinate dictators). -/
def dictator (lx : X → Fin q) (x : X) (z : Cube (Fin q)) : ℝ := bitSign (z (lx x))

 theorem testCut_complete (G : Game X Y E q) (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (lx : X → Fin q) (ly : Y → Fin q) :
    (1 + t) / 2 - 2 * (1 - G.satisfied lx ly) ≤ G.testCut t (dictator lx) := by
  classical
  let P (e e' : E) := corrAverage t q (fun z z' =>
      (1 - dictator lx (G.source e) (cubePerm (G.permutation e) z) *
        dictator lx (G.source e') (cubePerm (G.permutation e') (antipode z'))) / 2)
  let bad (y : Y) (e : E) : ℝ := if G.permutation e (lx (G.source e)) = ly y then 0 else 1
  have hP (e e' : E) : 0 ≤ P e e' := by
    have h := corrAverage_mono ht q (F := fun _ _ => 0)
      (G := fun z z' => (1 - dictator lx (G.source e) (cubePerm (G.permutation e) z) *
        dictator lx (G.source e') (cubePerm (G.permutation e') (antipode z'))) / 2)
      (fun z z' => by
        dsimp [dictator, cubePerm, antipode, bitSign]
        split_ifs <;> norm_num)
    simpa only [corrAverage_fst, Fintype.expect_const] using h
  have hgood (y : Y) (e e' : E)
      (he : G.permutation e (lx (G.source e)) = ly y)
      (he' : G.permutation e' (lx (G.source e')) = ly y) : P e e' = (1 + t) / 2 := by
    dsimp [P, dictator, cubePerm, antipode]
    simp only [he, he', bitSign_not, mul_neg, sub_neg_eq_add, div_eq_mul_inv,
      corrAverage_mul_const, corrAverage_add, corrAverage_fst, Fintype.expect_const,
      corrAverage_coordinate]
  have hp (y : Y) (e e' : E) : (1 + t) / 2 - bad y e - bad y e' ≤ P e e' := by
    by_cases he : G.permutation e (lx (G.source e)) = ly y
    · by_cases he' : G.permutation e' (lx (G.source e')) = ly y
      · simp only [bad, ite_eq_left he, ite_eq_left he', sub_zero, hgood y e e' he he', le_refl]
      · simp only [bad, ite_eq_left he, ite_eq_right he', sub_zero]
        linarith [hP e e', ht.2]
    · by_cases he' : G.permutation e' (lx (G.source e')) = ly y
      · simp only [bad, ite_eq_right he, ite_eq_left he', sub_zero]
        linarith [hP e e', ht.2]
      · simp only [bad, ite_eq_right he, ite_eq_right he']
        linarith [hP e e', ht.2]
  have hbad : G.rightLaw.avg (fun y => (G.edgeLaw y).avg (bad y)) = 1 - G.satisfied lx ly := by
    have hh (y : Y) (e : E) : bad y e = 1 -
      (if G.permutation e (lx (G.source e)) = ly y then (1 : ℝ) else 0) := by
      dsimp [bad]; split_ifs <;> norm_num
    change G.rightLaw.avg (fun y => (G.edgeLaw y).avg (fun e => bad y e)) = _
    simp only [hh, Law.avg_sub, Law.avg_const, satisfied]
  rw [testCut_expanded]
  have h := G.rightLaw.avg_mono (fun y => (G.edgeLaw y).avg_mono (fun e =>
    (G.edgeLaw y).avg_mono (fun e' => hp y e e')))
  simp only [Law.avg_sub, Law.avg_const, hbad] at h
  dsimp only [P] at h
  linarith

end Game
end OptimalMaxCut.LongCode
end
end OAISrc

namespace OAI.OptimalMaxCut.LongCode
open Finset Unweighted
open OAISrc.MaxCutGames.Foundations.Hastad (bitSign)

namespace Transfer
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E] {q N : ℕ}

/-- The concrete Layer law/game, viewed as the identical pinned-source structure. -/
def law {I : Type} [Fintype I] (p : Law I) : OAISrc.OptimalMaxCut.LongCode.Law I :=
  ⟨p.weight, p.nonneg, p.total⟩

def game (G : Game X Y E q) : OAISrc.OptimalMaxCut.LongCode.Game X Y E q :=
  ⟨law G.rightLaw, fun y => law (G.edgeLaw y), G.source, G.permutation⟩

theorem satisfied_eq (G : Game X Y E q) (lx : X → Fin q) (ly : Y → Fin q) :
    (game G).satisfied lx ly = G.satisfied lx ly := rfl

theorem sound (G : Game X Y E q) (δ : ℝ) (h : G.Sound δ) : (game G).Sound δ :=
  fun lx ly => (satisfied_eq G lx ly).trans_le (h lx ly)

theorem corrAverageQ_eq (t : ℚ) (n : ℕ) : ∀ F : Cube (Fin n) → Cube (Fin n) → ℚ,
    corrAverageQ t n F = OAISrc.OptimalMaxCut.LongCode.corrAverageQ t n F := by
  induction n with
  | zero => intro F; rfl
  | succ n ih =>
    intro F
    change corrAverageQ t n _ = OAISrc.OptimalMaxCut.LongCode.corrAverageQ t n _
    rw [ih]
    rfl

theorem sampleLaw_weight (G : Game X Y E q) (t : ℚ) (ht : t ∈ Set.Icc (-1 : ℚ) 1)
    (a : Game.Sample Y E q) :
    (G.sampleLaw t ht).weight a = ((game G).sampleLaw t ht).weight a := by
  change G.rightLaw.weight a.1 * ((G.edgeLaw a.1).weight a.2.1 *
      ((G.edgeLaw a.1).weight a.2.2.1 * corrAverageQ t q _)) =
    G.rightLaw.weight a.1 * ((G.edgeLaw a.1).weight a.2.1 *
      ((G.edgeLaw a.1).weight a.2.2.1 * OAISrc.OptimalMaxCut.LongCode.corrAverageQ t q _))
  rw [corrAverageQ_eq]

theorem weightedCut_testCut (G : Game X Y E q) (t : ℚ) (ht : t ∈ Set.Icc (-1 : ℚ) 1)
    (enum : X × Cube (Fin q) ≃ Fin N) (σ : Fin N → Bool) :
    weightedCut (fun u v => (G.weights t ht enum u v : ℝ)) σ =
      (game G).testCut t (fun x z => bitSign (σ (enum (x,z)))) := by
  rw [Game.weights, aggregate_cut, Game.edgeDistribution, Law.push_average,
    (game G).testCut_sampleLaw t ht]
  unfold Law.avg OAISrc.OptimalMaxCut.LongCode.Law.avg
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hq : (game G).queries a = G.queries a := rfl
  rw [sampleLaw_weight G t ht a]
  dsimp only
  rw [hq]
  congr 1
  cases h : σ (enum (G.queries a).1) <;> cases h' : σ (enum (G.queries a).2) <;>
    norm_num [bitSign, h, h']
end Transfer

namespace Game
open Transfer

/-- `CompleteNode`, from the source dictator completeness of the long-code test. -/
theorem completeClosed : CompleteNode := by
  intro X Y E _ _ _ q N G t ht enum lx ly
  let σ : Fin N → Bool := fun u => (enum.symm u).2 (lx (enum.symm u).1)
  have ht' : (t : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩
  have h := (game G).testCut_complete (t : ℝ) ht' lx ly
  have he : (fun x z => bitSign (σ (enum (x,z)))) =
      OAISrc.OptimalMaxCut.LongCode.Game.dictator lx := by
    funext x z; simp [σ, OAISrc.OptimalMaxCut.LongCode.Game.dictator]
  rw [satisfied_eq, ← he, ← weightedCut_testCut G t ht enum σ] at h
  exact h.trans (weightedCut_le_max _ _)

/-- `SoundNode`, from the source Majority-Is-Stablest test soundness. -/
theorem soundClosed : SoundNode := by
  intro t ht ht1 ξ hξ
  obtain ⟨δ, hδ, hbound⟩ := OAISrc.OptimalMaxCut.LongCode.Game.exists_test_soundness (t : ℝ) ξ
    (by exact_mod_cast ht) (by exact_mod_cast ht1) hξ
  refine ⟨δ, hδ, ?_⟩
  intro X Y E _ _ _ q N hq G enum hsound
  obtain ⟨σ, hσ⟩ := weightedMax_attained
    (fun u v => (G.weights t ⟨by linarith, ht1.le⟩ enum u v : ℝ))
  have hb := hbound q hq (game G) (Transfer.sound G δ hsound)
    (fun x z => bitSign (σ (enum (x,z)))) (by
      intro x z
      cases σ (enum (x,z)) <;> norm_num [bitSign])
  exact hσ.symm.trans_le ((weightedCut_testCut G t _ enum σ).trans_le hb)

theorem gridGapClosed : GridGap := gapAfterRound soundClosed completeClosed outputClosed
end Game
end OAI.OptimalMaxCut.LongCode

end

namespace OAI.OptimalMaxCut
theorem compactOfSourceUG (h : SourceUG) : MainStatement := mainOfGapUG LongCode.Game.gridGapClosed h
end OAI.OptimalMaxCut

namespace ExactGap
open OAI OAI.OptimalMaxCut OAI.MaxCutGames OAI.MaxCutGames.BinaryFormula OAI.MaxCutGames.BinaryEncoding OMA.S_oeis_a203914
def simple (G : Graph) : SimpleGraph (Fin G.vertices) where
  Adj u v := G.adj u v = true
  symm.symm u v h := by rwa [G.symmetric v u]
  loopless.irrefl u := by simp [G.loopless]

theorem rowBits (G : Graph) : graphBits (simple G) =
    (List.finRange G.vertices).flatMap (fun u => (List.finRange G.vertices).map (G.adj u)) := by
  classical
  unfold graphBits
  congr 1
  funext u
  congr 1
  funext v
  cases h : G.adj u v <;> simp [simple, h]

theorem cut_eq (G : Graph) (c : Fin G.vertices → Bool) : cutSize (simple G) c = G.cutSize c := by
  classical
  unfold cutSize Graph.cutSize
  rw [← Finset.sum_product']
  simp only [Finset.sum_boole, Finset.univ_product_univ]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem opt_eq (G : Graph) : maxCut (simple G) = G.maxCut := by
  classical
  rw [maxCut, Graph.maxCut, Finset.sup_image, funext (cut_eq G)]
  rfl

theorem delim (w : List Bool) : delimit w = frame w := by induction w with | nil => rfl | cons b w ih => simp [delimit,frame,ih]
end ExactGap

namespace PhaseTransfer
open OAI OAI.OptimalMaxCut OAI.MaxCutGames OAI.MaxCutGames.Foundations OAI.MaxCutGames.Foundations.Target OAI.MaxCutGames.Foundations.Complexity OAI.OptimalMaxCut.LongCode OAI.OptimalMaxCut.LongCode.InstanceAdapter OMA.S_oeis_a203914 Turing
abbrev E (n q : ℕ) := Fin n × Fin n × Equiv.Perm (Fin q)
abbrev I (q : ℕ) := Σ n : ℕ, List (E n q)
def cv {n q} (e : E n q) : Constraint n q := ⟨e.1,e.2.1,⟨Vector.ofFn e.2.2,Vector.ofFn e.2.2.symm,by simp,by simp⟩⟩
def inst {q} (p : I q) (h : p.2 ≠ []) : Instance q := ⟨p.1,p.2.map cv,by simpa⟩
def enc {q} (p : I q) := ([p.1,q,p.2.length] ++ p.2.flatMap (fun (u,v,π) => [u.val,v.val] ++ (List.finRange q).map (fun i => (π i).val))).flatMap (fun n => List.replicate n true ++ [false])
theorem words (xs : List Nat) : encodeWords xs = xs.flatMap encodeWord := by induction xs <;> simp_all [encodeWords]
theorem bits {q} (p : I q) (h) : gameBits (inst p h) = enc p := by
  simp [gameBits,gameWords,inst,enc,words,List.flatMap_map,Function.comp_def,constraintWords,tableWords,cv,encodeWord,Vector.toList_ofFn,List.ofFn_eq_map,List.map_map]
  rfl
theorem count {n q} (es : List (E n q)) (l : Fin n → Fin q) : countSatisfied l (es.map cv) = (es.filter (fun (u,v,π) => decide (π (l u) = l v))).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.2.2 (l e.1) = l e.2.1 <;> simp [countSatisfied,Constraint.satisfied,cv,h,ih,Nat.add_comm]
noncomputable def bip {q} (p : I q) (h) (hn : (p.2.map (fun e => (e.1,e.2.1))).Nodup)
    (hs : ∃ side : Fin p.1 → Bool, ∀ e ∈ p.2, side e.1 = false ∧ side e.2.1 = true) : Explicit.MachineOutputContract.SimpleBipartite (inst p h) where
  side := hs.choose
  sourceSide i := by
    change hs.choose ((p.2.map cv)[i.val]).source = false
    simpa [inst,Fin.getElem_fin,cv] using (hs.choose_spec _ (List.getElem_mem (l := p.2) (n := i.val) (by simpa [inst] using i.isLt))).1
  targetSide i := by
    change hs.choose ((p.2.map cv)[i.val]).target = true
    simpa [inst,Fin.getElem_fin,cv] using (hs.choose_spec _ (List.getElem_mem (l := p.2) (n := i.val) (by simpa [inst] using i.isLt))).2
  endpoints_injective := by
    intro i j hij
    have hi : i.val < (p.2.map (fun e => (e.1,e.2.1))).length := by simpa [inst] using i.isLt
    have hj : j.val < (p.2.map (fun e => (e.1,e.2.1))).length := by simpa [inst] using j.isLt
    change (((p.2.map cv)[i.val]).source,((p.2.map cv)[i.val]).target) = (((p.2.map cv)[j.val]).source,((p.2.map cv)[j.val]).target) at hij
    apply Fin.ext
    exact congrArg (fun k : Fin (p.2.map (fun e => (e.1,e.2.1))).length => k.val) (show (⟨i.val,hi⟩ : Fin _) = ⟨j.val,hj⟩ from (List.nodup_iff_injective_getElem.mp hn) (by simpa [inst,Fin.getElem_fin,cv] using hij))
theorem consumer : OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro α ha hb
  obtain ⟨t,ε,y,n,δ,K,ht,_,_,he,he',hd,hd',hy,hn,hgap,hy',hn'⟩ := Game.gridGapClosed α ha hb
  refine ⟨ε,δ,by exact_mod_cast he,he',hd,hd',?_⟩
  rintro L ⟨q,hq,f,⟨M⟩,hw⟩
  let F := fun w => inst (f w) (hw w).1
  let M' : TM2ComputableInPolyTime id gameBits F := {
    tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
    outputsFun := fun w => by simpa only [F,bits,enc] using M.outputsFun w }
  obtain ⟨pc,_⟩ := reencode rawPrinter q t ht K
  let C := MachineSequential.composeBits M' pc
  let G := fun w => gridGraph (F w) t ht K
  let g : List Bool → ℕ × Σ n : ℕ, SimpleGraph (Fin n) := fun w => ((G w).scale,⟨(G w).graph.vertices,ExactGap.simple (G w).graph⟩)
  refine ⟨y,n,g,hy,hn,hgap,⟨⟨C.toTM2ComputableAux,C.time,?_⟩⟩,?_⟩
  · intro w
    dsimp only [g]; rw [ExactGap.rowBits]; simpa only [G,ScaledGraph.bits,BinaryEncoding.nameBits,natBits,ExactGap.delim] using C.outputsFun w
  · intro w
    obtain ⟨_,hnd,hs,hyes,hno⟩ := hw w
    dsimp only [g]; rw [ExactGap.opt_eq]
    have hp : (0:ℝ) < (G w).scale := by exact_mod_cast (G w).scale_pos
    refine ⟨(G w).scale_pos,?_,?_⟩
    · intro h
      obtain ⟨l,hl⟩ := hyes h
      apply (le_div_iff₀ hp).mp
      apply hy' (ofInstance (F w)) (vertexEquiv _ _) (anchor _)
      apply InstanceAdapter.complete
      exact ⟨l,by simpa only [F,inst,count,List.length_map] using hl⟩
    · intro h
      apply (div_le_iff₀ hp).mp
      apply hn' (by omega : 0 < q) (ofInstance (F w)) (vertexEquiv _ _) (anchor _)
      apply InstanceAdapter.sound _ (bip _ _ hnd hs)
      intro l; change Fin (f w).1 → Fin q at l
      change (countSatisfied l ((f w).2.map cv) : ℝ) / ((f w).2.map cv).length ≤ δ
      rw [count (f w).2 l,List.length_map]; exact hno h l

end PhaseTransfer

theorem OMA.solution : OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1.H2 := PhaseTransfer.consumer
