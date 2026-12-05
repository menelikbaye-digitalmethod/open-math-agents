import Mathlib

/-!
# Kechris universality and Martin's second conjecture

Source: https://mathoverflow.net/questions/275024
Credit: @tomkimberlin

The author asks whether Kechris's conjecture and Martin II by themselves give a
contradiction over ZF + DC + AD. We formulate the affirmative answer as the
nonexistence of a set model. Membership need not be externally well-founded.
We use the formulation of Martin II in Marks, Slaman and Steel, Conjecture 1.1
(https://arxiv.org/abs/1109.1875). The choice of acceptable oracle-register
numbering gives the usual Turing degrees and jump. Borel subspaces of Cantor
space present all standard Borel spaces, and Turing equivalence is itself a
countable Borel equivalence relation. Martin I is not a hypothesis.
-/

/-!
# Set-model semantics for Turing equivalence and Martin's second conjecture

The carrier and membership relation may be ill-founded from the ambient universe.
Quantifiers over plays, strategies, graphs and subsets always range over this
carrier. The only schema indexed externally is ordinary first-order syntax for
separation and replacement.
-/

namespace OMA.S_mo_275024

variable {M : Type*}

/-- The arguments of `E` are the element and the containing set, in that order. -/
def Sub (E : M → M → Prop) (a b : M) : Prop := ∀ x, E x a → E x b

def Empty (E : M → M → Prop) (z : M) : Prop := ∀ x, ¬ E x z

/-- The von Neumann successor. -/
def Succ (E : M → M → Prop) (a s : M) : Prop :=
  ∀ x, E x s ↔ E x a ∨ x = a

def InductiveSet (E : M → M → Prop) (a : M) : Prop :=
  (∃ z, Empty E z ∧ E z a) ∧ ∀ x, E x a → ∃ s, Succ E x s ∧ E s a

def IsOmega (E : M → M → Prop) (w : M) : Prop :=
  InductiveSet E w ∧ ∀ a, InductiveSet E a → Sub E w a

def IsReal (E : M → M → Prop) (w x : M) : Prop := Sub E x w

def UnorderedPair (E : M → M → Prop) (a b p : M) : Prop :=
  ∀ z, E z p ↔ z = a ∨ z = b

/-- The Kuratowski ordered pair. -/
def Pair (E : M → M → Prop) (x y p : M) : Prop :=
  ∃ s t, UnorderedPair E x x s ∧ UnorderedPair E x y t ∧ UnorderedPair E s t p

def Eval (E : M → M → Prop) (f x y : M) : Prop := ∃ p, Pair E x y p ∧ E p f

def Cartesian (E : M → M → Prop) (a b c : M) : Prop :=
  ∀ p, E p c ↔ ∃ x y, E x a ∧ E y b ∧ Pair E x y p

def Power (E : M → M → Prop) (a b : M) : Prop :=
  ∀ x, E x b ↔ Sub E x a

def RelBetween (E : M → M → Prop) (r a b : M) : Prop :=
  ∀ p, E p r → ∃ x y, E x a ∧ E y b ∧ Pair E x y p

def RelOn (E : M → M → Prop) (r a : M) : Prop := RelBetween E r a a

/-- A set-coded total single-valued graph with the indicated domain and codomain. -/
def FunOn (E : M → M → Prop) (f a b : M) : Prop :=
  RelBetween E f a b ∧ ∀ x, E x a → ∃! y, E y b ∧ Eval E f x y

/-- Pure membership-language formulas with de Bruijn indices. A quantifier
inserts its variable at index zero and shifts the older variables. -/
inductive MemFormula
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | bot
  | imp (p q : MemFormula)
  | all (p : MemFormula)

def consAssignment (x : M) (ρ : ℕ → M) : ℕ → M
  | 0 => x
  | n + 1 => ρ n

def MemFormula.realizes (E : M → M → Prop) (ρ : ℕ → M) : MemFormula → Prop
  | .eq i j => ρ i = ρ j
  | .mem i j => E (ρ i) (ρ j)
  | .bot => False
  | .imp p q => p.realizes E ρ → q.realizes E ρ
  | .all p => ∀ x, p.realizes E (consAssignment x ρ)

/-- Separation and replacement apply to every ordinary first-order formula
with arbitrary model parameters. The remaining fields are the usual ZF axioms. -/
structure ModelsZF (E : M → M → Prop) : Prop where
  extensionality : ∀ a b, (∀ x, E x a ↔ E x b) → a = b
  empty : ∃ z, Empty E z
  pairing : ∀ a b, ∃ p, UnorderedPair E a b p
  union_set : ∀ a, ∃ u, ∀ x, E x u ↔ ∃ b, E b a ∧ E x b
  power_set : ∀ a, ∃ b, Power E a b
  infinity : ∃ a, InductiveSet E a
  regularity : ∀ a, (∃ x, E x a) → ∃ y, E y a ∧ ¬ ∃ z, E z a ∧ E z y
  separation : ∀ (p : MemFormula) (ρ : ℕ → M) a, ∃ b, ∀ x,
    E x b ↔ E x a ∧ p.realizes E (consAssignment x ρ)
  replacement : ∀ (p : MemFormula) (ρ : ℕ → M) a,
    (∀ x, E x a → ∃! y, p.realizes E (consAssignment x (consAssignment y ρ))) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ p.realizes E (consAssignment x (consAssignment y ρ))

/-- Dependent choice in its pointed serial-relation form. -/
def ModelsDC (E : M → M → Prop) : Prop :=
  ∀ w, IsOmega E w → ∀ a r x₀, E x₀ a → RelOn E r a →
    (∀ x, E x a → ∃ y, E y a ∧ Eval E r x y) →
    ∃ f, FunOn E f w a ∧ (∃ z, Empty E z ∧ Eval E f z x₀) ∧
      ∀ n s x y, E n w → Succ E n s → Eval E f n x → Eval E f s y → Eval E r x y

/-- `h` is exactly the graph of the first `n` moves of `play`. -/
def HistoryAt (E : M → M → Prop) (w play n h : M) : Prop :=
  FunOn E h n w ∧ ∀ i y, E i n → E y w → (Eval E h i y ↔ Eval E play i y)

/-- A set of natural numbers containing zero whose membership alternates at
each successor. In ZF this uniquely specifies the even natural numbers. -/
def EvenNaturals (E : M → M → Prop) (w evens : M) : Prop :=
  Sub E evens w ∧ (∃ z, Empty E z ∧ E z evens) ∧
    ∀ i s, E i w → Succ E i s → (E s evens ↔ ¬ E i evens)

/-- On the designated player's turns the play agrees with the strategy at its
actual history. A strategy may also prescribe unused moves for the other player. -/
def Follows (E : M → M → Prop) (w evens strategy play : M) (first : Bool) : Prop :=
  ∀ n h y, E n w → (if first then E n evens else ¬ E n evens) →
    HistoryAt E w play n h → Eval E play n y → Eval E strategy h y

/-- Gale–Stewart determinacy for all model payoff sets on ω^ω. Histories are
finite sequences in the model's own sense, including in a nonstandard model. -/
def ModelsAD (E : M → M → Prop) : Prop :=
  ∀ w, IsOmega E w → ∃ evens histories, EvenNaturals E w evens ∧
    (∀ h, E h histories ↔ ∃ n, E n w ∧ FunOn E h n w) ∧
    ∀ payoff, (∀ play, E play payoff → FunOn E play w w) →
      (∃ strategy, FunOn E strategy histories w ∧ ∀ play, FunOn E play w w →
        Follows E w evens strategy play true → E play payoff) ∨
      (∃ strategy, FunOn E strategy histories w ∧ ∀ play, FunOn E play w w →
        Follows E w evens strategy play false → ¬ E play payoff)

end OMA.S_mo_275024

/-!
# Kechris's universality assertion inside a set model

The reals here are subsets of the internal natural numbers. We present standard
Borel spaces by Borel subsets of Cantor space. Their Borel sigma algebras are
generated by the coordinate tests; for the square use the two sets of coordinate
tests. All candidate sigma algebras, sequences for countable unions, equivalence
relations, class injections and reducing functions belong to the set model.
-/

namespace OMA.S_mo_275024

variable {M : Type*} (E : M → M → Prop)

/-- Closure under complements in S and under unions of internally countable families. -/
def InternalSigma (w S A : M) : Prop :=
  (∀ U, E U A → Sub E U S) ∧ E S A ∧
  (∀ U, E U A → ∀ V, (∀ x, E x V ↔ E x S ∧ ¬ E x U) → E V A) ∧
  ∀ f, FunOn E f w A → ∀ V,
    (∀ x, E x V ↔ ∃ n U, E n w ∧ Eval E f n U ∧ E x U) → E V A

/-- Measurability in the sigma algebra generated internally from a specified collection. -/
def GeneratedBorel (w S : M) (generator : M → Prop) (B : M) : Prop :=
  Sub E B S ∧ ∀ A, InternalSigma E w S A → (∀ U, generator U → E U A) → E B A

/-- The preimages of the value one under the coordinate projections of Cantor space. -/
def CantorGenerator (w D U : M) : Prop :=
  ∃ n, E n w ∧ ∀ x, E x U ↔ E x D ∧ E n x

/-- Coordinate tests on either factor of D × D. -/
def SquareGenerator (w D U : M) : Prop :=
  ∃ n, E n w ∧
    ((∀ p, E p U ↔ ∃ x y, E x D ∧ E y D ∧ Pair E x y p ∧ E n x) ∨
     (∀ p, E p U ↔ ∃ x y, E x D ∧ E y D ∧ Pair E x y p ∧ E n y))

def CantorBorel (w D B : M) : Prop := GeneratedBorel E w D (CantorGenerator E w D) B

/-- Countability is witnessed by an injection belonging to the model. -/
def CountableIn (w A : M) : Prop :=
  ∃ i, FunOn E i A w ∧ ∀ x y n, E x A → E y A → Eval E i x n → Eval E i y n → x = y

/-- A countable Borel equivalence relation on a Borel subspace. -/
def CountableBorelER (w D DD r : M) : Prop :=
  GeneratedBorel E w DD (SquareGenerator E w D) r ∧
  (∀ x, E x D → Eval E r x x) ∧
  (∀ x y, E x D → E y D → Eval E r x y → Eval E r y x) ∧
  (∀ x y z, E x D → E y D → E z D → Eval E r x y → Eval E r y z → Eval E r x z) ∧
  ∀ x, E x D → ∃ B, (∀ y, E y B ↔ E y D ∧ Eval E r x y) ∧ CountableIn E w B

/-- A model function into Cantor space is Borel when each output coordinate is Borel. -/
def BorelRealMap (w D R f : M) : Prop :=
  FunOn E f D R ∧ ∀ n, E n w → ∃ B,
    (∀ x, E x B ↔ E x D ∧ ∃ y, Eval E f x y ∧ E n y) ∧ CantorBorel E w D B

/-- Universality under Borel reductions. The argument `leT` will be instantiated
with the model's oracle-computability relation on Cantor reals. -/
def UniversalTuringEquivalence (w : M) (leT : M → M → Prop) : Prop :=
  ∀ R, Power E w R → ∀ D, CantorBorel E w R D → ∀ DD, Cartesian E D D DD →
    ∀ r, CountableBorelER E w D DD r → ∃ f, BorelRealMap E w D R f ∧
      ∀ x y x' y', E x D → E y D → Eval E f x x' → Eval E f y y' →
        (Eval E r x y ↔ leT x' y' ∧ leT y' x')

end OMA.S_mo_275024

/-!
# Oracle register machines and Martin's second conjecture in a membership model

All program indices, register values, instruction addresses and run lengths belong
to the model's ω. A witnessing computation is a graph in the model, including when
the model is externally nonstandard. Reals are subsets of ω. The machine returns
characteristic-function values zero and one, and the diagonal halting set codes the jump.

The function domain for Martin II consists of all model-coded Turing-invariant maps
on the reals which are above the identity on a cone, as in Conjecture 1.1 of Marks,
Slaman and Steel, https://arxiv.org/abs/1109.1875.
-/

namespace OMA.S_mo_275024

variable {M : Type*} (E : M → M → Prop) (w : M)

/-- A trajectory of n steps, with internally coded state space and graph. -/
private def RunFor (n initial final : M) (step : M → M → Prop) : Prop :=
  E n w ∧ ∃ zero dom states run,
    Empty E zero ∧ Succ E n dom ∧ FunOn E run dom states ∧
    Eval E run zero initial ∧ Eval E run n final ∧
    ∀ i j s t, E i n → Succ E i j → Eval E run i s → Eval E run j t → step s t

private def NatAdd (a b c : M) : Prop :=
  E a w ∧ E b w ∧ E c w ∧ RunFor E w b a c (Succ E)

private def NatMul (a b c : M) : Prop :=
  E a w ∧ E b w ∧ E c w ∧ ∃ z, Empty E z ∧ RunFor E w b z c (fun x y => NatAdd E w x a y)

/-- Cantor's numerical pairing, characterized by 2p=(a+b)(a+b+1)+2b. -/
private def NumPair (a b p : M) : Prop :=
  E a w ∧ E b w ∧ E p w ∧ ∃ s t product twiceB twiceP,
    NatAdd E w a b s ∧ Succ E s t ∧ NatMul E w s t product ∧
    NatAdd E w b b twiceB ∧ NatAdd E w p p twiceP ∧ NatAdd E w product twiceB twiceP

/-- List code zero is nil; cons(h,t) is one plus the Cantor pair of h and t. -/
private def NumCons (h t s : M) : Prop :=
  ∃ p, NumPair E w h t p ∧ Succ E p s

private def Fetch (program pc instruction : M) : Prop :=
  ∃ cell tail, RunFor E w pc program cell (fun s t => ∃ h, NumCons E w h t s) ∧
    NumCons E w instruction tail cell

/-- Register file update at a single register. -/
private def PutReg (regs i value regs' : M) : Prop :=
  FunOn E regs' w w ∧ Eval E regs' i value ∧
    ∀ j r, E j w → j ≠ i → (Eval E regs' j r ↔ Eval E regs j r)

/-- Machines use an unbounded numbered set of registers and one oracle.
Instruction zero halts. Other instructions are cons(tag,args) with numerical
pair-coded arguments. Tag 0 increments register i and goes to k. Tag 1 branches
on zero and decrements on the nonzero branch. Tag 2 branches on oracle membership. -/
private def MachineStep (oracle program s t : M) : Prop :=
  ∃ pc regs pc' regs' inst zero one two tag args,
    Pair E pc regs s ∧ Pair E pc' regs' t ∧ E pc w ∧ E pc' w ∧
    FunOn E regs w w ∧ FunOn E regs' w w ∧ Fetch E w program pc inst ∧
    Empty E zero ∧ Succ E zero one ∧ Succ E one two ∧ NumCons E w tag args inst ∧
    ((tag = zero ∧ ∃ i v v', NumPair E w i pc' args ∧ Eval E regs i v ∧
       Succ E v v' ∧ PutReg E w regs i v' regs') ∨
     (∃ i branches k₀ k₁ v, NumPair E w i branches args ∧ NumPair E w k₀ k₁ branches ∧
       Eval E regs i v ∧
       ((tag = one ∧ ((v = zero ∧ pc' = k₀ ∧ regs' = regs) ∨
         (∃ u, Succ E u v ∧ pc' = k₁ ∧ PutReg E w regs i u regs'))) ∨
        (tag = two ∧ regs' = regs ∧ ((E v oracle ∧ pc' = k₀) ∨ (¬E v oracle ∧ pc' = k₁))))))

/-- A halting oracle computation. Register zero receives the input and returns the output. -/
def OracleOutput (oracle program input output : M) : Prop :=
  E program w ∧ E input w ∧ E output w ∧ ∃ zero regs initial time final pc regs',
    Empty E zero ∧ FunOn E regs w w ∧ Eval E regs zero input ∧
    (∀ i, E i w → i ≠ zero → Eval E regs i zero) ∧
    Pair E zero regs initial ∧ RunFor E w time initial final (MachineStep E w oracle program) ∧
    Pair E pc regs' final ∧ Fetch E w program pc zero ∧ Eval E regs' zero output

/-- One fixed oracle program computes the characteristic function of x using oracle y. -/
def TuringLE (x y : M) : Prop :=
  IsReal E w x ∧ IsReal E w y ∧ ∃ program zero one,
    E program w ∧ Empty E zero ∧ Succ E zero one ∧ ∀ n, E n w →
      ((E n x → OracleOutput E w y program n one) ∧
       (¬E n x → OracleOutput E w y program n zero))

def TuringEquiv (x y : M) : Prop := TuringLE E w x y ∧ TuringLE E w y x

/-- y is the diagonal halting set relative to x. -/
def TuringJump (x y : M) : Prop :=
  IsReal E w x ∧ IsReal E w y ∧ ∀ e, E e w → (E e y ↔ ∃ v, OracleOutput E w x e e v)

def OnTuringCone (P : M → Prop) : Prop :=
  ∃ base, IsReal E w base ∧ ∀ x, TuringLE E w base x → P x

/-- Quantification over the full internal graph space, without a definability restriction. -/
def MartinEligible (reals f : M) : Prop :=
  FunOn E f reals reals ∧
    (∀ x y a b, E x reals → E y reals → Eval E f x a → Eval E f y b →
      TuringEquiv E w x y → TuringEquiv E w a b) ∧
    OnTuringCone E w (fun x => ∀ y, Eval E f x y → TuringLE E w x y)

def MartinLE (f g : M) : Prop :=
  OnTuringCone E w (fun x => ∀ y z, Eval E f x y → Eval E g x z → TuringLE E w y z)

def MartinLT (f g : M) : Prop := MartinLE E w f g ∧ ¬ MartinLE E w g f

/-- Well-foundedness here tests every nonempty subset of the domain *in the model*. -/
def MartinPrewellorder (reals : M) : Prop :=
  let D := MartinEligible E w reals
  let R := MartinLE E w
  (∀ f, D f → R f f) ∧
  (∀ f g h, D f → D g → D h → R f g → R g h → R f h) ∧
  (∀ f g, D f → D g → R f g ∨ R g f) ∧
  ∀ s, (∃ f, E f s) → (∀ f, E f s → D f) → ∃ f, E f s ∧ ∀ g, E g s → R f g

/-- g is the pointwise Turing jump of f, on every real. -/
def PointwiseJump (reals f g : M) : Prop :=
  FunOn E g reals reals ∧ ∀ x y z, E x reals → Eval E f x y → Eval E g x z → TuringJump E w y z

/-- The unrestricted second part of Martin's conjecture. In the quotient wellorder,
the pointwise jump is strictly above f and below or equivalent to every strictly
larger class, exactly the assertion that its rank is the successor of the rank of f. -/
def MartinII : Prop :=
  ∃ reals, Power E w reals ∧ MartinPrewellorder E w reals ∧
    ∀ f, MartinEligible E w reals f →
      ∃ g, PointwiseJump E w reals f g ∧ MartinEligible E w reals g ∧ MartinLT E w f g ∧
        ∀ h, MartinEligible E w reals h → MartinLT E w f h → MartinLE E w g h

end OMA.S_mo_275024

namespace OMA.S_mo_275024

/-- The affirmative answer to Bard's question of inconsistency. -/
theorem main :
    ¬ ∃ (M : Type) (E : M → M → Prop) (w : M),
      ModelsZF E ∧ ModelsDC E ∧ ModelsAD E ∧ IsOmega E w ∧
      UniversalTuringEquivalence E w (TuringLE E w) ∧ MartinII E w := by
  sorry

end OMA.S_mo_275024
