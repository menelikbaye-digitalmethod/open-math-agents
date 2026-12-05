import Mathlib

/-!
# Various definitions of recursion from ordinal machines

Source: https://mathoverflow.net/questions/108949
Asked by MathOverflow user Gro-Tsen.
Credit: @harvitronix

The question defines, informally, machines whose variables are ordinals, and asks (MAIN QUESTION):

  Let `α` be an ordinal and let `κ` be the smallest recursively regular (= admissible) ordinal
  `> α`. Is it true that any total function `κ^r → κ` which can be computed by a general
  `(∞,κ)`-machine without extra parameters can in fact be computed by a general `(∞,0)`-machine
  from the only parameter `α`?

`main` is the affirmative answer to the MAIN QUESTION. (The source also has a BONUS QUESTION about
primitive `(∞,0)`-machines, i.e. machines without recursive calls; it is a separate question and is
not part of `main`, so the primitive machines are not defined here.)

## Translation choices

The source says its definitions are stated informally `but should be straightforward to formalize`.
This file fixes one concrete formalization; each choice is listed here, with the source text.

* Ordinals are `Ordinal.{0}`. A machine state assigns an ordinal to each variable `0, 1, 2, …`.

* Basic operations (source: `assigning variables to other variables or to any natural number,
  comparing ordinals, computing the successor, predecessor, sum and product, and
  constructing/deconstructing finite tuples of ordinals as ordinals using the standard bijection
  between Ord^2 and Ord`): the atomic commands `const, copy, succ, pred, add, mul, pair, fst, snd`
  and the conditional `ifLt x y c d` (run `c` if `x < y`, else `d`).
  - The predecessor of an ordinal that is not a successor is the ordinal itself (`opred`).
  - The standard bijection is Gödel's pairing `gpair`: pairs are well-ordered by
    `(max, first coordinate, second coordinate)` lexicographically, and `gpair p` is the rank of
    `p` in that order. Finite tuples are obtained by iterating pairs inside a program.

* Loop over an ordinal computed in advance (source: `a subprogram will be iterated for all
  ordinals β < α; to define the value of a variable at limit times β, we declare it to be the
  lim sup of variables up to this point. These loops always terminate. (… it doesn't hurt to allow
  the program to interrupt the loop early.)`): `forLoop i x c`. The bound is the value of `x` when
  the loop is entered. The state `s β` at time `β` is the state before iteration `β`; iteration
  `β` sets variable `i` to `β` and runs `c`; `s (β+1)` is the state after it; at a limit time `β`
  every variable of `s β` is the lim sup of its values in `s γ`, `γ < β` (`olimsup`). The command
  `brk` interrupts the innermost enclosing loop, which then ends in the state reached at the
  interruption.

* Loop over the fixed ordinal `λ` (source: `We can also loop over all ordinals β < λ; … if the
  program does not interrupt the loop early (i.e., issue a break at some time β < λ), it does not
  terminate`): `lamLoop i c`, same as `forLoop` with bound `λ`, but it only ends through `brk`.
  An `(∞,0)`-machine is a program without `lamLoop` (`NoLam`).

* Subroutines and recursion (source: a general machine allows `recursive function calls`, and
  `the precise (program,input) ↦ output partial function is defined as the smallest which
  satisfies the requirements`): a program is a list of procedure bodies; `call x f args` runs
  procedure number `f` in a fresh state whose variables `0, 1, …` hold the values of the
  variables `args` (all other variables are `0`), and stores the final value of the callee's
  variable `0` in `x`. Calls are unrestricted (general machines). `Exec` is an inductive
  predicate, i.e. the least relation closed under the rules, so a run that does not terminate has
  no result. A `brk` outside every loop of a procedure ends that procedure.

* A program computes `out` on inputs `args` through procedure `f` (`Computes`) when procedure `f`,
  started with the inputs in variables `0, 1, …` and all other variables `0`, ends with `out` in
  variable `0`. `Without extra parameters` means the inputs are exactly the `r` arguments;
  `from the only parameter α` means `α` is passed as one additional input (the first one).

* Recursively regular (= admissible): `κ` is admissible iff `L_κ` is a model of Kripke–Platek set
  theory. Mathlib has neither `L` nor KP, so they are defined here in the standard way: `L β` is
  the constructible hierarchy (`L β = ⋃_{γ<β} Def (L γ)`), and `Admissible κ` says that `κ` is a
  limit ordinal and `L κ` satisfies Δ₀-collection (for limit `κ` the other axioms of KP hold in
  `L κ`). Under this reading, as in Hinman's book cited by the source, `ω` is admissible. Formulas
  of set theory (`Fml`) use variables indexed by `ℕ`; `ball i j φ` is the bounded quantifier
  `∀ v_i ∈ v_j, φ` and a Δ₀ formula is one without the unbounded quantifier `all`.

* A total function `κ^r → κ` is a function `F` on `r`-tuples of ordinals with `F x < κ` whenever
  all `x i < κ`; only its values on such tuples matter.
-/

namespace OMA.S_mo_108949

/-! ### Gödel pairing, predecessor, lim sup -/

/-- The key of Gödel's well-ordering of pairs of ordinals: compare the maximum, then the first
coordinate, then the second. -/
noncomputable def gkey (p : Ordinal.{0} × Ordinal.{0}) : Ordinal.{0} ×ₗ Ordinal.{0} ×ₗ Ordinal.{0} :=
  toLex (max p.1 p.2, toLex (p.1, p.2))

/-- Gödel's pairing function, the standard bijection `Ord × Ord → Ord`: `gpair p` is the least
ordinal greater than `gpair q` for every `q` below `p` in Gödel's well-ordering. -/
noncomputable def gpair : Ordinal.{0} × Ordinal.{0} → Ordinal.{0} :=
  (InvImage.wf gkey wellFounded_lt).fix
    (fun p ih => sInf {o : Ordinal.{0} | ∀ (q : Ordinal.{0} × Ordinal.{0}) (h : gkey q < gkey p), ih q h < o})

/-- The inverse of Gödel's pairing function. -/
noncomputable def gunpair (o : Ordinal.{0}) : Ordinal.{0} × Ordinal.{0} :=
  Function.invFun gpair o

open Classical in
/-- Predecessor of an ordinal; an ordinal that is not a successor is its own predecessor. -/
noncomputable def opred (o : Ordinal.{0}) : Ordinal.{0} :=
  if h : ∃ a : Ordinal.{0}, o = a + 1 then Classical.choose h else o

/-- `β` is a limit ordinal (nonzero and not a successor). -/
def IsLim (β : Ordinal.{0}) : Prop :=
  β ≠ 0 ∧ ∀ γ < β, γ + 1 < β

/-- The lim sup of `u γ` as `γ` tends to the limit ordinal `β` from below: the least ordinal that
bounds `u γ` for all sufficiently large `γ < β`. -/
noncomputable def olimsup (u : Ordinal.{0} → Ordinal.{0}) (β : Ordinal.{0}) : Ordinal.{0} :=
  sInf {o : Ordinal.{0} | ∃ δ < β, ∀ γ, δ ≤ γ → γ < β → u γ ≤ o}

/-! ### Ordinal machines -/

/-- A machine state: the values of the variables `0, 1, 2, …`. -/
abbrev State : Type 1 := ℕ → Ordinal.{0}

/-- Commands of the programming language. Variables and procedures are named by natural numbers. -/
inductive Cmd : Type
  /-- do nothing -/
  | skip : Cmd
  /-- `x := n` for a natural number `n` -/
  | const (x n : ℕ) : Cmd
  /-- `x := y` -/
  | copy (x y : ℕ) : Cmd
  /-- `x := y + 1` -/
  | succ (x y : ℕ) : Cmd
  /-- `x := predecessor of y` -/
  | pred (x y : ℕ) : Cmd
  /-- `x := y + z` -/
  | add (x y z : ℕ) : Cmd
  /-- `x := y * z` -/
  | mul (x y z : ℕ) : Cmd
  /-- `x := ⟨y, z⟩` (Gödel pairing) -/
  | pair (x y z : ℕ) : Cmd
  /-- `x := first component of y` -/
  | fst (x y : ℕ) : Cmd
  /-- `x := second component of y` -/
  | snd (x y : ℕ) : Cmd
  /-- `c ; d` -/
  | seq (c d : Cmd) : Cmd
  /-- `if x < y then c else d` -/
  | ifLt (x y : ℕ) (c d : Cmd) : Cmd
  /-- interrupt the innermost enclosing loop -/
  | brk : Cmd
  /-- `for i < x do c`: loop over all ordinals below the value of `x` at entry -/
  | forLoop (i x : ℕ) (c : Cmd) : Cmd
  /-- `for i < λ do c`: loop over all ordinals below the fixed `λ`; ends only through `brk` -/
  | lamLoop (i : ℕ) (c : Cmd) : Cmd
  /-- `x := f(args)`: call procedure number `f` on the values of the variables `args` -/
  | call (x f : ℕ) (args : List ℕ) : Cmd

/-- The effect of the basic operations on a state (`none` for the other commands). -/
noncomputable def atomStep : Cmd → State → Option State
  | .skip, σ => some σ
  | .const x n, σ => some (Function.update σ x (n : Ordinal.{0}))
  | .copy x y, σ => some (Function.update σ x (σ y))
  | .succ x y, σ => some (Function.update σ x (σ y + 1))
  | .pred x y, σ => some (Function.update σ x (opred (σ y)))
  | .add x y z, σ => some (Function.update σ x (σ y + σ z))
  | .mul x y z, σ => some (Function.update σ x (σ y * σ z))
  | .pair x y z, σ => some (Function.update σ x (gpair (σ y, σ z)))
  | .fst x y, σ => some (Function.update σ x (gunpair (σ y)).1)
  | .snd x y, σ => some (Function.update σ x (gunpair (σ y)).2)
  | _, _ => none

/-- The state in which a procedure starts on the inputs `args`: variable `k` holds the `k`-th
input, every other variable is `0`. -/
def initState (args : List Ordinal.{0}) : State :=
  fun k => args.getD k 0

/-- The state at a limit time `β` of a loop whose states at earlier times are `s γ`: every
variable is the lim sup of its earlier values. -/
noncomputable def limState (s : Ordinal.{0} → State) (β : Ordinal.{0}) : State :=
  fun v => olimsup (fun γ => s γ v) β

/-- Big-step semantics. `Exec lam P c σ (τ, b)` means: in the program `P` (a list of procedure
bodies), with the fixed ordinal `lam` as the bound of `lamLoop`, the command `c` started in state
`σ` terminates in state `τ`; `b = true` iff it terminated by a `brk` that is not inside a loop of
`c`. This is the least such relation, so runs that do not terminate have no result. -/
inductive Exec (lam : Ordinal.{0}) (P : List Cmd) : Cmd → State → State × Bool → Prop
  | atom {c : Cmd} {σ σ' : State} : atomStep c σ = some σ' → Exec lam P c σ (σ', false)
  | brk (σ : State) : Exec lam P Cmd.brk σ (σ, true)
  | seqNormal {c d : Cmd} {σ σ₁ : State} {r : State × Bool} :
      Exec lam P c σ (σ₁, false) → Exec lam P d σ₁ r → Exec lam P (Cmd.seq c d) σ r
  | seqBreak {c d : Cmd} {σ σ₁ : State} :
      Exec lam P c σ (σ₁, true) → Exec lam P (Cmd.seq c d) σ (σ₁, true)
  | ifTrue {x y : ℕ} {c d : Cmd} {σ : State} {r : State × Bool} :
      σ x < σ y → Exec lam P c σ r → Exec lam P (Cmd.ifLt x y c d) σ r
  | ifFalse {x y : ℕ} {c d : Cmd} {σ : State} {r : State × Bool} :
      ¬ σ x < σ y → Exec lam P d σ r → Exec lam P (Cmd.ifLt x y c d) σ r
  /-- a `forLoop` that runs all its iterations -/
  | forDone {i x : ℕ} {c : Cmd} {σ : State} (s : Ordinal.{0} → State) :
      s 0 = σ →
      (∀ β, β < σ x → Exec lam P c (Function.update (s β) i β) (s (β + 1), false)) →
      (∀ β, β ≤ σ x → IsLim β → s β = limState s β) →
      Exec lam P (Cmd.forLoop i x c) σ (s (σ x), false)
  /-- a `forLoop` interrupted during iteration `θ` -/
  | forBreak {i x : ℕ} {c : Cmd} {σ σ' : State} (s : Ordinal.{0} → State) (θ : Ordinal.{0}) :
      θ < σ x →
      s 0 = σ →
      (∀ β, β < θ → Exec lam P c (Function.update (s β) i β) (s (β + 1), false)) →
      (∀ β, β ≤ θ → IsLim β → s β = limState s β) →
      Exec lam P c (Function.update (s θ) i θ) (σ', true) →
      Exec lam P (Cmd.forLoop i x c) σ (σ', false)
  /-- a `lamLoop` interrupted during iteration `θ < lam`; there is no other way to leave it -/
  | lamBreak {i : ℕ} {c : Cmd} {σ σ' : State} (s : Ordinal.{0} → State) (θ : Ordinal.{0}) :
      θ < lam →
      s 0 = σ →
      (∀ β, β < θ → Exec lam P c (Function.update (s β) i β) (s (β + 1), false)) →
      (∀ β, β ≤ θ → IsLim β → s β = limState s β) →
      Exec lam P c (Function.update (s θ) i θ) (σ', true) →
      Exec lam P (Cmd.lamLoop i c) σ (σ', false)
  /-- a procedure call, possibly recursive -/
  | call {x f : ℕ} {args : List ℕ} {body : Cmd} {σ τ : State} {b : Bool} :
      P[f]? = some body →
      Exec lam P body (initState (args.map σ)) (τ, b) →
      Exec lam P (Cmd.call x f args) σ (Function.update σ x (τ 0), false)

/-- The general `(∞,lam)`-machine given by the program `P` and its procedure `f` terminates on the
inputs `args` with output `out`. -/
def Computes (lam : Ordinal.{0}) (P : List Cmd) (f : ℕ) (args : List Ordinal.{0})
    (out : Ordinal.{0}) : Prop :=
  ∃ (body : Cmd) (τ : State) (b : Bool),
    P[f]? = some body ∧ Exec lam P body (initState args) (τ, b) ∧ τ 0 = out

/-- The command does not use the loop over the fixed ordinal `λ`. -/
def NoLam : Cmd → Prop
  | .lamLoop _ _ => False
  | .seq c d => NoLam c ∧ NoLam d
  | .ifLt _ _ c d => NoLam c ∧ NoLam d
  | .forLoop _ _ c => NoLam c
  | _ => True

/-! ### Admissible ordinals -/

/-- Formulas of the language of set theory, with variables `v_0, v_1, …`. -/
inductive Fml : Type
  /-- `v_i ∈ v_j` -/
  | mem (i j : ℕ) : Fml
  /-- `v_i = v_j` -/
  | eq (i j : ℕ) : Fml
  | neg (φ : Fml) : Fml
  | and (φ ψ : Fml) : Fml
  /-- `∀ v_i, φ` -/
  | all (i : ℕ) (φ : Fml) : Fml
  /-- the bounded quantifier `∀ v_i ∈ v_j, φ` -/
  | ball (i j : ℕ) (φ : Fml) : Fml

/-- Satisfaction of a formula in the structure `(M, ∈)` under the assignment `s`. -/
def Sat (M : Set ZFSet.{0}) : Fml → (ℕ → ZFSet.{0}) → Prop
  | .mem i j, s => s i ∈ s j
  | .eq i j, s => s i = s j
  | .neg φ, s => ¬ Sat M φ s
  | .and φ ψ, s => Sat M φ s ∧ Sat M ψ s
  | .all i φ, s => ∀ x ∈ M, Sat M φ (Function.update s i x)
  | .ball i j φ, s => ∀ x ∈ M, x ∈ s j → Sat M φ (Function.update s i x)

/-- Δ₀ formulas: all quantifiers are bounded. -/
def IsDelta0 : Fml → Prop
  | .mem _ _ => True
  | .eq _ _ => True
  | .neg φ => IsDelta0 φ
  | .and φ ψ => IsDelta0 φ ∧ IsDelta0 ψ
  | .all _ _ => False
  | .ball _ _ φ => IsDelta0 φ

/-- The subsets of `M` definable over `(M, ∈)` by a formula with parameters from `M`
(`v_0` is the free variable; the other variables carry the parameters). -/
def Def (M : Set ZFSet.{0}) : Set ZFSet.{0} :=
  {y | ∃ (φ : Fml) (s : ℕ → ZFSet.{0}), (∀ k, s k ∈ M) ∧
    ∀ z : ZFSet.{0}, z ∈ y ↔ z ∈ M ∧ Sat M φ (Function.update s 0 z)}

/-- Gödel's constructible hierarchy, `L β = ⋃_{γ<β} Def (L γ)`; so `L 0 = ∅`,
`L (β+1) = Def (L β)`, and `L β = ⋃_{γ<β} L γ` for limit `β`. -/
def L : Ordinal.{0} → Set ZFSet.{0} :=
  wellFounded_lt.fix (fun β ih => {y | ∃ (γ : Ordinal.{0}) (h : γ < β), y ∈ Def (ih γ h)})

/-- `κ` is admissible (recursively regular): `κ` is a limit ordinal and `L κ` satisfies
Δ₀-collection, i.e. `L κ` is a model of Kripke–Platek set theory. -/
def Admissible (κ : Ordinal.{0}) : Prop :=
  IsLim κ ∧
  ∀ φ : Fml, IsDelta0 φ → ∀ s : ℕ → ZFSet.{0}, (∀ k, s k ∈ L κ) → ∀ a ∈ L κ,
    (∀ x ∈ a, ∃ y ∈ L κ, Sat (L κ) φ (Function.update (Function.update s 0 x) 1 y)) →
    ∃ b ∈ L κ, ∀ x ∈ a, ∃ y ∈ b, Sat (L κ) φ (Function.update (Function.update s 0 x) 1 y)

/-! ### The MAIN QUESTION -/

theorem main :
    ∀ α κ : Ordinal.{0}, IsLeast {κ' : Ordinal.{0} | α < κ' ∧ Admissible κ'} κ →
      ∀ (r : ℕ) (F : (Fin r → Ordinal.{0}) → Ordinal.{0}),
        (∀ x : Fin r → Ordinal.{0}, (∀ i, x i < κ) → F x < κ) →
        (∃ (P : List Cmd) (f : ℕ), ∀ x : Fin r → Ordinal.{0}, (∀ i, x i < κ) →
          Computes κ P f (List.ofFn x) (F x)) →
        ∃ (Q : List Cmd) (g : ℕ), (∀ c ∈ Q, NoLam c) ∧
          ∀ x : Fin r → Ordinal.{0}, (∀ i, x i < κ) →
            Computes 0 Q g (α :: List.ofFn x) (F x) := by
  sorry

end OMA.S_mo_108949
