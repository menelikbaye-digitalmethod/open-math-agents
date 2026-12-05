import Mathlib

/-!
# F_d versus F_{d+1}

Source: https://www.openproblemgarden.org/op/f_d_versus_f_d_1
(problem of J. Krajíček, from his problem list; see also
J. Krajíček, *Lower bounds to the size of constant-depth propositional proofs*,
J. Symbolic Logic 59(1) (1994) 73–86, and his book *Bounded arithmetic, propositional
logic, and complexity theory*, CUP 1995, p. 243).
Credit: @jwiedeman

**Problem.** Find a constant `k` such that for any `d` there is a sequence of tautologies of
depth `k` that have polynomial (or quasi-polynomial) size proofs in the depth `d+1` Frege
system `F_{d+1}` but require exponential size `F_d` proofs.

## Conventions (the source does not fix them; we take the standard ones)

* **Formulas.** De Morgan formulas with unbounded fan-in `⋀`, `⋁` over the literals
  `p`, `¬p` (`p : ℕ`), kept in negation normal form; `¬φ` is the De Morgan dual
  `Formula.neg`. The empty `⋀` / `⋁` are the constants true / false.
* **Depth** counts alternations of `⋀`/`⋁` blocks along a branch: literals and constants have
  depth `0`, a conjunction (or disjunction) of literals has depth `1`, and a `⋀` directly
  below a `⋀` (or `⋁` below `⋁`) does not increase depth (such nestings can be flattened).
* **Size** of a formula is the number of nodes of its syntax tree.
* **Depth-`d` Frege system `F_d`.** We use the standard one-sided (Tait-style) sequent
  calculus restricted to depth `d`: lines are sequents (finite lists of formulas, read as
  disjunctions); rules are the axiom `p, ¬p`, `⋀`-introduction, `⋁`-introduction, cut and
  weakening (weakening is built into every rule). Proofs are *dag-like*: a proof is a list of
  sequents, each obtained from earlier lines, so lines may be reused. Every formula occurring
  in the proof must have depth `≤ d`. The size of a proof is the total size of all formulas
  occurring in it. (Bounded-depth Frege and bounded-depth sequent calculus are the usual
  interchangeable formalisations of `F_d`.)
* **Quasi-polynomial** size means `≤ 2 ^ ((log₂ n) ^ c)` for a constant `c` (this includes
  polynomial size), and **exponential** size means `≥ 2 ^ (n ^ ε)` for a constant `ε > 0`,
  where `n` is the size of the tautology. The source asks for "polynomial (or
  quasi-polynomial)" size upper bounds; we state the quasi-polynomial version, which any
  solution of the problem provides. Upper and lower bounds are required for all sufficiently
  large indices of the sequence, and the sizes of the tautologies grow (`n ≤ |τ n|`), so the
  sequence is genuinely infinite.
* **"for any `d`"** is read as `d ≥ k`: for `d + 1 < k` the system `F_{d+1}` cannot even
  write down a depth-`k` formula, so the requirement is only meaningful for `d ≥ k`
  (the remark "known for `k := d`" uses exactly `d ≥ k`).
-/

namespace OMA.S_opg_f_d_versus_f_d_1

/-- Propositional formulas in negation normal form with unbounded fan-in `⋀` and `⋁`.
`lit p true` is the variable `p`, `lit p false` is `¬p`. -/
inductive Formula : Type
  | lit : ℕ → Bool → Formula
  | conj : List Formula → Formula
  | disj : List Formula → Formula

namespace Formula

/-- Truth value of a formula under an assignment. -/
def eval (v : ℕ → Bool) : Formula → Prop
  | lit p b => v p = b
  | conj l => ∀ φ ∈ l.attach, eval v φ.1
  | disj l => ∃ φ ∈ l.attach, eval v φ.1
termination_by φ => sizeOf φ
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem φ.2
    simp_wf
    omega

/-- A tautology: true under every assignment. -/
def IsTautology (φ : Formula) : Prop := ∀ v : ℕ → Bool, eval v φ

/-- De Morgan negation (dual) of a formula. -/
def neg : Formula → Formula
  | lit p b => lit p (!b)
  | conj l => disj (l.attach.map fun φ => neg φ.1)
  | disj l => conj (l.attach.map fun φ => neg φ.1)
termination_by φ => sizeOf φ
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem φ.2
    simp_wf
    omega

/-- Number of nodes of the syntax tree. -/
def size : Formula → ℕ
  | lit _ _ => 1
  | conj l => 1 + (l.attach.map fun φ => size φ.1).sum
  | disj l => 1 + (l.attach.map fun φ => size φ.1).sum
termination_by φ => sizeOf φ
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem φ.2
    simp_wf
    omega

/-- Is the formula a conjunction? -/
def isConj : Formula → Bool
  | conj _ => true
  | _ => false

/-- Is the formula a disjunction? -/
def isDisj : Formula → Bool
  | disj _ => true
  | _ => false

/-- Alternation depth: literals (and the constants `⋀[]`, `⋁[]`) have depth `0`; a `⋀` has
depth `max` over its children `ψ` of `depth ψ`, plus one unless `ψ` is itself a `⋀`
(dually for `⋁`). So a conjunction of literals has depth `1`, a CNF has depth `2`. -/
def depth : Formula → ℕ
  | lit _ _ => 0
  | conj l => (l.attach.map fun φ => depth φ.1 + if φ.1.isConj then 0 else 1).foldr max 0
  | disj l => (l.attach.map fun φ => depth φ.1 + if φ.1.isDisj then 0 else 1).foldr max 0
termination_by φ => sizeOf φ
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem φ.2
    simp_wf
    omega

end Formula

open Formula

/-- A sequent: a finite list of formulas, read as their disjunction. -/
abbrev Sequent := List Formula

/-- Total size of a sequent. -/
def Sequent.size (Γ : Sequent) : ℕ := (Γ.map Formula.size).sum

/-- `Γ` follows by one inference of the depth-unrestricted Tait calculus from sequents in
`prev` (weakening is built into every rule: a premise need only be contained in the
indicated set). Rules:
* axiom: `Γ` contains `p` and `¬p`;
* weakening: some premise `Δ ⊆ Γ`;
* `⋀`-introduction: `⋀ l ∈ Γ` and for every `A ∈ l` some premise `Δ ⊆ A :: Γ`;
* `⋁`-introduction: `⋁ l ∈ Γ` and for some `A ∈ l` some premise `Δ ⊆ A :: Γ`;
* cut: for some `A`, premises `Δ₁ ⊆ A :: Γ` and `Δ₂ ⊆ neg A :: Γ`. -/
def Inference (prev : List Sequent) (Γ : Sequent) : Prop :=
  (∃ p : ℕ, lit p true ∈ Γ ∧ lit p false ∈ Γ) ∨
  (∃ Δ ∈ prev, Δ ⊆ Γ) ∨
  (∃ l : List Formula, conj l ∈ Γ ∧ ∀ A ∈ l, ∃ Δ ∈ prev, Δ ⊆ A :: Γ) ∨
  (∃ l : List Formula, disj l ∈ Γ ∧ ∃ A ∈ l, ∃ Δ ∈ prev, Δ ⊆ A :: Γ) ∨
  (∃ A : Formula, (∃ Δ ∈ prev, Δ ⊆ A :: Γ) ∧ (∃ Δ ∈ prev, Δ ⊆ neg A :: Γ))

/-- `π` is a (dag-like) proof: every line is inferred from the lines before it. -/
def IsDerivation : List Sequent → Prop
  | [] => True
  | Γ :: π => IsDerivation π ∧ Inference π Γ

/-- `π` (written with the *last* line first) is a depth-`d` Frege (`F_d`) proof of `φ`:
it is a derivation, its last line is the sequent `φ`, and every formula occurring in it
has depth at most `d`. -/
def IsFdProof (d : ℕ) (π : List Sequent) (φ : Formula) : Prop :=
  π.head? = some [φ] ∧ IsDerivation π ∧ ∀ Γ ∈ π, ∀ ψ ∈ Γ, ψ.depth ≤ d

/-- Size of a proof: total size of all formulas occurring in it. -/
def proofSize (π : List Sequent) : ℕ := (π.map Sequent.size).sum

/-- **F_d versus F_{d+1}** (Krajíček). There is a constant `k` such that for every `d ≥ k`
there is a sequence `τ` of depth-`k` tautologies, of growing size, which have
quasi-polynomial size `F_{d+1}` proofs but require exponential size `F_d` proofs. -/
theorem main :
    ∃ k : ℕ, ∀ d : ℕ, k ≤ d →
      ∃ τ : ℕ → Formula,
        (∀ n, (τ n).IsTautology) ∧
        (∀ n, (τ n).depth ≤ k) ∧
        (∀ n, n ≤ (τ n).size) ∧
        -- quasi-polynomial size proofs in `F_{d+1}`
        (∃ c : ℝ, ∀ᶠ n in Filter.atTop, ∃ π : List Sequent, IsFdProof (d + 1) π (τ n) ∧
          (proofSize π : ℝ) ≤ 2 ^ ((Real.logb 2 (τ n).size) ^ c)) ∧
        -- every `F_d` proof has exponential size
        (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in Filter.atTop, ∀ π : List Sequent, IsFdProof d π (τ n) →
          (2 : ℝ) ^ (((τ n).size : ℝ) ^ ε) ≤ proofSize π) := by
  sorry

end OMA.S_opg_f_d_versus_f_d_1
