import Mathlib

/-!
# A formula which is true in all possibilities for variables in IPL

Source: https://mathoverflow.net/questions/449617 (asked by mahu, 2023-06-26)
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
Credit: the answer (yes, this can happen) is due to Emil Jeřábek, in the comments under the
MathOverflow question: under any such valuation `V` the formula `¬¬p` (and also `¬p ∨ ¬¬p`)
is true, while it is not valid on the frame.

The question, verbatim:

Let $\mathcal{F}(n, 2^m)$ be an intuitionistic Kripke in Fig. 1, which is formed by the set
$$
\left\{(i, j)\in \omega \times \omega \mid (0 \leq i \leq n-3, 0 \leq j \leq 1) \vee (i= n-2, 0 \leq j \leq 2^{m}-1) \vee (i=n-1, j=0)\right\}
$$
and its ordering:
$$
\left (i, j) \leq (i', j') \leftrightarrow (i, j) = (i', j') \vee i > i' \right.
$$

Assuming $\phi(p_1, ..., p_m)$ is a formula with $m$ variables and $\mathcal{F}(n, 2^m) \nvDash \phi$.
$V$ is a valuation on $\mathcal{F}(n, 2^m)$ and for any $(n-2, x)$ and $(n-2, y)$, there is a
variable $p_t$, such that $(n-2, x) \in V(p_t)$ iff $(n-2, y) \notin V(p_t)$. Thus
$\{(n-2, j) \mid 0 \leq j \leq 2^{m}-1 \}$ are exactly all $2^m$ possibilities for
$p_1, ..., p_m$. It is obvious that for every $(i, j)$ with $0 \leq i \leq n-3$,
$(i, j) \models p_t$ and $(n-1, 0)\nvDash p_t$.

Is it possible that $(\mathcal{F}(n, 2^m), V) \models \phi$?

If $(\mathcal{F}(n, 2^m), V) \models \phi$, then every $(n-2, x)\models \phi$, but all (n-2, x) are
exactly all $2^m$ possibilities for $p_1, ..., p_m$. Is it a contradiction to
$\mathcal{F}(n, 2^m) \nvDash \phi$?

## Reading choices

* Formulas are those of intuitionistic propositional logic: variables, `⊥`, `∧`, `∨`, `→`
  (with `¬φ` read as `φ → ⊥`). The `m` variables `p_1, ..., p_m` are indexed by `Fin m`.
* The frame is the set `lanternSet n m ⊆ ℕ × ℕ` above with the order `lanternLe` exactly as in
  the question. We require `3 ≤ n` (so that the levels `0, ..., n-3` exist, as in the figure and
  in the Chinese lantern frames of Maksimova, Skvortsov and Shehtman) and `1 ≤ m` (the question
  speaks of variables `p_1, ..., p_m` and of a variable `p_t`).
* A valuation is upward persistent along the order (standard intuitionistic Kripke semantics);
  forcing of `→` quantifies over the nodes of the frame above the current node.
  `F ⊭ φ` means: some persistent valuation and some node do not force `φ`;
  `(F, V) ⊨ φ` means: every node forces `φ` under `V`.
* The separation condition is read for distinct `x ≠ y` (for `x = y` it cannot hold).
  The two facts the asker calls obvious (all `p_t` hold at every node `(i, j)` with
  `i ≤ n - 3`, no `p_t` holds at `(n-1, 0)`) are taken as hypotheses on `V`.
* Is it possible? is read as: for every such `n` and `m` there exist `φ` and `V` with all the
  stated properties. The statement `main` below is that existence claim (a refutation would
  show that for some `n, m` no such pair exists, i.e. that the asker's argument is right).
-/

namespace OMA.S_mo_449617

/-- Formulas of intuitionistic propositional logic over variables of type `α`. -/
inductive Formula (α : Type) : Type where
  | var : α → Formula α
  | bot : Formula α
  | conj : Formula α → Formula α → Formula α
  | disj : Formula α → Formula α → Formula α
  | imp : Formula α → Formula α → Formula α

/-- The underlying set of the frame `F(n, 2^m)`. -/
def lanternSet (n m : ℕ) : Set (ℕ × ℕ) :=
  {p | (p.1 ≤ n - 3 ∧ p.2 ≤ 1) ∨ (p.1 = n - 2 ∧ p.2 ≤ 2 ^ m - 1) ∨ (p.1 = n - 1 ∧ p.2 = 0)}

/-- The order of the frame: `(i, j) ≤ (i', j')` iff `(i, j) = (i', j')` or `i > i'`. -/
def lanternLe (a b : ℕ × ℕ) : Prop := a = b ∨ a.1 > b.1

/-- Kripke forcing on the frame with node set `S` and order `lanternLe`, for a valuation `V`. -/
def forces {α : Type} (S : Set (ℕ × ℕ)) (V : α → ℕ × ℕ → Prop) : Formula α → ℕ × ℕ → Prop
  | .var a, w => V a w
  | .bot, _ => False
  | .conj φ ψ, w => forces S V φ w ∧ forces S V ψ w
  | .disj φ ψ, w => forces S V φ w ∨ forces S V ψ w
  | .imp φ ψ, w => ∀ w' ∈ S, lanternLe w w' → forces S V φ w' → forces S V ψ w'

/-- A valuation is persistent (upward closed) along the order, on the nodes of `S`. -/
def IsPersistent {α : Type} (S : Set (ℕ × ℕ)) (V : α → ℕ × ℕ → Prop) : Prop :=
  ∀ a, ∀ w ∈ S, ∀ w' ∈ S, lanternLe w w' → V a w → V a w'

/-- `(F, V) ⊨ φ`: every node of `S` forces `φ` under `V`. -/
def ModelValid {α : Type} (S : Set (ℕ × ℕ)) (V : α → ℕ × ℕ → Prop) (φ : Formula α) : Prop :=
  ∀ w ∈ S, forces S V φ w

/-- `F ⊨ φ`: `φ` is true under every persistent valuation on the frame. -/
def FrameValid {α : Type} (S : Set (ℕ × ℕ)) (φ : Formula α) : Prop :=
  ∀ V : α → ℕ × ℕ → Prop, IsPersistent S V → ModelValid S V φ

/-- For all `n ≥ 3`, `m ≥ 1` there are a formula `φ(p_1, ..., p_m)` with `F(n, 2^m) ⊭ φ` and a
valuation `V` as described in the question with `(F(n, 2^m), V) ⊨ φ`. -/
theorem main : ∀ n m : ℕ, 3 ≤ n → 1 ≤ m →
    ∃ φ : Formula (Fin m), ∃ V : Fin m → ℕ × ℕ → Prop,
      ¬ FrameValid (lanternSet n m) φ ∧
      IsPersistent (lanternSet n m) V ∧
      (∀ x y : ℕ, x ≤ 2 ^ m - 1 → y ≤ 2 ^ m - 1 → x ≠ y →
        ∃ t : Fin m, (V t (n - 2, x) ↔ ¬ V t (n - 2, y))) ∧
      (∀ i j : ℕ, (i, j) ∈ lanternSet n m → i ≤ n - 3 → ∀ t : Fin m, V t (i, j)) ∧
      (∀ t : Fin m, ¬ V t (n - 1, 0)) ∧
      ModelValid (lanternSet n m) V φ := by
  sorry

end OMA.S_mo_449617
