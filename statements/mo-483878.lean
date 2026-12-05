import Mathlib

/-!
# A property of the provability logic GL

Let `GL` be the provability logic containing classical propositional logic, the distribution
axiom `K : Box (phi -> psi) -> (Box phi -> Box psi)`, Loeb's axiom
`L : Box (Box phi -> phi) -> Box phi`, modus ponens, and necessitation.

Let `Box^n phi` be the `n`-fold iteration of `Box` applied to `phi`. We formalize that if `GL`
does not prove `phi`, then there exists `n : Nat` such that `GL + Box^n bot` does not prove
`phi`.
-/

namespace OMA.S_mo_483878

/-- Formulas of propositional modal logic over countable propositional variables. -/
inductive Form : Type
  | var : ℕ → Form
  | bot : Form
  | imp : Form → Form → Form
  | box : Form → Form
  deriving DecidableEq, Repr

/-- `n`-fold iteration of `Form.box` applied to `φ`. -/
def boxIter : ℕ → Form → Form
  | 0, φ => φ
  | n + 1, φ => Form.box (boxIter n φ)

/-- Hilbert-style derivability in `GL` extended with an optional set of extra axioms `A`. -/
inductive ProvableWith (A : Set Form) : Form → Prop
  | extra {φ : Form} : φ ∈ A → ProvableWith A φ
  | ax1 (φ ψ : Form) : ProvableWith A (Form.imp φ (Form.imp ψ φ))
  | ax2 (φ ψ χ : Form) :
      ProvableWith A (Form.imp (Form.imp φ (Form.imp ψ χ))
        (Form.imp (Form.imp φ ψ) (Form.imp φ χ)))
  | ax3 (φ : Form) : ProvableWith A (Form.imp (Form.imp (Form.imp φ Form.bot) Form.bot) φ)
  | axK (φ ψ : Form) :
      ProvableWith A (Form.imp (Form.box (Form.imp φ ψ)) (Form.imp (Form.box φ) (Form.box ψ)))
  | axL (φ : Form) :
      ProvableWith A (Form.imp (Form.box (Form.imp (Form.box φ) φ)) (Form.box φ))
  | mp {φ ψ : Form} : ProvableWith A (Form.imp φ ψ) → ProvableWith A φ → ProvableWith A ψ
  | nec {φ : Form} : ProvableWith A φ → ProvableWith A (Form.box φ)

/-- Derivability in `GL` (no extra axioms). -/
def ProvableGL (φ : Form) : Prop :=
  ProvableWith ∅ φ

theorem main :
    ∀ φ : Form, ¬ ProvableGL φ → ∃ n : ℕ, ¬ ProvableWith {boxIter n Form.bot} φ := by
  sorry

end OMA.S_mo_483878
