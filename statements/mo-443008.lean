import Mathlib

/-!
Source: https://mathoverflow.net/questions/443008

Does positive intuitionistic propositional logic have a hereditarily conservative
new connective that has no definition in the original language? The basic
connectives are conjunction, disjunction and implication. Symbols carry their
finite arities, including zero. Rules are schematic in propositional variables,
and may have sequent premises. Derivability includes the structural rules and
the usual single-conclusion natural deduction rules for the positive fragment.

Conservativity tests all old-language sequents. Hereditary conservativity tests
the union with the rules of any other individually conservative new connective.
A definition is an old-language formula in the arguments that is interderivable
with the application of the new symbol to distinct variables.

Peter LeFanu Lumsdaine answered in a MathOverflow comment using a rule-free
connective. The accompanying proof uses a binary connective with a rule.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_443008

inductive Form {S : Type} (ar : S → ℕ) (V : Type) where
  | atom : V → Form ar V
  | conj : Form ar V → Form ar V → Form ar V
  | disj : Form ar V → Form ar V → Form ar V
  | impl : Form ar V → Form ar V → Form ar V
  | app (s : S) : (Fin (ar s) → Form ar V) → Form ar V

namespace Form

variable {S T V W : Type} {ar : S → ℕ} {br : T → ℕ}

def sub (v : V → Form ar W) : Form ar V → Form ar W
  | .atom x => v x
  | .conj a b => .conj (sub v a) (sub v b)
  | .disj a b => .disj (sub v a) (sub v b)
  | .impl a b => .impl (sub v a) (sub v b)
  | .app s a => .app s (fun i => sub v (a i))

def interp (op : ∀ s, Form br (Fin (ar s))) : Form ar V → Form br V
  | .atom x => .atom x
  | .conj a b => .conj (interp op a) (interp op b)
  | .disj a b => .disj (interp op a) (interp op b)
  | .impl a b => .impl (interp op a) (interp op b)
  | .app s a => (op s).sub (fun i => interp op (a i))

end Form

structure Seq (F : Type) where
  ctx : List F
  rhs : F

def Seq.map {F J : Type} (f : F → J) (q : Seq F) : Seq J := ⟨q.ctx.map f, f q.rhs⟩

structure Rule (F : Type) where
  premises : List (Seq F)
  result : Seq F

def Rule.map {F J : Type} (f : F → J) (r : Rule F) : Rule J :=
  ⟨r.premises.map (Seq.map f), r.result.map f⟩

abbrev Rules {S : Type} (ar : S → ℕ) := Set (Rule (Form ar ℕ))

inductive Prov {S : Type} {ar : S → ℕ} (R : Rules ar) : Seq (Form ar ℕ) → Prop where
  | hyp {Γ a} : a ∈ Γ → Prov R ⟨Γ, a⟩
  | weaken {Γ Δ a} : Γ ⊆ Δ → Prov R ⟨Γ,a⟩ → Prov R ⟨Δ,a⟩
  | cut {Γ a b} : Prov R ⟨Γ,a⟩ → Prov R ⟨a :: Γ,b⟩ → Prov R ⟨Γ,b⟩
  | conjI {Γ a b} : Prov R ⟨Γ,a⟩ → Prov R ⟨Γ,b⟩ → Prov R ⟨Γ,.conj a b⟩
  | conjL {Γ a b} : Prov R ⟨Γ,.conj a b⟩ → Prov R ⟨Γ,a⟩
  | conjR {Γ a b} : Prov R ⟨Γ,.conj a b⟩ → Prov R ⟨Γ,b⟩
  | disjL {Γ a b} : Prov R ⟨Γ,a⟩ → Prov R ⟨Γ,.disj a b⟩
  | disjR {Γ a b} : Prov R ⟨Γ,b⟩ → Prov R ⟨Γ,.disj a b⟩
  | disjE {Γ a b c} : Prov R ⟨Γ,.disj a b⟩ → Prov R ⟨a :: Γ,c⟩ →
      Prov R ⟨b :: Γ,c⟩ → Prov R ⟨Γ,c⟩
  | implI {Γ a b} : Prov R ⟨a :: Γ,b⟩ → Prov R ⟨Γ,.impl a b⟩
  | implE {Γ a b} : Prov R ⟨Γ,.impl a b⟩ → Prov R ⟨Γ,a⟩ → Prov R ⟨Γ,b⟩
  | scheme (r) : r ∈ R → ∀ v : ℕ → Form ar ℕ,
      (∀ p ∈ r.premises, Prov R (p.map (Form.sub v))) →
      Prov R (r.result.map (Form.sub v))

def baseAr : Empty → ℕ := Empty.elim
def solo (m : ℕ) : Unit → ℕ := fun _ => m
def pairAr (m n : ℕ) : Bool → ℕ
  | false => m
  | true => n

def old {S : Type} (ar : S → ℕ) {V : Type} : Form baseAr V → Form ar V :=
  Form.interp (fun s => nomatch s)

def includeLeft (m n : ℕ) {V : Type} : Form (solo m) V → Form (pairAr m n) V :=
  Form.interp (fun _ => .app false Form.atom)

def includeRight (m n : ℕ) {V : Type} : Form (solo n) V → Form (pairAr m n) V :=
  Form.interp (fun _ => .app true Form.atom)

def joint {m n : ℕ} (R : Rules (solo m)) (T : Rules (solo n)) : Rules (pairAr m n) :=
  Rule.map (includeLeft m n) '' R ∪ Rule.map (includeRight m n) '' T

def Conservative {S : Type} {ar : S → ℕ} (R : Rules ar) : Prop :=
  ∀ q : Seq (Form baseAr ℕ), Prov R (q.map (old ar)) → Prov ∅ q

def Hereditary {m : ℕ} (R : Rules (solo m)) : Prop :=
  Conservative R ∧ ∀ (n : ℕ) (T : Rules (solo n)), Conservative T → Conservative (joint R T)

def Definable {m : ℕ} (R : Rules (solo m)) : Prop :=
  ∃ t : Form baseAr (Fin m),
    let v : Fin m → Form (solo m) ℕ := fun i => .atom i.val
    let a := Form.app () v
    let b := (old (solo m) t).sub v
    Prov R ⟨[a], b⟩ ∧ Prov R ⟨[b], a⟩

theorem main : ∃ (m : ℕ) (R : Rules (solo m)), Hereditary R ∧ ¬ Definable R := by
  sorry

end OMA.S_mo_443008
