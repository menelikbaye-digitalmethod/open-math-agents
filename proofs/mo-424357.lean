import OMAStatements.S_mo_424357
import Mathlib

namespace OMA.P_mo_424357

open OMA.S_mo_424357

/-- `λy. z` inside `λx`: the body refers to the free variable `z`. -/
def K2 : Term := .lam (.var 2)

/-- `(λy. z) (x x)`, the body of `M`. -/
def B : Term := .app K2 (.app (.var 0) (.var 0))

/-- `M = λx. (λy. z) (x x)`. -/
def M : Term := .lam B

/-- `λy. z` at top level. -/
def K : Term := .lam (.var 1)

/-- The counterexample `M M`. -/
def T : Term := .app M M

lemma step_T : Step T (.app K T) := Step.beta B M

lemma step_KT : Step (.app K T) (.var 0) := Step.beta (.var 1) T

/-- The infinite reduction sequence `T, K T, K (K T), ...`. -/
def f : ℕ → Term
  | 0 => T
  | k + 1 => .app K (f k)

lemma step_f (k : ℕ) : Step (f k) (f (k + 1)) := by
  induction k with
  | zero => exact step_T
  | succ k ih => exact Step.appR K ih

lemma not_sn : ¬ StronglyNormalizing T := by
  intro h
  have key : ∀ x, Acc (fun u v => Step v u) x → ∀ k, x = f k → False := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      intro k hk
      subst hk
      exact ih (f (k + 1)) (step_f k) (k + 1) rfl
  exact key T h 0 rfl

lemma normal_var (n : ℕ) : IsNormal (.var n) := by
  intro u h
  cases h

lemma normal_lam_var (n : ℕ) : IsNormal (.lam (.var n)) := by
  intro u h
  cases h with
  | lam h' => cases h'

lemma normal_xx : IsNormal (.app (.var 0) (.var 0)) := by
  intro u h
  cases h with
  | appL _ h' => cases h'
  | appR _ h' => cases h'

lemma step_B : Step B (.var 1) := Step.beta (.var 2) (.app (.var 0) (.var 0))

lemma wn_normal (t : Term) (h : IsNormal t) : WeaklyNormalizing t :=
  ⟨t, Relation.ReflTransGen.refl, h⟩

lemma wn_T : WeaklyNormalizing T :=
  ⟨.var 0, Relation.ReflTransGen.head step_T (Relation.ReflTransGen.single step_KT),
    normal_var 0⟩

lemma wn_M : WeaklyNormalizing M :=
  ⟨.lam (.var 1), Relation.ReflTransGen.single (Step.lam step_B), normal_lam_var 1⟩

lemma wn_B : WeaklyNormalizing B :=
  ⟨.var 1, Relation.ReflTransGen.single step_B, normal_var 1⟩

lemma all_wn : ∀ s ∈ subterms T, WeaklyNormalizing s := by
  simp only [T, M, B, K2, subterms, List.forall_mem_cons, List.forall_mem_append,
    List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact wn_T
    | exact wn_M
    | exact wn_B
    | exact wn_normal _ (normal_lam_var _)
    | exact wn_normal _ normal_xx
    | exact wn_normal _ (normal_var _)

end OMA.P_mo_424357

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424357.main) := by
  intro h
  exact OMA.P_mo_424357.not_sn (h _ OMA.P_mo_424357.all_wn)
