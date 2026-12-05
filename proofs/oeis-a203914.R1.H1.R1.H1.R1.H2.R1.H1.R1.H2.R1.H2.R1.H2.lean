import OMAReductions.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
/- Parallel repetition for simple bipartite Unique Games. Adapted from OpenAI math 3344da59991ed94f9ba711217b29c1d760badfa6; see LICENSE.openai. -/
import Mathlib
section
namespace OAI
namespace MCG.Fdns.Target
structure PermTable (Alph₀ : Nat) where
  images : Vector (Fin Alph₀) Alph₀
  inverseImages : Vector (Fin Alph₀) Alph₀
  leftInverse : ∀ lbl : Fin Alph₀, inverseImages[images[lbl]] = lbl
  rightInverse : ∀ lbl : Fin Alph₀, images[inverseImages[lbl]] = lbl
structure Constraint (vertices Alph₀ : Nat) where
  src₀ : Fin vertices
  target : Fin vertices
  perm : PermTable Alph₀
def Constraint.satisfied {n q : Nat} (cst : Constraint n q)
    (lbling : Fin n → Fin q) : Bool :=
  decide (cst.perm.images[lbling cst.src₀] = lbling cst.target)
structure Inst (Alph₀ : Nat) where
  vertices : Nat
  csts : List (Constraint vertices Alph₀)
  nonempty : csts ≠ []
def nSat {n q : Nat} (lbling : Fin n → Fin q) :
    List (Constraint n q) → Nat
  | [] => 0
  | cst :: rest =>
      (if cst.satisfied lbling then 1 else 0) + nSat lbling rest
theorem Inst.cstCount_positive {q : Nat} (game : Inst q) :
    0 < game.csts.length := by
  cases h : game.csts with
  | nil => exact False.elim (game.nonempty h)
  | cons cst rest => simp
end MCG.Fdns.Target
namespace MCG.BinLanguage
open MCG.Fdns
end MCG.BinLanguage
namespace MCG.Intg.BinLinear
end MCG.Intg.BinLinear
namespace MCG.Intg.TranslationTarget
open MCG.Fdns
open Target
end MCG.Intg.TranslationTarget
namespace MCG.Fdns.Cpx
def word₀ (n : Nat) : List Bool := List.replicate n true ++ [false]
def words₀ : List Nat → List Bool
  | [] => []
  | n :: ns => word₀ n ++ words₀ ns
end MCG.Fdns.Cpx
namespace MCG.Fdns.Cpx
open Target
def tableWords {q : Nat} (table : PermTable q) : List Nat :=
  table.images.toList.map Fin.val
def cstWords {n q : Nat} (cst : Constraint n q) : List Nat :=
  [cst.src₀.val, cst.target.val] ++ tableWords cst.perm
def gameWords {q : Nat} (game : Inst q) : List Nat :=
  [game.vertices, q, game.csts.length] ++ game.csts.flatMap cstWords
def gameBits {q : Nat} (game : Inst q) : List Bool := words₀ (gameWords game)
end MCG.Fdns.Cpx
namespace MCG.Fdns.Cpx.MFinAlph
open Turing
end MCG.Fdns.Cpx.MFinAlph
namespace MCG.Explicit.MOutContract
open MCG.Fdns
open Target
open scoped BigOperators
structure SimpleBipartite {q : Nat} (game : Inst q) where
  side : Fin game.vertices → Bool
  srcSide : ∀ i : Fin game.csts.length,
    side game.csts[i].src₀ = false
  targetSide : ∀ i : Fin game.csts.length,
    side game.csts[i].target = true
  endpoints_injective : Function.Injective (fun i : Fin game.csts.length =>
    (game.csts[i].src₀, game.csts[i].target))
end MCG.Explicit.MOutContract
end OAI
end
section
namespace OAI
namespace OptimalMaxCut.LongCode
open scoped BigOperators
namespace Law
variable {I J : Type*} [Fintype I] [Fintype J]
end Law
namespace Game
variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E] {q : ℕ}
end Game
end OptimalMaxCut.LongCode
namespace MCG.Explicit.MOutContract
open MCG.Fdns.Target
def permEquiv {q : Nat} (table : PermTable q) : Equiv.Perm (Fin q) where
  toFun lbl := table.images[lbl]
  invFun lbl := table.inverseImages[lbl]
  left_inv := table.leftInverse
  right_inv := table.rightInverse
end MCG.Explicit.MOutContract
namespace OptimalMaxCut.LongCode
open scoped BigOperators
open Finset
namespace Law
open Classical
variable {E Y : Type} [Fintype E] [Fintype Y] [Nonempty E]
end Law
end OptimalMaxCut.LongCode
namespace OptimalMaxCut.LongCode.InstAdapter
open scoped BigOperators
open Finset MCG.Fdns.Target
open MCG.Explicit.MOutContract
open Classical
variable {q : ℕ}
end OptimalMaxCut.LongCode.InstAdapter
namespace OptimalMaxCut.LongCode.InstAdapter
open scoped BigOperators
open MCG.Fdns.Target
end OptimalMaxCut.LongCode.InstAdapter
end OAI
end
section
namespace OAI
namespace MCG.Fdns.Cpx.Rt
def stmentPushBound {K : Type} {Γ : K → Type} {Λ σ : Type} :
    Turing.TM2.Stmt Γ Λ σ → Nat
  | .push _ _ next => stmentPushBound next + 1
  | .peek _ _ next => stmentPushBound next
  | .pop _ _ next => stmentPushBound next
  | .load _ next => stmentPushBound next
  | .branch _ yes no => max (stmentPushBound yes) (stmentPushBound no)
  | .goto _ => 0
  | .halt => 0
def maxLblPushes {K : Type} {Γ : K → Type} {Λ σ : Type}
    (prog : Λ → Turing.TM2.Stmt Γ Λ σ) : List Λ → Nat
  | [] => 0
  | lbl :: rest => max (stmentPushBound (prog lbl)) (maxLblPushes prog rest)
theorem maxLblPushes_ge {K : Type} {Γ : K → Type} {Λ σ : Type}
    (prog : Λ → Turing.TM2.Stmt Γ Λ σ) (lbls : List Λ) (lbl : Λ)
    (member : lbl ∈ lbls) :
    stmentPushBound (prog lbl) ≤ maxLblPushes prog lbls := by
  induction lbls with
  | nil => simp at member
  | cons first rest ih =>
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih member) (Nat.le_max_right _ _)
noncomputable def progPushBound (tm : Turing.FinTM2) : Nat :=
  maxLblPushes tm.m tm.ΛFin.elems.toList
theorem stment_le_progPushBound (tm : Turing.FinTM2) (lbl : tm.Λ) :
    stmentPushBound (tm.m lbl) ≤ progPushBound tm := by
  apply maxLblPushes_ge
  simpa using tm.ΛFin.complete lbl
theorem stepAuxStackLength {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]
    (stmt : Turing.TM2.Stmt Γ Λ σ) (st₀ : σ) (tps : ∀ k, List (Γ k)) (k : K) :
    ((Turing.TM2.stepAux stmt st₀ tps).stk k).length ≤
      (tps k).length + stmentPushBound stmt := by
  induction stmt generalizing st₀ tps with
  | push j f next ih =>
      have changed : ((Function.update tps j (f st₀ :: tps j)) k).length ≤
          (tps k).length + 1 := by
        by_cases same : k = j
        · subst k; simp
        · simp [Function.update, same]
      have h := ih st₀ (Function.update tps j (f st₀ :: tps j))
      simp only [Turing.TM2.stepAux, stmentPushBound]
      omega
  | peek j f next ih =>
      simpa only [Turing.TM2.stepAux, stmentPushBound] using
        ih (f st₀ (tps j).head?) tps
  | pop j f next ih =>
      have changed : ((Function.update tps j (tps j).tail) k).length ≤
          (tps k).length := by
        by_cases same : k = j
        · subst k; simp
        · simp [Function.update, same]
      have h := ih (f st₀ (tps j).head?) (Function.update tps j (tps j).tail)
      simp only [Turing.TM2.stepAux, stmentPushBound]
      omega
  | load f next ih =>
      simpa only [Turing.TM2.stepAux, stmentPushBound] using ih (f st₀) tps
  | branch condition yes no ihYes ihNo =>
      cases decision : condition st₀ with
      | false =>
          have h := ihNo st₀ tps
          have hm := Nat.le_max_right (stmentPushBound yes) (stmentPushBound no)
          simp only [Turing.TM2.stepAux, stmentPushBound, decision, Bool.cond_false]
          omega
      | true =>
          have h := ihYes st₀ tps
          have hm := Nat.le_max_left (stmentPushBound yes) (stmentPushBound no)
          simp only [Turing.TM2.stepAux, stmentPushBound, decision, Bool.cond_true]
          omega
  | goto f => simp [Turing.TM2.stepAux, stmentPushBound]
  | halt => simp [Turing.TM2.stepAux, stmentPushBound]
private theorem iterateSizeBound_inline_Rt {α : Type} (f : α → α) (size : α → Nat) (C : Nat)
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
theorem executionSizeBound {σ : Type} (step : σ → Option σ) (size : σ → Nat) (C : Nat)
    (oneStep : ∀ a b, step a = some b → size b ≤ size a + C)
    {start finish : σ} {budget : Nat}
    (execution : StateTransition.EvalsToInTime step start (some finish) budget) :
    size finish ≤ size start + budget * C := by
  let liftedSize : Option σ → Nat := fun st₀ => (st₀.map size).getD 0
  have liftedStep : ∀ st₀ : Option σ,
      liftedSize (st₀.bind step) ≤ liftedSize st₀ + C := by
    intro st₀
    cases st₀ with
    | none => simp [liftedSize]
    | some a =>
        cases trans₀ : step a with
        | none => simp [liftedSize, trans₀]
        | some b => simpa [liftedSize, trans₀] using oneStep a b trans₀
  have bound := iterateSizeBound_inline_Rt (fun st₀ : Option σ => st₀.bind step)
    liftedSize C liftedStep execution.steps (some start)
  change liftedSize ((flip bind step)^[execution.steps] (some start)) ≤ _ at bound
  rw [execution.evals_in_steps] at bound
  simp only [liftedSize, Option.map_some, Option.getD_some] at bound
  exact Nat.le_trans bound (Nat.add_le_add_left
    (Nat.mul_le_mul_right C execution.steps_le_m) _)
theorem stepStackLength (tm : Turing.FinTM2) (k : tm.K) (a b : tm.Cfg)
    (trans₀ : tm.step a = some b) :
    (b.stk k).length ≤ (a.stk k).length + progPushBound tm := by
  cases a with
  | mk lbl st₀ tps =>
      cases lbl with
      | none => simp [Turing.FinTM2.step, Turing.TM2.step] at trans₀
      | some lbl =>
          have res := Option.some.inj trans₀
          rw [← res]
          exact Nat.le_trans (stepAuxStackLength _ _ _ _)
            (Nat.add_le_add_left (stment_le_progPushBound tm lbl) _)
theorem initStackLength (tm : Turing.FinTM2) (inp : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((Turing.initList tm inp).stk k).length ≤ inp.length := by
  simp only [Turing.initList]
  split
  next same => subst k; exact Nat.le_refl _
  next _ => simp
@[simp] theorem haltedOutLength (tm : Turing.FinTM2) (out₀ : List (tm.Γ tm.k₁)) :
    ((Turing.haltList tm out₀).stk tm.k₁).length = out₀.length := by
  simp [Turing.haltList]
theorem outLength_le (tm : Turing.FinTM2) (inp : List (tm.Γ tm.k₀))
    (out₀ : List (tm.Γ tm.k₁)) (budget : Nat)
    (execution : Turing.TM2OutputsInTime tm inp (some out₀) budget) :
    out₀.length ≤ inp.length + budget * progPushBound tm := by
  have bound := executionSizeBound tm.step (fun cfg => (cfg.stk tm.k₁).length)
    (progPushBound tm) (stepStackLength tm tm.k₁) execution
  calc
    out₀.length = ((Turing.haltList tm out₀).stk tm.k₁).length := (haltedOutLength tm out₀).symm
    _ ≤ ((Turing.initList tm inp).stk tm.k₁).length + budget * progPushBound tm := bound
    _ ≤ inp.length + budget * progPushBound tm :=
      Nat.add_le_add_right (initStackLength tm inp tm.k₁) _
theorem encodedOutLength {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (certificate : Turing.TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤
      (Polynomial.X + Polynomial.C (progPushBound certificate.tm) * certificate.time).eval
        (ea a).length := by
  have bound := outLength_le certificate.tm _ _ _ (certificate.outputsFun a)
  simpa only [List.length_map, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, Nat.mul_comm] using bound
end MCG.Fdns.Cpx.Rt
namespace MCG.Fdns.Cpx.MEmbedding
open Turing.TM2
variable {K E Λ Λextra σ τ : Type} {Γ : K → Type} {Δ : E → Type}
abbrev Alph (Γ : K → Type) (Δ : E → Type) : K ⊕ E → Type
  | .inl k => Γ k
  | .inr e => Δ e
def tps (src₀ : ∀ k, List (Γ k)) (extra : ∀ e, List (Δ e)) :
    ∀ j, List (Alph Γ Δ j)
  | .inl k => src₀ k
  | .inr e => extra e
@[simp] theorem tps_inl (src₀ : ∀ k, List (Γ k)) (extra : ∀ e, List (Δ e))
    (k : K) : tps src₀ extra (.inl k) = src₀ k := rfl
@[simp] theorem tps_inr (src₀ : ∀ k, List (Γ k)) (extra : ∀ e, List (Δ e))
    (e : E) : tps src₀ extra (.inr e) = extra e := rfl
def lbl (haltTarget : Option (Λ ⊕ Λextra)) : Option Λ → Option (Λ ⊕ Λextra)
  | none => haltTarget
  | some l => some (.inl l)
def cfg₀ (haltTarget : Option (Λ ⊕ Λextra)) (extraSt : τ)
    (extraTps : ∀ e, List (Δ e)) (c : Cfg Γ Λ σ) :
    Cfg (Alph Γ Δ) (Λ ⊕ Λextra) (σ × τ) where
  l := lbl haltTarget c.l
  var := (c.var, extraSt)
  stk := tps c.stk extraTps
def stment (haltTarget : Option (Λ ⊕ Λextra)) :
    Stmt Γ Λ σ → Stmt (Alph Γ Δ) (Λ ⊕ Λextra) (σ × τ)
  | .push k f next => .push (.inl k) (fun st => f st.1) (stment haltTarget next)
  | .peek k f next => .peek (.inl k) (fun st v => (f st.1 v, st.2))
      (stment haltTarget next)
  | .pop k f next => .pop (.inl k) (fun st v => (f st.1 v, st.2))
      (stment haltTarget next)
  | .load f next => .load (fun st => (f st.1, st.2)) (stment haltTarget next)
  | .branch f yes no => .branch (fun st => f st.1)
      (stment haltTarget yes) (stment haltTarget no)
  | .goto f => .goto (fun st => .inl (f st.1))
  | .halt => match haltTarget with
      | none => .halt
      | some l => .goto (fun _ => l)
variable [DecidableEq K] [DecidableEq E]
theorem tps_update (src₀ : ∀ k, List (Γ k)) (extra : ∀ e, List (Δ e))
    (k : K) (value : List (Γ k)) :
    tps (Function.update src₀ k value) extra =
      Function.update (tps src₀ extra) (.inl k) value := by
  funext j
  cases j with
  | inl j =>
    by_cases h : j = k
    · subst j
      simp [Function.update]
    · simp [Function.update, h]
  | inr e => simp [Function.update]
theorem stepAux_simulation (haltTarget : Option (Λ ⊕ Λextra))
    (extraSt : τ) (extraTps : ∀ e, List (Δ e))
    (q : Stmt Γ Λ σ) (st₀ : σ) (src₀ : ∀ k, List (Γ k)) :
    stepAux (stment haltTarget q) (st₀, extraSt) (tps src₀ extraTps) =
      cfg₀ haltTarget extraSt extraTps (stepAux q st₀ src₀) := by
  induction q generalizing st₀ src₀ with
  | push k f next ih =>
    simp only [stment, stepAux, tps_inl]
    rw [← tps_update]
    exact ih st₀ (Function.update src₀ k (f st₀ :: src₀ k))
  | peek k f next ih =>
    simpa only [stment, stepAux, tps_inl] using
      ih (f st₀ (src₀ k).head?) src₀
  | pop k f next ih =>
    simp only [stment, stepAux, tps_inl]
    rw [← tps_update]
    exact ih (f st₀ (src₀ k).head?) (Function.update src₀ k (src₀ k).tail)
  | load f next ih =>
    simpa only [stment, stepAux] using ih (f st₀) src₀
  | branch f yes no ihYes ihNo =>
    cases h : f st₀ with
    | false => simpa only [stment, stepAux, h, Bool.cond_false] using ihNo st₀ src₀
    | true => simpa only [stment, stepAux, h, Bool.cond_true] using ihYes st₀ src₀
  | goto f => rfl
  | halt => cases haltTarget <;> rfl
end MCG.Fdns.Cpx.MEmbedding
namespace MCG.Fdns.Cpx.MCompos
def advance {σ : Type} (step : σ → Option σ) (st₀ : Option σ) : Option σ :=
  st₀.bind step
@[simp] theorem advance_none {σ : Type} (step : σ → Option σ) :
    advance step none = none := rfl
@[simp] theorem advance_some {σ : Type} (step : σ → Option σ) (st₀ : σ) :
    advance step (some st₀) = step st₀ := rfl
@[simp] theorem advance_iterate_none {σ : Type} (step : σ → Option σ) (n : Nat) :
    (advance step)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, advance_none]
theorem liftSuccessfulTrace {σ τ : Type} (src₀ : σ → Option σ)
    (target : τ → Option τ) (embed : σ → τ)
    (simulation : ∀ a b, src₀ a = some b → target (embed a) = some (embed b))
    (n : Nat) (start finish : σ)
    (trace : (advance src₀)^[n] (some start) = some finish) :
    (advance target)^[n] (some (embed start)) = some (embed finish) := by
  induction n generalizing start with
  | zero =>
      have same := Option.some.inj trace
      cases same
      rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply] at trace ⊢
      change (advance src₀)^[n] (src₀ start) = some finish at trace
      change (advance target)^[n] (target (embed start)) = some (embed finish)
      cases firstStep : src₀ start with
      | none =>
          rw [firstStep, advance_iterate_none] at trace
          contradiction
      | some intermediate =>
          rw [firstStep] at trace
          rw [simulation start intermediate firstStep]
          exact ih intermediate trace
def liftExecutionInTime {σ τ : Type} (src₀ : σ → Option σ)
    (target : τ → Option τ) (embed : σ → τ)
    (simulation : ∀ a b, src₀ a = some b → target (embed a) = some (embed b))
    {start finish : σ} {budget : Nat}
    (execution : StateTransition.EvalsToInTime src₀ start (some finish) budget) :
    StateTransition.EvalsToInTime target (embed start) (some (embed finish)) budget where
  steps := execution.steps
  evals_in_steps := by
    have srcTrace := execution.evals_in_steps
    change (advance src₀)^[execution.steps] (some start) = some finish at srcTrace
    change (advance target)^[execution.steps] (some (embed start)) = some (embed finish)
    exact liftSuccessfulTrace src₀ target embed simulation execution.steps start finish srcTrace
  steps_le_m := execution.steps_le_m
theorem natPolynomial_eval_mono (p : Polynomial Nat) {a b : Nat} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial degree coeff =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left coeff (Nat.pow_le_pow_left h degree)
noncomputable def composPolynomial (first second intermediate : Polynomial Nat) : Polynomial Nat :=
  first + Polynomial.C 2 * (intermediate + 1) + second.comp intermediate
theorem composBudget_le (first second intermediate : Polynomial Nat)
    (inpLength intermediateLength : Nat)
    (intermediateBound : intermediateLength ≤ intermediate.eval inpLength) :
    first.eval inpLength + 2 * (intermediateLength + 1) + second.eval intermediateLength ≤
      (composPolynomial first second intermediate).eval inpLength := by
  have secondBound := natPolynomial_eval_mono second intermediateBound
  have xferBound := Nat.mul_le_mul_left 2 (Nat.add_le_add_right intermediateBound 1)
  simp only [composPolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_comp]
  omega
end MCG.Fdns.Cpx.MCompos
namespace MCG.Red.MXfer
open Turing
variable {α β : Type} [Fintype α] [Fintype β]
variable {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
def exitAt (dst : K) (exit : Option Λ) : TM2.Stmt Γ Λ (σ × Option (Γ dst)) :=
  match exit with
  | none => .halt
  | some lbl => .goto fun _ => lbl
def loopAt (src dst : K) (f : Γ src → Γ dst) (fallback : Γ dst)
    (loopLbl : Λ) (exit : Option Λ) : TM2.Stmt Γ Λ (σ × Option (Γ dst)) :=
  .pop src (fun st₀ head => (st₀.1, head.map f))
    (.branch (fun st₀ => st₀.2.isSome)
      (.push dst (fun st₀ => st₀.2.getD fallback) (.goto fun _ => loopLbl))
      (exitAt dst exit))
def tpsAt (src dst : K) (base : (k : K) → List (Γ k))
    (inp : List (Γ src)) (out₀ : List (Γ dst)) : (k : K) → List (Γ k) :=
  Function.update (Function.update base src inp) dst out₀
@[simp] theorem tpsAt_src (src dst : K) (dist : src ≠ dst)
    (base : (k : K) → List (Γ k)) (inp : List (Γ src)) (out₀ : List (Γ dst)) :
    tpsAt src dst base inp out₀ src = inp := by
  simp [tpsAt, dist]
@[simp] theorem tpsAt_dst (src dst : K)
    (base : (k : K) → List (Γ k)) (inp : List (Γ src)) (out₀ : List (Γ dst)) :
    tpsAt src dst base inp out₀ dst = out₀ := by
  simp [tpsAt]
@[simp] theorem tpsAt_self (src dst : K) (base : (k : K) → List (Γ k)) :
    tpsAt src dst base (base src) (base dst) = base := by
  simp [tpsAt]
private theorem update_tpsAt_src_inline_MXfer (src dst : K) (dist : src ≠ dst)
    (base : (k : K) → List (Γ k)) (inp repl : List (Γ src))
    (out₀ : List (Γ dst)) :
    Function.update (tpsAt src dst base inp out₀) src repl =
      tpsAt src dst base repl out₀ := by
  funext k
  by_cases hs : k = src
  · subst k
    simp [tpsAt, dist]
  · by_cases hd : k = dst
    · subst k
      simp [tpsAt, Ne.symm dist]
    · simp [tpsAt, hs, hd]
private theorem update_tpsAt_dst_inline_MXfer (src dst : K)
    (base : (k : K) → List (Γ k)) (inp : List (Γ src))
    (out₀ repl : List (Γ dst)) :
    Function.update (tpsAt src dst base inp out₀) dst repl =
      tpsAt src dst base inp repl := by
  funext k
  by_cases hd : k = dst
  · subst k
    simp [tpsAt]
  · simp [tpsAt, hd]
def nextAt (dst : K) (prog : Λ → TM2.Stmt Γ Λ (σ × Option (Γ dst)))
    (cfg₀ : Option (TM2.Cfg Γ Λ (σ × Option (Γ dst)))) :
    Option (TM2.Cfg Γ Λ (σ × Option (Γ dst))) :=
  cfg₀.bind (TM2.step prog)
theorem stepAt_empty (src dst : K) (dist : src ≠ dst)
    (f : Γ src → Γ dst) (fallback : Γ dst) (loopLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt Γ Λ (σ × Option (Γ dst)))
    (atLoop : prog loopLbl = loopAt src dst f fallback loopLbl exit)
    (base : (k : K) → List (Γ k)) (out₀ : List (Γ dst))
    (env : σ) (reg₀ : Option (Γ dst)) :
    TM2.step prog ⟨some loopLbl, (env, reg₀), tpsAt src dst base [] out₀⟩ =
      some ⟨exit, (env, none), tpsAt src dst base [] out₀⟩ := by
  change some (TM2.stepAux (prog loopLbl) (env, reg₀)
    (tpsAt src dst base [] out₀)) = _
  rw [atLoop]
  cases exit <;>
    simp [loopAt, exitAt, TM2.stepAux, tpsAt_src, dist, update_tpsAt_src_inline_MXfer]
theorem stepAt_cons (src dst : K) (dist : src ≠ dst)
    (f : Γ src → Γ dst) (fallback : Γ dst) (loopLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt Γ Λ (σ × Option (Γ dst)))
    (atLoop : prog loopLbl = loopAt src dst f fallback loopLbl exit)
    (base : (k : K) → List (Γ k)) (head : Γ src) (inp : List (Γ src))
    (out₀ : List (Γ dst)) (env : σ) (reg₀ : Option (Γ dst)) :
    TM2.step prog
      ⟨some loopLbl, (env, reg₀), tpsAt src dst base (head :: inp) out₀⟩ =
      some ⟨some loopLbl, (env, some (f head)),
        tpsAt src dst base inp (f head :: out₀)⟩ := by
  change some (TM2.stepAux (prog loopLbl) (env, reg₀)
    (tpsAt src dst base (head :: inp) out₀)) = _
  rw [atLoop]
  simp [loopAt, TM2.stepAux, tpsAt_src, tpsAt_dst, dist,
    update_tpsAt_src_inline_MXfer, update_tpsAt_dst_inline_MXfer]
theorem xferAt_cost (src dst : K) (dist : src ≠ dst)
    (f : Γ src → Γ dst) (fallback : Γ dst) (loopLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt Γ Λ (σ × Option (Γ dst)))
    (atLoop : prog loopLbl = loopAt src dst f fallback loopLbl exit)
    (base : (k : K) → List (Γ k)) (inp : List (Γ src)) (out₀ : List (Γ dst))
    (env : σ) (reg₀ : Option (Γ dst)) :
    (nextAt dst prog)^[inp.length + 1]
      (some ⟨some loopLbl, (env, reg₀), tpsAt src dst base inp out₀⟩) =
      some ⟨exit, (env, none), tpsAt src dst base [] (inp.reverse.map f ++ out₀)⟩ := by
  induction inp generalizing out₀ reg₀ with
  | nil =>
    simpa only [List.length_nil, Nat.zero_add, Function.iterate_one, nextAt,
      Option.bind_some, List.reverse_nil, List.map_nil, List.nil_append]
      using stepAt_empty src dst dist f fallback loopLbl exit prog atLoop base out₀
        env reg₀
  | cons head inp ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (nextAt dst prog)^[inp.length + 1]
      (TM2.step prog
        ⟨some loopLbl, (env, reg₀), tpsAt src dst base (head :: inp) out₀⟩) = _
    rw [stepAt_cons src dst dist f fallback loopLbl exit prog atLoop, ih]
    simp only [List.reverse_cons, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append]
theorem xferAt_fromTps (src dst : K) (dist : src ≠ dst)
    (f : Γ src → Γ dst) (fallback : Γ dst) (loopLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt Γ Λ (σ × Option (Γ dst)))
    (atLoop : prog loopLbl = loopAt src dst f fallback loopLbl exit)
    (base : (k : K) → List (Γ k)) (env : σ) (reg₀ : Option (Γ dst)) :
    (nextAt dst prog)^[(base src).length + 1]
      (some ⟨some loopLbl, (env, reg₀), base⟩) =
      some ⟨exit, (env, none),
        tpsAt src dst base [] ((base src).reverse.map f ++ base dst)⟩ := by
  simpa only [tpsAt_self] using
    xferAt_cost src dst dist f fallback loopLbl exit prog atLoop base
      (base src) (base dst) env reg₀
def xferAtInTime (src dst : K) (dist : src ≠ dst)
    (f : Γ src → Γ dst) (fallback : Γ dst) (loopLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt Γ Λ (σ × Option (Γ dst)))
    (atLoop : prog loopLbl = loopAt src dst f fallback loopLbl exit)
    (base : (k : K) → List (Γ k)) (env : σ) (reg₀ : Option (Γ dst)) :
    StateTransition.EvalsToInTime (TM2.step prog)
      ⟨some loopLbl, (env, reg₀), base⟩
      (some ⟨exit, (env, none),
        tpsAt src dst base [] ((base src).reverse.map f ++ base dst)⟩)
      ((base src).length + 1) where
  steps := (base src).length + 1
  evals_in_steps := xferAt_fromTps src dst dist f fallback loopLbl exit
    prog atLoop base env reg₀
  steps_le_m := Nat.le_refl _
end MCG.Red.MXfer
end OAI
end
section
namespace OAI
namespace MCG.Fdns.Cpx.MCtl
open Turing.TM2
variable {K Λ Λ' σ σ' : Type} {Γ : K → Type}
def cfg₀ (lbls : Λ → Λ') (sts : σ ≃ σ') (c : Cfg Γ Λ σ) :
    Cfg Γ Λ' σ' where
  l := c.l.map lbls
  var := sts c.var
  stk := c.stk
def stment (lbls : Λ → Λ') (sts : σ ≃ σ') : Stmt Γ Λ σ → Stmt Γ Λ' σ'
  | .push k f next => .push k (fun st => f (sts.symm st)) (stment lbls sts next)
  | .peek k f next => .peek k (fun st v => sts (f (sts.symm st) v))
      (stment lbls sts next)
  | .pop k f next => .pop k (fun st v => sts (f (sts.symm st) v))
      (stment lbls sts next)
  | .load f next => .load (fun st => sts (f (sts.symm st)))
      (stment lbls sts next)
  | .branch f yes no => .branch (fun st => f (sts.symm st))
      (stment lbls sts yes) (stment lbls sts no)
  | .goto f => .goto (fun st => lbls (f (sts.symm st)))
  | .halt => .halt
variable [DecidableEq K]
theorem stepAux_simulation (lbls : Λ → Λ') (sts : σ ≃ σ')
    (q : Stmt Γ Λ σ) (st₀ : σ) (tps : ∀ k, List (Γ k)) :
    stepAux (stment lbls sts q) (sts st₀) tps =
      cfg₀ lbls sts (stepAux q st₀ tps) := by
  induction q generalizing st₀ tps with
  | push k f next ih =>
    simpa only [stment, stepAux, Equiv.symm_apply_apply] using
      ih st₀ (Function.update tps k (f st₀ :: tps k))
  | peek k f next ih =>
    simpa only [stment, stepAux, Equiv.symm_apply_apply] using
      ih (f st₀ (tps k).head?) tps
  | pop k f next ih =>
    simpa only [stment, stepAux, Equiv.symm_apply_apply] using
      ih (f st₀ (tps k).head?) (Function.update tps k (tps k).tail)
  | load f next ih =>
    simpa only [stment, stepAux, Equiv.symm_apply_apply] using ih (f st₀) tps
  | branch f yes no ihYes ihNo =>
    cases h : f st₀ with
    | false =>
      simpa only [stment, stepAux, Equiv.symm_apply_apply, h, Bool.cond_false] using
        ihNo st₀ tps
    | true =>
      simpa only [stment, stepAux, Equiv.symm_apply_apply, h, Bool.cond_true] using
        ihYes st₀ tps
  | goto f => simp [stment, stepAux, cfg₀]
  | halt => rfl
end MCG.Fdns.Cpx.MCtl
namespace MCG.Fdns.Cpx.MStackSwap
open Turing.TM2
variable {A B C Λ σ : Type}
  {ΓA : A → Type} {ΓB : B → Type} {ΓC : C → Type}
abbrev Alph (ΓA : A → Type) (ΓB : B → Type) (ΓC : C → Type) :=
  MEmbedding.Alph ΓA (MEmbedding.Alph ΓB ΓC)
def tps (src₀ : ∀ k, List (Alph ΓA ΓB ΓC k)) :
    ∀ j, List (Alph ΓB ΓA ΓC j)
  | .inl b => src₀ (.inr (.inl b))
  | .inr (.inl a) => src₀ (.inl a)
  | .inr (.inr c) => src₀ (.inr (.inr c))
@[simp] theorem tps_first (src₀ : ∀ k, List (Alph ΓA ΓB ΓC k)) (a : A) :
    tps src₀ (.inr (.inl a)) = src₀ (.inl a) := rfl
@[simp] theorem tps_second (src₀ : ∀ k, List (Alph ΓA ΓB ΓC k)) (b : B) :
    tps src₀ (.inl b) = src₀ (.inr (.inl b)) := rfl
@[simp] theorem tps_third (src₀ : ∀ k, List (Alph ΓA ΓB ΓC k)) (c : C) :
    tps src₀ (.inr (.inr c)) = src₀ (.inr (.inr c)) := rfl
theorem tps_involutive (src₀ : ∀ k, List (Alph ΓA ΓB ΓC k)) :
    tps (tps src₀) = src₀ := by
  funext k
  rcases k with a | b | c <;> rfl
def cfg₀ (c : Cfg (Alph ΓA ΓB ΓC) Λ σ) :
    Cfg (Alph ΓB ΓA ΓC) Λ σ where
  l := c.l
  var := c.var
  stk := tps c.stk
def stment : Stmt (Alph ΓA ΓB ΓC) Λ σ → Stmt (Alph ΓB ΓA ΓC) Λ σ
  | .push (.inl a) f next => .push (.inr (.inl a)) f (stment next)
  | .push (.inr (.inl b)) f next => .push (.inl b) f (stment next)
  | .push (.inr (.inr c)) f next => .push (.inr (.inr c)) f (stment next)
  | .peek (.inl a) f next => .peek (.inr (.inl a)) f (stment next)
  | .peek (.inr (.inl b)) f next => .peek (.inl b) f (stment next)
  | .peek (.inr (.inr c)) f next => .peek (.inr (.inr c)) f (stment next)
  | .pop (.inl a) f next => .pop (.inr (.inl a)) f (stment next)
  | .pop (.inr (.inl b)) f next => .pop (.inl b) f (stment next)
  | .pop (.inr (.inr c)) f next => .pop (.inr (.inr c)) f (stment next)
  | .load f next => .load f (stment next)
  | .branch f yes no => .branch f (stment yes) (stment no)
  | .goto f => .goto f
  | .halt => .halt
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]
theorem tps_update_first (src₀ : ∀ k, List (Alph ΓA ΓB ΓC k))
    (a : A) (value : List (ΓA a)) :
    tps (Function.update src₀ (.inl a) value) =
      Function.update (tps src₀) (.inr (.inl a)) value := by
  funext j
  rcases j with b | a' | c
  · simp [Function.update]
  · by_cases h : a' = a
    · subst a'; simp [Function.update]
    · simp [Function.update, h]
  · simp [Function.update]
theorem tps_update_second (src₀ : ∀ k, List (Alph ΓA ΓB ΓC k))
    (b : B) (value : List (ΓB b)) :
    tps (Function.update src₀ (.inr (.inl b)) value) =
      Function.update (tps src₀) (.inl b) value := by
  funext j
  rcases j with b' | a | c
  · by_cases h : b' = b
    · subst b'; simp [Function.update]
    · simp [Function.update, h]
  · simp [Function.update]
  · simp [Function.update]
theorem tps_update_third (src₀ : ∀ k, List (Alph ΓA ΓB ΓC k))
    (c : C) (value : List (ΓC c)) :
    tps (Function.update src₀ (.inr (.inr c)) value) =
      Function.update (tps src₀) (.inr (.inr c)) value := by
  funext j
  rcases j with b | a | c'
  · simp [Function.update]
  · simp [Function.update]
  · by_cases h : c' = c
    · subst c'; simp [Function.update]
    · simp [Function.update, h]
theorem stepAux_simulation (q : Stmt (Alph ΓA ΓB ΓC) Λ σ)
    (st₀ : σ) (src₀ : ∀ k, List (Alph ΓA ΓB ΓC k)) :
    stepAux (stment q) st₀ (tps src₀) =
      cfg₀ (stepAux q st₀ src₀) := by
  induction q generalizing st₀ src₀ with
  | push k f next ih =>
    rcases k with a | b | c
    · simp only [stment, stepAux, tps_first]
      rw [← tps_update_first]
      exact ih st₀ (Function.update src₀ (.inl a) (f st₀ :: src₀ (.inl a)))
    · simp only [stment, stepAux, tps_second]
      rw [← tps_update_second]
      exact ih st₀ (Function.update src₀ (.inr (.inl b))
        (f st₀ :: src₀ (.inr (.inl b))))
    · simp only [stment, stepAux, tps_third]
      rw [← tps_update_third]
      exact ih st₀ (Function.update src₀ (.inr (.inr c))
        (f st₀ :: src₀ (.inr (.inr c))))
  | peek k f next ih =>
    rcases k with a | b | c
    · simpa only [stment, stepAux, tps_first] using
        ih (f st₀ (src₀ (.inl a)).head?) src₀
    · simpa only [stment, stepAux, tps_second] using
        ih (f st₀ (src₀ (.inr (.inl b))).head?) src₀
    · simpa only [stment, stepAux, tps_third] using
        ih (f st₀ (src₀ (.inr (.inr c))).head?) src₀
  | pop k f next ih =>
    rcases k with a | b | c
    · simp only [stment, stepAux, tps_first]
      rw [← tps_update_first]
      exact ih (f st₀ (src₀ (.inl a)).head?)
        (Function.update src₀ (.inl a) (src₀ (.inl a)).tail)
    · simp only [stment, stepAux, tps_second]
      rw [← tps_update_second]
      exact ih (f st₀ (src₀ (.inr (.inl b))).head?)
        (Function.update src₀ (.inr (.inl b)) (src₀ (.inr (.inl b))).tail)
    · simp only [stment, stepAux, tps_third]
      rw [← tps_update_third]
      exact ih (f st₀ (src₀ (.inr (.inr c))).head?)
        (Function.update src₀ (.inr (.inr c)) (src₀ (.inr (.inr c))).tail)
  | load f next ih => simpa only [stment, stepAux] using ih (f st₀) src₀
  | branch f yes no ihYes ihNo =>
    cases h : f st₀ with
    | false => simpa only [stment, stepAux, h, Bool.cond_false] using ihNo st₀ src₀
    | true => simpa only [stment, stepAux, h, Bool.cond_true] using ihYes st₀ src₀
  | goto f => rfl
  | halt => rfl
end MCG.Fdns.Cpx.MStackSwap
end OAI
end
section
namespace OAI
namespace MCG.Fdns.Cpx.MSeq
open Turing
abbrev Tape (first second : FinTM2) := first.K ⊕ (second.K ⊕ Unit)
abbrev Symbols (first second : FinTM2) : Tape first second → Type :=
  MEmbedding.Alph first.Γ
    (MEmbedding.Alph second.Γ (fun _ : Unit => second.Γ second.k₀))
abbrev Lbl (first second : FinTM2) := first.Λ ⊕ (Bool ⊕ second.Λ)
abbrev Reg (second : FinTM2) := Option (second.Γ second.k₀)
abbrev St (first second : FinTM2) := (first.σ × second.σ) × Reg second
def firstSts (first second : FinTM2) :
    first.σ × (second.σ × Reg second) ≃ St first second where
  toFun st := ((st.1, st.2.1), st.2.2)
  invFun st := (st.1.1, (st.1.2, st.2))
  left_inv _ := rfl
  right_inv _ := rfl
def secondSts (first second : FinTM2) :
    second.σ × (first.σ × Reg second) ≃ St first second where
  toFun st := ((st.2.1, st.1), st.2.2)
  invFun st := (st.1.2, (st.1.1, st.2))
  left_inv _ := rfl
  right_inv _ := rfl
def secondLbls (first second : FinTM2) :
    second.Λ ⊕ (Bool ⊕ first.Λ) → Lbl first second
  | .inl lbl => .inr (.inr lbl)
  | .inr (.inl bit) => .inr (.inl bit)
  | .inr (.inr lbl) => .inl lbl
def bridgeLbl (first second : FinTM2) (bit : Bool) : Lbl first second :=
  .inr (.inl bit)
def firstStment (first second : FinTM2) (q : first.Stmt) :
    TM2.Stmt (Symbols first second) (Lbl first second) (St first second) :=
  MCtl.stment id (firstSts first second)
    (MEmbedding.stment (some (bridgeLbl first second false)) q)
def secondStment (first second : FinTM2) (q : second.Stmt) :
    TM2.Stmt (Symbols first second) (Lbl first second) (St first second) :=
  MCtl.stment (secondLbls first second) (secondSts first second)
    (MStackSwap.stment
      (MEmbedding.stment
        (Δ := MEmbedding.Alph first.Γ (fun _ : Unit => second.Γ second.k₀))
        (Λextra := Bool ⊕ first.Λ) none q))
def prog (first second : FinTM2)
    (relbl : first.Γ first.k₁ → second.Γ second.k₀)
    (fallback : second.Γ second.k₀) :
    Lbl first second → TM2.Stmt (Symbols first second) (Lbl first second)
      (St first second)
  | .inl lbl => firstStment first second (first.m lbl)
  | .inr (.inr lbl) => secondStment first second (second.m lbl)
  | .inr (.inl false) =>
      Red.MXfer.loopAt (Γ := Symbols first second)
        (.inl first.k₁) (.inr (.inr ())) relbl fallback
        (bridgeLbl first second false) (some (bridgeLbl first second true))
  | .inr (.inl true) =>
      Red.MXfer.loopAt (Γ := Symbols first second)
        (.inr (.inr ())) (.inr (.inl second.k₀)) id fallback
        (bridgeLbl first second true) (some (.inr (.inr second.main)))
def M₀ (first second : FinTM2)
    (relbl : first.Γ first.k₁ → second.Γ second.k₀)
    (fallback : second.Γ second.k₀) : FinTM2 where
  K := Tape first second
  kFin := by
    letI := first.kFin
    letI := second.kFin
    exact inferInstanceAs (Fintype (first.K ⊕ (second.K ⊕ Unit)))
  k₀ := .inl first.k₀
  k₁ := .inr (.inl second.k₁)
  Γ := Symbols first second
  Λ := Lbl first second
  ΛFin := by
    letI := first.ΛFin
    letI := second.ΛFin
    exact inferInstanceAs (Fintype (first.Λ ⊕ (Bool ⊕ second.Λ)))
  main := .inl first.main
  σ := St first second
  σFin := by
    letI := first.σFin
    letI := second.σFin
    letI := second.Γk₀Fin
    exact inferInstanceAs (Fintype ((first.σ × second.σ) × Option (second.Γ second.k₀)))
  initialState := ((first.initialState, second.initialState), none)
  Γk₀Fin := first.Γk₀Fin
  m := prog first second relbl fallback
def firstCfg (first second : FinTM2) (c : first.Cfg) :
    TM2.Cfg (Symbols first second) (Lbl first second) (St first second) :=
  MCtl.cfg₀ id (firstSts first second)
    (MEmbedding.cfg₀ (some (bridgeLbl first second false))
      (second.initialState, (none : Reg second)) (fun _ => []) c)
def secondCfg (first second : FinTM2) (c : second.Cfg) :
    TM2.Cfg (Symbols first second) (Lbl first second) (St first second) :=
  MCtl.cfg₀ (secondLbls first second) (secondSts first second)
    (MStackSwap.cfg₀
      (MEmbedding.cfg₀
        (Δ := MEmbedding.Alph first.Γ (fun _ : Unit => second.Γ second.k₀))
        (Λextra := Bool ⊕ first.Λ) none
        (first.initialState, (none : Reg second)) (fun _ => []) c))
theorem firstStep (first second : FinTM2)
    (relbl : first.Γ first.k₁ → second.Γ second.k₀)
    (fallback : second.Γ second.k₀) (a b : first.Cfg)
    (trans₀ : first.step a = some b) :
    (M₀ first second relbl fallback).step (firstCfg first second a) =
      some (firstCfg first second b) := by
  cases a with
  | mk lbl st₀ tps =>
    cases lbl with
    | none => cases trans₀
    | some lbl =>
      have hb := Option.some.inj trans₀
      subst b
      change some (TM2.stepAux
        (MCtl.stment id (firstSts first second)
          (MEmbedding.stment (some (bridgeLbl first second false)) (first.m lbl)))
        ((firstSts first second) (st₀, (second.initialState, none)))
        (MEmbedding.tps tps (fun _ => []))) = _
      have ctlled := MCtl.stepAux_simulation id (firstSts first second)
        (MEmbedding.stment
          (Δ := MEmbedding.Alph second.Γ (fun _ : Unit => second.Γ second.k₀))
          (some (bridgeLbl first second false)) (first.m lbl))
        (st₀, (second.initialState, none)) (MEmbedding.tps tps (fun _ => []))
      have embedded := MEmbedding.stepAux_simulation
        (Δ := MEmbedding.Alph second.Γ (fun _ : Unit => second.Γ second.k₀))
        (some (bridgeLbl first second false)) (second.initialState, (none : Reg second))
        (fun _ => []) (first.m lbl) st₀ tps
      exact congrArg some (ctlled.trans
        (congrArg (MCtl.cfg₀ id (firstSts first second)) embedded))
theorem secondStep (first second : FinTM2)
    (relbl : first.Γ first.k₁ → second.Γ second.k₀)
    (fallback : second.Γ second.k₀) (a b : second.Cfg)
    (trans₀ : second.step a = some b) :
    (M₀ first second relbl fallback).step (secondCfg first second a) =
      some (secondCfg first second b) := by
  cases a with
  | mk lbl st₀ tps =>
    cases lbl with
    | none => cases trans₀
    | some lbl =>
      have hb := Option.some.inj trans₀
      subst b
      change some (TM2.stepAux
        (MCtl.stment (secondLbls first second) (secondSts first second)
          (MStackSwap.stment
            (MEmbedding.stment
              (Δ := MEmbedding.Alph first.Γ (fun _ : Unit => second.Γ second.k₀))
              (Λextra := Bool ⊕ first.Λ) none (second.m lbl))))
        ((secondSts first second) (st₀, (first.initialState, none)))
        (MStackSwap.tps (MEmbedding.tps tps (fun _ => [])))) = _
      rw [MCtl.stepAux_simulation, MStackSwap.stepAux_simulation,
        MEmbedding.stepAux_simulation]
      rfl
theorem firstCfg_init (first second : FinTM2)
    (relbl : first.Γ first.k₁ → second.Γ second.k₀)
    (fallback : second.Γ second.k₀) (inp : List (first.Γ first.k₀)) :
    firstCfg first second (initList first inp) =
      initList (M₀ first second relbl fallback) inp := by
  unfold firstCfg MCtl.cfg₀ MEmbedding.cfg₀ initList
  congr 1
  funext k
  rcases k with k | k | k
  · by_cases h : k = first.k₀
    · subst k
      simp [M₀, MEmbedding.tps]; rfl
    · simp [M₀, MEmbedding.tps, h]
  · simp [M₀, MEmbedding.tps]
  · simp [M₀, MEmbedding.tps]
theorem secondCfg_halt (first second : FinTM2)
    (relbl : first.Γ first.k₁ → second.Γ second.k₀)
    (fallback : second.Γ second.k₀) (out₀ : List (second.Γ second.k₁)) :
    secondCfg first second (haltList second out₀) =
      haltList (M₀ first second relbl fallback) out₀ := by
  unfold secondCfg MCtl.cfg₀ MStackSwap.cfg₀
    MEmbedding.cfg₀ haltList
  congr 1
  funext k
  rcases k with k | k | k
  · simp [M₀, MStackSwap.tps, MEmbedding.tps]
  · by_cases h : k = second.k₁
    · subst k
      simp [M₀, MStackSwap.tps, MEmbedding.tps]; rfl
    · simp [M₀, MStackSwap.tps, MEmbedding.tps, h]
  · simp [M₀, MStackSwap.tps, MEmbedding.tps]
def temporaryTps (first second : FinTM2) (word : List (second.Γ second.k₀)) :
    ∀ k, List (Symbols first second k)
  | .inl _ => []
  | .inr (.inl _) => []
  | .inr (.inr _) => word
def temporaryCfg (first second : FinTM2) (word : List (second.Γ second.k₀)) :
    TM2.Cfg (Symbols first second) (Lbl first second) (St first second) :=
  ⟨some (bridgeLbl first second true),
    ((first.initialState, second.initialState), none), temporaryTps first second word⟩
theorem firstXfer_tps (first second : FinTM2)
    (relbl : first.Γ first.k₁ → second.Γ second.k₀)
    (word : List (first.Γ first.k₁)) :
    Red.MXfer.tpsAt (.inl first.k₁) (.inr (.inr ()))
      (firstCfg first second (haltList first word)).stk [] (word.reverse.map relbl) =
        temporaryTps first second (word.reverse.map relbl) := by
  funext k
  rcases k with k | k | k
  · by_cases h : k = first.k₁
    · subst k
      simp [Red.MXfer.tpsAt, temporaryTps]
    · simp [Red.MXfer.tpsAt, temporaryTps, firstCfg,
        MCtl.cfg₀, MEmbedding.cfg₀, MEmbedding.tps,
        haltList, h]
  · simp [Red.MXfer.tpsAt, temporaryTps, firstCfg,
      MCtl.cfg₀, MEmbedding.cfg₀, MEmbedding.tps]
  · cases k
    simp [Red.MXfer.tpsAt, temporaryTps]
theorem secondXfer_tps (first second : FinTM2) (word : List (second.Γ second.k₀)) :
    Red.MXfer.tpsAt (Γ := Symbols first second)
      (.inr (.inr ())) (.inr (.inl second.k₀))
      (temporaryTps first second word) [] word.reverse =
        (secondCfg first second (initList second word.reverse)).stk := by
  funext k
  rcases k with k | k | k
  · simp [Red.MXfer.tpsAt, temporaryTps, secondCfg,
      MCtl.cfg₀, MStackSwap.cfg₀, MStackSwap.tps,
      MEmbedding.cfg₀, MEmbedding.tps]
  · by_cases h : k = second.k₀
    · subst k
      simp [Red.MXfer.tpsAt, secondCfg,
        MCtl.cfg₀, MStackSwap.cfg₀, MStackSwap.tps,
        MEmbedding.cfg₀, MEmbedding.tps, initList]
    · simp [Red.MXfer.tpsAt, temporaryTps, secondCfg,
        MCtl.cfg₀, MStackSwap.cfg₀, MStackSwap.tps,
        MEmbedding.cfg₀, MEmbedding.tps, initList, h]
  · cases k
    simp [Red.MXfer.tpsAt, secondCfg,
      MCtl.cfg₀, MStackSwap.cfg₀, MStackSwap.tps,
      MEmbedding.cfg₀, MEmbedding.tps]
def firstXfer (first second : FinTM2)
    (relbl : first.Γ first.k₁ → second.Γ second.k₀)
    (fallback : second.Γ second.k₀) (word : List (first.Γ first.k₁)) :
    StateTransition.EvalsToInTime (M₀ first second relbl fallback).step
      (firstCfg first second (haltList first word))
      (some (temporaryCfg first second (word.reverse.map relbl)))
      (word.length + 1) := by
  let run := Red.MXfer.xferAtInTime
    (.inl first.k₁ : Tape first second) (.inr (.inr ())) (by intro h; cases h)
    relbl fallback (bridgeLbl first second false)
    (some (bridgeLbl first second true)) (prog first second relbl fallback) rfl
    (firstCfg first second (haltList first word)).stk
    (first.initialState, second.initialState) none
  have inpTp : (firstCfg first second (haltList first word)).stk (.inl first.k₁) =
      word := by simp [firstCfg, MCtl.cfg₀,
        MEmbedding.cfg₀, MEmbedding.tps, haltList]
  have outTp :
      (firstCfg first second (haltList first word)).stk (.inr (.inr ())) = [] := rfl
  rw [inpTp, outTp, List.append_nil, firstXfer_tps] at run
  exact run
def secondXfer (first second : FinTM2)
    (relbl : first.Γ first.k₁ → second.Γ second.k₀)
    (fallback : second.Γ second.k₀) (word : List (second.Γ second.k₀)) :
    StateTransition.EvalsToInTime (M₀ first second relbl fallback).step
      (temporaryCfg first second word)
      (some (secondCfg first second (initList second word.reverse)))
      (word.length + 1) := by
  let run := Red.MXfer.xferAtInTime
    (.inr (.inr ()) : Tape first second) (.inr (.inl second.k₀)) (by intro h; cases h)
    id fallback (bridgeLbl first second true) (some (.inr (.inr second.main)))
    (prog first second relbl fallback) rfl (temporaryTps first second word)
    (first.initialState, second.initialState) none
  simp only [temporaryTps, List.map_id, List.append_nil] at run
  rw [secondXfer_tps] at run
  exact run
def execute (first second : FinTM2)
    (relbl : first.Γ first.k₁ → second.Γ second.k₀)
    (fallback : second.Γ second.k₀)
    (inp : List (first.Γ first.k₀)) (middle : List (first.Γ first.k₁))
    (out₀ : List (second.Γ second.k₁)) (firstBudget secondBudget : Nat)
    (runFirst : TM2OutputsInTime first inp (some middle) firstBudget)
    (runSecond : TM2OutputsInTime second (middle.map relbl) (some out₀) secondBudget) :
    TM2OutputsInTime (M₀ first second relbl fallback) inp (some out₀)
      (firstBudget + 2 * (middle.length + 1) + secondBudget) := by
  let start := MCompos.liftExecutionInTime first.step
    (M₀ first second relbl fallback).step (firstCfg first second)
    (firstStep first second relbl fallback) runFirst
  let bridge₁ := firstXfer first second relbl fallback middle
  have bridge₂ := secondXfer first second relbl fallback (middle.reverse.map relbl)
  have reversal : (middle.reverse.map relbl).reverse = middle.map relbl := by
    simp only [List.map_reverse, List.reverse_reverse]
  rw [reversal] at bridge₂
  simp only [List.length_map, List.length_reverse] at bridge₂
  let finish := MCompos.liftExecutionInTime second.step
    (M₀ first second relbl fallback).step (secondCfg first second)
    (secondStep first second relbl fallback) runSecond
  let phase₁₂ := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ start bridge₁
  let phase₁₂₃ := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ phase₁₂ bridge₂
  have full := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ phase₁₂₃ finish
  rw [firstCfg_init, secondCfg_halt] at full
  exact {
    toEvalsTo := full.toEvalsTo
    steps_le_m := by have h := full.steps_le_m; omega
  }
noncomputable def compose {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (first : TM2ComputableInPolyTime ea eb f)
    (second : TM2ComputableInPolyTime eb ec g) (fallback : βΓ) :
    TM2ComputableInPolyTime ea ec (fun a => g (f a)) := by
  let relbl : first.tm.Γ first.tm.k₁ → second.tm.Γ second.tm.k₀ :=
    fun symbol => second.inputAlphabet.symm (first.outputAlphabet symbol)
  let defaultSymbol := second.inputAlphabet.symm fallback
  let intermediate : Polynomial Nat := Polynomial.X +
    Polynomial.C (Rt.progPushBound first.tm) * first.time
  refine {
    tm := M₀ first.tm second.tm relbl defaultSymbol
    inputAlphabet := first.inputAlphabet
    outputAlphabet := second.outputAlphabet
    time := MCompos.composPolynomial first.time second.time intermediate
    outputsFun := ?_
  }
  intro a
  let inp := (ea a).map first.inputAlphabet.invFun
  let middle := (eb (f a)).map first.outputAlphabet.invFun
  let out₀ := (ec (g (f a))).map second.outputAlphabet.invFun
  have handoff : middle.map relbl = (eb (f a)).map second.inputAlphabet.invFun := by
    dsimp only [middle, relbl]
    simp only [List.map_map]
    apply List.map_congr_left
    intro symbol _
    exact congrArg second.inputAlphabet.symm (first.outputAlphabet.apply_symm_apply symbol)
  have runSecond : TM2OutputsInTime second.tm (middle.map relbl) (some out₀)
      (second.time.eval (eb (f a)).length) := by
    rw [handoff]
    exact second.outputsFun (f a)
  have full := execute first.tm second.tm relbl defaultSymbol inp middle out₀
    (first.time.eval (ea a).length) (second.time.eval (eb (f a)).length)
    (first.outputsFun a) runSecond
  have intermediateBound : (eb (f a)).length ≤ intermediate.eval (ea a).length :=
    Rt.encodedOutLength first a
  have totalBound := MCompos.composBudget_le first.time second.time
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
end MCG.Fdns.Cpx.MSeq
end OAI
end
section
namespace OAI
namespace OptimalMaxCut.CounterM.Expr
end OptimalMaxCut.CounterM.Expr
namespace OptimalMaxCut.LongCode.InstAdapter
open MCG.Fdns.Target CounterM.Expr
open MCG.Fdns.Target MCG.Fdns.Cpx
end OptimalMaxCut.LongCode.InstAdapter
namespace OptimalMaxCut
open LongCode LongCode.InstAdapter MCG.Fdns.Target MCG.Fdns.Cpx
end OptimalMaxCut
end OAI
end
section
namespace OAI
namespace MCG.Rep
noncomputable def dsRate (gap : ℝ) : ℝ := 1 - gap ^ 2 / 16
theorem dsRate_nonneg {gap : ℝ} (hgap₀ : 0 ≤ gap) (hgap₁ : gap ≤ 1) :
    0 ≤ dsRate gap := by
  dsimp [dsRate]
  nlinarith
theorem dsRate_lt_one {gap : ℝ} (hgap : 0 < gap) : dsRate gap < 1 := by
  dsimp [dsRate]
  nlinarith [sq_pos_of_pos hgap]
theorem exists_positive_power_lt {rate error : ℝ}
    (hrate₀ : 0 ≤ rate) (hrate₁ : rate < 1) (herror : 0 < error) :
    ∃ n : ℕ, 1 ≤ n ∧ rate ^ n < error := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hrate₀ hrate₁
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds herror)).exists
  refine ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), ?_⟩
  calc
    rate ^ (n + 1) = rate ^ n * rate := pow_succ _ _
    _ ≤ rate ^ n := mul_le_of_le_one_right (pow_nonneg hrate₀ n) hrate₁.le
    _ < error := hn
theorem exists_dsRate_pow_le {gap error : ℝ}
    (hgap₀ : 0 < gap) (hgap₁ : gap < 1) (herror : 0 < error) :
    ∃ n : ℕ, 1 ≤ n ∧ dsRate gap ^ n ≤ error := by
  obtain ⟨n, hn, hbound⟩ := exists_positive_power_lt
    (dsRate_nonneg hgap₀.le hgap₁.le) (dsRate_lt_one hgap₀) herror
  exact ⟨n, hn, hbound.le⟩
theorem dsRate_one_div_eight_hundred :
    dsRate (1 / 800) = 1 - (1 : ℝ) / 10240000 := by
  norm_num [dsRate]
theorem exists_final_rep_count {error : ℝ} (herror : 0 < error) :
    ∃ n : ℕ, 1 ≤ n ∧ (1 - (1 : ℝ) / 10240000) ^ n ≤ error := by
  simpa only [dsRate_one_div_eight_hundred] using
    exists_dsRate_pow_le (gap := (1 / 800 : ℝ)) (by norm_num) (by norm_num) herror
end MCG.Rep
end OAI
end
section
namespace OAI
namespace MCG.Explicit.FinishBounds
theorem exists_reciprocal_tolerance (ε : ℚ) (hε : 0 < ε) (t : Nat) (ht : 0 < t) :
    ∃ C : Nat, 200 ≤ C ∧ (0 : ℚ) < 1 / C ∧
      1 / (C : ℚ) ≤ 1 / 200 ∧ 1 / (C : ℚ) ≤ ε / t := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((t : ℚ) / ε)
  let C := n + 200
  have hC : (0 : ℚ) < C := by dsimp [C]; positivity
  have ht' : (0 : ℚ) < t := by exact_mod_cast ht
  have hCn : (n : ℚ) ≤ C := by dsimp [C]; exact_mod_cast Nat.le_add_right n 200
  have hbound : (t : ℚ) / ε < C := lt_of_lt_of_le hn hCn
  have hbudget : (t : ℚ) ≤ ε * C := by
    have he := (div_lt_iff₀ hε).mp hbound
    nlinarith
  refine ⟨C, by dsimp [C]; omega, one_div_pos.mpr hC, ?_, ?_⟩
  · apply one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 200)
    dsimp [C]
    exact_mod_cast Nat.le_add_left 200 n
  · apply (div_le_div_iff₀ hC ht').mpr
    simpa [mul_comm] using hbudget
end MCG.Explicit.FinishBounds
namespace MCG.ParameterSelection
noncomputable section
structure OuterParameters (ε δ : ℝ) where
  epsilon0 : ℚ
  delta0 : ℚ
  epsilon0_pos : 0 < epsilon0
  delta0_pos : 0 < delta0
  epsilon0_le : (epsilon0 : ℝ) ≤ ε
  delta0_le : (delta0 : ℝ) ≤ δ
  reps : ℕ
  reps_pos : 0 < reps
  soundness_rate : (1 - (1 : ℝ) / 10240000) ^ reps ≤ delta0
  copies : ℕ
  copies_large : 200 ≤ copies
  reciprocal_pos : (0 : ℚ) < 1 / copies
  reciprocal_small : 1 / (copies : ℚ) ≤ 1 / 200
  reciprocal_budget : 1 / (copies : ℚ) ≤ epsilon0 / reps
theorem exists_outerParameters (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    Nonempty (OuterParameters ε δ) := by
  obtain ⟨ε₀, hε₀, hεbound⟩ := exists_rat_btwn hε
  obtain ⟨δ₀, hδ₀, hδbound⟩ := exists_rat_btwn hδ
  have hεq : (0 : ℚ) < ε₀ := by exact_mod_cast hε₀
  have hδq : (0 : ℚ) < δ₀ := by exact_mod_cast hδ₀
  obtain ⟨t, ht, hrate⟩ := Rep.exists_final_rep_count hδ₀
  have htpos : 0 < t := ht
  obtain ⟨C, hC, hCpos, hCsmall, hCbudget⟩ :=
    Explicit.FinishBounds.exists_reciprocal_tolerance ε₀ hεq t htpos
  exact ⟨⟨ε₀, δ₀, hεq, hδq, hεbound.le, hδbound.le,
    t, htpos, hrate, C, hC, hCpos, hCsmall, hCbudget⟩⟩
namespace OuterParameters
variable {ε δ : ℝ} (P : OuterParameters ε δ)
end OuterParameters
end
end MCG.ParameterSelection
end OAI
end
section
namespace OAI
namespace MCG.Fdns.Cpx
@[simp] theorem word_length (n : Nat) : (word₀ n).length = n + 1 := by
  simp [word₀]
@[simp] theorem words_append (xs ys : List Nat) :
    words₀ (xs ++ ys) = words₀ xs ++ words₀ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [words₀, ih, List.append_assoc]
@[simp] theorem words_length (ns : List Nat) :
    (words₀ ns).length = ns.sum + ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [words₀, ih]; omega
open Target
end MCG.Fdns.Cpx
end OAI
end
section
namespace OAI
namespace MCG.Fdns.Cpx
open Target
@[simp] theorem tableWords_length {q : Nat} (table : PermTable q) :
    (tableWords table).length = q := by simp [tableWords]
@[simp] theorem cstWords_length {n q : Nat} (cst : Constraint n q) :
    (cstWords cst).length = q + 2 := by simp [cstWords]
end MCG.Fdns.Cpx
end OAI
end
section
namespace OAI
namespace MCG.Fdns.Cpx.MCopy
open Turing
variable {K Λ σ β : Type} [DecidableEq K]
abbrev Alph (β : Type) (_ : K) := β
def forkLoop (src₀ left right : K) (fallback : β) (loopLbl : Λ) (exit : Option Λ) :
    TM2.Stmt (Alph (K := K) β) Λ (σ × Option β) :=
  .pop src₀ (fun st₀ head => (st₀.1, head))
    (.branch (fun st₀ => st₀.2.isSome)
      (.push left (fun st₀ => st₀.2.getD fallback)
        (.push right (fun st₀ => st₀.2.getD fallback) (.goto fun _ => loopLbl)))
      (Red.MXfer.exitAt right exit))
def forkTps (src₀ left right : K) (base : K → List β)
    (inp leftOut rightOut : List β) : K → List β :=
  Function.update (Function.update (Function.update base src₀ inp) left leftOut)
    right rightOut
@[simp] theorem forkTps_src (src₀ left right : K)
    (srcLeft : src₀ ≠ left) (srcRight : src₀ ≠ right)
    (base : K → List β) (inp leftOut rightOut : List β) :
    forkTps src₀ left right base inp leftOut rightOut src₀ = inp := by
  simp [forkTps, srcLeft, srcRight]
@[simp] theorem forkTps_left (src₀ left right : K) (leftRight : left ≠ right)
    (base : K → List β) (inp leftOut rightOut : List β) :
    forkTps src₀ left right base inp leftOut rightOut left = leftOut := by
  simp [forkTps, leftRight]
@[simp] theorem forkTps_right (src₀ left right : K)
    (base : K → List β) (inp leftOut rightOut : List β) :
    forkTps src₀ left right base inp leftOut rightOut right = rightOut := by
  simp [forkTps]
@[simp] theorem forkTps_self (src₀ left right : K) (base : K → List β) :
    forkTps src₀ left right base (base src₀) (base left) (base right) = base := by
  simp [forkTps]
private theorem update_fork_src_inline_MCopy (src₀ left right : K)
    (srcLeft : src₀ ≠ left) (srcRight : src₀ ≠ right) (leftRight : left ≠ right)
    (base : K → List β) (inp leftOut rightOut repl : List β) :
    Function.update (forkTps src₀ left right base inp leftOut rightOut)
      src₀ repl = forkTps src₀ left right base repl leftOut rightOut := by
  funext k
  by_cases hs : k = src₀
  · subst k; simp [forkTps, srcLeft, srcRight]
  · by_cases hl : k = left
    · subst k; simp [forkTps, Ne.symm srcLeft, leftRight]
    · by_cases hr : k = right
      · subst k; simp [forkTps, Ne.symm srcRight]
      · simp [forkTps, hs, hl, hr]
private theorem update_fork_left_inline_MCopy (src₀ left right : K) (leftRight : left ≠ right)
    (base : K → List β) (inp leftOut rightOut repl : List β) :
    Function.update (forkTps src₀ left right base inp leftOut rightOut)
      left repl = forkTps src₀ left right base inp repl rightOut := by
  funext k
  by_cases hl : k = left
  · subst k; simp [forkTps, leftRight]
  · by_cases hr : k = right
    · subst k; simp [forkTps, Ne.symm leftRight]
    · simp [forkTps, hl, hr]
private theorem update_fork_right_inline_MCopy (src₀ left right : K)
    (base : K → List β) (inp leftOut rightOut repl : List β) :
    Function.update (forkTps src₀ left right base inp leftOut rightOut)
      right repl = forkTps src₀ left right base inp leftOut repl := by
  simp [forkTps]
theorem forkStep_empty (src₀ left right : K)
    (srcLeft : src₀ ≠ left) (srcRight : src₀ ≠ right) (leftRight : left ≠ right)
    (fallback : β) (loopLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K) β) Λ (σ × Option β))
    (atLoop : prog loopLbl = forkLoop src₀ left right fallback loopLbl exit)
    (base : K → List β) (leftOut rightOut : List β) (env : σ) (reg₀ : Option β) :
    TM2.step prog
      ⟨some loopLbl, (env, reg₀), forkTps src₀ left right base [] leftOut rightOut⟩ =
        some ⟨exit, (env, none), forkTps src₀ left right base [] leftOut rightOut⟩ := by
  change some (TM2.stepAux (prog loopLbl) (env, reg₀)
    (forkTps src₀ left right base [] leftOut rightOut)) = _
  rw [atLoop]
  cases exit <;>
    simp [forkLoop, Red.MXfer.exitAt, TM2.stepAux, srcLeft, srcRight,
      leftRight, update_fork_src_inline_MCopy]
theorem forkStep_cons (src₀ left right : K)
    (srcLeft : src₀ ≠ left) (srcRight : src₀ ≠ right) (leftRight : left ≠ right)
    (fallback : β) (loopLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K) β) Λ (σ × Option β))
    (atLoop : prog loopLbl = forkLoop src₀ left right fallback loopLbl exit)
    (base : K → List β) (head : β) (inp leftOut rightOut : List β)
    (env : σ) (reg₀ : Option β) :
    TM2.step prog
      ⟨some loopLbl, (env, reg₀),
        forkTps src₀ left right base (head :: inp) leftOut rightOut⟩ =
      some ⟨some loopLbl, (env, some head),
        forkTps src₀ left right base inp (head :: leftOut) (head :: rightOut)⟩ := by
  change some (TM2.stepAux (prog loopLbl) (env, reg₀)
    (forkTps src₀ left right base (head :: inp) leftOut rightOut)) = _
  rw [atLoop]
  simp [forkLoop, TM2.stepAux, srcLeft, srcRight, leftRight,
    update_fork_src_inline_MCopy, update_fork_left_inline_MCopy, update_fork_right_inline_MCopy]
theorem forkTrace (src₀ left right : K)
    (srcLeft : src₀ ≠ left) (srcRight : src₀ ≠ right) (leftRight : left ≠ right)
    (fallback : β) (loopLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K) β) Λ (σ × Option β))
    (atLoop : prog loopLbl = forkLoop src₀ left right fallback loopLbl exit)
    (base : K → List β) (inp leftOut rightOut : List β)
    (env : σ) (reg₀ : Option β) :
    (MCompos.advance (TM2.step prog))^[inp.length + 1]
      (some ⟨some loopLbl, (env, reg₀),
        forkTps src₀ left right base inp leftOut rightOut⟩) =
      some ⟨exit, (env, none), forkTps src₀ left right base []
        (inp.reverse ++ leftOut) (inp.reverse ++ rightOut)⟩ := by
  induction inp generalizing leftOut rightOut reg₀ with
  | nil =>
    simpa only [List.length_nil, Nat.zero_add, Function.iterate_one,
      MCompos.advance_some, List.reverse_nil, List.nil_append] using
        forkStep_empty src₀ left right srcLeft srcRight leftRight fallback loopLbl exit
          prog atLoop base leftOut rightOut env reg₀
  | cons head inp ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (MCompos.advance (TM2.step prog))^[inp.length + 1]
      (TM2.step prog ⟨some loopLbl, (env, reg₀),
        forkTps src₀ left right base (head :: inp) leftOut rightOut⟩) = _
    rw [forkStep_cons src₀ left right srcLeft srcRight leftRight fallback loopLbl exit
      prog atLoop base head inp leftOut rightOut env reg₀, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
def drainedTps (src₀ tmp : K) (base : K → List β) : K → List β :=
  Red.MXfer.tpsAt src₀ tmp base [] (base src₀).reverse
theorem restoredTps (src₀ dst₀ tmp : K)
    (srcDst : src₀ ≠ dst₀) (srcTmp : src₀ ≠ tmp)
    (dstTmp : dst₀ ≠ tmp) (base : K → List β)
    (tmpEmpty : base tmp = []) :
    forkTps tmp src₀ dst₀ (drainedTps src₀ tmp base) []
      (base src₀) (base src₀ ++ base dst₀) =
        Function.update base dst₀ (base src₀ ++ base dst₀) := by
  funext k
  by_cases hs : k = src₀
  · subst k
    simp [forkTps, srcDst]
  · by_cases hd : k = dst₀
    · subst k; simp [forkTps]
    · by_cases ht : k = tmp
      · subst k
        simp [forkTps, Ne.symm srcTmp, Ne.symm dstTmp, tmpEmpty]
      · simp [forkTps, drainedTps, Red.MXfer.tpsAt, hs, hd, ht]
theorem copyTrace (src₀ dst₀ tmp : K)
    (srcDst : src₀ ≠ dst₀) (srcTmp : src₀ ≠ tmp)
    (dstTmp : dst₀ ≠ tmp)
    (fallback : β) (firstLbl secondLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K) β) Λ (σ × Option β))
    (atFirst : prog firstLbl =
      Red.MXfer.loopAt src₀ tmp id fallback firstLbl (some secondLbl))
    (atSecond : prog secondLbl = forkLoop tmp src₀ dst₀ fallback secondLbl exit)
    (base : K → List β) (tmpEmpty : base tmp = [])
    (env : σ) (reg₀ : Option β) :
    (MCompos.advance (TM2.step prog))^[2 * ((base src₀).length + 1)]
      (some ⟨some firstLbl, (env, reg₀), base⟩) =
      some ⟨exit, (env, none),
        Function.update base dst₀ (base src₀ ++ base dst₀)⟩ := by
  have first := Red.MXfer.xferAt_fromTps src₀ tmp srcTmp
    id fallback firstLbl (some secondLbl) prog atFirst base env reg₀
  change (MCompos.advance (TM2.step prog))^[(base src₀).length + 1]
    (some ⟨some firstLbl, (env, reg₀), base⟩) = _ at first
  simp only [List.map_id, tmpEmpty, List.append_nil] at first
  have second := forkTrace tmp src₀ dst₀ (Ne.symm srcTmp)
    (Ne.symm dstTmp) srcDst fallback secondLbl exit prog atSecond
    (drainedTps src₀ tmp base)
    (drainedTps src₀ tmp base tmp) (drainedTps src₀ tmp base src₀)
    (drainedTps src₀ tmp base dst₀) env none
  simp only [forkTps_self] at second
  have tmpWord : drainedTps src₀ tmp base tmp = (base src₀).reverse := by
    simp [drainedTps]
  have srcWord : drainedTps src₀ tmp base src₀ = [] := by
    simp [drainedTps, srcTmp]
  have dstWord : drainedTps src₀ tmp base dst₀ = base dst₀ := by
    simp [drainedTps, Red.MXfer.tpsAt, Ne.symm srcDst,
      dstTmp]
  rw [tmpWord, srcWord, dstWord] at second
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at second
  rw [restoredTps src₀ dst₀ tmp srcDst srcTmp dstTmp
    base tmpEmpty] at second
  rw [show 2 * ((base src₀).length + 1) =
    ((base src₀).length + 1) + ((base src₀).length + 1) by omega,
    Function.iterate_add_apply, first]
  exact second
def copyInTime (src₀ dst₀ tmp : K)
    (srcDst : src₀ ≠ dst₀) (srcTmp : src₀ ≠ tmp)
    (dstTmp : dst₀ ≠ tmp)
    (fallback : β) (firstLbl secondLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K) β) Λ (σ × Option β))
    (atFirst : prog firstLbl =
      Red.MXfer.loopAt src₀ tmp id fallback firstLbl (some secondLbl))
    (atSecond : prog secondLbl = forkLoop tmp src₀ dst₀ fallback secondLbl exit)
    (base : K → List β) (tmpEmpty : base tmp = [])
    (env : σ) (reg₀ : Option β) :
    StateTransition.EvalsToInTime (TM2.step prog)
      ⟨some firstLbl, (env, reg₀), base⟩
      (some ⟨exit, (env, none),
        Function.update base dst₀ (base src₀ ++ base dst₀)⟩)
      (2 * ((base src₀).length + 1)) where
  steps := 2 * ((base src₀).length + 1)
  evals_in_steps := copyTrace src₀ dst₀ tmp srcDst srcTmp
    dstTmp fallback firstLbl secondLbl exit prog atFirst atSecond base
    tmpEmpty env reg₀
  steps_le_m := Nat.le_refl _
end MCG.Fdns.Cpx.MCopy
namespace MCG.Red.MSubstitution
open Turing
open MCG.Fdns.Cpx
section PushWord
variable {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
def pushWord (dst : K) : List (Γ dst) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], continuation => continuation
  | symbol :: word, continuation =>
      .push dst (fun _ => symbol) (pushWord dst word continuation)
theorem stepAux_pushWord (dst : K) (word : List (Γ dst))
    (continuation : TM2.Stmt Γ Λ σ) (st₀ : σ) (tps : ∀ k, List (Γ k)) :
    TM2.stepAux (pushWord dst word continuation) st₀ tps =
      TM2.stepAux continuation st₀
        (Function.update tps dst (word.reverse ++ tps dst)) := by
  induction word generalizing tps with
  | nil => simp [pushWord]
  | cons symbol word ih =>
    simp only [pushWord, TM2.stepAux]
    rw [ih]
    simp only [Function.update_self, Function.update_idem, List.reverse_cons,
      List.append_assoc, List.singleton_append]
omit [DecidableEq K] in
theorem stmentPushBound_pushWord (dst : K) (word : List (Γ dst))
    (continuation : TM2.Stmt Γ Λ σ) :
    Rt.stmentPushBound (pushWord dst word continuation) =
      word.length + Rt.stmentPushBound continuation := by
  induction word with
  | nil => simp [pushWord]
  | cons symbol word ih =>
    simp only [pushWord, Rt.stmentPushBound, ih, List.length_cons]
    omega
end PushWord
end MCG.Red.MSubstitution
namespace MCG.Red.MReverse
open Turing
end MCG.Red.MReverse
namespace MCG.Fdns.Cpx.MCtl
open Turing.TM2
variable {K Λ Λ' σ σ' : Type} {Γ : K → Type}
variable [DecidableEq K]
end MCG.Fdns.Cpx.MCtl
namespace MCG.Fdns.Cpx.MStackSwap
open Turing.TM2
variable {A B C Λ σ : Type}
  {ΓA : A → Type} {ΓB : B → Type} {ΓC : C → Type}
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]
end MCG.Fdns.Cpx.MStackSwap
end OAI
end
section
namespace OAI
namespace MCG.Fdns.Cpx.MSeq
open Turing
end MCG.Fdns.Cpx.MSeq
namespace MCG.Red.MTransducer
open Turing
open MCG.Fdns.Cpx
open MSubstitution (pushWord stepAux_pushWord stmentPushBound_pushWord)
variable {Q : Type} [Fintype Q]
def out₀ (trans₀ : Q → Bool → Q) (emit : Q → Bool → List Bool) :
    Q → List Bool → List Bool
  | _, [] => []
  | st₀, symbol :: inp =>
      emit st₀ symbol ++ out₀ trans₀ emit (trans₀ st₀ symbol) inp
end MCG.Red.MTransducer
namespace MCG.Fdns.Cpx.MTransducerCopy
open Turing
open Red.MSubstitution (pushWord stepAux_pushWord)
variable {K Λ σ Q : Type} [DecidableEq K]
abbrev Alph (K : Type) (_ : K) := Bool
abbrev St (σ Q : Type) := (σ × Q) × Option Bool
def scanLoop (src₀ tmp : K) (init : Q)
    (emitterLbl : Q → Bool → Λ) (restoreLbl : Λ) :
    TM2.Stmt (Alph K) Λ (St σ Q) :=
  .pop src₀ (fun st₀ head => (st₀.1, head))
    (.branch (fun st₀ => st₀.2.isSome)
      (.push tmp (fun st₀ => st₀.2.getD false)
        (.goto fun st₀ => emitterLbl st₀.1.2 (st₀.2.getD false)))
      (.load (fun st₀ => ((st₀.1.1, init), none)) (.goto fun _ => restoreLbl)))
def emitter (dst₀ : K) (trans₀ : Q → Bool → Q)
    (emit : Q → Bool → List Bool) (scanLbl : Λ) (ctl : Q) (symbol : Bool) :
    TM2.Stmt (Alph K) Λ (St σ Q) :=
  .load (fun st₀ => ((st₀.1.1, trans₀ ctl symbol), st₀.2))
    (pushWord dst₀ (emit ctl symbol) (.goto fun _ => scanLbl))
abbrev tps (src₀ tmp dst₀ : K) (base : K → List Bool)
    (inp tmpWord outWord : List Bool) : K → List Bool :=
  MCopy.forkTps src₀ tmp dst₀ base inp tmpWord outWord
private theorem update_src_inline_MTransducerCopy (src₀ tmp dst₀ : K)
    (srcTmp : src₀ ≠ tmp) (srcDst : src₀ ≠ dst₀)
    (tmpDst : tmp ≠ dst₀) (base : K → List Bool)
    (inp tmpWord outWord repl : List Bool) :
    Function.update (tps src₀ tmp dst₀ base inp tmpWord outWord)
      src₀ repl = tps src₀ tmp dst₀ base repl tmpWord outWord := by
  funext k
  by_cases hs : k = src₀
  · subst k; simp [tps, MCopy.forkTps, srcTmp, srcDst]
  · by_cases ht : k = tmp
    · subst k; simp [tps, MCopy.forkTps, Ne.symm srcTmp, tmpDst]
    · by_cases hd : k = dst₀
      · subst k; simp [tps, MCopy.forkTps, Ne.symm srcDst]
      · simp [tps, MCopy.forkTps, hs, ht, hd]
private theorem update_tmp_inline_MTransducerCopy (src₀ tmp dst₀ : K)
    (tmpDst : tmp ≠ dst₀) (base : K → List Bool)
    (inp tmpWord outWord repl : List Bool) :
    Function.update (tps src₀ tmp dst₀ base inp tmpWord outWord)
      tmp repl = tps src₀ tmp dst₀ base inp repl outWord := by
  funext k
  by_cases ht : k = tmp
  · subst k; simp [tps, MCopy.forkTps, tmpDst]
  · by_cases hd : k = dst₀
    · subst k; simp [tps, MCopy.forkTps, Ne.symm tmpDst]
    · simp [tps, MCopy.forkTps, ht, hd]
private theorem update_out_inline_MTransducerCopy (src₀ tmp dst₀ : K) (base : K → List Bool)
    (inp tmpWord outWord repl : List Bool) :
    Function.update (tps src₀ tmp dst₀ base inp tmpWord outWord)
      dst₀ repl = tps src₀ tmp dst₀ base inp tmpWord repl := by
  simp [tps, MCopy.forkTps]
theorem scanStep_empty (src₀ tmp dst₀ : K)
    (srcTmp : src₀ ≠ tmp) (srcDst : src₀ ≠ dst₀)
    (tmpDst : tmp ≠ dst₀)
    (init : Q) (scanLbl restoreLbl : Λ) (emitterLbl : Q → Bool → Λ)
    (prog : Λ → TM2.Stmt (Alph K) Λ (St σ Q))
    (atScan : prog scanLbl = scanLoop src₀ tmp init emitterLbl restoreLbl)
    (base : K → List Bool) (tmpWord outWord : List Bool)
    (env : σ) (ctl : Q) (reg₀ : Option Bool) :
    TM2.step prog ⟨some scanLbl, ((env, ctl), reg₀),
      tps src₀ tmp dst₀ base [] tmpWord outWord⟩ =
      some ⟨some restoreLbl, ((env, init), none),
        tps src₀ tmp dst₀ base [] tmpWord outWord⟩ := by
  change some (TM2.stepAux (prog scanLbl) ((env, ctl), reg₀)
    (tps src₀ tmp dst₀ base [] tmpWord outWord)) = _
  rw [atScan]
  simp [scanLoop, TM2.stepAux, srcTmp, srcDst, tmpDst,
    update_src_inline_MTransducerCopy]
theorem scanStep_cons (src₀ tmp dst₀ : K)
    (srcTmp : src₀ ≠ tmp) (srcDst : src₀ ≠ dst₀)
    (tmpDst : tmp ≠ dst₀)
    (init : Q) (scanLbl restoreLbl : Λ) (emitterLbl : Q → Bool → Λ)
    (prog : Λ → TM2.Stmt (Alph K) Λ (St σ Q))
    (atScan : prog scanLbl = scanLoop src₀ tmp init emitterLbl restoreLbl)
    (base : K → List Bool) (symbol : Bool) (inp tmpWord outWord : List Bool)
    (env : σ) (ctl : Q) (reg₀ : Option Bool) :
    TM2.step prog ⟨some scanLbl, ((env, ctl), reg₀),
      tps src₀ tmp dst₀ base (symbol :: inp) tmpWord outWord⟩ =
      some ⟨some (emitterLbl ctl symbol), ((env, ctl), some symbol),
        tps src₀ tmp dst₀ base inp (symbol :: tmpWord) outWord⟩ := by
  change some (TM2.stepAux (prog scanLbl) ((env, ctl), reg₀)
    (tps src₀ tmp dst₀ base (symbol :: inp) tmpWord outWord)) = _
  rw [atScan]
  simp [scanLoop, TM2.stepAux, srcTmp, srcDst, tmpDst,
    update_src_inline_MTransducerCopy, update_tmp_inline_MTransducerCopy]
theorem emitterStep (src₀ tmp dst₀ : K)
    (trans₀ : Q → Bool → Q) (emit : Q → Bool → List Bool)
    (scanLbl : Λ) (emitterLbl : Q → Bool → Λ)
    (prog : Λ → TM2.Stmt (Alph K) Λ (St σ Q))
    (atEmitter : ∀ ctl symbol, prog (emitterLbl ctl symbol) =
      emitter dst₀ trans₀ emit scanLbl ctl symbol)
    (base : K → List Bool) (inp tmpWord outWord : List Bool)
    (env : σ) (ctl : Q) (symbol : Bool) :
    TM2.step prog ⟨some (emitterLbl ctl symbol), ((env, ctl), some symbol),
      tps src₀ tmp dst₀ base inp tmpWord outWord⟩ =
      some ⟨some scanLbl, ((env, trans₀ ctl symbol), some symbol),
        tps src₀ tmp dst₀ base inp tmpWord
          ((emit ctl symbol).reverse ++ outWord)⟩ := by
  change some (TM2.stepAux (prog (emitterLbl ctl symbol)) ((env, ctl), some symbol)
    (tps src₀ tmp dst₀ base inp tmpWord outWord)) = _
  rw [atEmitter]
  simp only [emitter, TM2.stepAux]
  rw [stepAux_pushWord]
  simp only [TM2.stepAux, MCopy.forkTps_right]
  rw [update_out_inline_MTransducerCopy]
theorem twoCost_cons (src₀ tmp dst₀ : K)
    (srcTmp : src₀ ≠ tmp) (srcDst : src₀ ≠ dst₀)
    (tmpDst : tmp ≠ dst₀)
    (init : Q) (trans₀ : Q → Bool → Q) (emit : Q → Bool → List Bool)
    (scanLbl restoreLbl : Λ) (emitterLbl : Q → Bool → Λ)
    (prog : Λ → TM2.Stmt (Alph K) Λ (St σ Q))
    (atScan : prog scanLbl = scanLoop src₀ tmp init emitterLbl restoreLbl)
    (atEmitter : ∀ ctl symbol, prog (emitterLbl ctl symbol) =
      emitter dst₀ trans₀ emit scanLbl ctl symbol)
    (base : K → List Bool) (symbol : Bool) (inp tmpWord outWord : List Bool)
    (env : σ) (ctl : Q) (reg₀ : Option Bool) :
    (MCompos.advance (TM2.step prog))^[2]
      (some ⟨some scanLbl, ((env, ctl), reg₀),
        tps src₀ tmp dst₀ base (symbol :: inp) tmpWord outWord⟩) =
      some ⟨some scanLbl, ((env, trans₀ ctl symbol), some symbol),
        tps src₀ tmp dst₀ base inp (symbol :: tmpWord)
          ((emit ctl symbol).reverse ++ outWord)⟩ := by
  change (TM2.step prog ⟨some scanLbl, ((env, ctl), reg₀),
    tps src₀ tmp dst₀ base (symbol :: inp) tmpWord outWord⟩).bind
      (TM2.step prog) = _
  rw [scanStep_cons src₀ tmp dst₀ srcTmp srcDst tmpDst
    init scanLbl restoreLbl emitterLbl prog atScan base symbol inp tmpWord
    outWord env ctl reg₀]
  exact emitterStep src₀ tmp dst₀ trans₀ emit scanLbl emitterLbl prog
    atEmitter base inp (symbol :: tmpWord) outWord env ctl symbol
theorem scanTrace (src₀ tmp dst₀ : K)
    (srcTmp : src₀ ≠ tmp) (srcDst : src₀ ≠ dst₀)
    (tmpDst : tmp ≠ dst₀)
    (init : Q) (trans₀ : Q → Bool → Q) (emit : Q → Bool → List Bool)
    (scanLbl restoreLbl : Λ) (emitterLbl : Q → Bool → Λ)
    (prog : Λ → TM2.Stmt (Alph K) Λ (St σ Q))
    (atScan : prog scanLbl = scanLoop src₀ tmp init emitterLbl restoreLbl)
    (atEmitter : ∀ ctl symbol, prog (emitterLbl ctl symbol) =
      emitter dst₀ trans₀ emit scanLbl ctl symbol)
    (base : K → List Bool) (inp tmpWord outWord : List Bool)
    (env : σ) (ctl : Q) (reg₀ : Option Bool) :
    (MCompos.advance (TM2.step prog))^[2 * inp.length + 1]
      (some ⟨some scanLbl, ((env, ctl), reg₀),
        tps src₀ tmp dst₀ base inp tmpWord outWord⟩) =
      some ⟨some restoreLbl, ((env, init), none),
        tps src₀ tmp dst₀ base [] (inp.reverse ++ tmpWord)
          ((Red.MTransducer.out₀ trans₀ emit ctl inp).reverse ++ outWord)⟩ := by
  induction inp generalizing ctl tmpWord outWord reg₀ with
  | nil =>
    simpa only [List.length_nil, Nat.mul_zero, Nat.zero_add, Function.iterate_one,
      MCompos.advance_some, Red.MTransducer.out₀, List.reverse_nil,
      List.nil_append] using
      scanStep_empty src₀ tmp dst₀ srcTmp srcDst tmpDst
        init scanLbl restoreLbl emitterLbl prog atScan base tmpWord outWord
        env ctl reg₀
  | cons symbol inp ih =>
    rw [List.length_cons, show 2 * (inp.length + 1) + 1 = (2 * inp.length + 1) + 2 by omega,
      Function.iterate_add_apply]
    rw [twoCost_cons src₀ tmp dst₀ srcTmp srcDst tmpDst
      init trans₀ emit scanLbl restoreLbl emitterLbl prog atScan atEmitter base
      symbol inp tmpWord outWord env ctl reg₀, ih]
    simp only [Red.MTransducer.out₀, List.reverse_append, List.reverse_cons,
      List.append_assoc, List.singleton_append]
theorem restoreTps (src₀ tmp dst₀ : K)
    (srcTmp : src₀ ≠ tmp) (srcDst : src₀ ≠ dst₀)
    (tmpDst : tmp ≠ dst₀)
    (base : K → List Bool) (tmpEmpty : base tmp = []) (outWord : List Bool) :
    Red.MXfer.tpsAt tmp src₀
      (tps src₀ tmp dst₀ base [] (base src₀).reverse outWord)
      [] (base src₀) = Function.update base dst₀ outWord := by
  funext k
  by_cases hs : k = src₀
  · subst k; simp [Red.MXfer.tpsAt, srcDst]
  · by_cases ht : k = tmp
    · subst k
      simp [Red.MXfer.tpsAt, Ne.symm srcTmp, tmpDst, tmpEmpty]
    · by_cases hd : k = dst₀
      · subst k
        simp [Red.MXfer.tpsAt, tps, MCopy.forkTps,
          Ne.symm srcDst, Ne.symm tmpDst]
      · simp [Red.MXfer.tpsAt, tps, MCopy.forkTps, hs, ht, hd]
theorem transduceCopyTrace (src₀ tmp dst₀ : K)
    (srcTmp : src₀ ≠ tmp) (srcDst : src₀ ≠ dst₀)
    (tmpDst : tmp ≠ dst₀)
    (init : Q) (trans₀ : Q → Bool → Q) (emit : Q → Bool → List Bool)
    (scanLbl restoreLbl : Λ) (emitterLbl : Q → Bool → Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph K) Λ (St σ Q))
    (atScan : prog scanLbl = scanLoop src₀ tmp init emitterLbl restoreLbl)
    (atEmitter : ∀ ctl symbol, prog (emitterLbl ctl symbol) =
      emitter dst₀ trans₀ emit scanLbl ctl symbol)
    (atRestore : prog restoreLbl =
      Red.MXfer.loopAt tmp src₀ id false restoreLbl exit)
    (base : K → List Bool) (tmpEmpty : base tmp = [])
    (env : σ) (ctl : Q) (reg₀ : Option Bool) :
    (MCompos.advance (TM2.step prog))^[3 * (base src₀).length + 2]
      (some ⟨some scanLbl, ((env, ctl), reg₀), base⟩) =
      some ⟨exit, ((env, init), none),
        Function.update base dst₀
          ((Red.MTransducer.out₀ trans₀ emit ctl (base src₀)).reverse ++
            base dst₀)⟩ := by
  have scan := scanTrace src₀ tmp dst₀ srcTmp srcDst tmpDst
    init trans₀ emit scanLbl restoreLbl emitterLbl prog atScan atEmitter base
    (base src₀) (base tmp) (base dst₀) env ctl reg₀
  have tpsSelf : tps src₀ tmp dst₀ base (base src₀) (base tmp)
      (base dst₀) = base := MCopy.forkTps_self src₀ tmp dst₀ base
  rw [tpsSelf] at scan
  simp only [tmpEmpty, List.append_nil] at scan
  let outWord :=
    (Red.MTransducer.out₀ trans₀ emit ctl (base src₀)).reverse ++ base dst₀
  let scanned := tps src₀ tmp dst₀ base [] (base src₀).reverse outWord
  have restore := Red.MXfer.xferAt_fromTps tmp src₀ (Ne.symm srcTmp)
    id false restoreLbl exit prog atRestore scanned (env, init) none
  change (MCompos.advance (TM2.step prog))^[(scanned tmp).length + 1]
    (some ⟨some restoreLbl, ((env, init), none), scanned⟩) = _ at restore
  have tmpWord : scanned tmp = (base src₀).reverse := by
    simp [scanned, tmpDst]
  have srcWord : scanned src₀ = [] := by
    simp [scanned, srcTmp, srcDst]
  rw [tmpWord, srcWord] at restore
  simp only [List.map_id, List.reverse_reverse, List.append_nil, List.length_reverse] at restore
  rw [restoreTps src₀ tmp dst₀ srcTmp srcDst tmpDst
    base tmpEmpty outWord] at restore
  rw [show 3 * (base src₀).length + 2 =
    ((base src₀).length + 1) + (2 * (base src₀).length + 1) by omega,
    Function.iterate_add_apply, scan]
  exact restore
end MCG.Fdns.Cpx.MTransducerCopy
end OAI
end
section
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) : ite c a b = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) : ite c a b = b := if_neg h
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {t : c → α} {e : ¬c → α} (h : c) : dite c t e = t h := dif_pos h
theorem dite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {t : c → α} {e : ¬c → α} (h : ¬c) : dite c t e = e h := dif_neg h
theorem List.sum_le_length_nsmul {M : Type _} [AddMonoid M] [Preorder M] [AddLeftMono M] [AddRightMono M]
    (l : List M) (n : M) (h : ∀ x ∈ l, x ≤ n) : l.sum ≤ l.length • n := List.sum_le_card_nsmul l n h
end
section
namespace OAI
namespace MCG.Fdns.Hastad.SrcM
open Turing
open MCG.Fdns.Cpx
variable {K Λ σ : Type} [DecidableEq K]
abbrev Alph (_ : K) := Bool
def fldLoop (src₀ dst₀ : K) (loopLbl : Λ) (exit : Option Λ) :
    TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool) :=
  .pop src₀ (fun st₀ head => (st₀.1, head))
    (.branch (fun st₀ => st₀.2.getD false)
      (.push dst₀ (fun _ => true) (.goto fun _ => loopLbl))
      (.load (fun st₀ => (st₀.1, none))
        (Red.MXfer.exitAt dst₀ exit)))
def fldStart (dst₀ : K) (loopLbl : Λ) :
    TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool) :=
  .push dst₀ (fun _ => false) (.goto fun _ => loopLbl)
def fldTps (src₀ dst₀ : K) (base : K → List Bool)
    (inp out₀ : List Bool) : K → List Bool :=
  Function.update (Function.update base src₀ inp) dst₀ out₀
@[simp] theorem fldTps_src (src₀ dst₀ : K) (hne : src₀ ≠ dst₀)
    (base : K → List Bool) (inp out₀ : List Bool) :
    fldTps src₀ dst₀ base inp out₀ src₀ = inp := by
  simp [fldTps, hne]
@[simp] theorem fldTps_dst (src₀ dst₀ : K)
    (base : K → List Bool) (inp out₀ : List Bool) :
    fldTps src₀ dst₀ base inp out₀ dst₀ = out₀ := by
  simp [fldTps]
@[simp] theorem fldTps_self (src₀ dst₀ : K) (base : K → List Bool) :
    fldTps src₀ dst₀ base (base src₀) (base dst₀) = base := by
  simp [fldTps]
private theorem update_fld_src_inline_SrcM (src₀ dst₀ : K) (hne : src₀ ≠ dst₀)
    (base : K → List Bool) (inp out₀ repl : List Bool) :
    Function.update (fldTps src₀ dst₀ base inp out₀) src₀ repl =
      fldTps src₀ dst₀ base repl out₀ := by
  funext p
  by_cases hs : p = src₀
  · subst p; simp [fldTps, hne]
  · by_cases hd : p = dst₀
    · subst p; simp [fldTps, Ne.symm hne]
    · simp [fldTps, hs, hd]
private theorem update_fld_dst_inline_SrcM (src₀ dst₀ : K)
    (base : K → List Bool) (inp out₀ repl : List Bool) :
    Function.update (fldTps src₀ dst₀ base inp out₀) dst₀ repl =
      fldTps src₀ dst₀ base inp repl := by
  simp [fldTps]
theorem fldStep_delimiter (src₀ dst₀ : K) (hne : src₀ ≠ dst₀)
    (loopLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atLoop : prog loopLbl = fldLoop src₀ dst₀ loopLbl exit)
    (base : K → List Bool) (suf out₀ : List Bool) (env : σ) (reg₀ : Option Bool) :
    TM2.step prog
      ⟨some loopLbl, (env, reg₀), fldTps src₀ dst₀ base (false :: suf) out₀⟩ =
      some ⟨exit, (env, none), fldTps src₀ dst₀ base suf out₀⟩ := by
  change some (TM2.stepAux (prog loopLbl) (env, reg₀)
    (fldTps src₀ dst₀ base (false :: suf) out₀)) = _
  rw [atLoop]
  cases exit <;>
    simp [fldLoop, Red.MXfer.exitAt, TM2.stepAux, hne, update_fld_src_inline_SrcM]
theorem fldStep_true (src₀ dst₀ : K) (hne : src₀ ≠ dst₀)
    (loopLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atLoop : prog loopLbl = fldLoop src₀ dst₀ loopLbl exit)
    (base : K → List Bool) (inp out₀ : List Bool) (env : σ) (reg₀ : Option Bool) :
    TM2.step prog
      ⟨some loopLbl, (env, reg₀), fldTps src₀ dst₀ base (true :: inp) out₀⟩ =
      some ⟨some loopLbl, (env, some true),
        fldTps src₀ dst₀ base inp (true :: out₀)⟩ := by
  change some (TM2.stepAux (prog loopLbl) (env, reg₀)
    (fldTps src₀ dst₀ base (true :: inp) out₀)) = _
  rw [atLoop]
  simp [fldLoop, TM2.stepAux, hne, update_fld_src_inline_SrcM, update_fld_dst_inline_SrcM]
theorem fldLoopTrace (src₀ dst₀ : K) (hne : src₀ ≠ dst₀)
    (loopLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atLoop : prog loopLbl = fldLoop src₀ dst₀ loopLbl exit)
    (base : K → List Bool) (n : Nat) (suf out₀ : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    (MCompos.advance (TM2.step prog))^[n + 1]
      (some ⟨some loopLbl, (env, reg₀),
        fldTps src₀ dst₀ base (word₀ n ++ suf) out₀⟩) =
      some ⟨exit, (env, none),
        fldTps src₀ dst₀ base suf (List.replicate n true ++ out₀)⟩ := by
  induction n generalizing out₀ reg₀ with
  | zero =>
    simpa only [Nat.zero_add, Function.iterate_one, MCompos.advance_some,
      word₀, List.replicate_zero, List.nil_append, List.singleton_append] using
      fldStep_delimiter src₀ dst₀ hne loopLbl exit prog atLoop
        base suf out₀ env reg₀
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simp only [word₀, List.replicate_succ, List.cons_append]
    change (MCompos.advance (TM2.step prog))^[n + 1]
      (TM2.step prog ⟨some loopLbl, (env, reg₀),
        fldTps src₀ dst₀ base (true :: (word₀ n ++ suf)) out₀⟩) = _
    rw [fldStep_true src₀ dst₀ hne loopLbl exit prog atLoop, ih]
    have hrotate : List.replicate n true ++ true :: out₀ =
        true :: (List.replicate n true ++ out₀) := by
      calc
        _ = (List.replicate n true ++ [true]) ++ out₀ := by simp
        _ = List.replicate (n + 1) true ++ out₀ := by rw [List.replicate_succ']
        _ = _ := by rw [List.replicate_succ, List.cons_append]
    rw [hrotate]
theorem fldStartStep (src₀ dst₀ : K)
    (startLbl loopLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atStart : prog startLbl = fldStart dst₀ loopLbl)
    (base : K → List Bool) (inp out₀ : List Bool) (env : σ) (reg₀ : Option Bool) :
    TM2.step prog
      ⟨some startLbl, (env, reg₀), fldTps src₀ dst₀ base inp out₀⟩ =
      some ⟨some loopLbl, (env, reg₀),
        fldTps src₀ dst₀ base inp (false :: out₀)⟩ := by
  change some (TM2.stepAux (prog startLbl) (env, reg₀)
    (fldTps src₀ dst₀ base inp out₀)) = _
  rw [atStart]
  simp [fldStart, TM2.stepAux, update_fld_dst_inline_SrcM]
def fldInTime (src₀ dst₀ : K) (hne : src₀ ≠ dst₀)
    (startLbl loopLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atStart : prog startLbl = fldStart dst₀ loopLbl)
    (atLoop : prog loopLbl = fldLoop src₀ dst₀ loopLbl exit)
    (base : K → List Bool) (n : Nat) (suf : List Bool)
    (hinp : base src₀ = word₀ n ++ suf)
    (env : σ) (reg₀ : Option Bool) :
    StateTransition.EvalsToInTime (TM2.step prog)
      ⟨some startLbl, (env, reg₀), base⟩
      (some ⟨exit, (env, none),
        fldTps src₀ dst₀ base suf (word₀ n ++ base dst₀)⟩)
      (n + 2) where
  steps := n + 2
  evals_in_steps := by
    have hbase : fldTps src₀ dst₀ base (word₀ n ++ suf)
        (base dst₀) = base := by rw [← hinp, fldTps_self]
    conv_lhs => rw [← hbase]
    change (MCompos.advance (TM2.step prog))^[(n + 1) + 1]
      (some ⟨some startLbl, (env, reg₀),
        fldTps src₀ dst₀ base (word₀ n ++ suf) (base dst₀)⟩) = _
    rw [Function.iterate_succ_apply]
    change (MCompos.advance (TM2.step prog))^[n + 1]
      (TM2.step prog ⟨some startLbl, (env, reg₀),
        fldTps src₀ dst₀ base (word₀ n ++ suf) (base dst₀)⟩) = _
    rw [fldStartStep src₀ dst₀ startLbl loopLbl prog atStart,
      fldLoopTrace src₀ dst₀ hne loopLbl exit prog atLoop]
    simp [word₀, List.append_assoc]
  steps_le_m := Nat.le_refl _
end MCG.Fdns.Hastad.SrcM
namespace MCG.Fdns.Cpx.MDrain
open Turing
variable {K Λ σ : Type} [DecidableEq K]
abbrev Alph (_ : K) := Bool
def drain (src₀ : K) (again : Λ) (exit : Option Λ) :
    TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool) :=
  .pop src₀ (fun st₀ head => (st₀.1, head))
    (.branch (fun st₀ => st₀.2.isSome)
      (.goto fun _ => again)
      (.load (fun st₀ => (st₀.1, none)) (Red.MXfer.exitAt src₀ exit)))
theorem drainTrace (src₀ : K) (again : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atDrain : prog again = drain src₀ again exit)
    (base : K → List Bool) (word : List Bool) (env : σ) (reg₀ : Option Bool) :
    (MCompos.advance (TM2.step prog))^[word.length + 1]
      (some ⟨some again, (env, reg₀), Function.update base src₀ word⟩) =
      some ⟨exit, (env, none), Function.update base src₀ []⟩ := by
  induction word generalizing reg₀ with
  | nil =>
      change some (TM2.stepAux (prog again) (env, reg₀)
        (Function.update base src₀ [])) = _
      rw [atDrain]
      cases exit <;> simp [drain, TM2.stepAux, Red.MXfer.exitAt]
  | cons symbol word ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      change (MCompos.advance (TM2.step prog))^[word.length + 1]
        (some (TM2.stepAux (prog again) (env, reg₀)
          (Function.update base src₀ (symbol :: word)))) = _
      rw [atDrain]
      simpa [drain, TM2.stepAux] using ih (some symbol)
end MCG.Fdns.Cpx.MDrain
namespace MCG.Fdns.Cpx.MFinSequence
open Turing MCompos
variable {Cmd : Type} (LocalLbl : Cmd → Type)
def Lbl : List Cmd → Type
  | [] => Empty
  | cmd :: cmds => LocalLbl cmd ⊕ Lbl cmds
instance lblFintype [∀ cmd, Fintype (LocalLbl cmd)]
    (cmds : List Cmd) : Fintype (Lbl LocalLbl cmds) := by
  induction cmds with
  | nil => exact inferInstanceAs (Fintype Empty)
  | cons cmd cmds ih =>
      letI := ih
      exact inferInstanceAs (Fintype (LocalLbl cmd ⊕ Lbl LocalLbl cmds))
variable (main : ∀ cmd, LocalLbl cmd)
variable {K Λ σ : Type} {Γ : K → Type}
def entry : (cmds : List Cmd) → (Lbl LocalLbl cmds → Λ) → Option Λ → Option Λ
  | [], _, exit => exit
  | cmd :: _, lbls, _ => some (lbls (.inl (main cmd)))
variable (localInstr : ∀ cmd, (LocalLbl cmd → Λ) → Option Λ →
  LocalLbl cmd → TM2.Stmt Γ Λ σ)
def instr : (cmds : List Cmd) → (Lbl LocalLbl cmds → Λ) → Option Λ →
    Lbl LocalLbl cmds → TM2.Stmt Γ Λ σ
  | [], _, _, lbl => nomatch lbl
  | cmd :: cmds, lbls, exit, .inl lbl =>
      localInstr cmd (fun l => lbls (.inl l))
        (entry LocalLbl main cmds (fun l => lbls (.inr l)) exit) lbl
  | _ :: cmds, lbls, exit, .inr lbl =>
      instr cmds (fun l => lbls (.inr l)) exit lbl
variable {Data : Type} (res : Cmd → Data → Data) (cost : Cmd → Data → Nat)
def resOf : List Cmd → Data → Data
  | [], data => data
  | cmd :: cmds, data => resOf cmds (res cmd data)
def steps : List Cmd → Data → Nat
  | [], _ => 0
  | cmd :: cmds, data => cost cmd data + steps cmds (res cmd data)
variable [DecidableEq K]
theorem trace (prog : Λ → TM2.Stmt Γ Λ σ)
    (invariant : Data → Prop) (st₀ : Data → σ) (tps : Data → ∀ k, List (Γ k))
    (cmds : List Cmd)
    (localInvariant : ∀ cmd ∈ cmds, ∀ data, invariant data →
      invariant (res cmd data))
    (localTrace : ∀ cmd ∈ cmds, ∀ (lbls : LocalLbl cmd → Λ) (exit : Option Λ),
      (∀ l, prog (lbls l) = localInstr cmd lbls exit l) →
      ∀ data, invariant data →
      (advance (TM2.step prog))^[cost cmd data]
        (some ⟨some (lbls (main cmd)), st₀ data, tps data⟩) =
      some ⟨exit, st₀ (res cmd data), tps (res cmd data)⟩)
    (lbls : Lbl LocalLbl cmds → Λ) (exit : Option Λ)
    (atLbls : ∀ l, prog (lbls l) =
      instr LocalLbl main localInstr cmds lbls exit l)
    (data : Data) (valid : invariant data) :
    (advance (TM2.step prog))^[steps res cost cmds data]
      (some ⟨entry LocalLbl main cmds lbls exit, st₀ data, tps data⟩) =
    some ⟨exit, st₀ (resOf res cmds data), tps (resOf res cmds data)⟩ := by
  induction cmds generalizing data with
  | nil => rfl
  | cons cmd cmds ih =>
      have firstRun := localTrace cmd (by simp)
        (fun l => lbls (.inl l))
        (entry LocalLbl main cmds (fun l => lbls (.inr l)) exit)
        (fun l => atLbls (.inl l)) data valid
      have nextValid := localInvariant cmd (by simp) data valid
      have tailRun := ih
        (fun c hc d hd => localInvariant c (by simp [hc]) d hd)
        (fun c hc => localTrace c (by simp [hc]))
        (fun l => lbls (.inr l)) (fun l => atLbls (.inr l))
        (res cmd data) nextValid
      rw [steps, Nat.add_comm, Function.iterate_add_apply]
      change (advance (TM2.step prog))^[steps res cost cmds (res cmd data)]
        ((advance (TM2.step prog))^[cost cmd data]
          (some ⟨some (lbls (.inl (main cmd))), st₀ data, tps data⟩)) = _
      rw [firstRun]
      exact tailRun
end MCG.Fdns.Cpx.MFinSequence
namespace MCG.Fdns.Cpx.MDrainMany
open Turing MCompos
variable {K Λ σ : Type} [DecidableEq K]
abbrev Alph (_ : K) := Bool
abbrev Tps (K : Type) := K → List Bool
abbrev LocalLbl (_ : K) := Unit
abbrev Lbl (chosen : List K) := MFinSequence.Lbl (LocalLbl (K := K)) chosen
abbrev Data (K : Type) := Tps K × Option Bool
def entry (chosen : List K) (lbls : Lbl chosen → Λ) (exit : Option Λ) : Option Λ :=
  MFinSequence.entry (LocalLbl (K := K)) (fun _ => ()) chosen lbls exit
def localInstr (src₀ : K) (lbls : Unit → Λ) (exit : Option Λ) (_ : Unit) :
    TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool) :=
  MDrain.drain src₀ (lbls ()) exit
def instr (chosen : List K) (lbls : Lbl chosen → Λ) (exit : Option Λ) :
    Lbl chosen → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool) :=
  MFinSequence.instr (LocalLbl (K := K)) (fun _ => ())
    localInstr chosen lbls exit
def res (src₀ : K) (data : Data K) : Data K :=
  (Function.update data.1 src₀ [], none)
def cost (src₀ : K) (data : Data K) : Nat := (data.1 src₀).length + 1
def finalTps : List K → Tps K → Tps K
  | [], base => base
  | src₀ :: chosen, base => finalTps chosen (Function.update base src₀ [])
def finalReg : List K → Option Bool → Option Bool
  | [], reg₀ => reg₀
  | _ :: _, _ => none
omit [DecidableEq K] in
@[simp] theorem finalReg_none (chosen : List K) : finalReg chosen none = none := by
  cases chosen <;> rfl
def steps : List K → Tps K → Nat
  | [], _ => 0
  | src₀ :: chosen, base => (base src₀).length + 1 +
      steps chosen (Function.update base src₀ [])
@[simp] theorem sequence_res (chosen : List K) (base : Tps K) (reg₀ : Option Bool) :
    MFinSequence.resOf res chosen (base, reg₀) =
      (finalTps chosen base, finalReg chosen reg₀) := by
  induction chosen generalizing base reg₀ with
  | nil => rfl
  | cons src₀ chosen ih =>
      change MFinSequence.resOf res chosen (Function.update base src₀ [], none) =
        (finalTps chosen (Function.update base src₀ []), none)
      rw [ih, finalReg_none]
@[simp] theorem sequence_cost (chosen : List K) (base : Tps K) (reg₀ : Option Bool) :
    MFinSequence.steps res cost chosen (base, reg₀) = steps chosen base := by
  induction chosen generalizing base reg₀ with
  | nil => rfl
  | cons src₀ chosen ih =>
      simp only [MFinSequence.steps, res, cost, steps, ih]
theorem finalTps_apply (chosen : List K) (base : Tps K) (k : K) :
    finalTps chosen base k = if k ∈ chosen then [] else base k := by
  induction chosen generalizing base with
  | nil => simp [finalTps]
  | cons src₀ chosen ih =>
      rw [finalTps, ih]
      by_cases h : k = src₀
      · subst k
        simp
      · simp [List.mem_cons, h]
theorem finalTps_mem (chosen : List K) (base : Tps K) (k : K) (h : k ∈ chosen) :
    finalTps chosen base k = [] := by rw [finalTps_apply, ite_eq_left h]
theorem finalTps_not_mem (chosen : List K) (base : Tps K) (k : K) (h : k ∉ chosen) :
    finalTps chosen base k = base k := by rw [finalTps_apply, ite_eq_right h]
def lengthSum (chosen : List K) (base : Tps K) : Nat :=
  (chosen.map (fun k => (base k).length)).sum
omit [DecidableEq K] in
theorem lengthSum_mono (chosen : List K) (first second : Tps K)
    (h : ∀ k, (first k).length ≤ (second k).length) :
    lengthSum chosen first ≤ lengthSum chosen second := by
  induction chosen with
  | nil => exact Nat.le_refl 0
  | cons src₀ chosen ih =>
      simp only [lengthSum, List.map_cons, List.sum_cons] at ih ⊢
      exact Nat.add_le_add (h src₀) ih
theorem cost_le (chosen : List K) (base : Tps K) :
    steps chosen base ≤ lengthSum chosen base + chosen.length := by
  induction chosen generalizing base with
  | nil => simp [steps, lengthSum]
  | cons src₀ chosen ih =>
      have hshort : ∀ k, ((Function.update base src₀ []) k).length ≤ (base k).length := by
        intro k
        by_cases h : k = src₀
        · subst k
          simp
        · simp [Function.update_of_ne h]
      have hsum := lengthSum_mono chosen (Function.update base src₀ []) base hshort
      have htail := ih (Function.update base src₀ [])
      simp only [steps, lengthSum, List.map_cons, List.sum_cons, List.length_cons] at hsum htail ⊢
      omega
theorem trace (chosen : List K) (lbls : Lbl chosen → Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atLbls : ∀ l, prog (lbls l) = instr chosen lbls exit l)
    (base : Tps K) (env : σ) (reg₀ : Option Bool) :
    (advance (TM2.step prog))^[steps chosen base]
      (some ⟨entry chosen lbls exit, (env, reg₀), base⟩) =
    some ⟨exit, (env, finalReg chosen reg₀), finalTps chosen base⟩ := by
  have run := MFinSequence.trace
    (LocalLbl := LocalLbl (K := K)) (main := fun _ => ())
    (localInstr := localInstr (σ := σ)) (res := res) (cost := cost)
    prog (fun _ : Data K => True) (fun data => (env, data.2)) (fun data => data.1)
    chosen (by intros; trivial)
    (by
      intro src₀ _ localLbls localExit atLocal data _
      rcases data with ⟨tps, reg⟩
      simpa only [cost, res, Function.update_eq_self] using
        MDrain.drainTrace src₀ (localLbls ()) localExit prog (atLocal ())
          tps (tps src₀) env reg)
    lbls exit atLbls (base, reg₀) trivial
  simpa only [sequence_cost, sequence_res, entry] using run
end MCG.Fdns.Cpx.MDrainMany
namespace MCG.Fdns.Hastad.SrcRtFinish
open Turing Cpx
variable {K Λ σ : Type} [DecidableEq K]
abbrev Lbl (clearKeys : List K) := MDrainMany.Lbl clearKeys ⊕ Bool
abbrev Tps (K : Type) := K → List Bool
def entry (clearKeys : List K) (lbls : Lbl clearKeys → Λ) : Option Λ :=
  MDrainMany.entry clearKeys (fun l => lbls (.inl l)) (some (lbls (.inr false)))
def stment (clearKeys : List K) (acc₀ out₀ : K) (canonical : σ)
    (lbls : Lbl clearKeys → Λ) (exit : Option Λ) :
    Lbl clearKeys → TM2.Stmt (fun _ : K => Bool) Λ (σ × Option Bool)
  | .inl lbl => MDrainMany.instr clearKeys (fun l => lbls (.inl l))
      (some (lbls (.inr false))) lbl
  | .inr false => Red.MXfer.loopAt acc₀ out₀ id false
      (lbls (.inr false)) (some (lbls (.inr true)))
  | .inr true => .load (fun _ => (canonical, none)) (Red.MXfer.exitAt out₀ exit)
def canonicalTps (out₀ : K) (word : List Bool) : Tps K :=
  Function.update (fun _ => []) out₀ word
def finishCost (clearKeys : List K) (acc₀ : K) (base : Tps K) : Nat :=
  MDrainMany.steps clearKeys base + (base acc₀).length + 2
theorem cleared_frame (clearKeys : List K) (base : Tps K) (tape : K)
    (h : tape ∉ clearKeys) : MDrainMany.finalTps clearKeys base tape = base tape :=
  MDrainMany.finalTps_not_mem clearKeys base tape h
theorem reversed_tps (clearKeys : List K) (acc₀ out₀ : K)
    (dist : acc₀ ≠ out₀)
    (covers : ∀ k, k ≠ acc₀ → k ≠ out₀ → k ∈ clearKeys)
    (base : Tps K) :
    Red.MXfer.tpsAt acc₀ out₀
      (MDrainMany.finalTps clearKeys base) [] (base acc₀).reverse =
      canonicalTps out₀ (base acc₀).reverse := by
  funext k
  by_cases hout : k = out₀
  · subst k
    simp [Red.MXfer.tpsAt, canonicalTps]
  · by_cases hacc : k = acc₀
    · subst k
      simp [Red.MXfer.tpsAt, canonicalTps, dist]
    · have hclear := MDrainMany.finalTps_mem clearKeys base k (covers k hacc hout)
      simp [Red.MXfer.tpsAt, canonicalTps, hout, hacc, hclear]
def finishInTime (clearKeys : List K) (acc₀ out₀ : K)
    (dist : acc₀ ≠ out₀)
    (keepAcc : acc₀ ∉ clearKeys) (keepOut : out₀ ∉ clearKeys)
    (covers : ∀ k, k ≠ acc₀ → k ≠ out₀ → k ∈ clearKeys)
    (canonical : σ) (lbls : Lbl clearKeys → Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (fun _ : K => Bool) Λ (σ × Option Bool))
    (atLbls : ∀ lbl,
      prog (lbls lbl) = stment clearKeys acc₀ out₀ canonical lbls exit lbl)
    (base : Tps K) (outEmpty : base out₀ = []) (env : σ) (reg₀ : Option Bool) :
    StateTransition.EvalsToInTime (TM2.step prog)
      ⟨entry clearKeys lbls, (env, reg₀), base⟩
      (some ⟨exit, (canonical, none), canonicalTps out₀ (base acc₀).reverse⟩)
      (finishCost clearKeys acc₀ base) := by
  let cleared := MDrainMany.finalTps clearKeys base
  let afterReg := MDrainMany.finalReg clearKeys reg₀
  let drain : StateTransition.EvalsToInTime (TM2.step prog)
      ⟨entry clearKeys lbls, (env, reg₀), base⟩
      (some ⟨some (lbls (.inr false)), (env, afterReg), cleared⟩)
      (MDrainMany.steps clearKeys base) := {
    steps := MDrainMany.steps clearKeys base
    evals_in_steps := MDrainMany.trace clearKeys (fun l => lbls (.inl l))
      (some (lbls (.inr false))) prog (fun l => atLbls (.inl l)) base env reg₀
    steps_le_m := Nat.le_refl _ }
  have acc : cleared acc₀ = base acc₀ := cleared_frame _ _ _ keepAcc
  have out : cleared out₀ = [] := (cleared_frame _ _ _ keepOut).trans outEmpty
  let reverse : StateTransition.EvalsToInTime (TM2.step prog)
      ⟨some (lbls (.inr false)), (env, afterReg), cleared⟩
      (some ⟨some (lbls (.inr true)), (env, none),
        canonicalTps out₀ (base acc₀).reverse⟩) ((base acc₀).length + 1) := {
    steps := (base acc₀).length + 1
    evals_in_steps := by
      change (Red.MXfer.nextAt out₀ prog)^[(base acc₀).length + 1]
        (some ⟨some (lbls (.inr false)), (env, afterReg), cleared⟩) = _
      have run := Red.MXfer.xferAt_fromTps (Γ := fun _ : K => Bool)
        acc₀ out₀ dist id false (lbls (.inr false))
        (some (lbls (.inr true))) prog
        (by simpa only [stment] using atLbls (.inr false)) cleared env afterReg
      simpa only [acc, out, List.map_id, List.append_nil,
        cleared, reversed_tps clearKeys acc₀ out₀ dist covers base] using run
    steps_le_m := Nat.le_refl _ }
  let reset : StateTransition.EvalsToInTime (TM2.step prog)
      ⟨some (lbls (.inr true)), (env, none), canonicalTps out₀ (base acc₀).reverse⟩
      (some ⟨exit, (canonical, none), canonicalTps out₀ (base acc₀).reverse⟩) 1 := {
    steps := 1
    evals_in_steps := by
      change some (TM2.stepAux (prog (lbls (.inr true))) _ _) = _
      rw [atLbls]
      cases exit <;> rfl
    steps_le_m := Nat.le_refl _ }
  let first := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ drain reverse
  let run := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ first reset
  have hcost : run.steps = finishCost clearKeys acc₀ base := by
    change 1 + ((base acc₀).length + 1 + MDrainMany.steps clearKeys base) = _
    unfold finishCost
    omega
  exact {
    steps := finishCost clearKeys acc₀ base
    evals_in_steps := by simpa only [hcost] using run.evals_in_steps
    steps_le_m := Nat.le_refl _ }
variable [Fintype K]
open scoped BigOperators
def totalLength (base : Tps K) : Nat := ∑ k, (base k).length
theorem totalLength_erase (base : Tps K) (src₀ : K) :
    totalLength (Function.update base src₀ []) + (base src₀).length = totalLength base := by
  calc
    _ = ∑ k, (((Function.update base src₀ []) k).length +
        if k = src₀ then (base src₀).length else 0) := by
      simp [totalLength, Finset.sum_add_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h : k = src₀
      · subst k
        simp
      · simp [h]
theorem drain_conservation (clearKeys : List K) (base : Tps K) :
    MDrainMany.steps clearKeys base +
      totalLength (MDrainMany.finalTps clearKeys base) =
        totalLength base + clearKeys.length := by
  induction clearKeys generalizing base with
  | nil => simp [MDrainMany.steps, MDrainMany.finalTps]
  | cons src₀ rest ih =>
      have h := ih (Function.update base src₀ [])
      have erase := totalLength_erase base src₀
      simp only [MDrainMany.steps, MDrainMany.finalTps, List.length_cons]
      omega
theorem cleared_totalLength (clearKeys : List K) (acc₀ out₀ : K)
    (keepAcc : acc₀ ∉ clearKeys) (keepOut : out₀ ∉ clearKeys)
    (covers : ∀ k, k ≠ acc₀ → k ≠ out₀ → k ∈ clearKeys)
    (base : Tps K) (outEmpty : base out₀ = []) :
    totalLength (MDrainMany.finalTps clearKeys base) = (base acc₀).length := by
  have point (k : K) : (MDrainMany.finalTps clearKeys base k).length =
      if k = acc₀ then (base acc₀).length else 0 := by
    by_cases ha : k = acc₀
    · subst k
      simp [cleared_frame clearKeys base acc₀ keepAcc]
    · by_cases ho : k = out₀
      · subst k
        simp [ha, cleared_frame clearKeys base out₀ keepOut, outEmpty]
      · rw [MDrainMany.finalTps_mem clearKeys base k (covers k ha ho)]
        simp [ha]
  simp only [totalLength, point]
  simp
theorem finishCost_eq_totalLength (clearKeys : List K) (acc₀ out₀ : K)
    (keepAcc : acc₀ ∉ clearKeys) (keepOut : out₀ ∉ clearKeys)
    (covers : ∀ k, k ≠ acc₀ → k ≠ out₀ → k ∈ clearKeys)
    (base : Tps K) (outEmpty : base out₀ = []) :
    finishCost clearKeys acc₀ base = totalLength base + clearKeys.length + 2 := by
  have h := drain_conservation clearKeys base
  rw [cleared_totalLength clearKeys acc₀ out₀ keepAcc keepOut covers
    base outEmpty] at h
  unfold finishCost
  omega
end MCG.Fdns.Hastad.SrcRtFinish
end OAI
end
section
namespace OAI
namespace MCG.Fdns.Cpx.MUnAffineAt
open Turing
open MCompos
open Red.MSubstitution
variable {K Λ σ : Type} [DecidableEq K]
abbrev Alph (_ : K) := Bool
def finish (restoreLbl : Λ) : TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool) :=
  .load (fun s => (s.1,none)) (.goto (fun _ => restoreLbl))
def scan (src₀ tmp dst₀ : K) (coeff : Nat) (scanLbl restoreLbl : Λ) :
    TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool) :=
  .pop src₀ (fun s head => (s.1,head))
    (.branch (fun s => s.2.getD false)
      (.push tmp (fun _ => true)
        (pushWord dst₀ (List.replicate coeff true) (.goto (fun _ => scanLbl))))
      (.branch (fun s => s.2.isSome)
        (.push src₀ (fun _ => false) (finish restoreLbl))
        (finish restoreLbl)))
def seed (dst₀ : K) (offset : Nat) (scanLbl : Λ) :
    TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool) :=
  pushWord dst₀ (word₀ offset).reverse (.goto (fun _ => scanLbl))
def tps (src₀ tmp dst₀ : K) (base : K → List Bool)
    (inp saved out₀ : List Bool) : K → List Bool :=
  MCopy.forkTps src₀ tmp dst₀ base inp saved out₀
@[simp] theorem tps_src (src₀ tmp dst₀ : K)
    (hs : src₀ ≠ tmp) (hd : src₀ ≠ dst₀)
    (base : K → List Bool) (inp saved out₀ : List Bool) :
    tps src₀ tmp dst₀ base inp saved out₀ src₀ = inp :=
  MCopy.forkTps_src src₀ tmp dst₀ hs hd base inp saved out₀
@[simp] theorem tps_tmp (src₀ tmp dst₀ : K) (hsd : tmp ≠ dst₀)
    (base : K → List Bool) (inp saved out₀ : List Bool) :
    tps src₀ tmp dst₀ base inp saved out₀ tmp = saved :=
  MCopy.forkTps_left src₀ tmp dst₀ hsd base inp saved out₀
@[simp] theorem tps_dst (src₀ tmp dst₀ : K)
    (base : K → List Bool) (inp saved out₀ : List Bool) :
    tps src₀ tmp dst₀ base inp saved out₀ dst₀ = out₀ :=
  MCopy.forkTps_right src₀ tmp dst₀ base inp saved out₀
private theorem update_src_inline_MUnAffineAt (src₀ tmp dst₀ : K)
    (hs : src₀ ≠ tmp) (hd : src₀ ≠ dst₀) (hsd : tmp ≠ dst₀)
    (base : K → List Bool) (inp saved out₀ repl : List Bool) :
    Function.update (tps src₀ tmp dst₀ base inp saved out₀) src₀ repl =
      tps src₀ tmp dst₀ base repl saved out₀ := by
  funext k
  by_cases h₀ : k = src₀
  · subst k; simp [tps, MCopy.forkTps, hs, hd]
  · by_cases h₁ : k = tmp
    · subst k; simp [tps, MCopy.forkTps, h₀, hsd]
    · by_cases h₂ : k = dst₀
      · subst k; simp [tps, MCopy.forkTps, h₀]
      · simp [tps, MCopy.forkTps, h₀, h₁, h₂]
private theorem update_tmp_inline_MUnAffineAt (src₀ tmp dst₀ : K) (hsd : tmp ≠ dst₀)
    (base : K → List Bool) (inp saved out₀ repl : List Bool) :
    Function.update (tps src₀ tmp dst₀ base inp saved out₀) tmp repl =
      tps src₀ tmp dst₀ base inp repl out₀ := by
  funext k
  by_cases h : k = tmp
  · subst k; simp [tps, MCopy.forkTps, hsd]
  · by_cases h' : k = dst₀
    · subst k; simp [tps, MCopy.forkTps, h]
    · simp [tps, MCopy.forkTps, h, h']
private theorem update_dst_inline_MUnAffineAt (src₀ tmp dst₀ : K)
    (base : K → List Bool) (inp saved out₀ repl : List Bool) :
    Function.update (tps src₀ tmp dst₀ base inp saved out₀) dst₀ repl =
      tps src₀ tmp dst₀ base inp saved repl := by
  simp [tps, MCopy.forkTps]
theorem prepend_replicate_word (c b : Nat) (suf : List Bool) :
    List.replicate c true ++ (word₀ b ++ suf) =
      word₀ (c + b) ++ suf := by
  simp only [word₀, List.replicate_add, List.append_assoc]
theorem scan_step_succ (src₀ tmp dst₀ : K)
    (hs : src₀ ≠ tmp) (hd : src₀ ≠ dst₀) (hsd : tmp ≠ dst₀)
    (coeff : Nat) (scanLbl restoreLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atScan : prog scanLbl = scan src₀ tmp dst₀ coeff scanLbl restoreLbl)
    (base : K → List Bool) (a b : Nat) (suf saved out₀ : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    TM2.step prog ⟨some scanLbl, (env,reg₀), tps src₀ tmp dst₀ base
      (word₀ (a + 1) ++ suf) saved (word₀ b ++ out₀)⟩ =
      some ⟨some scanLbl, (env,some true), tps src₀ tmp dst₀ base
        (word₀ a ++ suf) (true :: saved) (word₀ (coeff + b) ++ out₀)⟩ := by
  change some (TM2.stepAux (prog scanLbl) _ _) = _
  rw [atScan]
  rw [show word₀ (a + 1) ++ suf = true :: (word₀ a ++ suf) by
    simp [word₀, List.replicate_succ]]
  simp [scan, TM2.stepAux, tps_src _ _ _ hs hd,
    update_src_inline_MUnAffineAt src₀ tmp dst₀ hs hd hsd, tps_tmp _ _ _ hsd,
    update_tmp_inline_MUnAffineAt _ _ _ hsd, stepAux_pushWord, tps_dst,
    prepend_replicate_word, update_dst_inline_MUnAffineAt]
theorem scan_step_zero (src₀ tmp dst₀ : K)
    (hs : src₀ ≠ tmp) (hd : src₀ ≠ dst₀) (hsd : tmp ≠ dst₀)
    (coeff : Nat) (scanLbl restoreLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atScan : prog scanLbl = scan src₀ tmp dst₀ coeff scanLbl restoreLbl)
    (base : K → List Bool) (b : Nat) (suf saved out₀ : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    TM2.step prog ⟨some scanLbl, (env,reg₀), tps src₀ tmp dst₀ base
      (word₀ 0 ++ suf) saved (word₀ b ++ out₀)⟩ =
      some ⟨some restoreLbl, (env,none), tps src₀ tmp dst₀ base
        (word₀ 0 ++ suf) saved (word₀ b ++ out₀)⟩ := by
  change some (TM2.stepAux (prog scanLbl) _ _) = _
  rw [atScan]
  rw [show word₀ 0 ++ suf = false :: suf from rfl]
  simp [scan, finish, TM2.stepAux, tps_src _ _ _ hs hd,
    update_src_inline_MUnAffineAt src₀ tmp dst₀ hs hd hsd]
theorem scanTrace (src₀ tmp dst₀ : K)
    (hs : src₀ ≠ tmp) (hd : src₀ ≠ dst₀) (hsd : tmp ≠ dst₀)
    (coeff : Nat) (scanLbl restoreLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atScan : prog scanLbl = scan src₀ tmp dst₀ coeff scanLbl restoreLbl)
    (base : K → List Bool) (a b : Nat) (suf saved out₀ : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    (advance (TM2.step prog))^[a + 1]
      (some ⟨some scanLbl, (env,reg₀), tps src₀ tmp dst₀ base
        (word₀ a ++ suf) saved (word₀ b ++ out₀)⟩) =
      some ⟨some restoreLbl, (env,none), tps src₀ tmp dst₀ base
        (word₀ 0 ++ suf) (List.replicate a true ++ saved)
        (word₀ (coeff * a + b) ++ out₀)⟩ := by
  induction a generalizing b saved reg₀ with
  | zero =>
      simpa using scan_step_zero src₀ tmp dst₀ hs hd hsd coeff scanLbl
        restoreLbl prog atScan base b suf saved out₀ env reg₀
  | succ a ih =>
      rw [Function.iterate_succ_apply]
      simp only [advance_some]
      rw [scan_step_succ src₀ tmp dst₀ hs hd hsd coeff scanLbl restoreLbl
        prog atScan]
      rw [ih]
      have hval : coeff * a + (coeff + b) = coeff * (a + 1) + b := by
        rw [Nat.mul_succ]; omega
      rw [hval]
      have hsave : List.replicate a true ++ true :: saved = List.replicate (a + 1) true ++ saved := by
        simp only [List.replicate_add, List.replicate_one, List.append_assoc, List.singleton_append]
      rw [hsave]
theorem restoreTps (src₀ tmp dst₀ : K)
    (hs : src₀ ≠ tmp) (hd : src₀ ≠ dst₀) (hsd : tmp ≠ dst₀)
    (base : K → List Bool) (a value : Nat) (suf out₀ : List Bool) :
    Red.MXfer.tpsAt tmp src₀
      (tps src₀ tmp dst₀ base (word₀ 0 ++ suf)
        (List.replicate a true) (word₀ value ++ out₀))
      [] (word₀ a ++ suf) =
      tps src₀ tmp dst₀ base (word₀ a ++ suf) [] (word₀ value ++ out₀) := by
  funext k
  by_cases h₀ : k = src₀
  · subst k; simp [tps, MCopy.forkTps, Red.MXfer.tpsAt, hs, hd]
  · by_cases h₁ : k = tmp
    · subst k
      simp [tps, MCopy.forkTps, Red.MXfer.tpsAt, Ne.symm hs, hsd]
    · by_cases h₂ : k = dst₀
      · subst k
        simp [tps, MCopy.forkTps, Red.MXfer.tpsAt, Ne.symm hd, Ne.symm hsd]
      · simp [tps, MCopy.forkTps, Red.MXfer.tpsAt, h₀, h₁, h₂]
theorem affineTrace (src₀ tmp dst₀ : K)
    (hs : src₀ ≠ tmp) (hd : src₀ ≠ dst₀) (hsd : tmp ≠ dst₀)
    (coeff : Nat) (scanLbl restoreLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atScan : prog scanLbl = scan src₀ tmp dst₀ coeff scanLbl restoreLbl)
    (atRestore : prog restoreLbl = Red.MXfer.loopAt
      tmp src₀ id false restoreLbl exit)
    (base : K → List Bool) (a b : Nat) (suf out₀ : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    (advance (TM2.step prog))^[2 * (a + 1)]
      (some ⟨some scanLbl, (env,reg₀), tps src₀ tmp dst₀ base
        (word₀ a ++ suf) [] (word₀ b ++ out₀)⟩) =
      some ⟨exit, (env,none), tps src₀ tmp dst₀ base
        (word₀ a ++ suf) [] (word₀ (coeff * a + b) ++ out₀)⟩ := by
  have hscan := scanTrace src₀ tmp dst₀ hs hd hsd coeff scanLbl restoreLbl
    prog atScan base a b suf [] out₀ env reg₀
  simp only [List.append_nil] at hscan
  let mid := tps src₀ tmp dst₀ base (word₀ 0 ++ suf)
    (List.replicate a true) (word₀ (coeff * a + b) ++ out₀)
  have hrestore := Red.MXfer.xferAt_fromTps tmp src₀ (Ne.symm hs)
    id false restoreLbl exit prog atRestore mid env none
  change (advance (TM2.step prog))^[(mid tmp).length + 1]
    (some ⟨some restoreLbl,(env,none),mid⟩) = _ at hrestore
  have hsaved : mid tmp = List.replicate a true := by
    simp [mid, tps, hsd]
  have hsrc₀ : mid src₀ = word₀ 0 ++ suf := by
    simp [mid, tps, hs, hd]
  rw [hsaved, hsrc₀] at hrestore
  simp only [List.length_replicate, List.reverse_replicate, List.map_id] at hrestore
  have hword : List.replicate a true ++ (word₀ 0 ++ suf) = word₀ a ++ suf := by
    simp [word₀, List.append_assoc]
  rw [hword] at hrestore
  simp only [mid, restoreTps src₀ tmp dst₀ hs hd hsd] at hrestore
  rw [show 2 * (a + 1) = (a + 1) + (a + 1) by omega, Function.iterate_add_apply, hscan]
  exact hrestore
theorem seededAffineTrace (src₀ tmp dst₀ : K)
    (hs : src₀ ≠ tmp) (hd : src₀ ≠ dst₀) (hsd : tmp ≠ dst₀)
    (coeff offset : Nat) (seedLbl scanLbl restoreLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atSeed : prog seedLbl = seed dst₀ offset scanLbl)
    (atScan : prog scanLbl = scan src₀ tmp dst₀ coeff scanLbl restoreLbl)
    (atRestore : prog restoreLbl = Red.MXfer.loopAt
      tmp src₀ id false restoreLbl exit)
    (base : K → List Bool) (a : Nat) (suf : List Bool)
    (srcWord : base src₀ = word₀ a ++ suf) (tmpEmpty : base tmp = [])
    (env : σ) (reg₀ : Option Bool) :
    (advance (TM2.step prog))^[2 * (a + 1) + 1]
      (some ⟨some seedLbl, (env,reg₀), base⟩) =
      some ⟨exit, (env,none),
        Function.update base dst₀ (word₀ (coeff * a + offset) ++ base dst₀)⟩ := by
  have hseed : TM2.step prog ⟨some seedLbl,(env,reg₀),base⟩ =
      some ⟨some scanLbl,(env,reg₀),
        Function.update base dst₀ (word₀ offset ++ base dst₀)⟩ := by
    change some (TM2.stepAux (prog seedLbl) _ _) = _
    rw [atSeed, seed, stepAux_pushWord]
    simp only [List.reverse_reverse, TM2.stepAux]
  have hrun := affineTrace src₀ tmp dst₀ hs hd hsd coeff scanLbl restoreLbl
    exit prog atScan atRestore base a offset suf (base dst₀) env reg₀
  have hframe (word : List Bool) :
      tps src₀ tmp dst₀ base (word₀ a ++ suf) [] word =
        Function.update base dst₀ word := by
    rw [← srcWord, ← tmpEmpty]
    simp only [tps, MCopy.forkTps, Function.update_eq_self]
  rw [hframe, hframe] at hrun
  rw [Function.iterate_succ_apply]
  simp only [advance_some]
  rw [hseed]
  exact hrun
end MCG.Fdns.Cpx.MUnAffineAt
namespace MCG.Explicit.MUniformProg
open Turing MCG.Red
open MCG.Fdns.Cpx MCG.Fdns.Hastad
end MCG.Explicit.MUniformProg
namespace MCG.Explicit.MUniformHdrs
open Turing
open MCG.Fdns MCG.Fdns.Cpx
open MCG.Fdns.Hastad
open MUniformProg
end MCG.Explicit.MUniformHdrs
end OAI
end
section
namespace OAI
namespace MCG.Intg.GapSemantics
open MCG.Fdns.Target
theorem nSat_eq_sum {n q : Nat} (lbling : Fin n → Fin q)
    (csts : List (Constraint n q)) :
    nSat lbling csts =
      (csts.map (fun c => if c.satisfied lbling then (1 : Nat) else 0)).sum := by
  induction csts with
  | nil => rfl
  | cons c cs ih => simp [nSat, ih]
theorem nSat_ofFn {m n q : Nat} (lbling : Fin n → Fin q)
    (csts : Fin m → Constraint n q) :
    nSat lbling (List.ofFn csts) =
      ∑ i, if (csts i).satisfied lbling then (1 : Nat) else 0 := by
  rw [nSat_eq_sum, List.map_ofFn, List.sum_ofFn]
  rfl
end MCG.Intg.GapSemantics
namespace MCG.Intg.InstEquivalences
open MCG.Fdns.Target
open GapSemantics
end MCG.Intg.InstEquivalences
end OAI
end
section
namespace OAI
namespace MCG.Intg.RealTarget
open MCG.Fdns
open Target
end MCG.Intg.RealTarget
namespace MCG.Intg.InstValue
open MCG.Fdns
open Target
def maxSatisfied {q : Nat} (g : Inst q) : Nat :=
  Finset.univ.sup (fun lbling : Fin g.vertices → Fin q =>
    nSat lbling g.csts)
noncomputable def value {q : Nat} (g : Inst q) : ℝ :=
  (maxSatisfied g : ℝ) / g.csts.length
theorem nSat_le_maxSatisfied {q : Nat} (g : Inst q)
    (lbling : Fin g.vertices → Fin q) :
    nSat lbling g.csts ≤ maxSatisfied g := by
  unfold maxSatisfied
  exact Finset.le_sup
    (f := fun lbling : Fin g.vertices → Fin q => nSat lbling g.csts)
    (Finset.mem_univ lbling)
theorem maxSatisfied_attained {q : Nat} (g : Inst q) (hq : 0 < q) :
    ∃ lbling : Fin g.vertices → Fin q,
      nSat lbling g.csts = maxSatisfied g := by
  have inhabited : (Finset.univ : Finset (Fin g.vertices → Fin q)).Nonempty :=
    ⟨fun _ => ⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨lbling, _, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ inhabited
    (fun lbling : Fin g.vertices → Fin q => nSat lbling g.csts)
  exact ⟨lbling, hmax.symm⟩
theorem value_attained {q : Nat} (g : Inst q) (hq : 0 < q) :
    ∃ lbling : Fin g.vertices → Fin q,
      (nSat lbling g.csts : ℝ) / g.csts.length = value g := by
  obtain ⟨lbling, hlbling⟩ := maxSatisfied_attained g hq
  exact ⟨lbling, by rw [hlbling]; rfl⟩
theorem lbling_rate_le_value {q : Nat} (g : Inst q)
    (lbling : Fin g.vertices → Fin q) :
    (nSat lbling g.csts : ℝ) / g.csts.length ≤ value g := by
  apply div_le_div_of_nonneg_right
  · exact_mod_cast nSat_le_maxSatisfied g lbling
  · exact Nat.cast_nonneg _
theorem exists_rate_ge_iff {q : Nat} (g : Inst q) (hq : 0 < q) (a : ℝ) :
    (∃ lbling : Fin g.vertices → Fin q,
      a ≤ (nSat lbling g.csts : ℝ) / g.csts.length) ↔
      a ≤ value g := by
  constructor
  · rintro ⟨lbling, hlbling⟩
    exact hlbling.trans (lbling_rate_le_value g lbling)
  · intro hvalue
    obtain ⟨lbling, hlbling⟩ := value_attained g hq
    exact ⟨lbling, hlbling.symm ▸ hvalue⟩
theorem forall_rate_le_iff {q : Nat} (g : Inst q) (hq : 0 < q) (b : ℝ) :
    (∀ lbling : Fin g.vertices → Fin q,
      (nSat lbling g.csts : ℝ) / g.csts.length ≤ b) ↔
      value g ≤ b := by
  constructor
  · intro hall
    obtain ⟨lbling, hlbling⟩ := value_attained g hq
    exact hlbling ▸ hall lbling
  · intro hvalue lbling
    exact (lbling_rate_le_value g lbling).trans hvalue
end MCG.Intg.InstValue
end OAI
end
section
namespace OAI
namespace MCG.Fdns.Hastad.SrcRtSpace
open Turing Cpx
open scoped BigOperators
local instance (tm : FinTM2) : Fintype tm.K := tm.kFin
def cfgLength (tm : FinTM2) (cfg : tm.Cfg) : Nat :=
  ∑ k : tm.K, (cfg.stk k).length
theorem init_cfgLength (tm : FinTM2) (inp : List (tm.Γ tm.k₀)) :
    cfgLength tm (initList tm inp) = inp.length := by
  have point (k : tm.K) : ((initList tm inp).stk k).length =
      if k = tm.k₀ then inp.length else 0 := by
    by_cases h : k = tm.k₀
    · subst k
      simp [initList]
    · simp [initList, h]
  simp [cfgLength, point]
theorem step_cfgLength (tm : FinTM2) (a b : tm.Cfg)
    (trans₀ : tm.step a = some b) :
    cfgLength tm b ≤ cfgLength tm a +
      Fintype.card tm.K * Rt.progPushBound tm := by
  calc
    _ ≤ ∑ k : tm.K, ((a.stk k).length + Rt.progPushBound tm) :=
      Finset.sum_le_sum (fun k _ => Rt.stepStackLength tm k a b trans₀)
    _ = _ := by simp [cfgLength, Finset.sum_add_distrib]
theorem execution_cfgLength (tm : FinTM2) {start finish : tm.Cfg}
    {budget : Nat}
    (run : StateTransition.EvalsToInTime tm.step start (some finish) budget) :
    cfgLength tm finish ≤ cfgLength tm start +
      budget * (Fintype.card tm.K * Rt.progPushBound tm) :=
  Rt.executionSizeBound tm.step (cfgLength tm)
    (Fintype.card tm.K * Rt.progPushBound tm) (step_cfgLength tm) run
theorem prefix_cfgLength (tm : FinTM2) (inp : List (tm.Γ tm.k₀))
    {finish : tm.Cfg} {budget : Nat}
    (run : StateTransition.EvalsToInTime tm.step (initList tm inp) (some finish) budget) :
    cfgLength tm finish ≤ inp.length +
      budget * (Fintype.card tm.K * Rt.progPushBound tm) := by
  simpa only [init_cfgLength] using execution_cfgLength tm run
noncomputable def spacePolynomial (tm : FinTM2) (time : Polynomial Nat) : Polynomial Nat :=
  Polynomial.X + time * Polynomial.C (Fintype.card tm.K * Rt.progPushBound tm)
theorem spacePolynomial_eval (tm : FinTM2) (time : Polynomial Nat) (N : Nat) :
    (spacePolynomial tm time).eval N = N +
      time.eval N * (Fintype.card tm.K * Rt.progPushBound tm) := by
  simp [spacePolynomial]
theorem totalLength_eq_cfgLength (tm : FinTM2) (finish : tm.Cfg)
    (base : tm.K → List Bool)
    (sameLengths : ∀ k, (base k).length = (finish.stk k).length) :
    SrcRtFinish.totalLength base = cfgLength tm finish := by
  exact Finset.sum_congr rfl (fun k _ => sameLengths k)
theorem finishCost_le_of_prefix (tm : FinTM2) (inp : List (tm.Γ tm.k₀))
    {finish : tm.Cfg} {budget : Nat}
    (run : StateTransition.EvalsToInTime tm.step (initList tm inp) (some finish) budget)
    (clearKeys : List tm.K) (acc₀ out₀ : tm.K)
    (keepAcc : acc₀ ∉ clearKeys) (keepOut : out₀ ∉ clearKeys)
    (covers : ∀ k, k ≠ acc₀ → k ≠ out₀ → k ∈ clearKeys)
    (base : tm.K → List Bool) (outEmpty : base out₀ = [])
    (sameLengths : ∀ k, (base k).length = (finish.stk k).length) :
    SrcRtFinish.finishCost clearKeys acc₀ base ≤ inp.length +
      budget * (Fintype.card tm.K * Rt.progPushBound tm) + clearKeys.length + 2 := by
  rw [SrcRtFinish.finishCost_eq_totalLength clearKeys acc₀ out₀
    keepAcc keepOut covers base outEmpty,
    totalLength_eq_cfgLength tm finish base sameLengths]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (prefix_cfgLength tm inp run) clearKeys.length) 2
noncomputable def completedTime (tm : FinTM2) (clearKeyCount : Nat)
    (time : Polynomial Nat) : Polynomial Nat :=
  time + spacePolynomial tm time + Polynomial.C (clearKeyCount + 2)
theorem completedTime_eval (tm : FinTM2) (clearKeyCount : Nat)
    (time : Polynomial Nat) (N : Nat) :
    (completedTime tm clearKeyCount time).eval N = time.eval N +
      (N + time.eval N * (Fintype.card tm.K * Rt.progPushBound tm)) +
      (clearKeyCount + 2) := by
  simp [completedTime, spacePolynomial_eval]
end MCG.Fdns.Hastad.SrcRtSpace
namespace MCG.Fdns.Cpx.MRepeat
open Turing
variable (M : FinTM2) (inp : M.Γ M.k₀ ≃ Bool) (out₀ : M.Γ M.k₁ ≃ Bool)
end MCG.Fdns.Cpx.MRepeat
namespace MCG.Fdns.Cpx.MFinAlph
open Turing
end MCG.Fdns.Cpx.MFinAlph
namespace MCG.Explicit.MUniformRun
open Turing MCG.Red
open MCG.Fdns Target
open MCG.Fdns.Cpx MCG.Fdns.Hastad
open MUniformProg
end MCG.Explicit.MUniformRun
end OAI
end
section
namespace OAI
namespace MCG.Explicit.MSubdDynRows
open Turing
open MCG.Fdns MCG.Fdns.Target
open MCG.Fdns.Cpx
open MCG.Red
end MCG.Explicit.MSubdDynRows
namespace MCG.Fdns.Cpx.MUnCounter
open Turing
variable {K Λ σ : Type} [DecidableEq K]
abbrev Alph (_ : K) := Bool
def guard (counter : K) (bodyLbl exitLbl : Λ) :
    TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool) :=
  .peek counter (fun st₀ head => (st₀.1, head))
    (.branch (fun st₀ => st₀.2.getD false)
      (.pop counter (fun st₀ _ => (st₀.1, none)) (.goto fun _ => bodyLbl))
      (.load (fun st₀ => (st₀.1, none)) (.goto fun _ => exitLbl)))
def counterTps (counter : K) (base : K → List Bool) (n : Nat)
    (suf : List Bool) : K → List Bool :=
  Function.update base counter (word₀ n ++ suf)
theorem counterTps_other (counter other : K) (hne : other ≠ counter)
    (base : K → List Bool) (n : Nat) (suf : List Bool) :
    counterTps counter base n suf other = base other := by
  simp [counterTps, hne]
theorem stepAux_succ (counter : K) (bodyLbl exitLbl : Λ)
    (base : K → List Bool) (n : Nat) (suf : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    TM2.stepAux (guard counter bodyLbl exitLbl) (env, reg₀)
      (counterTps counter base (n + 1) suf) =
      ⟨some bodyLbl, (env, none), counterTps counter base n suf⟩ := by
  simp [guard, TM2.stepAux, counterTps, word₀, List.replicate_succ]
theorem stepAux_zero (counter : K) (bodyLbl exitLbl : Λ)
    (base : K → List Bool) (suf : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    TM2.stepAux (guard counter bodyLbl exitLbl) (env, reg₀)
      (counterTps counter base 0 suf) =
      ⟨some exitLbl, (env, none), counterTps counter base 0 suf⟩ := by
  simp [guard, TM2.stepAux, counterTps, word₀]
theorem guardStep_succ (counter : K) (guardLbl bodyLbl exitLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atGuard : prog guardLbl = guard counter bodyLbl exitLbl)
    (base : K → List Bool) (n : Nat) (suf : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    TM2.step prog
      ⟨some guardLbl, (env, reg₀), counterTps counter base (n + 1) suf⟩ =
      some ⟨some bodyLbl, (env, none), counterTps counter base n suf⟩ := by
  change some (TM2.stepAux (prog guardLbl) (env, reg₀)
    (counterTps counter base (n + 1) suf)) = _
  rw [atGuard, stepAux_succ]
theorem guardStep_zero (counter : K) (guardLbl bodyLbl exitLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atGuard : prog guardLbl = guard counter bodyLbl exitLbl)
    (base : K → List Bool) (suf : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    TM2.step prog
      ⟨some guardLbl, (env, reg₀), counterTps counter base 0 suf⟩ =
      some ⟨some exitLbl, (env, none), counterTps counter base 0 suf⟩ := by
  change some (TM2.stepAux (prog guardLbl) (env, reg₀)
    (counterTps counter base 0 suf)) = _
  rw [atGuard, stepAux_zero]
theorem guardTrace_zero (counter : K) (guardLbl bodyLbl exitLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atGuard : prog guardLbl = guard counter bodyLbl exitLbl)
    (base : K → List Bool) (suf : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    (MCompos.advance (TM2.step prog))^[1]
      (some ⟨some guardLbl, (env, reg₀), counterTps counter base 0 suf⟩) =
      some ⟨some exitLbl, (env, none), counterTps counter base 0 suf⟩ := by
  simpa only [Function.iterate_one, MCompos.advance_some] using
    guardStep_zero counter guardLbl bodyLbl exitLbl prog atGuard
      base suf env reg₀
end MCG.Fdns.Cpx.MUnCounter
namespace MCG.Explicit.MSubdProg
open Turing
open MCG.Fdns MCG.Fdns.Cpx
open MCG.Fdns.Hastad
open MCG.Red
end MCG.Explicit.MSubdProg
namespace MCG.Explicit.MSubdHdrs
open Turing
open MCG.Fdns MCG.Fdns.Cpx
open MCG.Fdns.Hastad
open MSubdProg
end MCG.Explicit.MSubdHdrs
namespace MCG.Explicit.MSubdInit
open Turing
open MCG.Fdns.Cpx
open MCG.Red
open MSubdProg
end MCG.Explicit.MSubdInit
end OAI
end
section
namespace OAI
namespace MCG.Explicit
structure BipartiteGame (L R E A : Type*) where
  left : E → L
  right : E → R
  perm : E → Equiv.Perm A
  simple : Function.Injective (fun e => (left e, right e))
namespace OccurrenceGame
end OccurrenceGame
namespace BipartiteGame
def Satisfied {L R E A : Type*} (G : BipartiteGame L R E A)
    (leftLbling : L → A) (rightLbling : R → A) (e : E) : Prop :=
  rightLbling (G.right e) = G.perm e (leftLbling (G.left e))
instance satisfiedDecidable {L R E A : Type*} [DecidableEq A]
    (G : BipartiteGame L R E A) (a : L → A) (b : R → A) (e : E) :
    Decidable (G.Satisfied a b e) := inferInstanceAs (Decidable (_ = _))
end BipartiteGame
end MCG.Explicit
end OAI
end
section
namespace OAI
namespace MCG.Explicit
open scoped BigOperators
namespace OccurrenceGame
variable {V E A : Type*} [Fintype E] [DecidableEq A]
variable [Fintype V] [Fintype A]
end OccurrenceGame
namespace BipartiteGame
variable {L R E A : Type*} [Fintype E] [DecidableEq A]
def satisfiedCount (g : BipartiteGame L R E A) (a : L → A) (b : R → A) : Nat :=
  ∑ e, if g.perm e (a (g.left e)) = b (g.right e) then 1 else 0
theorem satisfiedCount_eq_sum_satisfied (g : BipartiteGame L R E A)
    (a : L → A) (b : R → A) :
    satisfiedCount g a b = ∑ e, if g.Satisfied a b e then 1 else 0 := by
  classical
  unfold satisfiedCount
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : g.Satisfied a b e
  · have h' : g.perm e (a (g.left e)) = b (g.right e) := Eq.symm h
    rw [ite_eq_left h', ite_eq_left h]
  · have h' : ¬ g.perm e (a (g.left e)) = b (g.right e) :=
      fun he => h he.symm
    rw [ite_eq_right h', ite_eq_right h]
variable [Fintype L] [Fintype R] [Fintype A]
noncomputable def maxSatisfied (g : BipartiteGame L R E A) : Nat := by
  classical
  exact Finset.univ.sup (fun ab : (L → A) × (R → A) => satisfiedCount g ab.1 ab.2)
noncomputable def value (g : BipartiteGame L R E A) : ℝ :=
  (maxSatisfied g : ℝ) / Fintype.card E
theorem satisfiedCount_le_maxSatisfied (g : BipartiteGame L R E A)
    (a : L → A) (b : R → A) : satisfiedCount g a b ≤ maxSatisfied g := by
  classical
  exact Finset.le_sup (f := fun ab : (L → A) × (R → A) => satisfiedCount g ab.1 ab.2)
    (Finset.mem_univ (a, b))
theorem maxSatisfied_attained [Nonempty A] (g : BipartiteGame L R E A) :
    ∃ a b, satisfiedCount g a b = maxSatisfied g := by
  classical
  obtain ⟨⟨a, b⟩, _, hab⟩ := Finset.exists_mem_eq_sup Finset.univ
    Finset.univ_nonempty
    (fun ab : (L → A) × (R → A) => satisfiedCount g ab.1 ab.2)
  exact ⟨a, b, hab.symm⟩
end BipartiteGame
namespace Subd
variable {V E A : Type*}
variable [DecidableEq A]
variable [Fintype E]
variable [Fintype V] [Fintype A] [Nonempty A]
end Subd
end MCG.Explicit
end OAI
end
section
namespace OAI
namespace MCG.BinParsing
end MCG.BinParsing
namespace MCG.BinOccurrenceRename
end MCG.BinOccurrenceRename
namespace MCG.BinLanguage
open MCG.Fdns
end MCG.BinLanguage
namespace MCG.Explicit.MOutContract
open MCG.Fdns
open Target
open scoped BigOperators
namespace SimpleBipartite
variable {q : Nat} {game : Inst q} (pres₀ : SimpleBipartite game)
def toBipartiteGame : BipartiteGame
    {v : Fin game.vertices // pres₀.side v = false}
    {v : Fin game.vertices // pres₀.side v = true}
    (Fin game.csts.length) (Fin q) where
  left i := ⟨game.csts[i].src₀, pres₀.srcSide i⟩
  right i := ⟨game.csts[i].target, pres₀.targetSide i⟩
  perm i := permEquiv game.csts[i].perm
  simple := by
    intro i j same
    apply pres₀.endpoints_injective
    apply Prod.ext
    · exact congrArg Subtype.val (congrArg Prod.fst same)
    · exact congrArg Subtype.val (congrArg Prod.snd same)
def mergeLblings
    (left : {v : Fin game.vertices // pres₀.side v = false} → Fin q)
    (right : {v : Fin game.vertices // pres₀.side v = true} → Fin q) :
    Fin game.vertices → Fin q := fun v =>
  if h : pres₀.side v = false then left ⟨v, h⟩
  else right ⟨v, by cases hs : pres₀.side v <;> simp_all⟩
@[simp] theorem mergeLblings_left
    (left : {v : Fin game.vertices // pres₀.side v = false} → Fin q)
    (right : {v : Fin game.vertices // pres₀.side v = true} → Fin q)
    (v : {v : Fin game.vertices // pres₀.side v = false}) :
    pres₀.mergeLblings left right v.val = left v := by
  simp [mergeLblings, v.property]
@[simp] theorem mergeLblings_right
    (left : {v : Fin game.vertices // pres₀.side v = false} → Fin q)
    (right : {v : Fin game.vertices // pres₀.side v = true} → Fin q)
    (v : {v : Fin game.vertices // pres₀.side v = true}) :
    pres₀.mergeLblings left right v.val = right v := by
  simp [mergeLblings, v.property]
theorem toBipartiteGame_count (lbling : Fin game.vertices → Fin q) :
    pres₀.toBipartiteGame.satisfiedCount
      (fun v => lbling v.val) (fun v => lbling v.val) =
      nSat lbling game.csts := by
  have count := Intg.GapSemantics.nSat_ofFn lbling
    (fun i : Fin game.csts.length => game.csts[i])
  simp only [Fin.getElem_fin, List.ofFn_getElem] at count
  rw [count]
  unfold BipartiteGame.satisfiedCount
  apply Finset.sum_congr rfl
  intro e _
  simp [toBipartiteGame, permEquiv, Constraint.satisfied]
  rfl
theorem toBipartiteGame_count_merge
    (left : {v : Fin game.vertices // pres₀.side v = false} → Fin q)
    (right : {v : Fin game.vertices // pres₀.side v = true} → Fin q) :
    pres₀.toBipartiteGame.satisfiedCount left right =
      nSat (pres₀.mergeLblings left right) game.csts := by
  simpa only [mergeLblings_left, mergeLblings_right] using
    pres₀.toBipartiteGame_count (pres₀.mergeLblings left right)
theorem toBipartiteGame_maxSatisfied :
    pres₀.toBipartiteGame.maxSatisfied =
      Intg.InstValue.maxSatisfied game := by
  classical
  apply Nat.le_antisymm
  · unfold BipartiteGame.maxSatisfied
    apply Finset.sup_le
    intro lbling _
    rw [pres₀.toBipartiteGame_count_merge lbling.1 lbling.2]
    exact Intg.InstValue.nSat_le_maxSatisfied _ _
  · unfold Intg.InstValue.maxSatisfied
    apply Finset.sup_le
    intro lbling _
    rw [← pres₀.toBipartiteGame_count lbling]
    exact BipartiteGame.satisfiedCount_le_maxSatisfied _ _ _
theorem toBipartiteGame_value :
    pres₀.toBipartiteGame.value = Intg.InstValue.value game := by
  unfold BipartiteGame.value Intg.InstValue.value
  rw [pres₀.toBipartiteGame_maxSatisfied]
  simp
end SimpleBipartite
namespace BinGapRed
end BinGapRed
end MCG.Explicit.MOutContract
end OAI
end
section
namespace OAI
namespace MCG.Explicit.ProdTarget
open MCG.Fdns
open Target
open MOutContract
open scoped BigOperators
variable {L R E : Type*} {q N M : ℕ}
def fullTable (p : Equiv.Perm (Fin q)) : PermTable q where
  images := Vector.ofFn p
  inverseImages := Vector.ofFn p.symm
  leftInverse a := by simp
  rightInverse a := by simp
section Value
variable [Fintype L] [Fintype R] [Fintype E]
end Value
theorem address_eq_ofDigits {n t : ℕ} (f : Fin t → Fin n) :
    (finFunctionFinEquiv f : ℕ) = Nat.ofDigits n (List.ofFn (fun i => (f i : ℕ))) := by
  have hmap :
      (List.ofFn (fun i => (f i : ℕ))).mapIdx (fun i a => a * n ^ i) =
        List.ofFn (fun i : Fin t => (f i : ℕ) * n ^ (i : ℕ)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [finFunctionFinEquiv_apply, Nat.ofDigits_eq_sum_mapIdx, hmap, List.sum_ofFn]
theorem address_eq_horner {n t : ℕ} (f : Fin t → Fin n) :
    (finFunctionFinEquiv f : ℕ) =
      (List.ofFn (fun i => (f i : ℕ))).reverse.foldl
        (fun acc digit => n * acc + digit) 0 := by
  rw [address_eq_ofDigits, Nat.ofDigits_eq_foldr, List.foldl_reverse]
  simp only [Nat.cast_id, Nat.add_comm]
end MCG.Explicit.ProdTarget
namespace MCG.Explicit.SubdTarget
open MCG.Fdns Target
open MOutContract
open scoped BigOperators
end MCG.Explicit.SubdTarget
end OAI
end
section
namespace OAI
noncomputable section
namespace MCG.Fdns.Games
open scoped BigOperators
structure FinDist (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  normalized : ∑ x, weight x = 1
namespace FinDist
variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
def exp (μ : FinDist Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x, μ.weight x * f x
def prob (μ : FinDist Ω) (event : Ω → Bool) : ℝ :=
  ∑ x, if event x then μ.weight x else 0
theorem prob_nonneg (μ : FinDist Ω) (event : Ω → Bool) :
    0 ≤ μ.prob event := by
  apply Finset.sum_nonneg
  intro x _
  split
  · exact μ.nonneg x
  · exact le_rfl
theorem prob_le_one (μ : FinDist Ω) (event : Ω → Bool) :
    μ.prob event ≤ 1 := by
  rw [← μ.normalized]
  apply Finset.sum_le_sum
  intro x _
  split
  · exact le_rfl
  · exact μ.nonneg x
theorem prob_mono (μ : FinDist Ω) {event event' : Ω → Bool}
    (h : ∀ x, event x = true → event' x = true) :
    μ.prob event ≤ μ.prob event' := by
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : event x = true
  · simp [hx, h x hx]
  · simp [hx]
    split
    · exact μ.nonneg x
    · exact le_rfl
def pushforward (μ : FinDist Ω) (f : Ω → Γ) : FinDist Γ := by
  classical
  exact
    { weight := fun y => ∑ x, if f x = y then μ.weight x else 0
      nonneg := fun y => Finset.sum_nonneg fun x _ => by
        split
        · exact μ.nonneg x
        · exact le_rfl
      normalized := by
        rw [Finset.sum_comm]
        simpa using μ.normalized }
theorem prob_pushforward (μ : FinDist Ω) (f : Ω → Γ)
    (event : Γ → Bool) :
    (μ.pushforward f).prob event = μ.prob (fun x => event (f x)) := by
  classical
  simp only [prob, pushforward]
  calc
    _ = ∑ y, ∑ x, if f x = y then (if event y then μ.weight x else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : event y = true <;> simp [hy]
    _ = _ := by rw [Finset.sum_comm]; simp
def transport (μ : FinDist Ω) (equiv : Ω ≃ Γ) : FinDist Γ where
  weight y := μ.weight (equiv.symm y)
  nonneg y := μ.nonneg (equiv.symm y)
  normalized := by rw [equiv.symm.sum_comp, μ.normalized]
theorem prob_transport (μ : FinDist Ω) (equiv : Ω ≃ Γ)
    (event : Γ → Bool) :
    (μ.transport equiv).prob event = μ.prob (fun x => event (equiv x)) := by
  unfold prob transport
  exact Fintype.sum_equiv equiv.symm _ _ (fun _ => by simp)
def iid (μ : FinDist Ω) (n : Nat) : FinDist (Fin n → Ω) where
  weight x := ∏ i, μ.weight (x i)
  nonneg x := Finset.prod_nonneg fun i _ => μ.nonneg (x i)
  normalized := by rw [← Fintype.sum_pow, μ.normalized, one_pow]
theorem prob_iid_all (μ : FinDist Ω) (event : Ω → Bool) (n : Nat) :
    (μ.iid n).prob (fun x => decide (∀ i, event (x i) = true)) =
      μ.prob event ^ n := by
  classical
  unfold prob iid
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro x _
  simp only [decide_eq_true_eq]
  by_cases h : ∀ i, event (x i) = true
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]
end FinDist
abbrev Strat (Q₁ Q₂ A₁ A₂ : Type*) := (Q₁ → A₁) × (Q₂ → A₂)
structure Game (Q₁ Q₂ A₁ A₂ : Type*) [Fintype Q₁] [Fintype Q₂]
    [Fintype A₁] [Fintype A₂] where
  qrys : FinDist (Q₁ × Q₂)
  accepts : Q₁ → Q₂ → A₁ → A₂ → Bool
namespace Game
section
variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
def wins (G : Game Q₁ Q₂ A₁ A₂) (strat : Strat Q₁ Q₂ A₁ A₂)
    (qrys : Q₁ × Q₂) : Bool :=
  G.accepts qrys.1 qrys.2 (strat.1 qrys.1) (strat.2 qrys.2)
def success (G : Game Q₁ Q₂ A₁ A₂) (strat : Strat Q₁ Q₂ A₁ A₂) : ℝ :=
  G.qrys.prob (G.wins strat)
theorem success_nonneg (G : Game Q₁ Q₂ A₁ A₂)
    (strat : Strat Q₁ Q₂ A₁ A₂) : 0 ≤ G.success strat :=
  G.qrys.prob_nonneg _
theorem success_le_one (G : Game Q₁ Q₂ A₁ A₂)
    (strat : Strat Q₁ Q₂ A₁ A₂) : G.success strat ≤ 1 :=
  G.qrys.prob_le_one _
def tupleQryEquiv (n : Nat) :
    (Fin n → Q₁ × Q₂) ≃ (Fin n → Q₁) × (Fin n → Q₂) where
  toFun qrys := (fun i => (qrys i).1, fun i => (qrys i).2)
  invFun qrys := fun i => (qrys.1 i, qrys.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
def rep (G : Game Q₁ Q₂ A₁ A₂) (n : Nat) :
    Game (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂) := by
  classical
  exact
    { qrys := (G.qrys.iid n).transport (tupleQryEquiv n)
      accepts := fun x y a b => decide (∀ i, G.accepts (x i) (y i) (a i) (b i) = true) }
def repeatStrat (strat : Strat Q₁ Q₂ A₁ A₂) (n : Nat) :
    Strat (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂) :=
  (fun x i => strat.1 (x i), fun y i => strat.2 (y i))
theorem success_repeatStrat (G : Game Q₁ Q₂ A₁ A₂)
    (strat : Strat Q₁ Q₂ A₁ A₂) (n : Nat) :
    (G.rep n).success (repeatStrat strat n) = G.success strat ^ n := by
  unfold success
  change ((G.qrys.iid n).transport (tupleQryEquiv n)).prob _ = _
  rw [FinDist.prob_transport]
  exact G.qrys.prob_iid_all (G.wins strat) n
@[simp] theorem rep_accepts_iff (G : Game Q₁ Q₂ A₁ A₂) (n : Nat)
    (x : Fin n → Q₁) (y : Fin n → Q₂) (a : Fin n → A₁) (b : Fin n → A₂) :
    (G.rep n).accepts x y a b = true ↔
      ∀ i, G.accepts (x i) (y i) (a i) (b i) = true := by
  classical
  simp [rep]
end
variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Nonempty A₁] [Nonempty A₂]
def value (G : Game Q₁ Q₂ A₁ A₂) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty G.success
theorem success_le_value (G : Game Q₁ Q₂ A₁ A₂)
    (strat : Strat Q₁ Q₂ A₁ A₂) : G.success strat ≤ G.value := by
  classical
  exact Finset.le_sup' G.success (Finset.mem_univ strat)
theorem value_le_iff (G : Game Q₁ Q₂ A₁ A₂) (bound : ℝ) :
    G.value ≤ bound ↔ ∀ strat : Strat Q₁ Q₂ A₁ A₂, G.success strat ≤ bound := by
  classical
  simp [value, Finset.sup'_le_iff]
theorem exists_optimal_strat (G : Game Q₁ Q₂ A₁ A₂) :
    ∃ strat : Strat Q₁ Q₂ A₁ A₂, G.success strat = G.value := by
  classical
  obtain ⟨strat, _, h⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Strat Q₁ Q₂ A₁ A₂))) Finset.univ_nonempty G.success
  exact ⟨strat, h.symm⟩
theorem value_le_one (G : Game Q₁ Q₂ A₁ A₂) : G.value ≤ 1 :=
  (G.value_le_iff 1).2 G.success_le_one
end Game
namespace FinDist
variable {Ω Γ Q A : Type*} [Fintype Ω] [Fintype Γ] [Fintype Q] [Fintype A]
theorem eq_of_weight_eq {μ ν : FinDist Ω}
    (h : ∀ x, μ.weight x = ν.weight x) : μ = ν := by
  cases μ with
  | mk w hw hs =>
    cases ν with
    | mk w' hw' hs' =>
      have he : w = w' := funext h
      cases he
      rfl
def table [DecidableEq Q] (responses : Q → FinDist A) :
    FinDist (Q → A) := by
  classical
  exact
    { weight := fun answers => ∏ q, (responses q).weight (answers q)
      nonneg := fun answers => Finset.prod_nonneg fun q _ =>
        (responses q).nonneg (answers q)
      normalized := by
        rw [← Fintype.prod_sum]
        simp only [FinDist.normalized, Finset.prod_const_one] }
theorem exp_table_eval [DecidableEq Q] (responses : Q → FinDist A)
    (q₀ : Q) (h : A → ℝ) :
    (table responses).exp (fun answers => h (answers q₀)) =
      (responses q₀).exp h := by
  classical
  change (∑ answers : Q → A,
    (∏ q, (responses q).weight (answers q)) * h (answers q₀)) =
      ∑ a, (responses q₀).weight a * h a
  calc
    _ = ∑ answers : Q → A,
        ∏ q, (responses q).weight (answers q) *
          (if q = q₀ then h (answers q) else 1) := by
      apply Finset.sum_congr rfl
      intro answers _
      rw [Finset.prod_mul_distrib]
      simp
    _ = ∏ q, ∑ a, (responses q).weight a * (if q = q₀ then h a else 1) :=
      (Fintype.prod_sum (fun q a =>
        (responses q).weight a * (if q = q₀ then h a else 1))).symm
    _ = ∏ q : Q, if q = q₀ then (∑ a, (responses q₀).weight a * h a) else 1 := by
      apply Finset.prod_congr rfl
      intro q _
      by_cases hq : q = q₀
      · subst q
        simp
      · simp [hq, (responses q).normalized]
    _ = _ := by simp
def product (μ : FinDist Ω) (ν : FinDist Γ) :
    FinDist (Ω × Γ) where
  weight x := μ.weight x.1 * ν.weight x.2
  nonneg x := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  normalized := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.normalized, mul_one]
    exact μ.normalized
theorem exp_Prod (μ : FinDist Ω) (ν : FinDist Γ)
    (f : Ω × Γ → ℝ) :
    (μ.product ν).exp f =
      μ.exp (fun x => ν.exp (fun y => f (x,y))) := by
  simp only [exp, product, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
theorem exp_comm (μ : FinDist Ω) (ν : FinDist Γ)
    (f : Ω → Γ → ℝ) :
    μ.exp (fun x => ν.exp (f x)) =
      ν.exp (fun y => μ.exp (fun x => f x y)) := by
  unfold exp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  exact mul_left_comm _ _ _
theorem exp_congr (μ : FinDist Ω) {f g : Ω → ℝ}
    (h : ∀ x, f x = g x) : μ.exp f = μ.exp g := by
  unfold exp
  apply Finset.sum_congr rfl
  intro x _
  rw [h x]
end FinDist
namespace Game
variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [DecidableEq Q₁] [DecidableEq Q₂]
variable [Nonempty A₁] [Nonempty A₂]
end Game
end MCG.Fdns.Games
namespace MCG.Fdns.Games.FinDist
open scoped BigOperators
theorem iid_pushforward {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ : FinDist Ω) (f : Ω → Γ) (n : Nat) :
    (μ.pushforward f).iid n =
      (μ.iid n).pushforward (fun answers i => f (answers i)) := by
  classical
  apply eq_of_weight_eq
  intro y
  simp only [iid, pushforward]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : (fun i => f (x i)) = y
  · have hp : ∀ i, f (x i) = y i := congrFun h
    simp [hp]
  · rw [ite_eq_right h]
    have hn : ¬ ∀ i, f (x i) = y i := fun hp => h (funext hp)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]
def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FinDist Ω where
  weight _ := 1 / (Fintype.card Ω : ℝ)
  nonneg _ := div_nonneg zero_le_one (Nat.cast_nonneg _)
  normalized := by
    have hn : (Fintype.card Ω : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ hn
theorem iid_uniform {Ω : Type*} [Fintype Ω] [Nonempty Ω] (n : Nat) :
    (uniform Ω).iid n = uniform (Fin n → Ω) := by
  classical
  apply eq_of_weight_eq
  intro x
  simp [iid, uniform, Nat.cast_pow, one_div]
end MCG.Fdns.Games.FinDist
end
end OAI
end
section
namespace OAI
namespace MCG.Rep
open MCG.Fdns.Games
open scoped BigOperators
noncomputable section
variable {Q₁ Q₂ A₁ A₂ R₁ R₂ B₁ B₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Fintype R₁] [Fintype R₂] [Fintype B₁] [Fintype B₂]
def IsProj (G : Game Q₁ Q₂ A₁ A₂) : Prop :=
  ∀ x y a b b', G.accepts x y a b = true →
    G.accepts x y a b' = true → b = b'
end
end MCG.Rep
end OAI
end
section
namespace OAI
namespace MCG.Explicit
open MCG.Fdns.Games
open scoped BigOperators
namespace BipartiteGame
variable {L R E A : Type*}
def product (G : BipartiteGame L R E A) (t : ℕ) :
    BipartiteGame (Fin t → L) (Fin t → R) (Fin t → E) (Fin t → A) where
  left e i := G.left (e i)
  right e i := G.right (e i)
  perm e :=
    { toFun := fun a i => G.perm (e i) (a i)
      invFun := fun a i => (G.perm (e i)).symm (a i)
      left_inv := fun a => by funext i; exact (G.perm (e i)).left_inv (a i)
      right_inv := fun a => by funext i; exact (G.perm (e i)).right_inv (a i) }
  simple := by
    intro e f h
    funext i
    apply G.simple
    exact Prod.ext (congrFun (congrArg Prod.fst h) i)
      (congrFun (congrArg Prod.snd h) i)
noncomputable section
variable [Fintype L] [Fintype R] [Fintype E] [Fintype A] [Nonempty E]
def toGame (G : BipartiteGame L R E A) : Game L R A A := by
  classical
  exact
    { qrys := (FinDist.uniform E).pushforward
        (fun e => (G.left e, G.right e))
      accepts := fun x y a b => decide
        (∃ e, G.left e = x ∧ G.right e = y ∧ b = G.perm e a) }
@[simp] theorem toGame_accepts_on_edge (G : BipartiteGame L R E A)
    (e : E) (a b : A) :
    G.toGame.accepts (G.left e) (G.right e) a b = true ↔
      b = G.perm e a := by
  classical
  simp only [toGame, decide_eq_true_eq]
  constructor
  · rintro ⟨f, hleft, hright, h⟩
    have hf : f = e := G.simple (Prod.ext hleft hright)
    simpa [hf] using h
  · intro h
    exact ⟨e, rfl, rfl, h⟩
theorem toGame_isProj (G : BipartiteGame L R E A) :
    MCG.Rep.IsProj G.toGame := by
  classical
  intro x y a b b' hb hb'
  simp only [toGame, decide_eq_true_eq] at hb hb'
  obtain ⟨e, heL, heR, he⟩ := hb
  obtain ⟨f, hfL, hfR, hf⟩ := hb'
  have hef : e = f := G.simple (Prod.ext (heL.trans hfL.symm) (heR.trans hfR.symm))
  subst f
  exact he.trans hf.symm
def occurrenceSuccess (G : BipartiteGame L R E A)
    (strat : Strat L R A A) : ℝ := by
  classical
  exact (FinDist.uniform E).prob
    (fun e => decide (G.Satisfied strat.1 strat.2 e))
theorem toGame_success (G : BipartiteGame L R E A)
    (strat : Strat L R A A) :
    G.toGame.success strat = G.occurrenceSuccess strat := by
  classical
  unfold Game.success occurrenceSuccess
  change ((FinDist.uniform E).pushforward _).prob _ = _
  rw [FinDist.prob_pushforward]
  congr 1
  funext e
  apply Bool.eq_iff_iff.mpr
  change G.toGame.accepts (G.left e) (G.right e)
      (strat.1 (G.left e)) (strat.2 (G.right e)) = true ↔
    decide (G.Satisfied strat.1 strat.2 e) = true
  constructor
  · intro h
    exact decide_eq_true ((G.toGame_accepts_on_edge e _ _).mp h)
  · intro h
    exact (G.toGame_accepts_on_edge e _ _).mpr (of_decide_eq_true h)
theorem toGame_success_eq_satisfiedCount [DecidableEq A]
    (G : BipartiteGame L R E A) (strat : Strat L R A A) :
    G.toGame.success strat =
      (G.satisfiedCount strat.1 strat.2 : ℝ) / Fintype.card E := by
  classical
  rw [toGame_success, satisfiedCount_eq_sum_satisfied]
  unfold occurrenceSuccess FinDist.prob FinDist.uniform
  simp only [decide_eq_true_eq, Nat.cast_sum]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : G.Satisfied strat.1 strat.2 e <;> simp [h]
theorem Prod_success_eq_rep (G : BipartiteGame L R E A) (t : ℕ)
    (strat : Strat (Fin t → L) (Fin t → R) (Fin t → A) (Fin t → A)) :
    (G.product t).toGame.success strat = (G.toGame.rep t).success strat := by
  classical
  let : DecidableEq (Fin t → A) := fun a b => Classical.propDecidable (a = b)
  rw [toGame_success]
  unfold occurrenceSuccess Game.success
  change (FinDist.uniform (Fin t → E)).prob _ =
    ((G.toGame.qrys.iid t).transport (Game.tupleQryEquiv t)).prob _
  rw [FinDist.prob_transport]
  change _ = (((FinDist.uniform E).pushforward
    (fun e => (G.left e, G.right e))).iid t).prob _
  rw [FinDist.iid_pushforward, FinDist.prob_pushforward,
    FinDist.iid_uniform]
  congr 1
  funext edges
  apply Bool.eq_iff_iff.mpr
  change _ ↔
    (G.toGame.rep t).accepts (fun i => G.left (edges i))
      (fun i => G.right (edges i))
      (strat.1 (fun i => G.left (edges i)))
      (strat.2 (fun i => G.right (edges i))) = true
  rw [decide_eq_true_eq, Game.rep_accepts_iff]
  constructor
  · intro h i
    apply (G.toGame_accepts_on_edge (edges i) _ _).mpr
    exact congrFun h i
  · intro h
    funext i
    exact (G.toGame_accepts_on_edge (edges i) _ _).mp (h i)
theorem Prod_coordinate_success (G : BipartiteGame L R E A) (t : ℕ)
    (strat : Strat L R A A) :
    (G.product t).toGame.success (Game.repeatStrat strat t) =
      G.toGame.success strat ^ t := by
  rw [Prod_success_eq_rep, Game.success_repeatStrat]
theorem one_sub_mul_one_sub_le_pow {p : ℝ} (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) (t : ℕ) :
    1 - (t : ℝ) * (1 - p) ≤ p ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hmul := mul_le_mul_of_nonneg_right ih hp0
      have hnonneg : 0 ≤ (t : ℝ) * (1 - p) ^ 2 := by positivity
      rw [pow_succ]
      push_cast
      nlinarith
theorem Prod_coordinate_completeness (G : BipartiteGame L R E A) (t : ℕ)
    (strat : Strat L R A A) {error : ℝ}
    (hcomplete : 1 - error ≤ G.toGame.success strat) :
    1 - (t : ℝ) * error ≤
      (G.product t).toGame.success (Game.repeatStrat strat t) := by
  rw [Prod_coordinate_success]
  have hbound := one_sub_mul_one_sub_le_pow
    (G.toGame.success_nonneg strat) (G.toGame.success_le_one strat) t
  have hmul := mul_le_mul_of_nonneg_left hcomplete (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
  linarith
variable [Nonempty A]
theorem toGame_value [DecidableEq A] (G : BipartiteGame L R E A) :
    G.toGame.value = G.value := by
  apply le_antisymm
  · apply (G.toGame.value_le_iff _).2
    intro strat
    rw [toGame_success_eq_satisfiedCount, value]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (G.satisfiedCount_le_maxSatisfied strat.1 strat.2))
      (Nat.cast_nonneg _)
  · obtain ⟨a, b, hab⟩ := G.maxSatisfied_attained
    have hs := G.toGame.success_le_value (a, b)
    rw [toGame_success_eq_satisfiedCount, hab] at hs
    exact hs
theorem Prod_value_eq_rep (G : BipartiteGame L R E A) (t : ℕ) :
    (G.product t).toGame.value = (G.toGame.rep t).value := by
  apply le_antisymm
  · apply ((G.product t).toGame.value_le_iff _).2
    intro strat
    rw [Prod_success_eq_rep]
    exact (G.toGame.rep t).success_le_value strat
  · apply ((G.toGame.rep t).value_le_iff _).2
    intro strat
    rw [← Prod_success_eq_rep]
    exact (G.product t).toGame.success_le_value strat
theorem Prod_completeness (G : BipartiteGame L R E A) (t : ℕ) {error : ℝ}
    (hcomplete : 1 - error ≤ G.toGame.value) :
    1 - (t : ℝ) * error ≤ (G.product t).toGame.value := by
  obtain ⟨strat, hstrat⟩ := G.toGame.exists_optimal_strat
  have hs := G.Prod_coordinate_completeness t strat (hstrat.symm ▸ hcomplete)
  exact hs.trans ((G.product t).toGame.success_le_value _)
end
def relbl {B : Type*} (G : BipartiteGame L R E A) (e : A ≃ B) :
    BipartiteGame L R E B where
  left := G.left
  right := G.right
  perm f := e.symm.trans ((G.perm f).trans e)
  simple := G.simple
noncomputable section
variable {B : Type*} [Fintype L] [Fintype R] [Fintype E]
  [Fintype A] [Fintype B] [Nonempty E]
theorem relbl_success (G : BipartiteGame L R E A) (e : A ≃ B)
    (strat : Strat L R B B) :
    (G.relbl e).toGame.success strat =
      G.toGame.success (fun x => e.symm (strat.1 x), fun y => e.symm (strat.2 y)) := by
  classical
  rw [toGame_success, toGame_success]
  unfold occurrenceSuccess
  congr 1
  funext f
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have h' := of_decide_eq_true h
    apply decide_eq_true
    apply e.injective
    simpa only [Satisfied, relbl, Equiv.trans_apply, Equiv.apply_symm_apply] using h'
  · intro h
    have h' := of_decide_eq_true h
    apply decide_eq_true
    simpa only [Satisfied, relbl, Equiv.trans_apply, Equiv.apply_symm_apply] using congrArg e h'
theorem relbl_success_forward (G : BipartiteGame L R E A) (e : A ≃ B)
    (strat : Strat L R A A) :
    (G.relbl e).toGame.success
      (fun x => e (strat.1 x), fun y => e (strat.2 y)) =
      G.toGame.success strat := by
  rw [relbl_success]
  congr 1
  apply Prod.ext <;> funext x <;> simp
theorem relbl_value [Nonempty A] [Nonempty B]
    (G : BipartiteGame L R E A) (e : A ≃ B) :
    (G.relbl e).toGame.value = G.toGame.value := by
  apply le_antisymm
  · apply ((G.relbl e).toGame.value_le_iff _).2
    intro strat
    rw [relbl_success]
    exact G.toGame.success_le_value _
  · apply (G.toGame.value_le_iff _).2
    intro strat
    rw [← G.relbl_success_forward e strat]
    exact (G.relbl e).toGame.success_le_value _
end
noncomputable section
variable [Fintype L] [Fintype R] [Fintype E] [Nonempty E]
end
end BipartiteGame
end MCG.Explicit
namespace MCG.Explicit.ProdPaddedOut
open MCG.Fdns
open Target
open MOutContract
open ProdTarget
open scoped BigOperators
namespace Embedded
variable {L R E : Type*} {q N M : ℕ}
def row (G : BipartiteGame L R E (Fin q)) (vertices : (L ⊕ R) ↪ Fin N)
    (edges : Fin M ≃ E) (i : Fin M) : Constraint N q where
  src₀ := vertices (Sum.inl (G.left (edges i)))
  target := vertices (Sum.inr (G.right (edges i)))
  perm := fullTable (G.perm (edges i))
def render (G : BipartiteGame L R E (Fin q)) (vertices : (L ⊕ R) ↪ Fin N)
    (edges : Fin M ≃ E) (hM : 0 < M) : Inst q where
  vertices := N
  csts := List.ofFn (row G vertices edges)
  nonempty := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_ofFn, List.length_nil] at hlen
    omega
@[simp] theorem render_length (G : BipartiteGame L R E (Fin q))
    (vertices : (L ⊕ R) ↪ Fin N) (edges : Fin M ≃ E) (hM : 0 < M) :
    (render G vertices edges hM).csts.length = M := by simp [render]
theorem render_get (G : BipartiteGame L R E (Fin q))
    (vertices : (L ⊕ R) ↪ Fin N) (edges : Fin M ≃ E) (hM : 0 < M)
    (i : Fin (render G vertices edges hM).csts.length) :
    (render G vertices edges hM).csts[i] =
      row G vertices edges ⟨i.val, by simpa using i.isLt⟩ := by
  change (List.ofFn (row G vertices edges))[i.val]'(by simpa using i.isLt) = _
  exact List.getElem_ofFn (by simpa using i.isLt)
def simpleBipartite (G : BipartiteGame L R E (Fin q))
    (vertices : (L ⊕ R) ↪ Fin N) (edges : Fin M ≃ E) (hM : 0 < M)
    (side : Fin N → Bool)
    (leftSide : ∀ x, side (vertices (Sum.inl x)) = false)
    (rightSide : ∀ y, side (vertices (Sum.inr y)) = true) :
    SimpleBipartite (render G vertices edges hM) where
  side := side
  srcSide i := by simp only [render_get, row, leftSide]
  targetSide i := by simp only [render_get, row, rightSide]
  endpoints_injective := by
    intro i j hij
    have hi : i.val < M := by simpa using i.isLt
    have hj : j.val < M := by simpa using j.isLt
    have hrows :
        ((row G vertices edges ⟨i.val, hi⟩).src₀,
          (row G vertices edges ⟨i.val, hi⟩).target) =
        ((row G vertices edges ⟨j.val, hj⟩).src₀,
          (row G vertices edges ⟨j.val, hj⟩).target) := by
      simpa only [render_get] using! hij
    have he : edges ⟨i.val, hi⟩ = edges ⟨j.val, hj⟩ := by
      apply G.simple
      apply Prod.ext
      · exact Sum.inl.inj (vertices.injective (congrArg Prod.fst hrows))
      · exact Sum.inr.inj (vertices.injective (congrArg Prod.snd hrows))
    exact Fin.ext (congrArg (fun k : Fin M => k.val) (edges.injective he))
variable [Fintype L] [Fintype R] [Fintype E]
omit [Fintype L] [Fintype R] in
theorem count (G : BipartiteGame L R E (Fin q))
    (vertices : (L ⊕ R) ↪ Fin N) (edges : Fin M ≃ E) (hM : 0 < M)
    (lbling : Fin N → Fin q) :
    nSat lbling (render G vertices edges hM).csts =
      G.satisfiedCount (fun x => lbling (vertices (Sum.inl x)))
        (fun y => lbling (vertices (Sum.inr y))) := by
  classical
  change nSat lbling (List.ofFn (row G vertices edges)) = _
  rw [Intg.GapSemantics.nSat_ofFn]
  unfold BipartiteGame.satisfiedCount
  apply Fintype.sum_equiv edges
  intro i
  simp [row, Constraint.satisfied, fullTable]
noncomputable def extendLblings [Nonempty (Fin q)]
    (vertices : (L ⊕ R) ↪ Fin N) (left : L → Fin q) (right : R → Fin q) :
    Fin N → Fin q :=
  Function.extend vertices (Sum.elim left right) (fun _ => Classical.choice inferInstance)
omit [Fintype L] [Fintype R] in
@[simp] theorem extendLblings_left [Nonempty (Fin q)]
    (vertices : (L ⊕ R) ↪ Fin N) (left : L → Fin q) (right : R → Fin q) (x : L) :
    extendLblings vertices left right (vertices (Sum.inl x)) = left x := by
  exact vertices.injective.extend_apply _ _ _
omit [Fintype L] [Fintype R] in
@[simp] theorem extendLblings_right [Nonempty (Fin q)]
    (vertices : (L ⊕ R) ↪ Fin N) (left : L → Fin q) (right : R → Fin q) (y : R) :
    extendLblings vertices left right (vertices (Sum.inr y)) = right y := by
  exact vertices.injective.extend_apply _ _ _
theorem maxSatisfied [Nonempty (Fin q)] (G : BipartiteGame L R E (Fin q))
    (vertices : (L ⊕ R) ↪ Fin N) (edges : Fin M ≃ E) (hM : 0 < M) :
    Intg.InstValue.maxSatisfied (render G vertices edges hM) = G.maxSatisfied := by
  classical
  apply Nat.le_antisymm
  · unfold Intg.InstValue.maxSatisfied
    apply Finset.sup_le
    intro lbling _
    erw [count]
    exact G.satisfiedCount_le_maxSatisfied _ _
  · obtain ⟨left, right, hmax⟩ := G.maxSatisfied_attained
    have hcount := count G vertices edges hM (extendLblings vertices left right)
    simp only [extendLblings_left, extendLblings_right, hmax] at hcount
    rw [← hcount]
    exact Intg.InstValue.nSat_le_maxSatisfied
      (render G vertices edges hM) (extendLblings vertices left right)
theorem value [Nonempty (Fin q)] (G : BipartiteGame L R E (Fin q))
    (vertices : (L ⊕ R) ↪ Fin N) (edges : Fin M ≃ E) (hM : 0 < M) :
    Intg.InstValue.value (render G vertices edges hM) = G.value := by
  unfold Intg.InstValue.value BipartiteGame.value
  rw [maxSatisfied, render_length]
  have hc : M = Fintype.card E := by simpa using Fintype.card_congr edges
  rw [hc]
end Embedded
variable {q : ℕ} (H : Inst q) (pres₀ : SimpleBipartite H)
local instance : Nonempty (Fin H.csts.length) := ⟨⟨0, H.cstCount_positive⟩⟩
abbrev Left := {v : Fin H.vertices // pres₀.side v = false}
abbrev Right := {v : Fin H.vertices // pres₀.side v = true}
def graph (t : ℕ) : BipartiteGame
    (Fin t → Left H pres₀) (Fin t → Right H pres₀)
    (Fin t → Fin H.csts.length) (Fin (q ^ t)) :=
  (pres₀.toBipartiteGame.product t).relbl finFunctionFinEquiv
def vertices (t : ℕ) (ht : 0 < t) :
    ((Fin t → Left H pres₀) ⊕ (Fin t → Right H pres₀)) ↪
      Fin (H.vertices ^ t) where
  toFun := Sum.elim
    (fun x => finFunctionFinEquiv (fun i => (x i).val))
    (fun y => finFunctionFinEquiv (fun i => (y i).val))
  inj' := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        apply congrArg Sum.inl
        funext i
        exact Subtype.ext (congrFun (finFunctionFinEquiv.injective h) i)
      | inr y =>
        have hfirst := congrFun (finFunctionFinEquiv.injective h) ⟨0, ht⟩
        have hs := congrArg pres₀.side hfirst
        rw [(x ⟨0, ht⟩).property, (y ⟨0, ht⟩).property] at hs
        cases hs
    | inr x =>
      cases y with
      | inl y =>
        have hfirst := congrFun (finFunctionFinEquiv.injective h) ⟨0, ht⟩
        have hs := congrArg pres₀.side hfirst
        rw [(x ⟨0, ht⟩).property, (y ⟨0, ht⟩).property] at hs
        cases hs
      | inr y =>
        apply congrArg Sum.inr
        funext i
        exact Subtype.ext (congrFun (finFunctionFinEquiv.injective h) i)
def side (t : ℕ) (ht : 0 < t) (v : Fin (H.vertices ^ t)) : Bool :=
  pres₀.side (finFunctionFinEquiv.symm v ⟨0, ht⟩)
theorem side_left (t : ℕ) (ht : 0 < t) (x : Fin t → Left H pres₀) :
    side H pres₀ t ht (vertices H pres₀ t ht (Sum.inl x)) = false := by
  simp only [side, vertices]
  change pres₀.side
    (finFunctionFinEquiv.symm (finFunctionFinEquiv (fun i => (x i).val)) ⟨0, ht⟩) = false
  rw [Equiv.symm_apply_apply]
  exact (x ⟨0, ht⟩).property
theorem side_right (t : ℕ) (ht : 0 < t) (y : Fin t → Right H pres₀) :
    side H pres₀ t ht (vertices H pres₀ t ht (Sum.inr y)) = true := by
  simp only [side, vertices]
  change pres₀.side
    (finFunctionFinEquiv.symm (finFunctionFinEquiv (fun i => (y i).val)) ⟨0, ht⟩) = true
  rw [Equiv.symm_apply_apply]
  exact (y ⟨0, ht⟩).property
def outRow (t : ℕ) (ht : 0 < t) (i : Fin (H.csts.length ^ t)) :
    Constraint (H.vertices ^ t) (q ^ t) :=
  Embedded.row (graph H pres₀ t) (vertices H pres₀ t ht)
    finFunctionFinEquiv.symm i
def out₀ (t : ℕ) (ht : 0 < t) : Inst (q ^ t) :=
  Embedded.render (graph H pres₀ t) (vertices H pres₀ t ht)
    finFunctionFinEquiv.symm (pow_pos H.cstCount_positive t)
@[simp] theorem out_vertices (t : ℕ) (ht : 0 < t) :
    (out₀ H pres₀ t ht).vertices = H.vertices ^ t := rfl
@[simp] theorem out_csts (t : ℕ) (ht : 0 < t) :
    (out₀ H pres₀ t ht).csts = List.ofFn (outRow H pres₀ t ht) := rfl
def simpleBipartite (t : ℕ) (ht : 0 < t) : SimpleBipartite (out₀ H pres₀ t ht) :=
  Embedded.simpleBipartite _ _ _ _ (side H pres₀ t ht)
    (side_left H pres₀ t ht) (side_right H pres₀ t ht)
theorem outRow_images (t : ℕ) (ht : 0 < t)
    (i : Fin (H.csts.length ^ t)) (a : Fin (q ^ t)) :
    (outRow H pres₀ t ht i).perm.images[a] =
      finFunctionFinEquiv (fun j =>
        H.csts[finFunctionFinEquiv.symm i j].perm.images[
          finFunctionFinEquiv.symm a j]) := by
  simp [outRow, Embedded.row, graph, BipartiteGame.relbl, BipartiteGame.product,
    SimpleBipartite.toBipartiteGame, permEquiv, fullTable]
theorem out_gameWords (t : ℕ) (ht : 0 < t) :
    Cpx.gameWords (out₀ H pres₀ t ht) =
      [H.vertices ^ t, q ^ t, H.csts.length ^ t] ++
        (List.ofFn (outRow H pres₀ t ht)).flatMap Cpx.cstWords := by
  simp only [Cpx.gameWords, out_vertices, out_csts, List.length_ofFn]
noncomputable section
theorem out_value_eq_rep [Nonempty (Fin q)] (t : ℕ) (ht : 0 < t) :
    Intg.InstValue.value (out₀ H pres₀ t ht) =
      (pres₀.toBipartiteGame.toGame.rep t).value := by
  classical
  let : Nonempty (Fin H.csts.length) := ⟨⟨0, H.cstCount_positive⟩⟩
  let : Nonempty (Fin (q ^ t)) :=
    ⟨finFunctionFinEquiv (fun _ : Fin t => Classical.choice inferInstance)⟩
  rw [out₀, Embedded.value, ← BipartiteGame.toGame_value, graph,
    BipartiteGame.relbl_value, BipartiteGame.Prod_value_eq_rep]
theorem out_completeness [Nonempty (Fin q)] (t : ℕ) (ht : 0 < t) {error : ℝ}
    (hcomplete : 1 - error ≤ Intg.InstValue.value H) :
    1 - (t : ℝ) * error ≤ Intg.InstValue.value (out₀ H pres₀ t ht) := by
  classical
  let : Nonempty (Fin H.csts.length) := ⟨⟨0, H.cstCount_positive⟩⟩
  rw [out_value_eq_rep, ← BipartiteGame.Prod_value_eq_rep]
  exact pres₀.toBipartiteGame.Prod_completeness t
    (by simpa only [BipartiteGame.toGame_value, pres₀.toBipartiteGame_value] using hcomplete)
end
end MCG.Explicit.ProdPaddedOut
end OAI
end
section
namespace OAI
namespace MCG.Fdns.Cpx.MLook
open Turing
variable {K Λ σ : Type} [DecidableEq K]
abbrev Alph (_ : K) := Bool
def discard (src₀ : K) (loopLbl returnLbl : Λ) :
    TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool) :=
  .pop src₀ (fun st₀ head => (st₀.1, head))
    (.branch (fun st₀ => st₀.2.getD false)
      (.goto fun _ => loopLbl)
      (.load (fun st₀ => (st₀.1, none)) (.goto fun _ => returnLbl)))
def select (src₀ dst₀ : K) (copyLbl rejected : Λ) :
    TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool) :=
  .peek src₀ (fun st₀ head => (st₀.1, head))
    (.branch (fun st₀ => st₀.2.isSome)
      (Hastad.SrcM.fldStart dst₀ copyLbl)
      (.load (fun st₀ => (st₀.1, none)) (.goto fun _ => rejected)))
inductive Lbl
  | guard | skip | select | copy | accepted | rejected
  deriving DecidableEq
protected abbrev Lbl.enumList : List Lbl := [.guard, .skip, .select, .copy, .accepted,
  .rejected]
protected theorem Lbl.enumList_nodup : Lbl.enumList.Nodup := by decide
instance : Fintype Lbl where
  elems := ⟨Lbl.enumList, Lbl.enumList_nodup⟩
  complete x := by cases x <;> decide
def prog (index src₀ dst₀ : K) :
    Lbl → TM2.Stmt (Alph (K := K)) Lbl (σ × Option Bool)
  | .guard => MUnCounter.guard index .skip .select
  | .skip => discard src₀ .skip .guard
  | .select => select src₀ dst₀ .copy .rejected
  | .copy => Hastad.SrcM.fldLoop src₀ dst₀ .copy (some .accepted)
  | .accepted => .halt
  | .rejected => .halt
def tps (index src₀ dst₀ : K) (base : K → List Bool)
    (counter inp out₀ : List Bool) : K → List Bool :=
  Function.update (Function.update (Function.update base index counter) src₀ inp)
    dst₀ out₀
@[simp] theorem tps_index (index src₀ dst₀ : K)
    (his : index ≠ src₀) (hid : index ≠ dst₀)
    (base : K → List Bool) (counter inp out₀ : List Bool) :
    tps index src₀ dst₀ base counter inp out₀ index = counter := by
  simp [tps, his, hid]
@[simp] theorem tps_src (index src₀ dst₀ : K)
    (hsd : src₀ ≠ dst₀) (base : K → List Bool)
    (counter inp out₀ : List Bool) :
    tps index src₀ dst₀ base counter inp out₀ src₀ = inp := by
  simp [tps, hsd]
@[simp] theorem tps_dst (index src₀ dst₀ : K)
    (base : K → List Bool) (counter inp out₀ : List Bool) :
    tps index src₀ dst₀ base counter inp out₀ dst₀ = out₀ := by
  simp [tps]
theorem tps_other (index src₀ dst₀ p : K)
    (hi : p ≠ index) (hs : p ≠ src₀) (hd : p ≠ dst₀)
    (base : K → List Bool) (counter inp out₀ : List Bool) :
    tps index src₀ dst₀ base counter inp out₀ p = base p := by
  simp [tps, hi, hs, hd]
theorem update_index (index src₀ dst₀ : K)
    (his : index ≠ src₀) (hid : index ≠ dst₀)
    (base : K → List Bool) (counter inp out₀ repl : List Bool) :
    Function.update (tps index src₀ dst₀ base counter inp out₀) index repl =
      tps index src₀ dst₀ base repl inp out₀ := by
  funext p
  by_cases hi : p = index
  · subst p; simp [tps, his, hid]
  · by_cases hs : p = src₀
    · subst p; by_cases hs : src₀ = dst₀ <;> simp [tps, hi, hs, Ne.symm hid]
    · by_cases hd : p = dst₀
      · subst p; simp [tps, hi]
      · simp [tps, hi, hs, hd]
theorem update_src (index src₀ dst₀ : K) (hsd : src₀ ≠ dst₀)
    (base : K → List Bool) (counter inp out₀ repl : List Bool) :
    Function.update (tps index src₀ dst₀ base counter inp out₀) src₀ repl =
      tps index src₀ dst₀ base counter repl out₀ := by
  funext p
  by_cases hs : p = src₀
  · subst p; simp [tps, hsd]
  · by_cases hd : p = dst₀
    · subst p; simp [tps, hs]
    · simp [tps, hs, hd]
theorem update_dst (index src₀ dst₀ : K)
    (base : K → List Bool) (counter inp out₀ repl : List Bool) :
    Function.update (tps index src₀ dst₀ base counter inp out₀)
      dst₀ repl = tps index src₀ dst₀ base counter inp repl := by
  simp [tps]
end MCG.Fdns.Cpx.MLook
namespace MCG.Fdns.Cpx.MLookSpec
theorem encoded_selected_split (values : List Nat) (i value : Nat)
    (h : values[i]? = some value) :
    words₀ values = words₀ (values.take i) ++ word₀ value ++
      words₀ (values.drop (i + 1)) := by
  rcases List.getElem?_eq_some_iff.mp h with ⟨hi, hv⟩
  have hs : values = values.take i ++ value :: values.drop (i + 1) := by
    calc
      values = values.take i ++ values.drop i := (List.take_append_drop i values).symm
      _ = _ := by rw [List.drop_eq_getElem_cons hi, hv]
  simpa only [words_append, words₀, List.append_assoc] using
    congrArg words₀ hs
def scannedBits (values : List Nat) (i : Nat) : Nat :=
  (words₀ (values.take (i + 1))).length
theorem encoded_prefix_length_le (values : List Nat) (i : Nat) :
    (words₀ (values.take i)).length ≤ (words₀ values).length := by
  have hs : words₀ (values.take i) ++ words₀ (values.drop i) =
      words₀ values := by
    rw [← words_append, List.take_append_drop]
  have hl := congrArg List.length hs
  simp only [List.length_append] at hl
  omega
theorem scannedBits_le (values : List Nat) (i : Nat) :
    scannedBits values i ≤ (words₀ values).length :=
  encoded_prefix_length_le values (i + 1)
theorem scannedBits_of_some (values : List Nat) (i value : Nat)
    (h : values[i]? = some value) :
    scannedBits values i = (words₀ (values.take i)).length + value + 1 := by
  rcases List.getElem?_eq_some_iff.mp h with ⟨hi, hv⟩
  simp [scannedBits, List.take_succ_eq_append_getElem hi, hv, words₀,
    Nat.add_assoc]
theorem selected_scan_length_le (values : List Nat) (i value : Nat)
    (h : values[i]? = some value) :
    (words₀ (values.take i)).length + value + 1 ≤
      (words₀ values).length := by
  rw [← scannedBits_of_some values i value h]
  exact scannedBits_le values i
theorem out_length_le (values : List Nat) (i value : Nat)
    (h : values[i]? = some value) :
    (word₀ value).length ≤ (words₀ values).length := by
  have hs := selected_scan_length_le values i value h
  rw [word_length]
  omega
theorem index_length_le (values : List Nat) (i value : Nat)
    (h : values[i]? = some value) :
    (word₀ i).length ≤ (words₀ values).length := by
  rcases List.getElem?_eq_some_iff.mp h with ⟨hi, _⟩
  have hp : i ≤ (words₀ (values.take i)).length := by
    simp only [words_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
    omega
  have hs := selected_scan_length_le values i value h
  rw [word_length]
  omega
def steps : List Nat → Nat → Nat
  | [], i => 2 * i + 2
  | n :: _, 0 => n + 3
  | n :: ns, i + 1 => n + 2 + steps ns i
theorem cost_le_encoded_length_strong (values : List Nat) (i : Nat) :
    steps values i ≤ (words₀ values).length + 2 * i + 2 := by
  induction values generalizing i with
  | nil => simp [steps, words₀]
  | cons n ns ih =>
    cases i with
    | zero =>
      simp only [steps, words₀, List.length_append, word_length]
      omega
    | succ i =>
      have ht := ih i
      simp only [steps, words₀, List.length_append, word_length]
      omega
theorem cost_eq_scannedBits_of_lt (values : List Nat) (i : Nat)
    (h : i < values.length) :
    steps values i = scannedBits values i + i + 2 := by
  induction values generalizing i with
  | nil => simp at h
  | cons n ns ih =>
    cases i with
    | zero => simp [steps, scannedBits, words₀, Nat.add_assoc]
    | succ i =>
      have ht := ih i (by simpa using h)
      simp only [scannedBits] at ht
      simp only [steps, scannedBits, List.take_succ_cons, words₀,
        List.length_append, word_length]
      omega
theorem cost_eq_scannedBits_of_some (values : List Nat) (i value : Nat)
    (h : values[i]? = some value) :
    steps values i = scannedBits values i + i + 2 := by
  rcases List.getElem?_eq_some_iff.mp h with ⟨hi, _⟩
  exact cost_eq_scannedBits_of_lt values i hi
theorem cost_le_inp_enc_size (values : List Nat) (i : Nat) :
    steps values i ≤ (words₀ values).length + 2 * (word₀ i).length := by
  have h := cost_le_encoded_length_strong values i
  rw [word_length]
  omega
end MCG.Fdns.Cpx.MLookSpec
namespace MCG.Fdns.Cpx.MLook
open Turing
variable {K Λ σ : Type} [DecidableEq K]
theorem discardStep_delimiter (src₀ : K) (loopLbl returnLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atLoop : prog loopLbl = discard src₀ loopLbl returnLbl)
    (base : K → List Bool) (suf : List Bool) (env : σ)
    (reg₀ : Option Bool) :
    TM2.step prog
      ⟨some loopLbl, (env, reg₀), Function.update base src₀ (false :: suf)⟩ =
      some ⟨some returnLbl, (env, none), Function.update base src₀ suf⟩ := by
  change some (TM2.stepAux (prog loopLbl) (env, reg₀)
    (Function.update base src₀ (false :: suf))) = _
  rw [atLoop]
  simp [discard, TM2.stepAux]
theorem discardStep_true (src₀ : K) (loopLbl returnLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atLoop : prog loopLbl = discard src₀ loopLbl returnLbl)
    (base : K → List Bool) (inp : List Bool) (env : σ)
    (reg₀ : Option Bool) :
    TM2.step prog
      ⟨some loopLbl, (env, reg₀), Function.update base src₀ (true :: inp)⟩ =
      some ⟨some loopLbl, (env, some true), Function.update base src₀ inp⟩ := by
  change some (TM2.stepAux (prog loopLbl) (env, reg₀)
    (Function.update base src₀ (true :: inp))) = _
  rw [atLoop]
  simp [discard, TM2.stepAux]
theorem discardTrace_update (src₀ : K) (loopLbl returnLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atLoop : prog loopLbl = discard src₀ loopLbl returnLbl)
    (base : K → List Bool) (n : Nat) (suf : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    (MCompos.advance (TM2.step prog))^[n + 1]
      (some ⟨some loopLbl, (env, reg₀),
        Function.update base src₀ (word₀ n ++ suf)⟩) =
      some ⟨some returnLbl, (env, none), Function.update base src₀ suf⟩ := by
  induction n generalizing reg₀ with
  | zero =>
    simpa only [Nat.zero_add, Function.iterate_one, MCompos.advance_some,
      word₀, List.replicate_zero, List.nil_append, List.singleton_append] using
      discardStep_delimiter src₀ loopLbl returnLbl prog atLoop
        base suf env reg₀
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simp only [word₀, List.replicate_succ, List.cons_append]
    change (MCompos.advance (TM2.step prog))^[n + 1]
      (TM2.step prog ⟨some loopLbl, (env, reg₀),
        Function.update base src₀ (true :: (word₀ n ++ suf))⟩) = _
    rw [discardStep_true src₀ loopLbl returnLbl prog atLoop, ih]
theorem discardTrace (src₀ : K) (loopLbl returnLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atLoop : prog loopLbl = discard src₀ loopLbl returnLbl)
    (base : K → List Bool) (n : Nat) (suf : List Bool)
    (hinp : base src₀ = word₀ n ++ suf)
    (env : σ) (reg₀ : Option Bool) :
    (MCompos.advance (TM2.step prog))^[n + 1]
      (some ⟨some loopLbl, (env, reg₀), base⟩) =
      some ⟨some returnLbl, (env, none), Function.update base src₀ suf⟩ := by
  have hbase : Function.update base src₀ (word₀ n ++ suf) = base := by
    funext p
    by_cases hp : p = src₀
    · subst p; simp [hinp]
    · simp [hp]
  have h := discardTrace_update src₀ loopLbl returnLbl prog atLoop
    base n suf env reg₀
  rw [hbase] at h
  exact h
end MCG.Fdns.Cpx.MLook
namespace MCG.Fdns.Cpx.MLook
open Turing
open MCompos
variable {K σ : Type} [DecidableEq K]
theorem guard_step_succ (index src₀ dst₀ : K)
    (his : index ≠ src₀) (hid : index ≠ dst₀)
    (base : K → List Bool) (i : Nat) (indexSuf inp out₀ : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    TM2.step (prog index src₀ dst₀)
      ⟨some .guard, (env, reg₀), tps index src₀ dst₀ base
        (word₀ (i + 1) ++ indexSuf) inp out₀⟩ =
      some ⟨some .skip, (env, none), tps index src₀ dst₀ base
        (word₀ i ++ indexSuf) inp out₀⟩ := by
  change some (TM2.stepAux (prog index src₀ dst₀ .guard) _ _) = _
  simp [prog, MUnCounter.guard, TM2.stepAux,
    tps_index, his, hid, word₀, List.replicate_succ, update_index]
theorem guard_step_zero (index src₀ dst₀ : K)
    (his : index ≠ src₀) (hid : index ≠ dst₀)
    (base : K → List Bool) (indexSuf inp out₀ : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    TM2.step (prog index src₀ dst₀)
      ⟨some .guard, (env, reg₀), tps index src₀ dst₀ base
        (word₀ 0 ++ indexSuf) inp out₀⟩ =
      some ⟨some .select, (env, none), tps index src₀ dst₀ base
        (word₀ 0 ++ indexSuf) inp out₀⟩ := by
  change some (TM2.stepAux (prog index src₀ dst₀ .guard) _ _) = _
  simp [prog, MUnCounter.guard, TM2.stepAux,
    tps_index, his, hid, word₀]
theorem select_step_nonempty (index src₀ dst₀ : K)
    (hsd : src₀ ≠ dst₀) (base : K → List Bool)
    (counter inp out₀ : List Bool) (hinp : inp ≠ [])
    (env : σ) (reg₀ : Option Bool) :
    TM2.step (prog index src₀ dst₀)
      ⟨some .select, (env, reg₀),
        tps index src₀ dst₀ base counter inp out₀⟩ =
      some ⟨some .copy, (env, inp.head?),
        tps index src₀ dst₀ base counter inp (false :: out₀)⟩ := by
  change some (TM2.stepAux (prog index src₀ dst₀ .select) _ _) = _
  cases inp with
  | nil => exact (hinp rfl).elim
  | cons head tail =>
    simp [prog, select, Hastad.SrcM.fldStart, TM2.stepAux,
      tps_src, hsd, update_dst]
theorem copyTrace (index src₀ dst₀ : K)
    (hsd : src₀ ≠ dst₀) (base : K → List Bool)
    (counter : List Bool) (n : Nat) (suf out₀ : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    (advance (TM2.step (prog index src₀ dst₀)))^[n + 1]
      (some ⟨some .copy, (env, reg₀), tps index src₀ dst₀ base
        counter (word₀ n ++ suf) (false :: out₀)⟩) =
      some ⟨some .accepted, (env, none), tps index src₀ dst₀ base
        counter suf (word₀ n ++ out₀)⟩ := by
  have h := Hastad.SrcM.fldLoopTrace src₀ dst₀ hsd
    Lbl.copy (some Lbl.accepted) (prog index src₀ dst₀) rfl
    (Function.update base index counter) n suf (false :: out₀) env reg₀
  simpa only [Hastad.SrcM.fldTps, tps, word₀,
    List.append_assoc, List.singleton_append] using h
theorem selectTrace (index src₀ dst₀ : K)
    (hsd : src₀ ≠ dst₀) (base : K → List Bool)
    (counter : List Bool) (n : Nat) (suf out₀ : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    (advance (TM2.step (prog index src₀ dst₀)))^[n + 2]
      (some ⟨some .select, (env, reg₀), tps index src₀ dst₀ base
        counter (word₀ n ++ suf) out₀⟩) =
      some ⟨some .accepted, (env, none), tps index src₀ dst₀ base
        counter suf (word₀ n ++ out₀)⟩ := by
  rw [show n + 2 = (n + 1) + 1 by omega, Function.iterate_succ_apply]
  simp only [advance_some]
  rw [select_step_nonempty index src₀ dst₀ hsd base counter
    (word₀ n ++ suf) out₀ (by simp [word₀]) env reg₀]
  exact copyTrace index src₀ dst₀ hsd base counter n suf out₀ env _
theorem skipCycleTrace (index src₀ dst₀ : K)
    (his : index ≠ src₀) (hid : index ≠ dst₀) (hsd : src₀ ≠ dst₀)
    (base : K → List Bool) (i n : Nat) (indexSuf suf out₀ : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    (advance (TM2.step (prog index src₀ dst₀)))^[n + 2]
      (some ⟨some .guard, (env, reg₀), tps index src₀ dst₀ base
        (word₀ (i + 1) ++ indexSuf) (word₀ n ++ suf) out₀⟩) =
      some ⟨some .guard, (env, none), tps index src₀ dst₀ base
        (word₀ i ++ indexSuf) suf out₀⟩ := by
  rw [show n + 2 = (n + 1) + 1 by omega, Function.iterate_succ_apply]
  simp only [advance_some]
  rw [guard_step_succ index src₀ dst₀ his hid]
  have h := discardTrace src₀ Lbl.skip Lbl.guard
    (prog index src₀ dst₀) rfl
    (tps index src₀ dst₀ base (word₀ i ++ indexSuf)
      (word₀ n ++ suf) out₀) n suf (by simp [hsd]) env none
  simpa only [update_src index src₀ dst₀ hsd] using h
theorem successPrefixTrace (index src₀ dst₀ : K)
    (his : index ≠ src₀) (hid : index ≠ dst₀) (hsd : src₀ ≠ dst₀)
    (base : K → List Bool) (prior : List Nat) (value : Nat)
    (indexSuf suf out₀ : List Bool) (env : σ) (reg₀ : Option Bool) :
    (advance (TM2.step (prog index src₀ dst₀)))^[
        (words₀ prior).length + prior.length + value + 3]
      (some ⟨some .guard, (env, reg₀), tps index src₀ dst₀ base
        (word₀ prior.length ++ indexSuf)
        (words₀ prior ++ (word₀ value ++ suf)) out₀⟩) =
      some ⟨some .accepted, (env, none), tps index src₀ dst₀ base
        (word₀ 0 ++ indexSuf) suf (word₀ value ++ out₀)⟩ := by
  induction prior generalizing reg₀ with
  | nil =>
    simp only [words₀, List.length_nil, Nat.zero_add, List.nil_append]
    rw [show value + 3 = (value + 2) + 1 by omega, Function.iterate_succ_apply]
    simp only [advance_some]
    rw [guard_step_zero index src₀ dst₀ his hid]
    exact selectTrace index src₀ dst₀ hsd base _ value suf out₀ env none
  | cons n prior ih =>
    simp only [words₀, List.length_cons, List.length_append, word_length]
    rw [show n + 1 + (words₀ prior).length + (prior.length + 1) + value + 3 =
      ((words₀ prior).length + prior.length + value + 3) + (n + 2) by omega,
      Function.iterate_add_apply]
    rw [List.append_assoc,
      skipCycleTrace index src₀ dst₀ his hid hsd base prior.length n]
    exact ih none
theorem lookTrace_some (index src₀ dst₀ : K)
    (his : index ≠ src₀) (hid : index ≠ dst₀) (hsd : src₀ ≠ dst₀)
    (base : K → List Bool) (values : List Nat) (i value : Nat)
    (selected : values[i]? = some value)
    (indexSuf suf out₀ : List Bool) (env : σ) (reg₀ : Option Bool) :
    (advance (TM2.step (prog index src₀ dst₀)))^[MLookSpec.steps values i]
      (some ⟨some .guard, (env, reg₀), tps index src₀ dst₀ base
        (word₀ i ++ indexSuf) (words₀ values ++ suf) out₀⟩) =
      some ⟨some .accepted, (env, none), tps index src₀ dst₀ base
        (word₀ 0 ++ indexSuf) (words₀ (values.drop (i + 1)) ++ suf)
        (word₀ value ++ out₀)⟩ := by
  have hi := (List.getElem?_eq_some_iff.mp selected).1
  have hlength : (values.take i).length = i := by
    simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hsrc₀ : words₀ (values.take i) ++
      (word₀ value ++ (words₀ (values.drop (i + 1)) ++ suf)) =
      words₀ values ++ suf := by
    rw [MLookSpec.encoded_selected_split values i value selected]
    simp only [List.append_assoc]
  have htime : MLookSpec.steps values i =
      (words₀ (values.take i)).length + i + value + 3 := by
    rw [MLookSpec.cost_eq_scannedBits_of_some values i value selected,
      MLookSpec.scannedBits_of_some values i value selected]
    omega
  have h := successPrefixTrace index src₀ dst₀ his hid hsd base (values.take i)
    value indexSuf (words₀ (values.drop (i + 1)) ++ suf) out₀ env reg₀
  rw [hlength, hsrc₀] at h
  simpa only [htime] using h
end MCG.Fdns.Cpx.MLook
end OAI
end
section
namespace OAI
namespace MCG.Fdns.Cpx.MSubroutine
open Turing
variable {K Λ Λ' σ : Type} {Γ : K → Type}
def lbl (lbls : Λ → Λ') (exit : Option Λ') : Option Λ → Option Λ'
  | none => exit
  | some l => some (lbls l)
def cfg₀ (lbls : Λ → Λ') (exit : Option Λ') (c : TM2.Cfg Γ Λ σ) :
    TM2.Cfg Γ Λ' σ := ⟨lbl lbls exit c.l, c.var, c.stk⟩
def stment (lbls : Λ → Λ') (exit : Option Λ') :
    TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ' σ
  | .push k f next => .push k f (stment lbls exit next)
  | .peek k f next => .peek k f (stment lbls exit next)
  | .pop k f next => .pop k f (stment lbls exit next)
  | .load f next => .load f (stment lbls exit next)
  | .branch f yes no => .branch f (stment lbls exit yes) (stment lbls exit no)
  | .goto f => .goto (fun s => lbls (f s))
  | .halt => match exit with
      | none => .halt
      | some l => .goto (fun _ => l)
variable [DecidableEq K]
theorem stepAux_simulation (lbls : Λ → Λ') (exit : Option Λ')
    (q : TM2.Stmt Γ Λ σ) (st₀ : σ) (tps : ∀ k, List (Γ k)) :
    TM2.stepAux (stment lbls exit q) st₀ tps =
      cfg₀ lbls exit (TM2.stepAux q st₀ tps) := by
  induction q generalizing st₀ tps with
  | push k f next ih =>
      simpa only [stment, TM2.stepAux] using
        ih st₀ (Function.update tps k (f st₀ :: tps k))
  | peek k f next ih =>
      simpa only [stment, TM2.stepAux] using ih (f st₀ (tps k).head?) tps
  | pop k f next ih =>
      simpa only [stment, TM2.stepAux] using
        ih (f st₀ (tps k).head?) (Function.update tps k (tps k).tail)
  | load f next ih => simpa only [stment, TM2.stepAux] using ih (f st₀) tps
  | branch f yes no ihYes ihNo =>
      cases h : f st₀ with
      | false => simpa only [stment, TM2.stepAux, h, Bool.cond_false] using ihNo st₀ tps
      | true => simpa only [stment, TM2.stepAux, h, Bool.cond_true] using ihYes st₀ tps
  | goto f => rfl
  | halt => cases exit <;> rfl
theorem step_simulation (lbls : Λ → Λ') (exit : Option Λ')
    (src₀ : Λ → TM2.Stmt Γ Λ σ) (target : Λ' → TM2.Stmt Γ Λ' σ)
    (atLbls : ∀ l, target (lbls l) = stment lbls exit (src₀ l))
    (a b : TM2.Cfg Γ Λ σ) (h : TM2.step src₀ a = some b) :
    TM2.step target (cfg₀ lbls exit a) =
      some (cfg₀ lbls exit b) := by
  cases a with
  | mk l st₀ tps =>
      cases l with
      | none => simp [TM2.step] at h
      | some l =>
          have hb : TM2.stepAux (src₀ l) st₀ tps = b := Option.some.inj h
          rw [← hb]
          change some (TM2.stepAux (target (lbls l)) st₀ tps) = _
          rw [atLbls, stepAux_simulation]
theorem trace (lbls : Λ → Λ') (exit : Option Λ')
    (src₀ : Λ → TM2.Stmt Γ Λ σ) (target : Λ' → TM2.Stmt Γ Λ' σ)
    (atLbls : ∀ l, target (lbls l) = stment lbls exit (src₀ l))
    (steps : Nat) (a b : TM2.Cfg Γ Λ σ)
    (run : (MCompos.advance (TM2.step src₀))^[steps] (some a) = some b) :
    (MCompos.advance (TM2.step target))^[steps]
      (some (cfg₀ lbls exit a)) = some (cfg₀ lbls exit b) :=
  MCompos.liftSuccessfulTrace (TM2.step src₀) (TM2.step target)
    (cfg₀ lbls exit) (step_simulation lbls exit src₀ target atLbls) steps a b run
end MCG.Fdns.Cpx.MSubroutine
namespace MCG.Fdns.Cpx.MPreservingLook
open Turing
open MCompos
variable {K Λ σ : Type} [DecidableEq K]
abbrev Alph (_ : K) := Bool
def initTps (tape : Fin 5 → K) (base : K → List Bool)
    (index : Nat) (indexSuf workSuf out₀ : List Bool) : K → List Bool :=
  MLook.tps (tape 1) (tape 2) (tape 3) base
    (word₀ index ++ indexSuf) workSuf out₀
def finalTps (tape : Fin 5 → K) (base : K → List Bool)
    (values : List Nat) (index value : Nat)
    (indexSuf workSuf out₀ : List Bool) : K → List Bool :=
  MLook.tps (tape 1) (tape 2) (tape 3) base
    (word₀ 0 ++ indexSuf)
    (words₀ (values.drop (index + 1)) ++ workSuf) (word₀ value ++ out₀)
theorem lookFramedHaltTrace_some (index src₀ dst₀ : K)
    (his : index ≠ src₀) (hid : index ≠ dst₀) (hsd : src₀ ≠ dst₀)
    (base : K → List Bool) (values : List Nat) (i value : Nat)
    (selected : values[i]? = some value) (indexSuf suf out₀ : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    (advance (TM2.step (MLook.prog index src₀ dst₀)))^[
      MLookSpec.steps values i + 1]
      (some ⟨some MLook.Lbl.guard, (env,reg₀),
        MLook.tps index src₀ dst₀ base (word₀ i ++ indexSuf)
          (words₀ values ++ suf) out₀⟩) =
      some ⟨none, (env,none), MLook.tps index src₀ dst₀ base
        (word₀ 0 ++ indexSuf) (words₀ (values.drop (i + 1)) ++ suf)
        (word₀ value ++ out₀)⟩ := by
  rw [Function.iterate_succ_apply',
    MLook.lookTrace_some index src₀ dst₀ his hid hsd
      base values i value selected indexSuf suf out₀ env reg₀]
  simp only [advance_some, TM2.step, MLook.prog, TM2.stepAux]
theorem preservingLookTrace (tape : Fin 5 → K) (dist : Function.Injective tape)
    (firstLbl secondLbl : Λ) (lookLbls : MLook.Lbl → Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atFirst : prog firstLbl = Red.MXfer.loopAt
      (tape 0) (tape 4) id false firstLbl (some secondLbl))
    (atSecond : prog secondLbl = MCopy.forkLoop
      (tape 4) (tape 0) (tape 2) false secondLbl (some (lookLbls .guard)))
    (atLook : ∀ l, prog (lookLbls l) =
      MSubroutine.stment lookLbls exit (MLook.prog (tape 1) (tape 2) (tape 3) l))
    (base : K → List Bool) (values : List Nat) (tableWord : base (tape 0) = words₀ values)
    (tmpEmpty : base (tape 4) = []) (i value : Nat) (selected : values[i]? = some value)
    (indexSuf workSuf out₀ : List Bool) (env : σ) (reg₀ : Option Bool) :
    (advance (TM2.step prog))^[
      2 * ((words₀ values).length + 1) + MLookSpec.steps values i + 1]
      (some ⟨some firstLbl, (env,reg₀),
        initTps tape base i indexSuf workSuf out₀⟩) =
      some ⟨exit, (env,none), finalTps tape base values i value indexSuf workSuf out₀⟩ := by
  have hd (a b : Fin 5) (hne : a ≠ b) : tape a ≠ tape b := fun h => hne (dist h)
  let start := initTps tape base i indexSuf workSuf out₀
  have htable : start (tape 0) = words₀ values := by
    simpa only [start, initTps, MLook.tps_other _ _ _ _
      (hd 0 1 (by decide)) (hd 0 2 (by decide)) (hd 0 3 (by decide))] using tableWord
  have hs : start (tape 4) = [] := by
    simpa only [start, initTps, MLook.tps_other _ _ _ _
      (hd 4 1 (by decide)) (hd 4 2 (by decide)) (hd 4 3 (by decide))] using tmpEmpty
  have hwork : start (tape 2) = workSuf := by
    simp only [start, initTps, MLook.tps_src _ _ _ (hd 2 3 (by decide))]
  have hcopy := MCopy.copyTrace (tape 0) (tape 2) (tape 4)
    (hd 0 2 (by decide)) (hd 0 4 (by decide)) (hd 2 4 (by decide)) false
    firstLbl secondLbl (some (lookLbls .guard)) prog atFirst atSecond start hs env reg₀
  rw [htable, hwork] at hcopy
  simp only [start, initTps, MLook.update_src _ _ _ (hd 2 3 (by decide))] at hcopy
  have hlook := MSubroutine.trace lookLbls exit
    (MLook.prog (tape 1) (tape 2) (tape 3)) prog atLook
    (MLookSpec.steps values i + 1) _ _
    (lookFramedHaltTrace_some (tape 1) (tape 2) (tape 3)
      (hd 1 2 (by decide)) (hd 1 3 (by decide)) (hd 2 3 (by decide))
      base values i value selected indexSuf workSuf out₀ env none)
  simp only [MSubroutine.cfg₀, MSubroutine.lbl] at hlook
  rw [show 2 * ((words₀ values).length + 1) + MLookSpec.steps values i + 1 =
      (MLookSpec.steps values i + 1) + 2 * ((words₀ values).length + 1) by omega,
    Function.iterate_add_apply]
  change (advance (TM2.step prog))^[MLookSpec.steps values i + 1]
    ((advance (TM2.step prog))^[2 * ((words₀ values).length + 1)]
      (some ⟨some firstLbl, (env,reg₀),
        MLook.tps (tape 1) (tape 2) (tape 3) base
          (word₀ i ++ indexSuf) workSuf out₀⟩)) = _
  rw [hcopy]
  exact hlook
theorem preservingLook_cost_le (values : List Nat) (i value : Nat)
    (selected : values[i]? = some value) :
    2 * ((words₀ values).length + 1) + MLookSpec.steps values i + 1 ≤
      5 * (words₀ values).length + 3 := by
  have ht := MLookSpec.cost_le_inp_enc_size values i
  have hi := MLookSpec.index_length_le values i value selected
  omega
end MCG.Fdns.Cpx.MPreservingLook
namespace MCG.Fdns.Cpx.MAffineLook
open Turing
open MCompos
variable {K Λ σ : Type} [DecidableEq K]
abbrev Alph (_ : K) := Bool
inductive Lbl
  | seed | scan | restore | copyFirst | copySecond
  | look (l : MLook.Lbl)
  deriving DecidableEq, Fintype
def instr (src₀ : K) (tape : Fin 5 → K) (coeff offset : Nat)
    (lbls : Lbl → Λ) (exit : Option Λ) :
    Lbl → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool)
  | .seed => MUnAffineAt.seed (tape 1) offset (lbls .scan)
  | .scan => MUnAffineAt.scan src₀ (tape 4) (tape 1)
      coeff (lbls .scan) (lbls .restore)
  | .restore => Red.MXfer.loopAt (tape 4) src₀ id false
      (lbls .restore) (some (lbls .copyFirst))
  | .copyFirst => Red.MXfer.loopAt (tape 0) (tape 4) id false
      (lbls .copyFirst) (some (lbls .copySecond))
  | .copySecond => MCopy.forkLoop (tape 4) (tape 0) (tape 2) false
      (lbls .copySecond) (some (lbls (.look .guard)))
  | .look l => MSubroutine.stment (fun q => lbls (.look q)) exit
      (MLook.prog (tape 1) (tape 2) (tape 3) l)
def steps (values : List Nat) (a coeff offset : Nat) : Nat :=
  (2 * (a + 1) + 1) +
    (2 * ((words₀ values).length + 1) +
      MLookSpec.steps values (coeff * a + offset) + 1)
def finalTps (tape : Fin 5 → K) (base : K → List Bool)
    (values : List Nat) (index value : Nat) : K → List Bool :=
  MPreservingLook.finalTps tape base values index value
    (base (tape 1)) (base (tape 2)) (base (tape 3))
theorem initTps_eq_update (tape : Fin 5 → K) (dist : Function.Injective tape)
    (base : K → List Bool) (i : Nat) :
    MPreservingLook.initTps tape base i
      (base (tape 1)) (base (tape 2)) (base (tape 3)) =
      Function.update base (tape 1) (word₀ i ++ base (tape 1)) := by
  have hd (a b : Fin 5) (hne : a ≠ b) : tape a ≠ tape b := fun h => hne (dist h)
  funext k
  by_cases h₁ : k = tape 1
  · subst k
    simp [MPreservingLook.initTps, MLook.tps,
      hd 1 2 (by decide), hd 1 3 (by decide)]
  · by_cases h₂ : k = tape 2
    · subst k
      simp [MPreservingLook.initTps, MLook.tps, h₁,
        hd 2 3 (by decide)]
    · by_cases h₃ : k = tape 3
      · subst k
        simp [MPreservingLook.initTps, MLook.tps, h₁]
      · simp [MPreservingLook.initTps, MLook.tps, h₁, h₂, h₃]
theorem affineLookTrace (src₀ : K) (tape : Fin 5 → K)
    (dist : Function.Injective tape) (outside : ∀ i, src₀ ≠ tape i)
    (coeff offset : Nat) (lbls : Lbl → Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atLbls : ∀ l, prog (lbls l) = instr src₀ tape coeff offset lbls exit l)
    (base : K → List Bool) (values : List Nat)
    (tableWord : base (tape 0) = words₀ values) (tmpEmpty : base (tape 4) = [])
    (a : Nat) (suf : List Bool) (srcWord : base src₀ = word₀ a ++ suf)
    (value : Nat) (selected : values[coeff * a + offset]? = some value)
    (env : σ) (reg₀ : Option Bool) :
    (advance (TM2.step prog))^[steps values a coeff offset]
      (some ⟨some (lbls .seed), (env,reg₀), base⟩) =
      some ⟨exit, (env,none), finalTps tape base values (coeff * a + offset) value⟩ := by
  have hd (i j : Fin 5) (hne : i ≠ j) : tape i ≠ tape j := fun h => hne (dist h)
  have haffine := MUnAffineAt.seededAffineTrace src₀ (tape 4) (tape 1)
    (outside 4) (outside 1) (hd 4 1 (by decide)) coeff offset
    (lbls .seed) (lbls .scan) (lbls .restore) (some (lbls .copyFirst))
    prog (atLbls .seed) (atLbls .scan) (atLbls .restore)
    base a suf srcWord tmpEmpty env reg₀
  have hlook := MPreservingLook.preservingLookTrace tape dist
    (lbls .copyFirst) (lbls .copySecond) (fun q => lbls (.look q)) exit
    prog (atLbls .copyFirst) (atLbls .copySecond) (fun q => atLbls (.look q))
    base values tableWord tmpEmpty (coeff * a + offset) value selected
    (base (tape 1)) (base (tape 2)) (base (tape 3)) env none
  rw [initTps_eq_update tape dist] at hlook
  rw [steps, Nat.add_comm, Function.iterate_add_apply, haffine]
  exact hlook
theorem cost_le (values : List Nat) (a coeff offset value : Nat)
    (selected : values[coeff * a + offset]? = some value) :
    steps values a coeff offset ≤ 2 * a + 5 * (words₀ values).length + 6 := by
  have h := MPreservingLook.preservingLook_cost_le values
    (coeff * a + offset) value selected
  unfold steps
  omega
theorem finalTps_other (tape : Fin 5 → K) (base : K → List Bool)
    (values : List Nat) (index value : Nat) (k : K)
    (h₁ : k ≠ tape 1) (h₂ : k ≠ tape 2) (h₃ : k ≠ tape 3) :
    finalTps tape base values index value k = base k :=
  MLook.tps_other _ _ _ _ h₁ h₂ h₃ _ _ _ _
theorem finalTps_out (tape : Fin 5 → K) (base : K → List Bool)
    (values : List Nat) (index value : Nat) :
    finalTps tape base values index value (tape 3) = word₀ value ++ base (tape 3) :=
  MLook.tps_dst _ _ _ _ _ _ _
end MCG.Fdns.Cpx.MAffineLook
namespace MCG.Explicit.MProdGather
open Turing
open MCG.Fdns.Cpx
open MCompos
variable {K Λ σ : Type} [DecidableEq K]
abbrev Tape (width : Nat) := Fin 4 ⊕ (Fin width ⊕ Fin width)
def shift (width : Nat) : Tape width → Tape (width + 1) :=
  Sum.map id (Sum.map Fin.succ Fin.succ)
theorem shift_injective (width : Nat) : Function.Injective (shift width) := by
  intro a b h
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;> simp_all [shift]
def lookRole (width : Nat) : Fin 5 → Tape (width + 1)
  | 0 => .inl 0
  | 1 => .inl 1
  | 2 => .inl 2
  | 3 => .inr (.inr 0)
  | 4 => .inl 3
theorem lookRole_injective (width : Nat) : Function.Injective (lookRole width) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [lookRole]
def Lbl : Nat → Type
  | 0 => Unit
  | width + 1 => MAffineLook.Lbl ⊕ Lbl width
instance lblFintype (width : Nat) : Fintype (Lbl width) := by
  induction width with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ width ih =>
    letI := ih
    exact inferInstanceAs (Fintype (MAffineLook.Lbl ⊕ Lbl width))
def entry : (width : Nat) → Lbl width
  | 0 => ()
  | _ + 1 => .inl .seed
def instr : (width : Nat) → (Tape width → K) → Nat → (Fin width → Nat) →
    (Lbl width → Λ) → Option Λ → Lbl width →
    TM2.Stmt (fun _ : K => Bool) Λ (σ × Option Bool)
  | 0, placement, _, _, _, exit, _ =>
    .load (fun st₀ => (st₀.1, none))
      (MCG.Red.MXfer.exitAt (placement (.inl 0)) exit)
  | width + 1, placement, coeff, offsets, lbls, exit, lbl =>
    match lbl with
    | .inl inner => MAffineLook.instr (placement (.inr (.inl 0)))
        (placement ∘ lookRole width) coeff (offsets 0)
        (fun l => lbls (.inl l)) (some (lbls (.inr (entry width)))) inner
    | .inr inner => instr width (placement ∘ shift width) coeff
        (fun i => offsets i.succ) (fun l => lbls (.inr l)) exit inner
def steps (values : List Nat) (coeff : Nat) :
    (width : Nat) → (Fin width → Nat) → (Fin width → Nat) → Nat
  | 0, _, _ => 1
  | width + 1, indices, offsets =>
    MAffineLook.steps values (indices 0) coeff (offsets 0) +
      steps values coeff width (fun i => indices i.succ) (fun i => offsets i.succ)
def finalTps (values : List Nat) (coeff : Nat) :
    (width : Nat) → (Tape width → K) → (Fin width → Nat) →
      (Fin width → Nat) → (Fin width → Nat) → (K → List Bool) → K → List Bool
  | 0, _, _, _, _, base => base
  | width + 1, placement, indices, offsets, flds, base =>
    finalTps values coeff width (placement ∘ shift width)
      (fun i => indices i.succ) (fun i => offsets i.succ) (fun i => flds i.succ)
      (MAffineLook.finalTps (placement ∘ lookRole width) base values
        (coeff * indices 0 + offsets 0) (flds 0))
theorem finalTps_other (values : List Nat) (coeff width : Nat)
    (placement : Tape width → K) (indices offsets flds : Fin width → Nat)
    (base : K → List Bool) (k : K)
    (query : k ≠ placement (.inl 1)) (scan : k ≠ placement (.inl 2))
    (outs : ∀ i, k ≠ placement (.inr (.inr i))) :
    finalTps values coeff width placement indices offsets flds base k = base k := by
  induction width generalizing base with
  | zero => rfl
  | succ width ih =>
    rw [finalTps]
    rw [ih (placement ∘ shift width) (fun i => indices i.succ)
      (fun i => offsets i.succ) (fun i => flds i.succ) _ query scan
      (fun i => outs i.succ)]
    exact MAffineLook.finalTps_other _ _ _ _ _ k query scan (outs 0)
theorem gatherTrace (values : List Nat) (coeff width : Nat)
    (placement : Tape width → K) (dist : Function.Injective placement)
    (indices offsets flds : Fin width → Nat)
    (selected : ∀ i, values[coeff * indices i + offsets i]? = some (flds i))
    (lbls : Lbl width → Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (fun _ : K => Bool) Λ (σ × Option Bool))
    (atLbls : ∀ l, prog (lbls l) = instr width placement coeff offsets lbls exit l)
    (base : K → List Bool) (sufes : Fin width → List Bool)
    (tableWord : base (placement (.inl 0)) = words₀ values)
    (tmpEmpty : base (placement (.inl 3)) = [])
    (srcWords : ∀ i, base (placement (.inr (.inl i))) = word₀ (indices i) ++ sufes i)
    (env : σ) (reg₀ : Option Bool) :
    (advance (TM2.step prog))^[steps values coeff width indices offsets]
      (some ⟨some (lbls (entry width)), (env, reg₀), base⟩) =
      some ⟨exit, (env, none),
        finalTps values coeff width placement indices offsets flds base⟩ := by
  induction width generalizing base reg₀ with
  | zero =>
    change some (TM2.stepAux (prog (lbls ())) _ _) = _
    erw [atLbls]
    cases exit <;> simp [instr, TM2.stepAux, finalTps,
      MCG.Red.MXfer.exitAt]
  | succ width ih =>
    have hd (a b : Tape (width + 1)) (hne : a ≠ b) : placement a ≠ placement b :=
      fun h => hne (dist h)
    have outside : ∀ i : Fin 5,
        placement (.inr (.inl 0)) ≠ (placement ∘ lookRole width) i := by
      intro i
      apply hd
      fin_cases i <;> simp [lookRole]
    have first := MAffineLook.affineLookTrace (placement (.inr (.inl 0)))
      (placement ∘ lookRole width) (dist.comp (lookRole_injective width)) outside
      coeff (offsets 0) (fun l => lbls (.inl l))
      (some (lbls (.inr (entry width)))) prog (fun l => atLbls (.inl l))
      base values tableWord tmpEmpty (indices 0) (sufes 0) (srcWords 0)
      (flds 0) (selected 0) env reg₀
    let mid := MAffineLook.finalTps (placement ∘ lookRole width) base values
      (coeff * indices 0 + offsets 0) (flds 0)
    have frame (k : Tape (width + 1)) (h1 : k ≠ .inl 1) (h2 : k ≠ .inl 2)
        (h3 : k ≠ .inr (.inr 0)) : mid (placement k) = base (placement k) :=
      MAffineLook.finalTps_other _ _ _ _ _ _ (hd _ _ h1) (hd _ _ h2) (hd _ _ h3)
    have middleTable : mid (placement (.inl 0)) = words₀ values := by
      rw [frame (.inl 0) (by simp) (by simp) (by simp)]
      exact tableWord
    have middleTmp : mid (placement (.inl 3)) = [] := by
      rw [frame (.inl 3) (by simp) (by simp) (by simp)]
      exact tmpEmpty
    have middleSrcs (i : Fin width) : mid (placement (.inr (.inl i.succ))) =
        word₀ (indices i.succ) ++ sufes i.succ := by
      rw [frame (.inr (.inl i.succ)) (by simp) (by simp) (by simp)]
      exact srcWords i.succ
    have rest := ih (placement ∘ shift width) (dist.comp (shift_injective width))
      (fun i => indices i.succ) (fun i => offsets i.succ) (fun i => flds i.succ)
      (fun i => selected i.succ) (fun l => lbls (.inr l))
      (fun l => atLbls (.inr l)) mid (fun i => sufes i.succ)
      middleTable middleTmp middleSrcs none
    simp only [entry]
    rw [steps, Nat.add_comm, Function.iterate_add_apply, first]
    exact rest
theorem finalTps_fld (values : List Nat) (coeff width : Nat)
    (placement : Tape width → K) (dist : Function.Injective placement)
    (indices offsets flds : Fin width → Nat) (base : K → List Bool) (i : Fin width) :
    finalTps values coeff width placement indices offsets flds base
      (placement (.inr (.inr i))) =
      word₀ (flds i) ++ base (placement (.inr (.inr i))) := by
  induction width generalizing base with
  | zero => exact Fin.elim0 i
  | succ width ih =>
    have hd (a b : Tape (width + 1)) (hne : a ≠ b) : placement a ≠ placement b :=
      fun h => hne (dist h)
    let mid := MAffineLook.finalTps (placement ∘ lookRole width) base values
      (coeff * indices 0 + offsets 0) (flds 0)
    refine Fin.cases ?_ (fun j => ?_) i
    · change finalTps values coeff width (placement ∘ shift width)
        (fun j => indices j.succ) (fun j => offsets j.succ) (fun j => flds j.succ)
        mid (placement (.inr (.inr 0))) = _
      rw [finalTps_other values coeff width _ _ _ _ mid _
        (hd _ _ (by simp [shift])) (hd _ _ (by simp [shift]))
        (fun j => hd _ _ (by simp [shift, Fin.ext_iff]))]
      exact MAffineLook.finalTps_out _ _ _ _ _
    · change finalTps values coeff width (placement ∘ shift width)
        (fun j => indices j.succ) (fun j => offsets j.succ) (fun j => flds j.succ)
        mid ((placement ∘ shift width) (.inr (.inr j))) = _
      rw [ih (placement ∘ shift width) (dist.comp (shift_injective width))
        (fun j => indices j.succ) (fun j => offsets j.succ) (fun j => flds j.succ) mid j]
      congr 1
      exact MAffineLook.finalTps_other (placement ∘ lookRole width) base values
        (coeff * indices 0 + offsets 0) (flds 0)
        (placement (.inr (.inr j.succ)))
        (hd _ _ (by simp [lookRole])) (hd _ _ (by simp [lookRole]))
        (hd _ _ (by simp [lookRole, Fin.ext_iff]))
theorem cost_le (values : List Nat) (coeff width mag : Nat)
    (indices offsets flds : Fin width → Nat)
    (selected : ∀ i, values[coeff * indices i + offsets i]? = some (flds i))
    (bounded : ∀ i, indices i ≤ mag) :
    steps values coeff width indices offsets ≤
      width * (2 * mag + 5 * (words₀ values).length + 6) + 1 := by
  induction width with
  | zero => simp [steps]
  | succ width ih =>
    have first := MAffineLook.cost_le values (indices 0) coeff (offsets 0)
      (flds 0) (selected 0)
    have rest := ih (fun i => indices i.succ) (fun i => offsets i.succ)
      (fun i => flds i.succ) (fun i => selected i.succ) (fun i => bounded i.succ)
    have hb := bounded 0
    rw [steps, Nat.add_mul, Nat.one_mul]
    omega
end MCG.Explicit.MProdGather
namespace MCG.Fdns.Cpx.MCountedLoop
open Turing
open scoped BigOperators
open MUnCounter
variable {K Λ σ : Type} [DecidableEq K]
def guardCfg (counter : K) (guardLbl : Λ) (suf : List Bool)
    (env : Nat → σ) (reg₀ : Nat → Option Bool)
    (base : Nat → K → List Bool) (n : Nat) :
    TM2.Cfg (Alph (K := K)) Λ (σ × Option Bool) :=
  ⟨some guardLbl, (env n, reg₀ n), counterTps counter (base n) n suf⟩
def bodyCfg (counter : K) (bodyLbl : Λ) (suf : List Bool)
    (env : Nat → σ) (base : Nat → K → List Bool) (n : Nat) :
    TM2.Cfg (Alph (K := K)) Λ (σ × Option Bool) :=
  ⟨some bodyLbl, (env (n + 1), none), counterTps counter (base (n + 1)) n suf⟩
def exitCfg (counter : K) (exitLbl : Λ) (suf : List Bool)
    (env : Nat → σ) (base : Nat → K → List Bool) :
    TM2.Cfg (Alph (K := K)) Λ (σ × Option Bool) :=
  ⟨some exitLbl, (env 0, none), counterTps counter (base 0) 0 suf⟩
def BodyTraces (counter : K) (guardLbl bodyLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (suf : List Bool) (env : Nat → σ) (reg₀ : Nat → Option Bool)
    (base : Nat → K → List Bool) (cost : Nat → Nat) (n : Nat) : Prop :=
  ∀ r, r < n →
    (MCompos.advance (TM2.step prog))^[cost r]
      (some (bodyCfg counter bodyLbl suf env base r)) =
      some (guardCfg counter guardLbl suf env reg₀ base r)
def totalCost (cost : Nat → Nat) (n : Nat) : Nat :=
  (∑ r ∈ Finset.range n, cost r) + n + 1
@[simp] theorem totalCost_zero (cost : Nat → Nat) : totalCost cost 0 = 1 := by
  simp [totalCost]
theorem totalCost_succ (cost : Nat → Nat) (n : Nat) :
    totalCost cost (n + 1) = (totalCost cost n + cost n) + 1 := by
  simp only [totalCost, Finset.sum_range_succ]
  omega
theorem loopTrace (counter : K) (guardLbl bodyLbl exitLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atGuard : prog guardLbl = guard counter bodyLbl exitLbl)
    (suf : List Bool) (env : Nat → σ) (reg₀ : Nat → Option Bool)
    (base : Nat → K → List Bool) (cost : Nat → Nat) (n : Nat)
    (bodyTraces : BodyTraces counter guardLbl bodyLbl prog suf
      env reg₀ base cost n) :
    (MCompos.advance (TM2.step prog))^[totalCost cost n]
      (some (guardCfg counter guardLbl suf env reg₀ base n)) =
      some (exitCfg counter exitLbl suf env base) := by
  revert bodyTraces
  induction n with
  | zero =>
      intro _
      simpa only [totalCost_zero, guardCfg, exitCfg] using
        guardTrace_zero counter guardLbl bodyLbl exitLbl prog atGuard
          (base 0) suf (env 0) (reg₀ 0)
  | succ n ih =>
      intro bodyTraces
      rw [totalCost_succ, Function.iterate_succ_apply]
      change (MCompos.advance (TM2.step prog))^[totalCost cost n + cost n]
        (TM2.step prog
          ⟨some guardLbl, (env (n + 1), reg₀ (n + 1)),
            counterTps counter (base (n + 1)) (n + 1) suf⟩) = _
      rw [guardStep_succ counter guardLbl bodyLbl exitLbl prog atGuard
        (base (n + 1)) n suf (env (n + 1)) (reg₀ (n + 1)),
        Function.iterate_add_apply]
      change (MCompos.advance (TM2.step prog))^[totalCost cost n]
        ((MCompos.advance (TM2.step prog))^[cost n]
          (some (bodyCfg counter bodyLbl suf env base n))) = _
      rw [bodyTraces n (Nat.lt_succ_self n)]
      exact ih (fun r hr => bodyTraces r (Nat.lt_trans hr (Nat.lt_succ_self n)))
end MCG.Fdns.Cpx.MCountedLoop
end OAI
end
section
namespace OAI
namespace MCG.Fdns.Cpx.MUnMul
open Turing
open scoped BigOperators
inductive Lbl
  | copyDrain | copyFork | seed | guard | scan | emitFalse | emitTrue | restore | finish
  deriving DecidableEq
protected abbrev Lbl.enumList : List Lbl := [.copyDrain, .copyFork, .seed, .guard, .scan,
  .emitFalse, .emitTrue, .restore, .finish]
protected theorem Lbl.enumList_nodup : Lbl.enumList.Nodup := by decide
instance : Fintype Lbl where
  elems := ⟨Lbl.enumList, Lbl.enumList_nodup⟩
  complete x := by cases x <;> decide
abbrev Alph {K : Type} (_ : K) := Bool
abbrev St (σ : Type) := (σ × Unit) × Option Bool
def trans₀ (_ : Unit) (_ : Bool) : Unit := ()
def payload (_ : Unit) (bit : Bool) : List Bool := if bit then [true] else []
def emitterLbl {Λ : Type} (lbls : Lbl → Λ) (_ : Unit) (bit : Bool) : Λ :=
  if bit then lbls .emitTrue else lbls .emitFalse
variable {K Λ σ : Type} [DecidableEq K]
def stment (slots : Fin 5 ↪ K) (lbls : Lbl → Λ) (exit : Option Λ) :
    Lbl → TM2.Stmt (Alph (K := K)) Λ (St σ)
  | .copyDrain => Red.MXfer.loopAt (slots 1) (slots 4) id false
      (lbls .copyDrain) (some (lbls .copyFork))
  | .copyFork => MCopy.forkLoop (slots 4) (slots 1) (slots 3) false
      (lbls .copyFork) (some (lbls .seed))
  | .seed => .push (slots 2) (fun _ => false) (.goto fun _ => lbls .guard)
  | .guard => MUnCounter.guard (slots 3) (lbls .scan) (lbls .finish)
  | .scan => MTransducerCopy.scanLoop (slots 0) (slots 4) ()
      (emitterLbl lbls) (lbls .restore)
  | .emitFalse => MTransducerCopy.emitter (slots 2) trans₀ payload (lbls .scan) () false
  | .emitTrue => MTransducerCopy.emitter (slots 2) trans₀ payload (lbls .scan) () true
  | .restore => Red.MXfer.loopAt (slots 4) (slots 0) id false
      (lbls .restore) (some (lbls .guard))
  | .finish => .pop (slots 3) (fun st₀ _ => (st₀.1, none))
      (Red.MXfer.exitAt (slots 2) exit)
def resTps (slots : Fin 5 ↪ K) (base : K → List Bool) (product : ℕ) : K → List Bool :=
  Function.update base (slots 2) (word₀ product ++ base (slots 2))
@[simp] theorem resTps_out (slots : Fin 5 ↪ K) (base : K → List Bool) (p : ℕ) :
    resTps slots base p (slots 2) = word₀ p ++ base (slots 2) := by
  simp [resTps]
def bodyCost (a : ℕ) : ℕ := 3 * (a + 1) + 2
def steps (a b : ℕ) : ℕ := 3 * a * b + 8 * b + 7
private theorem out_word_inline_MUnMul (a : ℕ) :
    Red.MTransducer.out₀ trans₀ payload () (word₀ a) =
      List.replicate a true := by
  induction a with
  | zero => simp [word₀, Red.MTransducer.out₀, payload]
  | succ a ih =>
    simpa only [word₀, List.replicate_succ, List.cons_append,
      Red.MTransducer.out₀, payload, Bool.cond_true, trans₀,
      ite_true, List.singleton_append, List.nil_append] using congrArg (List.cons true) ih
private theorem prepend_payload_inline_MUnMul (a p : ℕ) (suf : List Bool) :
    List.replicate a true ++ (word₀ p ++ suf) = word₀ (a + p) ++ suf := by
  simp only [word₀, List.replicate_add, List.append_assoc]
def loopBase (slots : Fin 5 ↪ K) (base : K → List Bool) (a b r : ℕ) : K → List Bool :=
  resTps slots base (a * (b - r))
private theorem bodyTrace_inline_MUnMul (slots : Fin 5 ↪ K) (lbls : Lbl → Λ) (exit : Option Λ)
    (p : Λ → TM2.Stmt (Alph (K := K)) Λ (St σ))
    (atLbls : ∀ lbl, p (lbls lbl) = stment slots lbls exit lbl)
    (base : K → List Bool) (a b r : ℕ) (hr : r < b)
    (operand : base (slots 0) = word₀ a) (tmpEmpty : base (slots 4) = [])
    (env : σ) :
    (MCompos.advance (TM2.step p))^[bodyCost a]
      (some (MCountedLoop.bodyCfg (slots 3) (lbls .scan) []
        (fun _ => (env, ())) (loopBase slots base a b) r)) =
      some (MCountedLoop.guardCfg (slots 3) (lbls .guard) []
        (fun _ => (env, ())) (fun _ => none) (loopBase slots base a b) r) := by
  have h04 : slots 0 ≠ slots 4 := slots.injective.ne (by decide)
  have h02 : slots 0 ≠ slots 2 := slots.injective.ne (by decide)
  have h42 : slots 4 ≠ slots 2 := slots.injective.ne (by decide)
  have h03 : slots 0 ≠ slots 3 := slots.injective.ne (by decide)
  have h43 : slots 4 ≠ slots 3 := slots.injective.ne (by decide)
  have h23 : slots 2 ≠ slots 3 := slots.injective.ne (by decide)
  let start := MUnCounter.counterTps (slots 3) (loopBase slots base a b (r + 1)) r []
  have hstartA : start (slots 0) = word₀ a := by
    simp [start, MUnCounter.counterTps, loopBase, resTps, h03, h02, operand]
  have hstartTmp : start (slots 4) = [] := by
    simp [start, MUnCounter.counterTps, loopBase, resTps, h43, h42, tmpEmpty]
  have hscan : p (lbls .scan) = MTransducerCopy.scanLoop (slots 0) (slots 4) ()
      (emitterLbl lbls) (lbls .restore) := atLbls .scan
  have hemit : ∀ ctl bit, p (emitterLbl lbls ctl bit) =
      MTransducerCopy.emitter (slots 2) trans₀ payload (lbls .scan) ctl bit := by
    intro ctl bit
    cases ctl
    cases bit <;> exact atLbls _
  have hrestore : p (lbls .restore) = Red.MXfer.loopAt (slots 4) (slots 0)
      id false (lbls .restore) (some (lbls .guard)) := atLbls .restore
  have hcopy := MTransducerCopy.transduceCopyTrace (slots 0) (slots 4) (slots 2)
    h04 h02 h42 () trans₀ payload (lbls .scan) (lbls .restore) (emitterLbl lbls)
    (some (lbls .guard)) p hscan hemit hrestore start hstartTmp env () none
  rw [hstartA, out_word_inline_MUnMul, List.reverse_replicate] at hcopy
  have hcount : a + a * (b - (r + 1)) = a * (b - r) := by
    have hr' : b - r = b - (r + 1) + 1 := by omega
    rw [hr']
    ring
  have hfinish : Function.update start (slots 2)
      (List.replicate a true ++ start (slots 2)) =
      MUnCounter.counterTps (slots 3) (loopBase slots base a b r) r [] := by
    funext k
    by_cases hk2 : k = slots 2
    · subst k
      simp only [Function.update_self]
      simp only [start, MUnCounter.counterTps_other (slots 3) (slots 2) h23,
        loopBase, resTps_out]
      rw [prepend_payload_inline_MUnMul, hcount]
    · by_cases hk3 : k = slots 3
      · subst k
        simp [start, MUnCounter.counterTps, hk2]
      · simp [start, MUnCounter.counterTps, loopBase, resTps, hk2, hk3]
  rw [hfinish] at hcopy
  simpa only [bodyCost, word₀, List.length_append, List.length_replicate,
    List.length_singleton, MCountedLoop.bodyCfg,
    MCountedLoop.guardCfg] using hcopy
private theorem totalCost_eq_inline_MUnMul (a b : ℕ) :
    MCountedLoop.totalCost (fun _ => bodyCost a) b = b * (bodyCost a + 1) + 1 := by
  simp [MCountedLoop.totalCost, Nat.mul_add, Nat.add_assoc]
theorem mulTrace (slots : Fin 5 ↪ K) (lbls : Lbl → Λ) (exit : Option Λ)
    (p : Λ → TM2.Stmt (Alph (K := K)) Λ (St σ))
    (atLbls : ∀ lbl, p (lbls lbl) = stment slots lbls exit lbl)
    (base : K → List Bool) (a b : ℕ)
    (operandA : base (slots 0) = word₀ a)
    (operandB : base (slots 1) = word₀ b)
    (counterEmpty : base (slots 3) = []) (tmpEmpty : base (slots 4) = [])
    (env : σ) (reg₀ : Option Bool) :
    (MCompos.advance (TM2.step p))^[steps a b]
      (some ⟨some (lbls .copyDrain), ((env, ()), reg₀), base⟩) =
      some ⟨exit, ((env, ()), none), resTps slots base (a * b)⟩ := by
  have h13 : slots 1 ≠ slots 3 := slots.injective.ne (by decide)
  have h14 : slots 1 ≠ slots 4 := slots.injective.ne (by decide)
  have h34 : slots 3 ≠ slots 4 := slots.injective.ne (by decide)
  have h23 : slots 2 ≠ slots 3 := slots.injective.ne (by decide)
  let copied := Function.update base (slots 3) (word₀ b)
  have hcopy : (MCompos.advance (TM2.step p))^[2 * (b + 2)]
      (some ⟨some (lbls .copyDrain), ((env, ()), reg₀), base⟩) =
      some ⟨some (lbls .seed), ((env, ()), none), copied⟩ := by
    have h := MCopy.copyTrace (slots 1) (slots 3) (slots 4) h13 h14 h34 false
      (lbls .copyDrain) (lbls .copyFork) (some (lbls .seed)) p
      (atLbls .copyDrain) (atLbls .copyFork) base tmpEmpty (env, ()) reg₀
    simpa only [copied, operandB, counterEmpty, List.append_nil, word₀, List.length_append,
      List.length_replicate, List.length_singleton, Nat.add_assoc, Nat.reduceAdd] using h
  have hseedTps : Function.update copied (slots 2) (false :: copied (slots 2)) =
      MUnCounter.counterTps (slots 3) (loopBase slots base a b b) b [] := by
    funext k
    by_cases hk2 : k = slots 2
    · subst k
      simp [copied, MUnCounter.counterTps, loopBase, resTps, h23, word₀]
    · by_cases hk3 : k = slots 3
      · subst k
        simp [copied, MUnCounter.counterTps, hk2]
      · simp [copied, MUnCounter.counterTps, loopBase, resTps, hk2, hk3]
  have hseed : (MCompos.advance (TM2.step p))^[1]
      (some ⟨some (lbls .seed), ((env, ()), none), copied⟩) =
      some (MCountedLoop.guardCfg (slots 3) (lbls .guard) []
        (fun _ => (env, ())) (fun _ => none) (loopBase slots base a b) b) := by
    change some (TM2.stepAux (p (lbls .seed)) ((env, ()), none) copied) = _
    rw [atLbls .seed]
    change some (⟨some (lbls .guard), ((env, ()), none),
      Function.update copied (slots 2) (false :: copied (slots 2))⟩ :
        TM2.Cfg (Alph (K := K)) Λ (St σ)) = _
    rw [hseedTps]
    rfl
  have hloop := MCountedLoop.loopTrace (slots 3) (lbls .guard) (lbls .scan)
    (lbls .finish) p (atLbls .guard) [] (fun _ => (env, ())) (fun _ => none)
    (loopBase slots base a b) (fun _ => bodyCost a) b
    (fun r hr => bodyTrace_inline_MUnMul slots lbls exit p atLbls base a b r hr operandA tmpEmpty env)
  let finalCounter := MUnCounter.counterTps (slots 3) (loopBase slots base a b 0) 0 []
  have hfinishTps : Function.update finalCounter (slots 3) ((finalCounter (slots 3)).tail) =
      resTps slots base (a * b) := by
    funext k
    by_cases hk3 : k = slots 3
    · subst k
      simp [finalCounter, MUnCounter.counterTps, word₀, resTps,
        Ne.symm h23, counterEmpty]
    · simp [finalCounter, MUnCounter.counterTps, loopBase, hk3]
  have hfinish : (MCompos.advance (TM2.step p))^[1]
      (some (MCountedLoop.exitCfg (slots 3) (lbls .finish) []
        (fun _ => (env, ())) (loopBase slots base a b))) =
      some ⟨exit, ((env, ()), none), resTps slots base (a * b)⟩ := by
    change some (TM2.stepAux (p (lbls .finish)) ((env, ()), none) finalCounter) = _
    rw [atLbls .finish]
    cases exit <;>
      simpa only [stment, TM2.stepAux, Red.MXfer.exitAt] using
        congrArg (fun tps => some (⟨_, ((env, ()), none), tps⟩ :
          TM2.Cfg (Alph (K := K)) Λ (St σ))) hfinishTps
  rw [show steps a b = 1 + (MCountedLoop.totalCost (fun _ => bodyCost a) b +
      (1 + 2 * (b + 2))) by rw [totalCost_eq_inline_MUnMul]; unfold steps bodyCost; ring]
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    hcopy, hseed, hloop]
  exact hfinish
end MCG.Fdns.Cpx.MUnMul
namespace MCG.Fdns.Cpx.MUnAddAt
open Turing
open Red.MXfer
variable {K Λ σ : Type} [DecidableEq K]
abbrev Alph (_ : K) := Bool
def finish (dst₀ : K) (exit : Option Λ) :
    TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool) :=
  .load (fun st₀ => (st₀.1, none)) (exitAt dst₀ exit)
def loop (src₀ dst₀ : K) (loopLbl : Λ) (exit : Option Λ) :
    TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool) :=
  .pop src₀ (fun st₀ head => (st₀.1, head))
    (.branch (fun st₀ => st₀.2.getD false)
      (.push dst₀ (fun _ => true) (.goto fun _ => loopLbl))
      (.branch (fun st₀ => st₀.2.isSome)
        (.push src₀ (fun _ => false) (finish dst₀ exit))
        (finish dst₀ exit)))
def UnTps (src₀ dst₀ : K) (base : K → List Bool) (a b : Nat)
    (srcSuf dstSuf : List Bool) : K → List Bool :=
  tpsAt src₀ dst₀ base (word₀ a ++ srcSuf)
    (word₀ b ++ dstSuf)
@[simp] theorem UnTps_dst (src₀ dst₀ : K)
    (base : K → List Bool) (a b : Nat) (srcSuf dstSuf : List Bool) :
    UnTps src₀ dst₀ base a b srcSuf dstSuf dst₀ =
      word₀ b ++ dstSuf := by
  simp [UnTps]
private theorem update_src_inline_MUnAddAt (src₀ dst₀ : K) (dist : src₀ ≠ dst₀)
    (base : K → List Bool) (inp out₀ repl : List Bool) :
    Function.update (tpsAt src₀ dst₀ base inp out₀) src₀ repl =
      tpsAt src₀ dst₀ base repl out₀ := by
  funext k
  by_cases hs : k = src₀
  · subst k
    simp [tpsAt, dist]
  · by_cases hd : k = dst₀
    · subst k
      simp [tpsAt, Ne.symm dist]
    · simp [tpsAt, hs, hd]
private theorem update_dst_inline_MUnAddAt (src₀ dst₀ : K)
    (base : K → List Bool) (inp out₀ repl : List Bool) :
    Function.update (tpsAt src₀ dst₀ base inp out₀) dst₀ repl =
      tpsAt src₀ dst₀ base inp repl := by
  funext k
  by_cases hd : k = dst₀
  · subst k
    simp [tpsAt]
  · simp [tpsAt, hd]
theorem stepAux_true (src₀ dst₀ : K) (dist : src₀ ≠ dst₀)
    (loopLbl : Λ) (exit : Option Λ) (base : K → List Bool)
    (inp out₀ : List Bool) (env : σ) (reg₀ : Option Bool) :
    TM2.stepAux (loop src₀ dst₀ loopLbl exit) (env, reg₀)
      (tpsAt src₀ dst₀ base (true :: inp) out₀) =
      ⟨some loopLbl, (env, some true),
        tpsAt src₀ dst₀ base inp (true :: out₀)⟩ := by
  simp [loop, TM2.stepAux, dist, update_src_inline_MUnAddAt, update_dst_inline_MUnAddAt]
theorem stepAux_false (src₀ dst₀ : K) (dist : src₀ ≠ dst₀)
    (loopLbl : Λ) (exit : Option Λ) (base : K → List Bool)
    (inp out₀ : List Bool) (env : σ) (reg₀ : Option Bool) :
    TM2.stepAux (loop src₀ dst₀ loopLbl exit) (env, reg₀)
      (tpsAt src₀ dst₀ base (false :: inp) out₀) =
      ⟨exit, (env, none), tpsAt src₀ dst₀ base (false :: inp) out₀⟩ := by
  cases exit <;> simp [loop, finish, exitAt, TM2.stepAux, dist, update_src_inline_MUnAddAt]
theorem stepAux_succ (src₀ dst₀ : K) (dist : src₀ ≠ dst₀)
    (loopLbl : Λ) (exit : Option Λ) (base : K → List Bool) (a b : Nat)
    (srcSuf dstSuf : List Bool) (env : σ) (reg₀ : Option Bool) :
    TM2.stepAux (loop src₀ dst₀ loopLbl exit) (env, reg₀)
      (UnTps src₀ dst₀ base (a + 1) b srcSuf dstSuf) =
      ⟨some loopLbl, (env, some true),
        UnTps src₀ dst₀ base a (b + 1) srcSuf dstSuf⟩ := by
  simpa only [UnTps, word₀, List.replicate_succ, List.cons_append] using
    stepAux_true src₀ dst₀ dist loopLbl exit base
      (word₀ a ++ srcSuf) (word₀ b ++ dstSuf) env reg₀
theorem stepAux_zero (src₀ dst₀ : K) (dist : src₀ ≠ dst₀)
    (loopLbl : Λ) (exit : Option Λ) (base : K → List Bool) (b : Nat)
    (srcSuf dstSuf : List Bool) (env : σ) (reg₀ : Option Bool) :
    TM2.stepAux (loop src₀ dst₀ loopLbl exit) (env, reg₀)
      (UnTps src₀ dst₀ base 0 b srcSuf dstSuf) =
      ⟨exit, (env, none),
        UnTps src₀ dst₀ base 0 b srcSuf dstSuf⟩ := by
  simpa only [UnTps, word₀, List.replicate_zero, List.nil_append,
    List.singleton_append] using
    stepAux_false src₀ dst₀ dist loopLbl exit base srcSuf
      (word₀ b ++ dstSuf) env reg₀
theorem step_succ (src₀ dst₀ : K) (dist : src₀ ≠ dst₀)
    (loopLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atLoop : prog loopLbl = loop src₀ dst₀ loopLbl exit)
    (base : K → List Bool) (a b : Nat) (srcSuf dstSuf : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    TM2.step prog ⟨some loopLbl, (env, reg₀),
      UnTps src₀ dst₀ base (a + 1) b srcSuf dstSuf⟩ =
      some ⟨some loopLbl, (env, some true),
        UnTps src₀ dst₀ base a (b + 1) srcSuf dstSuf⟩ := by
  change some (TM2.stepAux (prog loopLbl) (env, reg₀)
    (UnTps src₀ dst₀ base (a + 1) b srcSuf dstSuf)) = _
  rw [atLoop, stepAux_succ src₀ dst₀ dist]
theorem step_zero (src₀ dst₀ : K) (dist : src₀ ≠ dst₀)
    (loopLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atLoop : prog loopLbl = loop src₀ dst₀ loopLbl exit)
    (base : K → List Bool) (b : Nat) (srcSuf dstSuf : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    TM2.step prog ⟨some loopLbl, (env, reg₀),
      UnTps src₀ dst₀ base 0 b srcSuf dstSuf⟩ =
      some ⟨exit, (env, none),
        UnTps src₀ dst₀ base 0 b srcSuf dstSuf⟩ := by
  change some (TM2.stepAux (prog loopLbl) (env, reg₀)
    (UnTps src₀ dst₀ base 0 b srcSuf dstSuf)) = _
  rw [atLoop, stepAux_zero src₀ dst₀ dist]
theorem addTrace (src₀ dst₀ : K) (dist : src₀ ≠ dst₀)
    (loopLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atLoop : prog loopLbl = loop src₀ dst₀ loopLbl exit)
    (base : K → List Bool) (a b : Nat) (srcSuf dstSuf : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    (MCompos.advance (TM2.step prog))^[a + 1]
      (some ⟨some loopLbl, (env, reg₀),
        UnTps src₀ dst₀ base a b srcSuf dstSuf⟩) =
      some ⟨exit, (env, none),
        UnTps src₀ dst₀ base 0 (a + b) srcSuf dstSuf⟩ := by
  induction a generalizing b reg₀ with
  | zero =>
    simpa only [Nat.zero_add, Function.iterate_one, MCompos.advance_some] using
      step_zero src₀ dst₀ dist loopLbl exit prog atLoop
        base b srcSuf dstSuf env reg₀
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    change (MCompos.advance (TM2.step prog))^[a + 1]
      (TM2.step prog ⟨some loopLbl, (env, reg₀),
        UnTps src₀ dst₀ base (a + 1) b srcSuf dstSuf⟩) = _
    rw [step_succ src₀ dst₀ dist loopLbl exit prog atLoop]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (b + 1) (some true)
theorem addFromTps (src₀ dst₀ : K) (dist : src₀ ≠ dst₀)
    (loopLbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atLoop : prog loopLbl = loop src₀ dst₀ loopLbl exit)
    (base : K → List Bool) (a b : Nat) (srcSuf dstSuf : List Bool)
    (srcInp : base src₀ = word₀ a ++ srcSuf)
    (dstInp : base dst₀ = word₀ b ++ dstSuf)
    (env : σ) (reg₀ : Option Bool) :
    (MCompos.advance (TM2.step prog))^[a + 1]
      (some ⟨some loopLbl, (env, reg₀), base⟩) =
      some ⟨exit, (env, none),
        UnTps src₀ dst₀ base 0 (a + b) srcSuf dstSuf⟩ := by
  have hbase : UnTps src₀ dst₀ base a b srcSuf dstSuf =
      base := by
    simp only [UnTps, ← srcInp, ← dstInp, tpsAt_self]
  have h := addTrace src₀ dst₀ dist loopLbl exit prog atLoop
    base a b srcSuf dstSuf env reg₀
  rw [hbase] at h
  exact h
end MCG.Fdns.Cpx.MUnAddAt
namespace MCG.Fdns.Cpx.MRadixStep
open Turing
inductive Lbl
  | mul (lbl : MUnMul.Lbl)
  | digitDrain | digitFork | add | finish
  deriving DecidableEq, Fintype
abbrev Alph {K : Type} (_ : K) := Bool
abbrev St (σ : Type) := MUnMul.St σ
variable {K Λ σ : Type}
def mulSlots (slots : Fin 6 ↪ K) : Fin 5 ↪ K :=
  (Fin.succAboveEmb (2 : Fin 6)).trans slots
@[simp] theorem mulSlots_two (slots : Fin 6 ↪ K) : mulSlots slots 2 = slots 3 := rfl
variable [DecidableEq K]
def stment (slots : Fin 6 ↪ K) (lbls : Lbl → Λ) (exit : Option Λ) :
    Lbl → TM2.Stmt (Alph (K := K)) Λ (St σ)
  | .mul lbl => MUnMul.stment (mulSlots slots)
      (fun l => lbls (.mul l)) (some (lbls .digitDrain)) lbl
  | .digitDrain => Red.MXfer.loopAt (slots 2) (slots 5) id false
      (lbls .digitDrain) (some (lbls .digitFork))
  | .digitFork => MCopy.forkLoop (slots 5) (slots 2) (slots 4) false
      (lbls .digitFork) (some (lbls .add))
  | .add => MUnAddAt.loop (slots 4) (slots 3) (lbls .add) (some (lbls .finish))
  | .finish => .pop (slots 4) (fun st₀ _ => (st₀.1, none))
      (Red.MXfer.exitAt (slots 3) exit)
def resTps (slots : Fin 6 ↪ K) (base : K → List Bool) (value : ℕ) : K → List Bool :=
  Function.update base (slots 3) (word₀ value ++ base (slots 3))
@[simp] theorem resTps_out (slots : Fin 6 ↪ K) (base : K → List Bool) (value : ℕ) :
    resTps slots base value (slots 3) = word₀ value ++ base (slots 3) := by
  simp [resTps]
def steps (radix acc digit : ℕ) : ℕ := 3 * radix * acc + 8 * acc + 3 * digit + 13
theorem radixStepTrace (slots : Fin 6 ↪ K) (lbls : Lbl → Λ) (exit : Option Λ)
    (p : Λ → TM2.Stmt (Alph (K := K)) Λ (St σ))
    (atLbls : ∀ lbl, p (lbls lbl) = stment slots lbls exit lbl)
    (base : K → List Bool) (radix acc digit : ℕ)
    (operandRadix : base (slots 0) = word₀ radix)
    (operandAcc : base (slots 1) = word₀ acc)
    (operandDigit : base (slots 2) = word₀ digit)
    (counterEmpty : base (slots 4) = []) (tmpEmpty : base (slots 5) = [])
    (env : σ) (reg₀ : Option Bool) :
    (MCompos.advance (TM2.step p))^[steps radix acc digit]
      (some ⟨some (lbls (.mul .copyDrain)), ((env, ()), reg₀), base⟩) =
      some ⟨exit, ((env, ()), none), resTps slots base (radix * acc + digit)⟩ := by
  have h23 : slots 2 ≠ slots 3 := slots.injective.ne (by decide)
  have h24 : slots 2 ≠ slots 4 := slots.injective.ne (by decide)
  have h25 : slots 2 ≠ slots 5 := slots.injective.ne (by decide)
  have h34 : slots 3 ≠ slots 4 := slots.injective.ne (by decide)
  have h53 : slots 5 ≠ slots 3 := slots.injective.ne (by decide)
  have h45 : slots 4 ≠ slots 5 := slots.injective.ne (by decide)
  let multiplied := resTps slots base (radix * acc)
  have hmul : (MCompos.advance (TM2.step p))^[MUnMul.steps radix acc]
      (some ⟨some (lbls (.mul .copyDrain)), ((env, ()), reg₀), base⟩) =
      some ⟨some (lbls .digitDrain), ((env, ()), none), multiplied⟩ := by
    have h := MUnMul.mulTrace (mulSlots slots)
      (fun l => lbls (.mul l)) (some (lbls .digitDrain)) p
      (fun l => atLbls (.mul l)) base radix acc operandRadix operandAcc
      counterEmpty tmpEmpty env reg₀
    simpa only [MUnMul.resTps, mulSlots_two, multiplied, resTps] using h
  have hmulDigit : multiplied (slots 2) = word₀ digit := by
    simp [multiplied, resTps, h23, operandDigit]
  have hmulCounter : multiplied (slots 4) = [] := by
    simp [multiplied, resTps, Ne.symm h34, counterEmpty]
  have hmulTmp : multiplied (slots 5) = [] := by
    simp [multiplied, resTps, h53, tmpEmpty]
  let copied := Function.update multiplied (slots 4) (word₀ digit)
  have hcopy : (MCompos.advance (TM2.step p))^[2 * (digit + 2)]
      (some ⟨some (lbls .digitDrain), ((env, ()), none), multiplied⟩) =
      some ⟨some (lbls .add), ((env, ()), none), copied⟩ := by
    have h := MCopy.copyTrace (slots 2) (slots 4) (slots 5) h24 h25 h45 false
      (lbls .digitDrain) (lbls .digitFork) (some (lbls .add)) p
      (atLbls .digitDrain) (atLbls .digitFork) multiplied hmulTmp (env, ()) none
    simpa only [copied, hmulDigit, hmulCounter, List.append_nil, word₀,
      List.length_append, List.length_replicate, List.length_singleton,
      Nat.add_assoc, Nat.reduceAdd] using h
  have hcopiedCounter : copied (slots 4) = word₀ digit ++ [] := by simp [copied]
  have hcopiedOut : copied (slots 3) = word₀ (radix * acc) ++ base (slots 3) := by
    simp [copied, multiplied, resTps, h34]
  let added := MUnAddAt.UnTps (slots 4) (slots 3) copied
    0 (digit + radix * acc) [] (base (slots 3))
  have hadd : (MCompos.advance (TM2.step p))^[digit + 1]
      (some ⟨some (lbls .add), ((env, ()), none), copied⟩) =
      some ⟨some (lbls .finish), ((env, ()), none), added⟩ :=
    MUnAddAt.addFromTps (slots 4) (slots 3) (Ne.symm h34)
      (lbls .add) (some (lbls .finish)) p (atLbls .add) copied digit (radix * acc)
      [] (base (slots 3)) hcopiedCounter hcopiedOut (env, ()) none
  have hfinishTps : Function.update added (slots 4) ((added (slots 4)).tail) =
      resTps slots base (radix * acc + digit) := by
    funext k
    by_cases hk3 : k = slots 3
    · subst k
      simp only [Function.update_of_ne h34, added, MUnAddAt.UnTps_dst,
        resTps_out]
      rw [Nat.add_comm digit (radix * acc)]
    · by_cases hk4 : k = slots 4
      · subst k
        simp [added, MUnAddAt.UnTps, Red.MXfer.tpsAt,
          resTps, word₀, Ne.symm h34, counterEmpty]
      · simp [added, MUnAddAt.UnTps, Red.MXfer.tpsAt,
          copied, multiplied, resTps, hk3, hk4]
  have hfinish : (MCompos.advance (TM2.step p))^[1]
      (some ⟨some (lbls .finish), ((env, ()), none), added⟩) =
      some ⟨exit, ((env, ()), none), resTps slots base (radix * acc + digit)⟩ := by
    change some (TM2.stepAux (p (lbls .finish)) ((env, ()), none) added) = _
    rw [atLbls .finish]
    have hcfg := congrArg (fun tps => some (⟨exit, ((env, ()), none), tps⟩ :
      TM2.Cfg (Alph (K := K)) Λ (St σ))) hfinishTps
    cases exit <;> simpa only [stment, TM2.stepAux, Red.MXfer.exitAt] using hcfg
  rw [show steps radix acc digit =
      1 + ((digit + 1) + (2 * (digit + 2) + MUnMul.steps radix acc)) by
        unfold steps MUnMul.steps; ring]
  rw [Function.iterate_add_apply _ 1,
    Function.iterate_add_apply _ (digit + 1),
    Function.iterate_add_apply _ (2 * (digit + 2)), hmul, hcopy, hadd]
  exact hfinish
end MCG.Fdns.Cpx.MRadixStep
end OAI
end
section
namespace OAI
namespace MCG.Fdns.Cpx.MHorner
open Turing
variable {K Λ σ : Type} {width : Nat}
abbrev Layout (width : Nat) := Fin 6 ⊕ Fin width
abbrev Alph (_ : K) := Bool
abbrev St (σ : Type) := MRadixStep.St σ
def parity : Nat → Bool
  | 0 => false
  | n + 1 => !(parity n)
def acc₀ (flip : Bool) : Fin 6 := if flip then 2 else 1
def radixLayout (flip : Bool) (i : Fin width) : Fin 6 ↪ Layout width where
  toFun
    | 0 => .inl 0
    | 1 => .inl (acc₀ flip)
    | 2 => .inr i
    | 3 => .inl (acc₀ (!flip))
    | 4 => .inl 4
    | 5 => .inl 5
  inj' := by
    intro a b h
    cases flip <;> fin_cases a <;> fin_cases b <;> simp [acc₀] at h ⊢
def radixSlots (slots : Layout width ↪ K) (i : Fin width) : Fin 6 ↪ K :=
  (radixLayout (parity i.val) i).trans slots
inductive Lbl (width : Nat)
  | start
  | radix (i : Fin width) (inner : MRadixStep.Lbl)
  | clear (i : Fin width)
  | finishDrain | finishRestore
  deriving DecidableEq, Fintype
def entryLbl (width n : Nat) : Lbl width :=
  if h : n < width then .radix ⟨n, h⟩ (.mul .copyDrain) else .finishDrain
def drainLoop (tape : K) (loopLbl : Λ) (exit : Option Λ) :
    TM2.Stmt (Alph (K := K)) Λ (St σ) :=
  .pop tape (fun st₀ bit => (st₀.1, bit))
    (.branch (fun st₀ => st₀.2.getD false)
      (.goto fun _ => loopLbl)
      (.load (fun st₀ => (st₀.1, none)) (Red.MXfer.exitAt tape exit)))
variable [DecidableEq K]
def stment (slots : Layout width ↪ K) (lbls : Lbl width → Λ) (exit : Option Λ) :
    Lbl width → TM2.Stmt (Alph (K := K)) Λ (St σ)
  | .start => .push (slots (.inl 1)) (fun _ => false)
      (.load (fun st₀ => (st₀.1, none)) (.goto fun _ => lbls (entryLbl width 0)))
  | .radix i inner => MRadixStep.stment (radixSlots slots i)
      (fun l => lbls (.radix i l)) (some (lbls (.clear i))) inner
  | .clear i => drainLoop (slots (.inl (acc₀ (parity i.val))))
      (lbls (.clear i)) (some (lbls (entryLbl width (i.val + 1))))
  | .finishDrain => Red.MXfer.loopAt
      (slots (.inl (acc₀ (parity width)))) (slots (.inl 5)) id false
      (lbls .finishDrain) (some (lbls .finishRestore))
  | .finishRestore => Red.MXfer.loopAt (slots (.inl 5)) (slots (.inl 3)) id false
      (lbls .finishRestore) exit
def value (radix : Nat) (digits : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => radix * value radix digits n + digits n
def stepCost (radix acc digit : Nat) : Nat :=
  MRadixStep.steps radix acc digit + acc + 1
def prefixCost (radix : Nat) (digits : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixCost radix digits n + stepCost radix (value radix digits n) (digits n)
def stageTps (slots : Layout width ↪ K) (base : K → List Bool) (n acc : Nat) : K → List Bool :=
  Function.update base (slots (.inl (acc₀ (parity n)))) (word₀ acc)
def resTps (slots : Layout width ↪ K) (base : K → List Bool) (acc : Nat) : K → List Bool :=
  Function.update base (slots (.inl 3)) (word₀ acc ++ base (slots (.inl 3)))
theorem drainTrace (tape : K) (loopLbl : Λ) (exit : Option Λ)
    (p : Λ → TM2.Stmt (Alph (K := K)) Λ (St σ))
    (atLoop : p loopLbl = drainLoop tape loopLbl exit)
    (base : K → List Bool) (n : Nat) (suf : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    (MCompos.advance (TM2.step p))^[n + 1]
      (some ⟨some loopLbl, ((env, ()), reg₀),
        Function.update base tape (word₀ n ++ suf)⟩) =
      some ⟨exit, ((env, ()), none), Function.update base tape suf⟩ := by
  induction n generalizing reg₀ with
  | zero =>
    change some (TM2.stepAux (p loopLbl) _ _) = _
    rw [atLoop]
    cases exit <;> simp [drainLoop, TM2.stepAux, word₀, Red.MXfer.exitAt]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change (MCompos.advance (TM2.step p))^[n + 1]
      (some (TM2.stepAux (p loopLbl) _ _)) = _
    rw [atLoop]
    simp only [drainLoop, TM2.stepAux, Function.update_self, word₀,
      List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons,
      Option.getD_some, Function.update_idem]
    exact ih (some true)
structure Clean (slots : Layout width ↪ K) (base : K → List Bool) : Prop where
  accA : base (slots (.inl 1)) = []
  accB : base (slots (.inl 2)) = []
  counter : base (slots (.inl 4)) = []
  tmp : base (slots (.inl 5)) = []
omit [DecidableEq K] in
theorem Clean.acc {slots : Layout width ↪ K} {base : K → List Bool}
    (clean : Clean slots base) (flip : Bool) : base (slots (.inl (acc₀ flip))) = [] := by
  cases flip
  · exact clean.accA
  · exact clean.accB
theorem digitTrace (slots : Layout width ↪ K) (lbls : Lbl width → Λ) (exit : Option Λ)
    (p : Λ → TM2.Stmt (Alph (K := K)) Λ (St σ))
    (atLbls : ∀ lbl, p (lbls lbl) = stment slots lbls exit lbl)
    (base : K → List Bool) (radix acc digit : Nat) (i : Fin width)
    (operandRadix : base (slots (.inl 0)) = word₀ radix)
    (operandDigit : base (slots (.inr i)) = word₀ digit)
    (clean : Clean slots base) (env : σ) (reg₀ : Option Bool) :
    (MCompos.advance (TM2.step p))^[stepCost radix acc digit]
      (some ⟨some (lbls (.radix i (.mul .copyDrain))), ((env, ()), reg₀),
        stageTps slots base i.val acc⟩) =
      some ⟨some (lbls (entryLbl width (i.val + 1))), ((env, ()), none),
        stageTps slots base (i.val + 1) (radix * acc + digit)⟩ := by
  let rs := radixSlots slots i
  let before := stageTps slots base i.val acc
  let after := MRadixStep.resTps rs before (radix * acc + digit)
  have h01 : rs 0 ≠ rs 1 := rs.injective.ne (by decide)
  have h21 : rs 2 ≠ rs 1 := rs.injective.ne (by decide)
  have h31 : rs 3 ≠ rs 1 := rs.injective.ne (by decide)
  have h41 : rs 4 ≠ rs 1 := rs.injective.ne (by decide)
  have h51 : rs 5 ≠ rs 1 := rs.injective.ne (by decide)
  have hb : before (rs 0) = word₀ radix := by
    change Function.update base (rs 1) (word₀ acc) (rs 0) = _
    rw [Function.update_of_ne h01]
    exact operandRadix
  have ha : before (rs 1) = word₀ acc := by
    exact Function.update_self _ _ _
  have hd : before (rs 2) = word₀ digit := by
    change Function.update base (rs 1) (word₀ acc) (rs 2) = _
    rw [Function.update_of_ne h21]
    exact operandDigit
  have hc : before (rs 4) = [] := by
    change Function.update base (rs 1) (word₀ acc) (rs 4) = _
    rw [Function.update_of_ne h41]
    exact clean.counter
  have hs : before (rs 5) = [] := by
    change Function.update base (rs 1) (word₀ acc) (rs 5) = _
    rw [Function.update_of_ne h51]
    exact clean.tmp
  have hout : before (rs 3) = [] := by
    change Function.update base (rs 1) (word₀ acc) (rs 3) = _
    rw [Function.update_of_ne h31]
    exact clean.acc _
  have hradix := MRadixStep.radixStepTrace rs (fun l => lbls (.radix i l))
    (some (lbls (.clear i))) p (fun l => atLbls (.radix i l)) before radix acc digit
    hb ha hd hc hs env reg₀
  have hold : after (rs 1) = word₀ acc := by
    change Function.update before (rs 3) _ (rs 1) = _
    rw [Function.update_of_ne (Ne.symm h31), ha]
  have hstart : Function.update after (rs 1) (word₀ acc ++ []) = after := by
    rw [List.append_nil, ← hold, Function.update_eq_self]
  have hfinish : Function.update after (rs 1) [] =
      stageTps slots base (i.val + 1) (radix * acc + digit) := by
    have hempty : base (rs 1) = [] := clean.acc _
    change Function.update (Function.update (Function.update base (rs 1) (word₀ acc))
      (rs 3) (word₀ (radix * acc + digit) ++ before (rs 3))) (rs 1) [] =
      Function.update base (rs 3) (word₀ (radix * acc + digit))
    rw [hout, List.append_nil]
    funext k
    by_cases h1 : k = rs 1
    · subst k; simp [Ne.symm h31, hempty]
    · by_cases h3 : k = rs 3
      · subst k; simp [h31]
      · simp [h1, h3]
  have hdrain := drainTrace (rs 1) (lbls (.clear i))
    (some (lbls (entryLbl width (i.val + 1)))) p (atLbls (.clear i))
    after acc [] env none
  rw [hstart, hfinish] at hdrain
  rw [show stepCost radix acc digit = (acc + 1) + MRadixStep.steps radix acc digit by
    unfold stepCost; omega, Function.iterate_add_apply, hradix]
  exact hdrain
theorem prefixTrace (slots : Layout width ↪ K) (lbls : Lbl width → Λ) (exit : Option Λ)
    (p : Λ → TM2.Stmt (Alph (K := K)) Λ (St σ))
    (atLbls : ∀ lbl, p (lbls lbl) = stment slots lbls exit lbl)
    (base : K → List Bool) (radix : Nat) (digits : Nat → Nat)
    (operandRadix : base (slots (.inl 0)) = word₀ radix)
    (operandDigits : ∀ i : Fin width, base (slots (.inr i)) = word₀ (digits i.val))
    (clean : Clean slots base) (env : σ) (n : Nat) (hn : n ≤ width) :
    (MCompos.advance (TM2.step p))^[prefixCost radix digits n]
      (some ⟨some (lbls (entryLbl width 0)), ((env, ()), none), stageTps slots base 0 0⟩) =
      some ⟨some (lbls (entryLbl width n)), ((env, ()), none),
        stageTps slots base n (value radix digits n)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n < width := by omega
    let i : Fin width := ⟨n, hlt⟩
    rw [prefixCost, Nat.add_comm, Function.iterate_add_apply, ih (by omega)]
    have h := digitTrace slots lbls exit p atLbls base radix (value radix digits n)
      (digits n) i operandRadix (operandDigits i) clean env none
    simpa only [entryLbl, dite_eq_left hlt, i, value] using h
theorem finishTrace (slots : Layout width ↪ K) (lbls : Lbl width → Λ) (exit : Option Λ)
    (p : Λ → TM2.Stmt (Alph (K := K)) Λ (St σ))
    (atLbls : ∀ lbl, p (lbls lbl) = stment slots lbls exit lbl)
    (base : K → List Bool) (acc : Nat) (clean : Clean slots base) (env : σ) :
    (MCompos.advance (TM2.step p))^[2 * acc + 4]
      (some ⟨some (lbls .finishDrain), ((env, ()), none), stageTps slots base width acc⟩) =
      some ⟨exit, ((env, ()), none), resTps slots base acc⟩ := by
  let src := slots (.inl (acc₀ (parity width)))
  let tmp := slots (.inl 5)
  let dst := slots (.inl 3)
  have hsrcTmp : src ≠ tmp := by
    apply slots.injective.ne
    cases parity width <;> simp [acc₀]
  have hsrcDst : src ≠ dst := by
    apply slots.injective.ne
    cases parity width <;> simp [acc₀]
  have htmpDst : tmp ≠ dst := slots.injective.ne (by simp)
  have hsrc : base src = [] := clean.acc _
  have hs : base tmp = [] := clean.tmp
  let before := stageTps slots base width acc
  let middle := Function.update base tmp (word₀ acc).reverse
  have hinp : before src = word₀ acc := Function.update_self _ _ _
  have htmp : before tmp = [] := by
    change Function.update base src (word₀ acc) tmp = []
    rw [Function.update_of_ne (Ne.symm hsrcTmp), hs]
  have hfirstTps : Red.MXfer.tpsAt src tmp before []
      ((before src).reverse.map id ++ before tmp) = middle := by
    rw [hinp, htmp, List.append_nil, List.map_id]
    funext k
    by_cases h1 : k = src
    · subst k
      simp [Red.MXfer.tpsAt, middle, hsrcTmp, hsrc]
    · by_cases h2 : k = tmp
      · subst k; simp [Red.MXfer.tpsAt, middle]
      · simp [Red.MXfer.tpsAt, middle, before, stageTps, h1, h2, src]
  have first := Red.MXfer.xferAt_fromTps (Γ := fun _ : K => Bool) (σ := σ × Unit) src tmp hsrcTmp id false
    (lbls .finishDrain) (some (lbls .finishRestore)) p (atLbls .finishDrain)
    before (env, ()) none
  rw [hfirstTps] at first
  have hlength : (before src).length + 1 = acc + 2 := by
    simp [hinp, word₀, Nat.add_assoc]
  rw [hlength] at first
  change (MCompos.advance (TM2.step p))^[acc + 2]
    (some ⟨some (lbls .finishDrain), ((env, ()), none), before⟩) =
      some ⟨some (lbls .finishRestore), ((env, ()), none), middle⟩ at first
  have hmSrc : middle tmp = (word₀ acc).reverse := Function.update_self _ _ _
  have hmOut : middle dst = base dst := by
    exact Function.update_of_ne (Ne.symm htmpDst) _ _
  have hsecondTps : Red.MXfer.tpsAt tmp dst middle []
      ((middle tmp).reverse.map id ++ middle dst) = resTps slots base acc := by
    rw [hmSrc, hmOut, List.reverse_reverse, List.map_id]
    funext k
    by_cases h1 : k = dst
    · subst k; simp [Red.MXfer.tpsAt, resTps, dst]
    · by_cases h2 : k = tmp
      · subst k
        simp [Red.MXfer.tpsAt, resTps, middle, htmpDst, hs, tmp, dst]
      · simp [Red.MXfer.tpsAt, resTps, middle, h1, h2, dst]
  have second := Red.MXfer.xferAt_fromTps (Γ := fun _ : K => Bool) (σ := σ × Unit) tmp dst htmpDst id false
    (lbls .finishRestore) exit p (atLbls .finishRestore) middle (env, ()) none
  rw [hsecondTps] at second
  have hmLength : (middle tmp).length + 1 = acc + 2 := by
    simp [hmSrc, word₀, Nat.add_assoc]
  rw [hmLength] at second
  change (MCompos.advance (TM2.step p))^[acc + 2]
    (some ⟨some (lbls .finishRestore), ((env, ()), none), middle⟩) =
      some ⟨exit, ((env, ()), none), resTps slots base acc⟩ at second
  rw [show 2 * acc + 4 = (acc + 2) + (acc + 2) by omega,
    Function.iterate_add_apply, first]
  exact second
def steps (radix : Nat) (digits : Nat → Nat) (width : Nat) : Nat :=
  prefixCost radix digits width + 2 * value radix digits width + 5
theorem hornerTrace (slots : Layout width ↪ K) (lbls : Lbl width → Λ) (exit : Option Λ)
    (p : Λ → TM2.Stmt (Alph (K := K)) Λ (St σ))
    (atLbls : ∀ lbl, p (lbls lbl) = stment slots lbls exit lbl)
    (base : K → List Bool) (radix : Nat) (digits : Nat → Nat)
    (operandRadix : base (slots (.inl 0)) = word₀ radix)
    (operandDigits : ∀ i : Fin width, base (slots (.inr i)) = word₀ (digits i.val))
    (clean : Clean slots base) (env : σ) (reg₀ : Option Bool) :
    (MCompos.advance (TM2.step p))^[steps radix digits width]
      (some ⟨some (lbls .start), ((env, ()), reg₀), base⟩) =
      some ⟨exit, ((env, ()), none), resTps slots base (value radix digits width)⟩ := by
  have start : TM2.step p ⟨some (lbls .start), ((env, ()), reg₀), base⟩ =
      some ⟨some (lbls (entryLbl width 0)), ((env, ()), none), stageTps slots base 0 0⟩ := by
    change some (TM2.stepAux (p (lbls .start)) _ _) = _
    rw [atLbls .start]
    simp only [stment, TM2.stepAux, clean.accA, stageTps, parity, acc₀,
      Bool.false_eq_true, ↓reduceIte, word₀, List.replicate_zero, List.nil_append]
  have prefixRun := prefixTrace slots lbls exit p atLbls base radix digits operandRadix
    operandDigits clean env width (Nat.le_refl _)
  have final := finishTrace slots lbls exit p atLbls base (value radix digits width) clean env
  have hend : entryLbl width width = .finishDrain := by simp [entryLbl]
  rw [hend] at prefixRun
  rw [show steps radix digits width =
    ((2 * value radix digits width + 4) + prefixCost radix digits width) + 1 by
      unfold steps; omega, Function.iterate_succ_apply]
  change (MCompos.advance (TM2.step p))^[
    (2 * value radix digits width + 4) + prefixCost radix digits width]
      (TM2.step p ⟨some (lbls .start), ((env, ()), reg₀), base⟩) = _
  rw [start, Function.iterate_add_apply, prefixRun]
  exact final
omit [DecidableEq K] in
theorem value_eq_foldl (radix : Nat) (digits : Nat → Nat) (n : Nat) :
    value radix digits n =
      ((List.range n).map digits).foldl (fun acc digit => radix * acc + digit) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [value, List.range_succ, List.map_append, List.foldl_append]
    simp only [List.map_singleton, List.foldl_cons, List.foldl_nil, ← ih]
omit [DecidableEq K] in
theorem value_add_one_le (radix : Nat) (digits : Nat → Nat) (width mag : Nat)
    (radixBound : radix ≤ mag)
    (digitBound : ∀ i, i < width → digits i ≤ mag)
    (n : Nat) (hn : n ≤ width) : value radix digits n + 1 ≤ (mag + 1) ^ n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    have hn' : n < width := by omega
    have hm := Nat.mul_le_mul_right (value radix digits n) radixBound
    calc
      value radix digits (n + 1) + 1 ≤ (mag + 1) * (value radix digits n + 1) := by
        rw [value]
        have hd := digitBound n hn'
        nlinarith
      _ ≤ (mag + 1) * (mag + 1) ^ n :=
        Nat.mul_le_mul_left _ (ih (by omega))
      _ = (mag + 1) ^ (n + 1) := by rw [pow_succ]; ac_rfl
omit [DecidableEq K] in
theorem value_le (radix : Nat) (digits : Nat → Nat) (width mag : Nat)
    (radixBound : radix ≤ mag)
    (digitBound : ∀ i, i < width → digits i ≤ mag)
    (n : Nat) (hn : n ≤ width) : value radix digits n ≤ (mag + 1) ^ width := by
  have h := value_add_one_le radix digits width mag radixBound digitBound n hn
  exact (Nat.le_trans (Nat.le_add_right _ _) h).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) hn)
def perDigitBound (width mag : Nat) : Nat :=
  3 * mag * (mag + 1) ^ width + 9 * (mag + 1) ^ width + 3 * mag + 14
omit [DecidableEq K] in
theorem stepCost_le (radix acc digit width mag : Nat)
    (radixBound : radix ≤ mag) (accBound : acc ≤ (mag + 1) ^ width)
    (digitBound : digit ≤ mag) :
    stepCost radix acc digit ≤ perDigitBound width mag := by
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 3 radixBound) accBound
  unfold stepCost MRadixStep.steps perDigitBound
  omega
omit [DecidableEq K] in
theorem prefixCost_le (radix : Nat) (digits : Nat → Nat) (width mag : Nat)
    (radixBound : radix ≤ mag)
    (digitBound : ∀ i, i < width → digits i ≤ mag)
    (n : Nat) (hn : n ≤ width) :
    prefixCost radix digits n ≤ n * perDigitBound width mag := by
  induction n with
  | zero => simp [prefixCost]
  | succ n ih =>
    have hn' : n < width := by omega
    have ha := value_le radix digits width mag radixBound digitBound n (by omega)
    have hc := stepCost_le radix (value radix digits n) (digits n) width mag
      radixBound ha (digitBound n hn')
    rw [prefixCost]
    calc
      prefixCost radix digits n + stepCost radix (value radix digits n) (digits n) ≤
          n * perDigitBound width mag + perDigitBound width mag :=
        Nat.add_le_add (ih (by omega)) hc
      _ = (n + 1) * perDigitBound width mag := by rw [Nat.add_mul, Nat.one_mul]
noncomputable def timePolynomial (width : Nat) : Polynomial Nat :=
  Polynomial.C width *
    (3 * Polynomial.X * (Polynomial.X + 1) ^ width +
      9 * (Polynomial.X + 1) ^ width + 3 * Polynomial.X + 14) +
    2 * (Polynomial.X + 1) ^ width + 5
omit [DecidableEq K] in
@[simp] theorem timePolynomial_eval (width mag : Nat) :
    (timePolynomial width).eval mag =
      width * perDigitBound width mag + 2 * (mag + 1) ^ width + 5 := by
  simp [timePolynomial, perDigitBound]
omit [DecidableEq K] in
theorem cost_le_timePolynomial (radix : Nat) (digits : Nat → Nat) (width mag : Nat)
    (radixBound : radix ≤ mag)
    (digitBound : ∀ i, i < width → digits i ≤ mag) :
    steps radix digits width ≤ (timePolynomial width).eval mag := by
  have hp := prefixCost_le radix digits width mag radixBound digitBound width (Nat.le_refl _)
  have hv := value_le radix digits width mag radixBound digitBound width (Nat.le_refl _)
  rw [timePolynomial_eval]
  unfold steps
  omega
open scoped BigOperators
@[simp] theorem resTps_out (slots : Layout width ↪ K) (base : K → List Bool) (acc : Nat) :
    resTps slots base acc (slots (.inl 3)) = word₀ acc ++ base (slots (.inl 3)) := by
  simp [resTps]
theorem resTps_other (slots : Layout width ↪ K) (base : K → List Bool) (acc : Nat)
    (k : K) (hk : k ≠ slots (.inl 3)) : resTps slots base acc k = base k := by
  simp [resTps, hk]
end MCG.Fdns.Cpx.MHorner
namespace MCG.Explicit.MProdFld
open Turing
open MCG.Fdns.Cpx
open MCompos
open MCG.Red.MXfer
variable {K Λ σ : Type} [DecidableEq K] {width : Nat}
abbrev Layout (width : Nat) := MProdGather.Tape width ⊕ Fin 7
def gatherSlots (slots : Layout width ↪ K) : MProdGather.Tape width ↪ K :=
  Function.Embedding.trans (Function.Embedding.inl) slots
def hornerRole : MHorner.Layout width → Layout width
  | .inl 0 => .inr 0
  | .inl 1 => .inr 1
  | .inl 2 => .inr 2
  | .inl 3 => .inr 5
  | .inl 4 => .inr 3
  | .inl 5 => .inr 4
  | .inr i => .inl (.inr (.inr i.rev))
theorem hornerRole_injective : Function.Injective (hornerRole (width := width)) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => fin_cases a <;> fin_cases b <;> simp_all [hornerRole]
    | inr b => fin_cases a <;> simp [hornerRole] at h
  | inr a =>
    cases b with
    | inl b => fin_cases b <;> simp [hornerRole] at h
    | inr b => simpa [hornerRole] using h
def hornerSlots (slots : Layout width ↪ K) : MHorner.Layout width ↪ K :=
  Function.Embedding.trans ⟨hornerRole, hornerRole_injective⟩ slots
def clearTps (slots : Layout width ↪ K) : List K :=
  [slots (.inl (.inl 1)), slots (.inl (.inl 2))] ++
    List.ofFn (fun i : Fin width => slots (.inl (.inr (.inr i))))
abbrev Lbl (slots : Layout width ↪ K) :=
  MProdGather.Lbl width ⊕
    (MHorner.Lbl width ⊕ (Unit ⊕ MDrainMany.Lbl (clearTps slots)))
def entry (slots : Layout width ↪ K) : Lbl slots :=
  .inl (MProdGather.entry width)
def instr (slots : Layout width ↪ K) (coeff : Nat) (offsets : Fin width → Nat)
    (lbls : Lbl slots → Λ) (exit : Option Λ) :
    Lbl slots → TM2.Stmt (fun _ : K => Bool) Λ (MHorner.St σ)
  | .inl l => MProdGather.instr width (gatherSlots slots) coeff offsets
      (fun x => lbls (.inl x)) (some (lbls (.inr (.inl .start)))) l
  | .inr (.inl l) => MHorner.stment (hornerSlots slots)
      (fun x => lbls (.inr (.inl x))) (some (lbls (.inr (.inr (.inl ()))))) l
  | .inr (.inr (.inl _)) => loopAt (slots (.inr 5)) (slots (.inr 6)) id false
      (lbls (.inr (.inr (.inl ()))))
      (MDrainMany.entry (clearTps slots) (fun x => lbls (.inr (.inr (.inr x)))) exit)
  | .inr (.inr (.inr l)) => MDrainMany.instr (clearTps slots)
      (fun x => lbls (.inr (.inr (.inr x)))) exit l
structure Ready (slots : Layout width ↪ K) (base : K → List Bool) : Prop where
  query : base (slots (.inl (.inl 1))) = []
  scan : base (slots (.inl (.inl 2))) = []
  gatherTmp : base (slots (.inl (.inl 3))) = []
  flds : ∀ i, base (slots (.inl (.inr (.inr i)))) = []
  accA : base (slots (.inr 1)) = []
  accB : base (slots (.inr 2)) = []
  counter : base (slots (.inr 3)) = []
  hornerTmp : base (slots (.inr 4)) = []
  out₀ : base (slots (.inr 5)) = []
def gathered (slots : Layout width ↪ K) (values : List Nat) (coeff : Nat)
    (indices offsets flds : Fin width → Nat) (base : K → List Bool) : K → List Bool :=
  MProdGather.finalTps values coeff width (gatherSlots slots)
    indices offsets flds base
def evaluated (slots : Layout width ↪ K) (values : List Nat) (coeff : Nat)
    (indices offsets flds : Fin width → Nat) (base : K → List Bool) (value : Nat) : K → List Bool :=
  MHorner.resTps (hornerSlots slots)
    (gathered slots values coeff indices offsets flds base) value
def emitted (slots : Layout width ↪ K) (values : List Nat) (coeff : Nat)
    (indices offsets flds : Fin width → Nat) (base : K → List Bool) (value : Nat) : K → List Bool :=
  tpsAt (slots (.inr 5)) (slots (.inr 6))
    (evaluated slots values coeff indices offsets flds base value) []
    ((word₀ value).reverse ++ base (slots (.inr 6)))
def finalTps (slots : Layout width ↪ K) (values : List Nat) (coeff : Nat)
    (indices offsets flds : Fin width → Nat) (base : K → List Bool) (value : Nat) : K → List Bool :=
  MDrainMany.finalTps (clearTps slots)
    (emitted slots values coeff indices offsets flds base value)
def steps (slots : Layout width ↪ K) (values : List Nat) (coeff : Nat)
    (indices offsets flds : Fin width → Nat) (base : K → List Bool)
    (radix : Nat) (digits : Nat → Nat) : Nat :=
  MProdGather.steps values coeff width indices offsets +
    MHorner.steps radix digits width + (MHorner.value radix digits width + 2) +
    MDrainMany.steps (clearTps slots)
      (emitted slots values coeff indices offsets flds base
        (MHorner.value radix digits width))
theorem gathered_extra (slots : Layout width ↪ K) (values : List Nat) (coeff : Nat)
    (indices offsets flds : Fin width → Nat) (base : K → List Bool) (i : Fin 7) :
    gathered slots values coeff indices offsets flds base (slots (.inr i)) =
      base (slots (.inr i)) := by
  apply MProdGather.finalTps_other
  · apply slots.injective.ne; simp []
  · apply slots.injective.ne; simp []
  · intro j; apply slots.injective.ne; simp []
theorem fldTrace (slots : Layout width ↪ K) (values : List Nat) (coeff : Nat)
    (indices offsets flds : Fin width → Nat)
    (selected : ∀ i, values[coeff * indices i + offsets i]? = some (flds i))
    (lbls : Lbl slots → Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (fun _ : K => Bool) Λ (MHorner.St σ))
    (atLbls : ∀ l, prog (lbls l) = instr slots coeff offsets lbls exit l)
    (base : K → List Bool) (sufes : Fin width → List Bool) (ready : Ready slots base)
    (tableWord : base (slots (.inl (.inl 0))) = words₀ values)
    (srcWords : ∀ i, base (slots (.inl (.inr (.inl i)))) =
      word₀ (indices i) ++ sufes i)
    (radix : Nat) (digits : Nat → Nat)
    (radixWord : base (slots (.inr 0)) = word₀ radix)
    (digitWords : ∀ i : Fin width, digits i.val = flds i.rev)
    (env : σ) (reg₀ : Option Bool) :
    (advance (TM2.step prog))^[steps slots values coeff indices offsets flds base radix digits]
      (some ⟨some (lbls (entry slots)), ((env, ()), reg₀), base⟩) =
      some ⟨exit, ((env, ()), none), finalTps slots values coeff indices offsets flds
        base (MHorner.value radix digits width)⟩ := by
  let middle := gathered slots values coeff indices offsets flds base
  have gather := MProdGather.gatherTrace values coeff width (gatherSlots slots)
    (gatherSlots slots).injective indices offsets flds selected (fun x => lbls (.inl x))
    (some (lbls (.inr (.inl .start)))) prog (fun x => atLbls (.inl x))
    base sufes tableWord ready.gatherTmp srcWords (env, ()) reg₀
  have preserved (i : Fin 7) : middle (slots (.inr i)) = base (slots (.inr i)) :=
    gathered_extra slots values coeff indices offsets flds base i
  have middleRadix : middle (hornerSlots slots (.inl 0)) = word₀ radix := by
    rw [show hornerSlots slots (.inl 0) = slots (.inr 0) from rfl, preserved]
    exact radixWord
  have middleDigits (i : Fin width) :
      middle (hornerSlots slots (.inr i)) = word₀ (digits i.val) := by
    rw [show hornerSlots slots (.inr i) =
      gatherSlots slots (.inr (.inr i.rev)) from rfl]
    dsimp only [middle, gathered]
    rw [MProdGather.finalTps_fld values coeff width (gatherSlots slots)
      (gatherSlots slots).injective indices offsets flds base i.rev]
    rw [show base (gatherSlots slots (.inr (.inr i.rev))) = [] from ready.flds i.rev,
      List.append_nil, digitWords i]
  have clean : MHorner.Clean (hornerSlots slots) middle := by
    constructor
    · change middle (slots (.inr 1)) = []; rw [preserved]; exact ready.accA
    · change middle (slots (.inr 2)) = []; rw [preserved]; exact ready.accB
    · change middle (slots (.inr 3)) = []; rw [preserved]; exact ready.counter
    · change middle (slots (.inr 4)) = []; rw [preserved]; exact ready.hornerTmp
  have horner := MHorner.hornerTrace (hornerSlots slots)
    (fun x => lbls (.inr (.inl x))) (some (lbls (.inr (.inr (.inl ())))))
    prog (fun x => atLbls (.inr (.inl x))) middle radix digits middleRadix
    middleDigits clean env none
  let value := MHorner.value radix digits width
  let after := evaluated slots values coeff indices offsets flds base value
  have outWord : after (slots (.inr 5)) = word₀ value := by
    change MHorner.resTps (hornerSlots slots) middle value
      (hornerSlots slots (.inl 3)) = _
    rw [MHorner.resTps_out]
    rw [show hornerSlots slots (.inl 3) = slots (.inr 5) from rfl,
      preserved, ready.out₀, List.append_nil]
  have accWord : after (slots (.inr 6)) = base (slots (.inr 6)) := by
    change MHorner.resTps (hornerSlots slots) middle value (slots (.inr 6)) = _
    rw [MHorner.resTps_other _ _ _ _ (slots.injective.ne (by simp [hornerRole])), preserved]
  have emit := xferAt_fromTps (Γ := fun _ : K => Bool)
    (slots (.inr 5)) (slots (.inr 6)) (slots.injective.ne (by simp [])) id false
    (lbls (.inr (.inr (.inl ()))))
    (MDrainMany.entry (clearTps slots) (fun x => lbls (.inr (.inr (.inr x)))) exit)
    prog (atLbls (.inr (.inr (.inl ())))) after (env, ()) none
  rw [outWord, accWord, List.map_id] at emit
  simp only [word_length] at emit
  have drain := MDrainMany.trace (clearTps slots)
    (fun x => lbls (.inr (.inr (.inr x)))) exit prog
    (fun x => atLbls (.inr (.inr (.inr x))))
    (emitted slots values coeff indices offsets flds base value) (env, ()) none
  rw [MDrainMany.finalReg_none] at drain
  have emit' : (advance (TM2.step prog))^[value + 2]
      (some ⟨some (lbls (.inr (.inr (.inl ())))), ((env, ()), none), after⟩) =
      some ⟨MDrainMany.entry (clearTps slots) (fun x => lbls (.inr (.inr (.inr x)))) exit,
        ((env, ()), none), emitted slots values coeff indices offsets flds base value⟩ := emit
  have compose {a b : Nat} {x y z : Option (TM2.Cfg (fun _ : K => Bool) Λ (MHorner.St σ))}
      (first : (advance (TM2.step prog))^[a] x = y)
      (second : (advance (TM2.step prog))^[b] y = z) :
      (advance (TM2.step prog))^[a + b] x = z := by
    rw [Nat.add_comm, Function.iterate_add_apply, first, second]
  have gh := compose gather horner
  have ghe := compose gh emit'
  have whole := compose ghe drain
  simpa only [steps, value, entry, finalTps] using whole
end MCG.Explicit.MProdFld
end OAI
end
section
namespace OAI
namespace MCG.Explicit.MProdGather
open MCG.Fdns.Cpx
variable {K : Type} [DecidableEq K]
theorem affine_final_length (tape : Fin 5 → K) (dist : Function.Injective tape)
    (values : List Nat) (index value : Nat) (selected : values[index]? = some value)
    (base : K → List Bool) (k : K) :
    (MAffineLook.finalTps tape base values index value k).length ≤
      (base k).length + (words₀ values).length + 1 := by
  have hd (a b : Fin 5) (hne : a ≠ b) : tape a ≠ tape b := fun h => hne (dist h)
  have hov := MLookSpec.out_length_le values index value selected
  have hdrop : (words₀ (values.drop (index + 1))).length ≤ (words₀ values).length := by
    have split : words₀ (values.take (index + 1)) ++
        words₀ (values.drop (index + 1)) = words₀ values := by
      rw [← words_append, List.take_append_drop]
    have h := congrArg List.length split
    simp only [List.length_append] at h
    omega
  by_cases h1 : k = tape 1
  · subst k
    simp only [MAffineLook.finalTps, MPreservingLook.finalTps,
      MLook.tps_index _ _ _ (hd 1 2 (by decide)) (hd 1 3 (by decide)),
      List.length_append, word_length]
    omega
  · by_cases h2 : k = tape 2
    · subst k
      simp only [MAffineLook.finalTps, MPreservingLook.finalTps,
        MLook.tps_src _ _ _ (hd 2 3 (by decide)), List.length_append]
      omega
    · by_cases h3 : k = tape 3
      · subst k
        rw [MAffineLook.finalTps_out, List.length_append]
        omega
      · rw [MAffineLook.finalTps_other _ _ _ _ _ _ h1 h2 h3]
        omega
theorem finalTps_length (values : List Nat) (coeff width : Nat)
    (placement : Tape width → K) (dist : Function.Injective placement)
    (indices offsets flds : Fin width → Nat)
    (selected : ∀ i, values[coeff * indices i + offsets i]? = some (flds i))
    (base : K → List Bool) (k : K) :
    (finalTps values coeff width placement indices offsets flds base k).length ≤
      (base k).length + width * ((words₀ values).length + 1) := by
  induction width generalizing base with
  | zero => simp [finalTps]
  | succ width ih =>
    let mid := MAffineLook.finalTps (placement ∘ lookRole width) base values
      (coeff * indices 0 + offsets 0) (flds 0)
    have first := affine_final_length (placement ∘ lookRole width)
      (dist.comp (lookRole_injective width)) values
      (coeff * indices 0 + offsets 0) (flds 0) (selected 0) base k
    have rest := ih (placement ∘ shift width) (dist.comp (shift_injective width))
      (fun i => indices i.succ) (fun i => offsets i.succ) (fun i => flds i.succ)
      (fun i => selected i.succ) mid
    change (finalTps values coeff width (placement ∘ shift width)
      (fun i => indices i.succ) (fun i => offsets i.succ) (fun i => flds i.succ) mid k).length ≤ _
    rw [Nat.add_mul, Nat.one_mul]
    dsimp only [mid] at rest
    dsimp only [mid]
    omega
end MCG.Explicit.MProdGather
namespace MCG.Explicit.MProdFld
open MCG.Fdns.Cpx
open MCG.Red.MXfer
variable {K : Type} [DecidableEq K] {width : Nat}
omit [DecidableEq K] in
@[simp] theorem mem_clearTps (slots : Layout width ↪ K) (k : K) :
    k ∈ clearTps slots ↔ k = slots (.inl (.inl 1)) ∨
      k = slots (.inl (.inl 2)) ∨ ∃ i, k = slots (.inl (.inr (.inr i))) := by
  simp [clearTps, List.mem_ofFn, eq_comm]
omit [DecidableEq K] in
theorem extra_not_mem_clearTps (slots : Layout width ↪ K) (i : Fin 7) :
    slots (.inr i) ∉ clearTps slots := by
  simp only [mem_clearTps]
  rintro (h | h | ⟨j, h⟩)
  · exact slots.injective.ne (by simp) h
  · exact slots.injective.ne (by simp) h
  · exact slots.injective.ne (by simp) h
omit [DecidableEq K] in
theorem Ready.empty_clearTps (slots : Layout width ↪ K) (base : K → List Bool)
    (ready : Ready slots base) (k : K) (member : k ∈ clearTps slots) : base k = [] := by
  rcases (mem_clearTps slots k).mp member with rfl | rfl | ⟨i, rfl⟩
  · exact ready.query
  · exact ready.scan
  · exact ready.flds i
theorem gathered_frame (slots : Layout width ↪ K) (values : List Nat) (coeff : Nat)
    (indices offsets flds : Fin width → Nat) (base : K → List Bool)
    (k : K) (outside : k ∉ clearTps slots) :
    gathered slots values coeff indices offsets flds base k = base k := by
  rw [mem_clearTps] at outside
  apply MProdGather.finalTps_other
  · exact fun h => outside (Or.inl h)
  · exact fun h => outside (Or.inr (Or.inl h))
  · intro i h; exact outside (Or.inr (Or.inr ⟨i, h⟩))
theorem finalTps_eq (slots : Layout width ↪ K) (values : List Nat) (coeff : Nat)
    (indices offsets flds : Fin width → Nat) (base : K → List Bool)
    (ready : Ready slots base) (value : Nat) :
    finalTps slots values coeff indices offsets flds base value =
      Function.update base (slots (.inr 6))
        ((word₀ value).reverse ++ base (slots (.inr 6))) := by
  funext k
  rw [finalTps, MDrainMany.finalTps_apply]
  by_cases member : k ∈ clearTps slots
  · have notOut : k ≠ slots (.inr 6) := by
      intro h; subst k; exact extra_not_mem_clearTps slots 6 member
    simp [member, Function.update_of_ne notOut, ready.empty_clearTps slots base k member]
  · rw [ite_eq_right member]
    by_cases out₀ : k = slots (.inr 6)
    · subst k
      simp [emitted, tpsAt]
    · by_cases field : k = slots (.inr 5)
      · subst k
        simp [emitted, tpsAt, out₀, ready.out₀]
      · have frame := gathered_frame slots values coeff indices offsets flds base k member
        simp only [emitted, tpsAt, Function.update_of_ne out₀, Function.update_of_ne field,
          evaluated, MHorner.resTps]
        change Function.update (gathered slots values coeff indices offsets flds base)
          (slots (.inr 5)) _ k = base k
        rw [Function.update_of_ne field, frame]
theorem Ready.out_update (slots : Layout width ↪ K) (base : K → List Bool)
    (ready : Ready slots base) (word : List Bool) :
    Ready slots (Function.update base (slots (.inr 6)) word) := by
  have other (a : Layout width) (h : a ≠ .inr 6) :
      Function.update base (slots (.inr 6)) word (slots a) = base (slots a) :=
    Function.update_of_ne (slots.injective.ne h) _ _
  constructor
  · rw [other _ (by simp)]; exact ready.query
  · rw [other _ (by simp)]; exact ready.scan
  · rw [other _ (by simp)]; exact ready.gatherTmp
  · intro i; rw [other _ (by simp)]; exact ready.flds i
  · rw [other _ (by simp)]; exact ready.accA
  · rw [other _ (by simp)]; exact ready.accB
  · rw [other _ (by simp)]; exact ready.counter
  · rw [other _ (by simp)]; exact ready.hornerTmp
  · rw [other _ (by simp)]; exact ready.out₀
theorem emitted_clear_length (slots : Layout width ↪ K) (values : List Nat) (coeff : Nat)
    (indices offsets flds : Fin width → Nat)
    (selected : ∀ i, values[coeff * indices i + offsets i]? = some (flds i))
    (base : K → List Bool) (ready : Ready slots base) (value : Nat)
    (k : K) (member : k ∈ clearTps slots) :
    (emitted slots values coeff indices offsets flds base value k).length ≤
      width * ((words₀ values).length + 1) := by
  have notExtra (i : Fin 7) : k ≠ slots (.inr i) := by
    intro h; subst k; exact extra_not_mem_clearTps slots i member
  have h := MProdGather.finalTps_length values coeff width (gatherSlots slots)
    (gatherSlots slots).injective indices offsets flds selected base k
  rw [ready.empty_clearTps slots base k member, List.length_nil, Nat.zero_add] at h
  simpa only [emitted, tpsAt, Function.update_of_ne (notExtra 6),
    Function.update_of_ne (notExtra 5), evaluated, MHorner.resTps,
    show hornerSlots slots (.inl 3) = slots (.inr 5) from rfl,
    Function.update_of_ne (notExtra 5), gathered] using h
omit [DecidableEq K] in
theorem clearTps_length (slots : Layout width ↪ K) : (clearTps slots).length = width + 2 := by
  simp [clearTps]
theorem cleanup_cost_le (slots : Layout width ↪ K) (values : List Nat) (coeff : Nat)
    (indices offsets flds : Fin width → Nat)
    (selected : ∀ i, values[coeff * indices i + offsets i]? = some (flds i))
    (base : K → List Bool) (ready : Ready slots base) (value : Nat) :
    MDrainMany.steps (clearTps slots)
      (emitted slots values coeff indices offsets flds base value) ≤
      (width + 2) * (width * ((words₀ values).length + 1) + 1) := by
  have sumBound : MDrainMany.lengthSum (clearTps slots)
      (emitted slots values coeff indices offsets flds base value) ≤
      (clearTps slots).length * (width * ((words₀ values).length + 1)) := by
    have hs := List.sum_le_length_nsmul
      ((clearTps slots).map (fun k => (emitted slots values coeff indices offsets flds base value k).length))
      (width * ((words₀ values).length + 1)) (by
        intro n hn
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hn
        exact emitted_clear_length slots values coeff indices offsets flds selected base ready value k hk)
    simpa [MDrainMany.lengthSum, nsmul_eq_mul] using hs
  have h := MDrainMany.cost_le (clearTps slots)
    (emitted slots values coeff indices offsets flds base value)
  rw [clearTps_length] at sumBound h
  rw [Nat.mul_add, Nat.mul_one]
  omega
end MCG.Explicit.MProdFld
namespace MCG.Explicit.MProdRow
open Turing
open MCG.Fdns.Cpx
open MCompos
variable {K Λ σ : Type} [DecidableEq K] {width : Nat}
abbrev Layout (width : Nat) := MProdFld.Layout width ⊕ Unit
abbrev Cmd (width : Nat) := Bool × (Fin width → Nat)
def fldRole (useAlph : Bool) : MProdFld.Layout width → Layout width
  | .inr 0 => if useAlph then .inr () else .inl (.inr 0)
  | tape => .inl tape
theorem fldRole_injective (useAlph : Bool) :
    Function.Injective (fldRole (width := width) useAlph) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => simpa [fldRole] using h
    | inr b => fin_cases b <;> cases useAlph <;> simp [fldRole] at h
  | inr a =>
    cases b with
    | inl b => fin_cases a <;> cases useAlph <;> simp [fldRole] at h
    | inr b => fin_cases a <;> fin_cases b <;> cases useAlph <;> simp_all [fldRole]
def fldSlots (slots : Layout width ↪ K) (useAlph : Bool) :
    MProdFld.Layout width ↪ K :=
  Function.Embedding.trans ⟨fldRole useAlph, fldRole_injective useAlph⟩ slots
abbrev LocalLbl (slots : Layout width ↪ K) (cmd : Cmd width) :=
  MProdFld.Lbl (fldSlots slots cmd.1)
abbrev Lbl (slots : Layout width ↪ K) (cmds : List (Cmd width)) :=
  MFinSequence.Lbl (LocalLbl slots) cmds
def localMain (slots : Layout width ↪ K) (cmd : Cmd width) : LocalLbl slots cmd :=
  MProdFld.entry (fldSlots slots cmd.1)
def localInstr (slots : Layout width ↪ K) (coeff : Nat) (cmd : Cmd width)
    (lbls : LocalLbl slots cmd → Λ) (exit : Option Λ) :
    LocalLbl slots cmd → TM2.Stmt (fun _ : K => Bool) Λ (MHorner.St σ) :=
  MProdFld.instr (fldSlots slots cmd.1) coeff cmd.2 lbls exit
def entry (slots : Layout width ↪ K) (cmds : List (Cmd width))
    (lbls : Lbl slots cmds → Λ) (exit : Option Λ) : Option Λ :=
  MFinSequence.entry (LocalLbl slots) (localMain slots) cmds lbls exit
def instr (slots : Layout width ↪ K) (coeff : Nat) (cmds : List (Cmd width))
    (lbls : Lbl slots cmds → Λ) (exit : Option Λ) :
    Lbl slots cmds → TM2.Stmt (fun _ : K => Bool) Λ (MHorner.St σ) :=
  MFinSequence.instr (LocalLbl slots) (localMain slots)
    (localInstr slots coeff) cmds lbls exit
def outTp (slots : Layout width ↪ K) : K := slots (.inl (.inr 6))
def appendFld (slots : Layout width ↪ K) (value : Nat) (base : K → List Bool) : K → List Bool :=
  Function.update base (outTp slots) ((word₀ value).reverse ++ base (outTp slots))
def rowBits (values : Cmd width → Nat) (cmds : List (Cmd width)) : List Bool :=
  cmds.flatMap (fun cmd => word₀ (values cmd))
def res (slots : Layout width ↪ K) (values : Cmd width → Nat)
    (cmd : Cmd width) (base : K → List Bool) : K → List Bool :=
  appendFld slots (values cmd) base
theorem resOf_eq (slots : Layout width ↪ K) (values : Cmd width → Nat)
    (cmds : List (Cmd width)) (base : K → List Bool) :
    MFinSequence.resOf (res slots values) cmds base =
      Function.update base (outTp slots)
        ((rowBits values cmds).reverse ++ base (outTp slots)) := by
  induction cmds generalizing base with
  | nil => simp [MFinSequence.resOf, rowBits]
  | cons cmd cmds ih =>
    rw [MFinSequence.resOf, ih]
    simp [res, appendFld, rowBits, List.reverse_append, List.append_assoc]
structure Ready (slots : Layout width ↪ K) (table : List Nat) (indices : Fin width → Nat)
    (radices : Bool → Nat) (base : K → List Bool) : Prop where
  work : ∀ useAlph, MProdFld.Ready (fldSlots slots useAlph) base
  tableWord : base (slots (.inl (.inl (.inl 0)))) = words₀ table
  srcWords : ∀ i, base (slots (.inl (.inl (.inr (.inl i))))) = word₀ (indices i)
  radixWords : ∀ b, base (fldSlots slots b (.inr 0)) = word₀ (radices b)
theorem Ready.appendFld (slots : Layout width ↪ K) (table : List Nat)
    (indices : Fin width → Nat) (radices : Bool → Nat) (base : K → List Bool)
    (ready : Ready slots table indices radices base) (value : Nat) :
    Ready slots table indices radices (appendFld slots value base) := by
  constructor
  · intro b
    have h := MProdFld.Ready.out_update (fldSlots slots b) base (ready.work b)
      ((word₀ value).reverse ++ base (outTp slots))
    exact h
  · rw [MProdRow.appendFld, outTp, Function.update_of_ne (slots.injective.ne (by simp))]
    exact ready.tableWord
  · intro i
    rw [MProdRow.appendFld, outTp, Function.update_of_ne (slots.injective.ne (by simp))]
    exact ready.srcWords i
  · intro b
    rw [MProdRow.appendFld, Function.update_of_ne]
    · exact ready.radixWords b
    · apply slots.injective.ne
      cases b <;> simp [fldRole]
theorem rowTrace (slots : Layout width ↪ K) (table : List Nat) (coeff : Nat)
    (indices : Fin width → Nat) (radices : Bool → Nat) (cmds : List (Cmd width))
    (flds : Cmd width → Fin width → Nat) (digits : Cmd width → Nat → Nat)
    (selected : ∀ cmd ∈ cmds, ∀ i,
      table[coeff * indices i + cmd.2 i]? = some (flds cmd i))
    (reversed : ∀ cmd ∈ cmds, ∀ i : Fin width,
      digits cmd i.val = flds cmd i.rev)
    (lbls : Lbl slots cmds → Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (fun _ : K => Bool) Λ (MHorner.St σ))
    (atLbls : ∀ l, prog (lbls l) = instr slots coeff cmds lbls exit l)
    (base : K → List Bool) (ready : Ready slots table indices radices base) (env : σ) :
    let values := fun c : Cmd width => MHorner.value (radices c.1) (digits c) width
    let cost := fun (c : Cmd width) (tps : K → List Bool) =>
      MProdFld.steps (fldSlots slots c.1) table coeff indices c.2 (flds c)
        tps (radices c.1) (digits c)
    (advance (TM2.step prog))^[MFinSequence.steps (res slots values) cost cmds base]
      (some ⟨entry slots cmds lbls exit, ((env, ()), none), base⟩) =
      some ⟨exit, ((env, ()), none),
        Function.update base (outTp slots)
          ((rowBits values cmds).reverse ++ base (outTp slots))⟩ := by
  dsimp only
  let values := fun c : Cmd width => MHorner.value (radices c.1) (digits c) width
  let cost := fun (c : Cmd width) (tps : K → List Bool) =>
    MProdFld.steps (fldSlots slots c.1) table coeff indices c.2 (flds c)
      tps (radices c.1) (digits c)
  have run := MFinSequence.trace (LocalLbl slots) (localMain slots)
    (localInstr slots coeff) (res slots values) cost prog
    (Ready slots table indices radices) (fun _ => ((env, ()), none)) id cmds
    (by intro c hc tps ht; exact ht.appendFld slots table indices radices tps (values c))
    (by
      intro c hc fldLbls fldExit atFld tps ht
      have h := MProdFld.fldTrace (fldSlots slots c.1) table coeff
        indices c.2 (flds c) (selected c hc) fldLbls fldExit prog atFld tps
        (fun _ => []) (ht.work c.1) ht.tableWord
        (fun i => by simpa [fldSlots, fldRole] using ht.srcWords i) (radices c.1) (digits c)
        (ht.radixWords c.1) (reversed c hc) env none
      rw [MProdFld.finalTps_eq _ _ _ _ _ _ _ (ht.work c.1)] at h
      exact h)
    lbls exit atLbls base ready
  rw [resOf_eq] at run
  exact run
end MCG.Explicit.MProdRow
namespace MCG.Explicit.ProdMSemantics
open MCG.Fdns
open Target
open Cpx
open MOutContract
variable {n q t : ℕ}
theorem row_table_look (csts : List (Constraint n q))
    (e : Fin csts.length) (field : Fin (q + 2)) :
    (csts.flatMap cstWords)[(q + 2) * e.val + field.val]? =
      (cstWords csts[e])[field.val]? := by
  induction csts with
  | nil => exact Fin.elim0 e
  | cons c csts ih =>
    refine Fin.cases ?_ (fun i => ?_) e
    · simp [List.flatMap_cons, List.getElem?_append, cstWords_length, field.isLt]
    · rw [List.flatMap_cons, List.getElem?_append]
      have hlarge : ¬ (q + 2) * i.succ.val + field.val < (cstWords c).length := by
        simp only [Fin.val_succ, cstWords_length, Nat.mul_succ]
        omega
      rw [ite_eq_right hlarge]
      have hindex : (q + 2) * i.succ.val + field.val - (cstWords c).length =
          (q + 2) * i.val + field.val := by
        simp only [Fin.val_succ, cstWords_length, Nat.mul_succ]
        omega
      rw [hindex]
      exact ih i
def inpTable (H : Inst q) : List ℕ := H.csts.flatMap cstWords
theorem inpTable_src (H : Inst q) (e : Fin H.csts.length) :
    (inpTable H)[(q + 2) * e.val]? = some H.csts[e].src₀.val := by
  have h := row_table_look H.csts e (⟨0, by omega⟩ : Fin (q + 2))
  simpa [inpTable, cstWords] using h
theorem inpTable_target (H : Inst q) (e : Fin H.csts.length) :
    (inpTable H)[(q + 2) * e.val + 1]? = some H.csts[e].target.val := by
  have h := row_table_look H.csts e (⟨1, by omega⟩ : Fin (q + 2))
  simpa [inpTable, cstWords] using h
theorem inpTable_image (H : Inst q) (e : Fin H.csts.length) (a : Fin q) :
    (inpTable H)[(q + 2) * e.val + (2 + a.val)]? =
      some (H.csts[e].perm.images[a]).val := by
  have h := row_table_look H.csts e (⟨2 + a.val, by omega⟩ : Fin (q + 2))
  simpa [inpTable, cstWords, tableWords, Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using h
def reverseDigits (flds : Fin t → ℕ) (i : ℕ) : ℕ :=
  if h : i < t then flds (Fin.rev ⟨i, h⟩) else 0
@[simp] theorem reverseDigits_at (flds : Fin t → ℕ) (i : Fin t) :
    reverseDigits flds i.val = flds i.rev := by simp [reverseDigits, i.isLt]
theorem reverseDigits_words (flds : Fin t → ℕ) :
    (List.range t).map (reverseDigits flds) = (List.ofFn flds).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < t := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, reverseDigits, hi', ↓reduceDIte,
      List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Fin.rev]
    apply congrArg flds
    apply Fin.ext
    change t - (i + 1) = t - 1 - i
    omega
theorem horner_ofFin {radix : ℕ} (flds : Fin t → Fin radix) :
    MHorner.value radix (reverseDigits (fun i => (flds i : ℕ))) t =
      (finFunctionFinEquiv flds : ℕ) := by
  rw [MHorner.value_eq_foldl, reverseDigits_words,
    ← ProdTarget.address_eq_horner]
def srcCmd (t : ℕ) : MProdRow.Cmd t := (false, fun _ => 0)
def targetCmd (t : ℕ) : MProdRow.Cmd t := (false, fun _ => 1)
def imageCmd (q t : ℕ) (a : Fin (q ^ t)) : MProdRow.Cmd t :=
  (true, fun i => 2 + (finFunctionFinEquiv.symm a i).val)
def cmds (q t : ℕ) : List (MProdRow.Cmd t) :=
  srcCmd t :: targetCmd t :: (List.finRange (q ^ t)).map (imageCmd q t)
theorem cmds_length (q t : ℕ) : (cmds q t).length = q ^ t + 2 := by
  simp [cmds]
def flds (H : Inst q) (edges : Fin t → Fin H.csts.length)
    (cmd : MProdRow.Cmd t) : Fin t → ℕ := fun j =>
  ((inpTable H)[(q + 2) * (edges j).val + cmd.2 j]?).getD 0
def fldValue (H : Inst q) (edges : Fin t → Fin H.csts.length)
    (cmd : MProdRow.Cmd t) : ℕ :=
  MHorner.value (if cmd.1 then q else H.vertices)
    (reverseDigits (flds H edges cmd)) t
theorem src_flds (H : Inst q) (edges : Fin t → Fin H.csts.length) :
    flds H edges (srcCmd t) = fun j => H.csts[edges j].src₀.val := by
  funext j
  simp [flds, srcCmd, inpTable_src]
theorem target_flds (H : Inst q) (edges : Fin t → Fin H.csts.length) :
    flds H edges (targetCmd t) = fun j => H.csts[edges j].target.val := by
  funext j
  simp [flds, targetCmd, inpTable_target]
theorem image_flds (H : Inst q) (edges : Fin t → Fin H.csts.length)
    (a : Fin (q ^ t)) :
    flds H edges (imageCmd q t a) = fun j =>
      (H.csts[edges j].perm.images[finFunctionFinEquiv.symm a j]).val := by
  funext j
  unfold flds imageCmd
  rw [inpTable_image H (edges j) (finFunctionFinEquiv.symm a j)]
  rfl
theorem selected (H : Inst q) (edges : Fin t → Fin H.csts.length)
    (c : MProdRow.Cmd t) (hc : c ∈ cmds q t) (i : Fin t) :
    (inpTable H)[(q + 2) * (edges i).val + c.2 i]? =
      some (flds H edges c i) := by
  rcases List.mem_cons.mp hc with rfl | hc
  · simp [flds, srcCmd, inpTable_src]
  rcases List.mem_cons.mp hc with rfl | hc
  · simp [flds, targetCmd, inpTable_target]
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
  rw [image_flds]
  exact inpTable_image H (edges i) (finFunctionFinEquiv.symm a i)
theorem flds_lt (H : Inst q) (edges : Fin t → Fin H.csts.length)
    (c : MProdRow.Cmd t) (hc : c ∈ cmds q t) (i : Fin t) :
    flds H edges c i < if c.1 then q else H.vertices := by
  rcases List.mem_cons.mp hc with rfl | hc
  · rw [src_flds]
    exact H.csts[edges i].src₀.isLt
  rcases List.mem_cons.mp hc with rfl | hc
  · rw [target_flds]
    exact H.csts[edges i].target.isLt
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
  rw [image_flds]
  exact (H.csts[edges i].perm.images[finFunctionFinEquiv.symm a i]).isLt
theorem src_value (H : Inst q) (edges : Fin t → Fin H.csts.length) :
    fldValue H edges (srcCmd t) =
      (finFunctionFinEquiv (fun j => H.csts[edges j].src₀) : ℕ) := by
  unfold fldValue
  rw [src_flds]
  exact horner_ofFin (fun j => H.csts[edges j].src₀)
theorem target_value (H : Inst q) (edges : Fin t → Fin H.csts.length) :
    fldValue H edges (targetCmd t) =
      (finFunctionFinEquiv (fun j => H.csts[edges j].target) : ℕ) := by
  unfold fldValue
  rw [target_flds]
  exact horner_ofFin (fun j => H.csts[edges j].target)
theorem image_value (H : Inst q) (edges : Fin t → Fin H.csts.length)
    (a : Fin (q ^ t)) :
    fldValue H edges (imageCmd q t a) =
      (finFunctionFinEquiv (fun j =>
        H.csts[edges j].perm.images[finFunctionFinEquiv.symm a j]) : ℕ) := by
  unfold fldValue
  rw [image_flds]
  exact horner_ofFin (fun j =>
    H.csts[edges j].perm.images[finFunctionFinEquiv.symm a j])
private theorem words_map_inline_ProdMSemantics {X : Type*} (xs : List X) (f : X → ℕ) :
    words₀ (xs.map f) = xs.flatMap (fun x => word₀ (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [words₀, ih]
theorem rowBits_eq (H : Inst q) (pres₀ : SimpleBipartite H)
    (t : ℕ) (ht : 0 < t) (i : Fin (H.csts.length ^ t)) :
    MProdRow.rowBits (fldValue H (finFunctionFinEquiv.symm i)) (cmds q t) =
      words₀ (cstWords (ProdPaddedOut.outRow H pres₀ t ht i)) := by
  have hsrc₀ : fldValue H (finFunctionFinEquiv.symm i) (srcCmd t) =
      (ProdPaddedOut.outRow H pres₀ t ht i).src₀.val := src_value _ _
  have htarget : fldValue H (finFunctionFinEquiv.symm i) (targetCmd t) =
      (ProdPaddedOut.outRow H pres₀ t ht i).target.val := target_value _ _
  have himage (a : Fin (q ^ t)) :
      fldValue H (finFunctionFinEquiv.symm i) (imageCmd q t a) =
      ((ProdPaddedOut.outRow H pres₀ t ht i).perm.images[a]).val := by
    rw [ProdPaddedOut.outRow_images]
    exact image_value _ _ _
  simp only [MProdRow.rowBits, cmds, List.flatMap_cons, List.flatMap_map,
    hsrc₀, htarget, himage, cstWords, words_append, words₀,
    List.append_nil, List.append_assoc]
  congr 2
  have htable : tableWords (ProdPaddedOut.outRow H pres₀ t ht i).perm =
      (List.finRange (q ^ t)).map
        (fun a => ((ProdPaddedOut.outRow H pres₀ t ht i).perm.images[a]).val) := by
    apply List.ext_getElem
    · simp [tableWords]
    · intro j hj hk
      simp [tableWords, Fin.getElem_fin]
  rw [htable, words_map_inline_ProdMSemantics]
private theorem words_flatMap_inline_ProdMSemantics {X : Type*} (xs : List X) (f : X → List ℕ) :
    words₀ (xs.flatMap f) = xs.flatMap (fun x => words₀ (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [words_append, ih]
def allRowsBits (H : Inst q) (t : ℕ) : List Bool :=
  (List.finRange (H.csts.length ^ t)).flatMap (fun i =>
    MProdRow.rowBits (fldValue H (finFunctionFinEquiv.symm i)) (cmds q t))
theorem allRowsBits_eq (H : Inst q) (pres₀ : SimpleBipartite H)
    (t : ℕ) (ht : 0 < t) :
    allRowsBits H t = words₀
      ((ProdPaddedOut.out₀ H pres₀ t ht).csts.flatMap cstWords) := by
  unfold allRowsBits
  simp_rw [rowBits_eq H pres₀ t ht]
  rw [ProdPaddedOut.out_csts]
  have hrows : List.ofFn (ProdPaddedOut.outRow H pres₀ t ht) =
      (List.finRange (H.csts.length ^ t)).map
        (ProdPaddedOut.outRow H pres₀ t ht) := by
    simp [List.finRange, List.map_ofFn, Function.comp_def]
  erw [hrows, List.flatMap_map, words_flatMap_inline_ProdMSemantics]
  rfl
theorem gameBits_eq (H : Inst q) (pres₀ : SimpleBipartite H)
    (t : ℕ) (ht : 0 < t) :
    words₀ [H.vertices ^ t, q ^ t, H.csts.length ^ t] ++ allRowsBits H t =
      gameBits (ProdPaddedOut.out₀ H pres₀ t ht) := by
  rw [gameBits, ProdPaddedOut.out_gameWords, words_append,
    allRowsBits_eq H pres₀ t ht, ProdPaddedOut.out_csts]
  rfl
end MCG.Explicit.ProdMSemantics
namespace MCG.Explicit.MProdPower
open Turing
open MCG.Fdns.Cpx
open MCompos
open MCG.Red.MXfer
variable {K Λ σ : Type} [DecidableEq K] {exponent : Nat}
def digits (i : Nat) : Nat := if i = 0 then 1 else 0
theorem value_eq (radix exponent : Nat) : MHorner.value radix digits (exponent + 1) = radix ^ exponent := by
  induction exponent with
  | zero => simp [MHorner.value, digits]
  | succ exponent ih =>
    rw [MHorner.value, ih]
    simp [digits, pow_succ, Nat.mul_comm]
abbrev Lbl (exponent : Nat) := MHorner.Lbl (exponent + 1) ⊕ Unit
def instr (slots : MHorner.Layout (exponent + 1) ↪ K) (out₀ : K)
    (lbls : Lbl exponent → Λ) (exit : Option Λ) :
    Lbl exponent → TM2.Stmt (fun _ : K => Bool) Λ (MHorner.St σ)
  | .inl l => MHorner.stment slots (fun x => lbls (.inl x))
      (some (lbls (.inr ()))) l
  | .inr _ => loopAt (slots (.inl 3)) out₀ id false (lbls (.inr ())) exit
def steps (radix exponent : Nat) : Nat :=
  MHorner.steps radix digits (exponent + 1) + radix ^ exponent + 2
theorem powerTrace (slots : MHorner.Layout (exponent + 1) ↪ K) (out₀ : K)
    (outside : ∀ i, out₀ ≠ slots i) (lbls : Lbl exponent → Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (fun _ : K => Bool) Λ (MHorner.St σ))
    (atLbls : ∀ l, prog (lbls l) = instr slots out₀ lbls exit l)
    (base : K → List Bool) (radix : Nat)
    (radixWord : base (slots (.inl 0)) = word₀ radix)
    (digitWords : ∀ i : Fin (exponent + 1), base (slots (.inr i)) = word₀ (digits i.val))
    (clean : MHorner.Clean slots base) (fldEmpty : base (slots (.inl 3)) = [])
    (env : σ) (reg₀ : Option Bool) :
    (advance (TM2.step prog))^[steps radix exponent]
      (some ⟨some (lbls (.inl .start)), ((env, ()), reg₀), base⟩) =
      some ⟨exit, ((env, ()), none),
        Function.update base out₀ ((word₀ (radix ^ exponent)).reverse ++ base out₀)⟩ := by
  have horner := MHorner.hornerTrace slots (fun x => lbls (.inl x))
    (some (lbls (.inr ()))) prog (fun x => atLbls (.inl x)) base radix digits
    radixWord digitWords clean env reg₀
  rw [value_eq] at horner
  let after := MHorner.resTps slots base (radix ^ exponent)
  have hout : after (slots (.inl 3)) = word₀ (radix ^ exponent) := by
    dsimp only [after]
    rw [MHorner.resTps_out, fldEmpty, List.append_nil]
  have hacc : after out₀ = base out₀ :=
    MHorner.resTps_other slots base (radix ^ exponent) out₀ (outside _)
  have emit := xferAt_fromTps (Γ := fun _ : K => Bool)
    (slots (.inl 3)) out₀ (Ne.symm (outside _)) id false (lbls (.inr ())) exit
    prog (atLbls (.inr ())) after (env, ()) none
  rw [hout, hacc, List.map_id, word_length] at emit
  have tps_eq : tpsAt (slots (.inl 3)) out₀ after []
      ((word₀ (radix ^ exponent)).reverse ++ base out₀) =
      Function.update base out₀ ((word₀ (radix ^ exponent)).reverse ++ base out₀) := by
    funext k
    by_cases h1 : k = out₀
    · subst k; simp [tpsAt]
    · by_cases h2 : k = slots (.inl 3)
      · subst k; simp [tpsAt, h1, fldEmpty]
      · simp [tpsAt, after, MHorner.resTps, h1, h2]
  rw [tps_eq] at emit
  rw [show steps radix exponent = (radix ^ exponent + 2) +
    MHorner.steps radix digits (exponent + 1) by unfold steps; omega,
    Function.iterate_add_apply, horner]
  exact emit
noncomputable def timePolynomial (exponent : Nat) : Polynomial Nat :=
  MHorner.timePolynomial (exponent + 1) +
    (Polynomial.X + 1) ^ exponent + 2
theorem cost_le (radix exponent mag : Nat) (bounded : radix ≤ mag)
    (positive : 1 ≤ mag) : steps radix exponent ≤ (timePolynomial exponent).eval mag := by
  have digitBound : ∀ i, i < exponent + 1 → digits i ≤ mag := by
    intro i hi; unfold digits; split <;> omega
  have h := MHorner.cost_le_timePolynomial radix digits (exponent + 1) mag bounded digitBound
  have hp : radix ^ exponent ≤ (mag + 1) ^ exponent :=
    Nat.pow_le_pow_left (by omega) _
  simp only [timePolynomial, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  unfold steps
  omega
end MCG.Explicit.MProdPower
end OAI
end
section
namespace OAI
namespace MCG.Fdns.Cpx.MInitHdrs
open Turing
open Red.MXfer
open Red.MSubstitution
open MCopy
variable {K Λ σ : Type} [DecidableEq K]
abbrev Alph (_ : K) := Bool
theorem literalTrace (out₀ : K) (word : List Bool) (lbl : Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atLbl : prog lbl = pushWord out₀ word (exitAt out₀ exit))
    (base : K → List Bool) (env : σ) (reg₀ : Option Bool) :
    (MCompos.advance (TM2.step prog))^[1]
      (some ⟨some lbl, (env, reg₀), base⟩) =
      some ⟨exit, (env, reg₀),
        Function.update base out₀ (word.reverse ++ base out₀)⟩ := by
  simp only [Function.iterate_one, MCompos.advance_some]
  change some (TM2.stepAux (prog lbl) _ _) = _
  rw [atLbl, stepAux_pushWord]
  cases exit <;> rfl
end MCG.Fdns.Cpx.MInitHdrs
namespace MCG.Explicit.MProdSeed
open Turing
open MCG.Fdns.Cpx
open MCompos
open MCG.Red.MXfer
open MCG.Red.MSubstitution
variable {K Λ σ : Type} [DecidableEq K]
abbrev Cmd (K : Type) := K × List Bool
abbrev LocalLbl (_ : Cmd K) := Unit
abbrev Lbl (cmds : List (Cmd K)) := MFinSequence.Lbl LocalLbl cmds
def entry (cmds : List (Cmd K)) (lbls : Lbl cmds → Λ) (exit : Option Λ) : Option Λ :=
  MFinSequence.entry LocalLbl (fun _ => ()) cmds lbls exit
def localInstr (cmd : Cmd K) (_ : Unit → Λ) (exit : Option Λ) (_ : Unit) :
    TM2.Stmt (fun _ : K => Bool) Λ (σ × Option Bool) :=
  pushWord cmd.1 cmd.2.reverse (exitAt cmd.1 exit)
def instr (cmds : List (Cmd K)) (lbls : Lbl cmds → Λ) (exit : Option Λ) :
    Lbl cmds → TM2.Stmt (fun _ : K => Bool) Λ (σ × Option Bool) :=
  MFinSequence.instr LocalLbl (fun _ => ()) localInstr cmds lbls exit
def res (cmd : Cmd K) (base : K → List Bool) : K → List Bool :=
  Function.update base cmd.1 (cmd.2 ++ base cmd.1)
def finalTps (cmds : List (Cmd K)) (base : K → List Bool) : K → List Bool :=
  MFinSequence.resOf res cmds base
@[simp] theorem sequence_cost (cmds : List (Cmd K)) (base : K → List Bool) :
    MFinSequence.steps res (fun _ _ => 1) cmds base = cmds.length := by
  induction cmds generalizing base with
  | nil => rfl
  | cons cmd cmds ih =>
    simp only [MFinSequence.steps, ih, List.length_cons]
    omega
theorem seedTrace (cmds : List (Cmd K)) (lbls : Lbl cmds → Λ) (exit : Option Λ)
    (prog : Λ → TM2.Stmt (fun _ : K => Bool) Λ (σ × Option Bool))
    (atLbls : ∀ l, prog (lbls l) = instr cmds lbls exit l)
    (base : K → List Bool) (env : σ) (reg₀ : Option Bool) :
    (advance (TM2.step prog))^[cmds.length]
      (some ⟨entry cmds lbls exit, (env, reg₀), base⟩) =
      some ⟨exit, (env, reg₀), finalTps cmds base⟩ := by
  have h := MFinSequence.trace LocalLbl (fun _ => ()) localInstr
    res (fun _ _ => 1) prog (fun _ => True) (fun _ => (env, reg₀)) id cmds
    (by intros; trivial)
    (by
      intro cmd hc localLbls localExit atLocal tps ht
      have h := MInitHdrs.literalTrace cmd.1 cmd.2.reverse
        (localLbls ()) localExit prog (atLocal ()) tps env reg₀
      simpa only [List.reverse_reverse, id_eq, res] using h)
    lbls exit atLbls base trivial
  simpa only [sequence_cost, entry, finalTps, id_eq] using h
theorem finalTps_frame (cmds : List (Cmd K)) (base : K → List Bool)
    (k : K) (outside : ∀ cmd ∈ cmds, k ≠ cmd.1) :
    finalTps cmds base k = base k := by
  induction cmds generalizing base with
  | nil => rfl
  | cons cmd cmds ih =>
    change finalTps cmds (res cmd base) k = base k
    rw [ih _ (fun c hc => outside c (by simp [hc]))]
    exact Function.update_of_ne (outside cmd (by simp)) _ _
theorem finalTps_fld (cmds : List (Cmd K))
    (nodup : (cmds.map Prod.fst).Nodup) (base : K → List Bool)
    (cmd : Cmd K) (member : cmd ∈ cmds) :
    finalTps cmds base cmd.1 = cmd.2 ++ base cmd.1 := by
  induction cmds generalizing base with
  | nil => simp at member
  | cons first rest ih =>
    simp only [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp member with rfl | member
    · change finalTps rest (res cmd base) cmd.1 = _
      rw [finalTps_frame rest _ cmd.1]
      · simp [res]
      · intro c hc he
        exact nodup.1 (List.mem_map.mpr ⟨c, hc, he.symm⟩)
    · have ne : cmd.1 ≠ first.1 := by
        intro h
        exact nodup.1 (List.mem_map.mpr ⟨cmd, member, h⟩)
      change finalTps rest (res first base) cmd.1 = _
      rw [ih nodup.2 _ member, res, Function.update_of_ne ne]
end MCG.Explicit.MProdSeed
namespace MCG.Fdns.Cpx.MOdoInit
open Turing
inductive Tape (k : Nat)
  | radix | tmp | cur (j : Fin k) | rem (j : Fin k)
  deriving DecidableEq, Fintype
inductive Lbl (k : Nat)
  | seed (j : Fin k) | copyOut (j : Fin k) | copyBack (j : Fin k) | trim (j : Fin k)
  | done
  deriving DecidableEq, Fintype
variable {k : Nat} {K Λ σ : Type} [DecidableEq K]
def lblAt (lbls : Lbl k → Λ) (r : Nat) : Λ :=
  if h : r < k then lbls (.seed ⟨r,h⟩) else lbls .done
def stment (tape : Tape k → K) (lbls : Lbl k → Λ) (exit : Option Λ) :
    Lbl k → TM2.Stmt (fun _ : K => Bool) Λ (σ × Option Bool)
  | .seed j => .push (tape (.cur j)) (fun _ => false)
      (.goto (fun _ => lbls (.copyOut j)))
  | .copyOut j => Red.MXfer.loopAt (tape .radix) (tape .tmp)
      id false (lbls (.copyOut j)) (some (lbls (.copyBack j)))
  | .copyBack j => MCopy.forkLoop (tape .tmp) (tape .radix) (tape (.rem j))
      false (lbls (.copyBack j)) (some (lbls (.trim j)))
  | .trim j => .pop (tape (.rem j)) (fun st₀ _ => st₀)
      (.goto (fun _ => lblAt lbls (j.val+1)))
  | .done => .load (fun st₀ => (st₀.1,none))
      (Red.MXfer.exitAt (tape .radix) exit)
def digitOut (tape : Tape k → K) (j : Fin k) (m : Nat) (base : K → List Bool) :
    K → List Bool :=
  Function.update (Function.update base (tape (.cur j)) (word₀ 0))
    (tape (.rem j)) (word₀ (m-1))
theorem digitOut_frame (tape : Tape k → K) (j : Fin k) (m : Nat)
    (base : K → List Bool) (p : K) (hc : p ≠ tape (.cur j))
    (hr : p ≠ tape (.rem j)) : digitOut tape j m base p = base p := by
  simp [digitOut,hc,hr]
variable (tape : Tape k → K) (dist : Function.Injective tape)
  (lbls : Lbl k → Λ) (exit : Option Λ)
  (prog : Λ → TM2.Stmt (fun _ : K => Bool) Λ (σ × Option Bool))
  (atProg : ∀l, prog (lbls l) = stment tape lbls exit l)
def digitInTime (j : Fin k) (m : Nat) (hm : 0 < m) (base : K → List Bool)
    (hradix : base (tape .radix) = word₀ m)
    (hcur : base (tape (.cur j)) = [])
    (hrem₀ : base (tape (.rem j)) = [])
    (htmp : base (tape .tmp) = []) (env : σ) :
    StateTransition.EvalsToInTime (TM2.step prog)
      ⟨some (lbls (.seed j)),(env,none),base⟩
      (some ⟨some (lblAt lbls (j.val+1)),(env,none),digitOut tape j m base⟩)
      (2*m+6) := by
  have hrc : tape .radix ≠ tape (.cur j) := dist.ne (by simp)
  have hrr : tape .radix ≠ tape (.rem j) := dist.ne (by simp)
  have hrs : tape .radix ≠ tape .tmp := dist.ne (by simp)
  have hsc : tape .tmp ≠ tape (.cur j) := dist.ne (by simp)
  have hrsc : tape (.rem j) ≠ tape .tmp := dist.ne (by simp)
  have hrcc : tape (.rem j) ≠ tape (.cur j) := dist.ne (by simp)
  let seeded := Function.update base (tape (.cur j)) (word₀ 0)
  have seedRun : StateTransition.EvalsToInTime (TM2.step prog)
      ⟨some (lbls (.seed j)),(env,none),base⟩
      (some ⟨some (lbls (.copyOut j)),(env,none),seeded⟩) 1 := by
    refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_refl _ }
    change some (TM2.stepAux (prog (lbls (.seed j))) (env,none) base) = _
    rw [atProg]
    simp [stment,TM2.stepAux,seeded,hcur,word₀]
  have copiedRun := MCopy.copyInTime (tape .radix) (tape (.rem j)) (tape .tmp)
    hrr hrs hrsc false (lbls (.copyOut j)) (lbls (.copyBack j))
    (some (lbls (.trim j))) prog (atProg (.copyOut j)) (atProg (.copyBack j))
    seeded (by simpa [seeded,hsc] using htmp) env none
  let copied := Function.update seeded (tape (.rem j)) (word₀ m)
  have he : Function.update seeded (tape (.rem j))
      (seeded (tape .radix) ++ seeded (tape (.rem j))) = copied := by
    simp [copied,seeded,hradix,hrem₀,hrc,hrcc]
  rw [he] at copiedRun
  have trimRun : StateTransition.EvalsToInTime (TM2.step prog)
      ⟨some (lbls (.trim j)),(env,none),copied⟩
      (some ⟨some (lblAt lbls (j.val+1)),(env,none),digitOut tape j m base⟩) 1 := by
    refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_refl _ }
    change some (TM2.stepAux (prog (lbls (.trim j))) (env,none) copied) = _
    have hm' : m = (m-1)+1 := by omega
    have tail : (word₀ m).tail = word₀ (m-1) := by
      conv_lhs => rw [hm']
      simp [word₀,List.replicate_succ]
    rw [atProg]
    simp [stment,TM2.stepAux,copied,seeded,digitOut,tail]
  have joined := StateTransition.EvalsToInTime.trans (TM2.step prog) _ _ _ _ _
    (StateTransition.EvalsToInTime.trans (TM2.step prog) _ _ _ _ _ seedRun copiedRun) trimRun
  refine { steps := joined.steps, evals_in_steps := joined.evals_in_steps, steps_le_m := ?_ }
  apply Nat.le_trans joined.steps_le_m
  have hs : seeded (tape .radix) = word₀ m := by simpa [seeded,hrc] using hradix
  rw [hs,word_length]
  omega
def stageTps (tape : Tape k → K) (m : Nat) (base : K → List Bool) : Nat → K → List Bool
  | 0 => base
  | r+1 => if h : r < k then digitOut tape ⟨r,h⟩ m (stageTps tape m base r)
      else stageTps tape m base r
theorem stageTps_frame (m : Nat) (base : K → List Bool) (r : Nat)
    (p : K) (hc : ∀j, p ≠ tape (.cur j)) (hr : ∀j, p ≠ tape (.rem j)) :
    stageTps tape m base r p = base p := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [stageTps]
    split
    · rw [digitOut_frame _ _ _ _ _ (hc _) (hr _),ih]
    · exact ih
include dist in
theorem stageTps_cur (m : Nat) (base : K → List Bool) (r : Nat) (j : Fin k) :
    stageTps tape m base r (tape (.cur j)) =
      if j.val < r then word₀ 0 else base (tape (.cur j)) := by
  induction r with
  | zero => simp [stageTps]
  | succ r ih =>
    simp only [stageTps]
    split
    next hr =>
      by_cases hj : j = (⟨r,hr⟩ : Fin k)
      · subst j; simp [digitOut,dist.eq_iff]
      · rw [digitOut_frame _ _ _ _ _
          (dist.ne (by simpa using hj)) (dist.ne (by simp)),ih]
        have hval : j.val ≠ r := by intro h; apply hj; exact Fin.ext h
        have he : j.val < r+1 ↔ j.val < r := by omega
        simp only [he]
    next hr =>
      rw [ih]
      have hjr : j.val < r := by omega
      have hjr' : j.val < r+1 := by omega
      simp only [hjr,hjr',ite_true]
include dist in
theorem stageTps_rem (m : Nat) (base : K → List Bool) (r : Nat) (j : Fin k) :
    stageTps tape m base r (tape (.rem j)) =
      if j.val < r then word₀ (m-1) else base (tape (.rem j)) := by
  induction r with
  | zero => simp [stageTps]
  | succ r ih =>
    simp only [stageTps]
    split
    next hr =>
      by_cases hj : j = (⟨r,hr⟩ : Fin k)
      · subst j; simp [digitOut]
      · rw [digitOut_frame _ _ _ _ _
          (dist.ne (by simp)) (dist.ne (by simpa using hj)),ih]
        have hval : j.val ≠ r := by intro h; apply hj; exact Fin.ext h
        have he : j.val < r+1 ↔ j.val < r := by omega
        simp only [he]
    next hr =>
      rw [ih]
      have hjr : j.val < r := by omega
      have hjr' : j.val < r+1 := by omega
      simp only [hjr,hjr',ite_true]
def prefixInTime (m : Nat) (hm : 0 < m) (base : K → List Bool)
    (hradix : base (tape .radix) = word₀ m)
    (hcur : ∀j, base (tape (.cur j)) = [])
    (hrem₀ : ∀j, base (tape (.rem j)) = [])
    (htmp : base (tape .tmp) = []) (env : σ) (r : Nat) (hr : r ≤ k) :
    StateTransition.EvalsToInTime (TM2.step prog)
      ⟨some (lblAt lbls 0),(env,none),base⟩
      (some ⟨some (lblAt lbls r),(env,none),stageTps tape m base r⟩)
      (r*(2*m+6)) := by
  induction r with
  | zero => exact { steps := 0, evals_in_steps := rfl, steps_le_m := by omega }
  | succ r ih =>
    have hrk : r < k := by omega
    let j : Fin k := ⟨r,hrk⟩
    let before := stageTps tape m base r
    have one := digitInTime tape dist lbls exit prog atProg j m hm before
      (by dsimp only [before]; rw [stageTps_frame tape _ _ _ _
          (fun _ => dist.ne (by simp)) (fun _ => dist.ne (by simp))]; exact hradix)
      (by simp [before,stageTps_cur tape dist,j,hcur])
      (by simp [before,stageTps_rem tape dist,j,hrem₀])
      (by dsimp only [before]; rw [stageTps_frame tape _ _ _ _
          (fun _ => dist.ne (by simp)) (fun _ => dist.ne (by simp))]; exact htmp)
      env
    have one' : StateTransition.EvalsToInTime (TM2.step prog)
        ⟨some (lblAt lbls r),(env,none),before⟩
        (some ⟨some (lblAt lbls (r+1)),(env,none),stageTps tape m base (r+1)⟩)
        (2*m+6) := by
      simpa only [lblAt,dite_eq_left hrk,j,stageTps,before] using one
    have joined := StateTransition.EvalsToInTime.trans (TM2.step prog) _ _ _ _ _
      (ih (by omega)) one'
    simpa only [Nat.add_mul,Nat.one_mul,Nat.add_comm] using joined
def initizeInTime (m : Nat) (hm : 0 < m) (base : K → List Bool)
    (hradix : base (tape .radix) = word₀ m)
    (hcur : ∀j, base (tape (.cur j)) = [])
    (hrem₀ : ∀j, base (tape (.rem j)) = [])
    (htmp : base (tape .tmp) = []) (env : σ) :
    StateTransition.EvalsToInTime (TM2.step prog)
      ⟨some (lblAt lbls 0),(env,none),base⟩
      (some ⟨exit,(env,none),stageTps tape m base k⟩)
      (k*(2*m+6)+1) := by
  have initizedPrefix := prefixInTime tape dist lbls exit prog atProg m hm base
    hradix hcur hrem₀ htmp env k (le_refl _)
  have doneRun : StateTransition.EvalsToInTime (TM2.step prog)
      ⟨some (lblAt lbls k),(env,none),stageTps tape m base k⟩
      (some ⟨exit,(env,none),stageTps tape m base k⟩) 1 := by
    refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_refl _ }
    change some (TM2.stepAux (prog (lblAt lbls k)) (env,none) _) = _
    simp only [lblAt,Nat.lt_irrefl,↓reduceDIte]
    rw [atProg]
    cases exit <;> rfl
  simpa only [Nat.add_comm] using
    StateTransition.EvalsToInTime.trans (TM2.step prog) _ _ _ _ _ initizedPrefix doneRun
include dist in
theorem out_cur (m : Nat) (base : K → List Bool) (j : Fin k) :
    stageTps tape m base k (tape (.cur j)) = word₀ 0 := by
  rw [stageTps_cur tape dist]
  exact ite_eq_left j.isLt
include dist in
theorem out_rem (m : Nat) (base : K → List Bool) (j : Fin k) :
    stageTps tape m base k (tape (.rem j)) = word₀ (m-1) := by
  rw [stageTps_rem tape dist]
  exact ite_eq_left j.isLt
end MCG.Fdns.Cpx.MOdoInit
end OAI
end
section
namespace OAI
namespace MCG.Fdns.Hastad.SrcCtxLoad
open Turing MCG.Fdns.Cpx
open MCompos
inductive Tape (u : Nat) (Extra : Type)
  | formula | index | work | tmp | copyTmp
  | cur (coordinate : Fin u) | rem (coordinate : Fin u)
  | field (coordinate : Fin u) (slot : Fin 6)
  | extra (value : Extra)
  deriving DecidableEq, Fintype
variable {u : Nat} {Extra : Type}
variable [DecidableEq Extra]
variable [Fintype Extra]
end MCG.Fdns.Hastad.SrcCtxLoad
noncomputable section
namespace MCG.Fdns.Hastad
open scoped BigOperators
open Finset
end MCG.Fdns.Hastad
end
end OAI
end
section
namespace OAI
namespace MCG.Fdns.Cpx.MTupleOdo
open Turing
open Red.MXfer
variable {K Λ σ : Type} [DecidableEq K]
abbrev Alph (_ : K) := Bool
abbrev digitTps (cur rem : K) (base : K → List Bool) (d r : ℕ)
    (curSuf remSuf : List Bool) : K → List Bool :=
  MUnAddAt.UnTps cur rem base d r curSuf remSuf
def increment (cur rem : K) (doneLbl resetLbl : Λ) :
    TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool) :=
  .peek rem (fun st₀ head => (st₀.1, head))
    (.branch (fun st₀ => st₀.2.getD false)
      (.pop rem (fun st₀ _ => (st₀.1, none))
        (.push cur (fun _ => true) (.goto fun _ => doneLbl)))
      (.load (fun st₀ => (st₀.1, none)) (.goto fun _ => resetLbl)))
def reset (cur rem : K) (resetLbl carryLbl : Λ) :
    TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool) :=
  MUnAddAt.loop cur rem resetLbl (some carryLbl)
private theorem update_cur_inline_MTupleOdo (cur rem : K) (dist : cur ≠ rem)
    (base : K → List Bool) (inp out₀ repl : List Bool) :
    Function.update (tpsAt cur rem base inp out₀) cur repl =
      tpsAt cur rem base repl out₀ := by
  funext k
  by_cases hc : k = cur
  · subst k; simp [tpsAt, dist]
  · by_cases hr : k = rem
    · subst k; simp [tpsAt, Ne.symm dist]
    · simp [tpsAt, hc, hr]
private theorem update_rem_inline_MTupleOdo (cur rem : K)
    (base : K → List Bool) (inp out₀ repl : List Bool) :
    Function.update (tpsAt cur rem base inp out₀) rem repl =
      tpsAt cur rem base inp repl := by
  simp [tpsAt]
theorem stepAux_increment_succ (cur rem : K) (dist : cur ≠ rem)
    (doneLbl resetLbl : Λ) (base : K → List Bool) (d r : ℕ)
    (curSuf remSuf : List Bool) (env : σ) (reg₀ : Option Bool) :
    TM2.stepAux (increment cur rem doneLbl resetLbl) (env, reg₀)
      (digitTps cur rem base d (r + 1) curSuf remSuf) =
      ⟨some doneLbl, (env, none),
        digitTps cur rem base (d + 1) r curSuf remSuf⟩ := by
  simp [increment, TM2.stepAux, digitTps, MUnAddAt.UnTps,
    dist, word₀, List.replicate_succ, update_cur_inline_MTupleOdo, update_rem_inline_MTupleOdo]
theorem stepAux_increment_zero (cur rem : K) (dist : cur ≠ rem)
    (doneLbl resetLbl : Λ) (base : K → List Bool) (d : ℕ)
    (curSuf remSuf : List Bool) (env : σ) (reg₀ : Option Bool) :
    TM2.stepAux (increment cur rem doneLbl resetLbl) (env, reg₀)
      (digitTps cur rem base d 0 curSuf remSuf) =
      ⟨some resetLbl, (env, none),
        digitTps cur rem base d 0 curSuf remSuf⟩ := by
  simp [increment, TM2.stepAux, digitTps, MUnAddAt.UnTps,
    dist, word₀]
theorem incrementStep_succ (cur rem : K) (dist : cur ≠ rem)
    (checkLbl doneLbl resetLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atCheck : prog checkLbl = increment cur rem doneLbl resetLbl)
    (base : K → List Bool) (d r : ℕ) (curSuf remSuf : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    TM2.step prog ⟨some checkLbl, (env, reg₀),
      digitTps cur rem base d (r + 1) curSuf remSuf⟩ =
      some ⟨some doneLbl, (env, none),
        digitTps cur rem base (d + 1) r curSuf remSuf⟩ := by
  change some (TM2.stepAux (prog checkLbl) (env, reg₀) _) = _
  rw [atCheck, stepAux_increment_succ cur rem dist]
theorem incrementStep_zero (cur rem : K) (dist : cur ≠ rem)
    (checkLbl doneLbl resetLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atCheck : prog checkLbl = increment cur rem doneLbl resetLbl)
    (base : K → List Bool) (d : ℕ) (curSuf remSuf : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    TM2.step prog ⟨some checkLbl, (env, reg₀),
      digitTps cur rem base d 0 curSuf remSuf⟩ =
      some ⟨some resetLbl, (env, none),
        digitTps cur rem base d 0 curSuf remSuf⟩ := by
  change some (TM2.stepAux (prog checkLbl) (env, reg₀) _) = _
  rw [atCheck, stepAux_increment_zero cur rem dist]
theorem resetTrace (cur rem : K) (dist : cur ≠ rem)
    (resetLbl carryLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atReset : prog resetLbl = reset cur rem resetLbl carryLbl)
    (base : K → List Bool) (d r : ℕ) (curSuf remSuf : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    (MCompos.advance (TM2.step prog))^[d + 1]
      (some ⟨some resetLbl, (env, reg₀),
        digitTps cur rem base d r curSuf remSuf⟩) =
      some ⟨some carryLbl, (env, none),
        digitTps cur rem base 0 (d + r) curSuf remSuf⟩ :=
  MUnAddAt.addTrace cur rem dist resetLbl (some carryLbl)
    prog atReset base d r curSuf remSuf env reg₀
theorem carryTrace (cur rem : K) (dist : cur ≠ rem)
    (checkLbl doneLbl resetLbl carryLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atCheck : prog checkLbl = increment cur rem doneLbl resetLbl)
    (atReset : prog resetLbl = reset cur rem resetLbl carryLbl)
    (base : K → List Bool) (d : ℕ) (curSuf remSuf : List Bool)
    (env : σ) (reg₀ : Option Bool) :
    (MCompos.advance (TM2.step prog))^[d + 2]
      (some ⟨some checkLbl, (env, reg₀),
        digitTps cur rem base d 0 curSuf remSuf⟩) =
      some ⟨some carryLbl, (env, none),
        digitTps cur rem base 0 d curSuf remSuf⟩ := by
  rw [show d + 2 = (d + 1) + 1 by omega, Function.iterate_succ_apply]
  change (MCompos.advance (TM2.step prog))^[d + 1]
    (TM2.step prog ⟨some checkLbl, (env, reg₀),
      digitTps cur rem base d 0 curSuf remSuf⟩) = _
  rw [incrementStep_zero cur rem dist checkLbl doneLbl resetLbl
    prog atCheck]
  simpa only [Nat.add_zero] using resetTrace cur rem dist resetLbl carryLbl
    prog atReset base d 0 curSuf remSuf env none
section AscendingCycle
open scoped BigOperators
def bodyCfg (cur rem : K) (bodyLbl : Λ)
    (maximum remainder : ℕ) (curSuf remSuf : List Bool)
    (env : ℕ → σ) (base : ℕ → K → List Bool) :
    TM2.Cfg (Alph (K := K)) Λ (σ × Option Bool) :=
  ⟨some bodyLbl, (env (remainder + 1), none),
    digitTps cur rem (base (remainder + 1)) (maximum - remainder)
      remainder curSuf remSuf⟩
def checkCfg (cur rem : K) (checkLbl : Λ)
    (maximum remainder : ℕ) (curSuf remSuf : List Bool)
    (env : ℕ → σ) (reg₀ : ℕ → Option Bool) (base : ℕ → K → List Bool) :
    TM2.Cfg (Alph (K := K)) Λ (σ × Option Bool) :=
  ⟨some checkLbl, (env remainder, reg₀ remainder),
    digitTps cur rem (base remainder) (maximum - remainder)
      remainder curSuf remSuf⟩
def cycleExit (cur rem : K) (exitLbl : Λ)
    (maximum : ℕ) (curSuf remSuf : List Bool)
    (env : ℕ → σ) (base : ℕ → K → List Bool) :
    TM2.Cfg (Alph (K := K)) Λ (σ × Option Bool) :=
  ⟨some exitLbl, (env 0, none),
    digitTps cur rem (base 0) 0 maximum curSuf remSuf⟩
def VisitTraces (cur rem : K) (bodyLbl checkLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (maximum count : ℕ) (curSuf remSuf : List Bool)
    (env : ℕ → σ) (reg₀ : ℕ → Option Bool) (base : ℕ → K → List Bool)
    (cost : ℕ → ℕ) : Prop :=
  ∀ r, r ≤ count → (MCompos.advance (TM2.step prog))^[cost r]
    (some (bodyCfg cur rem bodyLbl maximum r
      curSuf remSuf env base)) =
    some (checkCfg cur rem checkLbl maximum r
      curSuf remSuf env reg₀ base)
def cycleCost (cost : ℕ → ℕ) (maximum count : ℕ) : ℕ :=
  (∑ r ∈ Finset.range (count + 1), cost r) + count + maximum + 2
private theorem cycleCost_zero_inline_MTupleOdo (cost : ℕ → ℕ) (maximum : ℕ) :
    cycleCost cost maximum 0 = (maximum + 2) + cost 0 := by
  simp [cycleCost, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
private theorem cycleCost_succ_inline_MTupleOdo (cost : ℕ → ℕ) (maximum count : ℕ) :
    cycleCost cost maximum (count + 1) =
      (cycleCost cost maximum count + 1) + cost (count + 1) := by
  simp only [cycleCost, Finset.sum_range_succ]
  omega
theorem cycleTrace (cur rem : K) (dist : cur ≠ rem)
    (bodyLbl checkLbl resetLbl exitLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atCheck : prog checkLbl = increment cur rem bodyLbl resetLbl)
    (atReset : prog resetLbl = reset cur rem resetLbl exitLbl)
    (maximum count : ℕ) (hcount : count ≤ maximum)
    (curSuf remSuf : List Bool) (env : ℕ → σ)
    (reg₀ : ℕ → Option Bool) (base : ℕ → K → List Bool) (cost : ℕ → ℕ)
    (visits : VisitTraces cur rem bodyLbl checkLbl prog maximum count
      curSuf remSuf env reg₀ base cost) :
    (MCompos.advance (TM2.step prog))^[cycleCost cost maximum count]
      (some (bodyCfg cur rem bodyLbl maximum count
        curSuf remSuf env base)) =
      some (cycleExit cur rem exitLbl maximum
        curSuf remSuf env base) := by
  induction count with
  | zero =>
    rw [cycleCost_zero_inline_MTupleOdo, Function.iterate_add_apply, visits 0 (Nat.le_refl 0)]
    simpa only [checkCfg, cycleExit, Nat.sub_zero] using
      carryTrace cur rem dist checkLbl bodyLbl resetLbl exitLbl
        prog atCheck atReset (base 0) maximum curSuf remSuf
        (env 0) (reg₀ 0)
  | succ count ih =>
    rw [cycleCost_succ_inline_MTupleOdo, Function.iterate_add_apply, visits (count + 1) (Nat.le_refl _),
      Function.iterate_succ_apply]
    change (MCompos.advance (TM2.step prog))^[cycleCost cost maximum count]
      (TM2.step prog ⟨some checkLbl, (env (count + 1), reg₀ (count + 1)),
        digitTps cur rem (base (count + 1)) (maximum - (count + 1))
          (count + 1) curSuf remSuf⟩) = _
    rw [incrementStep_succ cur rem dist checkLbl bodyLbl resetLbl
      prog atCheck]
    have hnext : maximum - (count + 1) + 1 = maximum - count := by omega
    rw [hnext]
    exact ih (by omega) (fun r hr => visits r (by omega))
def ascendingCycleInTime (cur rem : K) (dist : cur ≠ rem)
    (bodyLbl checkLbl resetLbl exitLbl : Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool))
    (atCheck : prog checkLbl = increment cur rem bodyLbl resetLbl)
    (atReset : prog resetLbl = reset cur rem resetLbl exitLbl)
    (n : ℕ) (hn : 0 < n) (curSuf remSuf : List Bool)
    (env : ℕ → σ) (reg₀ : ℕ → Option Bool) (base : ℕ → K → List Bool)
    (cost : ℕ → ℕ) (B : ℕ)
    (visits : VisitTraces cur rem bodyLbl checkLbl prog (n - 1) (n - 1)
      curSuf remSuf env reg₀ base cost)
    (bodyBound : ∀ r, r < n → cost r ≤ B) :
    StateTransition.EvalsToInTime (TM2.step prog)
      (bodyCfg cur rem bodyLbl (n - 1) (n - 1)
        curSuf remSuf env base)
      (some (cycleExit cur rem exitLbl (n - 1)
        curSuf remSuf env base)) (n * (B + 2)) where
  steps := cycleCost cost (n - 1) (n - 1)
  evals_in_steps := cycleTrace cur rem dist bodyLbl checkLbl resetLbl exitLbl
    prog atCheck atReset (n - 1) (n - 1) (Nat.le_refl _) curSuf remSuf
    env reg₀ base cost visits
  steps_le_m := by
    have hsum : (∑ r ∈ Finset.range n, cost r) ≤ n * B := by
      calc
        _ ≤ ∑ _r ∈ Finset.range n, B :=
          Finset.sum_le_sum (fun r hr => bodyBound r (Finset.mem_range.mp hr))
        _ = _ := by simp
    have hn' : n - 1 + 1 = n := by omega
    simp only [cycleCost, hn', Nat.mul_add] at *
    omega
end AscendingCycle
section Order
omit [DecidableEq K]
open scoped BigOperators
def tupleOrder (n q : ℕ) : List (Fin q → Fin n) :=
  List.ofFn (finFunctionFinEquiv (m := n) (n := q)).symm
theorem tupleOrder_dimension_zero (n : ℕ) :
    tupleOrder n 0 = [fun i => Fin.elim0 i] := by
  simp only [tupleOrder, pow_zero, List.ofFn_succ, List.ofFn_zero, List.cons.injEq,
    and_true]
  funext i
  exact Fin.elim0 i
theorem tupleRank_snoc {n q : ℕ} (tail : Fin q → Fin n) (d : Fin n) :
    (finFunctionFinEquiv (Fin.snoc tail d)).val =
      (finFunctionFinEquiv tail).val + d.val * n ^ q := by
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  rfl
theorem tupleOrder_snoc (n q : ℕ) :
    tupleOrder n (q + 1) = (List.ofFn (fun d : Fin n => d)).flatMap
      (fun d => (tupleOrder n q).map (fun tail => Fin.snoc tail d)) := by
  change List.ofFn (fun rank : Fin (n ^ q * n) =>
    (finFunctionFinEquiv (m := n) (n := q + 1)).symm rank) = _
  rw [List.ofFn_mul']
  simp only [tupleOrder, List.flatMap_def, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext d
  apply congrArg List.ofFn
  funext rank
  dsimp only [Function.comp_apply]
  apply finFunctionFinEquiv.injective
  apply Fin.ext
  erw [Equiv.apply_symm_apply, tupleRank_snoc, Equiv.apply_symm_apply]
  simp [Nat.mul_comm, Nat.add_comm]
end Order
section Nested
open scoped BigOperators
structure CycleSched (K σ : Type) where
  curSuf : List Bool
  remSuf : List Bool
  env : ℕ → σ
  reg₀ : ℕ → Option Bool
  base : ℕ → K → List Bool
abbrev Cfg₀ (K Λ σ : Type) :=
  TM2.Cfg (Alph (K := K)) Λ (σ × Option Bool)
inductive NestedCycle (n : ℕ) (cur rem : ℕ → K) (bodyLbl : Λ)
    (checkLbl resetLbl : ℕ → Λ)
    (prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool)) :
    ℕ → Λ → Cfg₀ K Λ σ → Cfg₀ K Λ σ → Type where
  | leaf (exitLbl : Λ) (start finish : Cfg₀ K Λ σ) (count : ℕ)
      (atBody : start.l = some bodyLbl) (atExit : finish.l = some exitLbl)
      (run : (MCompos.advance (TM2.step prog))^[count] (some start) = some finish) :
      NestedCycle n cur rem bodyLbl checkLbl resetLbl prog
        0 exitLbl start finish
  | node (depth : ℕ) (exitLbl : Λ) (positive : 0 < n)
      (dist : cur depth ≠ rem depth)
      (atCheck : prog (checkLbl depth) =
        increment (cur depth) (rem depth) bodyLbl (resetLbl depth))
      (atReset : prog (resetLbl depth) =
        reset (cur depth) (rem depth) (resetLbl depth) exitLbl)
      (s : CycleSched K σ)
      (children : ∀ r : Fin n,
        NestedCycle n cur rem bodyLbl checkLbl resetLbl prog
          depth (checkLbl depth)
          (bodyCfg (cur depth) (rem depth) bodyLbl (n - 1) r.val
            s.curSuf s.remSuf s.env s.base)
          (checkCfg (cur depth) (rem depth) (checkLbl depth) (n - 1) r.val
            s.curSuf s.remSuf s.env s.reg₀ s.base)) :
      NestedCycle n cur rem bodyLbl checkLbl resetLbl prog
        (depth + 1) exitLbl
        (bodyCfg (cur depth) (rem depth) bodyLbl (n - 1) (n - 1)
          s.curSuf s.remSuf s.env s.base)
        (cycleExit (cur depth) (rem depth) exitLbl (n - 1)
          s.curSuf s.remSuf s.env s.base)
omit [DecidableEq K] in
def counterOverhead (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => n * (counterOverhead n q + 2)
namespace NestedCycle
variable {n : ℕ} {cur rem : ℕ → K} {bodyLbl : Λ}
  {checkLbl resetLbl : ℕ → Λ}
  {prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool)}
def steps {depth : ℕ} {exitLbl : Λ} {start finish : Cfg₀ K Λ σ}
    (tree : NestedCycle n cur rem bodyLbl checkLbl resetLbl prog
      depth exitLbl start finish) : ℕ :=
  match tree with
  | .leaf _ _ _ count _ _ _ => count
  | .node _ _ _ _ _ _ _ children =>
    cycleCost (fun r => if hr : r < n then steps (children ⟨r, hr⟩) else 0) (n - 1) (n - 1)
termination_by depth
def LeafBound (B : ℕ) {depth : ℕ} {exitLbl : Λ} {start finish : Cfg₀ K Λ σ}
    (tree : NestedCycle n cur rem bodyLbl checkLbl resetLbl prog
      depth exitLbl start finish) : Prop :=
  match tree with
  | .leaf _ _ _ count _ _ _ => count ≤ B
  | .node _ _ _ _ _ _ _ children => ∀ r, LeafBound B (children r)
termination_by depth
def reverseDigit (d : Fin n) : Fin n := ⟨n - 1 - d.val, by omega⟩
theorem trace {depth : ℕ} {exitLbl : Λ} {start finish : Cfg₀ K Λ σ}
    (tree : NestedCycle n cur rem bodyLbl checkLbl resetLbl prog
      depth exitLbl start finish) :
    (MCompos.advance (TM2.step prog))^[tree.steps] (some start) = some finish := by
  induction tree with
  | leaf exitLbl start finish count atBody atExit run => simpa only [steps] using run
  | node depth exitLbl positive dist atCheck atReset s children ih =>
    simp only [steps]
    apply cycleTrace (cur depth) (rem depth) dist bodyLbl (checkLbl depth)
      (resetLbl depth) exitLbl prog atCheck atReset (n - 1) (n - 1)
      (Nat.le_refl _) s.curSuf s.remSuf s.env s.reg₀ s.base
      (fun r => if hr : r < n then steps (children ⟨r, hr⟩) else 0)
    intro r hr
    have hlt : r < n := by omega
    simpa only [dite_eq_left hlt] using ih ⟨r, hlt⟩
theorem cost_le {depth : ℕ} {exitLbl : Λ} {start finish : Cfg₀ K Λ σ}
    (tree : NestedCycle n cur rem bodyLbl checkLbl resetLbl prog
      depth exitLbl start finish) (B : ℕ) (bounded : tree.LeafBound B) :
    tree.steps ≤ n ^ depth * B + counterOverhead n depth := by
  induction tree with
  | leaf exitLbl start finish count atBody atExit run =>
    simpa only [steps, LeafBound, counterOverhead, pow_zero, Nat.one_mul, Nat.add_zero] using bounded
  | node depth exitLbl positive dist atCheck atReset s children ih =>
    simp only [LeafBound] at bounded
    have visits : VisitTraces (cur depth) (rem depth) bodyLbl (checkLbl depth)
        prog (n - 1) (n - 1) s.curSuf s.remSuf s.env s.reg₀ s.base
        (fun r => if hr : r < n then steps (children ⟨r, hr⟩) else 0) := by
      intro r hr
      have hlt : r < n := by omega
      simpa only [dite_eq_left hlt] using (children ⟨r, hlt⟩).trace
    have bodyBound : ∀ r, r < n →
        (if hr : r < n then steps (children ⟨r, hr⟩) else 0) ≤
          n ^ depth * B + counterOverhead n depth := by
      intro r hr
      simpa only [dite_eq_left hr] using ih ⟨r, hr⟩ (bounded ⟨r, hr⟩)
    have h := (ascendingCycleInTime (cur depth) (rem depth) dist bodyLbl
      (checkLbl depth) (resetLbl depth) exitLbl prog atCheck atReset n positive
      s.curSuf s.remSuf s.env s.reg₀ s.base
      (fun r => if hr : r < n then steps (children ⟨r, hr⟩) else 0)
      (n ^ depth * B + counterOverhead n depth) visits bodyBound).steps_le_m
    change cycleCost _ (n - 1) (n - 1) ≤ _ at h
    simpa only [steps, counterOverhead, pow_succ, Nat.mul_add, Nat.add_mul,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc] using h
end NestedCycle
omit [DecidableEq K] in
theorem counterOverhead_le (n q : ℕ) (hn : 0 < n) :
    counterOverhead n q ≤ 2 * q * n ^ q := by
  induction q with
  | zero => simp [counterOverhead]
  | succ q ih =>
    have hp : 1 ≤ n ^ q := by apply Nat.one_le_pow; exact hn
    have h := Nat.mul_le_mul_left n (Nat.add_le_add_right ih 2)
    have htwo : 2 ≤ 2 * n ^ q := Nat.mul_le_mul_left 2 hp
    have hinner : 2 * q * n ^ q + 2 ≤ 2 * (q + 1) * n ^ q := by
      rw [Nat.mul_add, Nat.add_mul]
      omega
    exact h.trans (by
      simpa only [counterOverhead, pow_succ, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm] using Nat.mul_le_mul_left n hinner)
namespace NestedCycle
variable {n : ℕ} {cur rem : ℕ → K} {bodyLbl : Λ}
  {checkLbl resetLbl : ℕ → Λ}
  {prog : Λ → TM2.Stmt (Alph (K := K)) Λ (σ × Option Bool)}
theorem cost_le_power {depth : ℕ} {exitLbl : Λ} {start finish : Cfg₀ K Λ σ}
    (tree : NestedCycle n cur rem bodyLbl checkLbl resetLbl prog
      depth exitLbl start finish) (hn : 0 < n) (B : ℕ) (bounded : tree.LeafBound B) :
    tree.steps ≤ (B + 2 * depth) * n ^ depth := by
  have h := (tree.cost_le B bounded).trans
    (Nat.add_le_add_left (counterOverhead_le n depth hn) (n ^ depth * B))
  simpa only [Nat.add_mul, Nat.mul_add, Nat.mul_comm] using h
end NestedCycle
end Nested
namespace Ctl
end Ctl
end MCG.Fdns.Cpx.MTupleOdo
end OAI
end
section
namespace OAI
section
namespace MCG.Fdns.Hastad.SrcOccurrences.Enc
open MCG.Fdns.Cpx.MTupleOdo
end MCG.Fdns.Hastad.SrcOccurrences.Enc
namespace MCG.Fdns.Hastad.SrcLoopOrder
open Cpx Cpx.MTupleOdo
open MCG.Red
end MCG.Fdns.Hastad.SrcLoopOrder
end
namespace MCG.Fdns.Hastad.SrcOdoSched
open Turing Cpx MTupleOdo
open Red.MXfer
abbrev Tape := SrcCtxLoad.Tape
variable {u m : ℕ} {Extra Λ σ : Type} [DecidableEq Extra]
def curAt (acc₀ : Extra) (i : ℕ) : Tape u Extra :=
  if h : i < u then .cur ⟨i, h⟩ else .extra acc₀
def remAt (acc₀ : Extra) (i : ℕ) : Tape u Extra :=
  if h : i < u then .rem ⟨i, h⟩ else .extra acc₀
def setDigits (m : ℕ) {q : ℕ} (digits : Fin q → ℕ)
    (base : Tape u Extra → List Bool) : Tape u Extra → List Bool
  | .cur i => if h : i.val < q then word₀ (digits ⟨i.val, h⟩)
      else base (.cur i)
  | .rem i => if h : i.val < q then word₀ (m - 1 - digits ⟨i.val, h⟩)
      else base (.rem i)
  | k => base k
def setAcc (acc₀ : Extra) (base : Tape u Extra → List Bool) (bits : List Bool) :
    Tape u Extra → List Bool := Function.update base (.extra acc₀) bits
def putDigit (i : Fin u) (base : Tape u Extra → List Bool) (d r : ℕ) :
    Tape u Extra → List Bool := digitTps (.cur i) (.rem i) base d r [] []
omit [DecidableEq Extra] in
@[simp] theorem setDigits_zero (m : ℕ) (digits : Fin 0 → ℕ)
    (base : Tape u Extra → List Bool) : setDigits m digits base = base := by
  funext k
  cases k <;> simp [setDigits]
@[simp] theorem setAcc_self (a : Extra) (base : Tape u Extra → List Bool) :
    setAcc a base (base (.extra a)) = base := by
  simp [setAcc]
@[simp] theorem setAcc_setAcc (a : Extra) (base : Tape u Extra → List Bool)
    (first second : List Bool) : setAcc a (setAcc a base first) second = setAcc a base second := by
  simp [setAcc]
@[simp] theorem setAcc_apply (a : Extra) (base : Tape u Extra → List Bool) (bits : List Bool) :
    setAcc a base bits (.extra a) = bits := by simp [setAcc]
theorem setDigits_setAcc (m : ℕ) {q : ℕ} (digits : Fin q → ℕ)
    (a : Extra) (base : Tape u Extra → List Bool) (bits : List Bool) :
    setDigits m digits (setAcc a base bits) = setAcc a (setDigits m digits base) bits := by
  funext k
  cases k <;> simp [setDigits, setAcc, Function.update_apply]
@[simp] theorem putDigit_extra (i : Fin u) (base : Tape u Extra → List Bool)
    (d r : ℕ) (a : Extra) : putDigit i base d r (.extra a) = base (.extra a) := by
  simp [putDigit, digitTps, MUnAddAt.UnTps, tpsAt]
theorem putDigit_setAcc (i : Fin u) (base : Tape u Extra → List Bool)
    (d r : ℕ) (a : Extra) (bits : List Bool) :
    putDigit i (setAcc a base bits) d r = setAcc a (putDigit i base d r) bits := by
  funext k
  cases k <;> simp [putDigit, digitTps, MUnAddAt.UnTps, tpsAt,
    setAcc, Function.update_apply]
theorem setDigits_putDigit (m q : ℕ) (hq : q < u) (digits : Fin q → ℕ)
    (base : Tape u Extra → List Bool) (d r : ℕ) :
    setDigits m digits (putDigit ⟨q, hq⟩ base d r) =
      putDigit ⟨q, hq⟩ (setDigits m digits base) d r := by
  funext k
  cases k with
  | cur i =>
    by_cases hi : i.val < q
    · have hne : i ≠ ⟨q, hq⟩ := by intro h; have := congrArg Fin.val h; simp at this; omega
      simp [setDigits, putDigit, digitTps, MUnAddAt.UnTps, tpsAt, hi, hne]
    · simp [setDigits, putDigit, digitTps, MUnAddAt.UnTps, tpsAt, hi,
        Function.update_apply]
  | rem i =>
    by_cases hi : i.val < q
    · have hne : i ≠ ⟨q, hq⟩ := by intro h; have := congrArg Fin.val h; simp at this; omega
      simp [setDigits, putDigit, digitTps, MUnAddAt.UnTps, tpsAt, hi, hne]
    · simp [setDigits, putDigit, digitTps, MUnAddAt.UnTps, tpsAt, hi,
        Function.update_apply]
  | _ => simp [setDigits, putDigit, digitTps, MUnAddAt.UnTps, tpsAt]
theorem setDigits_snoc (m q : ℕ) (hq : q < u) (digits : Fin q → ℕ)
    (d : ℕ) (base : Tape u Extra → List Bool) :
    setDigits m (Fin.snoc digits d) base =
      putDigit ⟨q, hq⟩ (setDigits m digits base) d (m - 1 - d) := by
  funext k
  cases k with
  | cur i =>
    by_cases hi : i.val < q
    · have hi' : i.val < q + 1 := by omega
      have hne : i ≠ ⟨q, hq⟩ := by intro h; have := congrArg Fin.val h; simp at this; omega
      simp [setDigits, putDigit, digitTps, MUnAddAt.UnTps, tpsAt,
        hi, hi', hne, Fin.snoc]
    · by_cases he : i.val = q
      · have hie : i = ⟨q, hq⟩ := Fin.ext he
        subst i
        simp [setDigits, putDigit, digitTps, MUnAddAt.UnTps, tpsAt, Fin.snoc]
      · have hi' : ¬ i.val < q + 1 := by omega
        have hne : i ≠ ⟨q, hq⟩ := by intro h; exact he (congrArg Fin.val h)
        simp [setDigits, putDigit, digitTps, MUnAddAt.UnTps, tpsAt,
          hi, hi', hne]
  | rem i =>
    by_cases hi : i.val < q
    · have hi' : i.val < q + 1 := by omega
      have hne : i ≠ ⟨q, hq⟩ := by intro h; have := congrArg Fin.val h; simp at this; omega
      simp [setDigits, putDigit, digitTps, MUnAddAt.UnTps, tpsAt,
        hi, hi', hne, Fin.snoc]
    · by_cases he : i.val = q
      · have hie : i = ⟨q, hq⟩ := Fin.ext he
        subst i
        simp [setDigits, putDigit, digitTps, MUnAddAt.UnTps, tpsAt, Fin.snoc]
      · have hi' : ¬ i.val < q + 1 := by omega
        have hne : i ≠ ⟨q, hq⟩ := by intro h; exact he (congrArg Fin.val h)
        simp [setDigits, putDigit, digitTps, MUnAddAt.UnTps, tpsAt,
          hi, hi', hne]
  | _ => simp [setDigits, putDigit, digitTps, MUnAddAt.UnTps, tpsAt]
theorem setDigits_snoc_base (m q : ℕ) (hq : q < u) (digits : Fin q → ℕ)
    (d : ℕ) (base : Tape u Extra → List Bool) :
    setDigits m digits (putDigit ⟨q, hq⟩ base d (m - 1 - d)) =
      setDigits m (Fin.snoc digits d) base := by
  rw [setDigits_putDigit, setDigits_snoc]
def allBits {q : ℕ} (bits : (Fin q → Fin m) → List Bool) : List Bool :=
  (tupleOrder m q).flatMap bits
def blockPrefix (blocks : ℕ → List Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => blockPrefix blocks n ++ blocks n
theorem blockPrefix_eq_ofFn (blocks : ℕ → List Bool) (n : ℕ) :
    blockPrefix blocks n = (List.ofFn (fun i : Fin n => blocks i.val)).flatten := by
  induction n with
  | zero => simp [blockPrefix]
  | succ n ih =>
    rw [blockPrefix, List.ofFn_succ', List.concat_eq_append, List.flatten_append]
    simpa only [Fin.val_castSucc, Fin.val_last, List.flatten_cons,
      List.flatten_nil, List.append_nil] using congrArg (fun xs => xs ++ blocks n) ih
def blocks {q : ℕ} (bits : (Fin (q + 1) → Fin m) → List Bool) (d : ℕ) : List Bool :=
  if h : d < m then allBits (fun c => bits (Fin.snoc c ⟨d, h⟩)) else []
theorem blockPrefix_all {q : ℕ} (bits : (Fin (q + 1) → Fin m) → List Bool) :
    blockPrefix (blocks bits) m = allBits bits := by
  rw [blockPrefix_eq_ofFn]
  simp only [blocks, Fin.isLt, ↓reduceDIte, allBits, tupleOrder_snoc]
  simp only [List.flatMap_assoc, List.flatMap_map]
  simp only [List.flatMap_def, List.map_ofFn, Function.comp_def]
def cfg₀ (lbl : Λ) (canonical : σ) (tps : Tape u Extra → List Bool) :
    Cfg₀ (Tape u Extra) Λ σ := ⟨some lbl, (canonical, none), tps⟩
def BodyTrace (prog : Λ → TM2.Stmt (fun _ : Tape u Extra => Bool) Λ (σ × Option Bool))
    (bodyLbl returnLbl : Λ) (canonical : σ) (acc₀ : Extra)
    {q : ℕ} (base : Tape u Extra → List Bool)
    (bits : (Fin q → Fin m) → List Bool) (B : ℕ) : Prop :=
  ∀ c out₀, ∃ count, count ≤ B ∧ (MCompos.advance (TM2.step prog))^[count]
    (some (cfg₀ bodyLbl canonical
      (setDigits m (fun i => (c i).val) (setAcc acc₀ base out₀)))) =
    some (cfg₀ returnLbl canonical
      (setDigits m (fun i => (c i).val)
        (setAcc acc₀ base ((bits c).reverse ++ out₀))))
theorem val_snoc {q : ℕ} (c : Fin q → Fin m) (d : Fin m) :
    (fun i : Fin (q + 1) => (Fin.snoc (α := fun _ => Fin m) c d i).val) =
      Fin.snoc (fun i => (c i).val) d.val := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
theorem zeros_snoc (q : ℕ) :
    Fin.snoc (fun _ : Fin q => (0 : ℕ)) 0 = fun _ : Fin (q + 1) => 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
def initCfg (q : ℕ) (bodyLbl : Λ) (canonical : σ)
    (base : Tape u Extra → List Bool) : Cfg₀ (Tape u Extra) Λ σ :=
  cfg₀ bodyLbl canonical (setDigits m (fun _ : Fin q => 0) base)
def finalCfg {q : ℕ} (exitLbl : Λ) (canonical : σ) (acc₀ : Extra)
    (base : Tape u Extra → List Bool) (bits : (Fin q → Fin m) → List Bool) :
    Cfg₀ (Tape u Extra) Λ σ :=
  cfg₀ exitLbl canonical (setDigits m (fun _ : Fin q => 0)
    (setAcc acc₀ base ((allBits bits).reverse ++ base (.extra acc₀))))
theorem exists_sched
    (prog : Λ → TM2.Stmt (fun _ : Tape u Extra => Bool) Λ (σ × Option Bool))
    (bodyLbl : Λ) (next resetLbl : ℕ → Λ) (canonical : σ) (acc₀ : Extra)
    (positive : 0 < m) (B q : ℕ) (hq : q ≤ u)
    (base : Tape u Extra → List Bool) (bits : (Fin q → Fin m) → List Bool)
    (atCheck : ∀ i, i < q → prog (next i) =
      increment (curAt acc₀ i) (remAt acc₀ i) bodyLbl (resetLbl i))
    (atReset : ∀ i, i < q → prog (resetLbl i) =
      reset (curAt acc₀ i) (remAt acc₀ i) (resetLbl i) (next (i + 1)))
    (bodies : BodyTrace prog bodyLbl (next 0) canonical acc₀ base bits B) :
    ∃ tree : NestedCycle m (curAt acc₀) (remAt acc₀) bodyLbl
        next resetLbl prog q (next q)
        (initCfg (m := m) q bodyLbl canonical base)
        (finalCfg (next q) canonical acc₀ base bits), tree.LeafBound B := by
  classical
  induction q generalizing base with
  | zero =>
    let empty : Fin 0 → Fin m := fun i => Fin.elim0 i
    obtain ⟨count, hcount, run⟩ := bodies empty (base (.extra acc₀))
    have hrun : (MCompos.advance (TM2.step prog))^[count]
        (some (initCfg (m := m) 0 bodyLbl canonical base)) =
        some (finalCfg (next 0) canonical acc₀ base bits) := by
      simpa only [initCfg, finalCfg, allBits,
        tupleOrder_dimension_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        setDigits_zero, setAcc_self] using run
    let tree := NestedCycle.leaf (n := m) (cur := curAt acc₀)
      (rem := remAt acc₀) (bodyLbl := bodyLbl)
      (checkLbl := next) (resetLbl := resetLbl) (prog := prog)
      (next 0) (initCfg (m := m) 0 bodyLbl canonical base)
      (finalCfg (next 0) canonical acc₀ base bits) count rfl rfl hrun
    refine ⟨tree, ?_⟩
    dsimp only [tree]
    erw [NestedCycle.LeafBound]
    exact hcount
  | succ q ih =>
    have hqu : q < u := by omega
    let s : CycleSched (Tape u Extra) σ := {
      curSuf := []
      remSuf := []
      env := fun _ => canonical
      reg₀ := fun _ => none
      base := fun r => setDigits m (fun _ : Fin q => 0)
        (setAcc acc₀ base
          ((blockPrefix (blocks bits) (m - r)).reverse ++ base (.extra acc₀))) }
    have childrenExist (r : Fin m) :
        ∃ tree : NestedCycle m (curAt acc₀) (remAt acc₀) bodyLbl
            next resetLbl prog q (next q)
            (bodyCfg (curAt acc₀ q) (remAt acc₀ q)
              bodyLbl (m - 1) r.val s.curSuf s.remSuf s.env s.base)
            (checkCfg (curAt acc₀ q) (remAt acc₀ q)
              (next q) (m - 1) r.val s.curSuf s.remSuf
              s.env s.reg₀ s.base), tree.LeafBound B := by
      let d : Fin m := NestedCycle.reverseDigit r
      let childBits : (Fin q → Fin m) → List Bool := fun c => bits (Fin.snoc c d)
      let childBase := putDigit ⟨q, hqu⟩
        (setAcc acc₀ base
          ((blockPrefix (blocks bits) (m - (r.val + 1))).reverse ++ base (.extra acc₀)))
        d.val (m - 1 - d.val)
      have hrem : m - 1 - d.val = r.val := by
        dsimp [d, NestedCycle.reverseDigit]
        omega
      have hbefore : m - (r.val + 1) = d.val := by
        dsimp [d, NestedCycle.reverseDigit]
        omega
      have hafter : m - r.val = d.val + 1 := by
        dsimp [d, NestedCycle.reverseDigit]
        omega
      have hprefix : blockPrefix (blocks bits) (m - r.val) =
          blockPrefix (blocks bits) (m - (r.val + 1)) ++ allBits childBits := by
        rw [hafter, hbefore, blockPrefix]
        simp only [blocks, d.isLt, ↓reduceDIte, childBits]
      have childBodies : BodyTrace prog bodyLbl (next 0) canonical acc₀
          childBase childBits B := by
        intro c out₀
        obtain ⟨count, hcount, h⟩ := bodies (Fin.snoc c d) out₀
        refine ⟨count, hcount, ?_⟩
        simpa only [childBase, childBits, ← putDigit_setAcc,
          setAcc_setAcc, setDigits_snoc_base, ← val_snoc] using h
      have lower := ih (by omega) childBase childBits
        (fun i hi => atCheck i (by omega)) (fun i hi => atReset i (by omega))
        childBodies
      have hstart : initCfg (m := m) q bodyLbl canonical childBase =
          bodyCfg (curAt acc₀ q) (remAt acc₀ q)
            bodyLbl (m - 1) r.val s.curSuf s.remSuf s.env s.base := by
        simp only [initCfg, cfg₀, bodyCfg, s, childBase,
          curAt, remAt, hqu, ↓reduceDIte, setDigits_putDigit, hrem]
        rfl
      have hfinish : finalCfg (next q) canonical acc₀ childBase childBits =
          checkCfg (curAt acc₀ q) (remAt acc₀ q)
            (next q) (m - 1) r.val s.curSuf s.remSuf
            s.env s.reg₀ s.base := by
        simp only [finalCfg, cfg₀, checkCfg, s, childBase,
          curAt, remAt, hqu, ↓reduceDIte, putDigit_extra, setAcc_apply,
          ← putDigit_setAcc, setAcc_setAcc, setDigits_putDigit, hrem, hprefix,
          List.reverse_append, List.append_assoc]
        rfl
      rw [hstart, hfinish] at lower
      exact lower
    let children := fun r : Fin m => Classical.choose (childrenExist r)
    let tree := NestedCycle.node q (next (q + 1)) positive
      (by simp [curAt, remAt, hqu])
      (atCheck q (by omega)) (atReset q (by omega)) s children
    have hbounded : tree.LeafBound B := by
      simp only [tree, NestedCycle.LeafBound]
      intro r
      exact Classical.choose_spec (childrenExist r)
    have hstart : bodyCfg (curAt acc₀ q) (remAt acc₀ q)
        bodyLbl (m - 1) (m - 1) s.curSuf s.remSuf s.env s.base =
        initCfg (m := m) (q + 1) bodyLbl canonical base := by
      have hm : m - 1 + 1 = m := by omega
      simp only [bodyCfg, initCfg, cfg₀, s,
        curAt, remAt, hqu, ↓reduceDIte, Nat.sub_self, hm,
        blockPrefix, List.reverse_nil, List.nil_append, setAcc_self]
      rw [← zeros_snoc q, setDigits_snoc m q hqu]
      rfl
    have hfinish : cycleExit (curAt acc₀ q) (remAt acc₀ q)
        (next (q + 1)) (m - 1) s.curSuf s.remSuf s.env s.base =
        finalCfg (next (q + 1)) canonical acc₀ base bits := by
      simp only [cycleExit, finalCfg, cfg₀, s, curAt, remAt,
        hqu, ↓reduceDIte, Nat.sub_zero, blockPrefix_all]
      rw [← zeros_snoc q, setDigits_snoc m q hqu]
      rfl
    have res := (show ∃ t : NestedCycle m (curAt acc₀) (remAt acc₀)
        bodyLbl next resetLbl prog (q + 1) (next (q + 1))
        (bodyCfg (curAt acc₀ q) (remAt acc₀ q)
          bodyLbl (m - 1) (m - 1) s.curSuf s.remSuf s.env s.base)
        (cycleExit (curAt acc₀ q) (remAt acc₀ q)
          (next (q + 1)) (m - 1) s.curSuf s.remSuf s.env s.base),
        t.LeafBound B from ⟨tree, hbounded⟩)
    rw [hstart, hfinish] at res
    exact res
theorem traversalInTime
    (prog : Λ → TM2.Stmt (fun _ : Tape u Extra => Bool) Λ (σ × Option Bool))
    (bodyLbl : Λ) (next resetLbl : ℕ → Λ) (canonical : σ) (acc₀ : Extra)
    (positive : 0 < m) (B : ℕ) (base : Tape u Extra → List Bool)
    (bits : (Fin u → Fin m) → List Bool)
    (atCheck : ∀ i, i < u → prog (next i) =
      increment (curAt acc₀ i) (remAt acc₀ i) bodyLbl (resetLbl i))
    (atReset : ∀ i, i < u → prog (resetLbl i) =
      reset (curAt acc₀ i) (remAt acc₀ i) (resetLbl i) (next (i + 1)))
    (bodies : BodyTrace prog bodyLbl (next 0) canonical acc₀ base bits B) :
    Nonempty (StateTransition.EvalsToInTime (TM2.step prog)
      (initCfg (m := m) u bodyLbl canonical base)
      (some (finalCfg (next u) canonical acc₀ base bits))
      ((B + 2 * u) * m ^ u)) := by
  obtain ⟨tree, ht⟩ := exists_sched prog bodyLbl next resetLbl canonical acc₀
    positive B u (Nat.le_refl _) base bits atCheck atReset bodies
  exact ⟨{
    steps := tree.steps
    evals_in_steps := tree.trace
    steps_le_m := tree.cost_le_power positive B ht }⟩
end MCG.Fdns.Hastad.SrcOdoSched
end OAI
end
section
namespace OAI
namespace MCG.Explicit.MProdProg
open Turing
open MCG.Fdns
open Cpx Hastad
open MCG.Red.MXfer
abbrev Extra (t : Nat) := Fin 10 ⊕ Fin (t + 1)
abbrev Tape (t : Nat) := SrcCtxLoad.Tape t (Extra t)
abbrev St := MHorner.St Unit
def aux (t : Nat) (i : Fin 10) : Tape t := .extra (.inl i)
def constDigit (t : Nat) (i : Fin (t + 1)) : Tape t := .extra (.inr i)
def acc₀ (t : Nat) : Tape t := aux t 6
def out₀ (t : Nat) : Tape t := aux t 9
def rowRole (t : Nat) : MProdRow.Layout t → Tape t
  | .inl (.inl (.inl 0)) => .formula
  | .inl (.inl (.inl 1)) => .index
  | .inl (.inl (.inl 2)) => .work
  | .inl (.inl (.inl 3)) => .tmp
  | .inl (.inl (.inr (.inl i))) => .cur i
  | .inl (.inl (.inr (.inr i))) => .field i 0
  | .inl (.inr i) => aux t (Fin.castLE (by omega) i)
  | .inr _ => aux t 7
private def decodeRow_inline_MProdProg (t : Nat) : Tape t → Option (MProdRow.Layout t)
  | .formula => some (.inl (.inl (.inl 0)))
  | .index => some (.inl (.inl (.inl 1)))
  | .work => some (.inl (.inl (.inl 2)))
  | .tmp => some (.inl (.inl (.inl 3)))
  | .cur i => some (.inl (.inl (.inr (.inl i))))
  | .field i s => if s = 0 then some (.inl (.inl (.inr (.inr i)))) else none
  | .extra (.inl i) => if h : i.val < 7 then some (.inl (.inr ⟨i.val, h⟩))
      else if i = 7 then some (.inr ()) else none
  | _ => none
private theorem decodeRow_role_inline_MProdProg (t : Nat) (i : MProdRow.Layout t) :
    decodeRow_inline_MProdProg t (rowRole t i) = some i := by
  rcases i with (((i | (i | i)) | i) | i)
  · fin_cases i <;> rfl
  · rfl
  · simp [decodeRow_inline_MProdProg, rowRole]
  · simp [rowRole, aux, decodeRow_inline_MProdProg, i.isLt]
  · cases i; rfl
def rowSlots (t : Nat) : MProdRow.Layout t ↪ Tape t where
  toFun := rowRole t
  inj' := by
    intro a b h
    have d := congrArg (decodeRow_inline_MProdProg t) h
    exact Option.some.inj (by simpa only [decodeRow_role_inline_MProdProg] using d)
def powerRole (t : Nat) (edgeCount : Bool) : MHorner.Layout (t + 1) → Tape t
  | .inl 0 => aux t (if edgeCount then 8 else 0)
  | .inl 1 => aux t 1
  | .inl 2 => aux t 2
  | .inl 3 => aux t 5
  | .inl 4 => aux t 3
  | .inl 5 => aux t 4
  | .inr i => constDigit t i
theorem powerRole_injective (t : Nat) (edgeCount : Bool) : Function.Injective (powerRole t edgeCount) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => fin_cases a <;> fin_cases b <;> cases edgeCount <;> simp_all [powerRole, aux]
    | inr b => fin_cases a <;> cases edgeCount <;> simp [powerRole, aux, constDigit] at h
  | inr a =>
    cases b with
    | inl b => fin_cases b <;> cases edgeCount <;> simp [powerRole, aux, constDigit] at h
    | inr b => simpa [powerRole, constDigit] using h
def powerSlots (t : Nat) (edgeCount : Bool) : MHorner.Layout (t + 1) ↪ Tape t :=
  ⟨powerRole t edgeCount, powerRole_injective t edgeCount⟩
def initRole (t : Nat) : MOdoInit.Tape t → Tape t
  | .radix => aux t 8
  | .tmp => .copyTmp
  | .cur i => .cur i
  | .rem i => .rem i
theorem initRole_injective (t : Nat) : Function.Injective (initRole t) := by
  intro a b h
  cases a <;> cases b <;> simp_all [initRole, aux]
def seedCmds (t : Nat) : List (MProdSeed.Cmd (Tape t)) :=
  List.ofFn (fun i : Fin (t + 1) => (constDigit t i, word₀ (MProdPower.digits i.val)))
noncomputable def clearKeys (t : Nat) : List (Tape t) :=
  Finset.univ.toList.filter (fun k => decide (k ≠ acc₀ t ∧ k ≠ out₀ t))
@[simp] theorem mem_clearKeys (t : Nat) (k : Tape t) :
    k ∈ clearKeys t ↔ k ≠ acc₀ t ∧ k ≠ out₀ t := by
  simp [clearKeys]
noncomputable section
open Classical
inductive Lbl (q t : Nat)
  | hdrStart (i : Fin 3)
  | hdrRead (i : Fin 3)
  | seedStart
  | seed (inner : MProdSeed.Lbl (seedCmds t))
  | power (edgeCount : Bool) (inner : MProdPower.Lbl t)
  | AlphHdr
  | initize (inner : MOdoInit.Lbl t)
  | row (inner : MProdRow.Lbl (rowSlots t) (ProdMSemantics.cmds q t))
  | check (i : Fin t)
  | reset (i : Fin t)
  | finishStart
  | finish (inner : SrcRtFinish.Lbl (clearKeys t))
  deriving DecidableEq, Fintype
def hdrDst (t : Nat) : Fin 3 → Tape t
  | 0 => aux t 0
  | 1 => aux t 7
  | 2 => aux t 8
def rowMain (q t : Nat) : Lbl q t :=
  .row (.inl (MProdRow.localMain (rowSlots t) (ProdMSemantics.srcCmd t)))
def nextCheck (q t i : Nat) : Lbl q t := if h : i < t then .check ⟨i, h⟩ else .finishStart
def resetAt (q t i : Nat) : Lbl q t := if h : i < t then .reset ⟨i, h⟩ else .finishStart
def hdrNext (q t : Nat) (i : Fin 3) : Lbl q t :=
  if h : i.val + 1 < 3 then .hdrStart ⟨i.val + 1, h⟩ else .seedStart
def prog (q t : Nat) : Lbl q t → TM2.Stmt (fun _ : Tape t => Bool) (Lbl q t) St
  | .hdrStart i => SrcM.fldStart (hdrDst t i) (.hdrRead i)
  | .hdrRead i => SrcM.fldLoop .formula (hdrDst t i)
      (.hdrRead i) (some (hdrNext q t i))
  | .seedStart => exitAt .formula (MProdSeed.entry (seedCmds t) Lbl.seed
      (some (.power false (.inl .start))))
  | .seed inner => MProdSeed.instr (seedCmds t) Lbl.seed
      (some (.power false (.inl .start))) inner
  | .power false inner => MProdPower.instr (powerSlots t false) (acc₀ t)
      (Lbl.power false) (some .AlphHdr) inner
  | .power true inner => MProdPower.instr (powerSlots t true) (acc₀ t)
      (Lbl.power true) (some (MOdoInit.lblAt Lbl.initize 0)) inner
  | .AlphHdr => MCG.Red.MSubstitution.pushWord (acc₀ t)
      (word₀ (q ^ t)) (.goto fun _ => .power true (.inl .start))
  | .initize inner => MOdoInit.stment (initRole t) Lbl.initize
      (some (rowMain q t)) inner
  | .row inner => MProdRow.instr (rowSlots t) (q + 2)
      (ProdMSemantics.cmds q t) Lbl.row (some (nextCheck q t 0)) inner
  | .check i => MTupleOdo.increment (.cur i) (.rem i)
      (rowMain q t) (.reset i)
  | .reset i => MTupleOdo.reset (.cur i) (.rem i)
      (.reset i) (nextCheck q t (i.val + 1))
  | .finishStart => exitAt .formula (SrcRtFinish.entry (clearKeys t) Lbl.finish)
  | .finish inner => SrcRtFinish.stment (clearKeys t) (acc₀ t) (out₀ t)
      ((), ()) Lbl.finish none inner
def M₀ (q t : Nat) : FinTM2 where
  K := Tape t
  k₀ := .formula
  k₁ := out₀ t
  Γ _ := Bool
  Λ := Lbl q t
  main := .hdrStart 0
  σ := St
  initialState := (((), ()), none)
  m := prog q t
end
end MCG.Explicit.MProdProg
namespace MCG.Explicit.MProdHdrs
open Turing
open MCG.Fdns Target Cpx Hastad
open MProdProg
def frame {q : Nat} (H : Inst q) (t : Nat) (emitted : List Bool) : Tape t → List Bool
  | .formula => words₀ (ProdMSemantics.inpTable H)
  | .extra (.inl i) =>
      if i = 0 then word₀ H.vertices
      else if i = 7 then word₀ q
      else if i = 8 then word₀ H.csts.length
      else if i = 6 then emitted.reverse else []
  | .extra (.inr i) => word₀ (MProdPower.digits i.val)
  | _ => []
def hdrBits {q : Nat} (H : Inst q) (t : Nat) : List Bool :=
  words₀ [H.vertices ^ t, q ^ t, H.csts.length ^ t]
def baseTps {q : Nat} (H : Inst q) (t : Nat) : Tape t → List Bool :=
  frame H t (hdrBits H t)
@[simp] theorem frame_acc {q : Nat} (H : Inst q) (t : Nat) (emitted : List Bool) :
    frame H t emitted (acc₀ t) = emitted.reverse := by simp [frame, acc₀, aux]
@[simp] theorem frame_radix {q : Nat} (H : Inst q) (t : Nat) (emitted : List Bool)
    (edgeCount : Bool) :
    frame H t emitted (powerSlots t edgeCount (.inl 0)) =
      word₀ (if edgeCount then H.csts.length else H.vertices) := by
  cases edgeCount <;> simp [frame, powerSlots, powerRole, aux]
@[simp] theorem frame_digit {q : Nat} (H : Inst q) (t : Nat) (emitted : List Bool)
    (edgeCount : Bool) (i : Fin (t + 1)) :
    frame H t emitted (powerSlots t edgeCount (.inr i)) =
      word₀ (MProdPower.digits i.val) := rfl
theorem power_outside (t : Nat) (edgeCount : Bool) (i : MHorner.Layout (t + 1)) :
    acc₀ t ≠ powerSlots t edgeCount i := by
  cases i with
  | inl i => fin_cases i <;> cases edgeCount <;> simp [acc₀, powerSlots, powerRole, aux]
  | inr i => simp [acc₀, powerSlots, powerRole, aux, constDigit]
theorem frame_power_clean {q : Nat} (H : Inst q) (t : Nat) (emitted : List Bool)
    (edgeCount : Bool) : MHorner.Clean (powerSlots t edgeCount) (frame H t emitted) := by
  constructor <;> simp [frame, powerSlots, powerRole, aux]
@[simp] theorem frame_power_out {q : Nat} (H : Inst q) (t : Nat) (emitted : List Bool)
    (edgeCount : Bool) : frame H t emitted (powerSlots t edgeCount (.inl 3)) = [] := by
  simp [frame, powerSlots, powerRole, aux]
theorem frame_append {q : Nat} (H : Inst q) (t : Nat) (emitted suf : List Bool) :
    Function.update (frame H t emitted) (acc₀ t)
      (suf.reverse ++ frame H t emitted (acc₀ t)) = frame H t (emitted ++ suf) := by
  funext tape
  cases tape <;> simp [frame, acc₀, aux, Function.update_apply]
  rename_i extra
  cases extra with
  | inl i =>
    fin_cases i <;> simp []
  | inr i => simp []
theorem initized_eq {q : Nat} (H : Inst q) (t : Nat) :
    MOdoInit.stageTps (initRole t) H.csts.length (baseTps H t) t =
      SrcOdoSched.setDigits H.csts.length (fun _ : Fin t => 0) (baseTps H t) := by
  funext tape
  cases tape with
  | cur i =>
    have h := MOdoInit.out_cur (initRole t) (initRole_injective t)
      H.csts.length (baseTps H t) i
    simpa [initRole, SrcOdoSched.setDigits, i.isLt] using h
  | rem i =>
    have h := MOdoInit.out_rem (initRole t) (initRole_injective t)
      H.csts.length (baseTps H t) i
    simpa [initRole, SrcOdoSched.setDigits, i.isLt] using h
  | _ =>
    rw [MOdoInit.stageTps_frame (initRole t) H.csts.length
      (baseTps H t) t _ (fun _ => by simp [initRole]) (fun _ => by simp [initRole])]
    rfl
end MCG.Explicit.MProdHdrs
namespace MCG.Explicit.MProdHdrsRead
open Turing
open MCG.Fdns MCG.Fdns.Cpx
open MCG.Fdns.Hastad
open MProdProg
noncomputable section
def inpTps (t : Nat) (bits : List Bool) : Tape t → List Bool
  | .formula => bits
  | _ => []
def afterVertices (t n : Nat) (rest : List Bool) : Tape t → List Bool
  | .formula => rest
  | .extra (.inl i) => if i = 0 then word₀ n else []
  | _ => []
def afterAlph (t n q : Nat) (rest : List Bool) : Tape t → List Bool
  | .formula => rest
  | .extra (.inl i) => if i = 0 then word₀ n else if i = 7 then word₀ q else []
  | _ => []
def rawResTps (t n q m : Nat) (body : List Bool) : Tape t → List Bool
  | .formula => body
  | .extra (.inl i) => if i = 0 then word₀ n else if i = 7 then word₀ q
      else if i = 8 then word₀ m else []
  | _ => []
def resTps {q : Nat} (H : Target.Inst q) (t : Nat) : Tape t → List Bool
  | .formula => words₀ (ProdMSemantics.inpTable H)
  | .extra (.inl i) => if i = 0 then word₀ H.vertices else if i = 7 then word₀ q
      else if i = 8 then word₀ H.csts.length else []
  | _ => []
theorem initList_eq (q t : Nat) (bits : List Bool) :
    initList (M₀ q t) bits =
      ⟨some (.hdrStart 0), (((), ()), none), inpTps t bits⟩ := by
  unfold initList
  congr 1
  funext k
  (cases k <;> simp [inpTps, M₀]); rfl
theorem first_res (t n : Nat) (rest : List Bool) :
    SrcM.fldTps (SrcCtxLoad.Tape.formula : Tape t) (aux t 0)
      (inpTps t (word₀ n ++ rest)) rest
      (word₀ n ++ inpTps t (word₀ n ++ rest) (aux t 0)) =
      afterVertices t n rest := by
  funext k
  cases k with
  | extra x =>
    cases x with
    | inl i => fin_cases i <;> simp [SrcM.fldTps, inpTps, afterVertices, aux]
    | inr i => simp [SrcM.fldTps, inpTps, afterVertices, aux]
  | _ => simp [SrcM.fldTps, inpTps, afterVertices, aux]
theorem second_res (t n q : Nat) (rest : List Bool) :
    SrcM.fldTps (SrcCtxLoad.Tape.formula : Tape t) (aux t 7)
      (afterVertices t n (word₀ q ++ rest)) rest
      (word₀ q ++ afterVertices t n (word₀ q ++ rest) (aux t 7)) =
      afterAlph t n q rest := by
  funext k
  cases k with
  | extra x =>
    cases x with
    | inl i => fin_cases i <;> simp [SrcM.fldTps, afterVertices, afterAlph, aux]
    | inr i => simp [SrcM.fldTps, afterVertices, afterAlph, aux]
  | _ => simp [SrcM.fldTps, afterVertices, afterAlph, aux]
theorem third_res (t n q m : Nat) (body : List Bool) :
    SrcM.fldTps (SrcCtxLoad.Tape.formula : Tape t) (aux t 8)
      (afterAlph t n q (word₀ m ++ body)) body
      (word₀ m ++ afterAlph t n q (word₀ m ++ body) (aux t 8)) =
      rawResTps t n q m body := by
  funext k
  cases k with
  | extra x =>
    cases x with
    | inl i => fin_cases i <;> simp [SrcM.fldTps, afterAlph, rawResTps, aux]
    | inr i => simp [SrcM.fldTps, afterAlph, rawResTps, aux]
  | _ => simp [SrcM.fldTps, afterAlph, rawResTps, aux]
def rawHdrsInTime (q t n m : Nat) (body : List Bool) :
    StateTransition.EvalsToInTime (M₀ q t).step
      (initList (M₀ q t) (words₀ [n, q, m] ++ body))
      (some ⟨some .seedStart, (((), ()), none), rawResTps t n q m body⟩)
      (n + q + m + 6) := by
  have first := SrcM.fldInTime
    (SrcCtxLoad.Tape.formula : Tape t) (aux t 0) (by simp [aux])
    (.hdrStart 0 : Lbl q t) (.hdrRead 0) (some (.hdrStart 1))
    (prog q t) rfl rfl
    (inpTps t (word₀ n ++ (word₀ q ++ (word₀ m ++ body)))) n
    (word₀ q ++ (word₀ m ++ body)) rfl ((), ()) none
  rw [first_res] at first
  have second := SrcM.fldInTime
    (SrcCtxLoad.Tape.formula : Tape t) (aux t 7) (by simp [aux])
    (.hdrStart 1 : Lbl q t) (.hdrRead 1) (some (.hdrStart 2))
    (prog q t) rfl rfl (afterVertices t n (word₀ q ++ (word₀ m ++ body))) q
    (word₀ m ++ body) rfl ((), ()) none
  rw [second_res] at second
  have third := SrcM.fldInTime
    (SrcCtxLoad.Tape.formula : Tape t) (aux t 8) (by simp [aux])
    (.hdrStart 2 : Lbl q t) (.hdrRead 2) (some .seedStart)
    (prog q t) rfl rfl (afterAlph t n q (word₀ m ++ body)) m body rfl ((), ()) none
  rw [third_res] at third
  have firstSecond := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ first second
  have whole := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ firstSecond third
  rw [initList_eq]
  have timed : StateTransition.EvalsToInTime (TM2.step (prog q t))
      ⟨some (.hdrStart 0), (((), ()), none),
        inpTps t (word₀ n ++ (word₀ q ++ (word₀ m ++ body)))⟩
      (some ⟨some .seedStart, (((), ()), none), rawResTps t n q m body⟩)
      (n + q + m + 6) := {
    toEvalsTo := whole.toEvalsTo
    steps_le_m := by have bound := whole.steps_le_m; omega
  }
  simpa only [FinTM2.step, FinTM2.Cfg, M₀, words₀,
    List.nil_append, List.append_assoc] using! timed
def hdrsInTime {q : Nat} (H : Target.Inst q) (t : Nat) :
    StateTransition.EvalsToInTime (M₀ q t).step
      (initList (M₀ q t) (gameBits H))
      (some ⟨some .seedStart, (((), ()), none), resTps H t⟩)
      (H.vertices + q + H.csts.length + 6) := by
  have inp : gameBits H = words₀ [H.vertices, q, H.csts.length] ++
      words₀ (ProdMSemantics.inpTable H) := by
    simp only [gameBits, gameWords, ProdMSemantics.inpTable, words_append]
  have res : rawResTps t H.vertices q H.csts.length
      (words₀ (ProdMSemantics.inpTable H)) = resTps H t := rfl
  rw [inp]
  simpa only [res] using rawHdrsInTime q t H.vertices H.csts.length
    (words₀ (ProdMSemantics.inpTable H))
theorem hdrs_budget {q : Nat} (H : Target.Inst q) (_t : Nat) :
    H.vertices + q + H.csts.length + 6 ≤ (gameBits H).length + 3 := by
  simp [gameBits, gameWords, List.length_append, words₀]
  omega
end
end MCG.Explicit.MProdHdrsRead
namespace MCG.Explicit.MProdHdrs
open Turing
open MCG.Fdns Target Cpx Hastad
open MProdProg
noncomputable section
theorem seedCmds_nodup (t : Nat) : ((seedCmds t).map Prod.fst).Nodup := by
  simp only [seedCmds, List.map_ofFn, Function.comp_def]
  apply List.nodup_ofFn.mpr
  intro i j same
  simpa [constDigit] using same
theorem seed_res {q : Nat} (H : Inst q) (t : Nat) :
    MProdSeed.finalTps (seedCmds t)
      (MProdHdrsRead.resTps H t) = frame H t [] := by
  have unchanged (tape : Tape t) (outside : ∀ i, tape ≠ constDigit t i) :
      MProdSeed.finalTps (seedCmds t)
        (MProdHdrsRead.resTps H t) tape =
        MProdHdrsRead.resTps H t tape := by
    apply MProdSeed.finalTps_frame
    intro cmd member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact outside i
  funext tape
  cases tape with
  | extra extra =>
    cases extra with
    | inl i =>
      rw [unchanged _ (by intro j; simp [constDigit])]
      fin_cases i <;> simp [MProdHdrsRead.resTps, frame]
    | inr i =>
      have run := MProdSeed.finalTps_fld (seedCmds t) (seedCmds_nodup t)
        (MProdHdrsRead.resTps H t)
        (constDigit t i, word₀ (MProdPower.digits i.val))
        (by apply List.mem_ofFn.mpr; exact ⟨i, rfl⟩)
      simpa [constDigit, MProdHdrsRead.resTps, frame] using run
  | _ =>
    rw [unchanged _ (by intro j; simp [constDigit])]
    rfl
def seedBridge {q : Nat} (H : Inst q) (t : Nat) :
    StateTransition.EvalsToInTime (M₀ q t).step
      ⟨some .seedStart, (((), ()), none), MProdHdrsRead.resTps H t⟩
      (some ⟨MProdSeed.entry (seedCmds t) Lbl.seed
        (some (.power false (.inl .start))), (((), ()), none),
        MProdHdrsRead.resTps H t⟩) 1 where
  steps := 1
  evals_in_steps := by
    change some (TM2.stepAux (prog q t .seedStart) _ _) =
      some (⟨MProdSeed.entry (seedCmds t) Lbl.seed
        (some (.power false (.inl .start))), (((), ()), none),
        MProdHdrsRead.resTps H t⟩ : TM2.Cfg (fun _ : Tape t => Bool) (Lbl q t) St)
    simp only [prog]
    cases MProdSeed.entry (seedCmds t) (Lbl.seed (q := q))
      (some (.power false (.inl .start))) <;> rfl
  steps_le_m := Nat.le_refl _
def seedInTime {q : Nat} (H : Inst q) (t : Nat) :
    StateTransition.EvalsToInTime (M₀ q t).step
      ⟨some .seedStart, (((), ()), none), MProdHdrsRead.resTps H t⟩
      (some ⟨some (.power false (.inl .start)), (((), ()), none), frame H t []⟩)
      (t + 2) := by
  have trace := MProdSeed.seedTrace (seedCmds t) (Lbl.seed (q := q))
    (some (.power false (.inl .start))) (prog q t) (fun _ => rfl)
    (MProdHdrsRead.resTps H t) ((), ()) none
  rw [seed_res] at trace
  have seed : StateTransition.EvalsToInTime (M₀ q t).step
      ⟨MProdSeed.entry (seedCmds t) Lbl.seed
        (some (.power false (.inl .start))), (((), ()), none),
        MProdHdrsRead.resTps H t⟩
      (some ⟨some (.power false (.inl .start)), (((), ()), none), frame H t []⟩)
      (t + 1) := {
    steps := (seedCmds t).length
    evals_in_steps := trace
    steps_le_m := by simp [seedCmds] }
  have whole := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ (seedBridge H t) seed
  exact {
    toEvalsTo := whole.toEvalsTo
    steps_le_m := by have h := whole.steps_le_m; omega }
end
end MCG.Explicit.MProdHdrs
namespace MCG.Explicit.MProdHdrs
open Turing
open MCG.Fdns Target Cpx Hastad
open MProdProg
noncomputable section
def powerExit (q t : Nat) (edgeCount : Bool) : Lbl q t :=
  if edgeCount then MOdoInit.lblAt Lbl.initize 0 else .AlphHdr
def powerInTime {q : Nat} (H : Inst q) (t : Nat) (emitted : List Bool) (edgeCount : Bool) :
    StateTransition.EvalsToInTime (M₀ q t).step
      ⟨some (.power edgeCount (.inl .start)), (((), ()), none), frame H t emitted⟩
      (some ⟨some (powerExit q t edgeCount), (((), ()), none),
        frame H t (emitted ++ word₀
          ((if edgeCount then H.csts.length else H.vertices) ^ t))⟩)
      (MProdPower.steps (if edgeCount then H.csts.length else H.vertices) t) := by
  have trace := MProdPower.powerTrace (powerSlots t edgeCount) (acc₀ t)
    (power_outside t edgeCount) (Lbl.power edgeCount) (some (powerExit q t edgeCount))
    (prog q t) (by intro inner; cases edgeCount <;> rfl) (frame H t emitted)
    (if edgeCount then H.csts.length else H.vertices)
    (frame_radix H t emitted edgeCount) (frame_digit H t emitted edgeCount)
    (frame_power_clean H t emitted edgeCount) (frame_power_out H t emitted edgeCount) () none
  rw [frame_append] at trace
  exact { steps := _, evals_in_steps := trace, steps_le_m := Nat.le_refl _ }
def AlphInTime {q : Nat} (H : Inst q) (t : Nat) (emitted : List Bool) :
    StateTransition.EvalsToInTime (M₀ q t).step
      ⟨some .AlphHdr, (((), ()), none), frame H t emitted⟩
      (some ⟨some (.power true (.inl .start)), (((), ()), none),
        frame H t (emitted ++ word₀ (q ^ t))⟩) 1 := by
  have trace := MInitHdrs.literalTrace (acc₀ t) (word₀ (q ^ t))
    (.AlphHdr : Lbl q t) (some (.power true (.inl .start)))
    (prog q t) rfl (frame H t emitted) ((), ()) none
  rw [frame_append] at trace
  exact { steps := 1, evals_in_steps := trace, steps_le_m := Nat.le_refl _ }
def powersInTime {q : Nat} (H : Inst q) (t : Nat) :
    StateTransition.EvalsToInTime (M₀ q t).step
      ⟨some (.power false (.inl .start)), (((), ()), none), frame H t []⟩
      (some ⟨some (MOdoInit.lblAt Lbl.initize 0), (((), ()), none), baseTps H t⟩)
      (MProdPower.steps H.vertices t + 1 + MProdPower.steps H.csts.length t) := by
  have first := powerInTime H t [] false
  have second := AlphInTime H t (word₀ (H.vertices ^ t))
  have third := powerInTime H t (word₀ (H.vertices ^ t) ++ word₀ (q ^ t)) true
  simp only [Bool.false_eq_true, ↓reduceIte, powerExit, List.nil_append] at first
  simp only [↓reduceIte, powerExit] at third
  have firstSecond := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ first second
  have whole := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ firstSecond third
  have finalFrame : frame H t
      ((word₀ (H.vertices ^ t) ++ word₀ (q ^ t)) ++
        word₀ (H.csts.length ^ t)) = baseTps H t := by
    simp only [baseTps, hdrBits, words₀, List.append_nil, List.append_assoc]
  rw [finalFrame] at whole
  exact {
    toEvalsTo := whole.toEvalsTo
    steps_le_m := by have h := whole.steps_le_m; omega }
end
end MCG.Explicit.MProdHdrs
namespace MCG.Explicit.MProdHdrs
open Turing
open MCG.Fdns Target Cpx Hastad
open MProdProg
noncomputable section
def initizeInTime {q : Nat} (H : Inst q) (t : Nat) :
    StateTransition.EvalsToInTime (M₀ q t).step
      ⟨some (MOdoInit.lblAt Lbl.initize 0), (((), ()), none), baseTps H t⟩
      (some (SrcOdoSched.initCfg (m := H.csts.length)
        t (rowMain q t) ((), ()) (baseTps H t)))
      (t * (2 * H.csts.length + 6) + 1) := by
  have run := MOdoInit.initizeInTime (initRole t) (initRole_injective t)
    Lbl.initize (some (rowMain q t)) (prog q t) (fun _ => rfl)
    H.csts.length H.cstCount_positive (baseTps H t)
    (by simp [baseTps, frame, initRole, aux])
    (by intro j; rfl) (by intro j; rfl) rfl ((), ())
  rw [initized_eq] at run
  exact run
def steps {q : Nat} (H : Inst q) (t : Nat) : Nat :=
  H.vertices + q + H.csts.length + 6 + (t + 2) +
    (MProdPower.steps H.vertices t + 1 + MProdPower.steps H.csts.length t) +
    (t * (2 * H.csts.length + 6) + 1)
def prepareInTime {q : Nat} (H : Inst q) (t : Nat) :
    StateTransition.EvalsToInTime (M₀ q t).step
      (initList (M₀ q t) (gameBits H))
      (some (SrcOdoSched.initCfg (m := H.csts.length)
        t (rowMain q t) ((), ()) (baseTps H t))) (steps H t) := by
  have hdrs := MProdHdrsRead.hdrsInTime H t
  have seeds := seedInTime H t
  have powers := powersInTime H t
  have initized := initizeInTime H t
  have first := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ hdrs seeds
  have second := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ first powers
  have whole := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ second initized
  exact {
    toEvalsTo := whole.toEvalsTo
    steps_le_m := by have h := whole.steps_le_m; unfold steps; omega }
def timePolynomial (t : Nat) : Polynomial Nat :=
  Polynomial.X + 3 + Polynomial.C (t + 2) +
    Polynomial.C 2 * (MProdPower.timePolynomial t).comp (Polynomial.X + 1) + 1 +
    Polynomial.C t * (Polynomial.C 2 * Polynomial.X + 6) + 1
theorem cost_le {q : Nat} (H : Inst q) (t : Nat) :
    steps H t ≤ (timePolynomial t).eval (gameBits H).length := by
  have hdrBound := MProdHdrsRead.hdrs_budget H t
  have hn : H.vertices ≤ (gameBits H).length + 1 := by omega
  have hm : H.csts.length ≤ (gameBits H).length + 1 := by omega
  have hm' : H.csts.length ≤ (gameBits H).length := by omega
  have first := MProdPower.cost_le H.vertices t ((gameBits H).length + 1) hn (by omega)
  have second := MProdPower.cost_le H.csts.length t ((gameBits H).length + 1) hm (by omega)
  have initization := Nat.mul_le_mul_left t (show 2 * H.csts.length + 6 ≤
      2 * (gameBits H).length + 6 by omega)
  simp only [timePolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  unfold steps
  omega
def inPolynomialTime {q : Nat} (H : Inst q) (t : Nat) :
    StateTransition.EvalsToInTime (M₀ q t).step
      (initList (M₀ q t) (gameBits H))
      (some (SrcOdoSched.initCfg (m := H.csts.length)
        t (rowMain q t) ((), ()) (baseTps H t)))
      ((timePolynomial t).eval (gameBits H).length) :=
  { toEvalsTo := (prepareInTime H t).toEvalsTo
    steps_le_m := (prepareInTime H t).steps_le_m.trans (cost_le H t) }
end
end MCG.Explicit.MProdHdrs
namespace MCG.Explicit.MProdBounds
open MCG.Fdns.Cpx
variable {K : Type} [DecidableEq K] {width : Nat}
noncomputable def fldPolynomial (width : Nat) : Polynomial Nat :=
  Polynomial.C width * (7 * Polynomial.X + 6) + 1 +
    MHorner.timePolynomial width + (Polynomial.X + 1) ^ width + 2 +
    Polynomial.C (width + 2) * (Polynomial.C width * (Polynomial.X + 1) + 1)
@[simp] theorem fldPolynomial_eval (width mag : Nat) :
    (fldPolynomial width).eval mag =
      width * (7 * mag + 6) + 1 + (MHorner.timePolynomial width).eval mag +
        (mag + 1) ^ width + 2 + (width + 2) * (width * (mag + 1) + 1) := by
  simp [fldPolynomial]
theorem fld_cost_le (slots : MProdFld.Layout width ↪ K) (table : List Nat)
    (coeff : Nat) (indices offsets flds : Fin width → Nat)
    (selected : ∀ i, table[coeff * indices i + offsets i]? = some (flds i))
    (base : K → List Bool) (ready : MProdFld.Ready slots base)
    (radix : Nat) (digits : Nat → Nat) (mag : Nat)
    (tableBound : (words₀ table).length ≤ mag)
    (indexBound : ∀ i, indices i ≤ mag) (radixBound : radix ≤ mag)
    (digitBound : ∀ i, i < width → digits i ≤ mag) :
    MProdFld.steps slots table coeff indices offsets flds base radix digits ≤
      (fldPolynomial width).eval mag := by
  have gather := MProdGather.cost_le table coeff width mag indices offsets flds selected indexBound
  have horner := MHorner.cost_le_timePolynomial radix digits width mag radixBound digitBound
  have value := MHorner.value_le radix digits width mag radixBound digitBound width (Nat.le_refl _)
  have cleanup := MProdFld.cleanup_cost_le slots table coeff indices offsets flds selected
    base ready (MHorner.value radix digits width)
  have gatherBound : width * (2 * mag + 5 * (words₀ table).length + 6) + 1 ≤
      width * (7 * mag + 6) + 1 := by gcongr; omega
  have cleanupBound : (width + 2) * (width * ((words₀ table).length + 1) + 1) ≤
      (width + 2) * (width * (mag + 1) + 1) := by gcongr
  rw [fldPolynomial_eval]
  unfold MProdFld.steps
  omega
def rowCost (slots : MProdRow.Layout width ↪ K) (table : List Nat) (coeff : Nat)
    (indices : Fin width → Nat) (radices : Bool → Nat)
    (flds : MProdRow.Cmd width → Fin width → Nat)
    (digits : MProdRow.Cmd width → Nat → Nat)
    (c : MProdRow.Cmd width) (base : K → List Bool) : Nat :=
  MProdFld.steps (MProdRow.fldSlots slots c.1) table coeff indices c.2
    (flds c) base (radices c.1) (digits c)
theorem row_cost_le (slots : MProdRow.Layout width ↪ K) (table : List Nat)
    (coeff : Nat) (indices : Fin width → Nat) (radices : Bool → Nat)
    (cmds : List (MProdRow.Cmd width))
    (flds : MProdRow.Cmd width → Fin width → Nat)
    (digits : MProdRow.Cmd width → Nat → Nat)
    (selected : ∀ c ∈ cmds, ∀ i, table[coeff * indices i + c.2 i]? = some (flds c i))
    (base : K → List Bool) (ready : MProdRow.Ready slots table indices radices base)
    (mag : Nat) (tableBound : (words₀ table).length ≤ mag)
    (indexBound : ∀ i, indices i ≤ mag) (radixBound : ∀ b, radices b ≤ mag)
    (digitBound : ∀ c ∈ cmds, ∀ i, i < width → digits c i ≤ mag) :
    MFinSequence.steps
      (MProdRow.res slots (fun c => MHorner.value (radices c.1) (digits c) width))
      (rowCost slots table coeff indices radices flds digits) cmds base ≤
      cmds.length * (fldPolynomial width).eval mag := by
  induction cmds generalizing base with
  | nil => simp [MFinSequence.steps]
  | cons cmd cmds ih =>
    have first := fld_cost_le (MProdRow.fldSlots slots cmd.1) table coeff
      indices cmd.2 (flds cmd) (selected cmd (by simp)) base (ready.work cmd.1)
      (radices cmd.1) (digits cmd) mag tableBound indexBound (radixBound cmd.1)
      (digitBound cmd (by simp))
    have nextReady := MProdRow.Ready.appendFld slots table indices radices base ready
      (MHorner.value (radices cmd.1) (digits cmd) width)
    have rest := ih (fun c hc => selected c (by simp [hc]))
      (MProdRow.res slots (fun c => MHorner.value (radices c.1) (digits c) width)
        cmd base) nextReady (fun c hc => digitBound c (by simp [hc]))
    rw [MFinSequence.steps, List.length_cons, Nat.add_mul, Nat.one_mul]
    simpa only [Nat.add_comm, rowCost] using Nat.add_le_add first rest
end MCG.Explicit.MProdBounds
end OAI
end
section
namespace OAI
namespace MCG.Explicit.MProdLoop
open Turing
open MCG.Fdns
open Cpx Hastad
open MCompos
open MProdProg
variable {q t : Nat}
noncomputable section
structure BaseReady (H : Target.Inst q) (base : Tape t → List Bool) : Prop where
  work : ∀ b, MProdFld.Ready (MProdRow.fldSlots (rowSlots t) b) base
  table : base .formula = words₀ (ProdMSemantics.inpTable H)
  vertices : base (aux t 0) = word₀ H.vertices
  Alph₀ : base (aux t 7) = word₀ q
def tupleTps (H : Target.Inst q) (base : Tape t → List Bool)
    (edges : Fin t → Fin H.csts.length) (out : List Bool) : Tape t → List Bool :=
  SrcOdoSched.setDigits H.csts.length (fun i => (edges i).val)
    (SrcOdoSched.setAcc (Sum.inl (6 : Fin 10)) base out)
theorem tupleTps_frame (H : Target.Inst q) (base : Tape t → List Bool)
    (edges : Fin t → Fin H.csts.length) (out : List Bool) (k : Tape t)
    (hc : ∀ i, k ≠ .cur i) (hr : ∀ i, k ≠ .rem i)
    (ha : k ≠ acc₀ t) : tupleTps H base edges out k = base k := by
  cases k with
  | cur i => exact (hc i rfl).elim
  | rem i => exact (hr i rfl).elim
  | extra x =>
    simp only [tupleTps, SrcOdoSched.setDigits, SrcOdoSched.setAcc]
    exact Function.update_of_ne ha _ _
  | _ => simp [tupleTps, SrcOdoSched.setDigits, SrcOdoSched.setAcc]
@[simp] theorem tupleTps_cur (H : Target.Inst q) (base : Tape t → List Bool)
    (edges : Fin t → Fin H.csts.length) (out : List Bool) (i : Fin t) :
    tupleTps H base edges out (.cur i) = word₀ (edges i).val := by
  simp [tupleTps, SrcOdoSched.setDigits, i.isLt]
@[simp] theorem tupleTps_acc (H : Target.Inst q) (base : Tape t → List Bool)
    (edges : Fin t → Fin H.csts.length) (out : List Bool) :
    tupleTps H base edges out (acc₀ t) = out := by
  simp [tupleTps, acc₀, aux, SrcOdoSched.setDigits, SrcOdoSched.setAcc]
theorem tupleTps_ready (H : Target.Inst q) (base : Tape t → List Bool)
    (ready : BaseReady H base) (edges : Fin t → Fin H.csts.length) (out : List Bool) :
    MProdRow.Ready (rowSlots t) (ProdMSemantics.inpTable H)
      (fun i => (edges i).val) (fun b => if b then q else H.vertices) (tupleTps H base edges out) := by
  have other (k : Tape t) (hc : ∀ i, k ≠ .cur i) (hr : ∀ i, k ≠ .rem i)
      (ha : k ≠ acc₀ t) := tupleTps_frame H base edges out k hc hr ha
  constructor
  · intro b
    have work := ready.work b
    constructor
    · change tupleTps H base edges out .index = []
      rw [other .index (by simp) (by simp) (by simp [acc₀, aux])]
      exact work.query
    · change tupleTps H base edges out .work = []
      rw [other .work (by simp) (by simp) (by simp [acc₀, aux])]
      exact work.scan
    · change tupleTps H base edges out .tmp = []
      rw [other .tmp (by simp) (by simp) (by simp [acc₀, aux])]
      exact work.gatherTmp
    · intro i
      change tupleTps H base edges out (.field i 0) = []
      rw [other (.field i 0) (by simp) (by simp) (by simp [acc₀, aux])]
      exact work.flds i
    · change tupleTps H base edges out (aux t 1) = []
      rw [other _ (by simp [aux]) (by simp [aux]) (by simp [acc₀, aux])]
      exact work.accA
    · change tupleTps H base edges out (aux t 2) = []
      rw [other _ (by simp [aux]) (by simp [aux]) (by simp [acc₀, aux])]
      exact work.accB
    · change tupleTps H base edges out (aux t 3) = []
      rw [other _ (by simp [aux]) (by simp [aux]) (by simp [acc₀, aux])]
      exact work.counter
    · change tupleTps H base edges out (aux t 4) = []
      rw [other _ (by simp [aux]) (by simp [aux]) (by simp [acc₀, aux])]
      exact work.hornerTmp
    · change tupleTps H base edges out (aux t 5) = []
      rw [other _ (by simp [aux]) (by simp [aux]) (by simp [acc₀, aux])]
      exact work.out₀
  · change tupleTps H base edges out .formula = _
    rw [other .formula (by simp) (by simp) (by simp [acc₀, aux])]
    exact ready.table
  · intro i; exact tupleTps_cur H base edges out i
  · intro b
    cases b
    · change tupleTps H base edges out (aux t 0) = _
      rw [other _ (by simp [aux]) (by simp [aux]) (by simp [acc₀, aux])]
      exact ready.vertices
    · change tupleTps H base edges out (aux t 7) = _
      rw [other _ (by simp [aux]) (by simp [aux]) (by simp [acc₀, aux])]
      exact ready.Alph₀
def rowBits (H : Target.Inst q) (edges : Fin t → Fin H.csts.length) : List Bool :=
  MProdRow.rowBits (ProdMSemantics.fldValue H edges)
    (ProdMSemantics.cmds q t)
theorem inp_length (H : Target.Inst q) :
    (gameBits H).length = H.vertices + q + H.csts.length + 3 +
      (words₀ (ProdMSemantics.inpTable H)).length := by
  simp [gameBits, gameWords, ProdMSemantics.inpTable,
    words₀, word_length, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] ; omega
def bodyBound (H : Target.Inst q) (t : Nat) : Nat :=
  (q ^ t + 2) * (MProdBounds.fldPolynomial t).eval (gameBits H).length
theorem bodyTrace (H : Target.Inst q) (base : Tape t → List Bool) (ready : BaseReady H base) :
    SrcOdoSched.BodyTrace (prog q t) (rowMain q t) (nextCheck q t 0)
      ((), ()) (Sum.inl (6 : Fin 10)) base (rowBits (t := t) H) (bodyBound H t) := by
  intro edges out
  let indices := fun i => (edges i).val
  let radices := fun b : Bool => if b then q else H.vertices
  let flds := ProdMSemantics.flds H edges
  let digits := fun c => ProdMSemantics.reverseDigits (flds c)
  let frame := tupleTps H base edges out
  have hready := tupleTps_ready H base ready edges out
  have selected := ProdMSemantics.selected H edges
  have reversed : ∀ c ∈ ProdMSemantics.cmds q t, ∀ i : Fin t,
      digits c i.val = flds c i.rev := by
    intro c hc i
    exact ProdMSemantics.reverseDigits_at _ _
  have run := MProdRow.rowTrace (rowSlots t) (ProdMSemantics.inpTable H)
    (q + 2) indices radices (ProdMSemantics.cmds q t) flds digits selected reversed
    Lbl.row (some (nextCheck q t 0)) (prog q t) (fun _ => rfl) frame hready ()
  have len := inp_length H
  have tableBound : (words₀ (ProdMSemantics.inpTable H)).length ≤ (gameBits H).length := by omega
  have indexBound (i : Fin t) : indices i ≤ (gameBits H).length := by
    have h := (edges i).isLt; dsimp [indices]; omega
  have radixBound (b : Bool) : radices b ≤ (gameBits H).length := by
    cases b <;> dsimp [radices] <;> omega
  have digitBound (c : MProdRow.Cmd t) (hc : c ∈ ProdMSemantics.cmds q t)
      (i : Nat) (hi : i < t) : digits c i ≤ (gameBits H).length := by
    rw [show digits c i = flds c (Fin.rev ⟨i, hi⟩) from
      ProdMSemantics.reverseDigits_at _ ⟨i, hi⟩]
    have h := ProdMSemantics.flds_lt H edges c hc (Fin.rev ⟨i, hi⟩)
    have hr := radixBound c.1
    dsimp [radices, flds] at hr ⊢
    omega
  have bound := MProdBounds.row_cost_le (rowSlots t) (ProdMSemantics.inpTable H)
    (q + 2) indices radices (ProdMSemantics.cmds q t) flds digits selected
    frame hready (gameBits H).length tableBound indexBound radixBound digitBound
  rw [ProdMSemantics.cmds_length] at bound
  refine ⟨_, bound, ?_⟩
  have hframe : Function.update frame (MProdRow.outTp (rowSlots t))
      ((rowBits H edges).reverse ++ frame (MProdRow.outTp (rowSlots t))) =
      tupleTps H base edges ((rowBits H edges).reverse ++ out) := by
    change Function.update frame (acc₀ t)
      ((rowBits H edges).reverse ++ frame (acc₀ t)) = _
    rw [show frame (acc₀ t) = out from tupleTps_acc H base edges out]
    simp only [frame, tupleTps, SrcOdoSched.setDigits_setAcc]
    simp [SrcOdoSched.setAcc, acc₀, aux]
  dsimp only at run
  change _ = some (⟨some (nextCheck q t 0), (((), ()), none),
    Function.update frame (MProdRow.outTp (rowSlots t))
      ((rowBits H edges).reverse ++ frame (MProdRow.outTp (rowSlots t)))⟩ : (M₀ q t).Cfg) at run
  erw [hframe] at run
  exact run
theorem traversalInTime (H : Target.Inst q) (base : Tape t → List Bool) (ready : BaseReady H base) :
    Nonempty (StateTransition.EvalsToInTime (TM2.step (prog q t))
      (SrcOdoSched.initCfg (m := H.csts.length) t (rowMain q t) ((), ()) base)
      (some (SrcOdoSched.finalCfg (nextCheck q t t) ((), ())
        (Sum.inl (6 : Fin 10)) base (rowBits (t := t) H)))
      ((bodyBound H t + 2 * t) * H.csts.length ^ t)) := by
  apply SrcOdoSched.traversalInTime (prog q t) (rowMain q t)
    (nextCheck q t) (resetAt q t) ((), ()) (Sum.inl (6 : Fin 10))
    (List.length_pos_iff.mpr H.nonempty) (bodyBound H t) base (rowBits (t := t) H)
  · intro i hi
    simp [nextCheck, resetAt, hi, prog, SrcOdoSched.curAt,
      SrcOdoSched.remAt]
  · intro i hi
    simp [nextCheck, resetAt, hi, prog, SrcOdoSched.curAt,
      SrcOdoSched.remAt]
  · exact bodyTrace H base ready
end
end MCG.Explicit.MProdLoop
namespace MCG.Explicit.MProdFinish
open Turing
open MCG.Fdns
open Cpx Hastad
open MCompos
open MProdProg
variable {q t : Nat}
noncomputable section
theorem base_ready (H : Target.Inst q) (t : Nat) :
    MProdLoop.BaseReady H (MProdHdrs.baseTps H t) := by
  constructor
  · intro b
    constructor <;> simp [MProdHdrs.baseTps, MProdHdrs.frame,
      MProdRow.fldSlots, MProdRow.fldRole, rowSlots] <;> (intros; rfl)
  · rfl
  · simp [MProdHdrs.baseTps, MProdHdrs.frame, aux]
  · simp [MProdHdrs.baseTps, MProdHdrs.frame, aux]
def afterRows (H : Target.Inst q) (t : Nat) : (M₀ q t).Cfg :=
  SrcOdoSched.finalCfg (nextCheck q t t) ((), ())
    (Sum.inl (6 : Fin 10)) (MProdHdrs.baseTps H t) (MProdLoop.rowBits (t := t) H)
theorem afterRows_out (H : Target.Inst q) (t : Nat) :
    (afterRows H t).stk (out₀ t) = [] := by
  simp [afterRows, SrcOdoSched.finalCfg, SrcOdoSched.cfg₀,
    SrcOdoSched.setDigits, SrcOdoSched.setAcc, out₀, aux,
    MProdHdrs.baseTps, MProdHdrs.frame]
  rfl
theorem allRows_eq (H : Target.Inst q) (t : Nat) :
    (MTupleOdo.tupleOrder H.csts.length t).flatMap (MProdLoop.rowBits (t := t) H) =
      ProdMSemantics.allRowsBits H t := by
  simp only [MTupleOdo.tupleOrder, ProdMSemantics.allRowsBits,
    List.ofFn_eq_map, List.flatMap_map, MProdLoop.rowBits]
theorem afterRows_acc (H : Target.Inst q)
    (pres₀ : MOutContract.SimpleBipartite H) (t : Nat) (ht : 0 < t) :
    ((afterRows H t).stk (acc₀ t)).reverse =
      gameBits (ProdPaddedOut.out₀ H pres₀ t ht) := by
  change ((SrcOdoSched.allBits (MProdLoop.rowBits (t := t) H)).reverse ++
    MProdHdrs.baseTps H t (acc₀ t)).reverse = _
  rw [MProdHdrs.baseTps, MProdHdrs.frame_acc,
    List.reverse_append, List.reverse_reverse, List.reverse_reverse]
  rw [SrcOdoSched.allBits, allRows_eq]
  exact ProdMSemantics.gameBits_eq H pres₀ t ht
def finishInTime (base : Tape t → List Bool) (emptyOut : base (out₀ t) = []) :
    StateTransition.EvalsToInTime (TM2.step (prog q t))
      ⟨some .finishStart, (((), ()), none), base⟩
      (some ⟨none, (((), ()), none),
        SrcRtFinish.canonicalTps (out₀ t) (base (acc₀ t)).reverse⟩)
      (1 + SrcRtFinish.finishCost (clearKeys t) (acc₀ t) base) := by
  have enter : StateTransition.EvalsToInTime (TM2.step (prog q t))
      ⟨some .finishStart, (((), ()), none), base⟩
      (some ⟨SrcRtFinish.entry (clearKeys t) Lbl.finish, (((), ()), none), base⟩) 1 := by
    refine ⟨⟨1, ?_⟩, Nat.le_refl _⟩
    change some (TM2.stepAux (prog q t .finishStart) _ _) = _
    simp only [prog, MCG.Red.MXfer.exitAt]
    split <;> simp_all [TM2.stepAux]
  have finish := SrcRtFinish.finishInTime (clearKeys t) (acc₀ t) (out₀ t)
    (by simp [acc₀, out₀, aux])
    (by simp) (by simp) (by intro k h1 h2; simp [h1, h2])
    ((), ()) Lbl.finish none (prog q t) (fun _ => rfl) base emptyOut ((), ()) none
  have joined := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ enter finish
  exact { toEvalsTo := joined.toEvalsTo
          steps_le_m := by simpa only [Nat.add_comm] using joined.steps_le_m }
theorem finish_afterRows (H : Target.Inst q)
    (pres₀ : MOutContract.SimpleBipartite H) (t : Nat) (ht : 0 < t) :
    Nonempty (StateTransition.EvalsToInTime (M₀ q t).step (afterRows H t)
      (some (haltList (M₀ q t) (gameBits (ProdPaddedOut.out₀ H pres₀ t ht))))
      (1 + SrcRtFinish.finishCost (clearKeys t) (acc₀ t) (afterRows H t).stk)) := by
  have run := finishInTime (q := q) (afterRows H t).stk (afterRows_out H t)
  erw [afterRows_acc H pres₀ t ht] at run
  have hstart : (afterRows H t).l = some .finishStart := by simp [afterRows,
    SrcOdoSched.finalCfg, SrcOdoSched.cfg₀, nextCheck]
  have hst : (afterRows H t).var = (((), ()), none) := rfl
  have halt : (⟨none, (((), ()), none), SrcRtFinish.canonicalTps (out₀ t)
      (gameBits (ProdPaddedOut.out₀ H pres₀ t ht))⟩ : (M₀ q t).Cfg) =
      haltList (M₀ q t) (gameBits (ProdPaddedOut.out₀ H pres₀ t ht)) := by
    unfold haltList SrcRtFinish.canonicalTps
    congr 1
    funext k
    by_cases hk : k = out₀ t
    · subst k
      simp only [M₀]
      erw [Function.update_self]
      rfl
    · simp only [M₀]
      erw [Function.update_of_ne hk, dite_eq_right hk]
  erw [halt] at run
  have hcfg : (⟨some .finishStart, (((), ()), none), (afterRows H t).stk⟩ : (M₀ q t).Cfg) =
      afterRows H t := by cases h : afterRows H t; simp_all
  erw [hcfg] at run
  exact ⟨run⟩
end
end MCG.Explicit.MProdFinish
namespace MCG.Explicit.MProdRt
open Turing
open MCG.Fdns Target Cpx Hastad
open MProdProg
noncomputable section
def loopPolynomial (q t : Nat) : Polynomial Nat :=
  (Polynomial.C (q ^ t + 2) * MProdBounds.fldPolynomial t +
    Polynomial.C (2 * t)) * Polynomial.X ^ t
theorem loop_budget {q : Nat} (H : Inst q) (t : Nat) :
    (MProdLoop.bodyBound H t + 2 * t) * H.csts.length ^ t ≤
      (loopPolynomial q t).eval (gameBits H).length := by
  have hlen := MProdLoop.inp_length H
  have hm : H.csts.length ≤ (gameBits H).length := by omega
  simp only [loopPolynomial, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm t)
def prefixPolynomial (q t : Nat) : Polynomial Nat :=
  MProdHdrs.timePolynomial t + loopPolynomial q t
def prefixInTime {q : Nat} (H : Inst q) (t : Nat) :
    StateTransition.EvalsToInTime (M₀ q t).step
      (initList (M₀ q t) (gameBits H))
      (some (MProdFinish.afterRows H t))
      ((prefixPolynomial q t).eval (gameBits H).length) := by
  let first := MProdHdrs.inPolynomialTime H t
  let loop := Classical.choice (MProdLoop.traversalInTime H
    (MProdHdrs.baseTps H t) (MProdFinish.base_ready H t))
  let second : StateTransition.EvalsToInTime (M₀ q t).step
      (SrcOdoSched.initCfg (m := H.csts.length)
        t (rowMain q t) ((), ()) (MProdHdrs.baseTps H t))
      (some (MProdFinish.afterRows H t))
      ((loopPolynomial q t).eval (gameBits H).length) := {
    toEvalsTo := loop.toEvalsTo
    steps_le_m := loop.steps_le_m.trans (loop_budget H t) }
  let joined := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ first second
  exact {
    toEvalsTo := joined.toEvalsTo
    steps_le_m := by
      simpa only [prefixPolynomial, Polynomial.eval_add, Nat.add_comm]
        using joined.steps_le_m }
def timePolynomial (q t : Nat) : Polynomial Nat :=
  SrcRtSpace.completedTime (M₀ q t) (clearKeys t).length
    (prefixPolynomial q t) + 1
def outInTime {q : Nat} (H : Inst q)
    (pres₀ : MOutContract.SimpleBipartite H) (t : Nat) (ht : 0 < t) :
    TM2OutputsInTime (M₀ q t) (gameBits H)
      (some (gameBits (ProdPaddedOut.out₀ H pres₀ t ht)))
      ((timePolynomial q t).eval (gameBits H).length) := by
  let initRun := prefixInTime H t
  let finish := Classical.choice (MProdFinish.finish_afterRows H pres₀ t ht)
  let whole := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ initRun finish
  have keepAcc : acc₀ t ∉ clearKeys t := by simp
  have keepOut : out₀ t ∉ clearKeys t := by simp
  have covers (k : Tape t) (ha : k ≠ acc₀ t) (ho : k ≠ out₀ t) :
      k ∈ clearKeys t := (mem_clearKeys t k).mpr ⟨ha, ho⟩
  have bound : SrcRtFinish.finishCost (clearKeys t) (acc₀ t)
      (MProdFinish.afterRows H t).stk ≤ (gameBits H).length +
        (prefixPolynomial q t).eval (gameBits H).length *
          (@Fintype.card (M₀ q t).K (M₀ q t).kFin * Rt.progPushBound (M₀ q t)) +
        (clearKeys t).length + 2 :=
    SrcRtSpace.finishCost_le_of_prefix (M₀ q t) (gameBits H)
    initRun (clearKeys t) (acc₀ t) (out₀ t)
    keepAcc keepOut covers
    (MProdFinish.afterRows H t).stk (MProdFinish.afterRows_out H t)
    (fun _ => rfl)
  change StateTransition.EvalsToInTime (M₀ q t).step _
    (some (haltList (M₀ q t) _)) _
  refine { toEvalsTo := whole.toEvalsTo, steps_le_m := whole.steps_le_m.trans ?_ }
  simp only [timePolynomial, Polynomial.eval_add, Polynomial.eval_one,
    SrcRtSpace.completedTime_eval]
  omega
abbrev Inp (q : Nat) := Σ H : Inst q, MOutContract.SimpleBipartite H
def construct {q : Nat} (t : Nat) (ht : 0 < t) (H : Inp q) : Inst (q ^ t) :=
  ProdPaddedOut.out₀ H.1 H.2 t ht
def comp₀ (q t : Nat) (ht : 0 < t) :
    TM2ComputableInPolyTime (fun H : Inp q => gameBits H.1) gameBits
      (construct t ht) where
  tm := M₀ q t
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := timePolynomial q t
  outputsFun H := by
    change TM2OutputsInTime (M₀ q t) ((gameBits H.1).map id)
      (some ((gameBits (construct t ht H)).map id)) _
    have hi := @List.map_id ((M₀ q t).Γ (M₀ q t).k₀) (gameBits H.1)
    have ho := @List.map_id ((M₀ q t).Γ (M₀ q t).k₁) (gameBits (construct t ht H))
    simp only [hi, ho]
    exact outInTime H.1 H.2 t ht
variable {A : Type} {q : Nat} {encode : A → List Bool} {f : A → Inst q}
def certify (upstream : TM2ComputableInPolyTime encode gameBits f)
    (pres₀ : ∀ a, MOutContract.SimpleBipartite (f a)) :
    TM2ComputableInPolyTime encode (fun H : Inp q => gameBits H.1)
      (fun a => ⟨f a, pres₀ a⟩) where
  tm := upstream.tm
  inputAlphabet := upstream.inputAlphabet
  outputAlphabet := upstream.outputAlphabet
  time := upstream.time
  outputsFun := upstream.outputsFun
def compose (upstream : TM2ComputableInPolyTime encode gameBits f)
    (pres₀ : ∀ a, MOutContract.SimpleBipartite (f a))
    (t : Nat) (ht : 0 < t) :
    TM2ComputableInPolyTime encode gameBits
      (fun a => ProdPaddedOut.out₀ (f a) (pres₀ a) t ht) :=
  MSeq.composeBits (certify upstream pres₀) (comp₀ q t ht)
end
end MCG.Explicit.MProdRt
end OAI
end
section
namespace OAI
noncomputable section
namespace MCG.Rep.Analytic
open scoped BigOperators
variable {ι : Type*} [Fintype ι]
def quadraticMass (w f g : ι → ℝ) : ℝ :=
  ∑ i, w i * ((f i) ^ 2 + (g i) ^ 2) / 2
def gatedCorrelation (w f g : ι → ℝ) (gate : ι → Bool) : ℝ :=
  ∑ i, if gate i then w i * f i * g i else 0
def gatedMinimum (w f g : ι → ℝ) (gate : ι → Bool) : ℝ :=
  ∑ i, if gate i then w i * min ((f i) ^ 2) ((g i) ^ 2) else 0
def gatedMaximum (w f g : ι → ℝ) (gate : ι → Bool) : ℝ :=
  ∑ i, if gate i then w i * max ((f i) ^ 2) ((g i) ^ 2) else 0
theorem gatedCorrelation_nonneg (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    0 ≤ gatedCorrelation w f g gate := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact mul_nonneg (mul_nonneg (hw i) (hf i)) (hg i)
  · exact le_rfl
theorem gatedCorrelation_le_mass (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) : gatedCorrelation w f g gate ≤ quadraticMass w f g := by
  apply Finset.sum_le_sum
  intro i _
  split
  · have hfg : f i * g i ≤ ((f i) ^ 2 + (g i) ^ 2) / 2 := by
      nlinarith [sq_nonneg (f i - g i)]
    simpa only [← mul_assoc, mul_div_assoc] using mul_le_mul_of_nonneg_left hfg (hw i)
  · exact div_nonneg (mul_nonneg (hw i) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (by norm_num)
theorem gatedMinimum_nonneg (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ gatedMinimum w f g gate := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact mul_nonneg (hw i) (le_min (sq_nonneg _) (sq_nonneg _))
  · exact le_rfl
theorem gatedMinimum_add_maximum_le (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) :
    gatedMinimum w f g gate + gatedMaximum w f g gate ≤ 2 * quadraticMass w f g := by
  unfold gatedMinimum gatedMaximum quadraticMass
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : gate i = true
  · simp only [hi, ↓reduceIte]
    have h := min_add_max ((f i) ^ 2) ((g i) ^ 2)
    rw [← mul_add, h]
    ring_nf ; exact le_rfl
  · simp only [hi, Bool.false_eq_true, ↓reduceIte, zero_add]
    have := hw i
    positivity
theorem gatedCorrelation_sq_le_min_mul_max (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) :
    gatedCorrelation w f g gate ^ 2 ≤
      gatedMinimum w f g gate * gatedMaximum w f g gate := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    split
    · exact mul_nonneg (hw i) (le_min (sq_nonneg _) (sq_nonneg _))
    · exact le_rfl
  · intro i _
    split
    · exact mul_nonneg (hw i) ((sq_nonneg (f i)).trans (le_max_left _ _))
    · exact le_rfl
  · intro i _
    by_cases hi : gate i = true
    · simp only [hi, ↓reduceIte]
      rcases le_total ((f i) ^ 2) ((g i) ^ 2) with h | h
      · rw [min_eq_left h, max_eq_right h]
        ring_nf ; exact le_rfl
      · rw [min_eq_right h, max_eq_left h]
        ring_nf ; exact le_rfl
    · simp [hi]
theorem gatedCorrelation_sq_le_min_quadratic (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) :
    gatedCorrelation w f g gate ^ 2 ≤
      gatedMinimum w f g gate *
        (2 * quadraticMass w f g - gatedMinimum w f g gate) := by
  have hmax := gatedMinimum_add_maximum_le w f g gate hw
  have hmin := gatedMinimum_nonneg w f g gate hw
  exact (gatedCorrelation_sq_le_min_mul_max w f g gate hw).trans
    (mul_le_mul_of_nonneg_left (by linarith) hmin)
theorem gatedMinimum_near_one (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) {η : ℝ} (_hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hmass : quadraticMass w f g ≤ 1)
    (hcorrelation : 1 - η ≤ gatedCorrelation w f g gate) :
    1 - Real.sqrt (2 * η) ≤ gatedMinimum w f g gate := by
  have hmin := gatedMinimum_nonneg w f g gate hw
  have h := gatedCorrelation_sq_le_min_quadratic w f g gate hw
  have hcorr : 0 ≤ gatedCorrelation w f g gate := by linarith
  have hsqcorr : (1 - η) ^ 2 ≤ gatedCorrelation w f g gate ^ 2 := by
    nlinarith
  have hupper : gatedMinimum w f g gate *
      (2 * quadraticMass w f g - gatedMinimum w f g gate) ≤
      gatedMinimum w f g gate * (2 - gatedMinimum w f g gate) := by
    apply mul_le_mul_of_nonneg_left _ hmin
    linarith
  have hsq : (1 - gatedMinimum w f g gate) ^ 2 ≤ 2 * η := by
    nlinarith [sq_nonneg η]
  have hsqrt := Real.le_sqrt_of_sq_le hsq
  linarith
theorem gatedMinimum_unit_mass (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hmass : quadraticMass w f g = 1) :
    1 - Real.sqrt (2 * (1 - gatedCorrelation w f g gate)) ≤
      gatedMinimum w f g gate := by
  have hc₀ := gatedCorrelation_nonneg w f g gate hw hf hg
  have hc₁ := gatedCorrelation_le_mass w f g gate hw
  rw [hmass] at hc₁
  apply gatedMinimum_near_one w f g gate hw
  · linarith
  · linarith
  · exact hmass.le
  · linarith
end MCG.Rep.Analytic
namespace MCG.Rep
section
open scoped BigOperators
open Fdns.Games
variable {V A Ω E : Type*} [Fintype V] [Fintype Ω] [Fintype E]
def rowSquareMass (f : V → Ω → ℝ) (v : V) : ℝ := ∑ ω, (f v ω) ^ 2
def paddedAmplitude [DecidableEq V] (f : V → Ω → ℝ) (v : V) : Ω ⊕ V → ℝ
  | Sum.inl ω => f v ω
  | Sum.inr w => if v = w then Real.sqrt (1 - rowSquareMass f v) else 0
def paddedLbl (a : V → Ω → A) (fallback : A) (v : V) : Ω ⊕ V → A
  | Sum.inl ω => a v ω
  | Sum.inr _ => fallback
omit [Fintype V] in
theorem paddedAmplitude_nonneg [DecidableEq V] (f : V → Ω → ℝ)
    (hf : ∀ v ω, 0 ≤ f v ω) (v : V) (ω : Ω ⊕ V) :
    0 ≤ paddedAmplitude f v ω := by
  cases ω with
  | inl ω => exact hf v ω
  | inr w =>
      simp only [paddedAmplitude]
      split
      · exact Real.sqrt_nonneg _
      · exact le_rfl
theorem paddedAmplitude_row [DecidableEq V] (f : V → Ω → ℝ)
    (hrow : ∀ v, rowSquareMass f v ≤ 1) (v : V) :
    rowSquareMass (paddedAmplitude f) v = 1 := by
  have hs : Real.sqrt (1 - rowSquareMass f v) ^ 2 = 1 - rowSquareMass f v :=
    Real.sq_sqrt (sub_nonneg.mpr (hrow v))
  simp only [rowSquareMass] at hs
  simp only [rowSquareMass, Fintype.sum_sum_type, paddedAmplitude]
  simp only [ite_pow, zero_pow (by decide : 2 ≠ 0)]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ v), hs]
  ring
def pairEn (ν : FinDist E) (left right : E → V)
    (R : E → A → A → Bool) (a : V → Ω → A) (f : V → Ω → ℝ) : ℝ :=
  ν.exp fun e => ∑ ω,
    if R e (a (left e) ω) (a (right e) ω)
      then f (left e) ω * f (right e) ω else 0
def pairOverlap (ν : FinDist E) (left right : E → V)
    (R : E → A → A → Bool) (a : V → Ω → A) (f : V → Ω → ℝ) : ℝ :=
  ν.exp fun e => ∑ ω,
    if R e (a (left e) ω) (a (right e) ω)
      then min ((f (left e) ω) ^ 2) ((f (right e) ω) ^ 2) else 0
theorem pairEn_le_padded [DecidableEq V] (ν : FinDist E)
    (left right : E → V) (R : E → A → A → Bool)
    (a : V → Ω → A) (f : V → Ω → ℝ)
    (hf : ∀ v ω, 0 ≤ f v ω) (fallback : A) :
    pairEn ν left right R a f ≤
      pairEn ν left right R (paddedLbl a fallback) (paddedAmplitude f) := by
  unfold pairEn FinDist.exp
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (ν.nonneg e)
  dsimp only
  rw [Fintype.sum_sum_type]
  simp only [paddedLbl, paddedAmplitude]
  have hnonneg : 0 ≤ ∑ w : V,
      if R e fallback fallback then
        (if left e = w then Real.sqrt (1 - rowSquareMass f (left e)) else 0) *
          (if right e = w then Real.sqrt (1 - rowSquareMass f (right e)) else 0)
      else 0 := by
    apply Finset.sum_nonneg
    intro w _
    split
    · exact mul_nonneg (paddedAmplitude_nonneg f hf (left e) (Sum.inr w))
        (paddedAmplitude_nonneg f hf (right e) (Sum.inr w))
    · exact le_rfl
  exact le_add_of_nonneg_right hnonneg
end
open scoped BigOperators
open Fdns.Games
variable {V A Ω E : Type*} [Fintype V] [Fintype Ω] [Fintype E]
omit [Fintype V] in
theorem pairQuadraticMass_eq_one (ν : FinDist E) (left right : E → V)
    (f : V → Ω → ℝ) (hrow : ∀ v, rowSquareMass f v = 1) :
    Analytic.quadraticMass (fun p : E × Ω => ν.weight p.1)
      (fun p => f (left p.1) p.2) (fun p => f (right p.1) p.2) = 1 := by
  unfold Analytic.quadraticMass
  rw [Fintype.sum_prod_type]
  have he (e : E) :
      (∑ ω, ν.weight e * ((f (left e) ω) ^ 2 + (f (right e) ω) ^ 2) / 2) =
        ν.weight e := by
    calc
      _ = ν.weight e *
          ((∑ ω, (f (left e) ω) ^ 2) + (∑ ω, (f (right e) ω) ^ 2)) / 2 := by
        simp only [div_eq_mul_inv, mul_add, add_mul, Finset.sum_add_distrib,
          Finset.mul_sum, Finset.sum_mul]
      _ = ν.weight e := by
        change ν.weight e * (rowSquareMass f (left e) + rowSquareMass f (right e)) / 2 = _
        rw [hrow, hrow]
        ring
  simp_rw [he]
  exact ν.normalized
omit [Fintype V] in
theorem pairGatedCorrelation_eq_en (ν : FinDist E) (left right : E → V)
    (R : E → A → A → Bool) (a : V → Ω → A) (f : V → Ω → ℝ) :
    Analytic.gatedCorrelation (fun p : E × Ω => ν.weight p.1)
      (fun p => f (left p.1) p.2) (fun p => f (right p.1) p.2)
      (fun p => R p.1 (a (left p.1) p.2) (a (right p.1) p.2)) =
      pairEn ν left right R a f := by
  simp only [Analytic.gatedCorrelation, pairEn, FinDist.exp,
    Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero, mul_assoc]
omit [Fintype V] in
theorem pairGatedMinimum_eq_overlap (ν : FinDist E) (left right : E → V)
    (R : E → A → A → Bool) (a : V → Ω → A) (f : V → Ω → ℝ) :
    Analytic.gatedMinimum (fun p : E × Ω => ν.weight p.1)
      (fun p => f (left p.1) p.2) (fun p => f (right p.1) p.2)
      (fun p => R p.1 (a (left p.1) p.2) (a (right p.1) p.2)) =
      pairOverlap ν left right R a f := by
  simp only [Analytic.gatedMinimum, pairOverlap, FinDist.exp,
    Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero]
omit [Fintype V] in
theorem pairEn_le_one_of_unit_rows (ν : FinDist E) (left right : E → V)
    (R : E → A → A → Bool) (a : V → Ω → A) (f : V → Ω → ℝ)
    (hrow : ∀ v, rowSquareMass f v = 1) : pairEn ν left right R a f ≤ 1 := by
  have h := Analytic.gatedCorrelation_le_mass (fun p : E × Ω => ν.weight p.1)
    (fun p => f (left p.1) p.2) (fun p => f (right p.1) p.2)
    (fun p => R p.1 (a (left p.1) p.2) (a (right p.1) p.2))
    (fun p => ν.nonneg p.1)
  rw [pairGatedCorrelation_eq_en, pairQuadraticMass_eq_one ν left right f hrow] at h
  exact h
omit [Fintype V] in
theorem pairOverlap_ge_en (ν : FinDist E) (left right : E → V)
    (R : E → A → A → Bool) (a : V → Ω → A) (f : V → Ω → ℝ)
    (hf : ∀ v ω, 0 ≤ f v ω) (hrow : ∀ v, rowSquareMass f v = 1) :
    1 - Real.sqrt (2 * (1 - pairEn ν left right R a f)) ≤
      pairOverlap ν left right R a f := by
  have h := Analytic.gatedMinimum_unit_mass (fun p : E × Ω => ν.weight p.1)
    (fun p => f (left p.1) p.2) (fun p => f (right p.1) p.2)
    (fun p => R p.1 (a (left p.1) p.2) (a (right p.1) p.2))
    (fun p => ν.nonneg p.1) (fun p => hf (left p.1) p.2)
    (fun p => hf (right p.1) p.2) (pairQuadraticMass_eq_one ν left right f hrow)
  rw [pairGatedCorrelation_eq_en, pairGatedMinimum_eq_overlap] at h
  exact h
end MCG.Rep
end
end OAI
end
section
namespace OAI
noncomputable section
namespace MCG.Fdns.CorrelatedSampling
section
def firstAccepted {σ : Type*} (accept : σ → Bool) : List σ → Option σ
  | [] => none
  | proposal :: rest =>
      if accept proposal then some proposal else firstAccepted accept rest
theorem first_union_common {σ : Type*} (left right : σ → Bool)
    (proposals : List σ) (proposal : σ)
    (hfirst : firstAccepted (fun s => left s || right s) proposals = some proposal)
    (hleft : left proposal = true) (hright : right proposal = true) :
    firstAccepted left proposals = some proposal ∧
      firstAccepted right proposals = some proposal := by
  induction proposals with
  | nil => simp [firstAccepted] at hfirst
  | cons head tail ih =>
      by_cases hl : left head = true
      · have heq : head = proposal := by
          simpa [firstAccepted, hl] using hfirst
        subst head
        simp [firstAccepted, hleft, hright]
      · by_cases hr : right head = true
        · have heq : head = proposal := by
            simpa [firstAccepted, hl, hr] using hfirst
          subst head
          exact False.elim (hl hleft)
        · have htail : firstAccepted (fun s => left s || right s) tail = some proposal := by
            simpa [firstAccepted, hl, hr] using hfirst
          simpa [firstAccepted, hl, hr] using ih htail
variable {α : Type*} [Fintype α]
end
section
variable {σ : Type*} [Fintype σ]
def eventMass (w : σ → ℝ) (event : σ → Bool) : ℝ :=
  ∑ s, if event s then w s else 0
theorem eventMass_nonneg (w : σ → ℝ) (event : σ → Bool) (hw : ∀ s, 0 ≤ w s) :
    0 ≤ eventMass w event := by
  apply Finset.sum_nonneg
  intro s _
  split <;> simp_all
theorem eventMass_complement (w : σ → ℝ) (event : σ → Bool)
    (hw : ∑ s, w s = 1) :
    eventMass w event + eventMass w (fun s => !(event s)) = 1 := by
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  calc
    ∑ s, ((if event s then w s else 0) + (if !event s then w s else 0)) = ∑ s, w s := by
      apply Finset.sum_congr rfl
      intro s _
      cases event s <;> simp
    _ = 1 := hw
def geometricMass (r : ℝ) : Nat → ℝ
  | 0 => 0
  | n + 1 => 1 + r * geometricMass r n
theorem geometricMass_identity (r : ℝ) (n : Nat) :
    (1 - r) * geometricMass r n = 1 - r ^ n := by
  induction n with
  | zero => simp [geometricMass]
  | succ n ih =>
      simp only [geometricMass, pow_succ]
      calc
        (1 - r) * (1 + r * geometricMass r n) =
            (1 - r) + r * ((1 - r) * geometricMass r n) := by ring
        _ = 1 - r ^ n * r := by rw [ih]; ring
def firstHitWeight (w : σ → ℝ) (accept : σ → Bool) : Nat → Option σ → ℝ
  | 0, none => 1
  | 0, some _ => 0
  | n + 1, none => eventMass w (fun s => !(accept s)) * firstHitWeight w accept n none
  | n + 1, some s =>
      (if accept s then w s else 0) +
        eventMass w (fun s => !(accept s)) * firstHitWeight w accept n (some s)
theorem firstHitWeight_some (w : σ → ℝ) (accept : σ → Bool) (n : Nat) (s : σ) :
    firstHitWeight w accept n (some s) =
      (if accept s then w s else 0) *
        geometricMass (eventMass w (fun s => !(accept s))) n := by
  induction n with
  | zero => simp [firstHitWeight, geometricMass]
  | succ n ih =>
      rw [firstHitWeight, geometricMass, ih]
      ring
def goodFirstMass (w : σ → ℝ) (accept good : σ → Bool) (n : Nat) : ℝ :=
  ∑ s, if good s then firstHitWeight w accept n (some s) else 0
theorem goodFirstMass_eq (w : σ → ℝ) (accept good : σ → Bool) (n : Nat) :
    goodFirstMass w accept good n =
      eventMass w (fun s => accept s && good s) *
        geometricMass (eventMass w (fun s => !(accept s))) n := by
  unfold goodFirstMass eventMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [firstHitWeight_some]
  cases ha : accept s <;> cases hg : good s <;> simp [ha, hg, eventMass]
theorem goodFirstMass_exact (w : σ → ℝ) (accept good : σ → Bool)
    (hw : ∑ s, w s = 1) (ha : eventMass w accept ≠ 0) (n : Nat) :
    goodFirstMass w accept good n =
      eventMass w (fun s => accept s && good s) / eventMass w accept *
        (1 - eventMass w (fun s => !(accept s)) ^ n) := by
  rw [goodFirstMass_eq]
  have hc := eventMass_complement w accept hw
  have hg := geometricMass_identity (eventMass w (fun s => !(accept s))) n
  have hgeom : eventMass w accept *
      geometricMass (eventMass w (fun s => !(accept s))) n =
      1 - eventMass w (fun s => !(accept s)) ^ n := by
    have heq : eventMass w accept = 1 - eventMass w (fun s => !(accept s)) := by linarith
    rw [heq, hg]
  rw [← hgeom]
  field_simp
theorem commonMass_le_acceptMass (w : σ → ℝ) (accept good : σ → Bool)
    (hw : ∀ s, 0 ≤ w s) :
    eventMass w (fun s => accept s && good s) ≤ eventMass w accept := by
  apply Finset.sum_le_sum
  intro s _
  cases ha : accept s <;> cases hg : good s <;> simp [ha, hg, hw s]
theorem goodFirstMass_lower_bound (w : σ → ℝ) (accept good : σ → Bool)
    (hw : ∀ s, 0 ≤ w s) (hw_sum : ∑ s, w s = 1)
    (ha : 0 < eventMass w accept) (n : Nat) :
    eventMass w (fun s => accept s && good s) / eventMass w accept -
        eventMass w (fun s => !(accept s)) ^ n ≤ goodFirstMass w accept good n := by
  rw [goodFirstMass_exact w accept good hw_sum (ne_of_gt ha) n]
  have hratio : eventMass w (fun s => accept s && good s) / eventMass w accept ≤ 1 := by
    apply (div_le_one ha).2
    exact commonMass_le_acceptMass w accept good hw
  have htail : 0 ≤ eventMass w (fun s => !(accept s)) ^ n :=
    pow_nonneg (eventMass_nonneg w (fun s => !(accept s)) hw) n
  nlinarith
def traceAverage (w : σ → ℝ) : Nat → (List σ → ℝ) → ℝ
  | 0, observable => observable []
  | n + 1, observable => ∑ s, w s * traceAverage w n (fun tail => observable (s :: tail))
theorem traceAverage_const (w : σ → ℝ) (hw : ∑ s, w s = 1) (n : Nat) (c : ℝ) :
    traceAverage w n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [traceAverage, ih, ← Finset.sum_mul, hw]
theorem traceAverage_mono (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (n : Nat)
    (f g : List σ → ℝ) (hfg : ∀ xs, f xs ≤ g xs) :
    traceAverage w n f ≤ traceAverage w n g := by
  induction n generalizing f g with
  | zero => exact hfg []
  | succ n ih =>
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left
        (ih (fun tail => f (s :: tail)) (fun tail => g (s :: tail))
          (fun tail => hfg (s :: tail))) (hw s)
theorem traceAverage_sum {ι : Type*} [Fintype ι] (w : σ → ℝ) (n : Nat)
    (f : ι → List σ → ℝ) :
    traceAverage w n (fun xs => ∑ i, f i xs) = ∑ i, traceAverage w n (f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
      simp only [traceAverage]
      simp_rw [ih, Finset.mul_sum]
      exact Finset.sum_comm
variable [DecidableEq σ]
theorem firstAccepted_law (w : σ → ℝ) (accept : σ → Bool)
    (hw : ∑ s, w s = 1) (n : Nat) (out₀ : Option σ) :
    traceAverage w n (fun proposals =>
      if firstAccepted accept proposals = out₀ then 1 else 0) =
      firstHitWeight w accept n out₀ := by
  classical
  induction n generalizing out₀ with
  | zero => cases out₀ <;> simp [traceAverage, firstAccepted, firstHitWeight]
  | succ n ih =>
      have hstep : traceAverage w (n + 1) (fun proposals =>
          if firstAccepted accept proposals = out₀ then 1 else 0) =
          ∑ s, w s * (if accept s then (if some s = out₀ then 1 else 0)
            else firstHitWeight w accept n out₀) := by
        unfold traceAverage
        apply Finset.sum_congr rfl
        intro s _
        congr 1
        by_cases hs : accept s = true
        · simp [firstAccepted, hs, traceAverage_const w hw]
        · simpa [firstAccepted, hs] using ih out₀
      rw [hstep]
      cases out₀ with
      | none =>
          simp only [Option.some_ne_none, ite_false, firstHitWeight]
          rw [eventMass, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro s _
          cases accept s <;> simp
      | some t =>
          simp only [Option.some.injEq, firstHitWeight]
          calc
            ∑ s, w s * (if accept s then (if s = t then 1 else 0)
                else firstHitWeight w accept n (some t)) =
              ∑ s, ((if s = t then (if accept s then w s else 0) else 0) +
                (if !(accept s) then w s else 0) * firstHitWeight w accept n (some t)) := by
                  apply Finset.sum_congr rfl
                  intro s _
                  by_cases he : s = t
                  · subst s
                    by_cases hs : accept t = true <;> simp [hs]
                  · by_cases hs : accept s = true <;> simp [hs, he]
            _ = (if accept t then w t else 0) +
                eventMass w (fun s => !(accept s)) * firstHitWeight w accept n (some t) := by
                  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
                  simp [eventMass]
def goodFirstIndicator (accept good : σ → Bool) (proposals : List σ) : ℝ :=
  match firstAccepted accept proposals with
  | none => 0
  | some s => if good s then 1 else 0
theorem goodFirstIndicator_expansion (accept good : σ → Bool) (proposals : List σ) :
    goodFirstIndicator accept good proposals =
      ∑ s, if good s then (if firstAccepted accept proposals = some s then 1 else 0) else 0 := by
  classical
  cases h : firstAccepted accept proposals with
  | none => simp [goodFirstIndicator, h]
  | some t =>
      simp only [goodFirstIndicator, h, Option.some.injEq]
      calc
        (if good t then (1 : ℝ) else 0) =
            ∑ s, if t = s then (if good s then (1 : ℝ) else 0) else 0 := by simp
        _ = ∑ s, if good s then (if t = s then (1 : ℝ) else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro s _
          by_cases hg : good s = true <;> by_cases ht : t = s <;> simp [hg, ht]
theorem goodFirstIndicator_law (w : σ → ℝ) (accept good : σ → Bool)
    (hw : ∑ s, w s = 1) (n : Nat) :
    traceAverage w n (goodFirstIndicator accept good) = goodFirstMass w accept good n := by
  classical
  change traceAverage w n (fun xs => goodFirstIndicator accept good xs) = _
  simp_rw [goodFirstIndicator_expansion]
  rw [traceAverage_sum]
  unfold goodFirstMass
  apply Finset.sum_congr rfl
  intro s _
  by_cases hg : good s = true
  · simpa [hg] using firstAccepted_law w accept hw n (some s)
  · simp [hg, traceAverage_const w hw]
end
structure ThrInterval where
  lo : ℝ
  hi : ℝ
  valid : lo ≤ hi
def splitPoint (I : ThrInterval) (t : ℝ) : ℝ := max I.lo (min t I.hi)
def splitLeft (I : ThrInterval) (t : ℝ) : ThrInterval :=
  ⟨I.lo, splitPoint I t, le_max_left _ _⟩
def splitRight (I : ThrInterval) (t : ℝ) : ThrInterval :=
  ⟨splitPoint I t, I.hi, max_le I.valid (min_le_right _ _)⟩
def cutAt (r : ℝ) (I : ThrInterval) : Prop := I.hi ≤ r ∨ r ≤ I.lo
def intervalCDF (r : ℝ) (I : ThrInterval) : ℝ := min r I.hi - min r I.lo
theorem split_cdf (I : ThrInterval) (t r : ℝ) :
    intervalCDF r (splitLeft I t) + intervalCDF r (splitRight I t) = intervalCDF r I := by
  unfold intervalCDF splitLeft splitRight
  ring
theorem accepted_interval_mass (I : ThrInterval) (r : ℝ) (hc : cutAt r I) :
    (if I.lo < r then I.hi - I.lo else 0) = intervalCDF r I := by
  by_cases hl : I.lo < r
  · have hu : I.hi ≤ r := hc.resolve_right (not_le_of_gt hl)
    simp [hl, intervalCDF, min_eq_right hu, min_eq_right (le_of_lt hl)]
  · have hr : r ≤ I.lo := le_of_not_gt hl
    simp [hl, intervalCDF, min_eq_left hr, min_eq_left (hr.trans I.valid)]
theorem splitLeft_cut (I : ThrInterval) (t : ℝ) : cutAt t (splitLeft I t) := by
  by_cases h : I.lo ≤ t
  · exact Or.inl (max_le h (min_le_left _ _))
  · exact Or.inr (le_of_lt (lt_of_not_ge h))
theorem splitRight_cut (I : ThrInterval) (t : ℝ) : cutAt t (splitRight I t) := by
  by_cases h : t ≤ I.hi
  · right
    change t ≤ max I.lo (min t I.hi)
    rw [min_eq_left h]
    exact le_max_right _ _
  · exact Or.inl (le_of_lt (lt_of_not_ge h))
theorem splitLeft_preserves_cut (I : ThrInterval) (t r : ℝ) (h : cutAt r I) :
    cutAt r (splitLeft I t) := by
  rcases h with h | h
  · exact Or.inl ((max_le I.valid (min_le_right _ _)).trans h)
  · exact Or.inr h
theorem splitRight_preserves_cut (I : ThrInterval) (t r : ℝ) (h : cutAt r I) :
    cutAt r (splitRight I t) := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (le_max_left _ _))
def splitAll (t : ℝ) : List ThrInterval → List ThrInterval
  | [] => []
  | I :: rest => splitLeft I t :: splitRight I t :: splitAll t rest
def unitThrInterval : ThrInterval := ⟨0, 1, by norm_num⟩
def thrPartition : List ℝ → List ThrInterval
  | [] => [unitThrInterval]
  | t :: rest => splitAll t (thrPartition rest)
def sumOnIntervals (f : ThrInterval → ℝ) : List ThrInterval → ℝ
  | [] => 0
  | I :: rest => f I + sumOnIntervals f rest
theorem sumOn_splitAll (f : ThrInterval → ℝ) (t : ℝ)
    (hf : ∀ I, f (splitLeft I t) + f (splitRight I t) = f I)
    (intervals : List ThrInterval) :
    sumOnIntervals f (splitAll t intervals) = sumOnIntervals f intervals := by
  induction intervals with
  | nil => rfl
  | cons I rest ih =>
      simp only [splitAll, sumOnIntervals, ih]
      rw [← add_assoc, hf]
theorem partition_sum (f : ThrInterval → ℝ)
    (hf : ∀ t I, f (splitLeft I t) + f (splitRight I t) = f I)
    (thrs : List ℝ) :
    sumOnIntervals f (thrPartition thrs) = f unitThrInterval := by
  induction thrs with
  | nil => simp [thrPartition, sumOnIntervals]
  | cons t rest ih =>
      rw [thrPartition, sumOn_splitAll f t (hf t), ih]
theorem partition_total_mass (thrs : List ℝ) :
    sumOnIntervals (fun I => I.hi - I.lo) (thrPartition thrs) = 1 := by
  have h := partition_sum (fun I => I.hi - I.lo)
    (fun t I => by simp only [splitLeft, splitRight]; ring) thrs
  simpa [unitThrInterval] using h
theorem partition_cdf (thrs : List ℝ) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    sumOnIntervals (intervalCDF r) (thrPartition thrs) = r := by
  have h := partition_sum (intervalCDF r) (fun t I => split_cdf I t r) thrs
  simpa [intervalCDF, unitThrInterval, min_eq_left h1, min_eq_right h0] using h
theorem splitAll_new_cuts (intervals : List ThrInterval) (t : ℝ) :
    ∀ I ∈ splitAll t intervals, cutAt t I := by
  induction intervals with
  | nil => intro I h; simp [splitAll] at h
  | cons J rest ih =>
      intro I h
      rcases List.mem_cons.mp h with h | h
      · subst I; exact splitLeft_cut J t
      · rcases List.mem_cons.mp h with h | h
        · subst I; exact splitRight_cut J t
        · exact ih I h
theorem splitAll_preserves_cuts (intervals : List ThrInterval) (t r : ℝ) :
    (∀ I ∈ intervals, cutAt r I) → ∀ I ∈ splitAll t intervals, cutAt r I := by
  induction intervals with
  | nil => intro _ I h; simp [splitAll] at h
  | cons J rest ih =>
      intro hc I h
      have hJ : cutAt r J := hc J (by simp)
      have hrest : ∀ K ∈ rest, cutAt r K := fun K hK => hc K (by simp [hK])
      rcases List.mem_cons.mp h with h | h
      · subst I; exact splitLeft_preserves_cut J t r hJ
      · rcases List.mem_cons.mp h with h | h
        · subst I; exact splitRight_preserves_cut J t r hJ
        · exact ih hrest I h
theorem partition_cuts (thrs : List ℝ) (r : ℝ) :
    r ∈ thrs → ∀ I ∈ thrPartition thrs, cutAt r I := by
  induction thrs with
  | nil => intro hr; simp at hr
  | cons t rest ih =>
      intro hr
      rcases List.mem_cons.mp hr with h | h
      · subst r; exact splitAll_new_cuts (thrPartition rest) t
      · exact splitAll_preserves_cuts (thrPartition rest) t r (ih h)
theorem sumOnIntervals_congr (f g : ThrInterval → ℝ) (intervals : List ThrInterval) :
    (∀ I ∈ intervals, f I = g I) → sumOnIntervals f intervals = sumOnIntervals g intervals := by
  induction intervals with
  | nil => intro _; rfl
  | cons J rest ih =>
      intro h
      have hJ := h J (by simp)
      have hr : ∀ I ∈ rest, f I = g I := fun I hI => h I (by simp [hI])
      simp only [sumOnIntervals, hJ, ih hr]
theorem partition_acceptance_mass (thrs : List ℝ) (r : ℝ)
    (hr : r ∈ thrs) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    sumOnIntervals (fun I => if I.lo < r then I.hi - I.lo else 0)
      (thrPartition thrs) = r := by
  calc
    _ = sumOnIntervals (intervalCDF r) (thrPartition thrs) :=
      sumOnIntervals_congr _ _ _ (fun I hI =>
        accepted_interval_mass I r (partition_cuts thrs r hr I hI))
    _ = r := partition_cdf thrs r h0 h1
theorem sum_interval_get (f : ThrInterval → ℝ) (intervals : List ThrInterval) :
    (∑ i : Fin intervals.length, f intervals[i]) = sumOnIntervals f intervals := by
  induction intervals with
  | nil => simp [sumOnIntervals]
  | cons I rest ih =>
      simpa [Fin.sum_univ_succ, sumOnIntervals] using congrArg (fun x : ℝ => f I + x) ih
variable {α : Type*} [Fintype α]
private theorem sum_div_const_inline_Rectangle {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℝ) :
    (∑ i, f i) / c = ∑ i, f i / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]
abbrev RectangleSeed (thrs : List ℝ) (α : Type*) :=
  α × Fin (thrPartition thrs).length
def rectangleWeight (thrs : List ℝ) (seed : RectangleSeed thrs α) : ℝ :=
  ((thrPartition thrs)[seed.2].hi - (thrPartition thrs)[seed.2].lo) /
    (Fintype.card α : ℝ)
def rectangleAccept (thrs : List ℝ) (density : α → ℝ)
    (seed : RectangleSeed thrs α) : Bool :=
  decide ((thrPartition thrs)[seed.2].lo < density seed.1)
theorem rectangleWeight_nonneg (thrs : List ℝ) (seed : RectangleSeed thrs α) :
    0 ≤ rectangleWeight thrs seed :=
  div_nonneg (sub_nonneg.mpr ((thrPartition thrs)[seed.2].valid)) (by positivity)
theorem rectangleWeight_normalized [Nonempty α] (thrs : List ℝ) :
    ∑ seed : RectangleSeed thrs α, rectangleWeight thrs seed = 1 := by
  rw [Fintype.sum_prod_type]
  have hrow (a : α) : (∑ i, rectangleWeight thrs (a, i)) =
      1 / (Fintype.card α : ℝ) := by
    unfold rectangleWeight
    rw [← sum_div_const_inline_Rectangle, sum_interval_get (fun I => I.hi - I.lo), partition_total_mass]
  simp_rw [hrow]
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [hc]
def rectangleDist [Nonempty α] (thrs : List ℝ) :
    Games.FinDist (RectangleSeed thrs α) where
  weight := rectangleWeight thrs
  nonneg := rectangleWeight_nonneg thrs
  normalized := rectangleWeight_normalized thrs
theorem rectangle_row_mass (thrs : List ℝ) (density : α → ℝ) (a : α)
    (hm : density a ∈ thrs) (h0 : 0 ≤ density a) (h1 : density a ≤ 1) :
    (∑ i, if rectangleAccept thrs density (a, i) then
      rectangleWeight thrs (a, i) else 0) = density a / (Fintype.card α : ℝ) := by
  calc
    _ = (∑ i : Fin (thrPartition thrs).length,
        if (thrPartition thrs)[i].lo < density a then
          (thrPartition thrs)[i].hi - (thrPartition thrs)[i].lo else 0) /
        (Fintype.card α : ℝ) := by
      rw [sum_div_const_inline_Rectangle]
      apply Finset.sum_congr rfl
      intro i _
      simp [rectangleAccept, rectangleWeight, ite_div]
    _ = density a / (Fintype.card α : ℝ) := by
      rw [sum_interval_get (fun I => if I.lo < density a then I.hi - I.lo else 0),
        partition_acceptance_mass thrs (density a) hm h0 h1]
theorem rectangle_acceptance_mass (thrs : List ℝ) (density : α → ℝ)
    (hm : ∀ a, density a ∈ thrs) (h0 : ∀ a, 0 ≤ density a)
    (h1 : ∀ a, density a ≤ 1) :
    eventMass (rectangleWeight thrs) (rectangleAccept thrs density) =
      (∑ a, density a) / (Fintype.card α : ℝ) := by
  unfold eventMass
  rw [Fintype.sum_prod_type]
  simp_rw [rectangle_row_mass thrs density _ (hm _) (h0 _) (h1 _)]
  rw [sum_div_const_inline_Rectangle]
omit [Fintype α] in theorem rectangle_and (thrs : List ℝ) (p q : α → ℝ) :
    (fun seed => rectangleAccept thrs p seed && rectangleAccept thrs q seed) =
      rectangleAccept thrs (fun a => min (p a) (q a)) := by
  funext seed
  simp [rectangleAccept]
omit [Fintype α] in theorem rectangle_or (thrs : List ℝ) (p q : α → ℝ) :
    (fun seed => rectangleAccept thrs p seed || rectangleAccept thrs q seed) =
      rectangleAccept thrs (fun a => max (p a) (q a)) := by
  funext seed
  simp [rectangleAccept]
theorem min_mem_thrs (thrs : List ℝ) {x y : ℝ} (hx : x ∈ thrs)
    (hy : y ∈ thrs) : min x y ∈ thrs := by
  by_cases h : x ≤ y <;> simp [min_def, h, hx, hy]
end MCG.Fdns.CorrelatedSampling
end
end OAI
end
section
namespace OAI
noncomputable section
namespace MCG.Fdns.CorrelatedSampling
section
variable {σ α : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]
def localSample (accept : σ → Bool) (decode : σ → α) (fallback : α)
    (proposals : List σ) : α :=
  ((firstAccepted accept proposals).map decode).getD fallback
def goodLbl (left right : σ → Bool) (decode : σ → α) (a : α) (s : σ) : Bool :=
  (left s && right s) && decide (decode s = a)
omit [DecidableEq σ] in theorem union_goodLbl_mass
    (w : σ → ℝ) (left right : σ → Bool) (decode : σ → α) (a : α) :
    eventMass w (fun s => (left s || right s) && goodLbl left right decode a s) =
      eventMass w (goodLbl left right decode a) := by
  unfold eventMass
  apply Finset.sum_congr rfl
  intro s _
  cases hl : left s <;> cases hr : right s <;> simp [goodLbl, hl, hr]
variable [Fintype α] [Nonempty α]
end
open scoped BigOperators
variable {Q₁ Q₂ S : Type*} [Fintype Q₁] [Fintype Q₂] [Fintype S]
end MCG.Fdns.CorrelatedSampling
namespace MCG.Fdns.Information
section
open scoped BigOperators
variable {α : Type*} [Fintype α]
end
open scoped BigOperators
variable {α β : Type*} [Fintype α] [Fintype β]
end MCG.Fdns.Information
namespace MCG.Fdns.Games.FinDist
open scoped BigOperators
variable {Ω : Type*} [Fintype Ω]
end MCG.Fdns.Games.FinDist
namespace MCG.Fdns.Games
open scoped BigOperators
namespace FinDist
variable {Ω : Type*} [Fintype Ω]
end FinDist
namespace Game
variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  {n : Nat}
end Game
end MCG.Fdns.Games
end
end OAI
end
section
namespace OAI
noncomputable section
namespace MCG.Fdns.Rep
section
open scoped BigOperators
open Information
end
open scoped BigOperators
open Games
universe u
def TraceSeed (σ : Type u) : Nat → Type u
  | 0 => PUnit
  | n + 1 => σ × TraceSeed σ n
instance traceSeedFintype {σ : Type*} [Fintype σ] (n : Nat) : Fintype (TraceSeed σ n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih => exact inferInstanceAs (Fintype (σ × TraceSeed σ n))
instance traceSeedUniqueZero {σ : Type*} : Unique (TraceSeed σ 0) :=
  inferInstanceAs (Unique PUnit)
def traceList {σ : Type*} : (n : Nat) → TraceSeed σ n → List σ
  | 0, _ => []
  | n + 1, seed => seed.1 :: traceList n seed.2
def traceSeedLaw {σ : Type*} [Fintype σ] (μ : FinDist σ) :
    (n : Nat) → FinDist (TraceSeed σ n)
  | 0 => { weight := fun _ => 1, nonneg := by intro; norm_num,
           normalized := by simp }
  | n + 1 => μ.product (traceSeedLaw μ n)
theorem traceSeedLaw_exp {σ : Type*} [Fintype σ]
    (μ : FinDist σ) (n : Nat) (f : List σ → ℝ) :
    (traceSeedLaw μ n).exp (fun seed => f (traceList n seed)) =
      CorrelatedSampling.traceAverage μ.weight n f := by
  induction n generalizing f with
  | zero => simp [traceSeedLaw, traceList, FinDist.exp,
      CorrelatedSampling.traceAverage]
  | succ n ih =>
      change (μ.product (traceSeedLaw μ n)).exp
        (fun seed => f (seed.1 :: traceList n seed.2)) = _
      rw [FinDist.exp_Prod]
      simp only [CorrelatedSampling.traceAverage, FinDist.exp]
      apply Finset.sum_congr rfl
      intro s _
      congr 1
      exact ih (fun xs => f (s :: xs))
open CorrelatedSampling
variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
  [Nonempty S] [DecidableEq S]
end MCG.Fdns.Rep
namespace MCG.Rep
section
open MCG.Fdns.Games
open MCG.Fdns.CorrelatedSampling
open MCG.Fdns.Rep
open scoped BigOperators
variable {V S A : Type*} [Fintype V] [Fintype S] [Fintype A]
def partialPairMass (μ : FinDist S) (accept : V → S → Bool)
    (lbl : V → S → A) (R : V → V → A → A → Bool) (x y : V) : ℝ :=
  μ.prob (fun s => accept x s && accept y s && R x y (lbl x s) (lbl y s))
def partialEdgeMass {E : Type*} (μ : FinDist S) (accept : V → S → Bool)
    (lbl : V → S → A) (left right : E → V) (R : E → A → A → Bool) (e : E) : ℝ :=
  μ.prob (fun s => accept (left e) s && accept (right e) s &&
    R e (lbl (left e) s) (lbl (right e) s))
def partialLblScore {E : Type*} [Fintype E] (ν : FinDist E)
    (left right : E → V) (R : E → A → A → Bool) (f : V → A) : ℝ :=
  ν.prob (fun e => R e (f (left e)) (f (right e)))
def partialSample (accept : V → S → Bool) (lbl : V → S → A)
    (fallback : A) (proposals : List S) (v : V) : A :=
  localSample (accept v) (lbl v) fallback proposals
private theorem exp_mono_inline_RoundingSampling' {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.exp f ≤ μ.exp g := by
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)
private theorem exp_const_inline_RoundingSampling' {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) (c : ℝ) : μ.exp (fun _ => c) = c := by
  simp [FinDist.exp, ← Finset.sum_mul, μ.normalized]
omit [Fintype V] [Fintype S] [Fintype A] in
private theorem first_good_relation_le_inline_RoundingSampling (accept : V → S → Bool)
    (lbl : V → S → A) (R : V → V → A → A → Bool)
    (fallback : A) (x y : V) (proposals : List S) :
    goodFirstIndicator (fun s => accept x s || accept y s)
      (fun s => accept x s && accept y s && R x y (lbl x s) (lbl y s)) proposals ≤
    (if R x y (partialSample accept lbl fallback proposals x)
      (partialSample accept lbl fallback proposals y) then 1 else 0) := by
  classical
  cases hfirst : firstAccepted (fun s => accept x s || accept y s) proposals with
  | none =>
      simp only [goodFirstIndicator, hfirst]
      split <;> norm_num
  | some s =>
      by_cases hg : (accept x s && accept y s && R x y (lbl x s) (lbl y s)) = true
      · have hp : (accept x s = true ∧ accept y s = true) ∧
            R x y (lbl x s) (lbl y s) = true := by simpa using hg
        have hs := first_union_common (accept x) (accept y) proposals s hfirst hp.1.1 hp.1.2
        simp [goodFirstIndicator, hfirst, partialSample, localSample,
          hs.1, hs.2, hp.1.1, hp.1.2, hp.2]
      · simp only [goodFirstIndicator, hfirst, hg, Bool.false_eq_true, ite_false]
        split <;> norm_num
omit [Fintype V] [Fintype A] in
private theorem partial_mass_bounds_inline_RoundingSampling (μ : FinDist S)
    (accept : V → S → Bool) (lbl : V → S → A)
    (R : V → V → A → A → Bool) (density : ℝ)
    (hdensity : ∀ v, μ.prob (accept v) = density) (x y : V) :
    0 ≤ partialPairMass μ accept lbl R x y ∧
    partialPairMass μ accept lbl R x y ≤ density ∧
    density ≤ μ.prob (fun s => accept x s || accept y s) ∧
    μ.prob (fun s => accept x s || accept y s) +
      partialPairMass μ accept lbl R x y ≤ 2 * density := by
  refine ⟨μ.prob_nonneg _, ?_, ?_, ?_⟩
  · rw [← hdensity x]
    apply μ.prob_mono
    intro s hs
    have hp : (accept x s = true ∧ accept y s = true) ∧
        R x y (lbl x s) (lbl y s) = true := by simpa using hs
    exact hp.1.1
  · rw [← hdensity x]
    exact μ.prob_mono (fun s hs => by simp [hs])
  · calc
      _ ≤ μ.prob (accept x) + μ.prob (accept y) := by
        unfold partialPairMass FinDist.prob
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro s _
        cases hx : accept x s <;> cases hy : accept y s <;>
          cases hr : R x y (lbl x s) (lbl y s) <;>
          simp [hx, hy, hr] ; linarith [μ.nonneg s]
      _ = 2 * density := by rw [hdensity x, hdensity y]; ring
private theorem partial_ratio_bound_inline_RoundingSampling {g u density : ℝ} (hdensity : 0 < density)
    (hg : 0 ≤ g) (_hgl : g ≤ density) (hlu : density ≤ u) (hug : u + g ≤ 2 * density) :
    2 * (g / density) - 1 ≤ g / u := by
  have hu : 0 < u := lt_of_lt_of_le hdensity hlu
  apply (le_div_iff₀ hu).2
  by_cases hsgn : 2 * (g / density) - 1 ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hsgn hu.le).trans hg
  · have hcoeff : 0 ≤ 2 * g - density := by
      have hd : 1 < 2 * g / density := by
        rw [mul_div_assoc]
        linarith
      have := (lt_div_iff₀ hdensity).mp hd
      linarith
    have hm := mul_le_mul_of_nonneg_left hug hcoeff
    have heq : (2 * (g / density) - 1) * u = ((2 * g - density) * u) / density := by
      field_simp [ne_of_gt hdensity]
    rw [heq]
    apply (div_le_iff₀ hdensity).2
    nlinarith [sq_nonneg (density - g)]
omit [Fintype V] [Fintype A] in
theorem partialSample_pair_lower (μ : FinDist S)
    (accept : V → S → Bool) (lbl : V → S → A)
    (R : V → V → A → A → Bool) (fallback : A) (density : ℝ)
    (hdensity₀ : 0 < density) (hdensity : ∀ v, μ.prob (accept v) = density)
    (x y : V) (n : Nat) :
    2 * (partialPairMass μ accept lbl R x y / density) - 1 - (1 - density) ^ n ≤
      traceAverage μ.weight n (fun proposals =>
        if R x y (partialSample accept lbl fallback proposals x)
          (partialSample accept lbl fallback proposals y) then 1 else 0) := by
  classical
  let union : S → Bool := fun s => accept x s || accept y s
  let good : S → Bool := fun s =>
    accept x s && accept y s && R x y (lbl x s) (lbl y s)
  obtain ⟨hg, hgl, hlu, hug⟩ := partial_mass_bounds_inline_RoundingSampling μ accept lbl R density hdensity x y
  have hu : 0 < eventMass μ.weight union := lt_of_lt_of_le hdensity₀ hlu
  have hm : eventMass μ.weight (fun s => union s && good s) =
      partialPairMass μ accept lbl R x y := by
    unfold eventMass partialPairMass FinDist.prob
    apply Finset.sum_congr rfl
    intro s _
    cases hx : accept x s <;> cases hy : accept y s <;> simp [union, good, hx, hy]
  have hfirst := goodFirstMass_lower_bound μ.weight union good
    μ.nonneg μ.normalized hu n
  rw [hm] at hfirst
  have hactual := traceAverage_mono μ.weight μ.nonneg n _ _
    (first_good_relation_le_inline_RoundingSampling accept lbl R fallback x y)
  rw [goodFirstIndicator_law μ.weight _ _ μ.normalized n] at hactual
  have hcompl := eventMass_complement μ.weight union μ.normalized
  have hre : eventMass μ.weight (fun s => !(union s)) ≤ 1 - density := by
    change density ≤ eventMass μ.weight union at hlu
    linarith
  have hp := pow_le_pow_left₀
    (eventMass_nonneg μ.weight (fun s => !(union s)) μ.nonneg) hre n
  have hr := partial_ratio_bound_inline_RoundingSampling hdensity₀ hg hgl hlu hug
  change 2 * (partialPairMass μ accept lbl R x y / density) - 1 ≤
    partialPairMass μ accept lbl R x y / eventMass μ.weight union at hr
  change goodFirstMass μ.weight union good n ≤ _ at hactual
  linarith
private theorem exp_partial_lower_inline_RoundingSampling {E : Type*} [Fintype E]
    (ν : FinDist E) (g : E → ℝ) (density tail : ℝ) :
    ν.exp (fun xy => 2 * (g xy / density) - 1 - tail) =
      2 * (ν.exp g / density) - 1 - tail := by
  unfold FinDist.exp
  calc
    _ = ∑ xy, (2 / density * (ν.weight xy * g xy) - (1 + tail) * ν.weight xy) := by
      apply Finset.sum_congr rfl
      intro xy _
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ν.normalized]
      ring
theorem exists_lbling_ge_partial {E : Type*} [Fintype E] [Nonempty V] [Nonempty A]
    (μ : FinDist S) (ν : FinDist E)
    (accept : V → S → Bool) (lbl : V → S → A)
    (left right : E → V) (R : E → A → A → Bool) (density : ℝ) (hdensity₀ : 0 < density)
    (hdensity : ∀ v, μ.prob (accept v) = density) :
    ∃ f : V → A,
      2 * (ν.exp (partialEdgeMass μ accept lbl left right R) / density) - 1 ≤
        partialLblScore ν left right R f := by
  classical
  let fallback : A := Classical.choice inferInstance
  obtain ⟨best, _, hbest⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (V → A))) Finset.univ_nonempty (partialLblScore ν left right R)
  have hmax (f : V → A) :
      partialLblScore ν left right R f ≤ partialLblScore ν left right R best := by
    rw [← hbest]
    exact Finset.le_sup' (partialLblScore ν left right R) (Finset.mem_univ f)
  have hbounded (n : Nat) :
      2 * (ν.exp (partialEdgeMass μ accept lbl left right R) / density) - 1 -
        (1 - density) ^ n ≤ partialLblScore ν left right R best := by
    let seeds := traceSeedLaw μ n
    let sample := fun seed => partialSample accept lbl fallback (traceList n seed)
    have hpoint (e : E) := partialSample_pair_lower μ accept lbl (fun _ _ => R e)
      fallback density hdensity₀ hdensity (left e) (right e) n
    change ∀ e : E, 2 * (partialEdgeMass μ accept lbl left right R e / density) - 1 -
      (1 - density) ^ n ≤ traceAverage μ.weight n (fun proposals =>
        if R e (partialSample accept lbl fallback proposals (left e))
          (partialSample accept lbl fallback proposals (right e)) then 1 else 0) at hpoint
    have hlower := exp_mono_inline_RoundingSampling' ν hpoint
    rw [exp_partial_lower_inline_RoundingSampling] at hlower
    have hswitch :
        ν.exp (fun e => traceAverage μ.weight n (fun proposals =>
          if R e (partialSample accept lbl fallback proposals (left e))
            (partialSample accept lbl fallback proposals (right e)) then 1 else 0)) =
        seeds.exp (fun seed => partialLblScore ν left right R (sample seed)) := by
      simp_rw [← traceSeedLaw_exp μ n]
      rw [FinDist.exp_comm]
      apply FinDist.exp_congr
      intro seed
      simp [partialLblScore, FinDist.prob,
        FinDist.exp, sample, mul_ite]
    rw [hswitch] at hlower
    have hupper := exp_mono_inline_RoundingSampling' seeds (fun seed => hmax (sample seed))
    rw [exp_const_inline_RoundingSampling'] at hupper
    exact hlower.trans hupper
  refine ⟨best, ?_⟩
  have hdensity₁ : density ≤ 1 := by
    rw [← hdensity (Classical.choice (inferInstance : Nonempty V))]
    exact μ.prob_le_one _
  by_contra hn
  have hgap : 0 <
      (2 * (ν.exp (partialEdgeMass μ accept lbl left right R) / density) - 1) -
        partialLblScore ν left right R best := sub_pos.mpr (lt_of_not_ge hn)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - density)
    (by linarith : 1 - density < 1)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hgap)).exists
  linarith [hbounded n]
end
open scoped BigOperators
open Fdns Games CorrelatedSampling
variable {V Ω A : Type*} [Fintype V] [Fintype Ω]
def thrLevels (f : V → Ω → ℝ) : List ℝ := by
  classical
  exact (Finset.univ : Finset (V × Ω)).toList.map (fun p => f p.1 p.2 ^ 2)
theorem square_mem_thrLevels (f : V → Ω → ℝ) (x : V) (ω : Ω) :
    f x ω ^ 2 ∈ thrLevels f := by
  classical
  apply List.mem_map.mpr
  exact ⟨(x, ω), by simp, rfl⟩
abbrev ThrSeed (f : V → Ω → ℝ) := RectangleSeed (thrLevels f) Ω
def thrDist [Nonempty Ω] (f : V → Ω → ℝ) :
    FinDist (ThrSeed f) := rectangleDist (thrLevels f)
def thrAccept (f : V → Ω → ℝ) (x : V) : ThrSeed f → Bool :=
  rectangleAccept (thrLevels f) (fun ω => f x ω ^ 2)
def thrLbl (f : V → Ω → ℝ) (a : V → Ω → A) (x : V)
    (seed : ThrSeed f) : A := a x seed.1
def thrRate (Ω : Type*) [Fintype Ω] : ℝ := 1 / Fintype.card Ω
theorem thrRate_positive [Nonempty Ω] : 0 < thrRate Ω := by
  unfold thrRate
  exact one_div_pos.mpr (by exact_mod_cast Fintype.card_pos (α := Ω))
omit [Fintype V] in
theorem square_le_one_of_row_norm (f : V → Ω → ℝ)
    (hnorm : ∀ x, ∑ ω, f x ω ^ 2 = 1) (x : V) (ω : Ω) : f x ω ^ 2 ≤ 1 := by
  calc
    _ ≤ ∑ t, f x t ^ 2 :=
      Finset.single_le_sum (fun t _ => sq_nonneg (f x t)) (Finset.mem_univ ω)
    _ = 1 := hnorm x
theorem thr_acceptance_mass [Nonempty Ω] (f : V → Ω → ℝ)
    (hnorm : ∀ x, ∑ ω, f x ω ^ 2 = 1) (x : V) :
    (thrDist f).prob (thrAccept f x) = thrRate Ω := by
  change eventMass (rectangleWeight (thrLevels f))
    (rectangleAccept (thrLevels f) (fun ω => f x ω ^ 2)) = _
  rw [rectangle_acceptance_mass (thrLevels f) _
    (square_mem_thrLevels f x) (fun ω => sq_nonneg (f x ω))
    (square_le_one_of_row_norm f hnorm x), hnorm x]
  rfl
theorem thr_good_pair_mass [Nonempty Ω] (f : V → Ω → ℝ)
    (hnorm : ∀ x, ∑ ω, f x ω ^ 2 = 1) (a : V → Ω → A)
    (x y : V) (R : A → A → Prop) [DecidableRel R] :
    (thrDist f).prob (fun seed =>
      (thrAccept f x seed && thrAccept f y seed) &&
        decide (R (thrLbl f a x seed) (thrLbl f a y seed))) =
      thrRate Ω * ∑ ω,
        if R (a x ω) (a y ω) then min (f x ω ^ 2) (f y ω ^ 2) else 0 := by
  classical
  change (∑ seed : RectangleSeed (thrLevels f) Ω,
    if (rectangleAccept (thrLevels f) (fun ω => f x ω ^ 2) seed &&
        rectangleAccept (thrLevels f) (fun ω => f y ω ^ 2) seed) &&
        decide (R (a x seed.1) (a y seed.1)) then
      rectangleWeight (thrLevels f) seed else 0) = _
  have hand := congrFun (rectangle_and (thrLevels f)
    (fun ω => f x ω ^ 2) (fun ω => f y ω ^ 2))
  simp_rw [hand]
  rw [Fintype.sum_prod_type]
  have hrow (ω : Ω) :
      (∑ i : Fin (thrPartition (thrLevels f)).length,
        if rectangleAccept (thrLevels f)
            (fun t => min (f x t ^ 2) (f y t ^ 2)) (ω, i) &&
            decide (R (a x ω) (a y ω)) then
          rectangleWeight (thrLevels f) (ω, i) else 0) =
        (if R (a x ω) (a y ω) then min (f x ω ^ 2) (f y ω ^ 2) else 0) /
          (Fintype.card Ω : ℝ) := by
    by_cases hR : R (a x ω) (a y ω)
    · simpa only [hR, decide_true, Bool.and_true, ite_true] using
        rectangle_row_mass (thrLevels f)
          (fun t => min (f x t ^ 2) (f y t ^ 2)) ω
          (min_mem_thrs _ (square_mem_thrLevels f x ω)
            (square_mem_thrLevels f y ω))
          (le_min (sq_nonneg _) (sq_nonneg _))
          ((min_le_left _ _).trans (square_le_one_of_row_norm f hnorm x ω))
    · simp [hR]
  simp_rw [hrow]
  simp only [thrRate, div_eq_mul_inv, one_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  exact mul_comm _ _
theorem thr_good_pair_mass_bool [Nonempty Ω] (f : V → Ω → ℝ)
    (hnorm : ∀ x, ∑ ω, f x ω ^ 2 = 1) (a : V → Ω → A)
    (x y : V) (R : A → A → Bool) :
    (thrDist f).prob (fun seed =>
      (thrAccept f x seed && thrAccept f y seed) &&
        R (thrLbl f a x seed) (thrLbl f a y seed)) =
      thrRate Ω * ∑ ω,
        if R (a x ω) (a y ω) then min (f x ω ^ 2) (f y ω ^ 2) else 0 := by
  simpa only [Bool.decide_eq_true] using
    thr_good_pair_mass f hnorm a x y (fun b c => R b c = true)
end MCG.Rep
end
end OAI
end
section
namespace OAI
noncomputable section
namespace MCG.Rep
section
open scoped BigOperators
open Fdns.Games
variable {V E A Ω : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype Ω]
  [Nonempty V] [Nonempty A] [Nonempty Ω]
omit [Fintype A] [Nonempty V] [Nonempty A] in
theorem thr_average_good_mass (ν : FinDist E)
    (left right : E → V) (R : E → A → A → Bool)
    (a : V → Ω → A) (f : V → Ω → ℝ)
    (hrow : ∀ v, rowSquareMass f v = 1) :
    ν.exp (partialEdgeMass (thrDist f)
      (thrAccept f) (thrLbl f a) left right R) =
      thrRate Ω * pairOverlap ν left right R a f := by
  unfold partialEdgeMass pairOverlap FinDist.exp
  simp_rw [thr_good_pair_mass_bool f hrow a]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring
theorem exists_lbling_high_value (ν : FinDist E)
    (left right : E → V) (R : E → A → A → Bool)
    (a : V → Ω → A) (f : V → Ω → ℝ)
    (hf : ∀ v ω, 0 ≤ f v ω) (hrow : ∀ v, rowSquareMass f v = 1) :
    ∃ lbls : V → A,
      1 - 2 * Real.sqrt (2 * (1 - pairEn ν left right R a f)) ≤
        partialLblScore ν left right R lbls := by
  obtain ⟨lbls, hlbls⟩ := exists_lbling_ge_partial
    (thrDist f) ν (thrAccept f) (thrLbl f a)
    left right R (thrRate Ω) thrRate_positive
    (thr_acceptance_mass f hrow)
  rw [thr_average_good_mass ν left right R a f hrow,
    mul_div_cancel_left₀ _ (ne_of_gt (thrRate_positive (Ω := Ω)))] at hlbls
  have hoverlap := pairOverlap_ge_en ν left right R a f hf hrow
  refine ⟨lbls, ?_⟩
  linarith
omit [Nonempty Ω] in
theorem exists_lbling_high_value_of_rows_le_one (ν : FinDist E)
    (left right : E → V) (R : E → A → A → Bool)
    (a : V → Ω → A) (f : V → Ω → ℝ)
    (hf : ∀ v ω, 0 ≤ f v ω) (hrow : ∀ v, rowSquareMass f v ≤ 1) :
    ∃ lbls : V → A,
      1 - 2 * Real.sqrt (2 * (1 - pairEn ν left right R a f)) ≤
        partialLblScore ν left right R lbls := by
  classical
  let fallback : A := Classical.choice inferInstance
  obtain ⟨lbls, hlbls⟩ := exists_lbling_high_value ν left right R
    (paddedLbl a fallback) (paddedAmplitude f)
    (paddedAmplitude_nonneg f hf) (paddedAmplitude_row f hrow)
  have hen := pairEn_le_padded ν left right R a f hf fallback
  have hsqrt := Real.sqrt_le_sqrt (show
      2 * (1 - pairEn ν left right R (paddedLbl a fallback) (paddedAmplitude f)) ≤
        2 * (1 - pairEn ν left right R a f) by linarith)
  exact ⟨lbls, (by linarith :
    1 - 2 * Real.sqrt (2 * (1 - pairEn ν left right R a f)) ≤
      1 - 2 * Real.sqrt
        (2 * (1 - pairEn ν left right R (paddedLbl a fallback)
          (paddedAmplitude f)))).trans hlbls⟩
omit [Nonempty Ω] in
theorem pairEn_le_of_lbling_gap (ν : FinDist E)
    (left right : E → V) (R : E → A → A → Bool)
    (a : V → Ω → A) (f : V → Ω → ℝ)
    (hf : ∀ v ω, 0 ≤ f v ω) (hrow : ∀ v, rowSquareMass f v ≤ 1)
    {g : ℝ} (hg : 0 < g)
    (hgap : ∀ lbls : V → A, partialLblScore ν left right R lbls ≤ 1 - g) :
    pairEn ν left right R a f ≤ 1 - g ^ 2 / 8 := by
  obtain ⟨lbls, hlbls⟩ := exists_lbling_high_value_of_rows_le_one
    ν left right R a f hf hrow
  have hbound := hlbls.trans (hgap lbls)
  have he : pairEn ν left right R a f ≤ 1 := by
    by_contra h
    have hneg : 2 * (1 - pairEn ν left right R a f) ≤ 0 := by linarith
    rw [Real.sqrt_eq_zero_of_nonpos hneg] at hbound
    linarith
  have hs := Real.sq_sqrt (show 0 ≤ 2 * (1 - pairEn ν left right R a f) by linarith)
  have hgs : g ≤ 2 * Real.sqrt (2 * (1 - pairEn ν left right R a f)) := by
    linarith
  have hsq := mul_self_le_mul_self hg.le hgs
  nlinarith
end
section
open scoped BigOperators
open MCG.Fdns.Games
variable {V A T : Type*} [Fintype V] [Fintype A] [Fintype T]
def rowMass (h : V → A → ℝ) (v : V) : ℝ := ∑ a, h v a
def deterministicVec [DecidableEq A] (h : V → A → ℝ) (lbls : V → A)
    (v : V) (a : A) : ℝ :=
  if a = lbls v then rowMass h v else 0
omit [Fintype V] in
@[simp] theorem deterministicVec_rowMass [DecidableEq A]
    (h : V → A → ℝ) (lbls : V → A) (v : V) :
    rowMass (deterministicVec h lbls) v = rowMass h v := by
  simp [rowMass, deterministicVec]
omit [Fintype V] in
theorem rowMass_nonneg (h : V → A → ℝ) (hh : ∀ v a, 0 ≤ h v a) (v : V) :
    0 ≤ rowMass h v :=
  Finset.sum_nonneg (fun a _ => hh v a)
omit [Fintype V] in
theorem deterministicVec_nonneg [DecidableEq A] (h : V → A → ℝ)
    (hh : ∀ v a, 0 ≤ h v a) (lbls : V → A) (v : V) (a : A) :
    0 ≤ deterministicVec h lbls v a := by
  unfold deterministicVec
  split
  · exact rowMass_nonneg h hh v
  · exact le_rfl
@[simp] theorem deterministicVec_linear_image [DecidableEq A]
    (h : V → A → ℝ) (lbls : V → A) (c : V → A → ℝ) :
    (∑ v, ∑ a, c v a * deterministicVec h lbls v a) =
      ∑ v, c v (lbls v) * rowMass h v := by
  simp [deterministicVec, mul_ite]
omit [Fintype V] in
theorem entry_eq_zero_of_rowMass_eq_zero (h : V → A → ℝ)
    (hh : ∀ v a, 0 ≤ h v a) (v : V) (hz : rowMass h v = 0) (a : A) :
    h v a = 0 := by
  have hle : h v a ≤ rowMass h v :=
    Finset.single_le_sum (fun b _ => hh v b) (Finset.mem_univ a)
  exact le_antisymm (hz ▸ hle) (hh v a)
def rowLaw [Nonempty A] (h : V → A → ℝ) (hh : ∀ v a, 0 ≤ h v a)
    (v : V) : FinDist A := by
  classical
  exact if hz : rowMass h v = 0 then
    { weight := fun a => if a = Classical.choice (inferInstance : Nonempty A) then 1 else 0
      nonneg := fun a => by split <;> norm_num
      normalized := by simp }
  else
    { weight := fun a => h v a / rowMass h v
      nonneg := fun a => div_nonneg (hh v a) (rowMass_nonneg h hh v)
      normalized := by
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul]
        exact mul_inv_cancel₀ hz }
omit [Fintype V] in
theorem rowLaw_exp_mul_mass [Nonempty A] (h : V → A → ℝ)
    (hh : ∀ v a, 0 ≤ h v a) (v : V) (f : A → ℝ) :
    (rowLaw h hh v).exp (fun a => f a * rowMass h v) =
      ∑ a, f a * h v a := by
  classical
  by_cases hz : rowMass h v = 0
  · have he : ∀ a, h v a = 0 := entry_eq_zero_of_rowMass_eq_zero h hh v hz
    simp [FinDist.exp, hz, he]
  · simp only [rowLaw, hz, ↓reduceDIte, FinDist.exp]
    apply Finset.sum_congr rfl
    intro a _
    field_simp [hz]
theorem square_exp_le {Ω : Type*} [Fintype Ω]
    (law : FinDist Ω) (f : Ω → ℝ) :
    law.exp f ^ 2 ≤ law.exp (fun x => f x ^ 2) := by
  let m := law.exp f
  have h : 0 ≤ law.exp (fun x => (f x - m) ^ 2) := by
    apply Finset.sum_nonneg
    intro x _
    exact mul_nonneg (law.nonneg x) (sq_nonneg _)
  have he : law.exp (fun x => (f x - m) ^ 2) =
      law.exp (fun x => f x ^ 2) - m ^ 2 := by
    unfold FinDist.exp
    calc
      _ = ∑ x, ((law.weight x * f x ^ 2 - 2 * m * (law.weight x * f x)) +
          law.weight x * m ^ 2) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, law.normalized]
        change (law.exp (fun x => f x ^ 2) - 2 * m * m) + 1 * m ^ 2 = _
        simp only [FinDist.exp]
        ring
  rw [he] at h
  dsimp [m] at h
  linarith
theorem exists_exp_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (law : FinDist Ω) (f : Ω → ℝ) :
    ∃ x, law.exp f ≤ f x := by
  classical
  let M := Finset.univ.sup' Finset.univ_nonempty f
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset Ω)) Finset.univ_nonempty f
  refine ⟨x, ?_⟩
  calc
    law.exp f ≤ ∑ y, law.weight y * M := by
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' f (Finset.mem_univ y)) (law.nonneg y)
    _ = M := by rw [← Finset.sum_mul, law.normalized, one_mul]
    _ = f x := hx
theorem exists_deterministic_preserving_mass [Nonempty A]
    (h : V → A → ℝ) (hh : ∀ v a, 0 ≤ h v a)
    (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) (c : T → V → A → ℝ) :
    ∃ lbls : V → A,
      (∑ t, w t * (∑ v, ∑ a, c t v a * h v a) ^ 2) ≤
        ∑ t, w t * (∑ v, c t v (lbls v) * rowMass h v) ^ 2 := by
  classical
  let law := FinDist.table (rowLaw h hh)
  let X (t : T) (lbls : V → A) : ℝ :=
    ∑ v, c t v (lbls v) * rowMass h v
  have hmean (t : T) : law.exp (X t) = ∑ v, ∑ a, c t v a * h v a := by
    change (∑ lbls : V → A, law.weight lbls *
      ∑ v, c t v (lbls v) * rowMass h v) = _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    change (FinDist.table (rowLaw h hh)).exp
      (fun lbls => c t v (lbls v) * rowMass h v) = _
    exact (FinDist.exp_table_eval (rowLaw h hh) v
      (fun a => c t v a * rowMass h v)).trans
        (rowLaw_exp_mul_mass h hh v (c t v))
  have hjensen (t : T) : (∑ v, ∑ a, c t v a * h v a) ^ 2 ≤
      law.exp (fun lbls => X t lbls ^ 2) := by
    rw [← hmean]
    exact square_exp_le law (X t)
  have hsum : (∑ t, w t * (∑ v, ∑ a, c t v a * h v a) ^ 2) ≤
      ∑ t, w t * law.exp (fun lbls => X t lbls ^ 2) := by
    apply Finset.sum_le_sum
    intro t _
    exact mul_le_mul_of_nonneg_left (hjensen t) (hw t)
  have heq : (∑ t, w t * law.exp (fun lbls => X t lbls ^ 2)) =
      law.exp (fun lbls => ∑ t, w t * X t lbls ^ 2) := by
    unfold FinDist.exp
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro lbls _
    apply Finset.sum_congr rfl
    intro t _
    ring
  obtain ⟨lbls, hlbls⟩ := exists_exp_le law
    (fun lbls => ∑ t, w t * X t lbls ^ 2)
  rw [heq] at hsum
  exact ⟨lbls, hsum.trans hlbls⟩
theorem exists_deterministic_vec [Nonempty A] [DecidableEq A]
    (h : V → A → ℝ) (hh : ∀ v a, 0 ≤ h v a)
    (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) (c : T → V → A → ℝ) :
    ∃ lbls : V → A,
      (∀ v a, 0 ≤ deterministicVec h lbls v a) ∧
      (∀ v, rowMass (deterministicVec h lbls) v = rowMass h v) ∧
      (∑ t, w t * (∑ v, ∑ a, c t v a * h v a) ^ 2) ≤
        ∑ t, w t * (∑ v, ∑ a, c t v a * deterministicVec h lbls v a) ^ 2 := by
  obtain ⟨lbls, hlbls⟩ := exists_deterministic_preserving_mass h hh w hw c
  refine ⟨lbls, deterministicVec_nonneg h hh lbls,
    deterministicVec_rowMass h lbls, ?_⟩
  simpa only [deterministicVec_linear_image] using hlbls
end
open MCG.Fdns.Games
open scoped BigOperators
structure ProjKer (Q₁ Q₂ A₁ A₂ : Type*)
    [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] where
  outer : FinDist Q₂
  inner : Q₂ → FinDist Q₁
  accepts : Q₁ → Q₂ → A₁ → A₂ → Bool
  Proj : ∀ x y a b b', accepts x y a b = true →
    accepts x y a b' = true → b = b'
namespace ProjKer
variable {Q₁ Q₂ A₁ A₂ Ω : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [Fintype Ω]
def toGame (K : ProjKer Q₁ Q₂ A₁ A₂) : Game Q₁ Q₂ A₁ A₂ where
  qrys :=
    { weight := fun q => K.outer.weight q.2 * (K.inner q.2).weight q.1
      nonneg := fun q => mul_nonneg (K.outer.nonneg _) ((K.inner _).nonneg _)
      normalized := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [← Finset.mul_sum, FinDist.normalized, mul_one]
        exact K.outer.normalized }
  accepts := K.accepts
def apply (K : ProjKer Q₁ Q₂ A₁ A₂)
    (f : Q₁ → A₁ → ℝ) (y : Q₂) (b : A₂) : ℝ :=
  ∑ x, (K.inner y).weight x * ∑ a, if K.accepts x y a b then f x a else 0
def en (K : ProjKer Q₁ Q₂ A₁ A₂) (f : Q₁ → A₁ → ℝ) : ℝ :=
  ∑ y, K.outer.weight y * ∑ b, K.apply f y b ^ 2
def asgn (lbls : Q₁ → A₁) (x : Q₁) (a : A₁) : ℝ := by
  classical
  exact if lbls x = a then 1 else 0
def asgnEn (K : ProjKer Q₁ Q₂ A₁ A₂)
    (lbls : Q₁ → A₁) : ℝ := K.en (asgn lbls)
def collisionValue [Nonempty A₁] (K : ProjKer Q₁ Q₂ A₁ A₂) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty K.asgnEn
def vecEn (K : ProjKer Q₁ Q₂ A₁ A₂)
    (f : Ω → Q₁ → A₁ → ℝ) : ℝ := ∑ ω, K.en (f ω)
def vecMass (f : Ω → Q₁ → A₁ → ℝ) (x : Q₁) : ℝ :=
  ∑ ω, (∑ a, f ω x a) ^ 2
theorem en_nonneg (K : ProjKer Q₁ Q₂ A₁ A₂)
    (f : Q₁ → A₁ → ℝ) : 0 ≤ K.en f := by
  exact Finset.sum_nonneg fun y _ => mul_nonneg (K.outer.nonneg y)
    (Finset.sum_nonneg fun b _ => sq_nonneg _)
theorem asgnEn_le_collisionValue [Nonempty A₁]
    (K : ProjKer Q₁ Q₂ A₁ A₂) (lbls : Q₁ → A₁) :
    K.asgnEn lbls ≤ K.collisionValue := by
  classical
  exact Finset.le_sup' _ (Finset.mem_univ lbls)
theorem collisionValue_le_iff [Nonempty A₁]
    (K : ProjKer Q₁ Q₂ A₁ A₂) (bound : ℝ) :
    K.collisionValue ≤ bound ↔ ∀ lbls, K.asgnEn lbls ≤ bound := by
  classical
  simp [collisionValue, Finset.sup'_le_iff]
theorem exists_optimal_asgn [Nonempty A₁]
    (K : ProjKer Q₁ Q₂ A₁ A₂) :
    ∃ lbls, K.asgnEn lbls = K.collisionValue := by
  classical
  obtain ⟨lbls, _, h⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Q₁ → A₁))) Finset.univ_nonempty K.asgnEn
  exact ⟨lbls, h.symm⟩
theorem collisionValue_nonneg [Nonempty A₁]
    (K : ProjKer Q₁ Q₂ A₁ A₂) : 0 ≤ K.collisionValue := by
  obtain ⟨lbls, h⟩ := K.exists_optimal_asgn
  rw [← h]
  exact K.en_nonneg _
@[simp] theorem apply_asgn (K : ProjKer Q₁ Q₂ A₁ A₂)
    (lbls : Q₁ → A₁) (y : Q₂) (b : A₂) :
    K.apply (asgn lbls) y b =
      ∑ x, if K.accepts x y (lbls x) b then (K.inner y).weight x else 0 := by
  classical
  unfold apply asgn
  apply Finset.sum_congr rfl
  intro x _
  have hsum : (∑ a, if K.accepts x y a b then
      (if lbls x = a then (1 : ℝ) else 0) else 0) =
      if K.accepts x y (lbls x) b then (1 : ℝ) else 0 := by
    have hpoint (a : A₁) :
        (if K.accepts x y a b then (if lbls x = a then (1 : ℝ) else 0) else 0) =
        (if a = lbls x then (if K.accepts x y a b then (1 : ℝ) else 0) else 0) := by
      by_cases h : a = lbls x
      · subst a
        simp
      · simp [h, Ne.symm h]
    simp_rw [hpoint]
    simp
  rw [hsum]
  by_cases h : K.accepts x y (lbls x) b = true <;> simp [h]
end ProjKer
end MCG.Rep
namespace MCG.Rep.ProjKer
section
open Fdns.Games
open scoped BigOperators
open Classical
variable {Q₁ Q₂ A₁ A₂ Ω : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [Fintype Ω]
abbrev SymmetricEdge (Q₁ Q₂ : Type*) := Q₂ × Q₁ × Q₁
def symmetricLeft (e : SymmetricEdge Q₁ Q₂) : Q₁ := e.2.1
def symmetricRight (e : SymmetricEdge Q₁ Q₂) : Q₁ := e.2.2
def symmetricDist (K : ProjKer Q₁ Q₂ A₁ A₂) :
    FinDist (SymmetricEdge Q₁ Q₂) where
  weight e := K.outer.weight e.1 * (K.inner e.1).weight e.2.1 *
    (K.inner e.1).weight e.2.2
  nonneg e := mul_nonneg
    (mul_nonneg (K.outer.nonneg _) ((K.inner _).nonneg _))
    ((K.inner _).nonneg _)
  normalized := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ y, K.outer.weight y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Fintype.sum_prod_type]
        calc
          _ = ∑ x, K.outer.weight y * (K.inner y).weight x := by
            apply Finset.sum_congr rfl
            intro x _
            dsimp only
            rw [← Finset.mul_sum, (K.inner y).normalized, mul_one]
          _ = K.outer.weight y := by
            rw [← Finset.mul_sum, (K.inner y).normalized, mul_one]
      _ = 1 := K.outer.normalized
def symmetricAccept (K : ProjKer Q₁ Q₂ A₁ A₂)
    (e : SymmetricEdge Q₁ Q₂) (a a' : A₁) : Bool := by
  classical
  exact decide (∃ b, K.accepts e.2.1 e.1 a b = true ∧
    K.accepts e.2.2 e.1 a' b = true)
def singleLblVec (a : Q₁ → Ω → A₁) (f : Q₁ → Ω → ℝ)
    (ω : Ω) (x : Q₁) (b : A₁) : ℝ := by
  classical
  exact if a x ω = b then f x ω else 0
theorem sum_Proj_gates (K : ProjKer Q₁ Q₂ A₁ A₂)
    (y : Q₂) (x x' : Q₁) (a a' : A₁) (r s : ℝ) :
    (∑ b, (if K.accepts x y a b then r else 0) *
      (if K.accepts x' y a' b then s else 0)) =
        if K.symmetricAccept (y, x, x') a a' then r * s else 0 := by
  classical
  by_cases hex : ∃ b, K.accepts x y a b = true ∧ K.accepts x' y a' b = true
  · obtain ⟨b₀, hb₀, hb₀'⟩ := hex
    have hex' : ∃ b, K.accepts x y a b = true ∧ K.accepts x' y a' b = true :=
      ⟨b₀, hb₀, hb₀'⟩
    simp only [symmetricAccept, hex', decide_true, ite_true]
    calc
      _ = (if K.accepts x y a b₀ then r else 0) *
          (if K.accepts x' y a' b₀ then s else 0) := by
        apply Finset.sum_eq_single b₀
        · intro b _ hne
          have hb : K.accepts x y a b ≠ true := by
            intro hb
            exact hne (K.Proj x y a b b₀ hb hb₀)
          simp [hb]
        · simp
      _ = r * s := by simp [hb₀, hb₀']
  · simp only [symmetricAccept, hex, decide_false, Bool.false_eq_true, ite_false]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : K.accepts x y a b = true
    · have hb' : K.accepts x' y a' b ≠ true := fun hb' => hex ⟨b, hb, hb'⟩
      simp [hb']
    · simp [hb]
theorem apply_single_lbl (K : ProjKer Q₁ Q₂ A₁ A₂)
    (lbls : Q₁ → A₁) (f : Q₁ → ℝ) (y : Q₂) (b : A₂) :
    K.apply (fun x a => if lbls x = a then f x else 0) y b =
      ∑ x, (K.inner y).weight x * (if K.accepts x y (lbls x) b then f x else 0) := by
  classical
  unfold apply
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  calc
    _ = ∑ a, if lbls x = a then
        (if K.accepts x y (lbls x) b then f x else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : lbls x = a
      · subst a
        simp
      · simp [ha]
    _ = _ := by simp
theorem en_single_lbl (K : ProjKer Q₁ Q₂ A₁ A₂)
    (lbls : Q₁ → A₁) (f : Q₁ → ℝ) :
    K.en (fun x a => if lbls x = a then f x else 0) =
      K.symmetricDist.exp (fun e =>
        if K.symmetricAccept e (lbls (symmetricLeft e)) (lbls (symmetricRight e))
          then f (symmetricLeft e) * f (symmetricRight e) else 0) := by
  classical
  have hexpand (y : Q₂) :
      (∑ b, (∑ x, (K.inner y).weight x *
        (if K.accepts x y (lbls x) b then f x else 0)) ^ 2) =
      ∑ x, ∑ x', (K.inner y).weight x * (K.inner y).weight x' *
        (if K.symmetricAccept (y, x, x') (lbls x) (lbls x')
          then f x * f x' else 0) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x' _
    calc
      _ = (K.inner y).weight x * (K.inner y).weight x' *
          ∑ b, (if K.accepts x y (lbls x) b then f x else 0) *
            (if K.accepts x' y (lbls x') b then f x' else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by rw [K.sum_Proj_gates]
  unfold en
  simp_rw [K.apply_single_lbl, hexpand]
  simp only [FinDist.exp, symmetricDist,
    Fintype.sum_prod_type, symmetricLeft, symmetricRight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro x' _
  simp only [mul_assoc]
  rfl
theorem vecEn_singleLblVec (K : ProjKer Q₁ Q₂ A₁ A₂)
    (a : Q₁ → Ω → A₁) (f : Q₁ → Ω → ℝ) :
    K.vecEn (singleLblVec a f) =
      pairEn K.symmetricDist symmetricLeft symmetricRight K.symmetricAccept a f := by
  classical
  unfold vecEn singleLblVec
  simp_rw [K.en_single_lbl]
  unfold pairEn FinDist.exp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_sum]
theorem symmetric_prob_eq_asgnEn (K : ProjKer Q₁ Q₂ A₁ A₂)
    (lbls : Q₁ → A₁) :
    K.symmetricDist.prob (fun e =>
      K.symmetricAccept e (lbls (symmetricLeft e)) (lbls (symmetricRight e))) =
        K.asgnEn lbls := by
  classical
  change _ = K.en (fun x a => if lbls x = a then (1 : ℝ) else 0)
  rw [K.en_single_lbl]
  simp only [FinDist.prob, FinDist.exp,
    mul_ite, mul_one, mul_zero]
end
open scoped BigOperators
open Classical
variable {Q₁ Q₂ A₁ A₂ Ω : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [Fintype Ω]
def linearCoeff (K : ProjKer Q₁ Q₂ A₁ A₂)
    (t : Q₂ × A₂) (x : Q₁) (a : A₁) : ℝ :=
  (K.inner t.1).weight x * (if K.accepts x t.1 a t.2 then 1 else 0)
theorem apply_eq_linearCoeff_sum (K : ProjKer Q₁ Q₂ A₁ A₂)
    (h : Q₁ → A₁ → ℝ) (y : Q₂) (b : A₂) :
    K.apply h y b = ∑ x, ∑ a, K.linearCoeff (y, b) x a * h x a := by
  unfold apply
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : K.accepts x y a b = true <;> simp [linearCoeff, ha]
theorem en_eq_linearCoeff_sum (K : ProjKer Q₁ Q₂ A₁ A₂)
    (h : Q₁ → A₁ → ℝ) :
    K.en h = ∑ t : Q₂ × A₂, K.outer.weight t.1 *
      (∑ x, ∑ a, K.linearCoeff t x a * h x a) ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← K.apply_eq_linearCoeff_sum, ← Finset.mul_sum]
  rfl
theorem exists_en_le_deterministicVec [Nonempty A₁]
    (K : ProjKer Q₁ Q₂ A₁ A₂)
    (h : Q₁ → A₁ → ℝ) (hh : ∀ x a, 0 ≤ h x a) :
    ∃ lbls : Q₁ → A₁,
      K.en h ≤ K.en (deterministicVec h lbls) := by
  classical
  obtain ⟨lbls, _, _, hlbls⟩ := exists_deterministic_vec h hh
    (fun t : Q₂ × A₂ => K.outer.weight t.1)
    (fun t => K.outer.nonneg t.1) K.linearCoeff
  refine ⟨lbls, ?_⟩
  rw [K.en_eq_linearCoeff_sum, K.en_eq_linearCoeff_sum]
  exact hlbls
def vecAmplitude (h : Ω → Q₁ → A₁ → ℝ) (x : Q₁) (ω : Ω) : ℝ :=
  rowMass (h ω) x
omit [Fintype Q₁] in
theorem vecAmplitude_nonneg (h : Ω → Q₁ → A₁ → ℝ)
    (hh : ∀ ω x a, 0 ≤ h ω x a) (x : Q₁) (ω : Ω) :
    0 ≤ vecAmplitude h x ω :=
  rowMass_nonneg (h ω) (hh ω) x
omit [Fintype Q₁] in
@[simp] theorem rowSquareMass_vecAmplitude (h : Ω → Q₁ → A₁ → ℝ) (x : Q₁) :
    rowSquareMass (vecAmplitude h) x = vecMass h x := rfl
theorem exists_vecEn_le_singleLblVec [Nonempty A₁]
    (K : ProjKer Q₁ Q₂ A₁ A₂)
    (h : Ω → Q₁ → A₁ → ℝ) (hh : ∀ ω x a, 0 ≤ h ω x a) :
    ∃ lbls : Q₁ → Ω → A₁,
      K.vecEn h ≤ K.vecEn (singleLblVec lbls (vecAmplitude h)) := by
  classical
  have hex (ω : Ω) := K.exists_en_le_deterministicVec (h ω) (hh ω)
  let lbls (ω : Ω) : Q₁ → A₁ := Classical.choose (hex ω)
  have hlbls (ω : Ω) : K.en (h ω) ≤
      K.en (deterministicVec (h ω) (lbls ω)) := Classical.choose_spec (hex ω)
  refine ⟨fun x ω => lbls ω x, ?_⟩
  apply Finset.sum_le_sum
  intro ω _
  have heq : deterministicVec (h ω) (lbls ω) =
      singleLblVec (fun x ω => lbls ω x) (vecAmplitude h) ω := by
    funext x a
    by_cases ha : a = lbls ω x
    · simp [deterministicVec, singleLblVec, vecAmplitude, ha]
    · simp [deterministicVec, singleLblVec, ha, Ne.symm ha]
  exact heq ▸ hlbls ω
end MCG.Rep.ProjKer
end
end OAI
end
section
namespace OAI
namespace MCG.Rep
noncomputable section
namespace ProjKer
open MCG.Fdns.Games
open scoped BigOperators
variable {Q₁ Q₂ A₁ A₂ Ω : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [Fintype Ω]
theorem sq_exp_le_exp_sq {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) (f : Ω → ℝ) :
    μ.exp f ^ 2 ≤ μ.exp (fun x => f x ^ 2) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (s := (Finset.univ : Finset Ω))
    (r := fun x => μ.weight x * f x)
    (f := μ.weight) (g := fun x => μ.weight x * f x ^ 2)
    (fun x _ => μ.nonneg x)
    (fun x _ => mul_nonneg (μ.nonneg x) (sq_nonneg _))
    (fun x _ => by ring_nf; exact le_rfl)
  simpa only [μ.normalized, one_mul, FinDist.exp] using h
theorem apply_asgn_nonneg (K : ProjKer Q₁ Q₂ A₁ A₂)
    (lbls : Q₁ → A₁) (y : Q₂) (b : A₂) :
    0 ≤ K.apply (asgn lbls) y b := by
  rw [apply_asgn]
  exact (K.inner y).prob_nonneg (fun x => K.accepts x y (lbls x) b)
theorem sum_apply_asgn_le_one (K : ProjKer Q₁ Q₂ A₁ A₂)
    (lbls : Q₁ → A₁) (y : Q₂) :
    (∑ b, K.apply (asgn lbls) y b) ≤ 1 := by
  classical
  simp only [apply_asgn]
  rw [Finset.sum_comm, ← (K.inner y).normalized]
  apply Finset.sum_le_sum
  intro x _
  by_cases hex : ∃ b, K.accepts x y (lbls x) b = true
  · obtain ⟨b₀, hb₀⟩ := hex
    have hiff : ∀ b, K.accepts x y (lbls x) b = true ↔ b = b₀ := by
      intro b
      constructor
      · intro hb
        exact K.Proj x y (lbls x) b b₀ hb hb₀
      · rintro rfl
        exact hb₀
    simp only [hiff]
    simp
  · have hnone : ∀ b, K.accepts x y (lbls x) b ≠ true := by
      intro b hb
      exact hex ⟨b, hb⟩
    simpa [hnone] using (K.inner y).nonneg x
theorem success_eq_outer_apply (K : ProjKer Q₁ Q₂ A₁ A₂)
    (s : Strat Q₁ Q₂ A₁ A₂) :
    K.toGame.success s =
      K.outer.exp (fun y => K.apply (asgn s.1) y (s.2 y)) := by
  classical
  simp only [Game.success, Game.wins, toGame, FinDist.prob,
    FinDist.exp, apply_asgn, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : K.accepts x y (s.1 x) (s.2 y) = true <;> simp [h]
theorem success_sq_le_asgnEn (K : ProjKer Q₁ Q₂ A₁ A₂)
    (s : Strat Q₁ Q₂ A₁ A₂) :
    K.toGame.success s ^ 2 ≤ K.asgnEn s.1 := by
  rw [success_eq_outer_apply]
  calc
    _ ≤ K.outer.exp
        (fun y => K.apply (asgn s.1) y (s.2 y) ^ 2) :=
      sq_exp_le_exp_sq K.outer _
    _ ≤ K.asgnEn s.1 := by
      apply Finset.sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (K.outer.nonneg y)
      exact Finset.single_le_sum (fun b _ => sq_nonneg _) (Finset.mem_univ (s.2 y))
theorem value_sq_le_collisionValue [Nonempty A₁] [Nonempty A₂]
    (K : ProjKer Q₁ Q₂ A₁ A₂) :
    K.toGame.value ^ 2 ≤ K.collisionValue := by
  obtain ⟨s, hs⟩ := K.toGame.exists_optimal_strat
  rw [← hs]
  exact (K.success_sq_le_asgnEn s).trans (K.asgnEn_le_collisionValue s.1)
theorem exists_best_response [Nonempty A₂]
    (K : ProjKer Q₁ Q₂ A₁ A₂) (lbls : Q₁ → A₁) :
    ∃ answers : Q₂ → A₂, ∀ y b,
      K.apply (asgn lbls) y b ≤ K.apply (asgn lbls) y (answers y) := by
  classical
  have h : ∀ y, ∃ b : A₂, ∀ b',
      K.apply (asgn lbls) y b' ≤ K.apply (asgn lbls) y b := by
    intro y
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup'
      (s := (Finset.univ : Finset A₂)) Finset.univ_nonempty
      (fun b => K.apply (asgn lbls) y b)
    refine ⟨b, fun b' => ?_⟩
    rw [← hb]
    exact Finset.le_sup' _ (Finset.mem_univ b')
  exact ⟨fun y => Classical.choose (h y), fun y b => Classical.choose_spec (h y) b⟩
theorem asgnEn_le_value [Nonempty A₁] [Nonempty A₂]
    (K : ProjKer Q₁ Q₂ A₁ A₂) (lbls : Q₁ → A₁) :
    K.asgnEn lbls ≤ K.toGame.value := by
  obtain ⟨answers, hanswers⟩ := K.exists_best_response lbls
  calc
    _ ≤ K.toGame.success (lbls, answers) := by
      rw [success_eq_outer_apply]
      apply Finset.sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (K.outer.nonneg y)
      calc
        _ ≤ ∑ b, K.apply (asgn lbls) y b *
            K.apply (asgn lbls) y (answers y) := by
          apply Finset.sum_le_sum
          intro b _
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left (hanswers y b)
            (K.apply_asgn_nonneg lbls y b)
        _ = (∑ b, K.apply (asgn lbls) y b) *
            K.apply (asgn lbls) y (answers y) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * K.apply (asgn lbls) y (answers y) :=
          mul_le_mul_of_nonneg_right (K.sum_apply_asgn_le_one lbls y)
            (K.apply_asgn_nonneg lbls y (answers y))
        _ = _ := one_mul _
    _ ≤ K.toGame.value := K.toGame.success_le_value _
theorem collisionValue_le_value [Nonempty A₁] [Nonempty A₂]
    (K : ProjKer Q₁ Q₂ A₁ A₂) :
    K.collisionValue ≤ K.toGame.value :=
  (K.collisionValue_le_iff _).mpr K.asgnEn_le_value
theorem collisionValue_le_one [Nonempty A₁] [Nonempty A₂]
    (K : ProjKer Q₁ Q₂ A₁ A₂) : K.collisionValue ≤ 1 :=
  K.collisionValue_le_value.trans K.toGame.value_le_one
private theorem Dist_nonempty_inline_RoundingKer {T : Type*} [Fintype T]
    (μ : FinDist T) : Nonempty T := by
  by_contra h
  have : IsEmpty T := not_nonempty_iff.mp h
  have hz : (∑ t, μ.weight t) = 0 := by simp
  linarith [μ.normalized]
theorem vecEn_le_gap_rate [Nonempty A₁] [Nonempty A₂]
    (K : ProjKer Q₁ Q₂ A₁ A₂) (f : Ω → Q₁ → A₁ → ℝ)
    (hf : ∀ ω x a, 0 ≤ f ω x a) (hmass : ∀ x, vecMass f x ≤ 1)
    {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hvalue : K.toGame.value ≤ 1 - g) :
    K.vecEn f ≤ 1 - g ^ 2 / 8 := by
  classical
  let : Nonempty Q₂ := Dist_nonempty_inline_RoundingKer K.outer
  let : Nonempty Q₁ := Dist_nonempty_inline_RoundingKer
    (K.inner (Classical.choice (inferInstance : Nonempty Q₂)))
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · let : IsEmpty Ω := hΩ
    have hzero : K.vecEn f = 0 := by simp [vecEn]
    rw [hzero]
    have hsq : g * g ≤ (1 : ℝ) * 1 := mul_le_mul hg1 hg1 hg0 (by norm_num)
    nlinarith
  · let : Nonempty Ω := hΩ
    obtain ⟨lbls, hdet⟩ := K.exists_vecEn_le_singleLblVec f hf
    have hnonneg := vecAmplitude_nonneg f hf
    have hrow : ∀ x, rowSquareMass (vecAmplitude f) x ≤ 1 := by
      intro x
      rw [rowSquareMass_vecAmplitude]
      exact hmass x
    rw [K.vecEn_singleLblVec] at hdet
    by_cases hg : g = 0
    · subst g
      simp only [zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero]
      let fallback : A₁ := Classical.choice inferInstance
      have hpad := pairEn_le_padded K.symmetricDist symmetricLeft
        symmetricRight K.symmetricAccept lbls (vecAmplitude f) hnonneg fallback
      have hone := pairEn_le_one_of_unit_rows K.symmetricDist
        symmetricLeft symmetricRight K.symmetricAccept
        (paddedLbl lbls fallback) (paddedAmplitude (vecAmplitude f))
        (paddedAmplitude_row (vecAmplitude f) hrow)
      exact hdet.trans (hpad.trans hone)
    · have hgpos : 0 < g := lt_of_le_of_ne hg0 (Ne.symm hg)
      have hscore (a : Q₁ → A₁) :
          partialLblScore K.symmetricDist symmetricLeft symmetricRight
            K.symmetricAccept a ≤ 1 - g := by
        unfold partialLblScore
        rw [K.symmetric_prob_eq_asgnEn]
        exact (K.asgnEn_le_collisionValue a).trans
          (K.collisionValue_le_value.trans hvalue)
      exact hdet.trans (pairEn_le_of_lbling_gap K.symmetricDist
        symmetricLeft symmetricRight K.symmetricAccept lbls (vecAmplitude f)
        hnonneg hrow hgpos hscore)
end ProjKer
section
open scoped BigOperators
variable {X A Y B U D Z C I : Type*}
  [Fintype X] [Fintype A] [Fintype U] [Fintype D] [Fintype I]
def KerApply (K : Y → B → X → A → ℝ) (f : X → A → ℝ) (y : Y) (b : B) : ℝ :=
  ∑ x, ∑ a, K y b x a * f x a
def tensorKer (K : Y → B → X → A → ℝ) (L : Z → C → U → D → ℝ)
    (yz : Y × Z) (bc : B × C) (xu : X × U) (ad : A × D) : ℝ :=
  K yz.1 bc.1 xu.1 ad.1 * L yz.2 bc.2 xu.2 ad.2
theorem KerApply_tensor
    (K : Y → B → X → A → ℝ) (L : Z → C → U → D → ℝ)
    (f : (X × U) → (A × D) → ℝ) (y : Y) (z : Z) (b : B) (c : C) :
    KerApply (tensorKer K L) f (y,z) (b,c) =
      KerApply K (fun x a => KerApply L (fun u d => f (x,u) (a,d)) z c) y b := by
  classical
  simp only [KerApply, tensorKer, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.mul_sum, mul_assoc]
theorem KerApply_sum
    (K : Y → B → X → A → ℝ) (f : I → X → A → ℝ) (y : Y) (b : B) :
    KerApply K (fun x a => ∑ i, f i x a) y b =
      ∑ i, KerApply K (f i) y b := by
  classical
  simp only [KerApply, Finset.mul_sum]
  calc
    (∑ x, ∑ a, ∑ i, K y b x a * f i x a) =
        ∑ x, ∑ i, ∑ a, K y b x a * f i x a := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]
theorem KerApply_smul
    (K : Y → B → X → A → ℝ) (f : X → A → ℝ) (r : ℝ) (y : Y) (b : B) :
    KerApply K (fun x a => r * f x a) y b = r * KerApply K f y b := by
  simp only [KerApply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro a _
  exact mul_left_comm _ _ _
end
namespace ProjKer
open MCG.Fdns.Games
open scoped BigOperators
variable {Q₁ Q₂ A₁ A₂ R₁ R₂ B₁ B₂ Ω I : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [Fintype R₁] [Fintype R₂] [Fintype B₁] [Fintype B₂] [Fintype Ω] [Fintype I]
def coeffs (K : ProjKer Q₁ Q₂ A₁ A₂)
    (y : Q₂) (b : A₂) (x : Q₁) (a : A₁) : ℝ :=
  (K.inner y).weight x * if K.accepts x y a b then 1 else 0
theorem apply_eq_KerApply (K : ProjKer Q₁ Q₂ A₁ A₂)
    (f : Q₁ → A₁ → ℝ) (y : Q₂) (b : A₂) :
    K.apply f y b = KerApply K.coeffs f y b := by
  classical
  unfold apply KerApply coeffs
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : K.accepts x y a b = true <;> simp [h]
theorem apply_nonneg (K : ProjKer Q₁ Q₂ A₁ A₂)
    (f : Q₁ → A₁ → ℝ) (hf : ∀ x a, 0 ≤ f x a) (y : Q₂) (b : A₂) :
    0 ≤ K.apply f y b := by
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg ((K.inner y).nonneg x)
  apply Finset.sum_nonneg
  intro a _
  split
  · exact hf x a
  · exact le_rfl
theorem apply_sum (K : ProjKer Q₁ Q₂ A₁ A₂)
    (f : I → Q₁ → A₁ → ℝ) (y : Q₂) (b : A₂) :
    K.apply (fun x a => ∑ i, f i x a) y b = ∑ i, K.apply (f i) y b := by
  simp_rw [apply_eq_KerApply]
  exact KerApply_sum _ _ _ _
theorem apply_smul (K : ProjKer Q₁ Q₂ A₁ A₂)
    (f : Q₁ → A₁ → ℝ) (r : ℝ) (y : Q₂) (b : A₂) :
    K.apply (fun x a => r * f x a) y b = r * K.apply f y b := by
  simp_rw [apply_eq_KerApply]
  exact KerApply_smul _ _ _ _ _
def product (K : ProjKer Q₁ Q₂ A₁ A₂)
    (H : ProjKer R₁ R₂ B₁ B₂) :
    ProjKer (Q₁ × R₁) (Q₂ × R₂) (A₁ × B₁) (A₂ × B₂) where
  outer := K.outer.product H.outer
  inner q := (K.inner q.1).product (H.inner q.2)
  accepts x y a b := K.accepts x.1 y.1 a.1 b.1 && H.accepts x.2 y.2 a.2 b.2
  Proj x y a b b' hb hb' := by
    have h₁ := Bool.and_eq_true_iff.mp hb
    have h₂ := Bool.and_eq_true_iff.mp hb'
    exact Prod.ext (K.Proj _ _ _ _ _ h₁.1 h₂.1)
      (H.Proj _ _ _ _ _ h₁.2 h₂.2)
theorem coeffs_Prod (K : ProjKer Q₁ Q₂ A₁ A₂)
    (H : ProjKer R₁ R₂ B₁ B₂) :
    (K.product H).coeffs = tensorKer K.coeffs H.coeffs := by
  funext yz bc xu ad
  unfold coeffs product tensorKer FinDist.product
  by_cases hk : K.accepts xu.1 yz.1 ad.1 bc.1 = true <;>
    by_cases hh : H.accepts xu.2 yz.2 ad.2 bc.2 = true <;> simp [hk, hh]
theorem apply_Prod (K : ProjKer Q₁ Q₂ A₁ A₂)
    (H : ProjKer R₁ R₂ B₁ B₂)
    (f : (Q₁ × R₁) → (A₁ × B₁) → ℝ)
    (y : Q₂) (z : R₂) (b : A₂) (c : B₂) :
    (K.product H).apply f (y,z) (b,c) =
      K.apply (fun x a => H.apply (fun u d => f (x,u) (a,d)) z c) y b := by
  simp_rw [apply_eq_KerApply]
  rw [coeffs_Prod]
  exact KerApply_tensor _ _ _ _ _ _ _
def tensorSlice (H : ProjKer R₁ R₂ B₁ B₂)
    (lbls : (Q₁ × R₁) → (A₁ × B₁))
    (ω : R₂ × B₂) (x : Q₁) (a : A₁) : ℝ :=
  Real.sqrt (H.outer.weight ω.1) *
    H.apply (fun u d => asgn lbls (x,u) (a,d)) ω.1 ω.2
omit [Fintype Q₁] [Fintype A₁] in
theorem tensorSlice_nonneg (H : ProjKer R₁ R₂ B₁ B₂)
    (lbls : (Q₁ × R₁) → (A₁ × B₁)) (ω : R₂ × B₂) (x : Q₁) (a : A₁) :
    0 ≤ H.tensorSlice lbls ω x a := by
  apply mul_nonneg (Real.sqrt_nonneg _)
  apply H.apply_nonneg
  intro u d
  unfold asgn
  split
  · exact zero_le_one
  · exact le_rfl
omit [Fintype Q₁] [Fintype R₁] [Fintype B₁] in
theorem sum_asgn_Prod (lbls : (Q₁ × R₁) → (A₁ × B₁))
    (x : Q₁) (u : R₁) (d : B₁) :
    (∑ a, asgn lbls (x,u) (a,d)) =
      asgn (fun r => (lbls (x,r)).2) u d := by
  classical
  by_cases h : (lbls (x,u)).2 = d <;> simp [asgn, Prod.ext_iff, h]
omit [Fintype Q₁] in
theorem tensorSlice_lbl_mass (H : ProjKer R₁ R₂ B₁ B₂)
    (lbls : (Q₁ × R₁) → (A₁ × B₁)) (ω : R₂ × B₂) (x : Q₁) :
    (∑ a, H.tensorSlice lbls ω x a) =
      Real.sqrt (H.outer.weight ω.1) *
        H.apply (asgn (fun r => (lbls (x,r)).2)) ω.1 ω.2 := by
  unfold tensorSlice
  rw [← Finset.mul_sum, ← apply_sum]
  simp_rw [sum_asgn_Prod]
omit [Fintype Q₁] in
theorem vecMass_tensorSlice (H : ProjKer R₁ R₂ B₁ B₂)
    (lbls : (Q₁ × R₁) → (A₁ × B₁)) (x : Q₁) :
    vecMass (H.tensorSlice lbls) x =
      H.asgnEn (fun r => (lbls (x,r)).2) := by
  classical
  unfold vecMass asgnEn en
  simp_rw [tensorSlice_lbl_mass, mul_pow]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [Real.sq_sqrt (H.outer.nonneg y), Finset.mul_sum]
omit [Fintype Q₁] in
theorem vecMass_tensorSlice_le [Nonempty B₁]
    (H : ProjKer R₁ R₂ B₁ B₂)
    (lbls : (Q₁ × R₁) → (A₁ × B₁)) (x : Q₁) :
    vecMass (H.tensorSlice lbls) x ≤ H.collisionValue := by
  rw [vecMass_tensorSlice]
  exact H.asgnEn_le_collisionValue _
theorem vecEn_tensorSlice (K : ProjKer Q₁ Q₂ A₁ A₂)
    (H : ProjKer R₁ R₂ B₁ B₂)
    (lbls : (Q₁ × R₁) → (A₁ × B₁)) :
    K.vecEn (H.tensorSlice lbls) = (K.product H).asgnEn lbls := by
  classical
  let p := fun y z b c =>
    K.apply (fun x a => H.apply (fun u d => asgn lbls (x,u) (a,d)) z c) y b ^ 2
  have hlhs : K.vecEn (H.tensorSlice lbls) =
      ∑ z, ∑ c, ∑ y, ∑ b, K.outer.weight y * H.outer.weight z * p y z b c := by
    simp only [vecEn, en, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    change K.outer.weight y *
      (K.apply (fun x a => Real.sqrt (H.outer.weight z) *
        H.apply (fun u d => asgn lbls (x,u) (a,d)) z c) y b) ^ 2 = _
    rw [apply_smul, mul_pow, Real.sq_sqrt (H.outer.nonneg z)]
    exact (mul_assoc _ _ _).symm
  have hrhs : (K.product H).asgnEn lbls =
      ∑ y, ∑ z, ∑ b, ∑ c, K.outer.weight y * H.outer.weight z * p y z b c := by
    simp only [asgnEn, en, product, FinDist.product,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    exact congrArg (fun r : ℝ => r ^ 2)
      (apply_Prod K H (asgn lbls) y z b c)
  rw [hlhs, hrhs]
  calc
    (∑ z, ∑ c, ∑ y, ∑ b, K.outer.weight y * H.outer.weight z * p y z b c) =
        ∑ z, ∑ y, ∑ b, ∑ c, K.outer.weight y * H.outer.weight z * p y z b c := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]
omit [Fintype Q₁] in
theorem vecMass_smul (f : Ω → Q₁ → A₁ → ℝ) (r : ℝ) (x : Q₁) :
    vecMass (fun ω x a => r * f ω x a) x = r ^ 2 * vecMass f x := by
  unfold vecMass
  simp_rw [← Finset.mul_sum, mul_pow]
  exact (Finset.mul_sum _ _ _).symm
theorem en_smul (K : ProjKer Q₁ Q₂ A₁ A₂)
    (f : Q₁ → A₁ → ℝ) (r : ℝ) :
    K.en (fun x a => r * f x a) = r ^ 2 * K.en f := by
  unfold en
  simp_rw [apply_smul, mul_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro b _
  exact mul_left_comm _ _ _
theorem vecEn_smul (K : ProjKer Q₁ Q₂ A₁ A₂)
    (f : Ω → Q₁ → A₁ → ℝ) (r : ℝ) :
    K.vecEn (fun ω x a => r * f ω x a) = r ^ 2 * K.vecEn f := by
  unfold vecEn
  simp_rw [en_smul]
  exact (Finset.mul_sum _ _ _).symm
omit [Fintype Q₁] in
theorem entry_eq_zero_of_vecMass_nonpositive
    (f : Ω → Q₁ → A₁ → ℝ) (hf : ∀ ω x a, 0 ≤ f ω x a)
    (hmass : ∀ x, vecMass f x ≤ 0) (ω : Ω) (x : Q₁) (a : A₁) :
    f ω x a = 0 := by
  classical
  have hsquare : (∑ b, f ω x b) ^ 2 ≤ vecMass f x :=
    Finset.single_le_sum (fun τ _ => sq_nonneg (∑ b, f τ x b)) (Finset.mem_univ ω)
  have hsum : ∑ b, f ω x b = 0 := by
    nlinarith [hmass x, sq_nonneg (∑ b, f ω x b)]
  have hentry : f ω x a ≤ ∑ b, f ω x b :=
    Finset.single_le_sum (fun b _ => hf ω x b) (Finset.mem_univ a)
  rw [hsum] at hentry
  exact le_antisymm hentry (hf ω x a)
theorem vecEn_eq_zero_of_mass_nonpositive
    (K : ProjKer Q₁ Q₂ A₁ A₂)
    (f : Ω → Q₁ → A₁ → ℝ) (hf : ∀ ω x a, 0 ≤ f ω x a)
    (hmass : ∀ x, vecMass f x ≤ 0) : K.vecEn f = 0 := by
  have hfzero : f = fun _ _ _ => 0 := by
    funext ω x a
    exact entry_eq_zero_of_vecMass_nonpositive f hf hmass ω x a
  rw [hfzero]
  simp [vecEn, en, apply]
theorem vecEn_le_of_unit_bound
    (K : ProjKer Q₁ Q₂ A₁ A₂) (ρ C : ℝ)
    (unit_bound : ∀ f : Ω → Q₁ → A₁ → ℝ,
      (∀ ω x a, 0 ≤ f ω x a) → (∀ x, vecMass f x ≤ 1) → K.vecEn f ≤ ρ)
    (hC : 0 ≤ C) (f : Ω → Q₁ → A₁ → ℝ)
    (hf : ∀ ω x a, 0 ≤ f ω x a) (hmass : ∀ x, vecMass f x ≤ C) :
    K.vecEn f ≤ ρ * C := by
  rcases eq_or_lt_of_le hC with hzero | hpositive
  · have hCzero : C = 0 := hzero.symm
    subst C
    rw [K.vecEn_eq_zero_of_mass_nonpositive f hf hmass, mul_zero]
  · have hsqrt : 0 ≤ (Real.sqrt C)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg C)
    have hscale : ((Real.sqrt C)⁻¹) ^ 2 = C⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hC]
    have hnorm : ∀ x, vecMass (fun ω x a => (Real.sqrt C)⁻¹ * f ω x a) x ≤ 1 := by
      intro x
      rw [vecMass_smul, hscale]
      have h := mul_le_mul_of_nonneg_left (hmass x) (inv_nonneg.mpr hC)
      simpa [ne_of_gt hpositive] using h
    have hbound := unit_bound (fun ω x a => (Real.sqrt C)⁻¹ * f ω x a)
      (fun ω x a => mul_nonneg hsqrt (hf ω x a)) hnorm
    rw [vecEn_smul, hscale] at hbound
    have h := mul_le_mul_of_nonneg_left hbound hC
    simpa [← mul_assoc, ne_of_gt hpositive, mul_comm C ρ] using h
def reindex (K : ProjKer Q₁ Q₂ A₁ A₂)
    (eQ₁ : Q₁ ≃ R₁) (eQ₂ : Q₂ ≃ R₂)
    (eA₁ : A₁ ≃ B₁) (eA₂ : A₂ ≃ B₂) : ProjKer R₁ R₂ B₁ B₂ where
  outer := K.outer.transport eQ₂
  inner y := (K.inner (eQ₂.symm y)).transport eQ₁
  accepts x y a b := K.accepts (eQ₁.symm x) (eQ₂.symm y) (eA₁.symm a) (eA₂.symm b)
  Proj := by
    intro x y a b b' hb hb'
    exact eA₂.symm.injective (K.Proj _ _ _ _ _ hb hb')
theorem apply_reindex (K : ProjKer Q₁ Q₂ A₁ A₂)
    (eQ₁ : Q₁ ≃ R₁) (eQ₂ : Q₂ ≃ R₂)
    (eA₁ : A₁ ≃ B₁) (eA₂ : A₂ ≃ B₂)
    (f : R₁ → B₁ → ℝ) (y : R₂) (b : B₂) :
    (K.reindex eQ₁ eQ₂ eA₁ eA₂).apply f y b =
      K.apply (fun x a => f (eQ₁ x) (eA₁ a)) (eQ₂.symm y) (eA₂.symm b) := by
  classical
  unfold apply
  change (∑ x, (K.inner (eQ₂.symm y)).weight (eQ₁.symm x) *
    ∑ a, if K.accepts (eQ₁.symm x) (eQ₂.symm y) (eA₁.symm a) (eA₂.symm b)
      then f x a else 0) = _
  refine Fintype.sum_equiv eQ₁.symm _ _ ?_
  intro x
  simp only [Equiv.apply_symm_apply]
  congr 1
  refine Fintype.sum_equiv eA₁.symm _ _ ?_
  intro a
  simp only [Equiv.apply_symm_apply]
theorem en_reindex (K : ProjKer Q₁ Q₂ A₁ A₂)
    (eQ₁ : Q₁ ≃ R₁) (eQ₂ : Q₂ ≃ R₂)
    (eA₁ : A₁ ≃ B₁) (eA₂ : A₂ ≃ B₂) (f : R₁ → B₁ → ℝ) :
    (K.reindex eQ₁ eQ₂ eA₁ eA₂).en f =
      K.en (fun x a => f (eQ₁ x) (eA₁ a)) := by
  classical
  unfold en
  simp_rw [apply_reindex]
  change (∑ y, K.outer.weight (eQ₂.symm y) *
    ∑ b, K.apply (fun x a => f (eQ₁ x) (eA₁ a)) (eQ₂.symm y) (eA₂.symm b) ^ 2) = _
  refine Fintype.sum_equiv eQ₂.symm _ _ ?_
  intro y
  congr 1
  exact Fintype.sum_equiv eA₂.symm _ _ (fun _ => rfl)
theorem asgnEn_reindex (K : ProjKer Q₁ Q₂ A₁ A₂)
    (eQ₁ : Q₁ ≃ R₁) (eQ₂ : Q₂ ≃ R₂)
    (eA₁ : A₁ ≃ B₁) (eA₂ : A₂ ≃ B₂) (lbls : R₁ → B₁) :
    (K.reindex eQ₁ eQ₂ eA₁ eA₂).asgnEn lbls =
      K.asgnEn (fun x => eA₁.symm (lbls (eQ₁ x))) := by
  classical
  unfold asgnEn
  rw [en_reindex]
  congr 1
  funext x a
  unfold asgn
  have h : lbls (eQ₁ x) = eA₁ a ↔ eA₁.symm (lbls (eQ₁ x)) = a := by
    constructor
    · intro ha
      rw [ha, Equiv.symm_apply_apply]
    · intro ha
      calc
        lbls (eQ₁ x) = eA₁ (eA₁.symm (lbls (eQ₁ x))) :=
          (eA₁.apply_symm_apply _).symm
        _ = eA₁ a := congrArg eA₁ ha
  rw [h]
theorem collisionValue_reindex [Nonempty A₁] [Nonempty B₁]
    (K : ProjKer Q₁ Q₂ A₁ A₂)
    (eQ₁ : Q₁ ≃ R₁) (eQ₂ : Q₂ ≃ R₂)
    (eA₁ : A₁ ≃ B₁) (eA₂ : A₂ ≃ B₂) :
    (K.reindex eQ₁ eQ₂ eA₁ eA₂).collisionValue = K.collisionValue := by
  classical
  apply le_antisymm
  · apply ((K.reindex eQ₁ eQ₂ eA₁ eA₂).collisionValue_le_iff _).2
    intro lbls
    rw [asgnEn_reindex]
    exact K.asgnEn_le_collisionValue _
  · apply (K.collisionValue_le_iff _).2
    intro lbls
    have h := (K.reindex eQ₁ eQ₂ eA₁ eA₂).asgnEn_le_collisionValue
      (fun x => eA₁ (lbls (eQ₁.symm x)))
    simpa only [asgnEn_reindex, Equiv.symm_apply_apply] using h
end ProjKer
end
end MCG.Rep
end OAI
end
section
namespace OAI
namespace MCG.Rep.ProjKer
open MCG.Fdns.Games
open scoped BigOperators
noncomputable section
variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
def rep (K : ProjKer Q₁ Q₂ A₁ A₂) (n : Nat) :
    ProjKer (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂) := by
  classical
  exact
    { outer := K.outer.iid n
      inner := fun y => FinDist.table (fun i : Fin n => K.inner (y i))
      accepts := fun x y a b => decide (∀ i, K.accepts (x i) (y i) (a i) (b i) = true)
      Proj := by
        intro x y a b b' hb hb'
        simp only [decide_eq_true_eq] at hb hb'
        funext i
        exact K.Proj _ _ _ _ _ (hb i) (hb' i) }
@[simp] theorem toGame_rep (K : ProjKer Q₁ Q₂ A₁ A₂) (n : Nat) :
    (K.rep n).toGame = K.toGame.rep n := by
  classical
  have hq : (K.rep n).toGame.qrys = (K.toGame.rep n).qrys := by
    apply FinDist.eq_of_weight_eq
    intro q
    change ((∏ i, K.outer.weight (q.2 i)) *
        (∏ i, (K.inner (q.2 i)).weight (q.1 i))) =
      ∏ i, K.outer.weight (q.2 i) * (K.inner (q.2 i)).weight (q.1 i)
    exact Finset.prod_mul_distrib.symm
  change Game.mk (K.rep n).toGame.qrys
      (fun (x : Fin n → Q₁) (y : Fin n → Q₂) (a : Fin n → A₁) (b : Fin n → A₂) =>
        decide (∀ i, K.accepts (x i) (y i) (a i) (b i) = true)) =
    Game.mk (K.toGame.rep n).qrys
      (fun (x : Fin n → Q₁) (y : Fin n → Q₂) (a : Fin n → A₁) (b : Fin n → A₂) =>
        decide (∀ i, K.accepts (x i) (y i) (a i) (b i) = true))
  rw [hq]
theorem eq_of_data_eq {K H : ProjKer Q₁ Q₂ A₁ A₂}
    (houter : K.outer = H.outer) (hinner : K.inner = H.inner)
    (haccepts : K.accepts = H.accepts) : K = H := by
  cases K
  cases H
  cases houter
  cases hinner
  cases haccepts
  rfl
theorem rep_succ (K : ProjKer Q₁ Q₂ A₁ A₂) (n : Nat) :
    K.rep (n + 1) =
      (K.product (K.rep n)).reindex
        (Fin.consEquiv (fun _ : Fin (n + 1) => Q₁))
        (Fin.consEquiv (fun _ : Fin (n + 1) => Q₂))
        (Fin.consEquiv (fun _ : Fin (n + 1) => A₁))
        (Fin.consEquiv (fun _ : Fin (n + 1) => A₂)) := by
  classical
  apply eq_of_data_eq
  · apply FinDist.eq_of_weight_eq
    intro y
    change (∏ i : Fin (n + 1), K.outer.weight (y i)) =
      K.outer.weight (y 0) * ∏ i : Fin n, K.outer.weight (y i.succ)
    exact Fin.prod_univ_succ _
  · funext y
    apply FinDist.eq_of_weight_eq
    intro x
    change (∏ i : Fin (n + 1), (K.inner (y i)).weight (x i)) =
      (K.inner (y 0)).weight (x 0) *
        ∏ i : Fin n, (K.inner (y i.succ)).weight (x i.succ)
    exact Fin.prod_univ_succ _
  · funext x y a b
    apply Bool.eq_iff_iff.mpr
    change (decide (∀ i : Fin (n + 1), K.accepts (x i) (y i) (a i) (b i) = true) = true) ↔
      (K.accepts (x 0) (y 0) (a 0) (b 0) &&
        decide (∀ i : Fin n, K.accepts (x i.succ) (y i.succ) (a i.succ) (b i.succ) = true)) = true
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · intro h
      exact ⟨h 0, fun i => h i.succ⟩
    · rintro ⟨hzero, hsucc⟩ i
      exact Fin.cases hzero hsucc i
theorem collisionValue_rep_succ [Nonempty A₁]
    (K : ProjKer Q₁ Q₂ A₁ A₂) (n : Nat) :
    (K.rep (n + 1)).collisionValue =
      (K.product (K.rep n)).collisionValue := by
  rw [rep_succ, collisionValue_reindex]
theorem collisionValue_rep_zero_le_one [Nonempty A₁] [Nonempty A₂]
    (K : ProjKer Q₁ Q₂ A₁ A₂) :
    (K.rep 0).collisionValue ≤ 1 :=
  (K.rep 0).collisionValue_le_one
end
end MCG.Rep.ProjKer
namespace MCG.Fdns.Rep
open scoped BigOperators
noncomputable section
variable {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]
variable {X Y : Type*} [Fintype X] [Fintype Y]
def normalizedWeight (weight : X → ℝ) : X → ℝ :=
  fun x => weight x / ∑ x', weight x'
theorem normalizedWeight_isProb (weight : X → ℝ)
    (hweight : ∀ x, 0 ≤ weight x) (hmass : 0 < ∑ x, weight x) :
    (∀ x, 0 ≤ normalizedWeight weight x) ∧ (∑ x, normalizedWeight weight x) = 1 := by
  constructor
  · intro x
    exact div_nonneg (hweight x) hmass.le
  · simp only [normalizedWeight, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hmass.ne']
end
end MCG.Fdns.Rep
namespace MCG.Fdns.Rep
open scoped BigOperators
open Games
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]
def normalizeOr (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (fallback : FinDist X) : FinDist X :=
  if h : 0 < ∑ x, w x then
    { weight := normalizedWeight w
      nonneg := (normalizedWeight_isProb w hw h).1
      normalized := (normalizedWeight_isProb w hw h).2 }
  else fallback
theorem sum_mul_normalizeOr (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (fallback : FinDist X) (x : X) :
    (∑ z, w z) * (normalizeOr w hw fallback).weight x = w x := by
  classical
  have hs : 0 ≤ ∑ z, w z := Finset.sum_nonneg (fun z _ => hw z)
  by_cases h : 0 < ∑ z, w z
  · simp only [normalizeOr, dite_eq_left h, normalizedWeight]
    field_simp
  · have hz : ∑ z, w z = 0 := le_antisymm (le_of_not_gt h) hs
    have hx : w x = 0 := by
      apply le_antisymm _ (hw x)
      have hl := Finset.single_le_sum (fun z _ => hw z) (Finset.mem_univ x)
      simpa only [hz] using hl
    simp [normalizeOr, hz, hx]
end
end MCG.Fdns.Rep
namespace MCG.Rep
open MCG.Fdns.Games
open scoped BigOperators
noncomputable section
variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
def leftQryMarginal (G : Game Q₁ Q₂ A₁ A₂) : FinDist Q₁ where
  weight x := ∑ y, G.qrys.weight (x, y)
  nonneg x := Finset.sum_nonneg fun y _ => G.qrys.nonneg (x, y)
  normalized := by
    rw [← Fintype.sum_prod_type]
    exact G.qrys.normalized
def rightQryMarginal (G : Game Q₁ Q₂ A₁ A₂) : FinDist Q₂ where
  weight y := ∑ x, G.qrys.weight (x, y)
  nonneg y := Finset.sum_nonneg fun x _ => G.qrys.nonneg (x, y)
  normalized := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact G.qrys.normalized
def leftGivenRight (G : Game Q₁ Q₂ A₁ A₂) (y : Q₂) : FinDist Q₁ :=
  MCG.Fdns.Rep.normalizeOr
    (fun x => G.qrys.weight (x, y))
    (fun x => G.qrys.nonneg (x, y)) (leftQryMarginal G)
theorem rightQryMarginal_mul_leftGivenRight
    (G : Game Q₁ Q₂ A₁ A₂) (x : Q₁) (y : Q₂) :
    (rightQryMarginal G).weight y * (leftGivenRight G y).weight x =
      G.qrys.weight (x, y) :=
  MCG.Fdns.Rep.sum_mul_normalizeOr
    (fun x => G.qrys.weight (x, y))
    (fun x => G.qrys.nonneg (x, y)) (leftQryMarginal G) x
def KerOfGame (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProj G) :
    ProjKer Q₁ Q₂ A₁ A₂ where
  outer := rightQryMarginal G
  inner := leftGivenRight G
  accepts := G.accepts
  Proj := hG
@[simp] theorem KerOfGame_qry_weight
    (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProj G) (q : Q₁ × Q₂) :
    (KerOfGame G hG).toGame.qrys.weight q = G.qrys.weight q :=
  rightQryMarginal_mul_leftGivenRight G q.1 q.2
@[simp] theorem toGame_KerOfGame
    (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProj G) :
    (KerOfGame G hG).toGame = G := by
  have hq : (KerOfGame G hG).toGame.qrys = G.qrys :=
    FinDist.eq_of_weight_eq (KerOfGame_qry_weight G hG)
  calc
    _ = { qrys := G.qrys, accepts := G.accepts } := by
      change Game.mk (KerOfGame G hG).toGame.qrys G.accepts =
        Game.mk G.qrys G.accepts
      rw [hq]
    _ = G := by cases G; rfl
@[simp] theorem KerOfGame_value [Nonempty A₁] [Nonempty A₂]
    (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProj G) :
    (KerOfGame G hG).toGame.value = G.value := by
  rw [toGame_KerOfGame]
end
end MCG.Rep
namespace MCG.Rep
theorem sequence_le_power {r : ℝ} (hr : 0 ≤ r) (c : ℕ → ℝ)
    (hzero : c 0 ≤ 1) (hstep : ∀ n, c (n + 1) ≤ r * c n) :
    ∀ n, c n ≤ r ^ n := by
  intro n
  induction n with
  | zero => simpa using hzero
  | succ n ih =>
      calc
        c (n + 1) ≤ r * c n := hstep n
        _ ≤ r * r ^ n := mul_le_mul_of_nonneg_left ih hr
        _ = r ^ (n + 1) := by rw [pow_succ, mul_comm]
theorem squared_rate_le_dsRate_sq {gap : ℝ}
    (_hgap₀ : 0 ≤ gap) (_hgap₁ : gap ≤ 1) :
    1 - gap ^ 2 / 8 ≤ dsRate gap ^ 2 := by
  dsimp [dsRate]
  nlinarith only [sq_nonneg (gap ^ 2)]
theorem rate_of_squared_collision_recurrence {gap : ℝ}
    (hgap₀ : 0 ≤ gap) (hgap₁ : gap ≤ 1)
    (c v : ℕ → ℝ) (hzero : c 0 ≤ 1)
    (hstep : ∀ n, c (n + 1) ≤ (1 - gap ^ 2 / 8) * c n)
    (hvalue : ∀ n, v n ^ 2 ≤ c n) :
    ∀ n, v n ≤ dsRate gap ^ n := by
  have hr : 0 ≤ 1 - gap ^ 2 / 8 := by nlinarith
  have hpow := sequence_le_power hr c hzero hstep
  intro n
  apply le_of_sq_le_sq _ (pow_nonneg (dsRate_nonneg hgap₀ hgap₁) n)
  calc
    v n ^ 2 ≤ c n := hvalue n
    _ ≤ (1 - gap ^ 2 / 8) ^ n := hpow n
    _ ≤ (dsRate gap ^ 2) ^ n :=
      pow_le_pow_left₀ hr (squared_rate_le_dsRate_sq hgap₀ hgap₁) n
    _ = (dsRate gap ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
end MCG.Rep
namespace MCG.Rep
open MCG.Fdns.Games
noncomputable section
namespace ProjKer
variable {Q₁ Q₂ A₁ A₂ R₁ R₂ B₁ B₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Fintype R₁] [Fintype R₂] [Fintype B₁] [Fintype B₂]
  [Nonempty A₁] [Nonempty A₂] [Nonempty B₁] [Nonempty B₂]
omit [Nonempty B₂] in
theorem collisionValue_Prod_le_gap_rate
    (K : ProjKer Q₁ Q₂ A₁ A₂)
    (H : ProjKer R₁ R₂ B₁ B₂) {gap : ℝ}
    (hgap₀ : 0 ≤ gap) (hgap₁ : gap ≤ 1)
    (hvalue : K.toGame.value ≤ 1 - gap) :
    (K.product H).collisionValue ≤ (1 - gap ^ 2 / 8) * H.collisionValue := by
  apply ((K.product H).collisionValue_le_iff _).2
  intro lbls
  rw [← vecEn_tensorSlice]
  apply K.vecEn_le_of_unit_bound (1 - gap ^ 2 / 8) H.collisionValue
    (fun f hf hmass => K.vecEn_le_gap_rate f hf hmass hgap₀ hgap₁ hvalue)
    H.collisionValue_nonneg (H.tensorSlice lbls)
    (H.tensorSlice_nonneg lbls) (H.vecMass_tensorSlice_le lbls)
theorem rep_value_le_dsRate
    (K : ProjKer Q₁ Q₂ A₁ A₂) {gap : ℝ}
    (hgap₀ : 0 ≤ gap) (hgap₁ : gap ≤ 1)
    (hvalue : K.toGame.value ≤ 1 - gap) (n : ℕ) :
    (K.toGame.rep n).value ≤ dsRate gap ^ n := by
  have hstep : ∀ m, (K.rep (m + 1)).collisionValue ≤
      (1 - gap ^ 2 / 8) * (K.rep m).collisionValue := by
    intro m
    rw [K.collisionValue_rep_succ]
    exact K.collisionValue_Prod_le_gap_rate (K.rep m) hgap₀ hgap₁ hvalue
  have h := rate_of_squared_collision_recurrence hgap₀ hgap₁
    (fun m => (K.rep m).collisionValue)
    (fun m => (K.rep m).toGame.value)
    K.collisionValue_rep_zero_le_one hstep
    (fun m => (K.rep m).value_sq_le_collisionValue) n
  simpa only [toGame_rep] using h
end ProjKer
variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Nonempty A₁] [Nonempty A₂]
theorem Proj_rep_value
    (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProj G) (n : ℕ)
    {gap : ℝ} (hgap₀ : 0 < gap) (hgap₁ : gap < 1)
    (hvalue : G.value ≤ 1 - gap) :
    (G.rep n).value ≤ (1 - gap ^ 2 / 16) ^ n := by
  have h := (KerOfGame G hG).rep_value_le_dsRate hgap₀.le hgap₁.le
    (by simpa only [KerOfGame_value] using hvalue) n
  simpa only [toGame_KerOfGame, dsRate] using h
theorem final_rep_value
    (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProj G) (n : ℕ)
    (hvalue : G.value ≤ 1 - (1 : ℝ) / 800) :
    (G.rep n).value ≤ (1 - (1 : ℝ) / 10240000) ^ n := by
  have h := Proj_rep_value G hG n
    (gap := (1 : ℝ) / 800) (by norm_num) (by norm_num) hvalue
  norm_num at h ⊢
  exact h
end
end MCG.Rep
end OAI
end
section
namespace OAI
section
namespace MCG.Explicit.BipartiteGame
open MCG.Fdns.Games
noncomputable section
variable {L R E A : Type*}
  [Fintype L] [Fintype R] [Fintype E] [Fintype A]
  [Nonempty E] [Nonempty A]
end
noncomputable section
variable {L R E : Type*} [Fintype L] [Fintype R] [Fintype E] [Nonempty E]
end
end MCG.Explicit.BipartiteGame
namespace MCG.Explicit.ProdPaddedOut
open MCG.Fdns
open Target
open MOutContract
noncomputable section
variable {q : ℕ} [Nonempty (Fin q)]
theorem out_soundness_rate (H : Inst q) (pres₀ : SimpleBipartite H)
    (t : ℕ) (ht : 0 < t)
    (hvalue : Intg.InstValue.value H ≤ 1 - (1 : ℝ) / 800) :
    Intg.InstValue.value (out₀ H pres₀ t ht) ≤
      (1 - (1 : ℝ) / 10240000) ^ t := by
  let : Nonempty (Fin H.csts.length) := ⟨⟨0, H.cstCount_positive⟩⟩
  rw [out_value_eq_rep]
  apply MCG.Rep.final_rep_value
    pres₀.toBipartiteGame.toGame pres₀.toBipartiteGame.toGame_isProj
  simpa only [BipartiteGame.toGame_value, pres₀.toBipartiteGame_value] using hvalue
theorem out_soundness (H : Inst q) (pres₀ : SimpleBipartite H)
    (t : ℕ) (ht : 0 < t) {δ : ℝ}
    (hcount : (1 - (1 : ℝ) / 10240000) ^ t ≤ δ)
    (hvalue : Intg.InstValue.value H ≤ 1 - (1 : ℝ) / 800) :
    Intg.InstValue.value (out₀ H pres₀ t ht) ≤ δ :=
  (out_soundness_rate H pres₀ t ht hvalue).trans hcount
end
end MCG.Explicit.ProdPaddedOut
end
namespace MCG.FinishRed
open MCG.Fdns Target
open MCG.Fdns.Cpx
open MCG.Intg
open Explicit
noncomputable section
end
end MCG.FinishRed
end OAI
end
section
namespace PhaseXfer
open OAI OAI.OptimalMaxCut OAI.MCG OAI.MCG.Fdns OAI.MCG.Fdns.Target OAI.MCG.Fdns.Cpx OAI.OptimalMaxCut.LongCode OAI.OptimalMaxCut.LongCode.InstAdapter OMA.S_oeis_a203914 Turing
abbrev E (n q : ℕ) := Fin n × Fin n × Equiv.Perm (Fin q)
abbrev I (q : ℕ) := Σ n : ℕ, List (E n q)
def cv {n q} (e : E n q) : Constraint n q := ⟨e.1,e.2.1,⟨Vector.ofFn e.2.2,Vector.ofFn e.2.2.symm,by simp,by simp⟩⟩
def inst {q} (p : I q) (h : p.2 ≠ []) : Inst q := ⟨p.1,p.2.map cv,by simpa⟩
def enc {q} (p : I q) := ([p.1,q,p.2.length] ++ p.2.flatMap (fun (u,v,π) => [u.val,v.val] ++ (List.finRange q).map (fun i => (π i).val))).flatMap (fun n => List.replicate n true ++ [false])
theorem words (xs : List Nat) : words₀ xs = xs.flatMap word₀ := by induction xs <;> simp_all [words₀]
theorem bits {q} (p : I q) (h) : gameBits (inst p h) = enc p := by
  simp [gameBits,gameWords,inst,enc,words,List.flatMap_map,Function.comp_def,cstWords,tableWords,cv,word₀,Vector.toList_ofFn,List.ofFn_eq_map,List.map_map]
  rfl
theorem count {n q} (es : List (E n q)) (l : Fin n → Fin q) : nSat l (es.map cv) = (es.filter (fun (u,v,π) => decide (π (l u) = l v))).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.2.2 (l e.1) = l e.2.1 <;> simp [nSat,Constraint.satisfied,cv,h,ih,Nat.add_comm]
noncomputable def bip {q} (p : I q) (h) (hn : (p.2.map (fun e => (e.1,e.2.1))).Nodup)
    (hs : ∃ side : Fin p.1 → Bool, ∀ e ∈ p.2, side e.1 = false ∧ side e.2.1 = true) : Explicit.MOutContract.SimpleBipartite (inst p h) where
  side := hs.choose
  srcSide i := by
    change hs.choose ((p.2.map cv)[i.val]).src₀ = false
    simpa [inst,Fin.getElem_fin,cv] using (hs.choose_spec _ (List.getElem_mem (l := p.2) (n := i.val) (by simpa [inst] using i.isLt))).1
  targetSide i := by
    change hs.choose ((p.2.map cv)[i.val]).target = true
    simpa [inst,Fin.getElem_fin,cv] using (hs.choose_spec _ (List.getElem_mem (l := p.2) (n := i.val) (by simpa [inst] using i.isLt))).2
  endpoints_injective := by
    intro i j hij
    have hi : i.val < (p.2.map (fun e => (e.1,e.2.1))).length := by simpa [inst] using i.isLt
    have hj : j.val < (p.2.map (fun e => (e.1,e.2.1))).length := by simpa [inst] using j.isLt
    change (((p.2.map cv)[i.val]).src₀,((p.2.map cv)[i.val]).target) = (((p.2.map cv)[j.val]).src₀,((p.2.map cv)[j.val]).target) at hij
    apply Fin.ext
    exact congrArg (fun k : Fin (p.2.map (fun e => (e.1,e.2.1))).length => k.val) (show (⟨i.val,hi⟩ : Fin _) = ⟨j.val,hj⟩ from (List.nodup_iff_injective_getElem.mp hn) (by simpa [inst,Fin.getElem_fin,cv] using hij))
end PhaseXfer
end
section
namespace PhaseXfer
open OAI OAI.OptimalMaxCut OAI.MCG OAI.MCG.Fdns OAI.MCG.Fdns.Target OAI.MCG.Fdns.Cpx Explicit.MOutContract Turing
def edge {n q} (c : Constraint n q) : E n q := (c.src₀,c.target,permEquiv c.perm)
def raw {q} (g : Inst q) : I q := ⟨g.vertices,g.csts.map edge⟩
theorem roundtrip {n q} (c : Constraint n q) : cv (edge c) = c := by
  cases c with | mk u v p =>
    cases p with | mk a b ha hb =>
      simp [cv,edge,permEquiv,Vector.ofFn_getElem]
theorem recover {q} (g : Inst q) (h) : inst (raw g) h = g := by
  cases g; simp [inst,raw,List.map_map,Function.comp_def,roundtrip]
end PhaseXfer
end
section
namespace OAI.MCG.ParityGeneral
open Fdns Target Fdns.Cpx Intg Red Explicit
noncomputable section
structure UG (L : List Bool → Prop) (ε δ : ℝ) where
  Alph₀ : ℕ
  AlphAtLeastTwo : 2 ≤ Alph₀
  construct : List Bool → Inst Alph₀
  simpleBipartite : ∀ w, MOutContract.SimpleBipartite (construct w)
  comp₀ : Turing.TM2ComputableInPolyTime id gameBits construct
  completeness : ∀ w, L w → ∃ l, 1-ε ≤ (nSat l (construct w).csts : ℝ) / (construct w).csts.length
  soundness : ∀ w, ¬ L w → ∀ l, (nSat l (construct w).csts : ℝ) / (construct w).csts.length ≤ δ
end
end OAI.MCG.ParityGeneral
end
section
namespace PhaseXfer
open OAI OAI.MCG OAI.OptimalMaxCut OAI.MCG.Fdns OAI.MCG.Fdns.Target OAI.MCG.Fdns.Cpx Explicit.MOutContract Turing
open Intg
noncomputable section
theorem repeatGap : OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro L mat ε δ he he' hd hd'
  obtain ⟨P⟩ := ParameterSelection.exists_outerParameters ε δ he hd
  let d := P.epsilon0 / P.reps
  have hpos : 0 < d := div_pos P.epsilon0_pos (by exact_mod_cast P.reps_pos)
  obtain ⟨q,hq,f,⟨M,hf⟩,spec⟩ := mat d hpos
  let g := fun w => inst (f w) (spec w).1
  let N : TM2ComputableInPolyTime id gameBits g := ⟨M.toTM2ComputableAux,M.time,by
    intro w;change TM2OutputsInTime _ _ (some ((gameBits (inst _ _)).map _)) _;rw [bits];exact M.outputsFun w⟩
  let pres := fun w => bip (f w) (spec w).1 (spec w).2.1 (spec w).2.2.1
  letI : Nonempty (Fin q) := ⟨⟨0,by omega⟩⟩
  let t := P.reps
  have ht : 0 < t := P.reps_pos
  have ho : 2 ≤ q^t := hq.trans (Nat.le_self_pow ht.ne' q)
  let R : ParityGeneral.UG L ε δ := {
    Alph₀ := q^t, AlphAtLeastTwo := ho
    construct := fun w => Explicit.ProdPaddedOut.out₀ (g w) (pres w) t ht
    simpleBipartite := fun w => Explicit.ProdPaddedOut.simpleBipartite _ _ t ht
    comp₀ := Explicit.MProdRt.compose N pres t ht
    completeness := by
      intro w yes; apply (InstValue.exists_rate_ge_iff _ (by omega) _).mpr
      obtain ⟨a,ha⟩ := (spec w).2.2.2.1 yes
      have h := (InstValue.exists_rate_ge_iff (g w) (by omega) (1-(d : ℝ))).mp ⟨a,by simpa [g,inst,count] using ha⟩
      have b := Explicit.ProdPaddedOut.out_completeness (g w) (pres w) t ht h
      have eq : (t : ℝ) * (d : ℝ) = (P.epsilon0 : ℝ) := by dsimp [t,d];push_cast;field_simp [Nat.ne_of_gt P.reps_pos]
      rw [eq] at b; exact (sub_le_sub_left P.epsilon0_le 1).trans b
    soundness := by
      intro w no; apply (InstValue.forall_rate_le_iff _ (by omega) _).mpr
      have h : InstValue.value (g w) ≤ 399/400 := by
        apply (InstValue.forall_rate_le_iff _ (by omega) _).mp; intro a; change Fin (f w).1 → Fin q at a
        simpa [g,inst,count] using (spec w).2.2.2.2 no a
      exact (Explicit.ProdPaddedOut.out_soundness _ (pres w) t ht P.soundness_rate (h.trans (by norm_num))).trans P.delta0_le }
  let f := fun w => raw (R.construct w)
  have hne (w) : (f w).2 ≠ [] := by simpa [f,raw] using (R.construct w).nonempty
  have eqb (w) : enc (f w) = gameBits (R.construct w) := by rw [← bits _ (hne w)]; exact congrArg gameBits (recover _ _)
  refine ⟨R.Alph₀,R.AlphAtLeastTwo,f,⟨⟨R.comp₀.toTM2ComputableAux,R.comp₀.time,?_⟩⟩,?_⟩
  · intro w; change TM2OutputsInTime _ _ (some ((enc (f w)).map _)) _; rw [eqb];exact R.comp₀.outputsFun w
  · intro w
    let g := R.construct w
    let S := R.simpleBipartite w
    have hc (l : Fin g.vertices → Fin R.Alph₀) : nSat l g.csts = (((f w).2).filter (fun (u,v,π) => decide (π (l u) = l v))).length := by
      have h := count (f w).2 l; simpa [f,raw,List.map_map,Function.comp_def,roundtrip,g] using h
    refine ⟨hne _,?_,?_,?_,?_⟩
    · apply List.nodup_iff_injective_getElem.mpr
      intro i j hij
      have hi : i.val < g.csts.length := by simpa [f,raw,g] using i.isLt
      have hj : j.val < g.csts.length := by simpa [f,raw,g] using j.isLt
      apply Fin.ext;exact congrArg (fun k : Fin g.csts.length => k.val) (show (⟨_,hi⟩ : Fin _) = ⟨_,hj⟩ from S.endpoints_injective (by simpa [f,raw,edge,g,Fin.getElem_fin] using hij))
    · refine ⟨S.side,?_⟩; intro e he; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
      exact ⟨S.srcSide ⟨i,hi⟩, S.targetSide ⟨i,hi⟩⟩
    · intro h; obtain ⟨l,hl⟩ := R.completeness w h;exact ⟨l,by change 1 - ε ≤ _ at hl; rw [show (R.construct w).csts = g.csts from rfl] at hl; rw [hc l] at hl; simpa [g,f,raw] using hl⟩
    · intro h l; change Fin g.vertices → Fin R.Alph₀ at l
      have hl := R.soundness w h l
      change (nSat l g.csts : ℝ) / g.csts.length ≤ δ at hl
      rw [hc l] at hl; simpa [g,f,raw] using hl
end
end PhaseXfer
end
theorem OMA.solution : OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := PhaseXfer.repeatGap
