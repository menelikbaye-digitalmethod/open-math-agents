import OMAReductions.R_ComplexityTheory_P_ne_NP_R5
import Mathlib

/-!
# Proof of `OMA.R_ComplexityTheory_P_ne_NP_R5.H2`

Simulates any uniform `poly(s(n))`-state/update one-pass streaming algorithm on a
deterministic 1-way input, 1 two-way work-tape machine in `N * poly(s(n))` steps.
-/

open BitstringEncoding ComplexityTheory Turing Turing.TM2

namespace OMA.R_ComplexityTheory_P_ne_NP_R5


namespace H2Proof

open scoped Classical
noncomputable section

/- ## Section 1: Typed 1-tape 1-way-input programs and combinators -/

inductive Dir
  | L | S | R
  deriving DecidableEq

def Dir.delta : Dir → ℤ
  | .L => -1
  | .S => 0
  | .R => 1

def Dir.toFin3 : Dir → Fin 3
  | .L => ⟨0, by omega⟩
  | .S => ⟨1, by omega⟩
  | .R => ⟨2, by omega⟩

lemma Dir.toFin3_delta (d : Dir) (h : ℤ) : h + ((d.toFin3).val : ℤ) - 1 = h + d.delta := by
  cases d <;> simp [Dir.toFin3, Dir.delta] <;> omega

structure TapeProg (α Out : Type) where
  S : Type
  finS : Fintype S
  start : S
  step : S → Option Bool → α → Sum Out (S × Bool × α × Dir)

namespace TapeProg

variable {α Out Out₁ Out₂ : Type}

def stepCfg (P : TapeProg α Out) (tt : List Bool) :
    Sum (Out × ℕ × (ℤ → α) × ℤ) (P.S × ℕ × (ℤ → α) × ℤ) →
    Sum (Out × ℕ × (ℤ → α) × ℤ) (P.S × ℕ × (ℤ → α) × ℤ)
  | Sum.inl r => Sum.inl r
  | Sum.inr (st, i, t, h) =>
      match P.step st tt[i]? (t h) with
      | Sum.inl o => Sum.inl (o, i, t, h)
      | Sum.inr (st', adv, sym', d) =>
          Sum.inr (st', if adv then i + 1 else i, Function.update t h sym', h + d.delta)

lemma stepCfg_inl_iter (P : TapeProg α Out) (tt : List Bool) (r : Out × ℕ × (ℤ → α) × ℤ) :
    ∀ k, (P.stepCfg tt)^[k] (Sum.inl r) = Sum.inl r
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply]
      exact stepCfg_inl_iter P tt r k

/-- `P` reaches a halting transition returning `o` after exactly `T` non-halting steps. -/
def Reaches (P : TapeProg α Out) (tt : List Bool)
    (i : ℕ) (t : ℤ → α) (h : ℤ)
    (o : Out) (i' : ℕ) (t' : ℤ → α) (h' : ℤ) (T : ℕ) : Prop :=
  ∃ st, (P.stepCfg tt)^[T] (Sum.inr (P.start, i, t, h)) = Sum.inr (st, i', t', h') ∧
    P.step st tt[i']? (t' h') = Sum.inl o

/-- `P` reaches output `o` in at most `B` non-halting steps. -/
def Runs (P : TapeProg α Out) (tt : List Bool)
    (i : ℕ) (t : ℤ → α) (h : ℤ)
    (o : Out) (i' : ℕ) (t' : ℤ → α) (h' : ℤ) (B : ℕ) : Prop :=
  ∃ T ≤ B, P.Reaches tt i t h o i' t' h' T

lemma Runs.mono {P : TapeProg α Out} {tt i t h o i' t' h' B₁ B₂}
    (hR : P.Runs tt i t h o i' t' h' B₁) (hle : B₁ ≤ B₂) :
    P.Runs tt i t h o i' t' h' B₂ := by
  rcases hR with ⟨T, hT, hr⟩
  exact ⟨T, hT.trans hle, hr⟩

/-- Zero-step return program. -/
def ret (o : Out) : TapeProg α Out where
  S := Unit
  finS := inferInstance
  start := ()
  step _ _ _ := Sum.inl o

lemma ret_runs (o : Out) (tt : List Bool) (i : ℕ) (t : ℤ → α) (h : ℤ) :
    (ret o : TapeProg α Out).Runs tt i t h o i t h 0 :=
  ⟨0, le_rfl, (), rfl, rfl⟩

/-- Zero-step inspection / branching program. -/
def inspect (f : Option Bool → α → Out) : TapeProg α Out where
  S := Unit
  finS := inferInstance
  start := ()
  step _ inp sym := Sum.inl (f inp sym)

lemma inspect_runs (f : Option Bool → α → Out) (tt : List Bool) (i : ℕ) (t : ℤ → α) (h : ℤ) :
    (inspect f).Runs tt i t h (f tt[i]? (t h)) i t h 0 :=
  ⟨0, le_rfl, (), rfl, rfl⟩

/-- Single-step action program. -/
def act [Fintype Out] (f : Option Bool → α → Out × Bool × α × Dir) : TapeProg α Out where
  S := Option Out
  finS := inferInstance
  start := none
  step
    | none, inp, sym =>
        let r := f inp sym
        Sum.inr (some r.1, r.2.1, r.2.2.1, r.2.2.2)
    | some o, _, _ => Sum.inl o

lemma act_runs [Fintype Out] (f : Option Bool → α → Out × Bool × α × Dir)
    (tt : List Bool) (i : ℕ) (t : ℤ → α) (h : ℤ) :
    let r := f tt[i]? (t h)
    (act f).Runs tt i t h r.1 (if r.2.1 then i + 1 else i)
      (Function.update t h r.2.2.1) (h + r.2.2.2.delta) 1 := by
  refine ⟨1, le_rfl, some (f tt[i]? (t h)).1, ?_, rfl⟩
  simp [stepCfg, act]

/-- Map the output of a program without adding steps. -/
def mapOut (P : TapeProg α Out₁) (f : Out₁ → Out₂) : TapeProg α Out₂ where
  S := P.S
  finS := P.finS
  start := P.start
  step st inp sym :=
    match P.step st inp sym with
    | Sum.inl o => Sum.inl (f o)
    | Sum.inr r => Sum.inr r

private lemma mapOut_iter (P : TapeProg α Out₁) (f : Out₁ → Out₂) (tt : List Bool) :
    ∀ k st i t h st' i' t' h',
      (P.stepCfg tt)^[k] (Sum.inr (st, i, t, h)) = Sum.inr (st', i', t', h') →
      ((P.mapOut f).stepCfg tt)^[k] (Sum.inr (st, i, t, h)) = Sum.inr (st', i', t', h')
  | 0, st, i, t, h, st', i', t', h', hEq => by
      injection hEq with hEq
      injection hEq with h1 h2
      injection h2 with h3 h4
      injection h4 with h5 h6
      subst h1; subst h3; subst h5; subst h6; rfl
  | k + 1, st, i, t, h, st', i', t', h', hEq => by
      rw [Function.iterate_succ_apply] at hEq ⊢
      cases hs : P.step st tt[i]? (t h) with
      | inl o =>
          have h1 : P.stepCfg tt (Sum.inr (st, i, t, h)) = Sum.inl (o, i, t, h) := by
            simp [stepCfg, hs]
          rw [h1, stepCfg_inl_iter] at hEq
          cases hEq
      | inr r =>
          have h1 : P.stepCfg tt (Sum.inr (st, i, t, h)) =
              Sum.inr (r.1, if r.2.1 then i + 1 else i, Function.update t h r.2.2.1, h + r.2.2.2.delta) := by
            simp [stepCfg, hs]
          have h2 : (P.mapOut f).stepCfg tt (Sum.inr (st, i, t, h)) =
              Sum.inr (r.1, if r.2.1 then i + 1 else i, Function.update t h r.2.2.1, h + r.2.2.2.delta) := by
            simp [stepCfg, mapOut, hs]
          rw [h1] at hEq
          rw [h2]
          exact mapOut_iter P f tt k r.1 _ _ _ st' i' t' h' hEq

lemma mapOut_runs {P : TapeProg α Out₁} (f : Out₁ → Out₂) {tt i t h o i' t' h' B}
    (hR : P.Runs tt i t h o i' t' h' B) :
    (P.mapOut f).Runs tt i t h (f o) i' t' h' B := by
  rcases hR with ⟨T, hT, st, hiter, hst⟩
  exact ⟨T, hT, st, mapOut_iter P f tt T P.start i t h st i' t' h' hiter, by simp [mapOut, hst]⟩

/-- Sequential composition of two programs. -/
def seq [hOut : Fintype Out₁] (P₁ : TapeProg α Out₁) (P₂ : Out₁ → TapeProg α Out₂) :
    TapeProg α Out₂ where
  S := P₁.S ⊕ (Σ o : Out₁, (P₂ o).S)
  finS :=
    letI : Fintype P₁.S := P₁.finS
    letI : ∀ o : Out₁, Fintype (P₂ o).S := fun o => (P₂ o).finS
    inferInstance
  start := Sum.inl P₁.start
  step
    | Sum.inl st₁, inp, sym =>
        match P₁.step st₁ inp sym with
        | Sum.inl o₁ => Sum.inr (Sum.inr ⟨o₁, (P₂ o₁).start⟩, false, sym, Dir.S)
        | Sum.inr (st₁', adv, sym', d) => Sum.inr (Sum.inl st₁', adv, sym', d)
    | Sum.inr ⟨o₁, st₂⟩, inp, sym =>
        match (P₂ o₁).step st₂ inp sym with
        | Sum.inl o₂ => Sum.inl o₂
        | Sum.inr (st₂', adv, sym', d) => Sum.inr (Sum.inr ⟨o₁, st₂'⟩, adv, sym', d)

private lemma seq_iter_left [Fintype Out₁] (P₁ : TapeProg α Out₁) (P₂ : Out₁ → TapeProg α Out₂)
    (tt : List Bool) :
    ∀ k st i t h st' i' t' h',
      (P₁.stepCfg tt)^[k] (Sum.inr (st, i, t, h)) = Sum.inr (st', i', t', h') →
      ((P₁.seq P₂).stepCfg tt)^[k] (Sum.inr (Sum.inl st, i, t, h)) =
        Sum.inr (Sum.inl st', i', t', h')
  | 0, st, i, t, h, st', i', t', h', hEq => by
      injection hEq with hEq
      injection hEq with h1 h2
      injection h2 with h3 h4
      injection h4 with h5 h6
      subst h1; subst h3; subst h5; subst h6; rfl
  | k + 1, st, i, t, h, st', i', t', h', hEq => by
      rw [Function.iterate_succ_apply] at hEq ⊢
      cases hs : P₁.step st tt[i]? (t h) with
      | inl o =>
          have h1 : P₁.stepCfg tt (Sum.inr (st, i, t, h)) = Sum.inl (o, i, t, h) := by
            simp [stepCfg, hs]
          rw [h1, stepCfg_inl_iter] at hEq
          cases hEq
      | inr r =>
          have h1 : P₁.stepCfg tt (Sum.inr (st, i, t, h)) =
              Sum.inr (r.1, if r.2.1 then i + 1 else i, Function.update t h r.2.2.1, h + r.2.2.2.delta) := by
            simp [stepCfg, hs]
          have h2 : (P₁.seq P₂).stepCfg tt (Sum.inr (Sum.inl st, i, t, h)) =
              Sum.inr (Sum.inl r.1, if r.2.1 then i + 1 else i, Function.update t h r.2.2.1, h + r.2.2.2.delta) := by
            simp [stepCfg, seq, hs]
          rw [h1] at hEq
          rw [h2]
          exact seq_iter_left P₁ P₂ tt k r.1 _ _ _ st' i' t' h' hEq

private lemma seq_iter_right [Fintype Out₁] (P₁ : TapeProg α Out₁) (P₂ : Out₁ → TapeProg α Out₂)
    (tt : List Bool) (o₁ : Out₁) :
    ∀ k st i t h st' i' t' h',
      ((P₂ o₁).stepCfg tt)^[k] (Sum.inr (st, i, t, h)) = Sum.inr (st', i', t', h') →
      ((P₁.seq P₂).stepCfg tt)^[k] (Sum.inr (Sum.inr ⟨o₁, st⟩, i, t, h)) =
        Sum.inr (Sum.inr ⟨o₁, st'⟩, i', t', h')
  | 0, st, i, t, h, st', i', t', h', hEq => by
      injection hEq with hEq
      injection hEq with h1 h2
      injection h2 with h3 h4
      injection h4 with h5 h6
      subst h1; subst h3; subst h5; subst h6; rfl
  | k + 1, st, i, t, h, st', i', t', h', hEq => by
      rw [Function.iterate_succ_apply] at hEq ⊢
      cases hs : (P₂ o₁).step st tt[i]? (t h) with
      | inl o =>
          have h1 : (P₂ o₁).stepCfg tt (Sum.inr (st, i, t, h)) = Sum.inl (o, i, t, h) := by
            simp [stepCfg, hs]
          rw [h1, stepCfg_inl_iter] at hEq
          cases hEq
      | inr r =>
          have h1 : (P₂ o₁).stepCfg tt (Sum.inr (st, i, t, h)) =
              Sum.inr (r.1, if r.2.1 then i + 1 else i, Function.update t h r.2.2.1, h + r.2.2.2.delta) := by
            simp [stepCfg, hs]
          have h2 : (P₁.seq P₂).stepCfg tt (Sum.inr (Sum.inr ⟨o₁, st⟩, i, t, h)) =
              Sum.inr (Sum.inr ⟨o₁, r.1⟩, if r.2.1 then i + 1 else i, Function.update t h r.2.2.1, h + r.2.2.2.delta) := by
            simp [stepCfg, seq, hs]
          rw [h1] at hEq
          rw [h2]
          exact seq_iter_right P₁ P₂ tt o₁ k r.1 _ _ _ st' i' t' h' hEq

lemma seq_runs [Fintype Out₁] {P₁ : TapeProg α Out₁} {P₂ : Out₁ → TapeProg α Out₂}
    {tt i t h o₁ i₁ t₁ h₁ B₁ o₂ i₂ t₂ h₂ B₂}
    (h₁R : P₁.Runs tt i t h o₁ i₁ t₁ h₁ B₁)
    (h₂R : (P₂ o₁).Runs tt i₁ t₁ h₁ o₂ i₂ t₂ h₂ B₂) :
    (P₁.seq P₂).Runs tt i t h o₂ i₂ t₂ h₂ (B₁ + 1 + B₂) := by
  rcases h₁R with ⟨T₁, hT₁, st₁, hiter₁, hst₁⟩
  rcases h₂R with ⟨T₂, hT₂, st₂, hiter₂, hst₂⟩
  refine ⟨T₁ + 1 + T₂, by omega, (Sum.inr ⟨o₁, st₂⟩ : (P₁.seq P₂).S), ?_, by simp [seq, hst₂]⟩
  have hL := seq_iter_left P₁ P₂ tt T₁ P₁.start i t h st₁ i₁ t₁ h₁ hiter₁
  have hR := seq_iter_right P₁ P₂ tt o₁ T₂ (P₂ o₁).start i₁ t₁ h₁ st₂ i₂ t₂ h₂ hiter₂
  have hmid : (P₁.seq P₂).stepCfg tt (Sum.inr (Sum.inl st₁, i₁, t₁, h₁)) =
      Sum.inr (Sum.inr ⟨o₁, (P₂ o₁).start⟩, i₁, t₁, h₁) := by
    simp [stepCfg, seq, hst₁, Dir.delta]
  have h1 : ((P₁.seq P₂).stepCfg tt)^[T₁ + 1 + T₂] (Sum.inr ((P₁.seq P₂).start, i, t, h)) =
      ((P₁.seq P₂).stepCfg tt)^[T₂] (((P₁.seq P₂).stepCfg tt)
        (((P₁.seq P₂).stepCfg tt)^[T₁] (Sum.inr (Sum.inl P₁.start, i, t, h)))) := by
    rw [show T₁ + 1 + T₂ = T₂ + (1 + T₁) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one]; rfl
  exact h1.trans <| (congrArg (fun x => ((P₁.seq P₂).stepCfg tt)^[T₂] ((P₁.seq P₂).stepCfg tt x)) hL).trans <|
    (congrArg (fun x => ((P₁.seq P₂).stepCfg tt)^[T₂] x) hmid).trans hR

/-- Tail-recursive loop combinator. -/
def loop {S₀ : Type} [hS₀ : Fintype S₀] (body : S₀ → TapeProg α (S₀ ⊕ Out)) (s₀ : S₀) :
    TapeProg α Out where
  S := Σ s : S₀, (body s).S
  finS :=
    letI : ∀ s : S₀, Fintype (body s).S := fun s => (body s).finS
    inferInstance
  start := ⟨s₀, (body s₀).start⟩
  step
    | ⟨s, st⟩, inp, sym =>
        match (body s).step st inp sym with
        | Sum.inl (Sum.inl s') => Sum.inr (⟨s', (body s').start⟩, false, sym, Dir.S)
        | Sum.inl (Sum.inr o) => Sum.inl o
        | Sum.inr (st', adv, sym', d) => Sum.inr (⟨s, st'⟩, adv, sym', d)

private lemma loop_iter_body {S₀ : Type} [Fintype S₀] (body : S₀ → TapeProg α (S₀ ⊕ Out))
    (s₀ s : S₀) (tt : List Bool) :
    ∀ k st i t h st' i' t' h',
      ((body s).stepCfg tt)^[k] (Sum.inr (st, i, t, h)) = Sum.inr (st', i', t', h') →
      ((loop body s₀).stepCfg tt)^[k] (Sum.inr (⟨s, st⟩, i, t, h)) =
        Sum.inr (⟨s, st'⟩, i', t', h')
  | 0, st, i, t, h, st', i', t', h', hEq => by
      injection hEq with hEq
      injection hEq with h1 h2
      injection h2 with h3 h4
      injection h4 with h5 h6
      subst h1; subst h3; subst h5; subst h6; rfl
  | k + 1, st, i, t, h, st', i', t', h', hEq => by
      rw [Function.iterate_succ_apply] at hEq ⊢
      cases hs : (body s).step st tt[i]? (t h) with
      | inl o =>
          have h1 : (body s).stepCfg tt (Sum.inr (st, i, t, h)) = Sum.inl (o, i, t, h) := by
            simp [stepCfg, hs]
          rw [h1, stepCfg_inl_iter] at hEq
          cases hEq
      | inr r =>
          have h1 : (body s).stepCfg tt (Sum.inr (st, i, t, h)) =
              Sum.inr (r.1, if r.2.1 then i + 1 else i, Function.update t h r.2.2.1, h + r.2.2.2.delta) := by
            simp [stepCfg, hs]
          have h2 : (loop body s₀).stepCfg tt (Sum.inr (⟨s, st⟩, i, t, h)) =
              Sum.inr (⟨s, r.1⟩, if r.2.1 then i + 1 else i, Function.update t h r.2.2.1, h + r.2.2.2.delta) := by
            simp [stepCfg, loop, hs]
          rw [h1] at hEq
          rw [h2]
          exact loop_iter_body body s₀ s tt k r.1 _ _ _ st' i' t' h' hEq

lemma loop_exit {S₀ : Type} [Fintype S₀] {body : S₀ → TapeProg α (S₀ ⊕ Out)} {s : S₀}
    {tt i t h o i' t' h' B}
    (hR : (body s).Runs tt i t h (Sum.inr o) i' t' h' B) :
    (loop body s).Runs tt i t h o i' t' h' B := by
  rcases hR with ⟨T, hT, st, hiter, hst⟩
  exact ⟨T, hT, ⟨s, st⟩, loop_iter_body body s s tt T (body s).start i t h st i' t' h' hiter,
    by simp [loop, hst]⟩

private lemma loop_iter_transfer {S₀ : Type} [Fintype S₀] (body : S₀ → TapeProg α (S₀ ⊕ Out))
    (s s' : S₀) (tt : List Bool) :
    ∀ k (st : Σ u : S₀, (body u).S) i t h (st' : Σ u : S₀, (body u).S) i' t' h',
      ((loop body s').stepCfg tt)^[k] (Sum.inr (st, i, t, h)) = Sum.inr (st', i', t', h') →
      ((loop body s).stepCfg tt)^[k] (Sum.inr (st, i, t, h)) = Sum.inr (st', i', t', h')
  | 0, st, i, t, h, st', i', t', h', hEq => by
      injection hEq with hEq
      injection hEq with h1 h2
      injection h2 with h3 h4
      injection h4 with h5 h6
      subst h1; subst h3; subst h5; subst h6; rfl
  | k + 1, ⟨u, st⟩, i, t, h, st', i', t', h', hEq => by
      rw [Function.iterate_succ_apply] at hEq ⊢
      cases hs : (body u).step st tt[i]? (t h) with
      | inl o =>
          cases o with
          | inl u' =>
              have h1 : (loop body s').stepCfg tt (Sum.inr (⟨u, st⟩, i, t, h)) =
                  Sum.inr (⟨u', (body u').start⟩, i, t, h) := by
                simp [stepCfg, loop, hs, Dir.delta]
              have h2 : (loop body s).stepCfg tt (Sum.inr (⟨u, st⟩, i, t, h)) =
                  Sum.inr (⟨u', (body u').start⟩, i, t, h) := by
                simp [stepCfg, loop, hs, Dir.delta]
              rw [h1] at hEq; rw [h2]
              exact loop_iter_transfer body s s' tt k ⟨u', (body u').start⟩ i t h st' i' t' h' hEq
          | inr out =>
              have h1 : (loop body s').stepCfg tt (Sum.inr (⟨u, st⟩, i, t, h)) =
                  Sum.inl (out, i, t, h) := by
                simp [stepCfg, loop, hs]
              rw [h1, stepCfg_inl_iter] at hEq
              cases hEq
      | inr r =>
          have h1 : (loop body s').stepCfg tt (Sum.inr (⟨u, st⟩, i, t, h)) =
              Sum.inr (⟨u, r.1⟩, if r.2.1 then i + 1 else i, Function.update t h r.2.2.1, h + r.2.2.2.delta) := by
            simp [stepCfg, loop, hs]
          have h2 : (loop body s).stepCfg tt (Sum.inr (⟨u, st⟩, i, t, h)) =
              Sum.inr (⟨u, r.1⟩, if r.2.1 then i + 1 else i, Function.update t h r.2.2.1, h + r.2.2.2.delta) := by
            simp [stepCfg, loop, hs]
          rw [h1] at hEq; rw [h2]
          exact loop_iter_transfer body s s' tt k ⟨u, r.1⟩ _ _ _ st' i' t' h' hEq

lemma loop_cont {S₀ : Type} [Fintype S₀] {body : S₀ → TapeProg α (S₀ ⊕ Out)} {s s' : S₀}
    {tt i t h i₁ t₁ h₁ B₁ o i₂ t₂ h₂ B₂}
    (h₁R : (body s).Runs tt i t h (Sum.inl s') i₁ t₁ h₁ B₁)
    (h₂R : (loop body s').Runs tt i₁ t₁ h₁ o i₂ t₂ h₂ B₂) :
    (loop body s).Runs tt i t h o i₂ t₂ h₂ (B₁ + 1 + B₂) := by
  rcases h₁R with ⟨T₁, hT₁, st₁, hiter₁, hst₁⟩
  rcases h₂R with ⟨T₂, hT₂, st₂, hiter₂, hst₂⟩
  refine ⟨T₁ + 1 + T₂, by omega, st₂, ?_, hst₂⟩
  have hL := loop_iter_body body s s tt T₁ (body s).start i t h st₁ i₁ t₁ h₁ hiter₁
  have hmid : (loop body s).stepCfg tt (Sum.inr (⟨s, st₁⟩, i₁, t₁, h₁)) =
      Sum.inr (⟨s', (body s').start⟩, i₁, t₁, h₁) := by
    simp [stepCfg, loop, hst₁, Dir.delta]
  have hR := loop_iter_transfer body s s' tt T₂ ⟨s', (body s').start⟩ i₁ t₁ h₁ st₂ i₂ t₂ h₂ hiter₂
  have h1 : ((loop body s).stepCfg tt)^[T₁ + 1 + T₂] (Sum.inr ((loop body s).start, i, t, h)) =
      ((loop body s).stepCfg tt)^[T₂] (((loop body s).stepCfg tt)
        (((loop body s).stepCfg tt)^[T₁] (Sum.inr (⟨s, (body s).start⟩, i, t, h)))) := by
    rw [show T₁ + 1 + T₂ = T₂ + (1 + T₁) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one]; rfl
  exact h1.trans <| (congrArg (fun x => ((loop body s).stepCfg tt)^[T₂] ((loop body s).stepCfg tt x)) hL).trans <|
    (congrArg (fun x => ((loop body s).stepCfg tt)^[T₂] x) hmid).trans hR

/-- Transport a `TapeProg α Bool` with a designated blank symbol to the `Fin Q / Fin A` machine
required by `H2`. -/
lemma to_fin_machine [Fintype α] (P : TapeProg α Bool) (blank : α) :
    ∃ (Q A : ℕ) (hQ : 0 < Q) (hA : 0 < A)
      (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3)),
      ∀ (tt : List Bool) (b : Bool) (i' : ℕ) (t' : ℤ → α) (h' : ℤ) (B : ℕ),
        P.Runs tt 0 (fun _ => blank) 0 b i' t' h' B →
        let f : Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ) →
            Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ) := fun
          | Sum.inl b => Sum.inl b
          | Sum.inr (st, i, t, h) => match δ st tt[i]? (t h) with
            | Sum.inl b => Sum.inl b
            | Sum.inr (st', a, s, d) =>
              Sum.inr (st', if a then i + 1 else i, Function.update t h s, h + (d.val : ℤ) - 1)
        ∃ T ≤ B + 1, f^[T] (Sum.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) = Sum.inl b := by
  let _ : Fintype P.S := P.finS
  let Q := Fintype.card P.S
  let A := Fintype.card α
  have hQ : 0 < Q := Fintype.card_pos_iff.2 ⟨P.start⟩
  have hA : 0 < A := Fintype.card_pos_iff.2 ⟨blank⟩
  let eQ : P.S ≃ Fin Q := (Fintype.equivFin P.S).trans
    (Equiv.swap (Fintype.equivFin P.S P.start) ⟨0, hQ⟩)
  let eA : α ≃ Fin A := (Fintype.equivFin α).trans
    (Equiv.swap (Fintype.equivFin α blank) ⟨0, hA⟩)
  have heQ : eQ P.start = ⟨0, hQ⟩ := by simp [eQ]
  have heA : eA blank = ⟨0, hA⟩ := by simp [eA]
  let δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3) :=
    fun q inp a =>
      match P.step (eQ.symm q) inp (eA.symm a) with
      | Sum.inl b => Sum.inl b
      | Sum.inr (st', adv, sym', d) => Sum.inr (eQ st', adv, eA sym', d.toFin3)
  refine ⟨Q, A, hQ, hA, δ, ?_⟩
  intro tt b i' t' h' B hRun
  dsimp only
  set f : Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ) →
      Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ) := fun
    | Sum.inl b => Sum.inl b
    | Sum.inr (st, i, t, h) => match δ st tt[i]? (t h) with
      | Sum.inl b => Sum.inl b
      | Sum.inr (st', a, s, d) =>
        Sum.inr (st', if a then i + 1 else i, Function.update t h s, h + (d.val : ℤ) - 1)
  have hsim : ∀ k st i t h st' i' t' h',
      (P.stepCfg tt)^[k] (Sum.inr (st, i, t, h)) = Sum.inr (st', i', t', h') →
      f^[k] (Sum.inr (eQ st, i, fun z => eA (t z), h)) =
        Sum.inr (eQ st', i', fun z => eA (t' z), h') := by
    intro k
    induction k with
    | zero =>
        intro st i t h st' i' t' h' hEq
        injection hEq with hEq
        injection hEq with h1 h2
        injection h2 with h3 h4
        injection h4 with h5 h6
        subst h1; subst h3; subst h5; subst h6; rfl
    | succ k ih =>
        intro st i t h st' i' t' h' hEq
        rw [Function.iterate_succ_apply] at hEq ⊢
        simp only [stepCfg] at hEq
        cases hs : P.step st tt[i]? (t h) with
        | inl o =>
            rw [hs] at hEq
            rw [stepCfg_inl_iter] at hEq
            cases hEq
        | inr r =>
            rw [hs] at hEq
            have hfstep : f (Sum.inr (eQ st, i, fun z => eA (t z), h)) =
                Sum.inr (eQ r.1, if r.2.1 then i + 1 else i,
                  fun z => eA (Function.update t h r.2.2.1 z), h + r.2.2.2.delta) := by
              have hupd : Function.update (fun z => eA (t z)) h (eA r.2.2.1) =
                  fun z => eA (Function.update t h r.2.2.1 z) := by
                funext z
                by_cases hz : z = h <;> simp [hz]
              simp only [f, δ, Equiv.symm_apply_apply, hs, hupd, Dir.toFin3_delta]
            rw [hfstep]
            exact ih r.1 _ _ _ st' i' t' h' hEq
  rcases hRun with ⟨T, hT, st, hiter, hst⟩
  refine ⟨T + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply']
  have h1 := hsim T P.start 0 (fun _ => blank) 0 st i' t' h' hiter
  rw [heQ] at h1
  have hblank : (fun _ : ℤ => eA blank) = (fun _ : ℤ => ⟨0, hA⟩) := by
    funext _; exact heA
  rw [hblank] at h1
  rw [h1]
  simp [f, δ, hst]

end TapeProg

/- ## Section 2: Finite-token abstraction for `FinTM2` -/

section FinTM2Tok

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

def pushCount : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => pushCount q₁ + pushCount q₂
  | .goto _ => 0
  | .halt => 0

def pushAlong : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushAlong q + 1
  | .peek _ _ q => pushAlong q
  | .pop _ _ q => pushAlong q
  | .load _ q => pushAlong q
  | .branch _ q₁ q₂ => max (pushAlong q₁) (pushAlong q₂)
  | .goto _ => 0
  | .halt => 0

def stmtOps : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtOps q + 1
  | .peek _ _ q => stmtOps q + 1
  | .pop _ _ q => stmtOps q + 1
  | .load _ q => stmtOps q
  | .branch _ q₁ q₂ => max (stmtOps q₁) (stmtOps q₂)
  | .goto _ => 0
  | .halt => 0

def funAt : TM2.Stmt Γ Λ σ → ℕ → Option (Σ k : K, σ → Γ k)
  | .push k f _, 0 => some ⟨k, f⟩
  | .push _ _ q, n + 1 => funAt q n
  | .peek _ _ q, i => funAt q i
  | .pop _ _ q, i => funAt q i
  | .load _ q, i => funAt q i
  | .branch _ q₁ q₂, i =>
      if i < pushCount q₁ then funAt q₁ i else funAt q₂ (i - pushCount q₁)
  | .goto _, _ => none
  | .halt, _ => none

lemma funAt_lt (q : TM2.Stmt Γ Λ σ) (i : ℕ) (p : Σ k : K, σ → Γ k)
    (h : funAt q i = some p) : i < pushCount q := by
  induction q generalizing i with
  | halt => simp [funAt] at h
  | goto _ => simp [funAt] at h
  | load _ q ih => exact ih i h
  | peek _ _ q ih => exact ih i (by simpa [funAt] using h)
  | pop _ _ q ih => exact ih i (by simpa [funAt] using h)
  | push _ _ q ih =>
      cases i with
      | zero => simp [pushCount]
      | succ i =>
          have hi := ih i (by simpa [funAt] using h)
          simp only [pushCount]; omega
  | branch _ q₁ q₂ ih₁ ih₂ =>
      by_cases hi : i < pushCount q₁
      · have := ih₁ i (by simpa [funAt, hi] using h)
        simp only [pushCount]; omega
      · have := ih₂ (i - pushCount q₁) (by simpa [funAt, hi] using h)
        simp only [pushCount]; omega

end FinTM2Tok

local instance (M : FinTM2) : Fintype M.K := M.kFin
local instance (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance (M : FinTM2) : Fintype M.σ := M.σFin

def maxPush (M : FinTM2) : ℕ :=
  ((Finset.univ : Finset M.Λ).toList.map fun l => pushCount (M.m l)).foldr Nat.max 0

def pushBound (M : FinTM2) : ℕ := maxPush M + 1

def pushAlongMax (M : FinTM2) : ℕ :=
  ((Finset.univ : Finset M.Λ).toList.map fun l => pushAlong (M.m l)).foldr Nat.max 0

def stmtOpsMax (M : FinTM2) : ℕ :=
  ((Finset.univ : Finset M.Λ).toList.map fun l => stmtOps (M.m l)).foldr Nat.max 0

private lemma le_foldr_max {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ≤ l.foldr Nat.max 0 := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
      rw [List.foldr]
      rcases List.mem_cons.1 h with rfl | h
      · exact Nat.le_max_left _ _
      · exact (ih h).trans (Nat.le_max_right _ _)

lemma pushCount_le_maxPush (M : FinTM2) (lab : M.Λ) : pushCount (M.m lab) ≤ maxPush M :=
  le_foldr_max (List.mem_map.2 ⟨lab, by simp, rfl⟩)

lemma pushAlong_le_max (M : FinTM2) (lab : M.Λ) : pushAlong (M.m lab) ≤ pushAlongMax M :=
  le_foldr_max (List.mem_map.2 ⟨lab, by simp, rfl⟩)

lemma stmtOps_le_max (M : FinTM2) (lab : M.Λ) : stmtOps (M.m lab) ≤ stmtOpsMax M :=
  le_foldr_max (List.mem_map.2 ⟨lab, by simp, rfl⟩)

local instance pushBound_neZero (M : FinTM2) : NeZero (pushBound M) :=
  ⟨by simp [pushBound]⟩

lemma ofNat_val (M : FinTM2) {a : ℕ} (ha : a < pushBound M) :
    (Fin.ofNat (pushBound M) a).val = a := Nat.mod_eq_of_lt ha

inductive Tok (M : FinTM2)
  | input (b : Bool)
  | push (lab : M.Λ) (idx : Fin (pushBound M)) (v : M.σ) (k : M.K)

def Tok.sumEquiv (M : FinTM2) : Tok M ≃ Bool ⊕ (M.Λ × Fin (pushBound M) × M.σ × M.K) where
  toFun
    | .input b => .inl b
    | .push lab idx v k => .inr ⟨lab, idx, v, k⟩
  invFun
    | .inl b => .input b
    | .inr ⟨lab, idx, v, k⟩ => .push lab idx v k
  left_inv t := by cases t <;> rfl
  right_inv s := by cases s <;> rfl

local instance instFintypeTok (M : FinTM2) : Fintype (Tok M) :=
  Fintype.ofEquiv (Bool ⊕ (M.Λ × Fin (pushBound M) × M.σ × M.K)) (Tok.sumEquiv M).symm

section Decode

variable {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool)

def decode (k : M.K) : Tok M → Option (M.Γ k)
  | .input b => if h : k = M.k₀ then some (h.symm ▸ inpA.invFun b) else none
  | .push lab idx v k' =>
      if _hk : k' = k then
        if _hidx : idx.val < pushCount (M.m lab) then
          match funAt (M.m lab) idx.val with
          | some ⟨k'', f⟩ => if hk'' : k'' = k then some (hk''.symm ▸ f v) else none
          | none => none
        else none
      else none

def decodeList (k : M.K) : List (Tok M) → Option (List (M.Γ k))
  | [] => some []
  | c :: cs =>
      match decode inpA k c with
      | none => none
      | some g => (decodeList k cs).map (g :: ·)

lemma decode_push {lab : M.Λ} {idx : Fin (pushBound M)} {v : M.σ} {k : M.K}
    {f : M.σ → M.Γ k} (hidx : idx.val < pushCount (M.m lab))
    (hfun : funAt (M.m lab) idx.val = some ⟨k, f⟩) :
    decode inpA k (Tok.push lab idx v k) = some (f v) := by
  simp [decode, hidx, hfun]

lemma decodeList_cons_some {k : M.K} {c : Tok M} {cs : List (Tok M)} {g : M.Γ k}
    {t : List (M.Γ k)} (hc : decode inpA k c = some g) (ht : decodeList inpA k cs = some t) :
    decodeList inpA k (c :: cs) = some (g :: t) := by
  simp [decodeList, hc, ht]

lemma decodeList_cons_inv {k : M.K} {c : Tok M} {cs : List (Tok M)} {real : List (M.Γ k)}
    (h : decodeList inpA k (c :: cs) = some real) :
    ∃ g t, decode inpA k c = some g ∧ decodeList inpA k cs = some t ∧ real = g :: t := by
  simp only [decodeList] at h
  cases hc : decode inpA k c with
  | none => simp [hc] at h
  | some g =>
      simp only [hc] at h
      cases ht : decodeList inpA k cs with
      | none => simp [ht] at h
      | some t =>
          simp [ht] at h
          exact ⟨g, t, rfl, rfl, h.symm⟩

lemma decodeList_input (l : List Bool) :
    decodeList inpA M.k₀ (l.map Tok.input) = some (l.map inpA.invFun) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      simp [decodeList, decode, ih]

def decodeOut (outA : M.Γ M.k₁ ≃ Bool) (tok : Tok M) : Bool :=
  match decode inpA M.k₁ tok with
  | some g => outA g
  | none => false

lemma map_decodeOut_of_decodeList (outA : M.Γ M.k₁ ≃ Bool)
    (toks : List (Tok M)) (bs : List Bool)
    (h : decodeList inpA M.k₁ toks = some (bs.map outA.invFun)) :
    toks.map (decodeOut inpA outA) = bs := by
  induction toks generalizing bs with
  | nil =>
      simp [decodeList] at h
      cases bs <;> simp at h ⊢
  | cons c cs ih =>
      rcases decodeList_cons_inv inpA h with ⟨g, t, hc, ht, hEq⟩
      cases bs with
      | nil => simp at hEq
      | cons b bs' =>
          simp only [List.map_cons, List.cons.injEq] at hEq
          rcases hEq with ⟨hg, htail⟩
          subst htail
          simp [decodeOut, hc, ← hg, ih bs' ht]

end Decode

/- ## Section 3: Generic 1-tape primitives and `FinTM2` simulator -/

section TapePrimitives

variable {α β : Type}

def anchorAt (isAnchor : α → Bool) (t : ℤ → α) (a : ℤ) : Prop :=
  ∀ x : ℤ, isAnchor (t x) = decide (x = a)

def dirtyOn (getDirty : α → Bool) (t : ℤ → α) (a : ℤ) (D : ℕ) : Prop :=
  ∀ x : ℤ, getDirty (t x) = decide (a ≤ x ∧ x < a + (D : ℤ))

def cursorOff (getCursor : α → Bool) (t : ℤ → α) : Prop :=
  ∀ x : ℤ, getCursor (t x) = false

def cursorAt (getCursor : α → Bool) (t : ℤ → α) (c : ℤ) : Prop :=
  ∀ x : ℤ, getCursor (t x) = decide (x = c)

def trackList (get : α → Option β) (t : ℤ → α) (a : ℤ) (l : List β) : Prop :=
  ∀ x : ℤ, get (t x) = if a ≤ x then l[(x - a).toNat]? else none

lemma trackList_get_add {get : α → Option β} {t : ℤ → α} {a : ℤ} {l : List β}
    (h : trackList get t a l) (j : ℕ) :
    get (t (a + (j : ℤ))) = l[j]? := by
  have h1 := h (a + (j : ℤ))
  have hle : a ≤ a + (j : ℤ) := by omega
  have hsub : (a + (j : ℤ) - a).toNat = j := by omega
  simpa [hle, hsub] using h1

lemma trackList_get_len {get : α → Option β} {t : ℤ → α} {a : ℤ} {l : List β}
    (h : trackList get t a l) :
    get (t (a + (l.length : ℤ))) = none := by
  rw [trackList_get_add h l.length]
  simp

lemma trackList_snoc {get : α → Option β} {t : ℤ → α} {a : ℤ} {l : List β} {sym' : α} {b : β}
    (h : trackList get t a l) (hb : get sym' = some b) :
    trackList get (Function.update t (a + (l.length : ℤ)) sym') a (l ++ [b]) := by
  intro x
  by_cases hx : x = a + (l.length : ℤ)
  · subst hx
    have hle : a ≤ a + (l.length : ℤ) := by omega
    simp [Function.update_self, hb, hle]
  · simp only [Function.update_of_ne hx, h x]
    split_ifs with hle
    · by_cases hlt : (x - a).toNat < l.length
      · rw [List.getElem?_append_left hlt]
      · have hgt : l.length < (x - a).toNat := by omega
        have h1 : l[(x - a).toNat]? = none := List.getElem?_eq_none (by omega)
        have h2 : (l ++ [b])[(x - a).toNat]? = none :=
          List.getElem?_eq_none (by simp; omega)
        rw [h1, h2]
    · rfl

lemma trackList_dropLast {get : α → Option β} {t : ℤ → α} {a : ℤ} {l : List β} {b : β} {sym' : α}
    (h : trackList get t a (l ++ [b])) (hnone : get sym' = none) :
    trackList get (Function.update t (a + (l.length : ℤ)) sym') a l := by
  intro x
  by_cases hx : x = a + (l.length : ℤ)
  · subst hx
    have hle : a ≤ a + (l.length : ℤ) := by omega
    simp [Function.update_self, hnone, hle]
  · simp only [Function.update_of_ne hx, h x]
    split_ifs with hle
    · by_cases hlt : (x - a).toNat < l.length
      · rw [List.getElem?_append_left hlt]
      · have hgt : l.length < (x - a).toNat := by omega
        have h1 : (l ++ [b])[(x - a).toNat]? = none :=
          List.getElem?_eq_none (by simp; omega)
        have h2 : l[(x - a).toNat]? = none := List.getElem?_eq_none (by omega)
        rw [h1, h2]
    · rfl

lemma dirtyOn_set_at {getDirty : α → Bool} {t : ℤ → α} {a : ℤ} {D L : ℕ} {sym' : α}
    (hd : dirtyOn getDirty t a D) (hLD : L ≤ D) (hset : getDirty sym' = true) :
    dirtyOn getDirty (Function.update t (a + (L : ℤ)) sym') a (max D (L + 1)) := by
  intro x
  by_cases hx : x = a + (L : ℤ)
  · subst hx
    have : a ≤ a + (L : ℤ) ∧ a + (L : ℤ) < a + (max D (L + 1) : ℤ) := by omega
    simp [Function.update_self, hset, this]
  · simp only [Function.update_of_ne hx, hd x]
    congr 1
    exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩

/-- Walk left until `isAnchor sym = true`. -/
def walkLeftToAnchor (isAnchor : α → Bool) : TapeProg α Unit where
  S := Unit
  finS := inferInstance
  start := ()
  step _ _ sym := if isAnchor sym then Sum.inl () else Sum.inr ((), false, sym, Dir.L)

lemma walkLeftToAnchor_runs (isAnchor : α → Bool) (tt : List Bool) (i : ℕ) (t : ℤ → α) (a : ℤ)
    (ha : anchorAt isAnchor t a) :
    ∀ d : ℕ, (walkLeftToAnchor isAnchor).Runs tt i t (a + (d : ℤ)) () i t a d
  | 0 => by
      refine ⟨0, le_rfl, (), ?_, ?_⟩
      · simp only [Nat.cast_zero, add_zero, Function.iterate_zero, id_eq]; rfl
      · have h0 := ha a
        simp [walkLeftToAnchor, h0]
  | d + 1 => by
      rcases walkLeftToAnchor_runs isAnchor tt i t a ha d with ⟨T, hT, st, hiter, hst⟩
      refine ⟨T + 1, by omega, st, ?_, hst⟩
      have hne : isAnchor (t (a + ((d + 1 : ℕ) : ℤ))) = false := by
        rw [ha]; simp; omega
      have hpos : a + ((d + 1 : ℕ) : ℤ) + Dir.L.delta = a + (d : ℤ) := by
        simp [Dir.delta]; omega
      have hstep : (walkLeftToAnchor isAnchor).stepCfg tt
          (Sum.inr ((walkLeftToAnchor isAnchor).start, i, t, a + ((d + 1 : ℕ) : ℤ))) =
          Sum.inr ((walkLeftToAnchor isAnchor).start, i, t, a + (d : ℤ)) := by
        simp only [TapeProg.stepCfg, walkLeftToAnchor, hne, Bool.false_eq_true, ↓reduceIte,
          Function.update_eq_self, hpos]
      rw [Function.iterate_succ_apply, hstep]
      exact hiter

/-- Walk right while `get sym ≠ none`, then write `write sym` at the first `none` cell. -/
def walkRightPush (get : α → Option β) (write : α → α) : TapeProg α Unit where
  S := Bool
  finS := inferInstance
  start := false
  step
    | false, _, sym =>
        match get sym with
        | some _ => Sum.inr (false, false, sym, Dir.R)
        | none => Sum.inr (true, false, write sym, Dir.S)
    | true, _, _ => Sum.inl ()

private lemma walkRightPush_aux (get : α → Option β) (write : α → α) (tt : List Bool)
    (i : ℕ) (t : ℤ → α) (a : ℤ) (l : List β) (hl : trackList get t a l) :
    ∀ k j, j + k = l.length →
      ∃ T ≤ k + 1,
        ((walkRightPush get write).stepCfg tt)^[T] (Sum.inr (false, i, t, a + (j : ℤ))) =
          Sum.inr (true, i, Function.update t (a + (l.length : ℤ)) (write (t (a + (l.length : ℤ)))),
            a + (l.length : ℤ))
  | 0, j, hjk => by
      have hj : j = l.length := by omega
      subst hj
      refine ⟨1, le_rfl, ?_⟩
      have hnone : get (t (a + (l.length : ℤ))) = none := trackList_get_len hl
      simp [TapeProg.stepCfg, walkRightPush, hnone, Dir.delta]
  | k + 1, j, hjk => by
      have hjlt : j < l.length := by omega
      have hsome : get (t (a + (j : ℤ))) = some l[j] := by
        rw [trackList_get_add hl j, List.getElem?_eq_getElem hjlt]
      rcases walkRightPush_aux get write tt i t a l hl k (j + 1) (by omega) with ⟨T, hT, hiter⟩
      refine ⟨T + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply]
      have hpos : a + (j : ℤ) + Dir.R.delta = a + ((j + 1 : ℕ) : ℤ) := by
        simp [Dir.delta]; omega
      have hstep : (walkRightPush get write).stepCfg tt (Sum.inr (false, i, t, a + (j : ℤ))) =
          Sum.inr (false, i, t, a + ((j + 1 : ℕ) : ℤ)) := by
        simp only [TapeProg.stepCfg, walkRightPush, hsome, Bool.false_eq_true, ↓reduceIte,
          Function.update_eq_self, hpos]
      rw [hstep]
      exact hiter

/-- Append a symbol at the end of a `trackList` and return to anchor. -/
def appendListProg (isAnchor : α → Bool) (get : α → Option β) (write : α → α) :
    TapeProg α Unit :=
  (walkRightPush get write).seq fun _ => walkLeftToAnchor isAnchor

lemma appendListProg_runs (isAnchor : α → Bool) (get : α → Option β) (write : α → α)
    (hAncW : ∀ s, isAnchor (write s) = isAnchor s)
    (tt : List Bool) (i : ℕ) (t : ℤ → α) (a : ℤ) (l : List β)
    (ha : anchorAt isAnchor t a) (hl : trackList get t a l) :
    let t' := Function.update t (a + (l.length : ℤ)) (write (t (a + (l.length : ℤ))))
    (appendListProg isAnchor get write).Runs tt i t a () i t' a (2 * l.length + 2) := by
  intro t'
  have h1 : (walkRightPush get write).Runs tt i t a () i t' (a + (l.length : ℤ)) (l.length + 1) := by
    rcases walkRightPush_aux get write tt i t a l hl l.length 0 (by omega) with ⟨T, hT, hiter⟩
    refine ⟨T, hT, true, ?_, rfl⟩
    simpa [walkRightPush] using hiter
  have ha' : anchorAt isAnchor t' a := by
    intro x
    dsimp only [t']
    by_cases hx : x = a + (l.length : ℤ)
    · subst hx; rw [Function.update_self, hAncW, ha]
    · rw [Function.update_of_ne hx, ha]
  have h2 := walkLeftToAnchor_runs isAnchor tt i t' a ha' l.length
  exact (TapeProg.seq_runs h1 h2).mono (by omega)

/-- Walk right to the last element of a `trackList`, read it, and optionally erase it. -/
inductive PeekPopS (β : Type)
  | init
  | scan
  | read
  | done (res : Option β)

def PeekPopS.equiv (β : Type) : PeekPopS β ≃ Fin 3 ⊕ Option β where
  toFun
    | .init => .inl 0
    | .scan => .inl 1
    | .read => .inl 2
    | .done r => .inr r
  invFun
    | .inl ⟨0, _⟩ => .init
    | .inl ⟨1, _⟩ => .scan
    | .inl ⟨2, _⟩ => .read
    | .inr r => .done r
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with ⟨i, hi⟩ | r
    · interval_cases i <;> rfl
    · rfl

local instance instFintypePeekPopS [Fintype β] : Fintype (PeekPopS β) :=
  Fintype.ofEquiv (Fin 3 ⊕ Option β) (PeekPopS.equiv β).symm

def walkRightPeekPop [Fintype β] (get : α → Option β) (pop : Bool) (setNone : α → α) :
    TapeProg α (Option β) where
  S := PeekPopS β
  finS := inferInstance
  start := .init
  step
    | .init, _, sym =>
        match get sym with
        | none => Sum.inl none
        | some _ => Sum.inr (.scan, false, sym, Dir.R)
    | .scan, _, sym =>
        match get sym with
        | some _ => Sum.inr (.scan, false, sym, Dir.R)
        | none => Sum.inr (.read, false, sym, Dir.L)
    | .read, _, sym =>
        let res := get sym
        let sym' := if pop then setNone sym else sym
        Sum.inr (.done res, false, sym', Dir.S)
    | .done res, _, _ => Sum.inl res

private lemma walkRightPeekPop_scan [Fintype β] (get : α → Option β) (pop : Bool)
    (setNone : α → α) (tt : List Bool) (i : ℕ) (t : ℤ → α) (a : ℤ) (l : List β) (b : β)
    (hl : trackList get t a (l ++ [b])) :
    ∀ k j, j + k = l.length + 1 →
      ∃ T ≤ k + 1,
        ((walkRightPeekPop get pop setNone).stepCfg tt)^[T]
            (Sum.inr (PeekPopS.scan, i, t, a + (j : ℤ))) =
          Sum.inr (PeekPopS.read, i, t, a + (l.length : ℤ))
  | 0, j, hjk => by
      have hj : j = l.length + 1 := by omega
      subst hj
      refine ⟨1, le_rfl, ?_⟩
      have hnone : get (t (a + ((l.length + 1 : ℕ) : ℤ))) = none := by
        simpa [List.length_append] using trackList_get_len hl
      have hpos : a + ((l.length + 1 : ℕ) : ℤ) + Dir.L.delta = a + (l.length : ℤ) := by
        simp [Dir.delta]; omega
      simp only [Function.iterate_one, TapeProg.stepCfg, walkRightPeekPop, hnone,
        Bool.false_eq_true, ↓reduceIte, Function.update_eq_self, hpos]
  | k + 1, j, hjk => by
      have hjlt : j < (l ++ [b]).length := by simp; omega
      have hsome : get (t (a + (j : ℤ))) = some (l ++ [b])[j] := by
        rw [trackList_get_add hl j, List.getElem?_eq_getElem hjlt]
      rcases walkRightPeekPop_scan get pop setNone tt i t a l b hl k (j + 1) (by omega) with
        ⟨T, hT, hiter⟩
      refine ⟨T + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply]
      have hpos : a + (j : ℤ) + Dir.R.delta = a + ((j + 1 : ℕ) : ℤ) := by
        simp [Dir.delta]; omega
      have hstep : (walkRightPeekPop get pop setNone).stepCfg tt
          (Sum.inr (PeekPopS.scan, i, t, a + (j : ℤ))) =
          Sum.inr (PeekPopS.scan, i, t, a + ((j + 1 : ℕ) : ℤ)) := by
        simp only [TapeProg.stepCfg, walkRightPeekPop, hsome, Bool.false_eq_true, ↓reduceIte,
          Function.update_eq_self, hpos]
      rw [hstep]
      exact hiter

/-- Peek (`pop = false`) or pop (`pop = true`) the rightmost element of a `trackList`,
returning to anchor. -/
def peekPopProg [Fintype β] (isAnchor : α → Bool) (get : α → Option β)
    (pop : Bool) (setNone : α → α) : TapeProg α (Option β) :=
  (walkRightPeekPop get pop setNone).seq fun res =>
    (walkLeftToAnchor isAnchor).mapOut fun _ => res

lemma peekPopProg_runs_nil [Fintype β] (isAnchor : α → Bool) (get : α → Option β)
    (pop : Bool) (setNone : α → α)
    (tt : List Bool) (i : ℕ) (t : ℤ → α) (a : ℤ)
    (ha : anchorAt isAnchor t a) (hl : trackList get t a []) :
    (peekPopProg isAnchor get pop setNone).Runs tt i t a none i t a 1 := by
  have h1 : (walkRightPeekPop get pop setNone).Runs tt i t a none i t a 0 := by
    refine ⟨0, le_rfl, .init, rfl, ?_⟩
    have h0 : get (t a) = none := by simpa using trackList_get_add hl 0
    simp [walkRightPeekPop, h0]
  have h2 := TapeProg.mapOut_runs (fun _ => (none : Option β))
    (walkLeftToAnchor_runs isAnchor tt i t a ha 0)
  exact (TapeProg.seq_runs (P₂ := fun res => (walkLeftToAnchor isAnchor).mapOut fun _ => res)
    h1 (by simpa using h2)).mono (by omega)

lemma peekPopProg_runs_snoc [Fintype β] (isAnchor : α → Bool) (get : α → Option β)
    (pop : Bool) (setNone : α → α)
    (hAncN : ∀ s, isAnchor (setNone s) = isAnchor s)
    (tt : List Bool) (i : ℕ) (t : ℤ → α) (a : ℤ) (l : List β) (b : β)
    (ha : anchorAt isAnchor t a) (hl : trackList get t a (l ++ [b])) :
    let t' := if pop then Function.update t (a + (l.length : ℤ)) (setNone (t (a + (l.length : ℤ))))
              else t
    (peekPopProg isAnchor get pop setNone).Runs tt i t a (some b) i t' a (2 * (l.length + 1) + 2) := by
  intro t'
  have h1 : (walkRightPeekPop get pop setNone).Runs tt i t a (some b) i t'
      (a + (l.length : ℤ)) (l.length + 3) := by
    have h0lt : 0 < (l ++ [b]).length := by simp
    have h0some : get (t a) = some (l ++ [b])[0] := by
      have := trackList_get_add hl 0
      simpa [List.getElem?_eq_getElem h0lt] using this
    rcases walkRightPeekPop_scan get pop setNone tt i t a l b hl l.length 1 (by omega) with
      ⟨T, hT, hiter⟩
    have hlast : get (t (a + (l.length : ℤ))) = some b := by
      rw [trackList_get_add hl l.length]
      simp
    have hinit : (walkRightPeekPop get pop setNone).stepCfg tt
        (Sum.inr (PeekPopS.init, i, t, a)) =
        Sum.inr (PeekPopS.scan, i, t, a + ((1 : ℕ) : ℤ)) := by
      simp [TapeProg.stepCfg, walkRightPeekPop, h0some, Dir.delta]
    have hread : (walkRightPeekPop get pop setNone).stepCfg tt
        (Sum.inr (PeekPopS.read, i, t, a + (l.length : ℤ))) =
        Sum.inr (PeekPopS.done (some b), i, t', a + (l.length : ℤ)) := by
      cases pop <;> simp [TapeProg.stepCfg, walkRightPeekPop, hlast, t', Dir.delta]
    refine ⟨T + 2, by omega, PeekPopS.done (some b), ?_, rfl⟩
    have hsplit : ((walkRightPeekPop get pop setNone).stepCfg tt)^[T + 2]
        (Sum.inr ((walkRightPeekPop get pop setNone).start, i, t, a)) =
        (walkRightPeekPop get pop setNone).stepCfg tt
          (((walkRightPeekPop get pop setNone).stepCfg tt)^[T]
            ((walkRightPeekPop get pop setNone).stepCfg tt (Sum.inr (PeekPopS.init, i, t, a)))) := by
      rw [show T + 2 = 1 + (T + 1) by omega, Function.iterate_add_apply, Function.iterate_one,
        Function.iterate_succ_apply]; rfl
    exact hsplit.trans <|
      (congrArg (fun x => (walkRightPeekPop get pop setNone).stepCfg tt
        (((walkRightPeekPop get pop setNone).stepCfg tt)^[T] x)) hinit).trans <|
      (congrArg ((walkRightPeekPop get pop setNone).stepCfg tt) hiter).trans hread
  have ha' : anchorAt isAnchor t' a := by
    cases pop with
    | false => exact ha
    | true =>
        intro x
        dsimp only [t']
        by_cases hx : x = a + (l.length : ℤ)
        · subst hx; rw [if_pos rfl, Function.update_self, hAncN, ha]
        · rw [if_pos rfl, Function.update_of_ne hx, ha]
  have h2 := TapeProg.mapOut_runs (fun _ => some b)
    (walkLeftToAnchor_runs isAnchor tt i t' a ha' l.length)
  exact (TapeProg.seq_runs (P₂ := fun res => (walkLeftToAnchor isAnchor).mapOut fun _ => res)
    h1 h2).mono (by omega)

/-- Sweep right while `cond sym = true`, applying `upd` to each cell. -/
def sweepRight (cond : α → Bool) (upd : α → α) : TapeProg α Unit where
  S := Unit
  finS := inferInstance
  start := ()
  step _ _ sym :=
    if cond sym then Sum.inr ((), false, upd sym, Dir.R) else Sum.inl ()

private lemma sweepRight_aux (cond : α → Bool) (upd : α → α) (tt : List Bool)
    (i : ℕ) (a : ℤ) (L : ℕ) :
    ∀ k j (t : ℤ → α), j + k = L →
      (∀ m, j ≤ m → m < L → cond (t (a + (m : ℤ))) = true) →
      cond (t (a + (L : ℤ))) = false →
      (sweepRight cond upd).Runs tt i t (a + (j : ℤ)) () i
        (fun x => if a + (j : ℤ) ≤ x ∧ x < a + (L : ℤ) then upd (t x) else t x)
        (a + (L : ℤ)) k
  | 0, j, t, hjk, _, hfalse => by
      have hj : j = L := by omega
      subst hj
      have ht : (fun x => if a + (j : ℤ) ≤ x ∧ x < a + (j : ℤ) then upd (t x) else t x) = t := by
        funext x; split_ifs with h <;> [omega; rfl]
      refine ⟨0, le_rfl, (), ?_, ?_⟩
      · rw [ht]; rfl
      · rw [ht]; simp [sweepRight, hfalse]
  | k + 1, j, t, hjk, htrue, hfalse => by
      have hjlt : j < L := by omega
      have hcondj : cond (t (a + (j : ℤ))) = true := htrue j le_rfl hjlt
      let t₁ := Function.update t (a + (j : ℤ)) (upd (t (a + (j : ℤ))))
      have htrue₁ : ∀ m, j + 1 ≤ m → m < L → cond (t₁ (a + (m : ℤ))) = true := by
        intro m hm1 hm2
        have hne : a + (m : ℤ) ≠ a + (j : ℤ) := by omega
        simp [t₁, Function.update_of_ne hne, htrue m (by omega) hm2]
      have hfalse₁ : cond (t₁ (a + (L : ℤ))) = false := by
        have hne : a + (L : ℤ) ≠ a + (j : ℤ) := by omega
        simp [t₁, Function.update_of_ne hne, hfalse]
      rcases sweepRight_aux cond upd tt i a L k (j + 1) t₁ (by omega) htrue₁ hfalse₁ with
        ⟨T, hT, st, hiter, hst⟩
      have htEq :
          (fun x => if a + ((j + 1 : ℕ) : ℤ) ≤ x ∧ x < a + (L : ℤ) then upd (t₁ x) else t₁ x) =
          (fun x => if a + (j : ℤ) ≤ x ∧ x < a + (L : ℤ) then upd (t x) else t x) := by
        funext x
        by_cases hx : x = a + (j : ℤ)
        · subst hx
          have h1 : ¬ (a + ((j + 1 : ℕ) : ℤ) ≤ a + (j : ℤ) ∧ a + (j : ℤ) < a + (L : ℤ)) := by omega
          have h2 : a + (j : ℤ) ≤ a + (j : ℤ) ∧ a + (j : ℤ) < a + (L : ℤ) := by omega
          rw [if_neg h1, if_pos h2]; simp [t₁]
        · have hne1 : t₁ x = t x := Function.update_of_ne hx _ _
          have hiff : (a + ((j + 1 : ℕ) : ℤ) ≤ x ∧ x < a + (L : ℤ)) ↔
              (a + (j : ℤ) ≤ x ∧ x < a + (L : ℤ)) := by omega
          rw [hne1]
          by_cases hc : a + (j : ℤ) ≤ x ∧ x < a + (L : ℤ)
          · rw [if_pos (hiff.2 hc), if_pos hc]
          · rw [if_neg (fun h => hc (hiff.1 h)), if_neg hc]
      rw [htEq] at hiter hst
      refine ⟨T + 1, by omega, st, ?_, hst⟩
      have hpos : a + (j : ℤ) + Dir.R.delta = a + ((j + 1 : ℕ) : ℤ) := by
        simp [Dir.delta]; omega
      have hstep : (sweepRight cond upd).stepCfg tt
          (Sum.inr ((sweepRight cond upd).start, i, t, a + (j : ℤ))) =
          Sum.inr ((sweepRight cond upd).start, i, t₁, a + ((j + 1 : ℕ) : ℤ)) := by
        simp [TapeProg.stepCfg, sweepRight, hcondj, t₁, hpos]
      rw [Function.iterate_succ_apply, hstep]
      exact hiter

/-- Sweep right applying `upd` while `cond = true`, then walk left back to anchor. -/
def sweepAndReturn (isAnchor : α → Bool) (cond : α → Bool) (upd : α → α) : TapeProg α Unit :=
  (sweepRight cond upd).seq fun _ => walkLeftToAnchor isAnchor

lemma sweepAndReturn_runs (isAnchor : α → Bool) (cond : α → Bool) (upd : α → α)
    (hAncU : ∀ s, isAnchor (upd s) = isAnchor s)
    (tt : List Bool) (i : ℕ) (t : ℤ → α) (a : ℤ) (L : ℕ)
    (ha : anchorAt isAnchor t a)
    (htrue : ∀ m < L, cond (t (a + (m : ℤ))) = true)
    (hfalse : cond (t (a + (L : ℤ))) = false) :
    (sweepAndReturn isAnchor cond upd).Runs tt i t a () i
      (fun x => if a ≤ x ∧ x < a + (L : ℤ) then upd (t x) else t x) a (2 * L + 1) := by
  have h1 := sweepRight_aux cond upd tt i a L L 0 t (by omega) (fun m _ hm => htrue m hm) hfalse
  simp only [Nat.cast_zero, add_zero] at h1
  have ha' : anchorAt isAnchor
      (fun x => if a ≤ x ∧ x < a + (L : ℤ) then upd (t x) else t x) a := by
    intro x
    dsimp only
    by_cases hx : a ≤ x ∧ x < a + (L : ℤ)
    · rw [if_pos hx, hAncU, ha]
    · rw [if_neg hx, ha]
  have h2 := walkLeftToAnchor_runs isAnchor tt i _ a ha' L
  exact (TapeProg.seq_runs h1 h2).mono (by omega)

/-- Shift a `Option Bool` track right by 1 cell, then return to anchor. -/
def shiftRightAux (get : α → Option Bool) (set : Option Bool → α → α) : TapeProg α Unit where
  S := Option (Option Bool)
  finS := inferInstance
  start := some none
  step
    | some c, _, sym =>
        match get sym with
        | some b => Sum.inr (some (some b), false, set c sym, Dir.R)
        | none => Sum.inr (none, false, set c sym, Dir.S)
    | none, _, _ => Sum.inl ()

private lemma shiftRightAux_run (get : α → Option Bool) (set : Option Bool → α → α)
    (tt : List Bool) (i : ℕ) (a : ℤ) (l : List Bool) :
    ∀ k j (t : ℤ → α) (c : Option Bool), j + k = l.length →
      (∀ m, j ≤ m → get (t (a + (m : ℤ))) = l[m]?) →
      ∃ T ≤ k + 1,
        ((shiftRightAux get set).stepCfg tt)^[T] (Sum.inr (some c, i, t, a + (j : ℤ))) =
          Sum.inr (none, i,
            fun x =>
              if a + (j : ℤ) ≤ x ∧ x ≤ a + (l.length : ℤ) then
                set (if x = a + (j : ℤ) then c else l[(x - a - 1).toNat]?) (t x)
              else t x,
            a + (l.length : ℤ))
  | 0, j, t, c, hjk, hget => by
      have hj : j = l.length := by omega
      subst hj
      refine ⟨1, le_rfl, ?_⟩
      have hnone : get (t (a + (l.length : ℤ))) = none := by
        rw [hget l.length le_rfl]; simp
      have ht : Function.update t (a + (l.length : ℤ)) (set c (t (a + (l.length : ℤ)))) =
          fun x =>
            if a + (l.length : ℤ) ≤ x ∧ x ≤ a + (l.length : ℤ) then
              set (if x = a + (l.length : ℤ) then c else l[(x - a - 1).toNat]?) (t x)
            else t x := by
        funext x
        by_cases hx : x = a + (l.length : ℤ)
        · subst hx; simp [Function.update_self]
        · have hnot : ¬ (a + (l.length : ℤ) ≤ x ∧ x ≤ a + (l.length : ℤ)) := by omega
          rw [Function.update_of_ne hx, if_neg hnot]
      simp [TapeProg.stepCfg, shiftRightAux, hnone, Dir.delta, ht]
  | k + 1, j, t, c, hjk, hget => by
      have hjlt : j < l.length := by omega
      have hsome : get (t (a + (j : ℤ))) = some l[j] := by
        rw [hget j le_rfl, List.getElem?_eq_getElem hjlt]
      let t₁ := Function.update t (a + (j : ℤ)) (set c (t (a + (j : ℤ))))
      have hget₁ : ∀ m, j + 1 ≤ m → get (t₁ (a + (m : ℤ))) = l[m]? := by
        intro m hm
        have hne : a + (m : ℤ) ≠ a + (j : ℤ) := by omega
        simp [t₁, Function.update_of_ne hne, hget m (by omega)]
      rcases shiftRightAux_run get set tt i a l k (j + 1) t₁ (some l[j]) (by omega) hget₁ with
        ⟨T, hT, hiter⟩
      have htEq :
          (fun x =>
            if a + ((j + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ a + (l.length : ℤ) then
              set (if x = a + ((j + 1 : ℕ) : ℤ) then some l[j] else l[(x - a - 1).toNat]?) (t₁ x)
            else t₁ x) =
          (fun x =>
            if a + (j : ℤ) ≤ x ∧ x ≤ a + (l.length : ℤ) then
              set (if x = a + (j : ℤ) then c else l[(x - a - 1).toNat]?) (t x)
            else t x) := by
        funext x
        by_cases hx : x = a + (j : ℤ)
        · subst hx
          have h1 : ¬ (a + ((j + 1 : ℕ) : ℤ) ≤ a + (j : ℤ) ∧ a + (j : ℤ) ≤ a + (l.length : ℤ)) := by
            omega
          have h2 : a + (j : ℤ) ≤ a + (j : ℤ) ∧ a + (j : ℤ) ≤ a + (l.length : ℤ) := by omega
          rw [if_neg h1, if_pos h2, if_pos rfl]
          simp [t₁]
        · have hne1 : t₁ x = t x := Function.update_of_ne hx _ _
          by_cases hx1 : x = a + ((j + 1 : ℕ) : ℤ)
          · subst hx1
            have h1 : a + ((j + 1 : ℕ) : ℤ) ≤ a + ((j + 1 : ℕ) : ℤ) ∧
                a + ((j + 1 : ℕ) : ℤ) ≤ a + (l.length : ℤ) := by omega
            have h2 : a + (j : ℤ) ≤ a + ((j + 1 : ℕ) : ℤ) ∧
                a + ((j + 1 : ℕ) : ℤ) ≤ a + (l.length : ℤ) := by omega
            have hidx : (a + ((j + 1 : ℕ) : ℤ) - a - 1).toNat = j := by omega
            rw [if_pos h1, if_pos rfl, if_pos h2, if_neg hx, hne1, hidx,
              List.getElem?_eq_getElem hjlt]
          · have hiff : (a + ((j + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ a + (l.length : ℤ)) ↔
                (a + (j : ℤ) ≤ x ∧ x ≤ a + (l.length : ℤ)) := by omega
            rw [hne1]
            by_cases hc : a + (j : ℤ) ≤ x ∧ x ≤ a + (l.length : ℤ)
            · rw [if_pos (hiff.2 hc), if_neg hx1, if_pos hc, if_neg hx]
            · rw [if_neg (fun h => hc (hiff.1 h)), if_neg hc]
      rw [htEq] at hiter
      refine ⟨T + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply]
      have hpos : a + (j : ℤ) + Dir.R.delta = a + ((j + 1 : ℕ) : ℤ) := by
        simp [Dir.delta]; omega
      have hstep : (shiftRightAux get set).stepCfg tt (Sum.inr (some c, i, t, a + (j : ℤ))) =
          Sum.inr (some (some l[j]), i, t₁, a + ((j + 1 : ℕ) : ℤ)) := by
        simp [TapeProg.stepCfg, shiftRightAux, hsome, t₁, hpos]
      rw [hstep]
      exact hiter

def shiftRightProg (isAnchor : α → Bool) (get : α → Option Bool) (set : Option Bool → α → α) :
    TapeProg α Unit :=
  (shiftRightAux get set).seq fun _ => walkLeftToAnchor isAnchor

lemma shiftRightProg_runs (isAnchor : α → Bool) (get : α → Option Bool)
    (set : Option Bool → α → α)
    (hAncS : ∀ v s, isAnchor (set v s) = isAnchor s)
    (tt : List Bool) (i : ℕ) (t : ℤ → α) (a : ℤ) (l : List Bool)
    (ha : anchorAt isAnchor t a) (hl : trackList get t a l) :
    let t' := fun x =>
      if a ≤ x ∧ x ≤ a + (l.length : ℤ) then
        set (if x = a then none else l[(x - a - 1).toNat]?) (t x)
      else t x
    (shiftRightProg isAnchor get set).Runs tt i t a () i t' a (2 * l.length + 2) := by
  intro t'
  have h1 : (shiftRightAux get set).Runs tt i t a () i t' (a + (l.length : ℤ)) (l.length + 1) := by
    rcases shiftRightAux_run get set tt i a l l.length 0 t none (by omega)
        (fun m _ => trackList_get_add hl m) with ⟨T, hT, hiter⟩
    refine ⟨T, hT, none, ?_, rfl⟩
    simpa [shiftRightAux, t'] using hiter
  have ha' : anchorAt isAnchor t' a := by
    intro x
    dsimp only [t']
    by_cases hx : a ≤ x ∧ x ≤ a + (l.length : ℤ)
    · rw [if_pos hx, hAncS, ha]
    · rw [if_neg hx, ha]
  have h2 := walkLeftToAnchor_runs isAnchor tt i t' a ha' l.length
  exact (TapeProg.seq_runs h1 h2).mono (by omega)

end TapePrimitives

/- ### Generic `TM2Slot` and 1-tape `FinTM2` simulator -/

structure TM2Slot (α : Type) (M : FinTM2) where
  isAnchor : α → Bool
  getDirty : α → Bool
  setDirty : Bool → α → α
  getStk : M.K → α → Option (Tok M)
  setStk : M.K → Option (Tok M) → α → α
  clearAll : α → α
  isAnchor_setStk : ∀ k v s, isAnchor (setStk k v s) = isAnchor s
  isAnchor_setDirty : ∀ d s, isAnchor (setDirty d s) = isAnchor s
  isAnchor_clearAll : ∀ s, isAnchor (clearAll s) = isAnchor s
  getDirty_setStk : ∀ k v s, getDirty (setStk k v s) = getDirty s
  getDirty_setDirty : ∀ d s, getDirty (setDirty d s) = d
  getDirty_clearAll : ∀ s, getDirty (clearAll s) = false
  getStk_setStk_same : ∀ k v s, getStk k (setStk k v s) = v
  getStk_setStk_ne : ∀ k k' v s, k' ≠ k → getStk k' (setStk k v s) = getStk k' s
  getStk_setDirty : ∀ k d s, getStk k (setDirty d s) = getStk k s
  getStk_clearAll : ∀ k s, getStk k (clearAll s) = none

namespace TM2Slot

variable {α : Type} {M : FinTM2}

/-- Pointwise relation tracking cells modified only through `slot` operations. -/
inductive Rel (slot : TM2Slot α M) : α → α → Prop
  | refl (s : α) : Rel slot s s
  | setStk (k : M.K) (v : Option (Tok M)) {s₁ s₂ : α} :
      Rel slot s₁ s₂ → Rel slot s₁ (slot.setStk k v s₂)
  | setDirty (d : Bool) {s₁ s₂ : α} :
      Rel slot s₁ s₂ → Rel slot s₁ (slot.setDirty d s₂)
  | clearAll {s₁ s₂ : α} :
      Rel slot s₁ s₂ → Rel slot s₁ (slot.clearAll s₂)

lemma Rel.trans {slot : TM2Slot α M} {s₁ s₂ s₃ : α} (h₁ : slot.Rel s₁ s₂) (h₂ : slot.Rel s₂ s₃) :
    slot.Rel s₁ s₃ := by
  induction h₂ with
  | refl => exact h₁
  | setStk k v _ ih => exact .setStk k v (ih h₁)
  | setDirty d _ ih => exact .setDirty d (ih h₁)
  | clearAll _ ih => exact .clearAll (ih h₁)

lemma Rel.preserves {slot : TM2Slot α M} {γ : Type} (proj : α → γ)
    (h1 : ∀ k v s, proj (slot.setStk k v s) = proj s)
    (h2 : ∀ d s, proj (slot.setDirty d s) = proj s)
    (h3 : ∀ s, proj (slot.clearAll s) = proj s)
    {s₁ s₂ : α} (hr : slot.Rel s₁ s₂) : proj s₂ = proj s₁ := by
  induction hr with
  | refl => rfl
  | setStk k v _ ih => rw [h1, ih]
  | setDirty d _ ih => rw [h2, ih]
  | clearAll _ ih => rw [h3, ih]

variable (slot : TM2Slot α M)

def stksAt (t : ℤ → α) (a : ℤ) (toks : M.K → List (Tok M)) : Prop :=
  ∀ k, trackList (slot.getStk k) t a (toks k).reverse

def stksEmpty (t : ℤ → α) : Prop :=
  ∀ k x, slot.getStk k (t x) = none

def pushStk (k : M.K) (tok : Tok M) : TapeProg α Unit :=
  appendListProg slot.isAnchor (slot.getStk k)
    (fun s => slot.setDirty true (slot.setStk k (some tok) s))

def peekStk (k : M.K) : TapeProg α (Option (Tok M)) :=
  peekPopProg slot.isAnchor (slot.getStk k) false (slot.setStk k none)

def popStk (k : M.K) : TapeProg α (Option (Tok M)) :=
  peekPopProg slot.isAnchor (slot.getStk k) true (slot.setStk k none)

def cleanDirty : TapeProg α Unit :=
  sweepAndReturn slot.isAnchor slot.getDirty slot.clearAll

lemma pushStk_runs (k : M.K) (tok : Tok M) (tt : List Bool) (i : ℕ) (t : ℤ → α) (a : ℤ)
    (toks : M.K → List (Tok M)) (D : ℕ)
    (ha : anchorAt slot.isAnchor t a)
    (hs : slot.stksAt t a toks)
    (hd : dirtyOn slot.getDirty t a D)
    (hD : ∀ k', (toks k').length ≤ D) :
    ∃ t',
      (slot.pushStk k tok).Runs tt i t a () i t' a (2 * D + 2) ∧
      anchorAt slot.isAnchor t' a ∧
      slot.stksAt t' a (Function.update toks k (tok :: toks k)) ∧
      dirtyOn slot.getDirty t' a (max D ((toks k).length + 1)) ∧
      (∀ x, slot.Rel (t x) (t' x)) := by
  have hAncW : ∀ s, slot.isAnchor (slot.setDirty true (slot.setStk k (some tok) s)) =
      slot.isAnchor s := fun s => by rw [slot.isAnchor_setDirty, slot.isAnchor_setStk]
  have hR := appendListProg_runs slot.isAnchor (slot.getStk k)
    (fun s => slot.setDirty true (slot.setStk k (some tok) s)) hAncW
    tt i t a (toks k).reverse ha (hs k)
  let t' := Function.update t (a + ((toks k).reverse.length : ℤ))
    (slot.setDirty true (slot.setStk k (some tok) (t (a + ((toks k).reverse.length : ℤ)))))
  refine ⟨t', hR.mono (by simp; have := hD k; omega), ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [t']
    by_cases hx : x = a + ((toks k).reverse.length : ℤ)
    · subst hx; rw [Function.update_self, hAncW, ha]
    · rw [Function.update_of_ne hx, ha]
  · intro k'
    by_cases hk : k' = k
    · subst hk
      simpa [t', Function.update_self, List.reverse_cons] using
        trackList_snoc (hs k') (b := tok) (by rw [slot.getStk_setDirty, slot.getStk_setStk_same])
    · rw [Function.update_of_ne hk]
      intro x
      dsimp only [t']
      by_cases hx : x = a + ((toks k).reverse.length : ℤ)
      · subst hx
        rw [Function.update_self, slot.getStk_setDirty, slot.getStk_setStk_ne k k' _ _ hk, hs k']
      · rw [Function.update_of_ne hx, hs k']
  · simpa [t', List.length_reverse] using
      dirtyOn_set_at hd (hD k) (slot.getDirty_setDirty true _)
  · intro x
    dsimp only [t']
    by_cases hx : x = a + ((toks k).reverse.length : ℤ)
    · subst hx
      rw [Function.update_self]
      exact .setDirty true (.setStk k (some tok) (.refl _))
    · rw [Function.update_of_ne hx]
      exact .refl _

lemma peekStk_runs (k : M.K) (tt : List Bool) (i : ℕ) (t : ℤ → α) (a : ℤ)
    (toks : M.K → List (Tok M)) (D : ℕ)
    (ha : anchorAt slot.isAnchor t a)
    (hs : slot.stksAt t a toks)
    (hD : ∀ k', (toks k').length ≤ D) :
    (slot.peekStk k).Runs tt i t a (toks k).head? i t a (2 * D + 2) := by
  cases hk : toks k with
  | nil =>
      have hl : trackList (slot.getStk k) t a [] := by simpa [hk] using hs k
      exact (peekPopProg_runs_nil slot.isAnchor (slot.getStk k) false (slot.setStk k none)
        tt i t a ha hl).mono (by omega)
  | cons c cs =>
      have hl : trackList (slot.getStk k) t a (cs.reverse ++ [c]) := by
        simpa [hk, List.reverse_cons] using hs k
      have hlen : cs.reverse.length + 1 ≤ D := by
        have := hD k; simp [hk] at this; simp; omega
      have hR := peekPopProg_runs_snoc slot.isAnchor (slot.getStk k) false (slot.setStk k none)
        (slot.isAnchor_setStk k none) tt i t a cs.reverse c ha hl
      simpa [peekStk] using hR.mono (by omega)

lemma popStk_runs (k : M.K) (tt : List Bool) (i : ℕ) (t : ℤ → α) (a : ℤ)
    (toks : M.K → List (Tok M)) (D : ℕ)
    (ha : anchorAt slot.isAnchor t a)
    (hs : slot.stksAt t a toks)
    (hd : dirtyOn slot.getDirty t a D)
    (hD : ∀ k', (toks k').length ≤ D) :
    ∃ t',
      (slot.popStk k).Runs tt i t a (toks k).head? i t' a (2 * D + 2) ∧
      anchorAt slot.isAnchor t' a ∧
      slot.stksAt t' a (Function.update toks k (toks k).tail) ∧
      dirtyOn slot.getDirty t' a D ∧
      (∀ x, slot.Rel (t x) (t' x)) := by
  cases hk : toks k with
  | nil =>
      have hl : trackList (slot.getStk k) t a [] := by simpa [hk] using hs k
      refine ⟨t, (peekPopProg_runs_nil slot.isAnchor (slot.getStk k) true (slot.setStk k none)
        tt i t a ha hl).mono (by omega), ha, ?_, hd, fun _ => .refl _⟩
      intro k'
      by_cases hk' : k' = k
      · subst hk'; simpa [Function.update_self, hk] using hs k'
      · simpa [Function.update_of_ne hk'] using hs k'
  | cons c cs =>
      have hl : trackList (slot.getStk k) t a (cs.reverse ++ [c]) := by
        simpa [hk, List.reverse_cons] using hs k
      have hlen : cs.reverse.length + 1 ≤ D := by
        have := hD k; simp [hk] at this; simp; omega
      have hR := peekPopProg_runs_snoc slot.isAnchor (slot.getStk k) true (slot.setStk k none)
        (slot.isAnchor_setStk k none) tt i t a cs.reverse c ha hl
      let t' := Function.update t (a + (cs.reverse.length : ℤ))
        (slot.setStk k none (t (a + (cs.reverse.length : ℤ))))
      refine ⟨t', by simpa [popStk, t'] using hR.mono (by omega), ?_, ?_, ?_, ?_⟩
      · intro x
        dsimp only [t']
        by_cases hx : x = a + (cs.reverse.length : ℤ)
        · subst hx; rw [Function.update_self, slot.isAnchor_setStk, ha]
        · rw [Function.update_of_ne hx, ha]
      · intro k'
        by_cases hk' : k' = k
        · subst hk'
          simpa [t', Function.update_self, hk] using
            trackList_dropLast hl (slot.getStk_setStk_same k' none _)
        · rw [Function.update_of_ne hk']
          intro x
          dsimp only [t']
          by_cases hx : x = a + (cs.reverse.length : ℤ)
          · subst hx
            rw [Function.update_self, slot.getStk_setStk_ne k k' _ _ hk', hs k']
          · rw [Function.update_of_ne hx, hs k']
      · intro x
        dsimp only [t']
        by_cases hx : x = a + (cs.reverse.length : ℤ)
        · subst hx; rw [Function.update_self, slot.getDirty_setStk, hd]
        · rw [Function.update_of_ne hx, hd]
      · intro x
        dsimp only [t']
        by_cases hx : x = a + (cs.reverse.length : ℤ)
        · subst hx; rw [Function.update_self]; exact .setStk k none (.refl _)
        · rw [Function.update_of_ne hx]; exact .refl _

lemma cleanDirty_runs (tt : List Bool) (i : ℕ) (t : ℤ → α) (a : ℤ)
    (toks : M.K → List (Tok M)) (D : ℕ)
    (ha : anchorAt slot.isAnchor t a)
    (hs : slot.stksAt t a toks)
    (hd : dirtyOn slot.getDirty t a D)
    (hD : ∀ k, (toks k).length ≤ D) :
    ∃ t',
      slot.cleanDirty.Runs tt i t a () i t' a (2 * D + 1) ∧
      anchorAt slot.isAnchor t' a ∧
      slot.stksEmpty t' ∧
      dirtyOn slot.getDirty t' a 0 ∧
      (∀ x, slot.Rel (t x) (t' x)) := by
  have hR := sweepAndReturn_runs slot.isAnchor slot.getDirty slot.clearAll slot.isAnchor_clearAll
    tt i t a D ha
    (fun m hm => by rw [hd]; simp; omega)
    (by rw [hd]; simp)
  let t' := fun x => if a ≤ x ∧ x < a + (D : ℤ) then slot.clearAll (t x) else t x
  refine ⟨t', hR, ?_, ?_, ?_, ?_⟩
  · intro x; dsimp only [t']
    by_cases hx : a ≤ x ∧ x < a + (D : ℤ)
    · rw [if_pos hx, slot.isAnchor_clearAll, ha]
    · rw [if_neg hx, ha]
  · intro k x
    dsimp only [t']
    split_ifs with hx
    · exact slot.getStk_clearAll k _
    · rw [hs k x]
      split_ifs with hax
      · have hlen := hD k
        exact List.getElem?_eq_none (by simp; omega)
      · rfl
  · intro x
    dsimp only [t']
    by_cases hx : a ≤ x ∧ x < a + (D : ℤ)
    · rw [if_pos hx, slot.getDirty_clearAll]; simp
    · rw [if_neg hx, hd x]; simp [hx]
  · intro x
    dsimp only [t']
    split_ifs
    · exact .clearAll (.refl _)
    · exact .refl _

/-- Compile a single `TM2.Stmt` into a `TapeProg` using `slot`. -/
def simStmt (inpA : M.Γ M.k₀ ≃ Bool) (lab : M.Λ) :
    ℕ → TM2.Stmt M.Γ M.Λ M.σ → M.σ → TapeProg α (Option M.Λ × M.σ)
  | base, .push k _ q, v =>
      let tok := Tok.push lab (Fin.ofNat (pushBound M) base) v k
      (slot.pushStk k tok).seq fun _ => simStmt inpA lab (base + 1) q v
  | base, .peek k g q, v =>
      (slot.peekStk k).seq fun ot =>
        let sym := ot.bind (decode inpA k)
        simStmt inpA lab base q (g v sym)
  | base, .pop k g q, v =>
      (slot.popStk k).seq fun ot =>
        let sym := ot.bind (decode inpA k)
        simStmt inpA lab base q (g v sym)
  | base, .load a q, v =>
      simStmt inpA lab base q (a v)
  | base, .branch c q₁ q₂, v =>
      if c v then simStmt inpA lab base q₁ v
      else simStmt inpA lab (base + pushCount q₁) q₂ v
  | _, .goto f, v =>
      TapeProg.ret (some (f v), v)
  | _, .halt, v =>
      TapeProg.ret (none, v)

/-- Full 1-tape simulator for a `FinTM2` machine `M`. -/
def simTM2 (inpA : M.Γ M.k₀ ≃ Bool) : TapeProg α M.σ :=
  TapeProg.loop (S₀ := M.Λ × M.σ)
    (fun p =>
      (simStmt slot inpA p.1 0 (M.m p.1) p.2).mapOut fun
        | (some lab', v') => Sum.inl (lab', v')
        | (none, v') => Sum.inr v')
    (M.main, M.initialState)

lemma simStmt_runs (inpA : M.Γ M.k₀ ≃ Bool) (lab : M.Λ) (base : ℕ)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (tt : List Bool) (i : ℕ) (t : ℤ → α) (a : ℤ)
    (toks : M.K → List (Tok M)) (real : ∀ k : M.K, List (M.Γ k)) (D : ℕ)
    (ha : anchorAt slot.isAnchor t a)
    (hs : slot.stksAt t a toks)
    (hd : dirtyOn slot.getDirty t a D)
    (hD : ∀ k, (toks k).length ≤ D)
    (hfun : ∀ j, j < pushCount q → funAt (M.m lab) (base + j) = funAt q j)
    (hbase : base + pushCount q ≤ pushBound M)
    (hrep : ∀ k, decodeList inpA k (toks k) = some (real k)) :
    let c := TM2.stepAux q v real
    ∃ (t' : ℤ → α) (toks' : M.K → List (Tok M)) (D' : ℕ),
      (simStmt slot inpA lab base q v).Runs tt i t a (c.l, c.var) i t' a
        (stmtOps q * (2 * (D + pushAlong q) + 3)) ∧
      anchorAt slot.isAnchor t' a ∧
      slot.stksAt t' a toks' ∧
      dirtyOn slot.getDirty t' a D' ∧
      D' ≤ D + pushAlong q ∧
      (∀ k, (toks' k).length ≤ D') ∧
      (∀ k, decodeList inpA k (toks' k) = some (c.stk k)) ∧
      (∀ x, slot.Rel (t x) (t' x)) := by
  induction q generalizing base v t toks real D with
  | halt =>
      refine ⟨t, toks, D, ?_, ha, hs, hd, by simp [pushAlong], hD, hrep, fun _ => .refl _⟩
      exact (TapeProg.ret_runs (none, v) tt i t a).mono (by simp [stmtOps])
  | goto f =>
      refine ⟨t, toks, D, ?_, ha, hs, hd, by simp [pushAlong], hD, hrep, fun _ => .refl _⟩
      exact (TapeProg.ret_runs (some (f v), v) tt i t a).mono (by simp [stmtOps])
  | load f q ih =>
      simpa [simStmt, TM2.stepAux, stmtOps, pushAlong] using
        ih base (f v) t toks real D ha hs hd hD
          (fun j hj => by simpa [funAt, pushCount] using hfun j hj)
          (by simpa [pushCount] using hbase) hrep
  | peek kpeek g q ih =>
      have hsym : (toks kpeek).head?.bind (decode inpA kpeek) = (real kpeek).head? := by
        cases htok : toks kpeek with
        | nil =>
            have hr := hrep kpeek
            simp [htok, decodeList] at hr
            simp [hr]
        | cons c cs =>
            rcases decodeList_cons_inv inpA (by simpa [htok] using hrep kpeek) with
              ⟨s, tl, hc, _, hr⟩
            simp [hc, hr]
      have hpeek := slot.peekStk_runs kpeek tt i t a toks D ha hs hD
      rcases ih base (g v (real kpeek).head?) t toks real D ha hs hd hD
        (fun j hj => by simpa [funAt, pushCount] using hfun j hj)
        (by simpa [pushCount] using hbase) hrep with
        ⟨t', toks', D', hqR, ha', hs', hd', hD'le, hD'stk, hrep', hrel'⟩
      refine ⟨t', toks', D', ?_, ha', hs', hd', hD'le, hD'stk, hrep', hrel'⟩
      have hseq := TapeProg.seq_runs
        (P₂ := fun ot => simStmt slot inpA lab base q (g v (ot.bind (decode inpA kpeek))))
        hpeek (by simpa [hsym] using hqR)
      simpa [simStmt, TM2.stepAux] using hseq.mono (by simp only [stmtOps, pushAlong]; nlinarith)
  | pop kpop g q ih =>
      have hsym : (toks kpop).head?.bind (decode inpA kpop) = (real kpop).head? := by
        cases htok : toks kpop with
        | nil =>
            have hr := hrep kpop
            simp [htok, decodeList] at hr
            simp [hr]
        | cons c cs =>
            rcases decodeList_cons_inv inpA (by simpa [htok] using hrep kpop) with
              ⟨s, tl, hc, _, hr⟩
            simp [hc, hr]
      rcases slot.popStk_runs kpop tt i t a toks D ha hs hd hD with
        ⟨t₁, hpop, ha₁, hs₁, hd₁, hrel₁⟩
      set toks₁ := Function.update toks kpop (toks kpop).tail
      set real₁ := Function.update real kpop (real kpop).tail
      have hD₁ : ∀ k, (toks₁ k).length ≤ D := by
        intro k
        by_cases hk : k = kpop
        · subst hk; simp only [toks₁, Function.update_self]
          have hDk := hD k
          cases htk : toks k with
          | nil => simp
          | cons _ tl => simp [htk] at hDk ⊢; omega
        · simp [toks₁, Function.update_of_ne hk, hD k]
      have hrep₁ : ∀ k, decodeList inpA k (toks₁ k) = some (real₁ k) := by
        intro k
        by_cases hk : k = kpop
        · subst hk
          simp only [toks₁, real₁, Function.update_self]
          cases htok : toks k with
          | nil =>
              have hr := hrep k
              simp [htok, decodeList] at hr
              simp [hr, decodeList]
          | cons c cs =>
              rcases decodeList_cons_inv inpA (by simpa [htok] using hrep k) with
                ⟨_, tl, _, ht, hr⟩
              simpa [htok, hr] using ht
        · simp [toks₁, real₁, Function.update_of_ne hk, hrep k]
      rcases ih base (g v (real kpop).head?) t₁ toks₁ real₁ D ha₁ hs₁ hd₁ hD₁
        (fun j hj => by simpa [funAt, pushCount] using hfun j hj)
        (by simpa [pushCount] using hbase) hrep₁ with
        ⟨t', toks', D', hqR, ha', hs', hd', hD'le, hD'stk, hrep', hrel₂⟩
      refine ⟨t', toks', D', ?_, ha', hs', hd', hD'le, hD'stk, hrep',
        fun x => (hrel₁ x).trans (hrel₂ x)⟩
      have hseq := TapeProg.seq_runs
        (P₂ := fun ot => simStmt slot inpA lab base q (g v (ot.bind (decode inpA kpop))))
        hpop (by simpa [hsym] using hqR)
      simpa [simStmt, TM2.stepAux] using hseq.mono (by simp only [stmtOps, pushAlong]; nlinarith)
  | push kpush f q ih =>
      have hzero : 0 < pushCount (TM2.Stmt.push kpush f q) := by simp [pushCount]
      have hAt : funAt (M.m lab) base = some ⟨kpush, f⟩ := by
        simpa [funAt] using hfun 0 hzero
      have hlt : base < pushBound M := by
        have hcount := funAt_lt (M.m lab) base ⟨kpush, f⟩ hAt
        have hle := pushCount_le_maxPush M lab
        simp only [pushBound]; omega
      have hidx : (Fin.ofNat (pushBound M) base).val = base := ofNat_val M hlt
      have hdec : decode inpA kpush (Tok.push lab (Fin.ofNat (pushBound M) base) v kpush) =
          some (f v) := by
        refine decode_push inpA ?_ ?_
        · rw [hidx]; exact funAt_lt _ _ _ hAt
        · rw [hidx]; exact hAt
      set tok := Tok.push lab (Fin.ofNat (pushBound M) base) v kpush
      rcases slot.pushStk_runs kpush tok tt i t a toks D ha hs hd hD with
        ⟨t₁, hpush, ha₁, hs₁, hd₁, hrel₁⟩
      set toks₁ := Function.update toks kpush (tok :: toks kpush)
      set real₁ := Function.update real kpush (f v :: real kpush)
      set D₁ := max D ((toks kpush).length + 1)
      have hD₁le : D₁ ≤ D + 1 := by
        have := hD kpush; simp only [D₁]; omega
      have hD₁stk : ∀ k, (toks₁ k).length ≤ D₁ := by
        intro k
        by_cases hk : k = kpush
        · subst hk; simp only [toks₁, Function.update_self, List.length_cons, D₁]; omega
        · simp only [toks₁, Function.update_of_ne hk, D₁]; have := hD k; omega
      have hrep₁ : ∀ k, decodeList inpA k (toks₁ k) = some (real₁ k) := by
        intro k
        by_cases hk : k = kpush
        · subst hk; simp only [toks₁, real₁, Function.update_self]
          exact decodeList_cons_some inpA hdec (hrep k)
        · simp [toks₁, real₁, Function.update_of_ne hk, hrep k]
      have hfun' : ∀ j, j < pushCount q → funAt (M.m lab) (base + 1 + j) = funAt q j := by
        intro j hj
        have hj' : j + 1 < pushCount (TM2.Stmt.push kpush f q) := by
          simp [pushCount] at hj ⊢; omega
        simpa [funAt, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hfun (j + 1) hj'
      have hbase' : base + 1 + pushCount q ≤ pushBound M := by
        simp only [pushCount] at hbase; omega
      rcases ih (base + 1) v t₁ toks₁ real₁ D₁ ha₁ hs₁ hd₁ hD₁stk hfun' hbase' hrep₁ with
        ⟨t', toks', D', hqR, ha', hs', hd', hD'le, hD'stk, hrep', hrel₂⟩
      refine ⟨t', toks', D', ?_, ha', hs', hd', by simp [pushAlong]; omega, hD'stk, hrep',
        fun x => (hrel₁ x).trans (hrel₂ x)⟩
      have hseq := TapeProg.seq_runs (P₂ := fun _ => simStmt slot inpA lab (base + 1) q v) hpush hqR
      exact hseq.mono (by simp only [stmtOps, pushAlong]; nlinarith)
  | branch c q₁ q₂ ih₁ ih₂ =>
      cases hc : c v with
      | true =>
          have hfun' : ∀ j, j < pushCount q₁ → funAt (M.m lab) (base + j) = funAt q₁ j := by
            intro j hj
            have hj' : j < pushCount (TM2.Stmt.branch c q₁ q₂) := by simp [pushCount]; omega
            simpa [funAt, hj] using hfun j hj'
          have hbase' : base + pushCount q₁ ≤ pushBound M := by simp [pushCount] at hbase; omega
          rcases ih₁ base v t toks real D ha hs hd hD hfun' hbase' hrep with
            ⟨t', toks', D', hqR, ha', hs', hd', hD'le, hD'stk, hrep', hrel'⟩
          refine ⟨t', toks', D', ?_, ha', hs', hd', ?_, hD'stk, ?_, hrel'⟩
          · simpa [simStmt, hc, TM2.stepAux] using hqR.mono (by
              simp only [stmtOps, pushAlong]
              have h1 : stmtOps q₁ ≤ max (stmtOps q₁) (stmtOps q₂) := Nat.le_max_left _ _
              have h2 : pushAlong q₁ ≤ max (pushAlong q₁) (pushAlong q₂) := Nat.le_max_left _ _
              nlinarith)
          · simp only [pushAlong]; omega
          · intro k; simpa [TM2.stepAux, hc] using hrep' k
      | false =>
          have hfun' : ∀ j, j < pushCount q₂ →
              funAt (M.m lab) (base + pushCount q₁ + j) = funAt q₂ j := by
            intro j hj
            have hj' : pushCount q₁ + j < pushCount (TM2.Stmt.branch c q₁ q₂) := by
              simp [pushCount]; omega
            have hnot : ¬ pushCount q₁ + j < pushCount q₁ := by omega
            simpa [funAt, hnot, Nat.add_sub_cancel_left, Nat.add_assoc] using hfun (pushCount q₁ + j) hj'
          have hbase' : base + pushCount q₁ + pushCount q₂ ≤ pushBound M := by
            simp [pushCount] at hbase; omega
          rcases ih₂ (base + pushCount q₁) v t toks real D ha hs hd hD hfun' hbase' hrep with
            ⟨t', toks', D', hqR, ha', hs', hd', hD'le, hD'stk, hrep', hrel'⟩
          refine ⟨t', toks', D', ?_, ha', hs', hd', ?_, hD'stk, ?_, hrel'⟩
          · simpa [simStmt, hc, TM2.stepAux] using hqR.mono (by
              simp only [stmtOps, pushAlong]
              have h1 : stmtOps q₂ ≤ max (stmtOps q₁) (stmtOps q₂) := Nat.le_max_right _ _
              have h2 : pushAlong q₂ ≤ max (pushAlong q₁) (pushAlong q₂) := Nat.le_max_right _ _
              nlinarith)
          · simp only [pushAlong]; omega
          · intro k; simpa [TM2.stepAux, hc] using hrep' k

private lemma bind_step_none (k : ℕ) :
    (flip bind M.step)^[k] (none : Option M.Cfg) = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih

private lemma simTM2_loop_runs (inpA : M.Γ M.k₀ ≃ Bool)
    (tt : List Bool) (i : ℕ) (a : ℤ) (cEnd : M.Cfg) (hcEnd : cEnd.l = none) :
    ∀ steps (lab : M.Λ) (v : M.σ) (t : ℤ → α) (toks : M.K → List (Tok M))
      (real : ∀ k : M.K, List (M.Γ k)) (D : ℕ),
      (flip bind M.step)^[steps] (some (⟨some lab, v, real⟩ : M.Cfg)) = some cEnd →
      anchorAt slot.isAnchor t a →
      slot.stksAt t a toks →
      dirtyOn slot.getDirty t a D →
      (∀ k, (toks k).length ≤ D) →
      (∀ k, decodeList inpA k (toks k) = some (real k)) →
      ∃ (t' : ℤ → α) (toks' : M.K → List (Tok M)) (D' : ℕ),
        (TapeProg.loop (S₀ := M.Λ × M.σ)
          (fun p =>
            (simStmt slot inpA p.1 0 (M.m p.1) p.2).mapOut fun
              | (some lab', v') => Sum.inl (lab', v')
              | (none, v') => Sum.inr v')
          (lab, v)).Runs tt i t a cEnd.var i t' a
          (steps * (stmtOpsMax M * (2 * (D + steps * pushAlongMax M) + 3) + 1)) ∧
        anchorAt slot.isAnchor t' a ∧
        slot.stksAt t' a toks' ∧
        dirtyOn slot.getDirty t' a D' ∧
        D' ≤ D + steps * pushAlongMax M ∧
        (∀ k, (toks' k).length ≤ D') ∧
        (∀ k, decodeList inpA k (toks' k) = some (cEnd.stk k)) ∧
        (∀ x, slot.Rel (t x) (t' x))
  | 0, lab, v, _, _, _, _, hsteps, _, _, _, _, _ => by
      simp only [Function.iterate_zero, id_eq] at hsteps
      injection hsteps with h
      have hl := congrArg TM2.Cfg.l h
      rw [hcEnd] at hl
      cases hl
  | steps + 1, lab, v, t, toks, real, D, hsteps, ha, hs, hd, hD, hrep => by
      rw [Function.iterate_succ_apply] at hsteps
      set c₁ : M.Cfg := TM2.stepAux (M.m lab) v real
      have hstep0 : (flip bind M.step) (some (⟨some lab, v, real⟩ : M.Cfg)) = some c₁ := rfl
      rw [hstep0] at hsteps
      have hbase : 0 + pushCount (M.m lab) ≤ pushBound M := by
        have := pushCount_le_maxPush M lab; simp [pushBound]; omega
      rcases slot.simStmt_runs inpA lab 0 (M.m lab) v tt i t a toks real D
        ha hs hd hD (fun j _ => by simp) hbase hrep with
        ⟨t₁, toks₁, D₁, hstmtR, ha₁, hs₁, hd₁, hD₁le, hD₁stk, hrep₁, hrel₁⟩
      have hpa : pushAlong (M.m lab) ≤ pushAlongMax M := pushAlong_le_max M lab
      have hops : stmtOps (M.m lab) ≤ stmtOpsMax M := stmtOps_le_max M lab
      cases hl₁ : c₁.l with
      | none =>
          have hsteps0 : steps = 0 := by
            cases steps with
            | zero => rfl
            | succ k =>
                rw [Function.iterate_succ_apply] at hsteps
                have hnone : (flip bind M.step) (some c₁) = none := by
                  rcases c₁ with ⟨cl, cv, cs⟩
                  simp only at hl₁
                  subst hl₁; rfl
                rw [hnone, bind_step_none] at hsteps
                cases hsteps
          subst hsteps0
          simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hsteps
          have hc₁var : c₁.var = cEnd.var := congrArg TM2.Cfg.var hsteps
          have hc₁stk : c₁.stk = cEnd.stk := congrArg TM2.Cfg.stk hsteps
          refine ⟨t₁, toks₁, D₁, ?_, ha₁, hs₁, hd₁, by omega, hD₁stk,
            fun k => by simpa [c₁, hc₁stk] using hrep₁ k, hrel₁⟩
          have hbody := TapeProg.mapOut_runs
            (fun p : Option M.Λ × M.σ => match p with
              | (some lab', v') => Sum.inl (lab', v')
              | (none, v') => Sum.inr v')
            (by simpa [c₁, hl₁, hc₁var] using hstmtR)
          dsimp only at hbody
          refine (TapeProg.loop_exit hbody).mono ?_
          nlinarith
      | some lab₁ =>
          have hc₁eq : c₁ = ⟨some lab₁, c₁.var, c₁.stk⟩ := by
            rcases c₁ with ⟨cl, cv, cs⟩; simp only at hl₁; subst hl₁; rfl
          rw [hc₁eq] at hsteps
          rcases simTM2_loop_runs inpA tt i a cEnd hcEnd steps lab₁ c₁.var t₁ toks₁ c₁.stk D₁
            hsteps ha₁ hs₁ hd₁ hD₁stk hrep₁ with
            ⟨t₂, toks₂, D₂, hrestR, ha₂, hs₂, hd₂, hD₂le, hD₂stk, hrep₂, hrel₂⟩
          have hbody := TapeProg.mapOut_runs
            (fun p : Option M.Λ × M.σ => match p with
              | (some lab', v') => Sum.inl (lab', v')
              | (none, v') => Sum.inr v')
            (by simpa [c₁, hl₁] using hstmtR)
          dsimp only at hbody
          have hcomb := TapeProg.loop_cont (s := (lab, v)) (s' := (lab₁, c₁.var)) hbody hrestR
          refine ⟨t₂, toks₂, D₂, hcomb.mono ?_, ha₂, hs₂, hd₂, ?_, hD₂stk, hrep₂,
            fun x => (hrel₁ x).trans (hrel₂ x)⟩
          · have hD₁bound : D₁ ≤ D + pushAlongMax M := by omega
            have hbound1 : stmtOps (M.m lab) * (2 * (D + pushAlong (M.m lab)) + 3) + 1 ≤
                stmtOpsMax M * (2 * (D + (steps + 1) * pushAlongMax M) + 3) + 1 := by
              have hle1 : D + pushAlong (M.m lab) ≤ D + (steps + 1) * pushAlongMax M := by nlinarith
              nlinarith
            have hbound2 : steps * (stmtOpsMax M * (2 * (D₁ + steps * pushAlongMax M) + 3) + 1) ≤
                steps * (stmtOpsMax M * (2 * (D + (steps + 1) * pushAlongMax M) + 3) + 1) := by
              have hle2 : D₁ + steps * pushAlongMax M ≤ D + (steps + 1) * pushAlongMax M := by
                nlinarith
              gcongr
            nlinarith
          · nlinarith

lemma simTM2_runs {α₀ β₀ : Type} {ea : α₀ → List Bool} {eb : β₀ → List Bool} {f : α₀ → β₀}
    (comp : TM2ComputableInPolyTime ea eb f) (slot : TM2Slot α comp.tm)
    (x₀ : α₀) (tt : List Bool) (i : ℕ) (t : ℤ → α) (a : ℤ)
    (ha : anchorAt slot.isAnchor t a)
    (hs : slot.stksAt t a (fun k => if k = comp.tm.k₀ then (ea x₀).map Tok.input else []))
    (hd : dirtyOn slot.getDirty t a (ea x₀).length) :
    let L := (ea x₀).length
    let T := comp.time.eval L
    ∃ (t' : ℤ → α) (toks' : comp.tm.K → List (Tok comp.tm)) (D' : ℕ),
      (slot.simTM2 comp.inputAlphabet).Runs tt i t a comp.tm.initialState i t' a
        (T * (stmtOpsMax comp.tm * (2 * (L + T * pushAlongMax comp.tm) + 3) + 1)) ∧
      anchorAt slot.isAnchor t' a ∧
      slot.stksAt t' a toks' ∧
      dirtyOn slot.getDirty t' a D' ∧
      D' ≤ L + T * pushAlongMax comp.tm ∧
      (∀ k, (toks' k).length ≤ D') ∧
      (toks' comp.tm.k₁).map (decodeOut comp.inputAlphabet comp.outputAlphabet) = eb (f x₀) ∧
      (∀ x, slot.Rel (t x) (t' x)) := by
  intro L T
  have hout := comp.outputsFun x₀
  rcases hout with ⟨⟨steps, hevals⟩, hsteps_le⟩
  set toks₀ : comp.tm.K → List (Tok comp.tm) :=
    fun k => if k = comp.tm.k₀ then (ea x₀).map Tok.input else []
  set real₀ : ∀ k : comp.tm.K, List (comp.tm.Γ k) :=
    (initList comp.tm ((ea x₀).map comp.inputAlphabet.invFun)).stk
  set cEnd : comp.tm.Cfg :=
    haltList comp.tm ((eb (f x₀)).map comp.outputAlphabet.invFun)
  have hrep₀ : ∀ k, decodeList comp.inputAlphabet k (toks₀ k) = some (real₀ k) := by
    intro k
    by_cases hk : k = comp.tm.k₀
    · subst hk
      simpa [toks₀, real₀, initList] using decodeList_input comp.inputAlphabet (ea x₀)
    · simp [toks₀, real₀, initList, hk, decodeList]
  have hD₀ : ∀ k, (toks₀ k).length ≤ L := by
    intro k; dsimp only [toks₀]; split_ifs <;> simp [L]
  rcases simTM2_loop_runs slot comp.inputAlphabet tt i a cEnd rfl steps
    comp.tm.main comp.tm.initialState t toks₀ real₀ L hevals ha hs hd hD₀ hrep₀ with
    ⟨t', toks', D', hR, ha', hs', hd', hD'le, hD'stk, hrep', hrel'⟩
  have hout_dec : decodeList comp.inputAlphabet comp.tm.k₁ (toks' comp.tm.k₁) =
      some ((eb (f x₀)).map comp.outputAlphabet.invFun) := by
    simpa [cEnd, haltList] using hrep' comp.tm.k₁
  have hmap := map_decodeOut_of_decodeList comp.inputAlphabet comp.outputAlphabet
    (toks' comp.tm.k₁) (eb (f x₀)) hout_dec
  have hsteps_le' : steps ≤ T := hsteps_le
  refine ⟨t', toks', D', hR.mono ?_, ha', hs', hd', ?_, hD'stk, hmap, hrel'⟩
  · have h1 : L + steps * pushAlongMax comp.tm ≤ L + T * pushAlongMax comp.tm := by gcongr
    have h2 : stmtOpsMax comp.tm * (2 * (L + steps * pushAlongMax comp.tm) + 3) + 1 ≤
        stmtOpsMax comp.tm * (2 * (L + T * pushAlongMax comp.tm) + 3) + 1 := by gcongr
    exact Nat.mul_le_mul hsteps_le' h2
  · exact hD'le.trans (by gcongr)

end TM2Slot

/- ### Track-to-input loader using a 1-bit cursor -/

section LoadTrack

variable {α : Type} {M : FinTM2}

inductive CurStepS
  | findCur
  | checkNext (b : Bool)
  | done (res : Bool ⊕ Bool)

def CurStepS.equiv : CurStepS ≃ Unit ⊕ Bool ⊕ (Bool ⊕ Bool) where
  toFun
    | .findCur => .inl ()
    | .checkNext b => .inr (.inl b)
    | .done r => .inr (.inr r)
  invFun
    | .inl () => .findCur
    | .inr (.inl b) => .checkNext b
    | .inr (.inr r) => .done r
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with ⟨⟩ | b | r <;> rfl

local instance instFintypeCurStepS : Fintype CurStepS :=
  Fintype.ofEquiv (Unit ⊕ Bool ⊕ (Bool ⊕ Bool)) CurStepS.equiv.symm

def readCursorStep (getCursor : α → Bool) (setCursor : Bool → α → α) (getSrc : α → Option Bool) :
    TapeProg α (Bool ⊕ Bool) where
  S := CurStepS
  finS := inferInstance
  start := .findCur
  step
    | .findCur, _, sym =>
        if getCursor sym then
          Sum.inr (.checkNext ((getSrc sym).getD false), false, setCursor false sym, Dir.R)
        else
          Sum.inr (.findCur, false, sym, Dir.R)
    | .checkNext b, _, sym =>
        if (getSrc sym).isSome then
          Sum.inr (.done (Sum.inl b), false, setCursor true sym, Dir.S)
        else
          Sum.inr (.done (Sum.inr b), false, sym, Dir.S)
    | .done r, _, _ => Sum.inl r

private lemma readCursorStep_find (getCursor : α → Bool) (setCursor : Bool → α → α)
    (getSrc : α → Option Bool) (tt : List Bool) (i : ℕ) (t : ℤ → α) (a : ℤ) (idx : ℕ)
    (hcur : cursorAt getCursor t (a + (idx : ℤ))) :
    ∀ k j, j + k = idx →
      ((readCursorStep getCursor setCursor getSrc).stepCfg tt)^[k]
        (Sum.inr (CurStepS.findCur, i, t, a + (j : ℤ))) =
        Sum.inr (CurStepS.findCur, i, t, a + (idx : ℤ))
  | 0, j, hjk => by
      have hj : j = idx := by omega
      subst hj; rfl
  | k + 1, j, hjk => by
      rw [Function.iterate_succ_apply]
      have hne : getCursor (t (a + (j : ℤ))) = false := by
        rw [hcur]; simp; omega
      have hpos : a + (j : ℤ) + 1 = a + ((j + 1 : ℕ) : ℤ) := by omega
      have hstep : (readCursorStep getCursor setCursor getSrc).stepCfg tt
          (Sum.inr (CurStepS.findCur, i, t, a + (j : ℤ))) =
          Sum.inr (CurStepS.findCur, i, t, a + ((j + 1 : ℕ) : ℤ)) := by
        simp [TapeProg.stepCfg, readCursorStep, hne, Dir.delta, hpos]
      rw [hstep]
      exact readCursorStep_find getCursor setCursor getSrc tt i t a idx hcur k (j + 1) (by omega)

def readCursorAndReturn (isAnchor getCursor : α → Bool) (setCursor : Bool → α → α)
    (getSrc : α → Option Bool) : TapeProg α (Bool ⊕ Bool) :=
  (readCursorStep getCursor setCursor getSrc).seq fun r =>
    (walkLeftToAnchor isAnchor).mapOut fun _ => r

/-- Copy a `trackList` left-to-right onto `slot.k₀` (pushing `x`, and if `delim` also `true`). -/
def loadTrackProg (slot : TM2Slot α M) (getCursor : α → Bool) (setCursor : Bool → α → α)
    (getSrc : α → Option Bool) (delim : Bool) : TapeProg α Unit :=
  (TapeProg.inspect (fun _ sym => (getSrc sym).isSome)).seq fun
    | false => TapeProg.ret ()
    | true =>
        (TapeProg.act (fun _ sym => ((), false, setCursor true sym, Dir.S))).seq fun _ =>
          TapeProg.loop (S₀ := Unit)
            (fun _ =>
              (readCursorAndReturn slot.isAnchor getCursor setCursor getSrc).seq fun
                | Sum.inl b =>
                    (slot.pushStk M.k₀ (Tok.input b)).seq fun _ =>
                      if delim then
                        (slot.pushStk M.k₀ (Tok.input true)).mapOut fun _ => Sum.inl ()
                      else
                        TapeProg.ret (Sum.inl ())
                | Sum.inr b =>
                    (slot.pushStk M.k₀ (Tok.input b)).seq fun _ =>
                      if delim then
                        (slot.pushStk M.k₀ (Tok.input true)).mapOut fun _ => Sum.inr ()
                      else
                        TapeProg.ret (Sum.inr ()))
            ()

def expandBits (delim : Bool) (l : List Bool) : List Bool :=
  if delim then l.flatMap fun b => [b, true] else l

lemma expandBits_length_le (delim : Bool) (l : List Bool) :
    (expandBits delim l).length ≤ 2 * l.length := by
  cases delim with
  | false => simp [expandBits]; omega
  | true =>
      induction l with
      | nil => simp [expandBits]
      | cons b bs ih => simp [expandBits] at ih ⊢; omega

/-- Pointwise relation tracking cells modified only by `slot` or `setCursor`. -/
inductive LoadRel (slot : TM2Slot α M) (setCursor : Bool → α → α) : α → α → Prop
  | refl (s : α) : LoadRel slot setCursor s s
  | slotStep {s₁ s₂ : α} : slot.Rel s₁ s₂ → LoadRel slot setCursor s₁ s₂
  | setCur (b : Bool) {s₁ s₂ : α} : LoadRel slot setCursor s₁ s₂ →
      LoadRel slot setCursor s₁ (setCursor b s₂)
  | trans {s₁ s₂ s₃ : α} : LoadRel slot setCursor s₁ s₂ → LoadRel slot setCursor s₂ s₃ →
      LoadRel slot setCursor s₁ s₃

lemma LoadRel.preserves {slot : TM2Slot α M} {setCursor : Bool → α → α} {γ : Type} (proj : α → γ)
    (h1 : ∀ k v s, proj (slot.setStk k v s) = proj s)
    (h2 : ∀ d s, proj (slot.setDirty d s) = proj s)
    (h3 : ∀ s, proj (slot.clearAll s) = proj s)
    (h4 : ∀ b s, proj (setCursor b s) = proj s)
    {s₁ s₂ : α} (hr : LoadRel slot setCursor s₁ s₂) : proj s₂ = proj s₁ := by
  induction hr with
  | refl => rfl
  | slotStep hs => exact hs.preserves proj h1 h2 h3
  | setCur b _ ih => rw [h4, ih]
  | trans _ _ ih₁ ih₂ => rw [ih₂, ih₁]

lemma loadTrackProg_runs (slot : TM2Slot α M) (getCursor : α → Bool) (setCursor : Bool → α → α)
    (getSrc : α → Option Bool) (delim : Bool)
    (hAncC : ∀ b s, slot.isAnchor (setCursor b s) = slot.isAnchor s)
    (hDirC : ∀ b s, slot.getDirty (setCursor b s) = slot.getDirty s)
    (hStkC : ∀ k b s, slot.getStk k (setCursor b s) = slot.getStk k s)
    (hSrcC : ∀ b s, getSrc (setCursor b s) = getSrc s)
    (hCurC : ∀ b s, getCursor (setCursor b s) = b)
    (hCurS : ∀ k v s, getCursor (slot.setStk k v s) = getCursor s)
    (hCurD : ∀ d s, getCursor (slot.setDirty d s) = getCursor s)
    (hCurCl : ∀ s, getCursor (slot.clearAll s) = getCursor s)
    (hSrcS : ∀ k v s, getSrc (slot.setStk k v s) = getSrc s)
    (hSrcD : ∀ d s, getSrc (slot.setDirty d s) = getSrc s)
    (hSrcCl : ∀ s, getSrc (slot.clearAll s) = getSrc s)
    (tt : List Bool) (i : ℕ) (t : ℤ → α) (a : ℤ) (src : List Bool) (pref : List Bool)
    (ha : anchorAt slot.isAnchor t a)
    (hsrc : trackList getSrc t a src)
    (hcur : cursorOff getCursor t)
    (hs : slot.stksAt t a (fun k => if k = M.k₀ then pref.reverse.map Tok.input else []))
    (hd : dirtyOn slot.getDirty t a pref.length) :
    ∃ t',
      (loadTrackProg slot getCursor setCursor getSrc delim).Runs tt i t a () i t' a
        (src.length * (6 * (pref.length + 2 * src.length) + 15) + 4) ∧
      anchorAt slot.isAnchor t' a ∧
      trackList getSrc t' a src ∧
      cursorOff getCursor t' ∧
      slot.stksAt t' a
        (fun k => if k = M.k₀ then (pref ++ expandBits delim src).reverse.map Tok.input else []) ∧
      dirtyOn slot.getDirty t' a (pref.length + (expandBits delim src).length) ∧
      (∀ x, LoadRel slot setCursor (t x) (t' x)) := by
  let loopBody : Unit → TapeProg α (Unit ⊕ Unit) := fun _ =>
    (readCursorAndReturn slot.isAnchor getCursor setCursor getSrc).seq fun
      | Sum.inl b =>
          (slot.pushStk M.k₀ (Tok.input b)).seq fun _ =>
            if delim then
              (slot.pushStk M.k₀ (Tok.input true)).mapOut fun _ => Sum.inl ()
            else
              TapeProg.ret (Sum.inl ())
      | Sum.inr b =>
          (slot.pushStk M.k₀ (Tok.input b)).seq fun _ =>
            if delim then
              (slot.pushStk M.k₀ (Tok.input true)).mapOut fun _ => Sum.inr ()
            else
              TapeProg.ret (Sum.inr ())
  let outerCont : Bool → TapeProg α Unit := fun
    | false => TapeProg.ret ()
    | true =>
        (TapeProg.act (fun _ sym => ((), false, setCursor true sym, Dir.S))).seq fun _ =>
          TapeProg.loop loopBody ()
  cases src with
  | nil =>
      have h0 : (getSrc (t a)).isSome = false := by
        have := trackList_get_add hsrc 0
        simp only [Nat.cast_zero, add_zero, List.getElem?_nil] at this
        simp [this]
      have h1 : (TapeProg.inspect (fun _ sym => (getSrc sym).isSome)).Runs tt i t a false i t a 0 := by
        simpa [h0] using TapeProg.inspect_runs (fun (_ : Option Bool) (sym : α) => (getSrc sym).isSome) tt i t a
      have h2 : (outerCont false).Runs tt i t a () i t a 0 := TapeProg.ret_runs () tt i t a
      refine ⟨t, (TapeProg.seq_runs (P₂ := outerCont) h1 h2).mono (by omega), ha, hsrc, hcur, ?_, ?_, fun _ => .refl _⟩
      · simpa [expandBits] using hs
      · simpa [expandBits] using hd
  | cons b₀ rest =>
      set srcL := b₀ :: rest
      have h0 : (getSrc (t a)).isSome = true := by
        have := trackList_get_add hsrc 0
        simp only [Nat.cast_zero, add_zero, srcL, List.getElem?_cons_zero] at this
        simp [this]
      have h1 : (TapeProg.inspect (fun _ sym => (getSrc sym).isSome)).Runs tt i t a true i t a 0 := by
        simpa [h0] using TapeProg.inspect_runs (fun (_ : Option Bool) (sym : α) => (getSrc sym).isSome) tt i t a
      let t₀ := Function.update t a (setCursor true (t a))
      have h2 : (TapeProg.act (fun _ sym => ((), false, setCursor true sym, Dir.S))).Runs
          tt i t a () i t₀ a 1 := by
        simpa [t₀, Dir.delta] using
          TapeProg.act_runs (fun (_ : Option Bool) (sym : α) => ((), false, setCursor true sym, Dir.S)) tt i t a
      have ha₀ : anchorAt slot.isAnchor t₀ a := by
        intro x; dsimp only [t₀]; by_cases hx : x = a
        · subst hx; rw [Function.update_self, hAncC, ha]
        · rw [Function.update_of_ne hx, ha]
      have hsrc₀ : trackList getSrc t₀ a srcL := by
        intro x; dsimp only [t₀]; by_cases hx : x = a
        · subst hx; rw [Function.update_self, hSrcC, hsrc]
        · rw [Function.update_of_ne hx, hsrc]
      have hcur₀ : cursorAt getCursor t₀ (a + (0 : ℕ)) := by
        intro x; dsimp only [t₀]; by_cases hx : x = a
        · subst hx; rw [Function.update_self, hCurC]; simp
        · rw [Function.update_of_ne hx, hcur x]; simp [hx]
      have hs₀ : slot.stksAt t₀ a (fun k => if k = M.k₀ then pref.reverse.map Tok.input else []) := by
        intro k x; dsimp only [t₀]; by_cases hx : x = a
        · subst hx; rw [Function.update_self, hStkC, hs k]
        · rw [Function.update_of_ne hx, hs k]
      have hd₀ : dirtyOn slot.getDirty t₀ a pref.length := by
        intro x; dsimp only [t₀]; by_cases hx : x = a
        · subst hx; rw [Function.update_self, hDirC, hd]
        · rw [Function.update_of_ne hx, hd]
      have hrel₀ : ∀ x, LoadRel slot setCursor (t x) (t₀ x) := by
        intro x; dsimp only [t₀]; by_cases hx : x = a
        · subst hx; rw [Function.update_self]; exact .setCur true (.refl _)
        · rw [Function.update_of_ne hx]; exact .refl _
      let afterRead : Bool ⊕ Bool → TapeProg α (Unit ⊕ Unit) := fun
        | Sum.inl b =>
            (slot.pushStk M.k₀ (Tok.input b)).seq fun _ =>
              if delim then
                (slot.pushStk M.k₀ (Tok.input true)).mapOut fun _ => Sum.inl ()
              else
                TapeProg.ret (Sum.inl ())
        | Sum.inr b =>
            (slot.pushStk M.k₀ (Tok.input b)).seq fun _ =>
              if delim then
                (slot.pushStk M.k₀ (Tok.input true)).mapOut fun _ => Sum.inr ()
              else
                TapeProg.ret (Sum.inr ())
      have hloop : ∀ k idx (t_c : ℤ → α) (acc : List Bool),
          idx + k + 1 = srcL.length →
          acc = pref ++ expandBits delim (srcL.take idx) →
          anchorAt slot.isAnchor t_c a →
          trackList getSrc t_c a srcL →
          cursorAt getCursor t_c (a + (idx : ℤ)) →
          slot.stksAt t_c a (fun k => if k = M.k₀ then acc.reverse.map Tok.input else []) →
          dirtyOn slot.getDirty t_c a acc.length →
          ∃ t',
            (TapeProg.loop loopBody ()).Runs tt i t_c a () i t' a
              ((k + 1) * (6 * (pref.length + 2 * srcL.length) + 15)) ∧
            anchorAt slot.isAnchor t' a ∧
            trackList getSrc t' a srcL ∧
            cursorOff getCursor t' ∧
            slot.stksAt t' a
              (fun k => if k = M.k₀ then (pref ++ expandBits delim srcL).reverse.map Tok.input else []) ∧
            dirtyOn slot.getDirty t' a (pref.length + (expandBits delim srcL).length) ∧
            (∀ x, LoadRel slot setCursor (t_c x) (t' x)) := by
        intro k
        induction k with
        | zero =>
            intro idx t_c acc hidx hacc ha_c hsrc_c hcur_c hs_c hd_c
            have hidx_lt : idx < srcL.length := by omega
            have hbit : getSrc (t_c (a + (idx : ℤ))) = some srcL[idx] := by
              rw [trackList_get_add hsrc_c idx, List.getElem?_eq_getElem hidx_lt]
            have hnext_none : getSrc (t_c (a + ((idx + 1 : ℕ) : ℤ))) = none := by
              rw [trackList_get_add hsrc_c (idx + 1)]
              exact List.getElem?_eq_none (by omega)
            let t₁ := Function.update t_c (a + (idx : ℤ)) (setCursor false (t_c (a + (idx : ℤ))))
            have hread : (readCursorStep getCursor setCursor getSrc).Runs tt i t_c a
                (Sum.inr srcL[idx]) i t₁ (a + ((idx + 1 : ℕ) : ℤ)) (idx + 2) := by
              have hf := readCursorStep_find getCursor setCursor getSrc tt i t_c a idx hcur_c idx 0 (by omega)
              simp only [Nat.cast_zero, add_zero] at hf
              have hcur_at : getCursor (t_c (a + (idx : ℤ))) = true := by rw [hcur_c]; simp
              have hpos : a + (idx : ℤ) + Dir.R.delta = a + ((idx + 1 : ℕ) : ℤ) := by
                simp [Dir.delta]; omega
              have hs1 : (readCursorStep getCursor setCursor getSrc).stepCfg tt
                  (Sum.inr (CurStepS.findCur, i, t_c, a + (idx : ℤ))) =
                  Sum.inr (CurStepS.checkNext srcL[idx], i, t₁, a + ((idx + 1 : ℕ) : ℤ)) := by
                simp [TapeProg.stepCfg, readCursorStep, hcur_at, hbit, t₁, hpos]
              have hne : a + ((idx + 1 : ℕ) : ℤ) ≠ a + (idx : ℤ) := by omega
              have hnext₁ : (getSrc (t₁ (a + ((idx + 1 : ℕ) : ℤ)))).isSome = false := by
                dsimp only [t₁]
                rw [Function.update_of_ne hne, hnext_none]
                rfl
              have hs2 : (readCursorStep getCursor setCursor getSrc).stepCfg tt
                  (Sum.inr (CurStepS.checkNext srcL[idx], i, t₁, a + ((idx + 1 : ℕ) : ℤ))) =
                  Sum.inr (CurStepS.done (Sum.inr srcL[idx]), i, t₁, a + ((idx + 1 : ℕ) : ℤ)) := by
                simp only [TapeProg.stepCfg, readCursorStep, hnext₁, Bool.false_eq_true, ↓reduceIte,
                  Function.update_eq_self, Dir.delta, add_zero]
              refine ⟨idx + 2, le_rfl, CurStepS.done (Sum.inr srcL[idx]), ?_, rfl⟩
              have hsplit : ((readCursorStep getCursor setCursor getSrc).stepCfg tt)^[idx + 2]
                  (Sum.inr ((readCursorStep getCursor setCursor getSrc).start, i, t_c, a)) =
                  (readCursorStep getCursor setCursor getSrc).stepCfg tt
                    ((readCursorStep getCursor setCursor getSrc).stepCfg tt
                      (((readCursorStep getCursor setCursor getSrc).stepCfg tt)^[idx]
                        (Sum.inr (CurStepS.findCur, i, t_c, a)))) := by
                rw [show idx + 2 = 1 + (1 + idx) by omega, Function.iterate_add_apply,
                  Function.iterate_add_apply, Function.iterate_one]; rfl
              exact hsplit.trans <|
                (congrArg (fun x => (readCursorStep getCursor setCursor getSrc).stepCfg tt
                  ((readCursorStep getCursor setCursor getSrc).stepCfg tt x)) hf).trans <|
                (congrArg ((readCursorStep getCursor setCursor getSrc).stepCfg tt) hs1).trans hs2
            have ha₁ : anchorAt slot.isAnchor t₁ a := by
              intro x; dsimp only [t₁]; by_cases hx : x = a + (idx : ℤ)
              · subst hx; rw [Function.update_self, hAncC, ha_c]
              · rw [Function.update_of_ne hx, ha_c]
            have hsrc₁ : trackList getSrc t₁ a srcL := by
              intro x; dsimp only [t₁]; by_cases hx : x = a + (idx : ℤ)
              · subst hx; rw [Function.update_self, hSrcC, hsrc_c]
              · rw [Function.update_of_ne hx, hsrc_c]
            have hcur₁ : cursorOff getCursor t₁ := by
              intro x; dsimp only [t₁]; by_cases hx : x = a + (idx : ℤ)
              · subst hx; rw [Function.update_self, hCurC]
              · rw [Function.update_of_ne hx, hcur_c x]; simp [hx]
            have hs₁ : slot.stksAt t₁ a (fun k => if k = M.k₀ then acc.reverse.map Tok.input else []) := by
              intro k' x; dsimp only [t₁]; by_cases hx : x = a + (idx : ℤ)
              · subst hx; rw [Function.update_self, hStkC, hs_c k']
              · rw [Function.update_of_ne hx, hs_c k']
            have hd₁ : dirtyOn slot.getDirty t₁ a acc.length := by
              intro x; dsimp only [t₁]; by_cases hx : x = a + (idx : ℤ)
              · subst hx; rw [Function.update_self, hDirC, hd_c]
              · rw [Function.update_of_ne hx, hd_c]
            have hrel₁ : ∀ x, LoadRel slot setCursor (t_c x) (t₁ x) := by
              intro x; dsimp only [t₁]; by_cases hx : x = a + (idx : ℤ)
              · subst hx; rw [Function.update_self]; exact .setCur false (.refl _)
              · rw [Function.update_of_ne hx]; exact .refl _
            have hret := TapeProg.seq_runs
              (P₂ := fun r => (walkLeftToAnchor slot.isAnchor).mapOut fun _ => r)
              hread (TapeProg.mapOut_runs (fun _ => Sum.inr srcL[idx])
                (walkLeftToAnchor_runs slot.isAnchor tt i t₁ a ha₁ (idx + 1)))
            have hD₁ : ∀ k', (if k' = M.k₀ then acc.reverse.map Tok.input else ([] : List (Tok M))).length ≤ acc.length := by
              intro k'; split_ifs <;> simp
            rcases slot.pushStk_runs M.k₀ (Tok.input srcL[idx]) tt i t₁ a _ acc.length
                ha₁ hs₁ hd₁ hD₁ with ⟨t₂, hpush1, ha₂, hs₂, hd₂, hrel₂⟩
            have htake_full : srcL.take idx ++ [srcL[idx]] = srcL := by
              have h1 : srcL.take (idx + 1) = srcL.take idx ++ [srcL[idx]] :=
                List.take_succ_eq_append_getElem hidx_lt
              rw [← h1, List.take_of_length_le (by omega)]
            have hacc_le : acc.length ≤ pref.length + 2 * srcL.length := by
              rw [hacc, List.length_append]
              have := expandBits_length_le delim (srcL.take idx)
              have htl : (srcL.take idx).length ≤ srcL.length := by simp
              omega
            cases delim with
            | false =>
                have hacc' : acc ++ [srcL[idx]] = pref ++ expandBits false srcL := by
                  rw [hacc, expandBits, expandBits, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true,
                    List.append_assoc, htake_full]
                have hs₂' : slot.stksAt t₂ a
                    (fun k' => if k' = M.k₀ then (pref ++ expandBits false srcL).reverse.map Tok.input else []) := by
                  intro k'
                  by_cases hk : k' = M.k₀
                  · subst hk
                    have h := hs₂ M.k₀
                    simp only [Function.update_self, ↓reduceIte] at h
                    simpa [← hacc', List.reverse_append] using h
                  · simpa [Function.update_of_ne hk, hk] using hs₂ k'
                have hd₂' : dirtyOn slot.getDirty t₂ a (pref.length + (expandBits false srcL).length) := by
                  have hlen : acc.length + 1 = pref.length + (expandBits false srcL).length := by
                    rw [← List.length_append, ← hacc', List.length_append]; simp
                  have hmax : max acc.length ((if M.k₀ = M.k₀ then acc.reverse.map Tok.input else ([] : List (Tok M))).length + 1) =
                      acc.length + 1 := by simp
                  rw [hmax, hlen] at hd₂; exact hd₂
                have htail : (afterRead (Sum.inr srcL[idx])).Runs tt i t₁ a (Sum.inr ()) i t₂ a
                    (2 * acc.length + 2 + 1 + 0) :=
                  TapeProg.seq_runs (P₂ := fun _ => TapeProg.ret (Sum.inr () : Unit ⊕ Unit))
                    hpush1 (TapeProg.ret_runs (Sum.inr () : Unit ⊕ Unit) tt i t₂ a)
                have hbody : (loopBody ()).Runs tt i t_c a (Sum.inr ()) i t₂ a
                    ((idx + 2 + 1 + (idx + 1)) + 1 + (2 * acc.length + 2 + 1 + 0)) :=
                  TapeProg.seq_runs (P₂ := afterRead) hret htail
                refine ⟨t₂, (TapeProg.loop_exit hbody).mono (by omega), ha₂, ?_, ?_, hs₂', hd₂',
                  fun x => .trans (hrel₁ x) (.slotStep (hrel₂ x))⟩
                · intro x; rw [(hrel₂ x).preserves getSrc hSrcS hSrcD hSrcCl, hsrc₁]
                · intro x; rw [(hrel₂ x).preserves getCursor hCurS hCurD hCurCl, hcur₁]
            | true =>
                have hmax1 : max acc.length ((if M.k₀ = M.k₀ then acc.reverse.map Tok.input else ([] : List (Tok M))).length + 1) =
                    acc.length + 1 := by simp
                rw [hmax1] at hd₂
                have hD₂ : ∀ k', (Function.update (fun k => if k = M.k₀ then acc.reverse.map Tok.input else []) M.k₀
                    (Tok.input srcL[idx] :: (if M.k₀ = M.k₀ then acc.reverse.map Tok.input else [] : List (Tok M))) k').length ≤
                    acc.length + 1 := by
                  intro k'; by_cases hk : k' = M.k₀
                  · subst hk; simp
                  · rw [Function.update_of_ne hk, if_neg hk]; simp
                rcases slot.pushStk_runs M.k₀ (Tok.input true) tt i t₂ a _ (acc.length + 1)
                    ha₂ hs₂ hd₂ hD₂ with ⟨t₃, hpush2, ha₃, hs₃, hd₃, hrel₃⟩
                have hacc' : acc ++ [srcL[idx], true] = pref ++ expandBits true srcL := by
                  rw [hacc, expandBits, expandBits, if_pos rfl, if_pos rfl, List.append_assoc]
                  congr 1
                  conv_rhs => rw [← htake_full]
                  rw [List.flatMap_append]
                  simp
                have hs₃' : slot.stksAt t₃ a
                    (fun k' => if k' = M.k₀ then (pref ++ expandBits true srcL).reverse.map Tok.input else []) := by
                  intro k'
                  by_cases hk : k' = M.k₀
                  · subst hk
                    have h := hs₃ M.k₀
                    simp only [Function.update_self, ↓reduceIte] at h
                    simpa [← hacc', List.reverse_append] using h
                  · simpa [Function.update_of_ne hk, hk] using hs₃ k'
                have hd₃' : dirtyOn slot.getDirty t₃ a (pref.length + (expandBits true srcL).length) := by
                  have hlen : acc.length + 2 = pref.length + (expandBits true srcL).length := by
                    rw [← List.length_append, ← hacc', List.length_append]; simp
                  have hmax2 : max (acc.length + 1)
                      ((Function.update (fun k => if k = M.k₀ then acc.reverse.map Tok.input else []) M.k₀
                        (Tok.input srcL[idx] :: (if M.k₀ = M.k₀ then acc.reverse.map Tok.input else [] : List (Tok M))) M.k₀).length + 1) =
                      acc.length + 2 := by simp
                  rw [hmax2, hlen] at hd₃; exact hd₃
                have htail : (afterRead (Sum.inr srcL[idx])).Runs tt i t₁ a (Sum.inr ()) i t₃ a
                    (2 * acc.length + 2 + 1 + (2 * (acc.length + 1) + 2)) :=
                  TapeProg.seq_runs
                    (P₂ := fun _ => (slot.pushStk M.k₀ (Tok.input true)).mapOut fun _ => (Sum.inr () : Unit ⊕ Unit))
                    hpush1 (TapeProg.mapOut_runs (fun _ => (Sum.inr () : Unit ⊕ Unit)) hpush2)
                have hbody : (loopBody ()).Runs tt i t_c a (Sum.inr ()) i t₃ a
                    ((idx + 2 + 1 + (idx + 1)) + 1 + (2 * acc.length + 2 + 1 + (2 * (acc.length + 1) + 2))) :=
                  TapeProg.seq_runs (P₂ := afterRead) hret htail
                refine ⟨t₃, (TapeProg.loop_exit hbody).mono (by omega), ha₃, ?_, ?_, hs₃', hd₃',
                  fun x => .trans (hrel₁ x) (.slotStep ((hrel₂ x).trans (hrel₃ x)))⟩
                · intro x; rw [((hrel₂ x).trans (hrel₃ x)).preserves getSrc hSrcS hSrcD hSrcCl, hsrc₁]
                · intro x; rw [((hrel₂ x).trans (hrel₃ x)).preserves getCursor hCurS hCurD hCurCl, hcur₁]
        | succ k ih =>
            intro idx t_c acc hidx hacc ha_c hsrc_c hcur_c hs_c hd_c
            have hidx_lt : idx < srcL.length := by omega
            have hidx1_lt : idx + 1 < srcL.length := by omega
            have hbit : getSrc (t_c (a + (idx : ℤ))) = some srcL[idx] := by
              rw [trackList_get_add hsrc_c idx, List.getElem?_eq_getElem hidx_lt]
            have hnext_some : getSrc (t_c (a + ((idx + 1 : ℕ) : ℤ))) = some srcL[idx + 1] := by
              rw [trackList_get_add hsrc_c (idx + 1), List.getElem?_eq_getElem hidx1_lt]
            let t₁a := Function.update t_c (a + (idx : ℤ)) (setCursor false (t_c (a + (idx : ℤ))))
            let t₁ := Function.update t₁a (a + ((idx + 1 : ℕ) : ℤ)) (setCursor true (t₁a (a + ((idx + 1 : ℕ) : ℤ))))
            have hne_idx : a + ((idx + 1 : ℕ) : ℤ) ≠ a + (idx : ℤ) := by omega
            have hread : (readCursorStep getCursor setCursor getSrc).Runs tt i t_c a
                (Sum.inl srcL[idx]) i t₁ (a + ((idx + 1 : ℕ) : ℤ)) (idx + 2) := by
              have hf := readCursorStep_find getCursor setCursor getSrc tt i t_c a idx hcur_c idx 0 (by omega)
              simp only [Nat.cast_zero, add_zero] at hf
              have hcur_at : getCursor (t_c (a + (idx : ℤ))) = true := by rw [hcur_c]; simp
              have hpos : a + (idx : ℤ) + Dir.R.delta = a + ((idx + 1 : ℕ) : ℤ) := by
                simp [Dir.delta]; omega
              have hs1 : (readCursorStep getCursor setCursor getSrc).stepCfg tt
                  (Sum.inr (CurStepS.findCur, i, t_c, a + (idx : ℤ))) =
                  Sum.inr (CurStepS.checkNext srcL[idx], i, t₁a, a + ((idx + 1 : ℕ) : ℤ)) := by
                simp [TapeProg.stepCfg, readCursorStep, hcur_at, hbit, t₁a, hpos]
              have hnext₁ : (getSrc (t₁a (a + ((idx + 1 : ℕ) : ℤ)))).isSome = true := by
                dsimp only [t₁a]
                rw [Function.update_of_ne hne_idx, hnext_some]
                rfl
              have hs2 : (readCursorStep getCursor setCursor getSrc).stepCfg tt
                  (Sum.inr (CurStepS.checkNext srcL[idx], i, t₁a, a + ((idx + 1 : ℕ) : ℤ))) =
                  Sum.inr (CurStepS.done (Sum.inl srcL[idx]), i, t₁, a + ((idx + 1 : ℕ) : ℤ)) := by
                simp only [TapeProg.stepCfg, readCursorStep, hnext₁, ↓reduceIte, Bool.false_eq_true,
                  Dir.delta, add_zero, t₁]
              refine ⟨idx + 2, le_rfl, CurStepS.done (Sum.inl srcL[idx]), ?_, rfl⟩
              have hsplit : ((readCursorStep getCursor setCursor getSrc).stepCfg tt)^[idx + 2]
                  (Sum.inr ((readCursorStep getCursor setCursor getSrc).start, i, t_c, a)) =
                  (readCursorStep getCursor setCursor getSrc).stepCfg tt
                    ((readCursorStep getCursor setCursor getSrc).stepCfg tt
                      (((readCursorStep getCursor setCursor getSrc).stepCfg tt)^[idx]
                        (Sum.inr (CurStepS.findCur, i, t_c, a)))) := by
                rw [show idx + 2 = 1 + (1 + idx) by omega, Function.iterate_add_apply,
                  Function.iterate_add_apply, Function.iterate_one]; rfl
              exact hsplit.trans <|
                (congrArg (fun x => (readCursorStep getCursor setCursor getSrc).stepCfg tt
                  ((readCursorStep getCursor setCursor getSrc).stepCfg tt x)) hf).trans <|
                (congrArg ((readCursorStep getCursor setCursor getSrc).stepCfg tt) hs1).trans hs2
            have ha₁ : anchorAt slot.isAnchor t₁ a := by
              intro x; dsimp only [t₁, t₁a]
              by_cases hx1 : x = a + ((idx + 1 : ℕ) : ℤ)
              · subst hx1; rw [Function.update_self, hAncC, Function.update_of_ne hne_idx, ha_c]
              · rw [Function.update_of_ne hx1]
                by_cases hx : x = a + (idx : ℤ)
                · subst hx; rw [Function.update_self, hAncC, ha_c]
                · rw [Function.update_of_ne hx, ha_c]
            have hsrc₁ : trackList getSrc t₁ a srcL := by
              intro x; dsimp only [t₁, t₁a]
              by_cases hx1 : x = a + ((idx + 1 : ℕ) : ℤ)
              · subst hx1; rw [Function.update_self, hSrcC, Function.update_of_ne hne_idx, hsrc_c]
              · rw [Function.update_of_ne hx1]
                by_cases hx : x = a + (idx : ℤ)
                · subst hx; rw [Function.update_self, hSrcC, hsrc_c]
                · rw [Function.update_of_ne hx, hsrc_c]
            have hcur₁ : cursorAt getCursor t₁ (a + ((idx + 1 : ℕ) : ℤ)) := by
              intro x; dsimp only [t₁, t₁a]
              by_cases hx1 : x = a + ((idx + 1 : ℕ) : ℤ)
              · subst hx1; rw [Function.update_self, hCurC]; simp
              · rw [Function.update_of_ne hx1]
                by_cases hx : x = a + (idx : ℤ)
                · subst hx; rw [Function.update_self, hCurC]; simp
                · rw [Function.update_of_ne hx, hcur_c x]; simp [hx]; omega
            have hs₁ : slot.stksAt t₁ a (fun k' => if k' = M.k₀ then acc.reverse.map Tok.input else []) := by
              intro k' x; dsimp only [t₁, t₁a]
              by_cases hx1 : x = a + ((idx + 1 : ℕ) : ℤ)
              · subst hx1; rw [Function.update_self, hStkC, Function.update_of_ne hne_idx, hs_c k']
              · rw [Function.update_of_ne hx1]
                by_cases hx : x = a + (idx : ℤ)
                · subst hx; rw [Function.update_self, hStkC, hs_c k']
                · rw [Function.update_of_ne hx, hs_c k']
            have hd₁ : dirtyOn slot.getDirty t₁ a acc.length := by
              intro x; dsimp only [t₁, t₁a]
              by_cases hx1 : x = a + ((idx + 1 : ℕ) : ℤ)
              · subst hx1; rw [Function.update_self, hDirC, Function.update_of_ne hne_idx, hd_c]
              · rw [Function.update_of_ne hx1]
                by_cases hx : x = a + (idx : ℤ)
                · subst hx; rw [Function.update_self, hDirC, hd_c]
                · rw [Function.update_of_ne hx, hd_c]
            have hrel₁ : ∀ x, LoadRel slot setCursor (t_c x) (t₁ x) := by
              intro x; dsimp only [t₁, t₁a]
              by_cases hx1 : x = a + ((idx + 1 : ℕ) : ℤ)
              · subst hx1; rw [Function.update_self, Function.update_of_ne hne_idx]
                exact .setCur true (.refl _)
              · rw [Function.update_of_ne hx1]
                by_cases hx : x = a + (idx : ℤ)
                · subst hx; rw [Function.update_self]; exact .setCur false (.refl _)
                · rw [Function.update_of_ne hx]; exact .refl _
            have hret := TapeProg.seq_runs
              (P₂ := fun r => (walkLeftToAnchor slot.isAnchor).mapOut fun _ => r)
              hread (TapeProg.mapOut_runs (fun _ => Sum.inl srcL[idx])
                (walkLeftToAnchor_runs slot.isAnchor tt i t₁ a ha₁ (idx + 1)))
            have hD₁ : ∀ k', (if k' = M.k₀ then acc.reverse.map Tok.input else ([] : List (Tok M))).length ≤ acc.length := by
              intro k'; split_ifs <;> simp
            rcases slot.pushStk_runs M.k₀ (Tok.input srcL[idx]) tt i t₁ a _ acc.length
                ha₁ hs₁ hd₁ hD₁ with ⟨t₂, hpush1, ha₂, hs₂, hd₂, hrel₂⟩
            have hacc_le : acc.length ≤ pref.length + 2 * srcL.length := by
              rw [hacc, List.length_append]
              have := expandBits_length_le delim (srcL.take idx)
              have htl : (srcL.take idx).length ≤ srcL.length := by simp
              omega
            have htake_succ : srcL.take (idx + 1) = srcL.take idx ++ [srcL[idx]] :=
              List.take_succ_eq_append_getElem hidx_lt
            cases delim with
            | false =>
                set acc' := acc ++ [srcL[idx]]
                have hacc' : acc' = pref ++ expandBits false (srcL.take (idx + 1)) := by
                  rw [show acc' = acc ++ [srcL[idx]] from rfl, hacc, expandBits, expandBits,
                    if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, htake_succ, List.append_assoc]
                have hs₂' : slot.stksAt t₂ a (fun k' => if k' = M.k₀ then acc'.reverse.map Tok.input else []) := by
                  intro k'; by_cases hk : k' = M.k₀
                  · subst hk; have h := hs₂ M.k₀; simp only [Function.update_self, ↓reduceIte] at h
                    simpa [acc', List.reverse_append] using h
                  · simpa [Function.update_of_ne hk, hk] using hs₂ k'
                have hd₂' : dirtyOn slot.getDirty t₂ a acc'.length := by
                  have hmax : max acc.length ((if M.k₀ = M.k₀ then acc.reverse.map Tok.input else ([] : List (Tok M))).length + 1) =
                      acc'.length := by simp [acc']
                  rw [hmax] at hd₂; exact hd₂
                have hsrc₂ : trackList getSrc t₂ a srcL := fun x => by
                  rw [(hrel₂ x).preserves getSrc hSrcS hSrcD hSrcCl, hsrc₁]
                have hcur₂ : cursorAt getCursor t₂ (a + ((idx + 1 : ℕ) : ℤ)) := fun x => by
                  rw [(hrel₂ x).preserves getCursor hCurS hCurD hCurCl, hcur₁]
                rcases ih (idx + 1) t₂ acc' (by omega) hacc' ha₂ hsrc₂ hcur₂ hs₂' hd₂' with
                  ⟨t_end, hrestR, ha_e, hsrc_e, hcur_e, hs_e, hd_e, hrel_e⟩
                have htail : (afterRead (Sum.inl srcL[idx])).Runs tt i t₁ a (Sum.inl ()) i t₂ a
                    (2 * acc.length + 2 + 1 + 0) :=
                  TapeProg.seq_runs (P₂ := fun _ => TapeProg.ret (Sum.inl () : Unit ⊕ Unit))
                    hpush1 (TapeProg.ret_runs (Sum.inl () : Unit ⊕ Unit) tt i t₂ a)
                have hbody : (loopBody ()).Runs tt i t_c a (Sum.inl ()) i t₂ a
                    ((idx + 2 + 1 + (idx + 1)) + 1 + (2 * acc.length + 2 + 1 + 0)) :=
                  TapeProg.seq_runs (P₂ := afterRead) hret htail
                refine ⟨t_end, (TapeProg.loop_cont hbody hrestR).mono ?_, ha_e, hsrc_e, hcur_e, hs_e, hd_e,
                  fun x => .trans (hrel₁ x) (.trans (.slotStep (hrel₂ x)) (hrel_e x))⟩
                nlinarith
            | true =>
                have hmax1 : max acc.length ((if M.k₀ = M.k₀ then acc.reverse.map Tok.input else ([] : List (Tok M))).length + 1) =
                    acc.length + 1 := by simp
                rw [hmax1] at hd₂
                have hD₂ : ∀ k', (Function.update (fun k => if k = M.k₀ then acc.reverse.map Tok.input else []) M.k₀
                    (Tok.input srcL[idx] :: (if M.k₀ = M.k₀ then acc.reverse.map Tok.input else [] : List (Tok M))) k').length ≤
                    acc.length + 1 := by
                  intro k'; by_cases hk : k' = M.k₀
                  · subst hk; simp
                  · rw [Function.update_of_ne hk, if_neg hk]; simp
                rcases slot.pushStk_runs M.k₀ (Tok.input true) tt i t₂ a _ (acc.length + 1)
                    ha₂ hs₂ hd₂ hD₂ with ⟨t₃, hpush2, ha₃, hs₃, hd₃, hrel₃⟩
                set acc' := acc ++ [srcL[idx], true]
                have hacc' : acc' = pref ++ expandBits true (srcL.take (idx + 1)) := by
                  rw [show acc' = acc ++ [srcL[idx], true] from rfl, hacc, expandBits, expandBits,
                    if_pos rfl, if_pos rfl, htake_succ, List.flatMap_append, List.append_assoc]
                  simp
                have hs₃' : slot.stksAt t₃ a (fun k' => if k' = M.k₀ then acc'.reverse.map Tok.input else []) := by
                  intro k'; by_cases hk : k' = M.k₀
                  · subst hk; have h := hs₃ M.k₀; simp only [Function.update_self, ↓reduceIte] at h
                    simpa [acc', List.reverse_append] using h
                  · simpa [Function.update_of_ne hk, hk] using hs₃ k'
                have hd₃' : dirtyOn slot.getDirty t₃ a acc'.length := by
                  have hmax2 : max (acc.length + 1)
                      ((Function.update (fun k => if k = M.k₀ then acc.reverse.map Tok.input else []) M.k₀
                        (Tok.input srcL[idx] :: (if M.k₀ = M.k₀ then acc.reverse.map Tok.input else [] : List (Tok M))) M.k₀).length + 1) =
                      acc'.length := by simp [acc']
                  rw [hmax2] at hd₃; exact hd₃
                have hsrc₃ : trackList getSrc t₃ a srcL := fun x => by
                  rw [((hrel₂ x).trans (hrel₃ x)).preserves getSrc hSrcS hSrcD hSrcCl, hsrc₁]
                have hcur₃ : cursorAt getCursor t₃ (a + ((idx + 1 : ℕ) : ℤ)) := fun x => by
                  rw [((hrel₂ x).trans (hrel₃ x)).preserves getCursor hCurS hCurD hCurCl, hcur₁]
                rcases ih (idx + 1) t₃ acc' (by omega) hacc' ha₃ hsrc₃ hcur₃ hs₃' hd₃' with
                  ⟨t_end, hrestR, ha_e, hsrc_e, hcur_e, hs_e, hd_e, hrel_e⟩
                have htail : (afterRead (Sum.inl srcL[idx])).Runs tt i t₁ a (Sum.inl ()) i t₃ a
                    (2 * acc.length + 2 + 1 + (2 * (acc.length + 1) + 2)) :=
                  TapeProg.seq_runs
                    (P₂ := fun _ => (slot.pushStk M.k₀ (Tok.input true)).mapOut fun _ => (Sum.inl () : Unit ⊕ Unit))
                    hpush1 (TapeProg.mapOut_runs (fun _ => (Sum.inl () : Unit ⊕ Unit)) hpush2)
                have hbody : (loopBody ()).Runs tt i t_c a (Sum.inl ()) i t₃ a
                    ((idx + 2 + 1 + (idx + 1)) + 1 + (2 * acc.length + 2 + 1 + (2 * (acc.length + 1) + 2))) :=
                  TapeProg.seq_runs (P₂ := afterRead) hret htail
                refine ⟨t_end, (TapeProg.loop_cont hbody hrestR).mono ?_, ha_e, hsrc_e, hcur_e, hs_e, hd_e,
                  fun x => .trans (hrel₁ x) (.trans (.slotStep ((hrel₂ x).trans (hrel₃ x))) (hrel_e x))⟩
                nlinarith
      rcases hloop rest.length 0 t₀ pref (by simp [srcL]) (by simp [expandBits])
          ha₀ hsrc₀ hcur₀ hs₀ hd₀ with
        ⟨t_end, hloopR, ha_e, hsrc_e, hcur_e, hs_e, hd_e, hrel_e⟩
      have htrue : (outerCont true).Runs tt i t a () i t_end a
          (1 + 1 + (rest.length + 1) * (6 * (pref.length + 2 * srcL.length) + 15)) :=
        TapeProg.seq_runs (P₂ := fun _ => TapeProg.loop loopBody ()) h2 hloopR
      have htot := TapeProg.seq_runs (P₂ := outerCont) h1 htrue
      refine ⟨t_end, htot.mono ?_, ha_e, hsrc_e, hcur_e, hs_e, hd_e,
        fun x => .trans (hrel₀ x) (hrel_e x)⟩
      simp only [srcL, List.length_cons]
      omega

end LoadTrack

/- ## Section 4: Concrete multi-track alphabet and Phases 1–4 -/

section BitEncHelpers

def incBinList : List Bool → List Bool
  | [] => [true]
  | false :: l => true :: l
  | true :: l => false :: incBinList l

lemma incBinList_encodePosNum (p : PosNum) :
    incBinList (Computability.encodePosNum p) = Computability.encodePosNum p.succ := by
  induction p with
  | one => rfl
  | bit0 q _ => rfl
  | bit1 q ih => simp [Computability.encodePosNum, PosNum.succ, incBinList, ih]

lemma incBinList_encodeNat (n : ℕ) :
    incBinList (Computability.encodeNat n) = Computability.encodeNat (n + 1) := by
  have hadd1 : ∀ m : Num, m + 1 = m.succ := fun m => by
    cases m with
    | zero => rfl
    | pos p => cases p <;> rfl
  have hcast : ((n + 1 : ℕ) : Num) = ((n : Num).succ) := by
    rw [Nat.cast_succ, hadd1]
  simp only [Computability.encodeNat, hcast]
  cases hn : (n : Num) with
  | zero => rfl
  | pos p => exact incBinList_encodePosNum p

lemma encodePosNum_length_le (p : PosNum) :
    (Computability.encodePosNum p).length ≤ (p : ℕ) := by
  induction p with
  | one => simp [Computability.encodePosNum]
  | bit0 q ih =>
      have hq : 1 ≤ (q : ℕ) := Nat.succ_le_of_lt (PosNum.cast_pos q)
      simp [Computability.encodePosNum]; omega
  | bit1 q ih =>
      simp [Computability.encodePosNum]; omega

lemma encodeNum_length_le (m : Num) : (Computability.encodeNum m).length ≤ (m : ℕ) := by
  cases m with
  | zero => simp [Computability.encodeNum]
  | pos p => exact encodePosNum_length_le p

lemma encodeNat_length_le (n : ℕ) : (Computability.encodeNat n).length ≤ n := by
  simpa [Computability.encodeNat] using encodeNum_length_le (n : Num)

lemma delimit_reverse (l : List Bool) :
    (delimit l).reverse = false :: (l.reverse.flatMap fun b => [b, true]) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      simp [delimit, ih]

lemma bitEncode_listBool_length (q : List Bool) :
    (bitEncode q).length = 3 * q.length := by
  induction q with
  | nil => rfl
  | cons b bs ih =>
      change (delimit [b] ++ bitEncode bs).length = 3 * (bs.length + 1)
      simp [delimit, ih]; omega

lemma not_pow2_of_odd_gt_one {K c : ℕ} (hgt : 1 < K) (hodd : K % 2 = 1) :
    ¬ ∃ n : ℕ, K * 2 ^ c = 2 ^ n := by
  rintro ⟨n, hn⟩
  by_cases hcn : n ≤ c
  · have h1 : K * 2 ^ (c - n) * 2 ^ n = 1 * 2 ^ n := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hcn, one_mul]; exact hn
    have h2 : K * 2 ^ (c - n) = 1 := Nat.eq_of_mul_eq_mul_right (by positivity) h1
    have hK1 : K ≤ 1 := by
      have hpos : 1 ≤ 2 ^ (c - n) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    omega
  · have h1 : K * 2 ^ c = 2 ^ (n - c) * 2 ^ c := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]; exact hn
    have h2 : K = 2 ^ (n - c) := Nat.eq_of_mul_eq_mul_right (by positivity) h1
    have hge : 1 ≤ n - c := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hge
    rw [h2, hm, pow_succ] at hodd
    omega

end BitEncHelpers

section Machine

variable {M₁ M₂ M₃ : FinTM2}

structure Cell (M₁ M₂ M₃ : FinTM2) where
  ttTrack : Option Bool
  alive : Bool
  nBin : Option Bool
  nTrack : Option Bool
  qTrack : Option Bool
  anchor : Bool
  cursor : Bool
  dirty : Bool
  stkInit : M₁.K → Option (Tok M₁)
  stkStep : M₂.K → Option (Tok M₂)
  stkAcc : M₃.K → Option (Tok M₃)

def blankCell (M₁ M₂ M₃ : FinTM2) : Cell M₁ M₂ M₃ where
  ttTrack := none
  alive := false
  nBin := none
  nTrack := none
  qTrack := none
  anchor := false
  cursor := false
  dirty := false
  stkInit _ := none
  stkStep _ := none
  stkAcc _ := none

def Cell.tupleEquiv (M₁ M₂ M₃ : FinTM2) :
    Cell M₁ M₂ M₃ ≃
      (Option Bool × Bool × Option Bool × Option Bool × Option Bool ×
        Bool × Bool × Bool ×
        (M₁.K → Option (Tok M₁)) × (M₂.K → Option (Tok M₂)) × (M₃.K → Option (Tok M₃))) where
  toFun c := (c.ttTrack, c.alive, c.nBin, c.nTrack, c.qTrack, c.anchor, c.cursor, c.dirty,
    c.stkInit, c.stkStep, c.stkAcc)
  invFun p :=
    { ttTrack := p.1
      alive := p.2.1
      nBin := p.2.2.1
      nTrack := p.2.2.2.1
      qTrack := p.2.2.2.2.1
      anchor := p.2.2.2.2.2.1
      cursor := p.2.2.2.2.2.2.1
      dirty := p.2.2.2.2.2.2.2.1
      stkInit := p.2.2.2.2.2.2.2.2.1
      stkStep := p.2.2.2.2.2.2.2.2.2.1
      stkAcc := p.2.2.2.2.2.2.2.2.2.2 }
  left_inv c := by cases c; rfl
  right_inv p := by rfl

instance instFintypeCell (M₁ M₂ M₃ : FinTM2) : Fintype (Cell M₁ M₂ M₃) :=
  Fintype.ofEquiv _ (Cell.tupleEquiv M₁ M₂ M₃).symm

def slotInit (M₁ M₂ M₃ : FinTM2) : TM2Slot (Cell M₁ M₂ M₃) M₁ where
  isAnchor c := c.anchor
  getDirty c := c.dirty
  setDirty d c := { c with dirty := d }
  getStk k c := c.stkInit k
  setStk k v c := { c with stkInit := Function.update c.stkInit k v }
  clearAll c := { c with dirty := false, stkInit := fun _ => none }
  isAnchor_setStk _ _ _ := rfl
  isAnchor_setDirty _ _ := rfl
  isAnchor_clearAll _ := rfl
  getDirty_setStk _ _ _ := rfl
  getDirty_setDirty _ _ := rfl
  getDirty_clearAll _ := rfl
  getStk_setStk_same k v c := by simp
  getStk_setStk_ne k k' v c hne := by simp [hne]
  getStk_setDirty _ _ _ := rfl
  getStk_clearAll _ _ := rfl

def slotStep (M₁ M₂ M₃ : FinTM2) : TM2Slot (Cell M₁ M₂ M₃) M₂ where
  isAnchor c := c.anchor
  getDirty c := c.dirty
  setDirty d c := { c with dirty := d }
  getStk k c := c.stkStep k
  setStk k v c := { c with stkStep := Function.update c.stkStep k v }
  clearAll c := { c with dirty := false, stkStep := fun _ => none }
  isAnchor_setStk _ _ _ := rfl
  isAnchor_setDirty _ _ := rfl
  isAnchor_clearAll _ := rfl
  getDirty_setStk _ _ _ := rfl
  getDirty_setDirty _ _ := rfl
  getDirty_clearAll _ := rfl
  getStk_setStk_same k v c := by simp
  getStk_setStk_ne k k' v c hne := by simp [hne]
  getStk_setDirty _ _ _ := rfl
  getStk_clearAll _ _ := rfl

def slotAcc (M₁ M₂ M₃ : FinTM2) : TM2Slot (Cell M₁ M₂ M₃) M₃ where
  isAnchor c := c.anchor
  getDirty c := c.dirty
  setDirty d c := { c with dirty := d }
  getStk k c := c.stkAcc k
  setStk k v c := { c with stkAcc := Function.update c.stkAcc k v }
  clearAll c := { c with dirty := false, stkAcc := fun _ => none }
  isAnchor_setStk _ _ _ := rfl
  isAnchor_setDirty _ _ := rfl
  isAnchor_clearAll _ := rfl
  getDirty_setStk _ _ _ := rfl
  getDirty_setDirty _ _ := rfl
  getDirty_clearAll _ := rfl
  getStk_setStk_same k v c := by simp
  getStk_setStk_ne k k' v c hne := by simp [hne]
  getStk_setDirty _ _ _ := rfl
  getStk_clearAll _ _ := rfl

/- ### Phase 1: Copy `tt`, check `N = 2^n`, compute `nBin = encodeNat n` -/

inductive CopyS | first | rest | ret

def CopyS.equiv : CopyS ≃ Fin 3 where
  toFun | .first => 0 | .rest => 1 | .ret => 2
  invFun | ⟨0, _⟩ => .first | ⟨1, _⟩ => .rest | ⟨2, _⟩ => .ret
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with ⟨i, hi⟩; interval_cases i <;> rfl

local instance instFintypeCopyS : Fintype CopyS := Fintype.ofEquiv (Fin 3) CopyS.equiv.symm

def copyTT (M₁ M₂ M₃ : FinTM2) : TapeProg (Cell M₁ M₂ M₃) Bool where
  S := CopyS
  finS := inferInstance
  start := .first
  step
    | .first, none, _ => Sum.inl false
    | .first, some b, sym =>
        Sum.inr (.rest, true, { sym with ttTrack := some b, alive := true, anchor := true }, Dir.R)
    | .rest, some b, sym =>
        Sum.inr (.rest, true, { sym with ttTrack := some b, alive := true }, Dir.R)
    | .rest, none, sym =>
        Sum.inr (.ret, false, sym, Dir.L)
    | .ret, _, sym =>
        if sym.anchor then Sum.inl true else Sum.inr (.ret, false, sym, Dir.L)

private lemma copyTT_rest_iter (M₁ M₂ M₃ : FinTM2) (tt : List Bool) :
    ∀ k j (t : ℤ → Cell M₁ M₂ M₃), j + k = tt.length →
      ((copyTT M₁ M₂ M₃).stepCfg tt)^[k] (Sum.inr (CopyS.rest, j, t, (j : ℤ))) =
        Sum.inr (CopyS.rest, tt.length,
          fun x => if (j : ℤ) ≤ x ∧ x < (tt.length : ℤ) then
            { t x with ttTrack := tt[x.toNat]?, alive := true }
          else t x,
          (tt.length : ℤ))
  | 0, j, t, hjk => by
      have hj : j = tt.length := by omega
      subst hj
      have ht : (fun x => if (tt.length : ℤ) ≤ x ∧ x < (tt.length : ℤ) then
          { t x with ttTrack := tt[x.toNat]?, alive := true } else t x) = t := by
        funext x; split_ifs with h <;> [omega; rfl]
      rw [ht]; rfl
  | k + 1, j, t, hjk => by
      have hjlt : j < tt.length := by omega
      have hget : tt[j]? = some tt[j] := List.getElem?_eq_getElem hjlt
      let t₁ := Function.update t (j : ℤ) { t (j : ℤ) with ttTrack := some tt[j], alive := true }
      have hpos : (j : ℤ) + Dir.R.delta = ((j + 1 : ℕ) : ℤ) := by simp [Dir.delta]
      have hstep : (copyTT M₁ M₂ M₃).stepCfg tt (Sum.inr (CopyS.rest, j, t, (j : ℤ))) =
          Sum.inr (CopyS.rest, j + 1, t₁, ((j + 1 : ℕ) : ℤ)) := by
        simp only [TapeProg.stepCfg, copyTT, hget, ↓reduceIte, hpos, t₁]
      have hrec := copyTT_rest_iter M₁ M₂ M₃ tt k (j + 1) t₁ (by omega)
      have hfun : (fun x => if ((j + 1 : ℕ) : ℤ) ≤ x ∧ x < (tt.length : ℤ) then
            { t₁ x with ttTrack := tt[x.toNat]?, alive := true } else t₁ x) =
          (fun x => if (j : ℤ) ≤ x ∧ x < (tt.length : ℤ) then
            { t x with ttTrack := tt[x.toNat]?, alive := true } else t x) := by
        funext x
        by_cases hx : x = (j : ℤ)
        · subst hx
          have h1 : ¬ (((j + 1 : ℕ) : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) < (tt.length : ℤ)) := by omega
          have h2 : (j : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) < (tt.length : ℤ) := by omega
          rw [if_neg h1, if_pos h2]
          simp [t₁, hget]
        · have hne1 : t₁ x = t x := Function.update_of_ne hx _ _
          have hiff : (((j + 1 : ℕ) : ℤ) ≤ x ∧ x < (tt.length : ℤ)) ↔
              ((j : ℤ) ≤ x ∧ x < (tt.length : ℤ)) := by omega
          rw [hne1]
          by_cases hc : (j : ℤ) ≤ x ∧ x < (tt.length : ℤ)
          · rw [if_pos (hiff.2 hc), if_pos hc]
          · rw [if_neg (fun h => hc (hiff.1 h)), if_neg hc]
      rw [hfun] at hrec
      rw [Function.iterate_succ_apply]
      exact (congrArg (fun x => ((copyTT M₁ M₂ M₃).stepCfg tt)^[k] x) hstep).trans hrec

private lemma copyTT_ret_iter (M₁ M₂ M₃ : FinTM2) (tt : List Bool) (i : ℕ)
    (t : ℤ → Cell M₁ M₂ M₃) (ha : anchorAt (·.anchor) t 0) :
    ∀ d : ℕ, ((copyTT M₁ M₂ M₃).stepCfg tt)^[d] (Sum.inr (CopyS.ret, i, t, (d : ℤ))) =
      Sum.inr (CopyS.ret, i, t, 0)
  | 0 => rfl
  | d + 1 => by
      have hne : (t ((d + 1 : ℕ) : ℤ)).anchor = false := by
        have h := ha ((d + 1 : ℕ) : ℤ); simp at h; exact h
      have hpos : ((d + 1 : ℕ) : ℤ) + Dir.L.delta = (d : ℤ) := by simp [Dir.delta]
      have hstep : (copyTT M₁ M₂ M₃).stepCfg tt (Sum.inr (CopyS.ret, i, t, ((d + 1 : ℕ) : ℤ))) =
          Sum.inr (CopyS.ret, i, t, (d : ℤ)) := by
        simp only [TapeProg.stepCfg, copyTT, hne, Bool.false_eq_true, ↓reduceIte,
          Function.update_eq_self, hpos]
      rw [Function.iterate_succ_apply]
      exact (congrArg (fun x => ((copyTT M₁ M₂ M₃).stepCfg tt)^[d] x) hstep).trans
        (copyTT_ret_iter M₁ M₂ M₃ tt i t ha d)

lemma copyTT_runs_nil (M₁ M₂ M₃ : FinTM2) :
    (copyTT M₁ M₂ M₃).Runs [] 0 (fun _ => blankCell M₁ M₂ M₃) 0 false 0 (fun _ => blankCell M₁ M₂ M₃) 0 0 :=
  ⟨0, le_rfl, CopyS.first, rfl, rfl⟩

lemma copyTT_runs_cons (M₁ M₂ M₃ : FinTM2) (b₀ : Bool) (rest : List Bool) :
    let tt := b₀ :: rest
    let t' : ℤ → Cell M₁ M₂ M₃ := fun x =>
      if 0 ≤ x ∧ x < (tt.length : ℤ) then
        { blankCell M₁ M₂ M₃ with
          ttTrack := tt[x.toNat]?
          alive := true
          anchor := decide (x = 0) }
      else blankCell M₁ M₂ M₃
    (copyTT M₁ M₂ M₃).Runs tt 0 (fun _ => blankCell M₁ M₂ M₃) 0 true tt.length t' 0 (2 * tt.length + 1) := by
  intro tt t'
  let t₀ := fun _ : ℤ => blankCell M₁ M₂ M₃
  let t₁ := Function.update t₀ 0 { blankCell M₁ M₂ M₃ with ttTrack := some b₀, alive := true, anchor := true }
  have hstep0 : (copyTT M₁ M₂ M₃).stepCfg tt (Sum.inr (CopyS.first, 0, t₀, 0)) =
      Sum.inr (CopyS.rest, 1, t₁, ((1 : ℕ) : ℤ)) := by
    simp [TapeProg.stepCfg, copyTT, tt, t₀, t₁, Dir.delta]
  have hrest := copyTT_rest_iter M₁ M₂ M₃ tt rest.length 1 t₁ (by simp [tt]; omega)
  have htEq : (fun x => if ((1 : ℕ) : ℤ) ≤ x ∧ x < (tt.length : ℤ) then
      { t₁ x with ttTrack := tt[x.toNat]?, alive := true } else t₁ x) = t' := by
    funext x
    by_cases hx0 : x = 0
    · subst hx0
      have h1 : ¬ (((1 : ℕ) : ℤ) ≤ 0 ∧ 0 < (tt.length : ℤ)) := by omega
      have h2 : (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < (tt.length : ℤ) := by simp [tt]
      rw [if_neg h1]; dsimp only [t']; rw [if_pos h2]
      simp [t₁, tt]
    · have hne1 : t₁ x = blankCell M₁ M₂ M₃ := Function.update_of_ne hx0 _ _
      have hiff : (((1 : ℕ) : ℤ) ≤ x ∧ x < (tt.length : ℤ)) ↔
          ((0 : ℤ) ≤ x ∧ x < (tt.length : ℤ)) := by omega
      dsimp only [t']
      by_cases hc : (0 : ℤ) ≤ x ∧ x < (tt.length : ℤ)
      · rw [if_pos (hiff.2 hc), if_pos hc, hne1]; simp [hx0, blankCell]
      · rw [if_neg (fun h => hc (hiff.1 h)), if_neg hc, hne1]
  rw [htEq] at hrest
  have hnone : tt[tt.length]? = none := List.getElem?_eq_none le_rfl
  have hposL : (tt.length : ℤ) + Dir.L.delta = (rest.length : ℤ) := by
    simp [Dir.delta, tt]
  have hturn : (copyTT M₁ M₂ M₃).stepCfg tt (Sum.inr (CopyS.rest, tt.length, t', (tt.length : ℤ))) =
      Sum.inr (CopyS.ret, tt.length, t', (rest.length : ℤ)) := by
    simp only [TapeProg.stepCfg, copyTT, hnone, Bool.false_eq_true, ↓reduceIte,
      Function.update_eq_self, hposL]
  have ha' : anchorAt (·.anchor) t' 0 := by
    intro x; dsimp only [t']
    by_cases hx : 0 ≤ x ∧ x < (tt.length : ℤ)
    · rw [if_pos hx]
    · rw [if_neg hx]; simp only [blankCell]; symm; simp; intro h; subst h; simp [tt] at hx
  have hret := copyTT_ret_iter M₁ M₂ M₃ tt tt.length t' ha' rest.length
  refine ⟨rest.length + 1 + rest.length + 1, by simp [tt]; omega, CopyS.ret, ?_, ?_⟩
  · have hsplit : ((copyTT M₁ M₂ M₃).stepCfg tt)^[rest.length + 1 + rest.length + 1]
        (Sum.inr ((copyTT M₁ M₂ M₃).start, 0, t₀, 0)) =
        ((copyTT M₁ M₂ M₃).stepCfg tt)^[rest.length]
          ((copyTT M₁ M₂ M₃).stepCfg tt
            (((copyTT M₁ M₂ M₃).stepCfg tt)^[rest.length]
              ((copyTT M₁ M₂ M₃).stepCfg tt (Sum.inr (CopyS.first, 0, t₀, 0))))) := by
      rw [show rest.length + 1 + rest.length + 1 = rest.length + (1 + (rest.length + 1)) by omega,
        Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
        Function.iterate_succ_apply]; rfl
    exact hsplit.trans <|
      (congrArg (fun x => ((copyTT M₁ M₂ M₃).stepCfg tt)^[rest.length]
        ((copyTT M₁ M₂ M₃).stepCfg tt (((copyTT M₁ M₂ M₃).stepCfg tt)^[rest.length] x))) hstep0).trans <|
      (congrArg (fun x => ((copyTT M₁ M₂ M₃).stepCfg tt)^[rest.length]
        ((copyTT M₁ M₂ M₃).stepCfg tt x)) hrest).trans <|
      (congrArg (fun x => ((copyTT M₁ M₂ M₃).stepCfg tt)^[rest.length] x) hturn).trans hret
  · have ha0 : (t' 0).anchor = true := by simpa using ha' 0
    simp [copyTT, ha0]

/-- Halving pass over `alive` cells inside `[0, N)`. -/
inductive HalveRes | done | reject | cont

def HalveRes.equiv : HalveRes ≃ Fin 3 where
  toFun | .done => 0 | .reject => 1 | .cont => 2
  invFun | ⟨0, _⟩ => .done | ⟨1, _⟩ => .reject | ⟨2, _⟩ => .cont
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with ⟨i, hi⟩; interval_cases i <;> rfl

local instance instFintypeHalveRes : Fintype HalveRes :=
  Fintype.ofEquiv (Fin 3) HalveRes.equiv.symm

inductive HalveS | seen0 | seen1 | even | odd

def HalveS.equiv : HalveS ≃ Fin 4 where
  toFun | .seen0 => 0 | .seen1 => 1 | .even => 2 | .odd => 3
  invFun | ⟨0, _⟩ => .seen0 | ⟨1, _⟩ => .seen1 | ⟨2, _⟩ => .even | ⟨3, _⟩ => .odd
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with ⟨i, hi⟩; interval_cases i <;> rfl

local instance instFintypeHalveS : Fintype HalveS :=
  Fintype.ofEquiv (Fin 4) HalveS.equiv.symm

def halveStateOf (seen : ℕ) : HalveS :=
  if seen = 0 then .seen0
  else if seen = 1 then .seen1
  else if seen % 2 = 0 then .even
  else .odd

def halveScan (M₁ M₂ M₃ : FinTM2) : TapeProg (Cell M₁ M₂ M₃) HalveRes where
  S := HalveS
  finS := inferInstance
  start := .seen0
  step
    | st, _, sym =>
        match sym.ttTrack with
        | none =>
            match st with
            | .seen1 => Sum.inl .done
            | .even => Sum.inl .cont
            | .seen0 | .odd => Sum.inl .reject
        | some _ =>
            if sym.alive then
              match st with
              | .seen0 => Sum.inr (.seen1, false, sym, Dir.R)
              | .seen1 => Sum.inr (.even, false, { sym with alive := false }, Dir.R)
              | .even => Sum.inr (.odd, false, sym, Dir.R)
              | .odd => Sum.inr (.even, false, { sym with alive := false }, Dir.R)
            else
              Sum.inr (st, false, sym, Dir.R)

def halvePass (M₁ M₂ M₃ : FinTM2) : TapeProg (Cell M₁ M₂ M₃) HalveRes :=
  (halveScan M₁ M₂ M₃).seq fun r => (walkLeftToAnchor (·.anchor)).mapOut fun _ => r

def aliveCountFrom (t : ℤ → Cell M₁ M₂ M₃) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (if (t (j : ℤ)).alive then 1 else 0) + aliveCountFrom t (j + 1) k

private lemma aliveCountFrom_congr {t₁ t₂ : ℤ → Cell M₁ M₂ M₃} (j k : ℕ)
    (h : ∀ m, j ≤ m → m < j + k → (t₁ (m : ℤ)).alive = (t₂ (m : ℤ)).alive) :
    aliveCountFrom t₁ j k = aliveCountFrom t₂ j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
      simp only [aliveCountFrom]
      rw [h j le_rfl (by omega), ih (j + 1) (fun m hm1 hm2 => h m (by omega) (by omega))]

private lemma halveScan_aux (M₁ M₂ M₃ : FinTM2) (tt : List Bool) (i : ℕ) :
    ∀ k j (t : ℤ → Cell M₁ M₂ M₃) (seen : ℕ),
      j + k = tt.length →
      trackList (·.ttTrack) t 0 tt →
      ∃ t',
        ((halveScan M₁ M₂ M₃).stepCfg tt)^[k] (Sum.inr (halveStateOf seen, i, t, (j : ℤ))) =
          Sum.inr (halveStateOf (seen + aliveCountFrom t j k), i, t', (tt.length : ℤ)) ∧
        (∀ x, (x < (j : ℤ) ∨ (tt.length : ℤ) ≤ x) → t' x = t x) ∧
        (∀ x, { t' x with alive := (t x).alive } = t x) ∧
        aliveCountFrom t' j k =
          (seen + aliveCountFrom t j k + 1) / 2 - (seen + 1) / 2
  | 0, j, t, seen, hjk, _ => by
      have hj : j = tt.length := by omega
      subst hj
      exact ⟨t, by simp only [Function.iterate_zero, id_eq, aliveCountFrom, Nat.add_zero]; rfl,
        fun _ _ => rfl, fun _ => rfl, by simp [aliveCountFrom]⟩
  | k + 1, j, t, seen, hjk, htt => by
      have hjlt : j < tt.length := by omega
      have hsome : (t (j : ℤ)).ttTrack = some tt[j] := by
        have := trackList_get_add htt j
        simpa [List.getElem?_eq_getElem hjlt] using this
      have hpos : (j : ℤ) + Dir.R.delta = ((j + 1 : ℕ) : ℤ) := by simp [Dir.delta]
      cases hal : (t (j : ℤ)).alive with
      | false =>
          have hstep : (halveScan M₁ M₂ M₃).stepCfg tt
              (Sum.inr (halveStateOf seen, i, t, (j : ℤ))) =
              Sum.inr (halveStateOf seen, i, t, ((j + 1 : ℕ) : ℤ)) := by
            simp only [TapeProg.stepCfg, halveScan, hsome, hal, Bool.false_eq_true, ↓reduceIte,
              Function.update_eq_self, hpos]
          rcases halveScan_aux M₁ M₂ M₃ tt i k (j + 1) t seen (by omega) htt with
            ⟨t', hiter, hout, hsame, hcnt⟩
          refine ⟨t', ?_, fun x hx => hout x (by omega), hsame, ?_⟩
          · rw [Function.iterate_succ_apply]
            have hcnt0 : seen + aliveCountFrom t j (k + 1) =
                seen + aliveCountFrom t (j + 1) k := by simp [aliveCountFrom, hal]
            rw [hcnt0]
            exact (congrArg (fun x => ((halveScan M₁ M₂ M₃).stepCfg tt)^[k] x) hstep).trans hiter
          · simp only [aliveCountFrom, hal]
            have h0 : (t' (j : ℤ)).alive = false := by
              rw [hout (j : ℤ) (by omega), hal]
            simpa [h0] using hcnt
      | true =>
          let keep : Bool := decide (seen % 2 = 0)
          let t₁ := if keep then t else Function.update t (j : ℤ) { t (j : ℤ) with alive := false }
          have hst_next : halveStateOf (seen + 1) =
              match halveStateOf seen with
              | .seen0 => .seen1
              | .seen1 => .even
              | .even => .odd
              | .odd => .even := by
            unfold halveStateOf
            by_cases h0 : seen = 0
            · subst h0; rfl
            · by_cases h1 : seen = 1
              · subst h1; rfl
              · by_cases he : seen % 2 = 0
                · have hodd : (seen + 1) % 2 ≠ 0 := by omega
                  simp [h0, h1, he, hodd]
                · have hev : (seen + 1) % 2 = 0 := by omega
                  simp [h0, h1, he, hev]
          have hstep : (halveScan M₁ M₂ M₃).stepCfg tt
              (Sum.inr (halveStateOf seen, i, t, (j : ℤ))) =
              Sum.inr (halveStateOf (seen + 1), i, t₁, ((j + 1 : ℕ) : ℤ)) := by
            rw [hst_next]
            unfold halveStateOf
            by_cases h0 : seen = 0
            · subst h0
              simp [TapeProg.stepCfg, halveScan, hsome, hal, hpos, t₁, keep]
            · by_cases h1 : seen = 1
              · subst h1
                simp [TapeProg.stepCfg, halveScan, hsome, hal, hpos, t₁, keep]
              · by_cases he : seen % 2 = 0
                · simp [h0, h1, he, TapeProg.stepCfg, halveScan, hsome, hal, hpos, t₁, keep]
                · simp [h0, h1, he, TapeProg.stepCfg, halveScan, hsome, hal, hpos, t₁, keep]
          have htt₁ : trackList (·.ttTrack) t₁ 0 tt := by
            intro x; dsimp only [t₁]
            by_cases hk : keep = true
            · rw [if_pos hk]; exact htt x
            · rw [if_neg hk]
              by_cases hx : x = (j : ℤ)
              · subst hx; rw [Function.update_self]; exact htt (j : ℤ)
              · rw [Function.update_of_ne hx]; exact htt x
          have hcnt₁ : aliveCountFrom t₁ (j + 1) k = aliveCountFrom t (j + 1) k := by
            refine aliveCountFrom_congr (j + 1) k (fun m hm1 _ => ?_)
            dsimp only [t₁]
            split_ifs
            · rfl
            · have hne : (m : ℤ) ≠ (j : ℤ) := by omega
              rw [Function.update_of_ne hne]
          rcases halveScan_aux M₁ M₂ M₃ tt i k (j + 1) t₁ (seen + 1) (by omega) htt₁ with
            ⟨t', hiter, hout, hsame, hcnt⟩
          rw [hcnt₁] at hiter hcnt
          refine ⟨t', ?_, ?_, ?_, ?_⟩
          · rw [Function.iterate_succ_apply]
            have hadd : seen + 1 + aliveCountFrom t (j + 1) k =
                seen + aliveCountFrom t j (k + 1) := by simp [aliveCountFrom, hal]; omega
            rw [← hadd]
            exact (congrArg (fun x => ((halveScan M₁ M₂ M₃).stepCfg tt)^[k] x) hstep).trans hiter
          · intro x hx
            rw [hout x (by omega)]
            dsimp only [t₁]
            split_ifs
            · rfl
            · rw [Function.update_of_ne (by omega)]
          · intro x
            have h1 := hsame x
            by_cases hx : x = (j : ℤ)
            · subst hx
              dsimp only [t₁] at h1
              split_ifs at h1
              · exact h1
              · rw [Function.update_self] at h1
                cases ht : t (j : ℤ)
                cases ht' : t' (j : ℤ)
                simp only [ht, ht'] at h1 ⊢
                injection h1; simp_all
            · have hne : t₁ x = t x := by
                dsimp only [t₁]; split_ifs
                · rfl
                · exact Function.update_of_ne hx _ _
              rw [hne] at h1; exact h1
          · have htj : (t' (j : ℤ)).alive = keep := by
              rw [hout (j : ℤ) (by omega)]
              dsimp only [t₁]
              by_cases hk : keep = true
              · simp [hk, hal]
              · simp [hk]
            simp only [aliveCountFrom, htj, hal, ↓reduceIte]
            rw [hcnt]
            have hkeep_eq : (if keep = true then 1 else 0) = (seen + 2) / 2 - (seen + 1) / 2 := by
              dsimp only [keep]
              by_cases hmod : seen % 2 = 0 <;> simp [hmod] <;> omega
            have hmono : (seen + 1) / 2 ≤ (seen + 2) / 2 := by omega
            have hmono2 : (seen + 2) / 2 ≤ (seen + 1 + aliveCountFrom t (j + 1) k + 1) / 2 := by
              omega
            omega

lemma halvePass_runs (M₁ M₂ M₃ : FinTM2) (tt : List Bool) (i : ℕ) (t : ℤ → Cell M₁ M₂ M₃)
    (ha : anchorAt (·.anchor) t 0) (htt : trackList (·.ttTrack) t 0 tt)
    (hK : 1 ≤ aliveCountFrom t 0 tt.length) :
    let K := aliveCountFrom t 0 tt.length
    let res := if K = 1 then HalveRes.done else if K % 2 = 0 then HalveRes.cont else HalveRes.reject
    ∃ t',
      (halvePass M₁ M₂ M₃).Runs tt i t 0 res i t' 0 (2 * tt.length + 1) ∧
      (∀ x, { t' x with alive := (t x).alive } = t x) ∧
      (K % 2 = 0 → aliveCountFrom t' 0 tt.length = K / 2) := by
  intro K res
  rcases halveScan_aux M₁ M₂ M₃ tt i tt.length 0 t 0 (by omega) htt with
    ⟨t', hiter, _, hsame, hcnt⟩
  have hnone : (t' (tt.length : ℤ)).ttTrack = none := by
    have h := congrArg Cell.ttTrack (hsame (tt.length : ℤ))
    have hlen := trackList_get_len htt
    rw [zero_add] at hlen
    exact h.trans hlen
  have hscan : (halveScan M₁ M₂ M₃).Runs tt i t 0 res i t' (tt.length : ℤ) tt.length := by
    refine ⟨tt.length, le_rfl, halveStateOf K, by simpa [halveScan, halveStateOf, K] using hiter, ?_⟩
    simp only [halveScan, hnone]
    dsimp only [halveStateOf, res]
    have hne0 : K ≠ 0 := by omega
    by_cases h1 : K = 1
    · simp [h1]
    · by_cases he : K % 2 = 0 <;> simp [hne0, h1, he]
  have ha' : anchorAt (·.anchor) t' 0 := fun x => by
    have h := congrArg Cell.anchor (hsame x); simpa [ha x] using h
  have hret := TapeProg.mapOut_runs (fun _ => res)
    (walkLeftToAnchor_runs (·.anchor) tt i t' 0 ha' tt.length)
  simp only [zero_add] at hret
  have hcomb := TapeProg.seq_runs
    (P₂ := fun r => (walkLeftToAnchor (·.anchor)).mapOut fun _ => r) hscan hret
  refine ⟨t', hcomb.mono (by omega), hsame, fun he => ?_⟩
  simp only [Nat.zero_add] at hcnt
  omega

/-- Binary increment on `nBin` starting at anchor `0`. -/
def incBinScan (M₁ M₂ M₃ : FinTM2) : TapeProg (Cell M₁ M₂ M₃) Unit where
  S := Bool
  finS := inferInstance
  start := false
  step
    | false, _, sym =>
        match sym.nBin with
        | some true => Sum.inr (false, false, { sym with nBin := some false }, Dir.R)
        | some false | none => Sum.inr (true, false, { sym with nBin := some true }, Dir.S)
    | true, _, _ => Sum.inl ()

def incBinProg (M₁ M₂ M₃ : FinTM2) : TapeProg (Cell M₁ M₂ M₃) Unit :=
  (incBinScan M₁ M₂ M₃).seq fun _ => walkLeftToAnchor (·.anchor)

private lemma incBinScan_aux (M₁ M₂ M₃ : FinTM2) (tt : List Bool) (i : ℕ) :
    ∀ (l : List Bool) (j : ℕ) (t : ℤ → Cell M₁ M₂ M₃),
      (∀ m, (t ((j + m : ℕ) : ℤ)).nBin = l[m]?) →
      ∃ d t',
        d ≤ l.length ∧
        (incBinScan M₁ M₂ M₃).Runs tt i t (j : ℤ) () i t' ((j + d : ℕ) : ℤ) (l.length + 1) ∧
        (∀ x, x < (j : ℤ) → t' x = t x) ∧
        (∀ x, { t' x with nBin := (t x).nBin } = t x) ∧
        (∀ m, (t' ((j + m : ℕ) : ℤ)).nBin = (incBinList l)[m]?)
  | [], j, t, hl => by
      have h0 : (t (j : ℤ)).nBin = none := by simpa using hl 0
      let t' := Function.update t (j : ℤ) { t (j : ℤ) with nBin := some true }
      refine ⟨0, t', le_rfl, ⟨1, le_rfl, true, ?_, rfl⟩,
        fun x hx => Function.update_of_ne (by omega) _ _,
        fun x => by
          dsimp only [t']; by_cases hx : x = (j : ℤ)
          · subst hx; rw [Function.update_self]
          · rw [Function.update_of_ne hx],
        fun m => by
          cases m with
          | zero => simp [t', incBinList]
          | succ m =>
              have hne : ((j + (m + 1) : ℕ) : ℤ) ≠ (j : ℤ) := by omega
              dsimp only [t']; rw [Function.update_of_ne hne, hl (m + 1)]; rfl⟩
      simp [TapeProg.stepCfg, incBinScan, h0, Dir.delta, t']
  | false :: rest, j, t, hl => by
      have h0 : (t (j : ℤ)).nBin = some false := by simpa using hl 0
      let t' := Function.update t (j : ℤ) { t (j : ℤ) with nBin := some true }
      refine ⟨0, t', by simp, ⟨1, by simp, true, ?_, rfl⟩,
        fun x hx => Function.update_of_ne (by omega) _ _,
        fun x => by
          dsimp only [t']; by_cases hx : x = (j : ℤ)
          · subst hx; rw [Function.update_self]
          · rw [Function.update_of_ne hx],
        fun m => by
          cases m with
          | zero => simp [t', incBinList]
          | succ m =>
              have hne : ((j + (m + 1) : ℕ) : ℤ) ≠ (j : ℤ) := by omega
              dsimp only [t']; rw [Function.update_of_ne hne, hl (m + 1)]; rfl⟩
      simp [TapeProg.stepCfg, incBinScan, h0, Dir.delta, t']
  | true :: rest, j, t, hl => by
      have h0 : (t (j : ℤ)).nBin = some true := by simpa using hl 0
      let t₁ := Function.update t (j : ℤ) { t (j : ℤ) with nBin := some false }
      have hhl₁ : ∀ m, (t₁ ((j + 1 + m : ℕ) : ℤ)).nBin = rest[m]? := by
        intro m
        have hne : ((j + 1 + m : ℕ) : ℤ) ≠ (j : ℤ) := by omega
        dsimp only [t₁]; rw [Function.update_of_ne hne]
        simpa [Nat.add_assoc, Nat.add_comm 1 m] using hl (m + 1)
      rcases incBinScan_aux M₁ M₂ M₃ tt i rest (j + 1) t₁ hhl₁ with
        ⟨d, t', hd, ⟨T, hT, st, hiter, hst⟩, hlt, hsame, hres⟩
      have hpos : (j : ℤ) + Dir.R.delta = ((j + 1 : ℕ) : ℤ) := by simp [Dir.delta]
      have hstep : (incBinScan M₁ M₂ M₃).stepCfg tt (Sum.inr (false, i, t, (j : ℤ))) =
          Sum.inr (false, i, t₁, ((j + 1 : ℕ) : ℤ)) := by
        simp only [TapeProg.stepCfg, incBinScan, h0, Bool.false_eq_true, ↓reduceIte, hpos, t₁]
      refine ⟨d + 1, t', by simp; omega, ⟨T + 1, by simp; omega, st, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply]
        have hpos2 : ((j + (d + 1) : ℕ) : ℤ) = ((j + 1 + d : ℕ) : ℤ) := by omega
        rw [hpos2]
        exact (congrArg (fun x => ((incBinScan M₁ M₂ M₃).stepCfg tt)^[T] x) hstep).trans hiter
      · rwa [show j + (d + 1) = j + 1 + d by omega]
      · intro x hx
        rw [hlt x (by omega)]
        exact Function.update_of_ne (by omega) _ _
      · intro x
        have h1 := hsame x
        by_cases hx : x = (j : ℤ)
        · subst hx
          dsimp only [t₁] at h1
          rw [Function.update_self] at h1
          cases ht : t (j : ℤ); cases ht' : t' (j : ℤ)
          simp only [ht, ht'] at h1 ⊢; injection h1; simp_all
        · dsimp only [t₁] at h1; rw [Function.update_of_ne hx] at h1; exact h1
      · intro m
        cases m with
        | zero =>
            simp only [Nat.add_zero, incBinList, List.getElem?_cons_zero]
            rw [hlt (j : ℤ) (by omega)]; simp [t₁]
        | succ m =>
            have h1 := hres m
            have hidx : ((j + (m + 1) : ℕ) : ℤ) = ((j + 1 + m : ℕ) : ℤ) := by omega
            rw [hidx, h1]; rfl

lemma incBinProg_runs (M₁ M₂ M₃ : FinTM2) (tt : List Bool) (i : ℕ) (t : ℤ → Cell M₁ M₂ M₃)
    (c : ℕ) (ha : anchorAt (·.anchor) t 0)
    (hbin : trackList (·.nBin) t 0 (Computability.encodeNat c)) :
    ∃ t',
      (incBinProg M₁ M₂ M₃).Runs tt i t 0 () i t' 0 (2 * (Computability.encodeNat c).length + 2) ∧
      (∀ x, { t' x with nBin := (t x).nBin } = t x) ∧
      trackList (·.nBin) t' 0 (Computability.encodeNat (c + 1)) := by
  rcases incBinScan_aux M₁ M₂ M₃ tt i (Computability.encodeNat c) 0 t
      (fun m => by simpa using trackList_get_add hbin m) with
    ⟨d, t', hd, hscan, hlt, hsame, hres⟩
  have ha' : anchorAt (·.anchor) t' 0 := fun x => by
    have h := congrArg Cell.anchor (hsame x); simpa [ha x] using h
  have hret := walkLeftToAnchor_runs (·.anchor) tt i t' 0 ha' d
  simp only [zero_add] at hscan hret
  refine ⟨t', (TapeProg.seq_runs hscan hret).mono (by omega), hsame, ?_⟩
  intro x
  by_cases hx : 0 ≤ x
  · rw [if_pos hx, ← incBinList_encodeNat]
    have hcast : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx
    simpa [hcast] using hres x.toNat
  · rw [if_neg hx, hlt x (by omega), hbin x, if_neg hx]

/-- Full halving loop: checks `N = 2^n` and computes `nBin = encodeNat n`. -/
def halveLoop (M₁ M₂ M₃ : FinTM2) : TapeProg (Cell M₁ M₂ M₃) Bool :=
  TapeProg.loop (S₀ := Unit)
    (fun _ =>
      (halvePass M₁ M₂ M₃).seq fun
        | .done => TapeProg.ret (Sum.inr true)
        | .reject => TapeProg.ret (Sum.inr false)
        | .cont => (incBinProg M₁ M₂ M₃).mapOut fun _ => Sum.inl ())
    ()

lemma halveLoop_runs (M₁ M₂ M₃ : FinTM2) (tt : List Bool) (i : ℕ) :
    ∀ K c (t : ℤ → Cell M₁ M₂ M₃),
      1 ≤ K →
      tt.length = K * 2 ^ c →
      aliveCountFrom t 0 tt.length = K →
      anchorAt (·.anchor) t 0 →
      trackList (·.ttTrack) t 0 tt →
      trackList (·.nBin) t 0 (Computability.encodeNat c) →
      ∃ b t',
        (halveLoop M₁ M₂ M₃).Runs tt i t 0 b i t' 0
          ((Nat.log 2 K + 1) * (2 * tt.length + 2 * Nat.log 2 tt.length + 6)) ∧
        (∀ x, { t' x with alive := (t x).alive, nBin := (t x).nBin } = t x) ∧
        (b = true ↔ ∃ n : ℕ, tt.length = 2 ^ n) ∧
        (∀ n : ℕ, tt.length = 2 ^ n → trackList (·.nBin) t' 0 (Computability.encodeNat n)) := by
  intro K
  induction K using Nat.strong_induction_on with
  | h K ih =>
      intro c t hK hN hal ha htt hbin
      let bodyCont : HalveRes → TapeProg (Cell M₁ M₂ M₃) (Unit ⊕ Bool) := fun
        | .done => TapeProg.ret (Sum.inr true)
        | .reject => TapeProg.ret (Sum.inr false)
        | .cont => (incBinProg M₁ M₂ M₃).mapOut fun _ => Sum.inl ()
      rcases halvePass_runs M₁ M₂ M₃ tt i t ha htt (by omega) with ⟨t₁, hpass, hsame₁, hcnt₁⟩
      rw [hal] at hpass hcnt₁
      by_cases hK1 : K = 1
      · subst hK1
        simp only [↓reduceIte] at hpass
        have hbody := TapeProg.seq_runs (P₂ := bodyCont) hpass
          (TapeProg.ret_runs (Sum.inr true : Unit ⊕ Bool) tt i t₁ 0)
        refine ⟨true, t₁, (TapeProg.loop_exit hbody).mono (by nlinarith), ?_, ?_, ?_⟩
        · intro x
          have h := hsame₁ x
          cases ht : t x; cases ht₁ : t₁ x
          simp only [ht, ht₁] at h ⊢; injection h; simp_all
        · simp only [true_iff]; exact ⟨c, by simpa using hN⟩
        · intro n hn
          have hcn : c = n := Nat.pow_right_injective (by omega : 2 ≤ 2) (by linarith)
          subst hcn
          intro x; have h := congrArg Cell.nBin (hsame₁ x); simpa [hbin x] using h
      · by_cases hev : K % 2 = 0
        · simp only [hK1, ↓reduceIte, hev] at hpass
          have ha₁ : anchorAt (·.anchor) t₁ 0 := fun x => by
            have h := congrArg Cell.anchor (hsame₁ x); simpa [ha x] using h
          have htt₁ : trackList (·.ttTrack) t₁ 0 tt := fun x => by
            have h := congrArg Cell.ttTrack (hsame₁ x); simpa [htt x] using h
          have hbin₁ : trackList (·.nBin) t₁ 0 (Computability.encodeNat c) := fun x => by
            have h := congrArg Cell.nBin (hsame₁ x); simpa [hbin x] using h
          rcases incBinProg_runs M₁ M₂ M₃ tt i t₁ c ha₁ hbin₁ with ⟨t₂, hinc, hsame₂, hbin₂⟩
          have ha₂ : anchorAt (·.anchor) t₂ 0 := fun x => by
            have h := congrArg Cell.anchor (hsame₂ x); simpa [ha₁ x] using h
          have htt₂ : trackList (·.ttTrack) t₂ 0 tt := fun x => by
            have h := congrArg Cell.ttTrack (hsame₂ x); simpa [htt₁ x] using h
          have hal₂ : aliveCountFrom t₂ 0 tt.length = K / 2 := by
            rw [← hcnt₁ hev]
            refine aliveCountFrom_congr 0 tt.length (fun m _ _ => ?_)
            simpa using congrArg Cell.alive (hsame₂ (m : ℤ))
          have hK2_lt : K / 2 < K := by omega
          have hK2_pos : 1 ≤ K / 2 := by omega
          have hN2 : tt.length = (K / 2) * 2 ^ (c + 1) := by
            have hKeq : K / 2 * 2 = K := by omega
            rw [pow_succ', ← mul_assoc, hKeq, hN]
          rcases ih (K / 2) hK2_lt (c + 1) t₂ hK2_pos hN2 hal₂ ha₂ htt₂ hbin₂ with
            ⟨b, t₃, hrest, hsame₃, hbiff, hbin₃⟩
          have hbody := TapeProg.seq_runs (P₂ := bodyCont) hpass
            (TapeProg.mapOut_runs (fun _ => (Sum.inl () : Unit ⊕ Bool)) hinc)
          have hlog : Nat.log 2 (K / 2) + 1 ≤ Nat.log 2 K := by
            have hKge2 : 2 ≤ K := by omega
            have hdiv := Nat.log_of_one_lt_of_le (by omega : 1 < 2) hKge2
            omega
          have hc_le_log : c ≤ Nat.log 2 tt.length := by
            have hpow : 2 ^ c ≤ tt.length := by
              rw [hN]; exact Nat.le_mul_of_pos_left _ (by omega)
            exact Nat.le_log_of_pow_le (by omega) hpow
          have hlen_enc : (Computability.encodeNat c).length ≤ Nat.log 2 tt.length :=
            (encodeNat_length_le c).trans hc_le_log
          refine ⟨b, t₃, (TapeProg.loop_cont hbody hrest).mono ?_, ?_, hbiff, hbin₃⟩
          · have h1 : (Nat.log 2 (K / 2) + 1) * (2 * tt.length + 2 * Nat.log 2 tt.length + 6) +
                (2 * tt.length + 2 * Nat.log 2 tt.length + 6) =
                (Nat.log 2 (K / 2) + 2) * (2 * tt.length + 2 * Nat.log 2 tt.length + 6) := by ring
            have h2 : (Nat.log 2 (K / 2) + 2) * (2 * tt.length + 2 * Nat.log 2 tt.length + 6) ≤
                (Nat.log 2 K + 1) * (2 * tt.length + 2 * Nat.log 2 tt.length + 6) := by nlinarith
            omega
          · intro x
            have h3 := hsame₃ x
            have h2 := hsame₂ x
            have h1 := hsame₁ x
            cases ht : t x; cases ht₁ : t₁ x; cases ht₂ : t₂ x; cases ht₃ : t₃ x
            simp only [ht, ht₁, ht₂, ht₃] at h1 h2 h3 ⊢
            injection h1; injection h2; injection h3; simp_all
        · simp only [hK1, ↓reduceIte, hev] at hpass
          have hbody := TapeProg.seq_runs (P₂ := bodyCont) hpass
            (TapeProg.ret_runs (Sum.inr false : Unit ⊕ Bool) tt i t₁ 0)
          refine ⟨false, t₁, (TapeProg.loop_exit hbody).mono (by nlinarith), ?_, ?_, ?_⟩
          · intro x
            have h := hsame₁ x
            cases ht : t x; cases ht₁ : t₁ x
            simp only [ht, ht₁] at h ⊢; injection h; simp_all
          · simp only [Bool.false_eq_true, false_iff]
            rw [hN]
            exact not_pow2_of_odd_gt_one (by omega) (by omega)
          · intro n hn
            exfalso
            exact not_pow2_of_odd_gt_one (K := K) (c := c) (by omega) (by omega) ⟨n, hN.symm.trans hn⟩

/- ### Phase 2: Build `nTrack` & `M₁.k₀` from `nBin`, simulate `M₁`, extract `qTrack`, clean -/

def popNBin (M₁ M₂ M₃ : FinTM2) : TapeProg (Cell M₁ M₂ M₃) (Option Bool) :=
  peekPopProg (·.anchor) (·.nBin) true (fun s => { s with nBin := none })

def appendNTrack (M₁ M₂ M₃ : FinTM2) (b : Bool) : TapeProg (Cell M₁ M₂ M₃) Unit :=
  appendListProg (·.anchor) (·.nTrack) (fun s => { s with nTrack := some b })

def initNTracks (M₁ M₂ M₃ : FinTM2) : TapeProg (Cell M₁ M₂ M₃) Unit :=
  (TapeProg.act (fun _ sym => ((), false, { sym with nTrack := some false }, Dir.S))).seq fun _ =>
    TapeProg.loop (S₀ := Unit)
      (fun _ =>
        (popNBin M₁ M₂ M₃).seq fun
          | none => TapeProg.ret (Sum.inr ())
          | some b =>
              ((slotInit M₁ M₂ M₃).pushStk M₁.k₀ (Tok.input b)).seq fun _ =>
                (appendNTrack M₁ M₂ M₃ b).seq fun _ =>
                  (appendNTrack M₁ M₂ M₃ true).mapOut fun _ => Sum.inl ())
      ()

lemma initNTracks_runs (M₁ M₂ M₃ : FinTM2) (tt : List Bool) (i : ℕ) (t : ℤ → Cell M₁ M₂ M₃)
    (l : List Bool)
    (ha : anchorAt (·.anchor) t 0)
    (hbin : trackList (·.nBin) t 0 l)
    (hnt : trackList (·.nTrack) t 0 [])
    (hst : (slotInit M₁ M₂ M₃).stksEmpty t)
    (hd : dirtyOn (·.dirty) t 0 0) :
    ∃ t',
      (initNTracks M₁ M₂ M₃).Runs tt i t 0 () i t' 0 ((l.length + 1) * (12 * l.length + 18)) ∧
      anchorAt (·.anchor) t' 0 ∧
      trackList (·.nTrack) t' 0 (delimit l).reverse ∧
      (slotInit M₁ M₂ M₃).stksAt t' 0 (fun k => if k = M₁.k₀ then l.map Tok.input else []) ∧
      dirtyOn (·.dirty) t' 0 l.length ∧
      (∀ x, { t' x with nBin := (t x).nBin, nTrack := (t x).nTrack, dirty := (t x).dirty, stkInit := (t x).stkInit } = t x) := by
  let t₀ := Function.update t 0 { t 0 with nTrack := some false }
  have hact : (TapeProg.act (fun _ sym => ((), false, { sym with nTrack := some false }, Dir.S))).Runs
      tt i t 0 () i t₀ 0 1 := by
    simpa [t₀, Dir.delta] using
      TapeProg.act_runs (fun (_ : Option Bool) (sym : Cell M₁ M₂ M₃) =>
        ((), false, { sym with nTrack := some false }, Dir.S)) tt i t 0
  have ha₀ : anchorAt (·.anchor) t₀ 0 := fun x => by
    dsimp only [t₀]; by_cases hx : x = 0
    · subst hx; rw [Function.update_self]; exact ha 0
    · rw [Function.update_of_ne hx]; exact ha x
  have hbin₀ : trackList (·.nBin) t₀ 0 l := fun x => by
    dsimp only [t₀]; by_cases hx : x = 0
    · subst hx; rw [Function.update_self]; exact hbin 0
    · rw [Function.update_of_ne hx]; exact hbin x
  have hnt₀ : trackList (·.nTrack) t₀ 0 [false] := by
    simpa [t₀] using trackList_snoc (sym' := { t 0 with nTrack := some false }) hnt (b := false) rfl
  have hst₀ : (slotInit M₁ M₂ M₃).stksAt t₀ 0 (fun k => if k = M₁.k₀ then ([] : List Bool).map Tok.input else []) := by
    intro k x; dsimp only [t₀]; by_cases hx : x = 0
    · subst hx; rw [Function.update_self]
      have h := hst k 0; simp only [slotInit] at h ⊢; simp [h]
    · rw [Function.update_of_ne hx]
      have h := hst k x; simp only [slotInit] at h ⊢; simp [h]
  have hd₀ : dirtyOn (·.dirty) t₀ 0 0 := fun x => by
    dsimp only [t₀]; by_cases hx : x = 0
    · subst hx; rw [Function.update_self]; exact hd 0
    · rw [Function.update_of_ne hx]; exact hd x
  have hsame₀ : ∀ x, { t₀ x with nBin := (t x).nBin, nTrack := (t x).nTrack, dirty := (t x).dirty, stkInit := (t x).stkInit } = t x := fun x => by
    dsimp only [t₀]; by_cases hx : x = 0
    · subst hx; rw [Function.update_self]
    · rw [Function.update_of_ne hx]
  have hrel_same : ∀ s₁ s₂ : Cell M₁ M₂ M₃, (slotInit M₁ M₂ M₃).Rel s₁ s₂ →
      { s₂ with nBin := s₁.nBin, nTrack := s₁.nTrack, dirty := s₁.dirty, stkInit := s₁.stkInit } = s₁ := by
    intro s₁ s₂ hr
    induction hr with
    | refl => rfl
    | setStk _ _ _ ih => exact ih
    | setDirty _ _ ih => exact ih
    | clearAll _ ih => exact ih
  let popCont : Option Bool → TapeProg (Cell M₁ M₂ M₃) (Unit ⊕ Unit) := fun
    | none => TapeProg.ret (Sum.inr ())
    | some b =>
        ((slotInit M₁ M₂ M₃).pushStk M₁.k₀ (Tok.input b)).seq fun _ =>
          (appendNTrack M₁ M₂ M₃ b).seq fun _ =>
            (appendNTrack M₁ M₂ M₃ true).mapOut fun _ => Sum.inl ()
  let loopBody : Unit → TapeProg (Cell M₁ M₂ M₃) (Unit ⊕ Unit) := fun _ =>
    (popNBin M₁ M₂ M₃).seq popCont
  have hloop : ∀ (rem acc : List Bool) (t_c : ℤ → Cell M₁ M₂ M₃),
      rem.length + acc.length = l.length →
      anchorAt (·.anchor) t_c 0 →
      trackList (·.nBin) t_c 0 rem →
      trackList (·.nTrack) t_c 0 (delimit acc).reverse →
      (slotInit M₁ M₂ M₃).stksAt t_c 0 (fun k => if k = M₁.k₀ then acc.map Tok.input else []) →
      dirtyOn (·.dirty) t_c 0 acc.length →
      ∃ t',
        (TapeProg.loop loopBody ()).Runs tt i t_c 0 () i t' 0
          ((rem.length + 1) * (12 * l.length + 16)) ∧
        anchorAt (·.anchor) t' 0 ∧
        trackList (·.nTrack) t' 0 (delimit (rem ++ acc)).reverse ∧
        (slotInit M₁ M₂ M₃).stksAt t' 0 (fun k => if k = M₁.k₀ then (rem ++ acc).map Tok.input else []) ∧
        dirtyOn (·.dirty) t' 0 (rem ++ acc).length ∧
        (∀ x, { t' x with nBin := (t_c x).nBin, nTrack := (t_c x).nTrack, dirty := (t_c x).dirty, stkInit := (t_c x).stkInit } = t_c x) := by
    intro rem
    induction rem using List.reverseRecOn with
    | nil =>
        intro acc t_c hlen ha_c hbin_c hnt_c hst_c hd_c
        have hpop := peekPopProg_runs_nil (·.anchor) (·.nBin) true
          (fun s : Cell M₁ M₂ M₃ => { s with nBin := none }) tt i t_c 0 ha_c hbin_c
        have hbody := TapeProg.seq_runs (P₂ := popCont) hpop
          (TapeProg.ret_runs (Sum.inr () : Unit ⊕ Unit) tt i t_c 0)
        refine ⟨t_c, (TapeProg.loop_exit hbody).mono (by simp), ha_c,
          by simpa using hnt_c, by simpa using hst_c, by simpa using hd_c, fun _ => rfl⟩
    | append_singleton rem' b ih =>
        intro acc t_c hlen ha_c hbin_c hnt_c hst_c hd_c
        have hpop := peekPopProg_runs_snoc (·.anchor) (·.nBin) true
          (fun s : Cell M₁ M₂ M₃ => { s with nBin := none }) (fun _ => rfl)
          tt i t_c 0 rem' b ha_c hbin_c
        let t₁ := Function.update t_c (0 + (rem'.length : ℤ))
          { t_c (0 + (rem'.length : ℤ)) with nBin := none }
        have hpop' : (popNBin M₁ M₂ M₃).Runs tt i t_c 0 (some b) i t₁ 0 (2 * (rem'.length + 1) + 2) := by
          simpa [popNBin, t₁] using hpop
        have hsame₁ : ∀ x, { t₁ x with nBin := (t_c x).nBin, nTrack := (t_c x).nTrack, dirty := (t_c x).dirty, stkInit := (t_c x).stkInit } = t_c x := fun x => by
          dsimp only [t₁]; by_cases hx : x = 0 + (rem'.length : ℤ)
          · subst hx; rw [Function.update_self]
          · rw [Function.update_of_ne hx]
        have ha₁ : anchorAt (·.anchor) t₁ 0 := fun x => by
          have := congrArg Cell.anchor (hsame₁ x); simpa [ha_c x] using this
        have hbin₁ : trackList (·.nBin) t₁ 0 rem' := trackList_dropLast hbin_c rfl
        have hnt₁ : trackList (·.nTrack) t₁ 0 (delimit acc).reverse := fun x => by
          dsimp only [t₁]; by_cases hx : x = 0 + (rem'.length : ℤ)
          · subst hx; rw [Function.update_self]; exact hnt_c _
          · rw [Function.update_of_ne hx]; exact hnt_c _
        have hst₁ : (slotInit M₁ M₂ M₃).stksAt t₁ 0 (fun k => if k = M₁.k₀ then acc.map Tok.input else []) := by
          intro k x; dsimp only [t₁]; by_cases hx : x = 0 + (rem'.length : ℤ)
          · subst hx; rw [Function.update_self]; exact hst_c k _
          · rw [Function.update_of_ne hx]; exact hst_c k _
        have hd₁ : dirtyOn (·.dirty) t₁ 0 acc.length := fun x => by
          dsimp only [t₁]; by_cases hx : x = 0 + (rem'.length : ℤ)
          · subst hx; rw [Function.update_self]; exact hd_c _
          · rw [Function.update_of_ne hx]; exact hd_c _
        have hD₁ : ∀ k, (if k = M₁.k₀ then acc.map Tok.input else ([] : List (Tok M₁))).length ≤ acc.length := by
          intro k; split_ifs <;> simp
        rcases (slotInit M₁ M₂ M₃).pushStk_runs M₁.k₀ (Tok.input b) tt i t₁ 0 _ acc.length
            ha₁ hst₁ hd₁ hD₁ with ⟨t₂, hpush, ha₂, hst₂, hd₂, hrel₂⟩
        have hmax : max acc.length ((if M₁.k₀ = M₁.k₀ then acc.map Tok.input else ([] : List (Tok M₁))).length + 1) =
            (b :: acc).length := by simp
        rw [hmax] at hd₂
        have hst₂' : (slotInit M₁ M₂ M₃).stksAt t₂ 0
            (fun k => if k = M₁.k₀ then (b :: acc).map Tok.input else []) := by
          intro k; by_cases hk : k = M₁.k₀
          · subst hk; simpa [Function.update_self] using hst₂ M₁.k₀
          · simpa [Function.update_of_ne hk, hk] using hst₂ k
        have hnt₂ : trackList (·.nTrack) t₂ 0 (delimit acc).reverse := fun x =>
          ((hrel₂ x).preserves (·.nTrack) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hnt₁ x)
        have hbin₂ : trackList (·.nBin) t₂ 0 rem' := fun x =>
          ((hrel₂ x).preserves (·.nBin) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hbin₁ x)
        have hsame₂ : ∀ x, { t₂ x with nBin := (t₁ x).nBin, nTrack := (t₁ x).nTrack, dirty := (t₁ x).dirty, stkInit := (t₁ x).stkInit } = t₁ x :=
          fun x => hrel_same _ _ (hrel₂ x)
        have happ1 := appendListProg_runs (·.anchor) (·.nTrack)
          (fun s : Cell M₁ M₂ M₃ => { s with nTrack := some b }) (fun _ => rfl)
          tt i t₂ 0 (delimit acc).reverse ha₂ hnt₂
        let t₃ := Function.update t₂ (0 + ((delimit acc).reverse.length : ℤ))
          { t₂ (0 + ((delimit acc).reverse.length : ℤ)) with nTrack := some b }
        have ha₃ : anchorAt (·.anchor) t₃ 0 := fun x => by
          dsimp only [t₃]; by_cases hx : x = 0 + ((delimit acc).reverse.length : ℤ)
          · subst hx; rw [Function.update_self]; exact ha₂ _
          · rw [Function.update_of_ne hx]; exact ha₂ _
        have hnt₃ : trackList (·.nTrack) t₃ 0 ((delimit acc).reverse ++ [b]) :=
          trackList_snoc (sym' := { t₂ (0 + ((delimit acc).reverse.length : ℤ)) with nTrack := some b }) hnt₂ rfl
        have happ2 := appendListProg_runs (·.anchor) (·.nTrack)
          (fun s : Cell M₁ M₂ M₃ => { s with nTrack := some true }) (fun _ => rfl)
          tt i t₃ 0 ((delimit acc).reverse ++ [b]) ha₃ hnt₃
        let t₄ := Function.update t₃ (0 + (((delimit acc).reverse ++ [b]).length : ℤ))
          { t₃ (0 + (((delimit acc).reverse ++ [b]).length : ℤ)) with nTrack := some true }
        have ha₄ : anchorAt (·.anchor) t₄ 0 := fun x => by
          dsimp only [t₄]; by_cases hx : x = 0 + (((delimit acc).reverse ++ [b]).length : ℤ)
          · subst hx; rw [Function.update_self]; exact ha₃ _
          · rw [Function.update_of_ne hx]; exact ha₃ _
        have hnt₄ : trackList (·.nTrack) t₄ 0 (delimit (b :: acc)).reverse := by
          have h := trackList_snoc (sym' := { t₃ (0 + (((delimit acc).reverse ++ [b]).length : ℤ)) with nTrack := some true })
            hnt₃ (b := true) rfl
          simpa [t₄, delimit, List.reverse_cons, List.append_assoc] using h
        have hsame₃₄ : ∀ x, { t₄ x with nTrack := (t₂ x).nTrack } = t₂ x := fun x => by
          dsimp only [t₄, t₃]
          by_cases hx4 : x = 0 + (((delimit acc).reverse ++ [b]).length : ℤ)
          · subst hx4; rw [Function.update_self]
            by_cases hx3 : 0 + (((delimit acc).reverse ++ [b]).length : ℤ) =
                0 + ((delimit acc).reverse.length : ℤ)
            · simp at hx3
            · rw [Function.update_of_ne hx3]
          · rw [Function.update_of_ne hx4]
            by_cases hx3 : x = 0 + ((delimit acc).reverse.length : ℤ)
            · subst hx3; rw [Function.update_self]
            · rw [Function.update_of_ne hx3]
        have hbin₄ : trackList (·.nBin) t₄ 0 rem' := fun x =>
          (congrArg Cell.nBin (hsame₃₄ x)).trans (hbin₂ x)
        have hst₄ : (slotInit M₁ M₂ M₃).stksAt t₄ 0
            (fun k => if k = M₁.k₀ then (b :: acc).map Tok.input else []) := fun k x =>
          (congrArg (fun c => c.stkInit k) (hsame₃₄ x)).trans (hst₂' k x)
        have hd₄ : dirtyOn (·.dirty) t₄ 0 (b :: acc).length := fun x =>
          (congrArg Cell.dirty (hsame₃₄ x)).trans (hd₂ x)
        rcases ih (b :: acc) t₄ (by simp at hlen ⊢; omega) ha₄ hbin₄ hnt₄ hst₄ hd₄ with
          ⟨t_end, hrestR, ha_e, hnt_e, hst_e, hd_e, hsame_e⟩
        have hstep_tail : (popCont (some b)).Runs tt i t₁ 0 (Sum.inl ()) i t₄ 0
            (2 * acc.length + 2 + 1 + (2 * (delimit acc).reverse.length + 2 + 1 +
              (2 * ((delimit acc).reverse ++ [b]).length + 2))) :=
          TapeProg.seq_runs
            (P₂ := fun _ => (appendNTrack M₁ M₂ M₃ b).seq fun _ =>
              (appendNTrack M₁ M₂ M₃ true).mapOut fun _ => (Sum.inl () : Unit ⊕ Unit))
            hpush
            (TapeProg.seq_runs
              (P₂ := fun _ => (appendNTrack M₁ M₂ M₃ true).mapOut fun _ => (Sum.inl () : Unit ⊕ Unit))
              happ1 (TapeProg.mapOut_runs (fun _ => (Sum.inl () : Unit ⊕ Unit)) happ2))
        have hbody : (loopBody ()).Runs tt i t_c 0 (Sum.inl ()) i t₄ 0
            ((2 * (rem'.length + 1) + 2) + 1 +
              (2 * acc.length + 2 + 1 + (2 * (delimit acc).reverse.length + 2 + 1 +
                (2 * ((delimit acc).reverse ++ [b]).length + 2)))) :=
          TapeProg.seq_runs (P₂ := popCont) hpop' hstep_tail
        have hcomb := TapeProg.loop_cont hbody hrestR
        refine ⟨t_end, hcomb.mono ?_, ha_e, by simpa [List.append_assoc] using hnt_e,
          by simpa [List.append_assoc] using hst_e, by simpa [List.append_assoc] using hd_e, ?_⟩
        · simp only [List.length_append, List.length_singleton, List.length_reverse, length_delimit] at hlen ⊢
          nlinarith
        · intro x
          have hA := hsame₁ x
          have hB := hsame₂ x
          have hC := hsame₃₄ x
          have hD := hsame_e x
          cases hc : t_c x; cases h1 : t₁ x; cases h2 : t₂ x; cases h4 : t₄ x; cases he : t_end x
          simp only [hc, h1, h2, h4, he] at hA hB hC hD ⊢
          injection hA; injection hB; injection hC; injection hD; simp_all
  rcases hloop l [] t₀ (by simp) ha₀ hbin₀ (by simpa [delimit] using hnt₀) hst₀ hd₀ with
    ⟨t', hloopR, ha', hnt', hst', hd', hsame'⟩
  have htot := TapeProg.seq_runs (P₂ := fun _ => TapeProg.loop loopBody ()) hact hloopR
  refine ⟨t', htot.mono (by nlinarith), ha', by simpa using hnt', by simpa using hst',
    by simpa using hd', fun x => ?_⟩
  have h1 := hsame₀ x; have h2 := hsame' x
  cases ht : t x; cases h0 : t₀ x; cases ht' : t' x
  simp only [ht, h0, ht'] at h1 h2 ⊢; injection h1; injection h2; simp_all

def extractQProg {M : FinTM2} (slot : TM2Slot (Cell M₁ M₂ M₃) M) (decOut : Tok M → Bool) :
    TapeProg (Cell M₁ M₂ M₃) Unit :=
  sweepAndReturn (·.anchor) (fun s => (slot.getStk M.k₁ s).isSome)
    (fun s => { s with qTrack := some (decOut ((slot.getStk M.k₁ s).getD (Tok.input false))) })

lemma extractQProg_runs {M : FinTM2} (slot : TM2Slot (Cell M₁ M₂ M₃) M)
    (decOut : Tok M → Bool) (tt : List Bool) (i : ℕ) (t : ℤ → Cell M₁ M₂ M₃) (a : ℤ)
    (toks : M.K → List (Tok M))
    (ha : anchorAt (·.anchor) t a)
    (hs : slot.stksAt t a toks)
    (hq : trackList (·.qTrack) t a []) :
    ∃ t',
      (extractQProg slot decOut).Runs tt i t a () i t' a (2 * (toks M.k₁).length + 1) ∧
      (∀ x, { t' x with qTrack := (t x).qTrack } = t x) ∧
      trackList (·.qTrack) t' a ((toks M.k₁).map decOut).reverse := by
  have hlen : (toks M.k₁).reverse.length = (toks M.k₁).length := List.length_reverse
  have hR := sweepAndReturn_runs (·.anchor) (fun s => (slot.getStk M.k₁ s).isSome)
    (fun s => { s with qTrack := some (decOut ((slot.getStk M.k₁ s).getD (Tok.input false))) })
    (fun _ => rfl) tt i t a (toks M.k₁).length ha
    (fun m hm => by
      have h := trackList_get_add (hs M.k₁) m
      rw [h, List.getElem?_eq_getElem (by simp; omega)]; rfl)
    (by
      have h := trackList_get_len (hs M.k₁)
      rw [hlen] at h; simp [h])
  let t' := fun x => if a ≤ x ∧ x < a + ((toks M.k₁).length : ℤ) then
    { t x with qTrack := some (decOut ((slot.getStk M.k₁ (t x)).getD (Tok.input false))) } else t x
  refine ⟨t', hR, fun x => by dsimp only [t']; split_ifs <;> rfl, ?_⟩
  intro x
  dsimp only [t']
  by_cases hx : a ≤ x ∧ x < a + ((toks M.k₁).length : ℤ)
  · rw [if_pos hx, if_pos hx.1]
    have hidx : (x - a).toNat < (toks M.k₁).reverse.length := by simp; omega
    have hidx2 : (x - a).toNat < ((toks M.k₁).map decOut).reverse.length := by simp; omega
    have hstk := hs M.k₁ x
    rw [if_pos hx.1, List.getElem?_eq_getElem hidx] at hstk
    rw [hstk, List.getElem?_eq_getElem hidx2]
    simp only [Option.getD_some, List.getElem_reverse, List.getElem_map, List.length_map]
  · rw [if_neg hx]
    by_cases hax : a ≤ x
    · rw [if_pos hax]
      have hq0 := hq x; rw [if_pos hax] at hq0
      simp only [List.getElem?_nil] at hq0
      rw [hq0, List.getElem?_eq_none (by simp; omega)]
    · rw [if_neg hax]; have hq0 := hq x; rw [if_neg hax] at hq0; exact hq0

def clearQProg (M₁ M₂ M₃ : FinTM2) : TapeProg (Cell M₁ M₂ M₃) Unit :=
  sweepAndReturn (·.anchor) (fun s => s.qTrack.isSome) (fun s => { s with qTrack := none })

lemma clearQProg_runs (M₁ M₂ M₃ : FinTM2) (tt : List Bool) (i : ℕ) (t : ℤ → Cell M₁ M₂ M₃)
    (a : ℤ) (q : List Bool)
    (ha : anchorAt (·.anchor) t a) (hq : trackList (·.qTrack) t a q) :
    ∃ t',
      (clearQProg M₁ M₂ M₃).Runs tt i t a () i t' a (2 * q.length + 1) ∧
      (∀ x, { t' x with qTrack := (t x).qTrack } = t x) ∧
      trackList (·.qTrack) t' a [] := by
  have hR := sweepAndReturn_runs (·.anchor) (fun s : Cell M₁ M₂ M₃ => s.qTrack.isSome)
    (fun s => { s with qTrack := none }) (fun _ => rfl) tt i t a q.length ha
    (fun m hm => by rw [trackList_get_add hq m, List.getElem?_eq_getElem hm]; rfl)
    (by rw [trackList_get_len hq]; rfl)
  let t' := fun x => if a ≤ x ∧ x < a + (q.length : ℤ) then { t x with qTrack := none } else t x
  refine ⟨t', hR, fun x => by dsimp only [t']; split_ifs <;> rfl, ?_⟩
  intro x
  dsimp only [t']
  by_cases hx : a ≤ x ∧ x < a + (q.length : ℤ)
  · rw [if_pos hx]; simp
  · rw [if_neg hx]
    have hqx := hq x
    by_cases hax : a ≤ x
    · rw [if_pos hax] at hqx ⊢
      dsimp only at hqx
      rw [hqx, List.getElem?_eq_none (by omega)]; rfl
    · rw [if_neg hax] at hqx ⊢; exact hqx

lemma poly_eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

lemma bitEncode_step_reverse (n : ℕ) (q : List Bool) (b : Bool) :
    (([b, false] ++ expandBits true (bitEncode q).reverse) ++ (delimit (bitEncode n)).reverse).reverse =
      bitEncode (n, (q, b)) := by
  rw [List.reverse_eq_iff]
  have h : bitEncode (n, (q, b)) = delimit (bitEncode n) ++ (delimit (bitEncode q) ++ [b]) := rfl
  rw [h]
  simp [List.reverse_append, delimit_reverse, expandBits]

lemma bitEncode_acc_reverse (n : ℕ) (q : List Bool) :
    ((bitEncode q).reverse ++ (delimit (bitEncode n)).reverse).reverse = bitEncode (n, q) := by
  have h : bitEncode (n, q) = delimit (bitEncode n) ++ bitEncode q := rfl
  rw [h, List.reverse_append, List.reverse_reverse, List.reverse_reverse]

lemma bitEncode_step_length (n : ℕ) (q : List Bool) (b : Bool) :
    (bitEncode (n, (q, b))).length ≤ 2 * n + 6 * q.length + 3 := by
  have h : bitEncode (n, (q, b)) = delimit (bitEncode n) ++ (delimit (bitEncode q) ++ [b]) := rfl
  rw [h]
  have hn : (bitEncode n).length ≤ n := encodeNat_length_le n
  have hq : (bitEncode q).length = 3 * q.length := bitEncode_listBool_length q
  simp only [List.length_append, List.length_singleton, length_delimit]
  omega

lemma bitEncode_acc_length (n : ℕ) (q : List Bool) :
    (bitEncode (n, q)).length ≤ 2 * n + 3 * q.length + 1 := by
  have h : bitEncode (n, q) = delimit (bitEncode n) ++ bitEncode q := rfl
  rw [h]
  have hn : (bitEncode n).length ≤ n := encodeNat_length_le n
  have hq : (bitEncode q).length = 3 * q.length := bitEncode_listBool_length q
  simp only [List.length_append, length_delimit]
  omega

/- ### Phase 2 full composition -/

def phase2 {init : ℕ → List Bool}
    (cInit : TM2ComputableInPolyTime (bitEncode : ℕ → List Bool) bitEncode init)
    (M₂ M₃ : FinTM2) : TapeProg (Cell cInit.tm M₂ M₃) Unit :=
  (initNTracks cInit.tm M₂ M₃).seq fun _ =>
  ((slotInit cInit.tm M₂ M₃).simTM2 cInit.inputAlphabet).seq fun _ =>
  (extractQProg (slotInit cInit.tm M₂ M₃) (decodeOut cInit.inputAlphabet cInit.outputAlphabet)).seq fun _ =>
  (slotInit cInit.tm M₂ M₃).cleanDirty

def phase2Bound {init : ℕ → List Bool}
    (cInit : TM2ComputableInPolyTime (bitEncode : ℕ → List Bool) bitEncode init) (n : ℕ) : ℕ :=
  let T₁ := cInit.time.eval n
  let D₁ := n + T₁ * pushAlongMax cInit.tm
  (n + 1) * (12 * n + 18) + T₁ * (stmtOpsMax cInit.tm * (2 * D₁ + 3) + 1) + 4 * D₁ + 10

lemma phase2_runs {init : ℕ → List Bool}
    (cInit : TM2ComputableInPolyTime (bitEncode : ℕ → List Bool) bitEncode init)
    (M₂ M₃ : FinTM2) (tt : List Bool) (i : ℕ) (t : ℤ → Cell cInit.tm M₂ M₃) (n : ℕ)
    (ha : anchorAt (·.anchor) t 0)
    (hbin : trackList (·.nBin) t 0 (bitEncode n))
    (hnt : trackList (·.nTrack) t 0 [])
    (hq : trackList (·.qTrack) t 0 [])
    (hcur : cursorOff (·.cursor) t)
    (hs1 : (slotInit cInit.tm M₂ M₃).stksEmpty t)
    (hs2 : (slotStep cInit.tm M₂ M₃).stksEmpty t)
    (hs3 : (slotAcc cInit.tm M₂ M₃).stksEmpty t)
    (hd : dirtyOn (·.dirty) t 0 0) :
    ∃ t',
      (phase2 cInit M₂ M₃).Runs tt i t 0 () i t' 0 (phase2Bound cInit n) ∧
      anchorAt (·.anchor) t' 0 ∧
      trackList (·.nTrack) t' 0 (delimit (bitEncode n)).reverse ∧
      trackList (·.qTrack) t' 0 (bitEncode (init n)).reverse ∧
      cursorOff (·.cursor) t' ∧
      (slotStep cInit.tm M₂ M₃).stksEmpty t' ∧
      (slotAcc cInit.tm M₂ M₃).stksEmpty t' ∧
      dirtyOn (·.dirty) t' 0 0 ∧
      (∀ x, (t' x).ttTrack = (t x).ttTrack) := by
  let L₁ := (bitEncode n).length
  have hL₁ : L₁ ≤ n := encodeNat_length_le n
  rcases initNTracks_runs cInit.tm M₂ M₃ tt i t (bitEncode n) ha hbin hnt hs1 hd with
    ⟨t₁, hinitR, ha₁, hnt₁, hst₁, hd₁, hsame₁⟩
  have hq₁ : trackList (·.qTrack) t₁ 0 [] := fun x =>
    (congrArg Cell.qTrack (hsame₁ x)).trans (hq x)
  have hcur₁ : cursorOff (·.cursor) t₁ := fun x =>
    (congrArg Cell.cursor (hsame₁ x)).trans (hcur x)
  have hs2₁ : (slotStep cInit.tm M₂ M₃).stksEmpty t₁ := fun k x =>
    (congrArg (fun c => c.stkStep k) (hsame₁ x)).trans (hs2 k x)
  have hs3₁ : (slotAcc cInit.tm M₂ M₃).stksEmpty t₁ := fun k x =>
    (congrArg (fun c => c.stkAcc k) (hsame₁ x)).trans (hs3 k x)
  have htt₁ : ∀ x, (t₁ x).ttTrack = (t x).ttTrack := fun x => by
    simpa using congrArg Cell.ttTrack (hsame₁ x)
  rcases TM2Slot.simTM2_runs cInit (slotInit cInit.tm M₂ M₃) n tt i t₁ 0 ha₁ hst₁ hd₁ with
    ⟨t₂, toks₂, D₂, hsimR, ha₂, hst₂, hd₂, hD₂le, hD₂stk, hmap₂, hrel₂⟩
  have hnt₂ : trackList (·.nTrack) t₂ 0 (delimit (bitEncode n)).reverse := fun x =>
    ((hrel₂ x).preserves (·.nTrack) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hnt₁ x)
  have hq₂ : trackList (·.qTrack) t₂ 0 [] := fun x =>
    ((hrel₂ x).preserves (·.qTrack) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hq₁ x)
  have hcur₂ : cursorOff (·.cursor) t₂ := fun x =>
    ((hrel₂ x).preserves (·.cursor) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hcur₁ x)
  have hs2₂ : (slotStep cInit.tm M₂ M₃).stksEmpty t₂ := fun k x =>
    ((hrel₂ x).preserves (fun c => c.stkStep k) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hs2₁ k x)
  have hs3₂ : (slotAcc cInit.tm M₂ M₃).stksEmpty t₂ := fun k x =>
    ((hrel₂ x).preserves (fun c => c.stkAcc k) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hs3₁ k x)
  have htt₂ : ∀ x, (t₂ x).ttTrack = (t x).ttTrack := fun x =>
    ((hrel₂ x).preserves (·.ttTrack) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (htt₁ x)
  rcases extractQProg_runs (slotInit cInit.tm M₂ M₃) (decodeOut cInit.inputAlphabet cInit.outputAlphabet)
      tt i t₂ 0 toks₂ ha₂ hst₂ hq₂ with ⟨t₃, hexR, hsame₃, hq₃⟩
  rw [hmap₂] at hq₃
  have ha₃ : anchorAt (·.anchor) t₃ 0 := fun x => (congrArg Cell.anchor (hsame₃ x)).trans (ha₂ x)
  have hnt₃ : trackList (·.nTrack) t₃ 0 (delimit (bitEncode n)).reverse := fun x =>
    (congrArg Cell.nTrack (hsame₃ x)).trans (hnt₂ x)
  have hcur₃ : cursorOff (·.cursor) t₃ := fun x => (congrArg Cell.cursor (hsame₃ x)).trans (hcur₂ x)
  have hst₃ : (slotInit cInit.tm M₂ M₃).stksAt t₃ 0 toks₂ := fun k x =>
    (congrArg (fun c => c.stkInit k) (hsame₃ x)).trans (hst₂ k x)
  have hs2₃ : (slotStep cInit.tm M₂ M₃).stksEmpty t₃ := fun k x =>
    (congrArg (fun c => c.stkStep k) (hsame₃ x)).trans (hs2₂ k x)
  have hs3₃ : (slotAcc cInit.tm M₂ M₃).stksEmpty t₃ := fun k x =>
    (congrArg (fun c => c.stkAcc k) (hsame₃ x)).trans (hs3₂ k x)
  have hd₃ : dirtyOn (·.dirty) t₃ 0 D₂ := fun x => (congrArg Cell.dirty (hsame₃ x)).trans (hd₂ x)
  have htt₃ : ∀ x, (t₃ x).ttTrack = (t x).ttTrack := fun x => (congrArg Cell.ttTrack (hsame₃ x)).trans (htt₂ x)
  rcases (slotInit cInit.tm M₂ M₃).cleanDirty_runs tt i t₃ 0 toks₂ D₂ ha₃ hst₃ hd₃ hD₂stk with
    ⟨t₄, hclR, ha₄, _, hd₄, hrel₄⟩
  have hnt₄ : trackList (·.nTrack) t₄ 0 (delimit (bitEncode n)).reverse := fun x =>
    ((hrel₄ x).preserves (·.nTrack) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hnt₃ x)
  have hq₄ : trackList (·.qTrack) t₄ 0 (bitEncode (init n)).reverse := fun x =>
    ((hrel₄ x).preserves (·.qTrack) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hq₃ x)
  have hcur₄ : cursorOff (·.cursor) t₄ := fun x =>
    ((hrel₄ x).preserves (·.cursor) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hcur₃ x)
  have hs2₄ : (slotStep cInit.tm M₂ M₃).stksEmpty t₄ := fun k x =>
    ((hrel₄ x).preserves (fun c => c.stkStep k) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hs2₃ k x)
  have hs3₄ : (slotAcc cInit.tm M₂ M₃).stksEmpty t₄ := fun k x =>
    ((hrel₄ x).preserves (fun c => c.stkAcc k) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hs3₃ k x)
  have htt₄ : ∀ x, (t₄ x).ttTrack = (t x).ttTrack := fun x =>
    ((hrel₄ x).preserves (·.ttTrack) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (htt₃ x)
  have h34 := TapeProg.seq_runs (P₂ := fun _ => (slotInit cInit.tm M₂ M₃).cleanDirty) hexR hclR
  have h234 := TapeProg.seq_runs
    (P₂ := fun _ => (extractQProg (slotInit cInit.tm M₂ M₃) (decodeOut cInit.inputAlphabet cInit.outputAlphabet)).seq
      fun _ => (slotInit cInit.tm M₂ M₃).cleanDirty) hsimR h34
  have htot := TapeProg.seq_runs
    (P₂ := fun _ => ((slotInit cInit.tm M₂ M₃).simTM2 cInit.inputAlphabet).seq fun _ =>
      (extractQProg (slotInit cInit.tm M₂ M₃) (decodeOut cInit.inputAlphabet cInit.outputAlphabet)).seq
        fun _ => (slotInit cInit.tm M₂ M₃).cleanDirty) hinitR h234
  have hT₁ : cInit.time.eval L₁ ≤ cInit.time.eval n := poly_eval_mono cInit.time hL₁
  have hD₁ : D₂ ≤ n + cInit.time.eval n * pushAlongMax cInit.tm := by
    calc D₂ ≤ L₁ + cInit.time.eval L₁ * pushAlongMax cInit.tm := hD₂le
      _ ≤ n + cInit.time.eval n * pushAlongMax cInit.tm := by gcongr
  have htok₁ : (toks₂ cInit.tm.k₁).length ≤ n + cInit.time.eval n * pushAlongMax cInit.tm :=
    (hD₂stk cInit.tm.k₁).trans hD₁
  have hinit_le : (L₁ + 1) * (12 * L₁ + 18) ≤ (n + 1) * (12 * n + 18) := by nlinarith
  have hsim_le : cInit.time.eval L₁ *
      (stmtOpsMax cInit.tm * (2 * (L₁ + cInit.time.eval L₁ * pushAlongMax cInit.tm) + 3) + 1) ≤
      cInit.time.eval n *
      (stmtOpsMax cInit.tm * (2 * (n + cInit.time.eval n * pushAlongMax cInit.tm) + 3) + 1) := by
    gcongr
  refine ⟨t₄, htot.mono ?_, ha₄, hnt₄, hq₄, hcur₄, hs2₄, hs3₄, hd₄, htt₄⟩
  dsimp only [phase2Bound, L₁] at hinit_le hsim_le ⊢
  omega

/- ### Phase 3: Advance anchor, shift tracks, and iterate streaming updates -/

def advanceAnchor (M₁ M₂ M₃ : FinTM2) : TapeProg (Cell M₁ M₂ M₃) Unit :=
  (TapeProg.act (fun _ sym => ((), false, { sym with anchor := false }, Dir.R))).seq fun _ =>
    TapeProg.act (fun _ sym => ((), false, { sym with anchor := true }, Dir.S))

lemma advanceAnchor_runs (M₁ M₂ M₃ : FinTM2) (tt : List Bool) (i : ℕ)
    (t : ℤ → Cell M₁ M₂ M₃) (a : ℤ) (ha : anchorAt (·.anchor) t a) :
    ∃ t',
      (advanceAnchor M₁ M₂ M₃).Runs tt i t a () i t' (a + 1) 3 ∧
      anchorAt (·.anchor) t' (a + 1) ∧
      (∀ x, { t' x with anchor := (t x).anchor } = t x) := by
  let t₁ := Function.update t a { t a with anchor := false }
  let t₂ := Function.update t₁ (a + 1) { t₁ (a + 1) with anchor := true }
  have h1 : (TapeProg.act (fun _ sym => ((), false, { sym with anchor := false }, Dir.R))).Runs
      tt i t a () i t₁ (a + 1) 1 := by
    simpa [t₁, Dir.delta] using
      TapeProg.act_runs (fun (_ : Option Bool) (sym : Cell M₁ M₂ M₃) =>
        ((), false, { sym with anchor := false }, Dir.R)) tt i t a
  have h2 : (TapeProg.act (fun _ sym => ((), false, { sym with anchor := true }, Dir.S))).Runs
      tt i t₁ (a + 1) () i t₂ (a + 1) 1 := by
    simpa [t₂, Dir.delta] using
      TapeProg.act_runs (fun (_ : Option Bool) (sym : Cell M₁ M₂ M₃) =>
        ((), false, { sym with anchor := true }, Dir.S)) tt i t₁ (a + 1)
  refine ⟨t₂, (TapeProg.seq_runs h1 h2).mono (by omega), ?_, ?_⟩
  · intro x
    dsimp only [t₂, t₁]
    by_cases hx1 : x = a + 1
    · subst hx1; rw [Function.update_self]; simp
    · rw [Function.update_of_ne hx1]
      by_cases hx0 : x = a
      · subst hx0; rw [Function.update_self]; simp [hx1]
      · rw [Function.update_of_ne hx0]
        have hax := ha x; simp [hx0] at hax; simp [hx1, hax]
  · intro x
    dsimp only [t₂, t₁]
    by_cases hx1 : x = a + 1
    · subst hx1; rw [Function.update_self, Function.update_of_ne (by omega : a + 1 ≠ a)]
    · rw [Function.update_of_ne hx1]
      by_cases hx0 : x = a
      · subst hx0; rw [Function.update_self]
      · rw [Function.update_of_ne hx0]

lemma shiftRight_trackList {α : Type} (get : α → Option Bool) (set : Option Bool → α → α)
    (hGetS : ∀ v s, get (set v s) = v)
    (t : ℤ → α) (a : ℤ) (l : List Bool) (hl : trackList get t a l) :
    trackList get (fun x =>
      if a ≤ x ∧ x ≤ a + (l.length : ℤ) then
        set (if x = a then none else l[(x - a - 1).toNat]?) (t x)
      else t x) (a + 1) l := by
  intro x
  dsimp only
  by_cases hax : a + 1 ≤ x
  · rw [if_pos hax]
    by_cases hle : x ≤ a + (l.length : ℤ)
    · have hcond : a ≤ x ∧ x ≤ a + (l.length : ℤ) := ⟨by omega, hle⟩
      have hne : x ≠ a := by omega
      rw [if_pos hcond, hGetS, if_neg hne]
      have hidx : (x - a - 1).toNat = (x - (a + 1)).toNat := by congr 1; omega
      rw [hidx]
    · have hcond : ¬ (a ≤ x ∧ x ≤ a + (l.length : ℤ)) := by omega
      rw [if_neg hcond, hl x, if_pos (by omega : a ≤ x)]
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rw [if_neg hax]
    by_cases hxa : x = a
    · rw [hxa]
      have hcond : a ≤ a ∧ a ≤ a + (l.length : ℤ) := ⟨le_rfl, by omega⟩
      rw [if_pos hcond, hGetS, if_pos rfl]
    · have hcond : ¬ (a ≤ x ∧ x ≤ a + (l.length : ℤ)) := by omega
      rw [if_neg hcond, hl x, if_neg (by omega : ¬ (a ≤ x))]

def phase3Body {step : ℕ × List Bool × Bool → List Bool}
    (M₁ : FinTM2)
    (cStep : TM2ComputableInPolyTime (bitEncode : ℕ × List Bool × Bool → List Bool) bitEncode step)
    (M₃ : FinTM2) : TapeProg (Cell M₁ cStep.tm M₃) (Unit ⊕ Unit) :=
  (TapeProg.inspect fun _ sym => sym.ttTrack).seq fun
    | none => TapeProg.ret (Sum.inr ())
    | some b =>
        ((slotStep M₁ cStep.tm M₃).pushStk cStep.tm.k₀ (Tok.input b)).seq fun _ =>
        ((slotStep M₁ cStep.tm M₃).pushStk cStep.tm.k₀ (Tok.input false)).seq fun _ =>
        (loadTrackProg (slotStep M₁ cStep.tm M₃) (·.cursor) (fun d s => { s with cursor := d }) (·.qTrack) true).seq fun _ =>
        (loadTrackProg (slotStep M₁ cStep.tm M₃) (·.cursor) (fun d s => { s with cursor := d }) (·.nTrack) false).seq fun _ =>
        ((slotStep M₁ cStep.tm M₃).simTM2 cStep.inputAlphabet).seq fun _ =>
        (clearQProg M₁ cStep.tm M₃).seq fun _ =>
        (extractQProg (slotStep M₁ cStep.tm M₃) (decodeOut cStep.inputAlphabet cStep.outputAlphabet)).seq fun _ =>
        (slotStep M₁ cStep.tm M₃).cleanDirty.seq fun _ =>
        (shiftRightProg (·.anchor) (·.nTrack) (fun v s => { s with nTrack := v })).seq fun _ =>
        (shiftRightProg (·.anchor) (·.qTrack) (fun v s => { s with qTrack := v })).seq fun _ =>
        (advanceAnchor M₁ cStep.tm M₃).mapOut fun _ => Sum.inl ()

def phase3 {step : ℕ × List Bool × Bool → List Bool}
    (M₁ : FinTM2)
    (cStep : TM2ComputableInPolyTime (bitEncode : ℕ × List Bool × Bool → List Bool) bitEncode step)
    (M₃ : FinTM2) : TapeProg (Cell M₁ cStep.tm M₃) Unit :=
  TapeProg.loop (S₀ := Unit) (fun _ => phase3Body M₁ cStep M₃) ()

def phase3IterBound {step : ℕ × List Bool × Bool → List Bool}
    (cStep : TM2ComputableInPolyTime (bitEncode : ℕ × List Bool × Bool → List Bool) bitEncode step)
    (n B : ℕ) : ℕ :=
  let Lmax := 2 * n + 6 * B + 3
  let T₂ := cStep.time.eval Lmax
  let Dmax := Lmax + T₂ * pushAlongMax cStep.tm
  40 * (Lmax + 1) ^ 2 + T₂ * (stmtOpsMax cStep.tm * (2 * Dmax + 3) + 1) + 4 * Dmax + 80

lemma phase3Body_runs_step {step : ℕ × List Bool × Bool → List Bool}
    (M₁ : FinTM2)
    (cStep : TM2ComputableInPolyTime (bitEncode : ℕ × List Bool × Bool → List Bool) bitEncode step)
    (M₃ : FinTM2) (tt : List Bool) (i : ℕ) (t : ℤ → Cell M₁ cStep.tm M₃)
    (a : ℤ) (n B : ℕ) (q : List Bool) (b : Bool)
    (hb : (t a).ttTrack = some b)
    (hqB : q.length ≤ B)
    (hq'B : (step (n, q, b)).length ≤ B)
    (ha : anchorAt (·.anchor) t a)
    (hnt : trackList (·.nTrack) t a (delimit (bitEncode n)).reverse)
    (hq : trackList (·.qTrack) t a (bitEncode q).reverse)
    (hcur : cursorOff (·.cursor) t)
    (hs2 : (slotStep M₁ cStep.tm M₃).stksEmpty t)
    (hs3 : (slotAcc M₁ cStep.tm M₃).stksEmpty t)
    (hd : dirtyOn (·.dirty) t a 0) :
    ∃ t',
      (phase3Body M₁ cStep M₃).Runs tt i t a (Sum.inl ()) i t' (a + 1) (phase3IterBound cStep n B) ∧
      anchorAt (·.anchor) t' (a + 1) ∧
      trackList (·.nTrack) t' (a + 1) (delimit (bitEncode n)).reverse ∧
      trackList (·.qTrack) t' (a + 1) (bitEncode (step (n, q, b))).reverse ∧
      cursorOff (·.cursor) t' ∧
      (slotStep M₁ cStep.tm M₃).stksEmpty t' ∧
      (slotAcc M₁ cStep.tm M₃).stksEmpty t' ∧
      dirtyOn (·.dirty) t' (a + 1) 0 ∧
      (∀ x, (t' x).ttTrack = (t x).ttTrack) := by
  let slot := slotStep M₁ cStep.tm M₃
  let setCur : Bool → Cell M₁ cStep.tm M₃ → Cell M₁ cStep.tm M₃ := fun d s => { s with cursor := d }
  let Lmax := 2 * n + 6 * B + 3
  let T₂ := cStep.time.eval Lmax
  let Dmax := Lmax + T₂ * pushAlongMax cStep.tm
  have hlenN : (delimit (bitEncode n)).reverse.length ≤ 2 * n + 1 := by
    have : (bitEncode n).length ≤ n := encodeNat_length_le n; simp [length_delimit]; omega
  have hlenQ : (bitEncode q).reverse.length ≤ 3 * B := by
    rw [List.length_reverse, bitEncode_listBool_length]; omega
  have hlenQ' : (bitEncode (step (n, q, b))).reverse.length ≤ 3 * B := by
    rw [List.length_reverse, bitEncode_listBool_length]; omega
  -- 0. inspect ttTrack
  have hinsp : (TapeProg.inspect fun _ sym => sym.ttTrack).Runs tt i t a (some b) i t a 0 := by
    simpa [hb] using TapeProg.inspect_runs (fun (_ : Option Bool) (sym : Cell M₁ cStep.tm M₃) => sym.ttTrack) tt i t a
  -- 1. push b
  have hs_empty : slot.stksAt t a (fun _ => []) := fun k x => by
    simp only [List.reverse_nil, List.getElem?_nil, ite_self]; exact hs2 k x
  rcases slot.pushStk_runs cStep.tm.k₀ (Tok.input b) tt i t a (fun _ => []) 0 ha hs_empty hd (fun _ => by simp) with
    ⟨t₁, hpush1, ha₁, hs₁, hd₁, hrel₁⟩
  have hs₁' : slot.stksAt t₁ a (fun k => if k = cStep.tm.k₀ then ([b] : List Bool).reverse.map Tok.input else []) := by
    intro k; by_cases hk : k = cStep.tm.k₀
    · subst hk; simpa [Function.update_self] using hs₁ cStep.tm.k₀
    · simpa [Function.update_of_ne hk, hk] using hs₁ k
  have hd₁' : dirtyOn slot.getDirty t₁ a ([b] : List Bool).length := by
    simpa using hd₁
  -- 2. push false
  rcases slot.pushStk_runs cStep.tm.k₀ (Tok.input false) tt i t₁ a _ 1 ha₁ hs₁' hd₁'
      (fun k => by split_ifs <;> simp) with ⟨t₂, hpush2, ha₂, hs₂, hd₂, hrel₂⟩
  have hrel₁₂ : ∀ x, slot.Rel (t x) (t₂ x) := fun x => (hrel₁ x).trans (hrel₂ x)
  have hs₂' : slot.stksAt t₂ a (fun k => if k = cStep.tm.k₀ then ([b, false] : List Bool).reverse.map Tok.input else []) := by
    intro k; by_cases hk : k = cStep.tm.k₀
    · subst hk; simpa [Function.update_self] using hs₂ cStep.tm.k₀
    · simpa [Function.update_of_ne hk, hk] using hs₂ k
  have hd₂' : dirtyOn slot.getDirty t₂ a ([b, false] : List Bool).length := by
    simpa using hd₂
  have hq₂ : trackList (·.qTrack) t₂ a (bitEncode q).reverse := fun x =>
    ((hrel₁₂ x).preserves Cell.qTrack (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hq x)
  have hnt₂ : trackList (·.nTrack) t₂ a (delimit (bitEncode n)).reverse := fun x =>
    ((hrel₁₂ x).preserves Cell.nTrack (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hnt x)
  have hcur₂ : cursorOff (·.cursor) t₂ := fun x =>
    ((hrel₁₂ x).preserves Cell.cursor (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hcur x)
  have hs3₂ : (slotAcc M₁ cStep.tm M₃).stksEmpty t₂ := fun k x =>
    ((hrel₁₂ x).preserves (fun c => c.stkAcc k) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hs3 k x)
  have htt₂ : ∀ x, (t₂ x).ttTrack = (t x).ttTrack := fun x =>
    ((hrel₁₂ x).preserves Cell.ttTrack (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl))
  -- 3. loadTrackProg on qTrack with delim = true
  rcases loadTrackProg_runs slot (·.cursor) setCur (·.qTrack) true
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      tt i t₂ a (bitEncode q).reverse [b, false] ha₂ hq₂ hcur₂ hs₂' hd₂' with
    ⟨t₃, hloadQ, ha₃, hq₃, hcur₃, hs₃, hd₃, hrel₃⟩
  have hnt₃ : trackList (·.nTrack) t₃ a (delimit (bitEncode n)).reverse := fun x =>
    (LoadRel.preserves (slot := slot) (setCursor := setCur) Cell.nTrack
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (hrel₃ x)).trans (hnt₂ x)
  have hs3₃ : (slotAcc M₁ cStep.tm M₃).stksEmpty t₃ := fun k x =>
    (LoadRel.preserves (slot := slot) (setCursor := setCur) (fun c => c.stkAcc k)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (hrel₃ x)).trans (hs3₂ k x)
  have htt₃ : ∀ x, (t₃ x).ttTrack = (t x).ttTrack := fun x =>
    (LoadRel.preserves (slot := slot) (setCursor := setCur) Cell.ttTrack
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (hrel₃ x)).trans (htt₂ x)
  have hd₃' : dirtyOn slot.getDirty t₃ a ([b, false] ++ expandBits true (bitEncode q).reverse).length := by
    have hlen3 : ([b, false] : List Bool).length + (expandBits true (bitEncode q).reverse).length =
        ([b, false] ++ expandBits true (bitEncode q).reverse).length := (List.length_append).symm
    rwa [hlen3] at hd₃
  -- 4. loadTrackProg on nTrack with delim = false
  rcases loadTrackProg_runs slot (·.cursor) setCur (·.nTrack) false
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      tt i t₃ a (delimit (bitEncode n)).reverse ([b, false] ++ expandBits true (bitEncode q).reverse)
      ha₃ hnt₃ hcur₃ hs₃ hd₃' with
    ⟨t₄, hloadN, ha₄, hnt₄, hcur₄, hs₄, hd₄, hrel₄⟩
  have hq₄ : trackList (·.qTrack) t₄ a (bitEncode q).reverse := fun x =>
    (LoadRel.preserves (slot := slot) (setCursor := setCur) Cell.qTrack
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (hrel₄ x)).trans (hq₃ x)
  have hs3₄ : (slotAcc M₁ cStep.tm M₃).stksEmpty t₄ := fun k x =>
    (LoadRel.preserves (slot := slot) (setCursor := setCur) (fun c => c.stkAcc k)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (hrel₄ x)).trans (hs3₃ k x)
  have htt₄ : ∀ x, (t₄ x).ttTrack = (t x).ttTrack := fun x =>
    (LoadRel.preserves (slot := slot) (setCursor := setCur) Cell.ttTrack
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (hrel₄ x)).trans (htt₃ x)
  have hrevEq : (([b, false] ++ expandBits true (bitEncode q).reverse) ++
      expandBits false (delimit (bitEncode n)).reverse).reverse = bitEncode (n, (q, b)) := by
    simpa [expandBits] using bitEncode_step_reverse n q b
  have hs₄' : slot.stksAt t₄ a (fun k => if k = cStep.tm.k₀ then (bitEncode (n, (q, b))).map Tok.input else []) := by
    rwa [hrevEq] at hs₄
  have hd₄' : dirtyOn slot.getDirty t₄ a (bitEncode (n, (q, b))).length := by
    have hlenEq : ([b, false] ++ expandBits true (bitEncode q).reverse).length +
        (expandBits false (delimit (bitEncode n)).reverse).length = (bitEncode (n, (q, b))).length := by
      rw [← List.length_append, ← List.length_reverse, hrevEq]
    rwa [hlenEq] at hd₄
  -- 5. simTM2 cStep
  rcases TM2Slot.simTM2_runs cStep slot (n, (q, b)) tt i t₄ a ha₄ hs₄' hd₄' with
    ⟨t₅, toks₅, D₅, hsimR, ha₅, hs₅, hd₅, hD₅le, hD₅stk, hmap₅, hrel₅⟩
  have hnt₅ : trackList (·.nTrack) t₅ a (delimit (bitEncode n)).reverse := fun x =>
    ((hrel₅ x).preserves Cell.nTrack (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hnt₄ x)
  have hq₅ : trackList (·.qTrack) t₅ a (bitEncode q).reverse := fun x =>
    ((hrel₅ x).preserves Cell.qTrack (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hq₄ x)
  have hcur₅ : cursorOff (·.cursor) t₅ := fun x =>
    ((hrel₅ x).preserves Cell.cursor (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hcur₄ x)
  have hs3₅ : (slotAcc M₁ cStep.tm M₃).stksEmpty t₅ := fun k x =>
    ((hrel₅ x).preserves (fun c => c.stkAcc k) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hs3₄ k x)
  have htt₅ : ∀ x, (t₅ x).ttTrack = (t x).ttTrack := fun x =>
    ((hrel₅ x).preserves Cell.ttTrack (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (htt₄ x)
  -- 6. clearQProg
  rcases clearQProg_runs M₁ cStep.tm M₃ tt i t₅ a (bitEncode q).reverse ha₅ hq₅ with
    ⟨t₆, hclrQ, hsame₆, hq₆⟩
  have ha₆ : anchorAt (·.anchor) t₆ a := fun x => (congrArg Cell.anchor (hsame₆ x)).trans (ha₅ x)
  have hnt₆ : trackList (·.nTrack) t₆ a (delimit (bitEncode n)).reverse := fun x =>
    (congrArg Cell.nTrack (hsame₆ x)).trans (hnt₅ x)
  have hcur₆ : cursorOff (·.cursor) t₆ := fun x => (congrArg Cell.cursor (hsame₆ x)).trans (hcur₅ x)
  have hs₆ : slot.stksAt t₆ a toks₅ := fun k x => (congrArg (fun c => c.stkStep k) (hsame₆ x)).trans (hs₅ k x)
  have hs3₆ : (slotAcc M₁ cStep.tm M₃).stksEmpty t₆ := fun k x =>
    (congrArg (fun c => c.stkAcc k) (hsame₆ x)).trans (hs3₅ k x)
  have hd₆ : dirtyOn slot.getDirty t₆ a D₅ := fun x => (congrArg Cell.dirty (hsame₆ x)).trans (hd₅ x)
  have htt₆ : ∀ x, (t₆ x).ttTrack = (t x).ttTrack := fun x => (congrArg Cell.ttTrack (hsame₆ x)).trans (htt₅ x)
  -- 7. extractQProg
  rcases extractQProg_runs slot (decodeOut cStep.inputAlphabet cStep.outputAlphabet)
      tt i t₆ a toks₅ ha₆ hs₆ hq₆ with ⟨t₇, hexQ, hsame₇, hq₇⟩
  rw [hmap₅] at hq₇
  have ha₇ : anchorAt (·.anchor) t₇ a := fun x => (congrArg Cell.anchor (hsame₇ x)).trans (ha₆ x)
  have hnt₇ : trackList (·.nTrack) t₇ a (delimit (bitEncode n)).reverse := fun x =>
    (congrArg Cell.nTrack (hsame₇ x)).trans (hnt₆ x)
  have hcur₇ : cursorOff (·.cursor) t₇ := fun x => (congrArg Cell.cursor (hsame₇ x)).trans (hcur₆ x)
  have hs₇ : slot.stksAt t₇ a toks₅ := fun k x => (congrArg (fun c => c.stkStep k) (hsame₇ x)).trans (hs₆ k x)
  have hs3₇ : (slotAcc M₁ cStep.tm M₃).stksEmpty t₇ := fun k x =>
    (congrArg (fun c => c.stkAcc k) (hsame₇ x)).trans (hs3₆ k x)
  have hd₇ : dirtyOn slot.getDirty t₇ a D₅ := fun x => (congrArg Cell.dirty (hsame₇ x)).trans (hd₆ x)
  have htt₇ : ∀ x, (t₇ x).ttTrack = (t x).ttTrack := fun x => (congrArg Cell.ttTrack (hsame₇ x)).trans (htt₆ x)
  -- 8. cleanDirty
  rcases slot.cleanDirty_runs tt i t₇ a toks₅ D₅ ha₇ hs₇ hd₇ hD₅stk with
    ⟨t₈, hclD, ha₈, hs₈, hd₈, hrel₈⟩
  have hnt₈ : trackList (·.nTrack) t₈ a (delimit (bitEncode n)).reverse := fun x =>
    ((hrel₈ x).preserves Cell.nTrack (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hnt₇ x)
  have hq₈ : trackList (·.qTrack) t₈ a (bitEncode (step (n, q, b))).reverse := fun x =>
    ((hrel₈ x).preserves Cell.qTrack (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hq₇ x)
  have hcur₈ : cursorOff (·.cursor) t₈ := fun x =>
    ((hrel₈ x).preserves Cell.cursor (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hcur₇ x)
  have hs3₈ : (slotAcc M₁ cStep.tm M₃).stksEmpty t₈ := fun k x =>
    ((hrel₈ x).preserves (fun c => c.stkAcc k) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (hs3₇ k x)
  have htt₈ : ∀ x, (t₈ x).ttTrack = (t x).ttTrack := fun x =>
    ((hrel₈ x).preserves Cell.ttTrack (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).trans (htt₇ x)
  -- 9. shiftRightProg nTrack
  let t₉ := fun x =>
    if a ≤ x ∧ x ≤ a + ((delimit (bitEncode n)).reverse.length : ℤ) then
      { t₈ x with nTrack := if x = a then none else (delimit (bitEncode n)).reverse[(x - a - 1).toNat]? }
    else t₈ x
  have hshN : (shiftRightProg (·.anchor) (·.nTrack) (fun v s => { s with nTrack := v })).Runs
      tt i t₈ a () i t₉ a (2 * (delimit (bitEncode n)).reverse.length + 2) :=
    shiftRightProg_runs (·.anchor) (·.nTrack) (fun v s => { s with nTrack := v })
      (fun _ _ => rfl) tt i t₈ a (delimit (bitEncode n)).reverse ha₈ hnt₈
  have hsame₉ : ∀ x, { t₉ x with nTrack := (t₈ x).nTrack } = t₈ x := fun x => by
    dsimp only [t₉]; split_ifs <;> rfl
  have ha₉ : anchorAt (·.anchor) t₉ a := fun x => (congrArg Cell.anchor (hsame₉ x)).trans (ha₈ x)
  have hnt₉ : trackList (·.nTrack) t₉ (a + 1) (delimit (bitEncode n)).reverse :=
    shiftRight_trackList (·.nTrack) (fun v s => { s with nTrack := v }) (fun _ _ => rfl)
      t₈ a (delimit (bitEncode n)).reverse hnt₈
  have hq₉ : trackList (·.qTrack) t₉ a (bitEncode (step (n, q, b))).reverse := fun x =>
    (congrArg Cell.qTrack (hsame₉ x)).trans (hq₈ x)
  have hcur₉ : cursorOff (·.cursor) t₉ := fun x => (congrArg Cell.cursor (hsame₉ x)).trans (hcur₈ x)
  have hs₉ : slot.stksEmpty t₉ := fun k x => (congrArg (fun c => c.stkStep k) (hsame₉ x)).trans (hs₈ k x)
  have hs3₉ : (slotAcc M₁ cStep.tm M₃).stksEmpty t₉ := fun k x =>
    (congrArg (fun c => c.stkAcc k) (hsame₉ x)).trans (hs3₈ k x)
  have hd₉ : dirtyOn (·.dirty) t₉ a 0 := fun x => (congrArg Cell.dirty (hsame₉ x)).trans (hd₈ x)
  have htt₉ : ∀ x, (t₉ x).ttTrack = (t x).ttTrack := fun x => (congrArg Cell.ttTrack (hsame₉ x)).trans (htt₈ x)
  -- 10. shiftRightProg qTrack
  let t₁₀ := fun x =>
    if a ≤ x ∧ x ≤ a + ((bitEncode (step (n, q, b))).reverse.length : ℤ) then
      { t₉ x with qTrack := if x = a then none else (bitEncode (step (n, q, b))).reverse[(x - a - 1).toNat]? }
    else t₉ x
  have hshQ : (shiftRightProg (·.anchor) (·.qTrack) (fun v s => { s with qTrack := v })).Runs
      tt i t₉ a () i t₁₀ a (2 * (bitEncode (step (n, q, b))).reverse.length + 2) :=
    shiftRightProg_runs (·.anchor) (·.qTrack) (fun v s => { s with qTrack := v })
      (fun _ _ => rfl) tt i t₉ a (bitEncode (step (n, q, b))).reverse ha₉ hq₉
  have hsame₁₀ : ∀ x, { t₁₀ x with qTrack := (t₉ x).qTrack } = t₉ x := fun x => by
    dsimp only [t₁₀]; split_ifs <;> rfl
  have ha₁₀ : anchorAt (·.anchor) t₁₀ a := fun x => (congrArg Cell.anchor (hsame₁₀ x)).trans (ha₉ x)
  have hnt₁₀ : trackList (·.nTrack) t₁₀ (a + 1) (delimit (bitEncode n)).reverse := fun x =>
    (congrArg Cell.nTrack (hsame₁₀ x)).trans (hnt₉ x)
  have hq₁₀ : trackList (·.qTrack) t₁₀ (a + 1) (bitEncode (step (n, q, b))).reverse :=
    shiftRight_trackList (·.qTrack) (fun v s => { s with qTrack := v }) (fun _ _ => rfl)
      t₉ a (bitEncode (step (n, q, b))).reverse hq₉
  have hcur₁₀ : cursorOff (·.cursor) t₁₀ := fun x => (congrArg Cell.cursor (hsame₁₀ x)).trans (hcur₉ x)
  have hs₁₀ : slot.stksEmpty t₁₀ := fun k x => (congrArg (fun c => c.stkStep k) (hsame₁₀ x)).trans (hs₉ k x)
  have hs3₁₀ : (slotAcc M₁ cStep.tm M₃).stksEmpty t₁₀ := fun k x =>
    (congrArg (fun c => c.stkAcc k) (hsame₁₀ x)).trans (hs3₉ k x)
  have hd₁₀ : dirtyOn (·.dirty) t₁₀ a 0 := fun x => (congrArg Cell.dirty (hsame₁₀ x)).trans (hd₉ x)
  have htt₁₀ : ∀ x, (t₁₀ x).ttTrack = (t x).ttTrack := fun x => (congrArg Cell.ttTrack (hsame₁₀ x)).trans (htt₉ x)
  -- 11. advanceAnchor
  rcases advanceAnchor_runs M₁ cStep.tm M₃ tt i t₁₀ a ha₁₀ with ⟨t₁₁, hadv, ha₁₁, hsame₁₁⟩
  have hnt₁₁ : trackList (·.nTrack) t₁₁ (a + 1) (delimit (bitEncode n)).reverse := fun x =>
    (congrArg Cell.nTrack (hsame₁₁ x)).trans (hnt₁₀ x)
  have hq₁₁ : trackList (·.qTrack) t₁₁ (a + 1) (bitEncode (step (n, q, b))).reverse := fun x =>
    (congrArg Cell.qTrack (hsame₁₁ x)).trans (hq₁₀ x)
  have hcur₁₁ : cursorOff (·.cursor) t₁₁ := fun x => (congrArg Cell.cursor (hsame₁₁ x)).trans (hcur₁₀ x)
  have hs₁₁ : slot.stksEmpty t₁₁ := fun k x => (congrArg (fun c => c.stkStep k) (hsame₁₁ x)).trans (hs₁₀ k x)
  have hs3₁₁ : (slotAcc M₁ cStep.tm M₃).stksEmpty t₁₁ := fun k x =>
    (congrArg (fun c => c.stkAcc k) (hsame₁₁ x)).trans (hs3₁₀ k x)
  have hd₁₁ : dirtyOn (·.dirty) t₁₁ (a + 1) 0 := fun x => by
    have h0 := (congrArg Cell.dirty (hsame₁₁ x)).trans (hd₁₀ x)
    dsimp only at h0 ⊢
    rw [h0]
    by_cases hx : a ≤ x <;> by_cases hx1 : a + 1 ≤ x <;> simp [hx, hx1] <;> omega
  have htt₁₁ : ∀ x, (t₁₁ x).ttTrack = (t x).ttTrack := fun x => (congrArg Cell.ttTrack (hsame₁₁ x)).trans (htt₁₀ x)
  -- Compose all 12 stages
  let p11 := (advanceAnchor M₁ cStep.tm M₃).mapOut fun _ => (Sum.inl () : Unit ⊕ Unit)
  let p10 := (shiftRightProg (·.anchor) (·.qTrack) (fun v s => { s with qTrack := v })).seq fun _ => p11
  let p9 := (shiftRightProg (·.anchor) (·.nTrack) (fun v s => { s with nTrack := v })).seq fun _ => p10
  let p8 := slot.cleanDirty.seq fun _ => p9
  let p7 := (extractQProg slot (decodeOut cStep.inputAlphabet cStep.outputAlphabet)).seq fun _ => p8
  let p6 := (clearQProg M₁ cStep.tm M₃).seq fun _ => p7
  let p5 := (slot.simTM2 cStep.inputAlphabet).seq fun _ => p6
  let p4 := (loadTrackProg slot (·.cursor) setCur (·.nTrack) false).seq fun _ => p5
  let p3 := (loadTrackProg slot (·.cursor) setCur (·.qTrack) true).seq fun _ => p4
  let p2 := (slot.pushStk cStep.tm.k₀ (Tok.input false)).seq fun _ => p3
  let bodyCont : Option Bool → TapeProg (Cell M₁ cStep.tm M₃) (Unit ⊕ Unit) := fun
    | none => TapeProg.ret (Sum.inr ())
    | some b₀ => (slot.pushStk cStep.tm.k₀ (Tok.input b₀)).seq fun _ => p2
  have h11 := TapeProg.mapOut_runs (fun _ => (Sum.inl () : Unit ⊕ Unit)) hadv
  have h10 := TapeProg.seq_runs (P₂ := fun _ => p11) hshQ h11
  have h9 := TapeProg.seq_runs (P₂ := fun _ => p10) hshN h10
  have h8 := TapeProg.seq_runs (P₂ := fun _ => p9) hclD h9
  have h7 := TapeProg.seq_runs (P₂ := fun _ => p8) hexQ h8
  have h6 := TapeProg.seq_runs (P₂ := fun _ => p7) hclrQ h7
  have h5 := TapeProg.seq_runs (P₂ := fun _ => p6) hsimR h6
  have h4 := TapeProg.seq_runs (P₂ := fun _ => p5) hloadN h5
  have h3 := TapeProg.seq_runs (P₂ := fun _ => p4) hloadQ h4
  have h2 := TapeProg.seq_runs (P₂ := fun _ => p3) hpush2 h3
  have h1 := TapeProg.seq_runs (P₂ := fun _ => p2) hpush1 h2
  have htot := TapeProg.seq_runs (P₂ := bodyCont) hinsp h1
  -- Time bound arithmetic
  have hL₂_le : (bitEncode (n, (q, b))).length ≤ Lmax :=
    (bitEncode_step_length n q b).trans (by dsimp only [Lmax]; omega)
  have hT₂_le : cStep.time.eval (bitEncode (n, (q, b))).length ≤ T₂ :=
    poly_eval_mono cStep.time hL₂_le
  have hD₅_le : D₅ ≤ Dmax :=
    hD₅le.trans (by dsimp only [Dmax]; gcongr)
  have htok₅_le : (toks₅ cStep.tm.k₁).length ≤ Dmax :=
    (hD₅stk cStep.tm.k₁).trans hD₅_le
  have hsim_le : cStep.time.eval (bitEncode (n, (q, b))).length *
      (stmtOpsMax cStep.tm * (2 * ((bitEncode (n, (q, b))).length +
        cStep.time.eval (bitEncode (n, (q, b))).length * pushAlongMax cStep.tm) + 3) + 1) ≤
      T₂ * (stmtOpsMax cStep.tm * (2 * Dmax + 3) + 1) := by
    dsimp only [Dmax]; gcongr
  have hprefN : ([b, false] ++ expandBits true (bitEncode q).reverse).length ≤ Lmax := by
    have := expandBits_length_le true (bitEncode q).reverse
    simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
    dsimp only [Lmax]; omega
  have hloadQ_le : (bitEncode q).reverse.length *
      (6 * (([b, false] : List Bool).length + 2 * (bitEncode q).reverse.length) + 15) + 4 ≤
      15 * (Lmax + 1) ^ 2 + 10 := by
    have hqL : (bitEncode q).reverse.length ≤ Lmax := by dsimp only [Lmax]; omega
    simp only [List.length_cons, List.length_nil]
    nlinarith
  have hloadN_le : (delimit (bitEncode n)).reverse.length *
      (6 * (([b, false] ++ expandBits true (bitEncode q).reverse).length +
        2 * (delimit (bitEncode n)).reverse.length) + 15) + 4 ≤
      20 * (Lmax + 1) ^ 2 + 10 := by
    have hnL : (delimit (bitEncode n)).reverse.length ≤ Lmax := by dsimp only [Lmax]; omega
    nlinarith
  have hmisc_le : 2 * (bitEncode q).reverse.length + 2 * (delimit (bitEncode n)).reverse.length +
      2 * (bitEncode (step (n, q, b))).reverse.length ≤ 5 * (Lmax + 1) ^ 2 := by
    have hqL : (bitEncode q).reverse.length ≤ Lmax := by dsimp only [Lmax]; omega
    have hnL : (delimit (bitEncode n)).reverse.length ≤ Lmax := by dsimp only [Lmax]; omega
    have hq'L : (bitEncode (step (n, q, b))).reverse.length ≤ Lmax := by dsimp only [Lmax]; omega
    nlinarith
  refine ⟨t₁₁, htot.mono ?_, ha₁₁, hnt₁₁, hq₁₁, hcur₁₁, hs₁₁, hs3₁₁, hd₁₁, htt₁₁⟩
  dsimp only [phase3IterBound, Lmax, T₂, Dmax] at hsim_le hloadQ_le hloadN_le hmisc_le hD₅_le htok₅_le ⊢
  omega

lemma phase3_runs {init : ℕ → List Bool} {step : ℕ × List Bool × Bool → List Bool}
    (M₁ : FinTM2)
    (cStep : TM2ComputableInPolyTime (bitEncode : ℕ × List Bool × Bool → List Bool) bitEncode step)
    (M₃ : FinTM2) (tt : List Bool) (i : ℕ) (n B : ℕ)
    (hB : ∀ j ≤ tt.length, ((tt.take j).foldl (fun q b => step (n, q, b)) (init n)).length ≤ B) :
    ∀ k j (t : ℤ → Cell M₁ cStep.tm M₃),
      j + k = tt.length →
      anchorAt (·.anchor) t (j : ℤ) →
      trackList (·.ttTrack) t 0 tt →
      trackList (·.nTrack) t (j : ℤ) (delimit (bitEncode n)).reverse →
      trackList (·.qTrack) t (j : ℤ)
        (bitEncode ((tt.take j).foldl (fun q b => step (n, q, b)) (init n))).reverse →
      cursorOff (·.cursor) t →
      (slotStep M₁ cStep.tm M₃).stksEmpty t →
      (slotAcc M₁ cStep.tm M₃).stksEmpty t →
      dirtyOn (·.dirty) t (j : ℤ) 0 →
      ∃ t',
        (phase3 M₁ cStep M₃).Runs tt i t (j : ℤ) () i t' (tt.length : ℤ)
          ((k + 1) * (phase3IterBound cStep n B + 1)) ∧
        anchorAt (·.anchor) t' (tt.length : ℤ) ∧
        trackList (·.nTrack) t' (tt.length : ℤ) (delimit (bitEncode n)).reverse ∧
        trackList (·.qTrack) t' (tt.length : ℤ)
          (bitEncode (tt.foldl (fun q b => step (n, q, b)) (init n))).reverse ∧
        cursorOff (·.cursor) t' ∧
        (slotAcc M₁ cStep.tm M₃).stksEmpty t' ∧
        dirtyOn (·.dirty) t' (tt.length : ℤ) 0
  | 0, j, t, hjk, ha, htt, hnt, hq, hcur, _, hs3, hd => by
      have hj : j = tt.length := by omega
      subst hj
      have hnone : (t (tt.length : ℤ)).ttTrack = none := by
        simpa using trackList_get_len htt
      let bodyCont : Option Bool → TapeProg (Cell M₁ cStep.tm M₃) (Unit ⊕ Unit) := fun
        | none => TapeProg.ret (Sum.inr ())
        | some b =>
            ((slotStep M₁ cStep.tm M₃).pushStk cStep.tm.k₀ (Tok.input b)).seq fun _ =>
            ((slotStep M₁ cStep.tm M₃).pushStk cStep.tm.k₀ (Tok.input false)).seq fun _ =>
            (loadTrackProg (slotStep M₁ cStep.tm M₃) (·.cursor) (fun d s => { s with cursor := d }) (·.qTrack) true).seq fun _ =>
            (loadTrackProg (slotStep M₁ cStep.tm M₃) (·.cursor) (fun d s => { s with cursor := d }) (·.nTrack) false).seq fun _ =>
            ((slotStep M₁ cStep.tm M₃).simTM2 cStep.inputAlphabet).seq fun _ =>
            (clearQProg M₁ cStep.tm M₃).seq fun _ =>
            (extractQProg (slotStep M₁ cStep.tm M₃) (decodeOut cStep.inputAlphabet cStep.outputAlphabet)).seq fun _ =>
            (slotStep M₁ cStep.tm M₃).cleanDirty.seq fun _ =>
            (shiftRightProg (·.anchor) (·.nTrack) (fun v s => { s with nTrack := v })).seq fun _ =>
            (shiftRightProg (·.anchor) (·.qTrack) (fun v s => { s with qTrack := v })).seq fun _ =>
            (advanceAnchor M₁ cStep.tm M₃).mapOut fun _ => Sum.inl ()
      have hinsp : (TapeProg.inspect fun _ sym => sym.ttTrack).Runs tt i t (tt.length : ℤ) none i t (tt.length : ℤ) 0 := by
        simpa [hnone] using TapeProg.inspect_runs (fun (_ : Option Bool) (sym : Cell M₁ cStep.tm M₃) => sym.ttTrack)
          tt i t (tt.length : ℤ)
      have hbody : (phase3Body M₁ cStep M₃).Runs tt i t (tt.length : ℤ) (Sum.inr ()) i t (tt.length : ℤ) (0 + 1 + 0) :=
        TapeProg.seq_runs (P₂ := bodyCont) hinsp (TapeProg.ret_runs (Sum.inr () : Unit ⊕ Unit) tt i t (tt.length : ℤ))
      refine ⟨t, (TapeProg.loop_exit hbody).mono (by dsimp only [phase3IterBound]; omega),
        ha, hnt, by simpa using hq, hcur, hs3, hd⟩
  | k + 1, j, t, hjk, ha, htt, hnt, hq, hcur, hs2, hs3, hd => by
      have hjlt : j < tt.length := by omega
      have hb : (t (j : ℤ)).ttTrack = some tt[j] := by
        have h := trackList_get_add htt j
        simpa [List.getElem?_eq_getElem hjlt] using h
      have htake_succ : (tt.take (j + 1)).foldl (fun q b => step (n, q, b)) (init n) =
          step (n, (tt.take j).foldl (fun q b => step (n, q, b)) (init n), tt[j]) := by
        rw [List.take_succ_eq_append_getElem hjlt, List.foldl_append]; rfl
      have hqB : ((tt.take j).foldl (fun q b => step (n, q, b)) (init n)).length ≤ B := hB j (by omega)
      have hq'B : (step (n, (tt.take j).foldl (fun q b => step (n, q, b)) (init n), tt[j])).length ≤ B := by
        rw [← htake_succ]; exact hB (j + 1) (by omega)
      rcases phase3Body_runs_step M₁ cStep M₃ tt i t (j : ℤ) n B
          ((tt.take j).foldl (fun q b => step (n, q, b)) (init n)) tt[j]
          hb hqB hq'B ha hnt hq hcur hs2 hs3 hd with
        ⟨t₁, hbody, ha₁, hnt₁, hq₁, hcur₁, hs2₁, hs3₁, hd₁, htt₁⟩
      have hcast : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by omega
      rw [hcast] at hbody ha₁ hnt₁ hq₁ hd₁
      rw [← htake_succ] at hq₁
      have htt₁' : trackList (·.ttTrack) t₁ 0 tt := fun x => (htt₁ x).trans (htt x)
      rcases phase3_runs M₁ cStep M₃ tt i n B hB k (j + 1) t₁ (by omega)
          ha₁ htt₁' hnt₁ hq₁ hcur₁ hs2₁ hs3₁ hd₁ with
        ⟨t₂, hrest, ha₂, hnt₂, hq₂, hcur₂, hs3₂, hd₂⟩
      have hcomb := TapeProg.loop_cont (s := ()) (s' := ()) hbody hrest
      refine ⟨t₂, hcomb.mono ?_, ha₂, hnt₂, hq₂, hcur₂, hs3₂, hd₂⟩
      nlinarith

/- ### Phase 4: Simulate `M₃` (`acc`) and return single output bit -/

def phase4 {acc : ℕ × List Bool → Bool}
    (M₁ M₂ : FinTM2)
    (cAcc : TM2ComputableInPolyTime (bitEncode : ℕ × List Bool → List Bool) bitEncode acc) :
    TapeProg (Cell M₁ M₂ cAcc.tm) Bool :=
  (loadTrackProg (slotAcc M₁ M₂ cAcc.tm) (·.cursor) (fun d s => { s with cursor := d }) (·.qTrack) false).seq fun _ =>
  (loadTrackProg (slotAcc M₁ M₂ cAcc.tm) (·.cursor) (fun d s => { s with cursor := d }) (·.nTrack) false).seq fun _ =>
  ((slotAcc M₁ M₂ cAcc.tm).simTM2 cAcc.inputAlphabet).seq fun _ =>
  TapeProg.inspect fun _ sym =>
    decodeOut cAcc.inputAlphabet cAcc.outputAlphabet ((sym.stkAcc cAcc.tm.k₁).getD (Tok.input false))

def phase4Bound {acc : ℕ × List Bool → Bool}
    (cAcc : TM2ComputableInPolyTime (bitEncode : ℕ × List Bool → List Bool) bitEncode acc)
    (n B : ℕ) : ℕ :=
  let Lmax := 2 * n + 3 * B + 1
  let T₃ := cAcc.time.eval Lmax
  let Dmax := Lmax + T₃ * pushAlongMax cAcc.tm
  40 * (Lmax + 1) ^ 2 + T₃ * (stmtOpsMax cAcc.tm * (2 * Dmax + 3) + 1) + 40

lemma phase4_runs {acc : ℕ × List Bool → Bool}
    (M₁ M₂ : FinTM2)
    (cAcc : TM2ComputableInPolyTime (bitEncode : ℕ × List Bool → List Bool) bitEncode acc)
    (tt : List Bool) (i : ℕ) (t : ℤ → Cell M₁ M₂ cAcc.tm) (a : ℤ)
    (n B : ℕ) (q : List Bool) (hqB : q.length ≤ B)
    (ha : anchorAt (·.anchor) t a)
    (hnt : trackList (·.nTrack) t a (delimit (bitEncode n)).reverse)
    (hq : trackList (·.qTrack) t a (bitEncode q).reverse)
    (hcur : cursorOff (·.cursor) t)
    (hs3 : (slotAcc M₁ M₂ cAcc.tm).stksEmpty t)
    (hd : dirtyOn (·.dirty) t a 0) :
    ∃ t',
      (phase4 M₁ M₂ cAcc).Runs tt i t a (acc (n, q)) i t' a (phase4Bound cAcc n B) := by
  let slot := slotAcc M₁ M₂ cAcc.tm
  let setCur : Bool → Cell M₁ M₂ cAcc.tm → Cell M₁ M₂ cAcc.tm := fun d s => { s with cursor := d }
  let Lmax := 2 * n + 3 * B + 1
  let T₃ := cAcc.time.eval Lmax
  let Dmax := Lmax + T₃ * pushAlongMax cAcc.tm
  have hlenN : (delimit (bitEncode n)).reverse.length ≤ 2 * n + 1 := by
    have : (bitEncode n).length ≤ n := encodeNat_length_le n; simp [length_delimit]; omega
  have hlenQ : (bitEncode q).reverse.length ≤ 3 * B := by
    rw [List.length_reverse, bitEncode_listBool_length]; omega
  have hs_empty : slot.stksAt t a (fun k => if k = cAcc.tm.k₀ then ([] : List Bool).reverse.map Tok.input else []) := by
    intro k x; have h := hs3 k x; simp only [slot, slotAcc] at h ⊢; split_ifs <;> simp [h]
  rcases loadTrackProg_runs slot (·.cursor) setCur (·.qTrack) false
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      tt i t a (bitEncode q).reverse [] ha hq hcur hs_empty hd with
    ⟨t₁, hloadQ, ha₁, _, hcur₁, hs₁, hd₁, hrel₁⟩
  have hnt₁ : trackList (·.nTrack) t₁ a (delimit (bitEncode n)).reverse := fun x =>
    (LoadRel.preserves (slot := slot) (setCursor := setCur) Cell.nTrack
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (hrel₁ x)).trans (hnt x)
  have hs₁' : slot.stksAt t₁ a (fun k => if k = cAcc.tm.k₀ then (bitEncode q).reverse.reverse.map Tok.input else []) := by
    simpa [expandBits] using hs₁
  have hd₁' : dirtyOn slot.getDirty t₁ a (bitEncode q).reverse.length := by
    simpa [expandBits] using hd₁
  rcases loadTrackProg_runs slot (·.cursor) setCur (·.nTrack) false
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      tt i t₁ a (delimit (bitEncode n)).reverse (bitEncode q).reverse ha₁ hnt₁ hcur₁ hs₁' hd₁' with
    ⟨t₂, hloadN, ha₂, _, _, hs₂, hd₂, _⟩
  have hrevEq : ((bitEncode q).reverse ++ expandBits false (delimit (bitEncode n)).reverse).reverse =
      bitEncode (n, q) := by
    simpa [expandBits] using bitEncode_acc_reverse n q
  have hs₂' : slot.stksAt t₂ a (fun k => if k = cAcc.tm.k₀ then (bitEncode (n, q)).map Tok.input else []) := by
    simpa [hrevEq] using hs₂
  have hd₂' : dirtyOn slot.getDirty t₂ a (bitEncode (n, q)).length := by
    have hlenEq : (bitEncode q).reverse.length +
        (expandBits false (delimit (bitEncode n)).reverse).length = (bitEncode (n, q)).length := by
      rw [← List.length_append, ← List.length_reverse, hrevEq]
    rwa [hlenEq] at hd₂
  rcases TM2Slot.simTM2_runs cAcc slot (n, q) tt i t₂ a ha₂ hs₂' hd₂' with
    ⟨t₃, toks₃, D₃, hsimR, _, hs₃, _, _, _, hmap₃, _⟩
  have htok3_eq : ∃ tok, toks₃ cAcc.tm.k₁ = [tok] ∧
      decodeOut cAcc.inputAlphabet cAcc.outputAlphabet tok = acc (n, q) := by
    have hbit : bitEncode (acc (n, q)) = [acc (n, q)] := rfl
    rw [hbit] at hmap₃
    cases htk : toks₃ cAcc.tm.k₁ with
    | nil => simp [htk] at hmap₃
    | cons tok rest =>
        simp only [htk, List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at hmap₃
        exact ⟨tok, by rw [hmap₃.2], hmap₃.1⟩
  rcases htok3_eq with ⟨tok, htok3, hdec⟩
  have hcell : (t₃ a).stkAcc cAcc.tm.k₁ = some tok := by
    have h := trackList_get_add (hs₃ cAcc.tm.k₁) 0
    simpa [slot, slotAcc, htok3] using h
  let pEnd := TapeProg.inspect fun _ (sym : Cell M₁ M₂ cAcc.tm) =>
    decodeOut cAcc.inputAlphabet cAcc.outputAlphabet ((sym.stkAcc cAcc.tm.k₁).getD (Tok.input false))
  have hinsp : pEnd.Runs tt i t₃ a (acc (n, q)) i t₃ a 0 := by
    simpa [pEnd, hcell, hdec] using TapeProg.inspect_runs
      (fun (_ : Option Bool) (sym : Cell M₁ M₂ cAcc.tm) =>
        decodeOut cAcc.inputAlphabet cAcc.outputAlphabet ((sym.stkAcc cAcc.tm.k₁).getD (Tok.input false)))
      tt i t₃ a
  let p3 := (slot.simTM2 cAcc.inputAlphabet).seq fun _ => pEnd
  let p2 := (loadTrackProg slot (·.cursor) setCur (·.nTrack) false).seq fun _ => p3
  have h3 := TapeProg.seq_runs (P₂ := fun _ => pEnd) hsimR hinsp
  have h2 := TapeProg.seq_runs (P₂ := fun _ => p3) hloadN h3
  have htot := TapeProg.seq_runs (P₂ := fun _ => p2) hloadQ h2
  have hL₃_le : (bitEncode (n, q)).length ≤ Lmax :=
    (bitEncode_acc_length n q).trans (by dsimp only [Lmax]; omega)
  have hT₃_le : cAcc.time.eval (bitEncode (n, q)).length ≤ T₃ :=
    poly_eval_mono cAcc.time hL₃_le
  have hsim_le : cAcc.time.eval (bitEncode (n, q)).length *
      (stmtOpsMax cAcc.tm * (2 * ((bitEncode (n, q)).length +
        cAcc.time.eval (bitEncode (n, q)).length * pushAlongMax cAcc.tm) + 3) + 1) ≤
      T₃ * (stmtOpsMax cAcc.tm * (2 * Dmax + 3) + 1) := by
    dsimp only [Dmax]; gcongr
  have hloadQ_le : (bitEncode q).reverse.length *
      (6 * (([] : List Bool).length + 2 * (bitEncode q).reverse.length) + 15) + 4 ≤
      15 * (Lmax + 1) ^ 2 + 10 := by
    have hqL : (bitEncode q).reverse.length ≤ Lmax := by dsimp only [Lmax]; omega
    simp only [List.length_nil]
    nlinarith
  have hloadN_le : (delimit (bitEncode n)).reverse.length *
      (6 * ((bitEncode q).reverse.length + 2 * (delimit (bitEncode n)).reverse.length) + 15) + 4 ≤
      20 * (Lmax + 1) ^ 2 + 10 := by
    have hqL : (bitEncode q).reverse.length ≤ Lmax := by dsimp only [Lmax]; omega
    have hnL : (delimit (bitEncode n)).reverse.length ≤ Lmax := by dsimp only [Lmax]; omega
    nlinarith
  refine ⟨t₃, htot.mono ?_⟩
  dsimp only [phase4Bound, Lmax, T₃, Dmax] at hsim_le hloadQ_le hloadN_le ⊢
  omega

/- ### Full combined machine -/

def fullProg {init : ℕ → List Bool} {step : ℕ × List Bool × Bool → List Bool}
    {acc : ℕ × List Bool → Bool}
    (cInit : TM2ComputableInPolyTime (bitEncode : ℕ → List Bool) bitEncode init)
    (cStep : TM2ComputableInPolyTime (bitEncode : ℕ × List Bool × Bool → List Bool) bitEncode step)
    (cAcc : TM2ComputableInPolyTime (bitEncode : ℕ × List Bool → List Bool) bitEncode acc) :
    TapeProg (Cell cInit.tm cStep.tm cAcc.tm) Bool :=
  (copyTT cInit.tm cStep.tm cAcc.tm).seq fun
    | false => TapeProg.ret false
    | true =>
        (halveLoop cInit.tm cStep.tm cAcc.tm).seq fun
          | false => TapeProg.ret false
          | true =>
              (phase2 cInit cStep.tm cAcc.tm).seq fun _ =>
              (phase3 cInit.tm cStep cAcc.tm).seq fun _ =>
              phase4 cInit.tm cStep.tm cAcc

private lemma copyTT_aliveCount (M₁ M₂ M₃ : FinTM2) (tt : List Bool) :
    let t' : ℤ → Cell M₁ M₂ M₃ := fun x =>
      if 0 ≤ x ∧ x < (tt.length : ℤ) then
        { blankCell M₁ M₂ M₃ with ttTrack := tt[x.toNat]?, alive := true, anchor := decide (x = 0) }
      else blankCell M₁ M₂ M₃
    ∀ k j, j + k = tt.length → aliveCountFrom t' j k = k := by
  intro t' k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
      intro j hjk
      have hj : 0 ≤ (j : ℤ) ∧ (j : ℤ) < (tt.length : ℤ) := by omega
      simp only [aliveCountFrom, t', if_pos hj, ↓reduceIte]
      rw [ih (j + 1) (by omega)]
      omega

lemma fullProg_runs_nil {init : ℕ → List Bool} {step : ℕ × List Bool × Bool → List Bool}
    {acc : ℕ × List Bool → Bool}
    (cInit : TM2ComputableInPolyTime (bitEncode : ℕ → List Bool) bitEncode init)
    (cStep : TM2ComputableInPolyTime (bitEncode : ℕ × List Bool × Bool → List Bool) bitEncode step)
    (cAcc : TM2ComputableInPolyTime (bitEncode : ℕ × List Bool → List Bool) bitEncode acc) :
    (fullProg cInit cStep cAcc).Runs [] 0 (fun _ => blankCell cInit.tm cStep.tm cAcc.tm) 0
      false 0 (fun _ => blankCell cInit.tm cStep.tm cAcc.tm) 0 1 := by
  let cont1 : Bool → TapeProg (Cell cInit.tm cStep.tm cAcc.tm) Bool := fun
    | false => TapeProg.ret false
    | true =>
        (halveLoop cInit.tm cStep.tm cAcc.tm).seq fun
          | false => TapeProg.ret false
          | true =>
              (phase2 cInit cStep.tm cAcc.tm).seq fun _ =>
              (phase3 cInit.tm cStep cAcc.tm).seq fun _ =>
              phase4 cInit.tm cStep.tm cAcc
  exact (TapeProg.seq_runs (P₂ := cont1) (copyTT_runs_nil cInit.tm cStep.tm cAcc.tm)
    (TapeProg.ret_runs false [] 0 (fun _ => blankCell cInit.tm cStep.tm cAcc.tm) 0)).mono (by omega)

lemma fullProg_runs_not_pow2 {init : ℕ → List Bool} {step : ℕ × List Bool × Bool → List Bool}
    {acc : ℕ × List Bool → Bool}
    (cInit : TM2ComputableInPolyTime (bitEncode : ℕ → List Bool) bitEncode init)
    (cStep : TM2ComputableInPolyTime (bitEncode : ℕ × List Bool × Bool → List Bool) bitEncode step)
    (cAcc : TM2ComputableInPolyTime (bitEncode : ℕ × List Bool → List Bool) bitEncode acc)
    (b₀ : Bool) (rest : List Bool) (hnot : ¬ ∃ n : ℕ, (b₀ :: rest).length = 2 ^ n) :
    let tt := b₀ :: rest
    ∃ i' t' h',
      (fullProg cInit cStep cAcc).Runs tt 0 (fun _ => blankCell cInit.tm cStep.tm cAcc.tm) 0
        false i' t' h'
        ((2 * tt.length + 1) + 1 +
          (Nat.log 2 tt.length + 1) * (2 * tt.length + 2 * Nat.log 2 tt.length + 6) + 1) := by
  intro tt
  let t₁ : ℤ → Cell cInit.tm cStep.tm cAcc.tm := fun x =>
    if 0 ≤ x ∧ x < (tt.length : ℤ) then
      { blankCell cInit.tm cStep.tm cAcc.tm with
        ttTrack := tt[x.toNat]?, alive := true, anchor := decide (x = 0) }
    else blankCell cInit.tm cStep.tm cAcc.tm
  have hcopy : (copyTT cInit.tm cStep.tm cAcc.tm).Runs tt 0
      (fun _ => blankCell cInit.tm cStep.tm cAcc.tm) 0 true tt.length t₁ 0 (2 * tt.length + 1) :=
    copyTT_runs_cons cInit.tm cStep.tm cAcc.tm b₀ rest
  have ha₁ : anchorAt (·.anchor) t₁ 0 := fun x => by
    dsimp only [t₁]; by_cases hx : 0 ≤ x ∧ x < (tt.length : ℤ)
    · rw [if_pos hx]
    · rw [if_neg hx]; simp only [blankCell]; symm; simp; intro h; subst h; simp [tt] at hx
  have htt₁ : trackList (·.ttTrack) t₁ 0 tt := fun x => by
    dsimp only [t₁]; by_cases hx : 0 ≤ x ∧ x < (tt.length : ℤ)
    · rw [if_pos hx, if_pos hx.1]; simp
    · rw [if_neg hx]; simp only [blankCell]
      by_cases h0 : 0 ≤ x
      · rw [if_pos h0, List.getElem?_eq_none (by omega)]
      · rw [if_neg h0]
  have hbin₁ : trackList (·.nBin) t₁ 0 (Computability.encodeNat 0) := fun x => by
    dsimp only [t₁]; split_ifs <;> rfl
  have hal₁ : aliveCountFrom t₁ 0 tt.length = tt.length :=
    copyTT_aliveCount cInit.tm cStep.tm cAcc.tm tt tt.length 0 (by omega)
  rcases halveLoop_runs cInit.tm cStep.tm cAcc.tm tt tt.length tt.length 0 t₁
      (by simp [tt]) (by simp) hal₁ ha₁ htt₁ hbin₁ with
    ⟨b, t₂, hhalve, _, hbiff, _⟩
  have hbf : b = false := by
    cases b with
    | false => rfl
    | true => exact absurd (hbiff.1 rfl) hnot
  subst hbf
  let cont2 : Bool → TapeProg (Cell cInit.tm cStep.tm cAcc.tm) Bool := fun
    | false => TapeProg.ret false
    | true =>
        (phase2 cInit cStep.tm cAcc.tm).seq fun _ =>
        (phase3 cInit.tm cStep cAcc.tm).seq fun _ =>
        phase4 cInit.tm cStep.tm cAcc
  let cont1 : Bool → TapeProg (Cell cInit.tm cStep.tm cAcc.tm) Bool := fun
    | false => TapeProg.ret false
    | true => (halveLoop cInit.tm cStep.tm cAcc.tm).seq cont2
  have h2 := TapeProg.seq_runs (P₂ := cont2) hhalve (TapeProg.ret_runs false tt tt.length t₂ 0)
  have htot := TapeProg.seq_runs (P₂ := cont1) hcopy h2
  exact ⟨tt.length, t₂, 0, htot.mono (by omega)⟩

lemma fullProg_runs_pow2 {init : ℕ → List Bool} {step : ℕ × List Bool × Bool → List Bool}
    {acc : ℕ × List Bool → Bool}
    (cInit : TM2ComputableInPolyTime (bitEncode : ℕ → List Bool) bitEncode init)
    (cStep : TM2ComputableInPolyTime (bitEncode : ℕ × List Bool × Bool → List Bool) bitEncode step)
    (cAcc : TM2ComputableInPolyTime (bitEncode : ℕ × List Bool → List Bool) bitEncode acc)
    (tt : List Bool) (n B : ℕ) (hlen : tt.length = 2 ^ n)
    (hB : ∀ j ≤ tt.length, ((tt.take j).foldl (fun q b => step (n, q, b)) (init n)).length ≤ B) :
    ∃ i' t' h',
      (fullProg cInit cStep cAcc).Runs tt 0 (fun _ => blankCell cInit.tm cStep.tm cAcc.tm) 0
        (acc (n, tt.foldl (fun q b => step (n, q, b)) (init n))) i' t' h'
        ((2 * tt.length + 1) +
          (Nat.log 2 tt.length + 1) * (2 * tt.length + 2 * Nat.log 2 tt.length + 6) +
          phase2Bound cInit n +
          (tt.length + 1) * (phase3IterBound cStep n B + 1) +
          phase4Bound cAcc n B + 10) := by
  cases htt_nil : tt with
  | nil =>
      simp [htt_nil] at hlen
      have : 0 < 2 ^ n := by positivity
      omega
  | cons b₀ rest =>
      rw [← htt_nil]
      let t₁ : ℤ → Cell cInit.tm cStep.tm cAcc.tm := fun x =>
        if 0 ≤ x ∧ x < (tt.length : ℤ) then
          { blankCell cInit.tm cStep.tm cAcc.tm with
            ttTrack := tt[x.toNat]?, alive := true, anchor := decide (x = 0) }
        else blankCell cInit.tm cStep.tm cAcc.tm
      have hcopy : (copyTT cInit.tm cStep.tm cAcc.tm).Runs tt 0
          (fun _ => blankCell cInit.tm cStep.tm cAcc.tm) 0 true tt.length t₁ 0 (2 * tt.length + 1) := by
        simpa [htt_nil, t₁] using copyTT_runs_cons cInit.tm cStep.tm cAcc.tm b₀ rest
      have hpos_len : 0 < tt.length := by rw [htt_nil]; simp
      have ha₁ : anchorAt (·.anchor) t₁ 0 := fun x => by
        dsimp only [t₁]; by_cases hx : 0 ≤ x ∧ x < (tt.length : ℤ)
        · rw [if_pos hx]
        · rw [if_neg hx]; simp only [blankCell]; symm; simp; intro h; subst h; omega
      have htt₁ : trackList (·.ttTrack) t₁ 0 tt := fun x => by
        dsimp only [t₁]; by_cases hx : 0 ≤ x ∧ x < (tt.length : ℤ)
        · rw [if_pos hx, if_pos hx.1]; simp
        · rw [if_neg hx]; simp only [blankCell]
          by_cases h0 : 0 ≤ x
          · rw [if_pos h0, List.getElem?_eq_none (by omega)]
          · rw [if_neg h0]
      have hbin₁ : trackList (·.nBin) t₁ 0 (Computability.encodeNat 0) := fun x => by
        dsimp only [t₁]; split_ifs <;> rfl
      have hal₁ : aliveCountFrom t₁ 0 tt.length = tt.length :=
        copyTT_aliveCount cInit.tm cStep.tm cAcc.tm tt tt.length 0 (by omega)
      rcases halveLoop_runs cInit.tm cStep.tm cAcc.tm tt tt.length tt.length 0 t₁
          (by omega) (by simp) hal₁ ha₁ htt₁ hbin₁ with
        ⟨b, t₂, hhalve, hsame₂, hbiff, hbin₂⟩
      have hbt : b = true := hbiff.2 ⟨n, hlen⟩
      subst hbt
      have hbin₂' : trackList (·.nBin) t₂ 0 (bitEncode n) := hbin₂ n hlen
      have ha₂ : anchorAt (·.anchor) t₂ 0 := fun x => (congrArg Cell.anchor (hsame₂ x)).trans (ha₁ x)
      have htt₂ : trackList (·.ttTrack) t₂ 0 tt := fun x => (congrArg Cell.ttTrack (hsame₂ x)).trans (htt₁ x)
      have hnt₂ : trackList (·.nTrack) t₂ 0 [] := fun x =>
        (congrArg Cell.nTrack (hsame₂ x)).trans (by dsimp only [t₁]; split_ifs <;> rfl)
      have hq₂ : trackList (·.qTrack) t₂ 0 [] := fun x =>
        (congrArg Cell.qTrack (hsame₂ x)).trans (by dsimp only [t₁]; split_ifs <;> rfl)
      have hcur₂ : cursorOff (·.cursor) t₂ := fun x =>
        (congrArg Cell.cursor (hsame₂ x)).trans (by dsimp only [t₁]; split_ifs <;> rfl)
      have hs1₂ : (slotInit cInit.tm cStep.tm cAcc.tm).stksEmpty t₂ := fun k x =>
        (congrArg (fun c => c.stkInit k) (hsame₂ x)).trans (by dsimp only [t₁]; split_ifs <;> rfl)
      have hs2₂ : (slotStep cInit.tm cStep.tm cAcc.tm).stksEmpty t₂ := fun k x =>
        (congrArg (fun c => c.stkStep k) (hsame₂ x)).trans (by dsimp only [t₁]; split_ifs <;> rfl)
      have hs3₂ : (slotAcc cInit.tm cStep.tm cAcc.tm).stksEmpty t₂ := fun k x =>
        (congrArg (fun c => c.stkAcc k) (hsame₂ x)).trans (by dsimp only [t₁]; split_ifs <;> rfl)
      have hd₂ : dirtyOn (·.dirty) t₂ 0 0 := fun x =>
        (congrArg Cell.dirty (hsame₂ x)).trans (by dsimp only [t₁]; split_ifs <;> simp [blankCell])
      rcases phase2_runs cInit cStep.tm cAcc.tm tt tt.length t₂ n ha₂ hbin₂' hnt₂ hq₂ hcur₂
          hs1₂ hs2₂ hs3₂ hd₂ with ⟨t₃, hp2, ha₃, hnt₃, hq₃, hcur₃, hs2₃, hs3₃, hd₃, htt₃⟩
      have htt₃' : trackList (·.ttTrack) t₃ 0 tt := fun x => (htt₃ x).trans (htt₂ x)
      rcases phase3_runs cInit.tm cStep cAcc.tm tt tt.length n B hB tt.length 0 t₃ (by omega)
          ha₃ htt₃' hnt₃ (by simpa using hq₃) hcur₃ hs2₃ hs3₃ hd₃ with
        ⟨t₄, hp3, ha₄, hnt₄, hq₄, hcur₄, hs3₄, hd₄⟩
      have hqfinalB : (tt.foldl (fun q b => step (n, q, b)) (init n)).length ≤ B := by
        simpa using hB tt.length le_rfl
      rcases phase4_runs cInit.tm cStep.tm cAcc tt tt.length t₄ (tt.length : ℤ) n B
          (tt.foldl (fun q b => step (n, q, b)) (init n)) hqfinalB ha₄ hnt₄ hq₄ hcur₄ hs3₄ hd₄ with
        ⟨t₅, hp4⟩
      let cont2 : Bool → TapeProg (Cell cInit.tm cStep.tm cAcc.tm) Bool := fun
        | false => TapeProg.ret false
        | true =>
            (phase2 cInit cStep.tm cAcc.tm).seq fun _ =>
            (phase3 cInit.tm cStep cAcc.tm).seq fun _ =>
            phase4 cInit.tm cStep.tm cAcc
      let cont1 : Bool → TapeProg (Cell cInit.tm cStep.tm cAcc.tm) Bool := fun
        | false => TapeProg.ret false
        | true => (halveLoop cInit.tm cStep.tm cAcc.tm).seq cont2
      simp only [Nat.cast_zero] at hp3
      have h45 := TapeProg.seq_runs (P₂ := fun _ => phase4 cInit.tm cStep.tm cAcc) hp3 hp4
      have h345 := TapeProg.seq_runs
        (P₂ := fun _ => (phase3 cInit.tm cStep cAcc.tm).seq fun _ => phase4 cInit.tm cStep.tm cAcc)
        hp2 h45
      have htot := TapeProg.seq_runs (P₂ := cont1) hcopy (TapeProg.seq_runs (P₂ := cont2) hhalve h345)
      exact ⟨tt.length, t₅, (tt.length : ℤ), htot.mono (by omega)⟩

end Machine

/- ## Section 5: Asymptotic / polynomial bounds and `OMA.solution` -/

section Bounds

lemma log_le_sq_ceil_two_rpow_sqrt (k : ℕ) :
    k ≤ (Nat.ceil ((2 : ℝ) ^ Real.sqrt k)) ^ 2 := by
  set m : ℕ := Nat.sqrt k
  set s : ℕ := Nat.ceil ((2 : ℝ) ^ Real.sqrt k)
  have hm_sq : m * m ≤ k := Nat.sqrt_le k
  have hk_lt : k < (m + 1) * (m + 1) := Nat.lt_succ_sqrt k
  have hm_r : (m : ℝ) ≤ Real.sqrt k := by
    refine Real.le_sqrt_of_sq_le ?_
    have : ((m * m : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hm_sq
    simpa [sq] using this
  have h2m_r : ((2 ^ m : ℕ) : ℝ) ≤ (2 : ℝ) ^ Real.sqrt k := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) m]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_r
  have h2m_le_s : 2 ^ m ≤ s := by
    have : ((2 ^ m : ℕ) : ℝ) ≤ (s : ℝ) := h2m_r.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hm1_le : m + 1 ≤ s := (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans h2m_le_s
  have hsq : (m + 1) * (m + 1) ≤ s ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul hm1_le hm1_le
  omega

lemma one_le_ceil_two_rpow_sqrt (k : ℕ) :
    1 ≤ Nat.ceil ((2 : ℝ) ^ Real.sqrt k) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ Real.sqrt k :=
    Real.one_le_rpow (by norm_num) (Real.sqrt_nonneg _)
  have h2 : (1 : ℝ) ≤ ((Nat.ceil ((2 : ℝ) ^ Real.sqrt k) : ℕ) : ℝ) := h1.trans (Nat.le_ceil _)
  exact_mod_cast h2

lemma nat_le_log_pow_add_one (n : ℕ) : n ≤ Nat.log 2 (2 ^ n + 1) :=
  Nat.le_log_of_pow_le (by omega) (by omega)

lemma ceil_two_rpow_sqrt_mono {a b : ℕ} (h : a ≤ b) :
    Nat.ceil ((2 : ℝ) ^ Real.sqrt a) ≤ Nat.ceil ((2 : ℝ) ^ Real.sqrt b) := by
  refine Nat.ceil_mono ?_
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  exact Real.sqrt_le_sqrt (Nat.cast_le.2 h)

private lemma phase1_arith (N L S : ℕ) (hLS : L ≤ S) :
    (2 * N + 1) + (L + 1) * (2 * N + 2 * L + 6) + 12 ≤
      (N + 2) * (4 * (S + 1) ^ 2 + 10 * (S + 1) + 20) := by
  have h1 : (L + 1) * (2 * N + 2 * L + 6) ≤ (S + 1) * (2 * N + 2 * S + 6) := by gcongr
  have h2 : (2 * N + 1) + (S + 1) * (2 * N + 2 * S + 6) + 12 ≤
      (N + 2) * (4 * (S + 1) ^ 2 + 10 * (S + 1) + 20) := by nlinarith
  omega

theorem h2_proof : OMA.R_ComplexityTheory_P_ne_NP_R5.H2 := by
  rintro ⟨init, step, acc, p, hInit, hStep, hAcc, hStateLen, hCorrect⟩
  have cInit : TM2ComputableInPolyTime (bitEncode : ℕ → List Bool) bitEncode init :=
    Classical.choice hInit
  have cStep : TM2ComputableInPolyTime (bitEncode : ℕ × List Bool × Bool → List Bool) bitEncode step :=
    Classical.choice hStep
  have cAcc : TM2ComputableInPolyTime (bitEncode : ℕ × List Bool → List Bool) bitEncode acc :=
    Classical.choice hAcc
  let P := fullProg cInit cStep cAcc
  rcases TapeProg.to_fin_machine P (blankCell cInit.tm cStep.tm cAcc.tm) with
    ⟨Q, A, hQ, hA, δ, hSim⟩
  let xSq : Polynomial ℕ := Polynomial.X ^ 2
  let polyL1 : Polynomial ℕ := xSq
  let polyT1 : Polynomial ℕ := cInit.time.comp polyL1
  let polyD1 : Polynomial ℕ := polyL1 + polyT1 * Polynomial.C (pushAlongMax cInit.tm)
  let polyP2 : Polynomial ℕ :=
    (polyL1 + 1) * (Polynomial.C 12 * polyL1 + Polynomial.C 18) +
    polyT1 * (Polynomial.C (stmtOpsMax cInit.tm) * (Polynomial.C 2 * polyD1 + Polynomial.C 3) + 1) +
    Polynomial.C 4 * polyD1 + Polynomial.C 10
  let polyL2 : Polynomial ℕ := Polynomial.C 2 * xSq + Polynomial.C 6 * p + Polynomial.C 3
  let polyT2 : Polynomial ℕ := cStep.time.comp polyL2
  let polyD2 : Polynomial ℕ := polyL2 + polyT2 * Polynomial.C (pushAlongMax cStep.tm)
  let polyP3 : Polynomial ℕ :=
    Polynomial.C 40 * (polyL2 + 1) ^ 2 +
    polyT2 * (Polynomial.C (stmtOpsMax cStep.tm) * (Polynomial.C 2 * polyD2 + Polynomial.C 3) + 1) +
    Polynomial.C 4 * polyD2 + Polynomial.C 81
  let polyL3 : Polynomial ℕ := Polynomial.C 2 * xSq + Polynomial.C 3 * p + 1
  let polyT3 : Polynomial ℕ := cAcc.time.comp polyL3
  let polyD3 : Polynomial ℕ := polyL3 + polyT3 * Polynomial.C (pushAlongMax cAcc.tm)
  let polyP4 : Polynomial ℕ :=
    Polynomial.C 40 * (polyL3 + 1) ^ 2 +
    polyT3 * (Polynomial.C (stmtOpsMax cAcc.tm) * (Polynomial.C 2 * polyD3 + Polynomial.C 3) + 1) +
    Polynomial.C 40
  let polyPhase1 : Polynomial ℕ :=
    Polynomial.C 4 * (xSq + 1) ^ 2 + Polynomial.C 10 * (xSq + 1) + Polynomial.C 20
  let q : Polynomial ℕ := polyPhase1 + polyP2 + polyP3 + polyP4 + Polynomial.C 20
  refine ⟨Q, A, q, hQ, hA, δ, fun tt => ?_⟩
  set N := tt.length
  set kN := Nat.log 2 (N + 1)
  set sN := 2 ^ Nat.sqrt kN
  have hkN_le : kN ≤ sN ^ 2 := by
    dsimp only [sN]
    by_cases hk0 : kN = 0
    · simp [hk0]
    · have hm1 : 1 ≤ Nat.sqrt kN := Nat.le_sqrt.mpr (by omega)
      have hpow : Nat.sqrt kN + 1 ≤ 2 ^ Nat.sqrt kN := by
        have : ∀ m, 1 ≤ m → m + 1 ≤ 2 ^ m := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ih =>
            by_cases hm0 : m = 0
            · subst hm0; norm_num
            · have := ih (by omega); rw [pow_succ]; omega
        exact this _ hm1
      have hlt : kN < (Nat.sqrt kN + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt kN
      have hsq : (Nat.sqrt kN + 1) ^ 2 ≤ (2 ^ Nat.sqrt kN) ^ 2 := Nat.pow_le_pow_left hpow 2
      omega
  have hlogN_le : Nat.log 2 N ≤ kN := Nat.log_mono_right (Nat.le_succ N)
  have hlogN_sq : Nat.log 2 N ≤ sN ^ 2 := hlogN_le.trans hkN_le
  have hqeval : q.eval sN =
      polyPhase1.eval sN + polyP2.eval sN + polyP3.eval sN + polyP4.eval sN + 20 := by
    simp [q]
  have hP1eval : polyPhase1.eval sN = 4 * (sN ^ 2 + 1) ^ 2 + 10 * (sN ^ 2 + 1) + 20 := by
    simp [polyPhase1, xSq]
  cases htt : tt with
  | nil =>
      have hRun := fullProg_runs_nil cInit cStep cAcc
      rcases hSim [] false 0 (fun _ => blankCell cInit.tm cStep.tm cAcc.tm) 0 1 hRun with ⟨T, hT, hf⟩
      refine ⟨T, false, ?_, hf, ?_⟩
      · have hq20 : 20 ≤ q.eval sN := by omega
        calc T ≤ 1 + 1 := hT
          _ ≤ 2 * 20 := by omega
          _ ≤ (N + 2) * q.eval sN := Nat.mul_le_mul (by omega) hq20
      · simp only [Bool.false_eq_true, false_iff]
        rintro ⟨n, hn, _⟩
        simp only [List.length_nil] at hn
        have : 0 < 2 ^ n := by positivity
        omega
  | cons b₀ rest =>
      have hNdef : (b₀ :: rest).length = N := by simp [N, htt]
      by_cases hpow : ∃ n : ℕ, (b₀ :: rest).length = 2 ^ n
      · rcases hpow with ⟨n, hn⟩
        have hN_eq : N = 2 ^ n := hNdef.symm.trans hn
        have hn_le_kN : n ≤ kN := by
          simpa [kN, hN_eq] using nat_le_log_pow_add_one n
        have hn_le_sq : n ≤ sN ^ 2 := hn_le_kN.trans hkN_le
        set sn := 2 ^ Nat.sqrt n
        have hsn_le_sN : sn ≤ sN := Nat.pow_le_pow_right (by omega) (Nat.sqrt_le_sqrt hn_le_kN)
        set B := p.eval sN
        have hB : ∀ j ≤ (b₀ :: rest).length,
            (((b₀ :: rest).take j).foldl (fun q b => step (n, q, b)) (init n)).length ≤ B := by
          intro j hj
          have hlen_take : ((b₀ :: rest).take j).length ≤ 2 ^ n := by
            rw [List.length_take]; omega
          exact (hStateLen n ((b₀ :: rest).take j) hlen_take).trans (poly_eval_mono p hsn_le_sN)
        rcases fullProg_runs_pow2 cInit cStep cAcc (b₀ :: rest) n B hn hB with
          ⟨i', t', h', hRun⟩
        rcases hSim (b₀ :: rest) (acc (n, (b₀ :: rest).foldl (fun q b => step (n, q, b)) (init n)))
            i' t' h' _ hRun with ⟨T, hT, hf⟩
        refine ⟨T, acc (n, (b₀ :: rest).foldl (fun q b => step (n, q, b)) (init n)), ?_, hf, ?_⟩
        · have hP2_le : phase2Bound cInit n ≤ polyP2.eval sN := by
            have hT1 : cInit.time.eval n ≤ cInit.time.eval (sN ^ 2) :=
              poly_eval_mono cInit.time hn_le_sq
            have hD1 : n + cInit.time.eval n * pushAlongMax cInit.tm ≤
                sN ^ 2 + cInit.time.eval (sN ^ 2) * pushAlongMax cInit.tm := by gcongr
            have hE : polyP2.eval sN =
                (sN ^ 2 + 1) * (12 * sN ^ 2 + 18) +
                cInit.time.eval (sN ^ 2) *
                  (stmtOpsMax cInit.tm * (2 * (sN ^ 2 + cInit.time.eval (sN ^ 2) * pushAlongMax cInit.tm) + 3) + 1) +
                4 * (sN ^ 2 + cInit.time.eval (sN ^ 2) * pushAlongMax cInit.tm) + 10 := by
              simp [polyP2, polyD1, polyT1, polyL1, xSq, Polynomial.eval_comp]
            rw [hE]; dsimp only [phase2Bound]
            have h1 : (n + 1) * (12 * n + 18) ≤ (sN ^ 2 + 1) * (12 * sN ^ 2 + 18) := by gcongr
            have h2 : cInit.time.eval n *
                (stmtOpsMax cInit.tm * (2 * (n + cInit.time.eval n * pushAlongMax cInit.tm) + 3) + 1) ≤
                cInit.time.eval (sN ^ 2) *
                (stmtOpsMax cInit.tm * (2 * (sN ^ 2 + cInit.time.eval (sN ^ 2) * pushAlongMax cInit.tm) + 3) + 1) := by
              gcongr
            omega
          have hP3_le : phase3IterBound cStep n B + 1 ≤ polyP3.eval sN := by
            have hL2 : 2 * n + 6 * B + 3 ≤ 2 * sN ^ 2 + 6 * p.eval sN + 3 := by dsimp only [B]; omega
            have hT2 : cStep.time.eval (2 * n + 6 * B + 3) ≤
                cStep.time.eval (2 * sN ^ 2 + 6 * p.eval sN + 3) :=
              poly_eval_mono cStep.time hL2
            have hD2 : (2 * n + 6 * B + 3) + cStep.time.eval (2 * n + 6 * B + 3) * pushAlongMax cStep.tm ≤
                (2 * sN ^ 2 + 6 * p.eval sN + 3) +
                  cStep.time.eval (2 * sN ^ 2 + 6 * p.eval sN + 3) * pushAlongMax cStep.tm := by gcongr
            have hE : polyP3.eval sN =
                40 * (2 * sN ^ 2 + 6 * p.eval sN + 3 + 1) ^ 2 +
                cStep.time.eval (2 * sN ^ 2 + 6 * p.eval sN + 3) *
                  (stmtOpsMax cStep.tm * (2 * ((2 * sN ^ 2 + 6 * p.eval sN + 3) +
                    cStep.time.eval (2 * sN ^ 2 + 6 * p.eval sN + 3) * pushAlongMax cStep.tm) + 3) + 1) +
                4 * ((2 * sN ^ 2 + 6 * p.eval sN + 3) +
                  cStep.time.eval (2 * sN ^ 2 + 6 * p.eval sN + 3) * pushAlongMax cStep.tm) + 81 := by
              simp [polyP3, polyD2, polyT2, polyL2, xSq, Polynomial.eval_comp]
            rw [hE]; dsimp only [phase3IterBound]
            have h1 : 40 * (2 * n + 6 * B + 3 + 1) ^ 2 ≤
                40 * (2 * sN ^ 2 + 6 * p.eval sN + 3 + 1) ^ 2 := by gcongr
            have h2 : cStep.time.eval (2 * n + 6 * B + 3) *
                (stmtOpsMax cStep.tm * (2 * ((2 * n + 6 * B + 3) +
                  cStep.time.eval (2 * n + 6 * B + 3) * pushAlongMax cStep.tm) + 3) + 1) ≤
                cStep.time.eval (2 * sN ^ 2 + 6 * p.eval sN + 3) *
                (stmtOpsMax cStep.tm * (2 * ((2 * sN ^ 2 + 6 * p.eval sN + 3) +
                  cStep.time.eval (2 * sN ^ 2 + 6 * p.eval sN + 3) * pushAlongMax cStep.tm) + 3) + 1) := by
              gcongr
            omega
          have hP4_le : phase4Bound cAcc n B ≤ polyP4.eval sN := by
            have hL3 : 2 * n + 3 * B + 1 ≤ 2 * sN ^ 2 + 3 * p.eval sN + 1 := by dsimp only [B]; omega
            have hT3 : cAcc.time.eval (2 * n + 3 * B + 1) ≤
                cAcc.time.eval (2 * sN ^ 2 + 3 * p.eval sN + 1) :=
              poly_eval_mono cAcc.time hL3
            have hE : polyP4.eval sN =
                40 * (2 * sN ^ 2 + 3 * p.eval sN + 1 + 1) ^ 2 +
                cAcc.time.eval (2 * sN ^ 2 + 3 * p.eval sN + 1) *
                  (stmtOpsMax cAcc.tm * (2 * ((2 * sN ^ 2 + 3 * p.eval sN + 1) +
                    cAcc.time.eval (2 * sN ^ 2 + 3 * p.eval sN + 1) * pushAlongMax cAcc.tm) + 3) + 1) + 40 := by
              simp [polyP4, polyD3, polyT3, polyL3, xSq, Polynomial.eval_comp]
            rw [hE]; dsimp only [phase4Bound]
            have h1 : 40 * (2 * n + 3 * B + 1 + 1) ^ 2 ≤
                40 * (2 * sN ^ 2 + 3 * p.eval sN + 1 + 1) ^ 2 := by gcongr
            have h2 : cAcc.time.eval (2 * n + 3 * B + 1) *
                (stmtOpsMax cAcc.tm * (2 * ((2 * n + 3 * B + 1) +
                  cAcc.time.eval (2 * n + 3 * B + 1) * pushAlongMax cAcc.tm) + 3) + 1) ≤
                cAcc.time.eval (2 * sN ^ 2 + 3 * p.eval sN + 1) *
                (stmtOpsMax cAcc.tm * (2 * ((2 * sN ^ 2 + 3 * p.eval sN + 1) +
                  cAcc.time.eval (2 * sN ^ 2 + 3 * p.eval sN + 1) * pushAlongMax cAcc.tm) + 3) + 1) := by
              gcongr
            omega
          have hP1_le : (2 * N + 1) + (Nat.log 2 N + 1) * (2 * N + 2 * Nat.log 2 N + 6) + 12 ≤
              (N + 2) * polyPhase1.eval sN := by
            rw [hP1eval]; exact phase1_arith N (Nat.log 2 N) (sN ^ 2) hlogN_sq
          have hP2_mul : phase2Bound cInit n ≤ (N + 2) * polyP2.eval sN :=
            hP2_le.trans (Nat.le_mul_of_pos_left _ (by omega))
          have hP3_mul : (N + 1) * (phase3IterBound cStep n B + 1) ≤ (N + 2) * polyP3.eval sN :=
            Nat.mul_le_mul (by omega) hP3_le
          have hP4_mul : phase4Bound cAcc n B ≤ (N + 2) * polyP4.eval sN :=
            hP4_le.trans (Nat.le_mul_of_pos_left _ (by omega))
          have hqmul : (N + 2) * q.eval sN =
              (N + 2) * polyPhase1.eval sN + (N + 2) * polyP2.eval sN +
              (N + 2) * polyP3.eval sN + (N + 2) * polyP4.eval sN + (N + 2) * 20 := by
            rw [hqeval]; ring
          rw [hNdef] at hT
          rw [hqmul]
          omega
        · exact hCorrect n (b₀ :: rest) hn
      · rcases fullProg_runs_not_pow2 cInit cStep cAcc b₀ rest hpow with ⟨i', t', h', hRun⟩
        rcases hSim (b₀ :: rest) false i' t' h' _ hRun with ⟨T, hT, hf⟩
        refine ⟨T, false, ?_, hf, ?_⟩
        · have hP1_le : (2 * N + 1) + (Nat.log 2 N + 1) * (2 * N + 2 * Nat.log 2 N + 6) + 12 ≤
              (N + 2) * polyPhase1.eval sN := by
            rw [hP1eval]; exact phase1_arith N (Nat.log 2 N) (sN ^ 2) hlogN_sq
          have hq_ge1 : polyPhase1.eval sN ≤ q.eval sN := by omega
          have hT' : T ≤ (N + 2) * polyPhase1.eval sN := by
            rw [hNdef] at hT; omega
          exact hT'.trans (Nat.mul_le_mul_left (N + 2) hq_ge1)
        · simp only [Bool.false_eq_true, false_iff]
          rintro ⟨n, hn, _⟩
          exact hpow ⟨n, hn⟩

end Bounds

end
end H2Proof
end OMA.R_ComplexityTheory_P_ne_NP_R5

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R5.H2 :=
  OMA.R_ComplexityTheory_P_ne_NP_R5.H2Proof.h2_proof


