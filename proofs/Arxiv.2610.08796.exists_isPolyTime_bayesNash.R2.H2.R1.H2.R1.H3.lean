import OMAReductions.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H2_R1
import Mathlib.Tactic

-- Step H3 of reduction R2.H2.R1.H2.R1: polynomial-time composition and flat-to-2D list reshaping
-- for the fixed-coverage attacker-strategy rational LP solver.

/-!
# Polynomial-Time Composition and Flat-to-2D Reshaping (`R2.H2.R1.H2.R1.H3`)

Given polynomial-time `bP : (GameInput × ℚ) × List ℚ → ℕ × List (List ℚ × ℚ)` and
`lpSolve : ℕ × List (List ℚ × ℚ) → List ℚ`, we prove that
`z ↦ List.ofFn (fun θ : Fin z.1.1.numTypes => List.ofFn (fun t : Fin z.1.1.numTargets => (lpSolve (bP z))[θ.val * z.1.1.numTargets + t.val]?.getD 0))`
is in `IsPolyTime`.

We establish general `IsPolyTime` combinators over Mathlib `FinTM2` and `BitstringEncoding`:
1. Composition `isPolyTime_comp` (`g ∘ f`),
2. Pairing with identity `isPolyTime_pairId` (`x ↦ (x, f x)`),
3. Projections `isPolyTime_fst`, `isPolyTime_snd`, and `isPolyTime_dropFirst`, yielding
   general pairing `isPolyTime_pair` (`x ↦ (a x, b x)`),
4. Unary list-length extraction `isPolyTime_toUnary` (`l ↦ List.replicate l.length false`),
5. Flat-to-2D list reshaping `isPolyTime_reshape` (`(uθ, (ut, y)) ↦ r8 uθ ut y`),
   padding missing entries with `0 : ℚ`.

Composing these combinators yields `R2.H2.R1.H2.R1.H3`.
-/

namespace OMA.Helpers

open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
open Arxiv.«2610.08796»

local instance instKFin (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin

private lemma t1 {σ : Type*} (step : σ → Option σ) (t : ℕ) :
    (flip bind step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private lemma q3 {σ : Type*} (step : σ → Option σ) (x : σ) :
    flip bind step (some x) = step x := rfl

private def r0 {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + r0 q
  | .peek _ _ q => r0 q
  | .pop _ _ q => r0 q
  | .load _ q => r0 q
  | .branch _ q₁ q₂ => max (r0 q₁) (r0 q₂)
  | .goto _ => 0
  | .halt => 0

private lemma u8 {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + r0 q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, r0]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, r0]
    exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, r0]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1
      exact h1
  | load a q ih =>
    simp only [TM2.stepAux, r0]
    exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, r0]
    cases p v
    · simp only [Bool.cond_false]
      have h2 := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have h1 := ih₁ v S
      omega
  | goto _ =>
    simp [r0]
  | halt =>
    simp [r0]

private def v8 (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => r0 (tm.m l)

private lemma t6 (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * v8 tm := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, q3] at heval
    rcases c with ⟨l_opt, v, S⟩
    rcases l_opt with _ | l
    · change (flip bind tm.step)^[s] none = some c' at heval
      rw [t1] at heval
      cases heval
    · change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l) v S)) = some c' at heval
      have hrec := ih (TM2.stepAux (tm.m l) v S) heval
      have hstep := u8 (tm.m l) v S k
      have hle : r0 (tm.m l) ≤ v8 tm :=
        Finset.le_sup (f := fun l : tm.Λ => r0 (tm.m l)) (Finset.mem_univ l)
      dsimp only
      rw [Nat.succ_mul]
      omega

private lemma t3 (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  by_cases hk : k = tm.k₀
  · subst hk
    simp [initList]
  · simp [initList, hk]

private lemma u4 (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (haltList tm L).stk tm.k₁ = L := by
  simp [haltList]

private lemma w6 (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

private def r6 : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => r6 rest (true :: b :: acc)

private lemma u9 (xs ys acc : List Bool) :
    r6 (xs ++ ys) acc = r6 ys (r6 xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: b :: acc)

private lemma u6 (L acc : List Bool) :
    r6 L.reverse (false :: acc) = delimit L ++ acc := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, u9, ih, r6, delimit,
      List.cons_append]

/- ### 1. Composition `x ↦ g (f x)` -/

private structure q2 where
  tmF : FinTM2
  tmG : FinTM2
  outF : tmF.Γ tmF.k₁ ≃ Bool
  inG : tmG.Γ tmG.k₀ ≃ Bool

private abbrev q2.CK (C : q2) : Type := Unit ⊕ C.tmF.K ⊕ C.tmG.K
private abbrev q2.CΛ (C : q2) : Type := Fin 2 ⊕ C.tmF.Λ ⊕ C.tmG.Λ
private abbrev q2.Cσ (C : q2) : Type := Option Bool × C.tmF.σ × C.tmG.σ

private abbrev q2.cΓ (C : q2) : C.CK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl kf) => C.tmF.Γ kf
  | Sum.inr (Sum.inr kg) => C.tmG.Γ kg

private def q2.liftF (C : q2) (next : C.CΛ) :
    TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftF next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftF next q₁) (C.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)

private def q2.liftG (C : q2) :
    TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftG q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftG q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftG q₁) (C.liftG q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .halt

private def q2.cStmt (C : q2) : C.CΛ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | Sum.inl 0 =>
    .pop (Sum.inr (Sum.inl C.tmF.k₁)) (fun v o => (o.map C.outF.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl ()) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 0))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl ()) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmG.k₀)) (fun v => C.inG.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmG.main))))
  | Sum.inr (Sum.inl lf) => C.liftF (Sum.inl 0) (C.tmF.m lf)
  | Sum.inr (Sum.inr lg) => C.liftG (C.tmG.m lg)

private abbrev q2.cTM (C : q2) : FinTM2 where
  K := C.CK
  k₀ := Sum.inr (Sum.inl C.tmF.k₀)
  k₁ := Sum.inr (Sum.inr C.tmG.k₁)
  Γ := C.cΓ
  Λ := C.CΛ
  main := Sum.inr (Sum.inl C.tmF.main)
  σ := C.Cσ
  initialState := (none, C.tmF.initialState, C.tmG.initialState)
  Γk₀Fin := C.tmF.Γk₀Fin
  m := C.cStmt

private abbrev q2.mkCfg (C : q2) (l : Option C.CΛ) (v : C.Cσ)
    (S : ∀ k : C.CK, List (C.cΓ k)) : C.cTM.Cfg :=
  ⟨l, v, S⟩

private abbrev q2.initVar (C : q2) : C.Cσ :=
  (none, C.tmF.initialState, C.tmG.initialState)

@[simp]
private def q2.mergeF (C : q2)
    (Sf : ∀ kf, List (C.tmF.Γ kf)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inl kf) => Sf kf
  | _ => []

private def q2.embedF (C : q2) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (c : C.tmF.Cfg) : C.cTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some lf => some (Sum.inr (Sum.inl lf))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeF c.stk)

private lemma v9 (C : q2) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (q : TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ) (vf : C.tmF.σ) (Sf : ∀ kf, List (C.tmF.Γ kf)) :
    TM2.stepAux (C.liftF next q) (v1, vf, v3) (C.mergeF Sf) =
      C.embedF next v1 v3 (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [q2.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (f vf :: C.mergeF Sf (Sum.inr (Sum.inl kf))) =
        C.mergeF (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [q2.liftF, TM2.stepAux, q2.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [q2.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (C.mergeF Sf (Sum.inr (Sum.inl kf))).tail =
        C.mergeF (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [q2.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [q2.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl

private lemma comp_sim_tmF (C : q2) (v1 : Option Bool) (v3 : C.tmG.σ)
    (s : ℕ) (c c' : C.tmF.Cfg)
    (heval : (flip bind C.tmF.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedF (Sum.inl 0) v1 v3 c)) =
      some (C.embedF (Sum.inl 0) v1 v3 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, q3] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind C.tmF.step)^[s] none = some c' at heval
      rw [t1] at heval; cases heval
    · change (flip bind C.tmF.step)^[s] (some (TM2.stepAux (C.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : C.cTM.step (C.embedF (Sum.inl 0) v1 v3 ⟨some lf, vf, Sf⟩) =
          some (C.embedF (Sum.inl 0) v1 v3 (TM2.stepAux (C.tmF.m lf) vf Sf)) :=
        congrArg some (v9 C (Sum.inl 0) v1 v3 (C.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval

@[simp]
private def q2.mergeG (C : q2)
    (Sg : ∀ kg, List (C.tmG.Γ kg)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inr kg) => Sg kg
  | _ => []

private def q2.embedG (C : q2) (v1 : Option Bool) (v2 : C.tmF.σ)
    (c : C.tmG.Cfg) : C.cTM.Cfg :=
  C.mkCfg (c.l.map fun lg => Sum.inr (Sum.inr lg)) (v1, v2, c.var) (C.mergeG c.stk)

private lemma w0 (C : q2) (v1 : Option Bool) (v2 : C.tmF.σ)
    (q : TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ) (vg : C.tmG.σ) (Sg : ∀ kg, List (C.tmG.Γ kg)) :
    TM2.stepAux (C.liftG q) (v1, v2, vg) (C.mergeG Sg) =
      C.embedG v1 v2 (TM2.stepAux q vg Sg) := by
  induction q generalizing vg Sg with
  | push kg f q ih =>
    simp only [q2.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (f vg :: C.mergeG Sg (Sum.inr (Sum.inr kg))) =
        C.mergeG (Function.update Sg kg (f vg :: Sg kg)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vg _
  | peek _ _ _ ih => simp only [q2.liftG, TM2.stepAux, q2.mergeG]; exact ih _ Sg
  | pop kg f q ih =>
    simp only [q2.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (C.mergeG Sg (Sum.inr (Sum.inr kg))).tail =
        C.mergeG (Function.update Sg kg (Sg kg).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [q2.liftG, TM2.stepAux]; exact ih _ Sg
  | branch p _ _ ih₁ ih₂ =>
    simp only [q2.liftG, TM2.stepAux]
    cases p vg
    · simp only [Bool.cond_false]; exact ih₂ vg Sg
    · simp only [Bool.cond_true]; exact ih₁ vg Sg
  | goto _ => rfl
  | halt => rfl

private lemma comp_sim_tmG (C : q2) (v1 : Option Bool) (v2 : C.tmF.σ)
    (s : ℕ) (c c' : C.tmG.Cfg)
    (heval : (flip bind C.tmG.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedG v1 v2 c)) =
      some (C.embedG v1 v2 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, q3] at heval ⊢
    rcases c with ⟨_ | lg, vg, Sg⟩
    · change (flip bind C.tmG.step)^[s] none = some c' at heval
      rw [t1] at heval; cases heval
    · change (flip bind C.tmG.step)^[s] (some (TM2.stepAux (C.tmG.m lg) vg Sg)) = some c' at heval
      have hstep : C.cTM.step (C.embedG v1 v2 ⟨some lg, vg, Sg⟩) =
          some (C.embedG v1 v2 (TM2.stepAux (C.tmG.m lg) vg Sg)) :=
        congrArg some (w0 C v1 v2 (C.tmG.m lg) vg Sg)
      rw [hstep]; exact ih _ heval

private lemma comp_phase0 (C : q2) (ws : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun) :
    ∃ S₁ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inl C.tmF.k₁)) = [] ∧
      S₁ (Sum.inl ()) = ws.reverse ++ S (Sum.inl ()) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmF.k₁) → k ≠ Sum.inl () → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, q3]
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) []⟩
      simp [q2.cStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) (ws.map C.outF.invFun))
      (Sum.inl ()) (b :: S (Sum.inl ()))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [q2.cStmt, hw, S']
    have hS'kf1 : S' (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun := by simp [S']
    have hS'0 : S' (Sum.inl ()) = b :: S (Sum.inl ()) := by simp [S']
    obtain ⟨S₁, heval, h1kf1, h10, h1other⟩ := ih S' hS'kf1
    refine ⟨S₁, ?_, h1kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, q3, hstep]; exact heval
    · rw [h10, hS'0, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk0
      rw [h1other k hkf1 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hkf1]

private lemma comp_phase1 (C : q2) (zs : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hz : S (Sum.inl ()) = zs) :
    ∃ S₂ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂) ∧
      S₂ (Sum.inl ()) = [] ∧
      S₂ (Sum.inr (Sum.inr C.tmG.k₀)) =
        zs.reverse.map C.inG.invFun ++ S (Sum.inr (Sum.inr C.tmG.k₀)) ∧
      ∀ k, k ≠ Sum.inl () → k ≠ Sum.inr (Sum.inr C.tmG.k₀) → S₂ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl ()) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, q3]
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmG.main)), C.initVar, Function.update S (Sum.inl ()) []⟩
      simp [q2.cStmt, hz]
    · intro k hk0 _
      exact Function.update_of_ne hk0 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inl ()) zs)
      (Sum.inr (Sum.inr C.tmG.k₀))
      (C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [q2.cStmt, hz, S']
    have hS'0 : S' (Sum.inl ()) = zs := by simp [S']
    have hS'kg0 : S' (Sum.inr (Sum.inr C.tmG.k₀)) =
        C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)) := by simp [S']
    obtain ⟨S₂, heval, h20, h2kg0, h2other⟩ := ih S' hS'0
    refine ⟨S₂, ?_, h20, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, q3, hstep]; exact heval
    · rw [h2kg0, hS'kg0, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk0 hkg0
      rw [h2other k hk0 hkg0]
      simp [S', Function.update_of_ne hkg0, Function.update_of_ne hk0]

theorem isPolyTime_comp {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => g (f x)) := by
  rcases hf with ⟨Mf⟩
  rcases hg with ⟨Mg⟩
  let C : q2 := {
    tmF := Mf.tm
    tmG := Mg.tm
    outF := Mf.outputAlphabet
    inG := Mg.inputAlphabet
  }
  let Bf : ℕ := v8 C.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Mf.time + Polynomial.C 2 * polyY + Polynomial.C 2 + Mg.time.comp polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime C.cTM
      (List.map Mf.inputAlphabet.invFun ((BitstringEncoding.toEncoding (α := α)).encode x))
      (some (List.map Mg.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := γ)).encode (g (f x)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α)).encode x).length)) := fun x => by
    let L : List Bool := bitEncode x
    let Y : List Bool := bitEncode (f x)
    let Z : List Bool := bitEncode (g (f x))
    change Nonempty (TM2OutputsInTime C.cTM (L.map Mf.inputAlphabet.invFun)
      (some (Z.map Mg.outputAlphabet.invFun)) (totalTime.eval L.length))
    have hMf_out : TM2OutputsInTime C.tmF (L.map Mf.inputAlphabet.invFun)
        (some (Y.map C.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hMg_out : TM2OutputsInTime C.tmG (Y.map C.inG.invFun)
        (some (Z.map Mg.outputAlphabet.invFun)) (Mg.time.eval Y.length) := Mg.outputsFun (f x)
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := t6 C.tmF hMf_out.steps _ _ hMf_out.evals_in_steps C.tmF.k₁
      rw [u4, List.length_map] at hlen1
      have hlen0 := t3 C.tmF (L.map Mf.inputAlphabet.invFun) C.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hMg_steps_le : hMg_out.steps ≤ (Mg.time.comp polyY).eval L.length := by
      rw [Polynomial.eval_comp]
      exact le_trans hMg_out.steps_le_m (w6 Mg.time hY_poly)
    have hinit_eq : initList C.cTM (L.map Mf.inputAlphabet.invFun) =
        C.embedF (Sum.inl 0) none C.tmG.initialState
          (initList C.tmF (L.map Mf.inputAlphabet.invFun)) := by
      dsimp [q2.embedF, q2.mkCfg, initList, q2.cTM]
      congr 1; funext k; rcases k with (_ | kf | _)
      · simp
      · by_cases hkf : kf = C.tmF.k₀
        · subst hkf; simp
        · simp [hkf]
      · simp
    have hp0 := comp_sim_tmF C none C.tmG.initialState hMf_out.steps _ _ hMf_out.evals_in_steps
    let c1 := C.embedF (Sum.inl 0) none C.tmG.initialState
      (haltList C.tmF (Y.map C.outF.invFun))
    have hc1_eq : c1 = C.mkCfg (some (Sum.inl 0)) C.initVar c1.stk := rfl
    have hc1_kf1 : c1.stk (Sum.inr (Sum.inl C.tmF.k₁)) = Y.map C.outF.invFun := by
      dsimp [c1, q2.embedF]; simp [haltList]
    obtain ⟨S₁, hp1, hS1_kf1, hS1_0, hS1_other⟩ := comp_phase0 C Y c1.stk hc1_kf1
    have hc1_0 : c1.stk (Sum.inl ()) = [] := rfl
    rw [hc1_0, List.append_nil] at hS1_0
    obtain ⟨S₂, hp2, hS2_0, hS2_kg0, hS2_other⟩ := comp_phase1 C Y.reverse S₁ hS1_0
    have hS1_kg0 : S₁ (Sum.inr (Sum.inr C.tmG.k₀)) = [] := by
      rw [hS1_other _ (by simp) (by simp)]; rfl
    rw [List.reverse_reverse, hS1_kg0, List.append_nil] at hS2_kg0
    have hcfg3_eq : C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂ =
        C.embedG none C.tmF.initialState (initList C.tmG (Y.map C.inG.invFun)) := by
      dsimp [q2.embedG, q2.mkCfg, q2.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf | kg)
      · simp [hS2_0]
      · simp only [q2.mergeG]
        rw [hS2_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = C.tmF.k₁
        · subst hkf1; exact hS1_kf1
        · rw [hS1_other _ (by simp [hkf1]) (by simp)]
          dsimp [c1, q2.embedF, haltList]; simp [hkf1]
      · by_cases hkg0 : kg = C.tmG.k₀
        · subst hkg0; simp [hS2_kg0]
        · simp only [q2.mergeG, hkg0, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkg0]), hS1_other _ (by simp) (by simp)]
          rfl
    have hp3 := comp_sim_tmG C none C.tmF.initialState hMg_out.steps _ _ hMg_out.evals_in_steps
    have hhalt_eq : C.embedG none C.tmF.initialState
        (haltList C.tmG (Z.map Mg.outputAlphabet.invFun)) =
        haltList C.cTM (Z.map Mg.outputAlphabet.invFun) := by
      dsimp [q2.embedG, q2.mkCfg, haltList, q2.cTM]
      congr 1; funext k; rcases k with (_ | _ | kg)
      · simp
      · simp
      · by_cases hkg1 : kg = C.tmG.k₁
        · subst hkg1; simp
        · simp [hkg1]
    let e0 : EvalsTo C.cTM.step (initList C.cTM (L.map Mf.inputAlphabet.invFun)) (some c1) :=
      ⟨hMf_out.steps, by rw [hinit_eq]; exact hp0⟩
    let e1 : EvalsTo C.cTM.step c1
        (some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)) :=
      EvalsTo.trans C.cTM.step _ _ _
        ⟨Y.length + 1, by rw [hc1_eq]; exact hp1⟩
        ⟨Y.reverse.length + 1, hp2⟩
    let e2 : EvalsTo C.cTM.step (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)
        (some (haltList C.cTM (Z.map Mg.outputAlphabet.invFun))) :=
      ⟨hMg_out.steps, by rw [hcfg3_eq, ← hhalt_eq]; exact hp3⟩
    let eAll := EvalsTo.trans C.cTM.step _ _ _ e0 (EvalsTo.trans C.cTM.step _ _ _ e1 e2)
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    omega
  exact ⟨{
    tm := C.cTM
    inputAlphabet := Mf.inputAlphabet
    outputAlphabet := Mg.outputAlphabet
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩

/- ### 2. Pairing with identity `x ↦ (x, f x)` -/

private structure q1 where
  tmF : FinTM2
  inF : tmF.Γ tmF.k₀ ≃ Bool
  outF : tmF.Γ tmF.k₁ ≃ Bool

private abbrev q1.PK (D : q1) : Type := Fin 4 ⊕ D.tmF.K
private abbrev q1.PΛ (D : q1) : Type := Fin 5 ⊕ D.tmF.Λ
private abbrev q1.Pσ (D : q1) : Type := Option Bool × D.tmF.σ

private abbrev q1.pΓ (D : q1) : D.PK → Type
  | Sum.inl _ => Bool
  | Sum.inr kf => D.tmF.Γ kf

private def q1.liftF (D : q1) (next : D.PΛ) :
    TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ → TM2.Stmt D.pΓ D.PΛ D.Pσ
  | .push k f q => .push (Sum.inr k) (fun v => f v.2) (D.liftF next q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2)) (D.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2) (D.liftF next q₁) (D.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (l v.2))
  | .halt => .goto (fun _ => next)

private def q1.pStmt (D : q1) : D.PΛ → TM2.Stmt D.pΓ D.PΛ D.Pσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.push (Sum.inl 2) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2))
              (.goto (fun _ => Sum.inl 0)))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr D.tmF.k₀) (fun v => D.inF.invFun (v.1.getD false))
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr D.tmF.main)))
  | Sum.inl 2 =>
    .pop (Sum.inr D.tmF.k₁) (fun v o => (o.map D.outF.toFun, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 3) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 3))))
        (.push (Sum.inl 3) (fun _ => false)
          (.goto (fun _ => Sum.inl 4))))
  | Sum.inl 4 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 3) (fun v => v.1.getD false)
          (.push (Sum.inl 3) (fun _ => true)
            (.load (fun v => (none, v.2))
              (.goto (fun _ => Sum.inl 4)))))
        .halt)
  | Sum.inr lf => D.liftF (Sum.inl 2) (D.tmF.m lf)

private abbrev q1.pTM (D : q1) : FinTM2 where
  K := D.PK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 3
  Γ := D.pΓ
  Λ := D.PΛ
  main := Sum.inl 0
  σ := D.Pσ
  initialState := (none, D.tmF.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := D.pStmt

private abbrev q1.mkCfg (D : q1) (l : Option D.PΛ) (v : D.Pσ)
    (S : ∀ k : D.PK, List (D.pΓ k)) : D.pTM.Cfg :=
  ⟨l, v, S⟩

private abbrev q1.initVar (D : q1) : D.Pσ :=
  (none, D.tmF.initialState)

@[simp]
private def q1.mergeF (D : q1)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (Sf : ∀ kf, List (D.tmF.Γ kf)) : ∀ k : D.PK, List (D.pΓ k)
  | Sum.inr kf => Sf kf
  | other => baseStk other

private def q1.embedF (D : q1) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k)) (c : D.tmF.Cfg) : D.pTM.Cfg :=
  D.mkCfg
    (match c.l with
      | some lf => some (Sum.inr lf)
      | none => some next)
    (v1, c.var)
    (D.mergeF baseStk c.stk)

private lemma v0 (D : q1) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (q : TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ) (vf : D.tmF.σ) (Sf : ∀ kf, List (D.tmF.Γ kf)) :
    TM2.stepAux (D.liftF next q) (v1, vf) (D.mergeF baseStk Sf) =
      D.embedF next v1 baseStk (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [q1.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (f vf :: D.mergeF baseStk Sf (Sum.inr kf)) =
        D.mergeF baseStk (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [q1.liftF, TM2.stepAux, q1.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [q1.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (D.mergeF baseStk Sf (Sum.inr kf)).tail =
        D.mergeF baseStk (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [q1.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [q1.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl

private lemma w5 (D : q1) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (s : ℕ) (c c' : D.tmF.Cfg)
    (heval : (flip bind D.tmF.step)^[s] (some c) = some c') :
    (flip bind D.pTM.step)^[s] (some (D.embedF (Sum.inl 2) v1 baseStk c)) =
      some (D.embedF (Sum.inl 2) v1 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, q3] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind D.tmF.step)^[s] none = some c' at heval
      rw [t1] at heval; cases heval
    · change (flip bind D.tmF.step)^[s] (some (TM2.stepAux (D.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : D.pTM.step (D.embedF (Sum.inl 2) v1 baseStk ⟨some lf, vf, Sf⟩) =
          some (D.embedF (Sum.inl 2) v1 baseStk (TM2.stepAux (D.tmF.m lf) vf Sf)) :=
        congrArg some (v0 D (Sum.inl 2) v1 baseStk (D.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval

private lemma pairId_p0 (D : q1) (xs : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (h0 : S (Sum.inl 0) = xs) :
    ∃ S₁ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[xs.length + 1] (some (D.mkCfg (some (Sum.inl 0)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 1)) D.initVar S₁) ∧
      S₁ (Sum.inl 0) = [] ∧
      S₁ (Sum.inl 1) = xs.reverse ++ S (Sum.inl 1) ∧
      S₁ (Sum.inl 2) = xs.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 1 → k ≠ Sum.inl 2 → S₁ k = S k := by
  induction xs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) [], ?_, by simp, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, q3]
      change TM2.step D.pStmt ⟨some (Sum.inl 0), D.initVar, S⟩ =
        some ⟨some (Sum.inl 1), D.initVar, Function.update S (Sum.inl 0) []⟩
      simp [q1.pStmt, h0]
    · intro k hk0 _ _
      exact Function.update_of_ne hk0 _ _
  | cons b xs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) :=
      Function.update
        (Function.update (Function.update S (Sum.inl 0) xs) (Sum.inl 1) (b :: S (Sum.inl 1)))
        (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 0)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 0)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 0), D.initVar, S⟩ =
        some ⟨some (Sum.inl 0), D.initVar, S'⟩
      simp [q1.pStmt, h0, S']
    have hS'0 : S' (Sum.inl 0) = xs := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    have hS'2 : S' (Sum.inl 2) = b :: S (Sum.inl 2) := by simp [S']
    obtain ⟨S₁, heval, h10, h11, h12, h1other⟩ := ih S' hS'0
    refine ⟨S₁, ?_, h10, ?_, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, q3, hstep]; exact heval
    · rw [h11, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · rw [h12, hS'2, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk0 hk1 hk2
      rw [h1other k hk0 hk1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hk1, Function.update_of_ne hk0]

private lemma pairId_p1 (D : q1) (ys : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (h1 : S (Sum.inl 1) = ys) :
    ∃ S₂ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[ys.length + 1] (some (D.mkCfg (some (Sum.inl 1)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inr D.tmF.main)) D.initVar S₂) ∧
      S₂ (Sum.inl 1) = [] ∧
      S₂ (Sum.inr D.tmF.k₀) = ys.reverse.map D.inF.invFun ++ S (Sum.inr D.tmF.k₀) ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inr D.tmF.k₀ → S₂ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, q3]
      change TM2.step D.pStmt ⟨some (Sum.inl 1), D.initVar, S⟩ =
        some ⟨some (Sum.inr D.tmF.main), D.initVar, Function.update S (Sum.inl 1) []⟩
      simp [q1.pStmt, h1]
    · intro k hk1 _
      exact Function.update_of_ne hk1 _ _
  | cons b ys ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) ys)
      (Sum.inr D.tmF.k₀) (D.inF.invFun b :: S (Sum.inr D.tmF.k₀))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 1)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 1)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 1), D.initVar, S⟩ =
        some ⟨some (Sum.inl 1), D.initVar, S'⟩
      simp [q1.pStmt, h1, S']
    have hS'1 : S' (Sum.inl 1) = ys := by simp [S']
    have hS'kf : S' (Sum.inr D.tmF.k₀) = D.inF.invFun b :: S (Sum.inr D.tmF.k₀) := by simp [S']
    obtain ⟨S₂, heval, h21, h2kf, h2other⟩ := ih S' hS'1
    refine ⟨S₂, ?_, h21, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, q3, hstep]; exact heval
    · rw [h2kf, hS'kf, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk1 hkf
      rw [h2other k hk1 hkf]
      simp [S', Function.update_of_ne hkf, Function.update_of_ne hk1]

private lemma pairId_p2 (D : q1) (ws : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (hw : S (Sum.inr D.tmF.k₁) = ws.map D.outF.invFun) :
    ∃ S₄ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[ws.length + 1] (some (D.mkCfg (some (Sum.inl 2)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 3)) D.initVar S₄) ∧
      S₄ (Sum.inr D.tmF.k₁) = [] ∧
      S₄ (Sum.inl 1) = ws.reverse ++ S (Sum.inl 1) ∧
      ∀ k, k ≠ Sum.inr D.tmF.k₁ → k ≠ Sum.inl 1 → S₄ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr D.tmF.k₁) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, q3]
      change TM2.step D.pStmt ⟨some (Sum.inl 2), D.initVar, S⟩ =
        some ⟨some (Sum.inl 3), D.initVar, Function.update S (Sum.inr D.tmF.k₁) []⟩
      simp [q1.pStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inr D.tmF.k₁) (ws.map D.outF.invFun))
      (Sum.inl 1) (b :: S (Sum.inl 1))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 2)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 2)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 2), D.initVar, S⟩ =
        some ⟨some (Sum.inl 2), D.initVar, S'⟩
      simp [q1.pStmt, hw, S']
    have hS'kf1 : S' (Sum.inr D.tmF.k₁) = ws.map D.outF.invFun := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    obtain ⟨S₄, heval, h4kf1, h41, h4other⟩ := ih S' hS'kf1
    refine ⟨S₄, ?_, h4kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, q3, hstep]; exact heval
    · rw [h41, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk1
      rw [h4other k hkf1 hk1]
      simp [S', Function.update_of_ne hk1, Function.update_of_ne hkf1]

private lemma pairId_p3 (D : q1) (zs : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (hz : S (Sum.inl 1) = zs) :
    ∃ S₅ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[zs.length + 1] (some (D.mkCfg (some (Sum.inl 3)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 4)) D.initVar S₅) ∧
      S₅ (Sum.inl 1) = [] ∧
      S₅ (Sum.inl 3) = false :: (zs.reverse ++ S (Sum.inl 3)) ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inl 3 → S₅ k = S k := by
  induction zs generalizing S with
  | nil =>
    let S₅ : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) [])
      (Sum.inl 3) (false :: S (Sum.inl 3))
    refine ⟨S₅, ?_, by simp [S₅], by simp [S₅], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, q3]
      change TM2.step D.pStmt ⟨some (Sum.inl 3), D.initVar, S⟩ =
        some ⟨some (Sum.inl 4), D.initVar, S₅⟩
      simp [q1.pStmt, hz, S₅]
    · intro k hk1 hk3
      simp [S₅, Function.update_of_ne hk3, Function.update_of_ne hk1]
  | cons b zs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) zs)
      (Sum.inl 3) (b :: S (Sum.inl 3))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 3)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 3)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 3), D.initVar, S⟩ =
        some ⟨some (Sum.inl 3), D.initVar, S'⟩
      simp [q1.pStmt, hz, S']
    have hS'1 : S' (Sum.inl 1) = zs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = b :: S (Sum.inl 3) := by simp [S']
    obtain ⟨S₅, heval, h51, h53, h5other⟩ := ih S' hS'1
    refine ⟨S₅, ?_, h51, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, q3, hstep]; exact heval
    · rw [h53, hS'3, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk1 hk3
      rw [h5other k hk1 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk1]

private lemma pairId_p4 (D : q1) (rs acc : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k))
    (hr : S (Sum.inl 2) = rs) (hacc : S (Sum.inl 3) = acc) :
    ∃ S₆ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[rs.length + 1] (some (D.mkCfg (some (Sum.inl 4)) D.initVar S)) =
        some (D.mkCfg none D.initVar S₆) ∧
      S₆ (Sum.inl 2) = [] ∧
      S₆ (Sum.inl 3) = r6 rs acc ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inl 3 → S₆ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 2) [], ?_, by simp, by simp [r6, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, q3]
      change TM2.step D.pStmt ⟨some (Sum.inl 4), D.initVar, S⟩ =
        some ⟨none, D.initVar, Function.update S (Sum.inl 2) []⟩
      simp [q1.pStmt, hr]
    · intro k hk2 _
      exact Function.update_of_ne hk2 _ _
  | cons b rs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 2) rs)
      (Sum.inl 3) (true :: b :: S (Sum.inl 3))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 4)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 4)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 4), D.initVar, S⟩ =
        some ⟨some (Sum.inl 4), D.initVar, S'⟩
      simp [q1.pStmt, hr, S']
    have hS'2 : S' (Sum.inl 2) = rs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = true :: b :: acc := by simp [S', hacc]
    obtain ⟨S₆, heval, h62, h63, h6other⟩ := ih (true :: b :: acc) S' hS'2 hS'3
    refine ⟨S₆, ?_, h62, h63, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, q3, hstep]; exact heval
    · intro k hk2 hk3
      rw [h6other k hk2 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk2]

theorem isPolyTime_pairId {α β : Type}
    [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (x, f x)) := by
  rcases hf with ⟨Mf⟩
  let D : q1 := {
    tmF := Mf.tm
    inF := Mf.inputAlphabet
    outF := Mf.outputAlphabet
  }
  let Bf : ℕ := v8 D.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 5 + Mf.time + Polynomial.C 2 * polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime D.pTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α)).encode x))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := α × β)).encode (x, f x))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α)).encode x).length)) := fun x => by
    let L : List Bool := bitEncode x
    let Y : List Bool := bitEncode (f x)
    change Nonempty (TM2OutputsInTime D.pTM (List.map (Equiv.refl Bool).invFun L)
      (some (List.map (Equiv.refl Bool).invFun (delimit L ++ Y))) (totalTime.eval L.length))
    have hmapL : List.map (Equiv.refl Bool).invFun L = L := by simp [Equiv.refl]
    have hmapP : List.map (Equiv.refl Bool).invFun (delimit L ++ Y) = delimit L ++ Y := by
      simp [Equiv.refl]
    rw [hmapL, hmapP]
    have hMf_out : TM2OutputsInTime D.tmF (L.map D.inF.invFun)
        (some (Y.map D.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := t6 D.tmF hMf_out.steps _ _ hMf_out.evals_in_steps D.tmF.k₁
      rw [u4, List.length_map] at hlen1
      have hlen0 := t3 D.tmF (L.map D.inF.invFun) D.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    let c0 := initList D.pTM L
    have hc0_eq : c0 = D.mkCfg (some (Sum.inl 0)) D.initVar c0.stk := rfl
    have hc0_in : c0.stk (Sum.inl 0) = L := by simp [c0, q1.pTM, initList]
    have hc0_other : ∀ k : D.PK, k ≠ Sum.inl 0 → c0.stk k = [] := by
      intro k hk; simp [c0, q1.pTM, initList, hk]
    obtain ⟨S₁, hp0, hS1_0, hS1_1, hS1_2, hS1_other⟩ := pairId_p0 D L c0.stk hc0_in
    rw [hc0_other (Sum.inl 1) (by simp), List.append_nil] at hS1_1
    rw [hc0_other (Sum.inl 2) (by simp), List.append_nil] at hS1_2
    obtain ⟨S₂, hp1, hS2_1, hS2_kf0, hS2_other⟩ := pairId_p1 D L.reverse S₁ hS1_1
    have hS1_kf0 : S₁ (Sum.inr D.tmF.k₀) = [] := by
      rw [hS1_other _ (by simp) (by simp) (by simp)]; exact hc0_other _ (by simp)
    rw [List.reverse_reverse, hS1_kf0, List.append_nil] at hS2_kf0
    have hcfg2_eq : D.mkCfg (some (Sum.inr D.tmF.main)) D.initVar S₂ =
        D.embedF (Sum.inl 2) none S₂ (initList D.tmF (L.map D.inF.invFun)) := by
      dsimp [q1.embedF, q1.mkCfg, q1.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf)
      · rfl
      · by_cases hkf : kf = D.tmF.k₀
        · subst hkf; simp [hS2_kf0]
        · simp only [q1.mergeF, hkf, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkf]),
            hS1_other _ (by simp) (by simp) (by simp), hc0_other _ (by simp)]
    have hp2 := w5 D none S₂ hMf_out.steps _ _ hMf_out.evals_in_steps
    let c3 := D.embedF (Sum.inl 2) none S₂ (haltList D.tmF (Y.map D.outF.invFun))
    have hc3_eq : c3 = D.mkCfg (some (Sum.inl 2)) D.initVar c3.stk := rfl
    have hc3_kf1 : c3.stk (Sum.inr D.tmF.k₁) = Y.map D.outF.invFun := by
      dsimp [c3, q1.embedF]; simp [haltList]
    obtain ⟨S₄, hp3, hS4_kf1, hS4_1, hS4_other⟩ := pairId_p2 D Y c3.stk hc3_kf1
    have hc3_1 : c3.stk (Sum.inl 1) = [] := by
      dsimp [c3, q1.embedF]; exact hS2_1
    rw [hc3_1, List.append_nil] at hS4_1
    obtain ⟨S₅, hp4, hS5_1, hS5_3, hS5_other⟩ := pairId_p3 D Y.reverse S₄ hS4_1
    have hS4_3 : S₄ (Sum.inl 3) = [] := by
      rw [hS4_other _ (by simp) (by simp)]
      dsimp [c3, q1.embedF]
      rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
        hc0_other _ (by simp)]
    rw [List.reverse_reverse, hS4_3, List.append_nil] at hS5_3
    have hS5_2 : S₅ (Sum.inl 2) = L.reverse := by
      rw [hS5_other _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]
      dsimp [c3, q1.embedF]
      rw [hS2_other _ (by simp) (by simp)]; exact hS1_2
    obtain ⟨S₆, hp5, hS6_2, hS6_3, hS6_other⟩ :=
      pairId_p4 D L.reverse (false :: Y) S₅ hS5_2 hS5_3
    rw [u6] at hS6_3
    have hhalt_eq : D.mkCfg none D.initVar S₆ = haltList D.pTM (delimit L ++ Y) := by
      dsimp [q1.mkCfg, q1.initVar, haltList, q1.pTM]
      congr 1; funext k; rcases k with (i | kf)
      · fin_cases i
        · rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
            hS4_other _ (by simp) (by simp)]
          dsimp [c3, q1.embedF]
          rw [hS2_other _ (by simp) (by simp)]; exact hS1_0
        · rw [hS6_other _ (by simp) (by simp)]; exact hS5_1
        · exact hS6_2
        · simp [hS6_3]
      · simp only [show (Sum.inr kf : D.PK) ≠ Sum.inl 3 by simp, ↓reduceDIte]
        rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = D.tmF.k₁
        · subst hkf1; exact hS4_kf1
        · rw [hS4_other _ (by simp [hkf1]) (by simp)]
          dsimp [c3, q1.embedF, haltList]; simp [hkf1]
    let e0 : EvalsTo D.pTM.step c0 (some (D.mkCfg (some (Sum.inl 1)) D.initVar S₁)) :=
      ⟨L.length + 1, by rw [hc0_eq]; exact hp0⟩
    let e1 : EvalsTo D.pTM.step (D.mkCfg (some (Sum.inl 1)) D.initVar S₁) (some c3) :=
      EvalsTo.trans D.pTM.step _ _ _
        ⟨L.reverse.length + 1, hp1⟩
        ⟨hMf_out.steps, by rw [hcfg2_eq]; exact hp2⟩
    let e2 : EvalsTo D.pTM.step c3 (some (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)) :=
      EvalsTo.trans D.pTM.step _ _ _
        ⟨Y.length + 1, by rw [hc3_eq]; exact hp3⟩
        ⟨Y.reverse.length + 1, hp4⟩
    let e3 : EvalsTo D.pTM.step (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)
        (some (haltList D.pTM (delimit L ++ Y))) :=
      ⟨L.reverse.length + 1, by rw [← hhalt_eq]; exact hp5⟩
    let eAll := EvalsTo.trans D.pTM.step _ _ _ e0
      (EvalsTo.trans D.pTM.step _ _ _ e1 (EvalsTo.trans D.pTM.step _ _ _ e2 e3))
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, e3, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  exact ⟨{
    tm := D.pTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩

/- ### 3. Projections `Prod.fst`, `Prod.snd`, `dropFirst`, and Pairing -/

private abbrev r7 : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 1)))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 2))))
          .halt)

private abbrev r3 (l : Option (Fin 3)) (v : Option Bool) (s0 s1 : List Bool) :
    r7.Cfg :=
  ⟨l, v, fun i => if i = 0 then s0 else s1⟩

private lemma fst_phase0 (xs rest acc : List Bool) :
    (flip bind r7.step)^[xs.length + 1] (some (r3 (some 0) none (delimit xs ++ rest) acc)) =
      some (r3 (some 1) none rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, q3]
    change TM2.step r7.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [r7, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : r7.step (r3 (some 0) none (delimit (b :: xs) ++ rest) acc) =
        some (r3 (some 0) none (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step r7.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [r7, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, q3, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma fst_phase1 (rest s1 : List Bool) :
    (flip bind r7.step)^[rest.length + 1] (some (r3 (some 1) none rest s1)) =
      some (r3 (some 2) none [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, q3]
    change TM2.step r7.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [r7, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rest ih =>
    have hstep : r7.step (r3 (some 1) none (b :: rest) s1) =
        some (r3 (some 1) none rest s1) := by
      change TM2.step r7.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [r7, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, q3, hstep, ih]

private lemma fst_phase2 (zs acc : List Bool) :
    (flip bind r7.step)^[zs.length + 1] (some (r3 (some 2) none acc zs)) =
      some (r3 none none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, q3]
    change TM2.step r7.m ⟨some 2, none, _⟩ = some ⟨none, none, _⟩
    simp only [r7, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : r7.step (r3 (some 2) none acc (b :: zs)) =
        some (r3 (some 2) none (b :: acc) zs) := by
      change TM2.step r7.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [r7, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, q3, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  refine ⟨{
    tm := r7
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime r7 (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun X))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList r7 (delimit X ++ U) = r3 (some 0) none (delimit X ++ U) [] := rfl
  have hhalt : r3 none none X [] = haltList r7 X := rfl
  have hp0 := fst_phase0 X U []
  rw [List.append_nil] at hp0
  have hp1 := fst_phase1 U X.reverse
  have hp2 := fst_phase2 X.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp2
  let e0 : EvalsTo r7.step (initList r7 (delimit X ++ U))
      (some (r3 (some 1) none U X.reverse)) := ⟨X.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo r7.step (r3 (some 1) none U X.reverse)
      (some (r3 (some 2) none [] X.reverse)) := ⟨U.length + 1, hp1⟩
  let e2 : EvalsTo r7.step (r3 (some 2) none [] X.reverse)
      (some (haltList r7 X)) := ⟨X.reverse.length + 1, hp2⟩
  let eAll := EvalsTo.trans r7.step _ _ _ e0 (EvalsTo.trans r7.step _ _ _ e1 e2)
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
  rw [List.length_reverse, List.length_append, length_delimit]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private abbrev r5 : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ _ => none)
      (.pop () (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop () (fun _ _ => none)
            (.pop () (fun _ _ => none)
              (.goto (fun _ => ()))))
          (.load (fun _ => none) .halt)))

private abbrev t7 (l : Option Unit) (s : List Bool) : r5.Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma w4 (xs u v : List Bool) :
    (flip bind r5.step)^[xs.length + 1]
      (some (t7 (some ()) (delimit (delimit xs ++ u) ++ v))) =
      some (t7 none (delimit u ++ v)) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, q3]
    change TM2.step r5.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [r5, delimit, List.cons_append, TM2.step,
      TM2.stepAux, Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some,
      Bool.cond_false, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : r5.step
        (t7 (some ()) (delimit (delimit (b :: xs) ++ u) ++ v)) =
        some (t7 (some ()) (delimit (delimit xs ++ u) ++ v)) := by
      change TM2.step r5.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [r5, delimit, List.cons_append, TM2.step, TM2.stepAux,
        Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, q3, hstep, ih]

theorem isPolyTime_dropFirst {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ] :
    IsPolyTime (fun p : (α × β) × γ => (p.1.2, p.2)) := by
  refine ⟨{
    tm := r5
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1.1
  let U : List Bool := bitEncode p.1.2
  let V : List Bool := bitEncode p.2
  change TM2OutputsInTime r5
    (List.map (Equiv.refl Bool).invFun (delimit (delimit X ++ U) ++ V))
    (some (List.map (Equiv.refl Bool).invFun (delimit U ++ V)))
    ((Polynomial.X + Polynomial.C 1).eval (delimit (delimit X ++ U) ++ V).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList r5 (delimit (delimit X ++ U) ++ V) =
      t7 (some ()) (delimit (delimit X ++ U) ++ V) := rfl
  have hhalt : t7 none (delimit U ++ V) = haltList r5 (delimit U ++ V) := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact w4 X U V⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega

theorem isPolyTime_pair {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {a : α → β} {b : α → γ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (a x, b x)) := by
  have hp1 : IsPolyTime (fun x => (x, a x)) := isPolyTime_pairId ha
  have hbfst : IsPolyTime (fun p : α × β => b p.1) := isPolyTime_comp isPolyTime_fst hb
  have hp2 : IsPolyTime (fun p : α × β => (p, b p.1)) := isPolyTime_pairId hbfst
  have hp12 : IsPolyTime (fun x => ((x, a x), b x)) := isPolyTime_comp hp1 hp2
  exact isPolyTime_comp hp12 isPolyTime_dropFirst

private abbrev v7 : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ o => o)
      (.branch (fun v => v.getD false)
        (.pop () (fun _ _ => none)
          (.goto (fun _ => ())))
        (.load (fun _ => none) .halt))

private abbrev u1 (l : Option Unit) (s : List Bool) : v7.Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma snd_eval (xs u : List Bool) :
    (flip bind v7.step)^[xs.length + 1]
      (some (u1 (some ()) (delimit xs ++ u))) =
      some (u1 none u) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, q3]
    change TM2.step v7.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [v7, delimit, List.cons_append, List.nil_append, TM2.step, TM2.stepAux,
      Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : v7.step (u1 (some ()) (delimit (b :: xs) ++ u)) =
        some (u1 (some ()) (delimit xs ++ u)) := by
      change TM2.step v7.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [v7, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, q3, hstep, ih]

theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine ⟨{
    tm := v7
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime v7 (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun U))
    ((Polynomial.X + Polynomial.C 1).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList v7 (delimit X ++ U) = u1 (some ()) (delimit X ++ U) := rfl
  have hhalt : u1 none U = haltList v7 U := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact snd_eval X U⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega

/- ### 4. Bitstring Encoding and Step-Bound Helpers -/

private lemma r9 {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

private lemma q7 {α : Type} [BitstringEncoding α] (a : α) (as : List α) :
    bitEncode (a :: as) = delimit (bitEncode a) ++ bitEncode as := rfl

private lemma s8 (b : Bool) (bs : List Bool) :
    bitEncode (b :: bs) = true :: b :: false :: bitEncode bs := rfl

private lemma u5 {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, q7, ih, List.append_assoc]

private lemma r1 (bs : List Bool) :
    (bitEncode bs).length = 3 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [s8, List.length_cons, ih]; omega

private lemma t5 (xs rest : List Bool) :
    (delimit xs ++ rest).head?.isSome = true := by
  cases xs <;> rfl

private lemma u7 {α : Type*} (n : ℕ) (x : α) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ← ih]

private lemma v5 {α : Type*} {n1 n2 : ℕ} (h : n1 = n2)
    (f1 : Fin n1 → α) (f2 : Fin n2 → α)
    (hf : ∀ i : Fin n1, f1 i = f2 ⟨i.val, h ▸ i.isLt⟩) :
    List.ofFn f1 = List.ofFn f2 := by
  subst h
  congr 1
  funext i
  exact hf i

private def q0 {σ : Type*} (step : σ → Option σ) (m : ℕ) (c1 c2 : σ) : Prop :=
  ∃ s ≤ m, (flip bind step)^[s] (some c1) = some c2

private lemma q0.of_eq {σ : Type*} {step : σ → Option σ} {s : ℕ} {c1 c2 : σ}
    (h : (flip bind step)^[s] (some c1) = some c2) :
    q0 step s c1 c2 :=
  ⟨s, le_rfl, h⟩

private lemma q0.step1 {σ : Type*} {step : σ → Option σ} {c1 c2 : σ}
    (h : step c1 = some c2) :
    q0 step 1 c1 c2 :=
  ⟨1, le_rfl, h⟩

private lemma q0.trans {σ : Type*} {step : σ → Option σ} {m1 m2 : ℕ} {c1 c2 c3 : σ}
    (h1 : q0 step m1 c1 c2) (h2 : q0 step m2 c2 c3) :
    q0 step (m1 + m2) c1 c3 := by
  rcases h1 with ⟨s1, hs1, he1⟩
  rcases h2 with ⟨s2, hs2, he2⟩
  refine ⟨s1 + s2, Nat.add_le_add hs1 hs2, ?_⟩
  rw [Nat.add_comm, Function.iterate_add_apply, he1, he2]

private lemma q0.mono {σ : Type*} {step : σ → Option σ} {m1 m2 : ℕ} {c1 c2 : σ}
    (hm : m1 ≤ m2) (h : q0 step m1 c1 c2) :
    q0 step m2 c1 c2 := by
  rcases h with ⟨s, hs, he⟩
  exact ⟨s, le_trans hs hm, he⟩

/- ### 5. Unary Length Extraction `l ↦ List.replicate l.length false` -/

private abbrev q9 : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .peek 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 1 (fun _ => false)
            (.push 1 (fun _ => false)
              (.push 1 (fun _ => true)
                (.load (fun _ => none) (.goto (fun _ => 1))))))
          (.load (fun _ => none) .halt))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ _ => none) (.goto (fun _ => 1)))
          (.load (fun _ => none) (.goto (fun _ => 0))))

private abbrev r2 (l : Option (Fin 2)) (s0 s1 : List Bool) : q9.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma toUnary_skip (xs rest s1 : List Bool) :
    (flip bind q9.step)^[xs.length + 1]
      (some (r2 (some 1) (delimit xs ++ rest) s1)) =
      some (r2 (some 0) rest s1) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, q3]
    change TM2.step q9.m ⟨some 1, none, _⟩ = some ⟨some 0, none, _⟩
    simp only [q9, delimit, List.cons_append, List.nil_append, TM2.step, TM2.stepAux,
      ↓reduceIte, List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : q9.step (r2 (some 1) (delimit (b :: xs) ++ rest) s1) =
        some (r2 (some 1) (delimit xs ++ rest) s1) := by
      change TM2.step q9.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [q9, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, q3, hstep, ih]

private lemma toUnary_eval {α : Type} [BitstringEncoding α] (l : List α) (acc : List Bool) :
    q0 q9.step (2 * (bitEncode l).length + 1)
      (r2 (some 0) (bitEncode l) acc)
      (r2 none [] (bitEncode (List.replicate l.length false) ++ acc)) := by
  induction l generalizing acc with
  | nil =>
    have hstep : q9.step (r2 (some 0) [] acc) =
        some (r2 none [] acc) := by
      change TM2.step q9.m ⟨some 0, none, _⟩ = some ⟨none, none, _⟩
      simp only [q9, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil,
        Option.isSome_none, Bool.cond_false]
    simpa [r9] using q0.step1 hstep
  | cons a as ih =>
    have hhead := t5 (bitEncode a) (bitEncode as)
    have hstep0 : q9.step (r2 (some 0) (bitEncode (a :: as)) acc) =
        some (r2 (some 1) (delimit (bitEncode a) ++ bitEncode as)
          (true :: false :: false :: acc)) := by
      change TM2.step q9.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [q9, q7, TM2.step, TM2.stepAux, ↓reduceIte, hhead,
        Bool.cond_true, show (1 : Fin 2) ≠ 0 by decide, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    have hskip := q0.of_eq (toUnary_skip (bitEncode a) (bitEncode as)
      (true :: false :: false :: acc))
    have hrec := ih (true :: false :: false :: acc)
    have hcomb := q0.trans (q0.step1 hstep0) (q0.trans hskip hrec)
    have hout : bitEncode (List.replicate as.length false) ++ (true :: false :: false :: acc) =
        bitEncode (List.replicate (a :: as).length false) ++ acc := by
      rw [List.length_cons, u7, u5, List.append_assoc]
      rfl
    rw [hout] at hcomb
    refine q0.mono ?_ hcomb
    simp only [q7, List.length_append, length_delimit]
    omega

theorem isPolyTime_toUnary {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun l : List α => List.replicate l.length false) := by
  let timePoly : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 1
  have hout : ∀ l : List α, Nonempty (TM2OutputsInTime q9
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := List α)).encode l))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := List Bool)).encode (List.replicate l.length false))))
      (timePoly.eval ((BitstringEncoding.toEncoding (α := List α)).encode l).length)) := fun l => by
    let L : List Bool := bitEncode l
    let Out : List Bool := bitEncode (List.replicate l.length false)
    change Nonempty (TM2OutputsInTime q9 (List.map (Equiv.refl Bool).invFun L)
      (some (List.map (Equiv.refl Bool).invFun Out)) (timePoly.eval L.length))
    simp only [Equiv.refl, List.map_id]
    have hinit : initList q9 L = r2 (some 0) L [] := by
      dsimp [initList, r2, q9]
    have hhalt : r2 none [] Out = haltList q9 Out := by
      dsimp [haltList, r2, q9]
      congr 1; funext i; fin_cases i <;> rfl
    have hev := toUnary_eval l []
    rw [List.append_nil, ← hinit, hhalt] at hev
    rcases hev with ⟨s, hs, heval⟩
    refine ⟨⟨⟨s, heval⟩, ?_⟩⟩
    simp only [timePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    exact hs
  exact ⟨{
    tm := q9
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := timePoly
    outputsFun := fun l => Classical.choice (hout l)
  }⟩

/- ### 6. Flat-to-2D List Reshaping -/

private def q8 : List Bool → List ℚ → List ℚ × List ℚ
  | [], y => ([], y)
  | _ :: ut, [] =>
    let p := q8 ut []
    (0 :: p.1, p.2)
  | _ :: ut, q :: y =>
    let p := q8 ut y
    (q :: p.1, p.2)

private def r8 : List Bool → List Bool → List ℚ → List (List ℚ)
  | [], _, _ => []
  | _ :: uθ, ut, y =>
    let p := q8 ut y
    p.1 :: r8 uθ ut p.2

private def w3 (inp : List Bool × (List Bool × List ℚ)) : List (List ℚ) :=
  r8 inp.1 inp.2.1 inp.2.2

private lemma takeRow_spec (ut : List Bool) (y : List ℚ) :
    (q8 ut y).1 = List.ofFn (fun t : Fin ut.length => y[t.val]?.getD 0) ∧
    ∀ k : ℕ, (q8 ut y).2[k]? = y[ut.length + k]? := by
  induction ut generalizing y with
  | nil =>
    simp [q8]
  | cons _ ut ih =>
    rcases y with _ | ⟨q, y⟩
    · obtain ⟨h1, h2⟩ := ih []
      refine ⟨?_, fun k => by simpa [q8] using h2 k⟩
      simp only [q8, h1, List.length_cons, List.ofFn_succ, List.getElem?_nil, Option.getD_none]
    · obtain ⟨h1, h2⟩ := ih y
      refine ⟨?_, ?_⟩
      · simp only [q8, h1, List.length_cons, List.ofFn_succ, Fin.val_zero, Fin.val_succ]
        rfl
      · intro k
        simp only [q8, h2 k, List.length_cons, Nat.succ_add]
        rfl

private lemma takeRows_eq (uθ ut : List Bool) (y : List ℚ) :
    r8 uθ ut y = List.ofFn fun θ : Fin uθ.length =>
      List.ofFn fun t : Fin ut.length =>
        y[θ.val * ut.length + t.val]?.getD 0 := by
  induction uθ generalizing y with
  | nil =>
    simp [r8]
  | cons _ uθ ih =>
    obtain ⟨h1, h2⟩ := takeRow_spec ut y
    simp only [r8, h1, ih (q8 ut y).2, List.length_cons, List.ofFn_succ,
      Fin.val_zero, Fin.val_succ, zero_mul, zero_add]
    congr 1
    congr 1; funext θ
    congr 1; funext t
    rw [h2]
    have hidx : ut.length + (θ.val * ut.length + t.val) = (θ.val + 1) * ut.length + t.val := by
      ring
    rw [hidx]

private def z0 : List Bool := delimit (bitEncode (0 : ℚ))

private lemma t4 (ut : List Bool) (y : List ℚ) (B : ℕ)
    (hy : (bitEncode y).length ≤ B) :
    (bitEncode (q8 ut y).1).length ≤ ut.length * (B + z0.length) ∧
    (bitEncode (q8 ut y).2).length ≤ (bitEncode y).length := by
  induction ut generalizing y with
  | nil =>
    simp [q8, r9]
  | cons _ ut ih =>
    rcases y with _ | ⟨q, y⟩
    · obtain ⟨h1, h2⟩ := ih [] (by simp [r9])
      refine ⟨?_, h2⟩
      simp only [q8, q7, List.length_append, List.length_cons]
      change z0.length + (bitEncode (q8 ut []).1).length ≤ (ut.length + 1) * (B + z0.length)
      rw [Nat.succ_mul]
      omega
    · have hqy : (bitEncode (q :: y)).length =
          (delimit (bitEncode q)).length + (bitEncode y).length := by
        simp [q7]
      have hy' : (bitEncode y).length ≤ B := by omega
      obtain ⟨h1, h2⟩ := ih y hy'
      refine ⟨?_, by simp only [q8]; omega⟩
      simp only [q8, q7, List.length_append, List.length_cons]
      rw [Nat.succ_mul]
      omega

private lemma u3 (uθ ut : List Bool) (y : List ℚ) (B : ℕ)
    (hy : (bitEncode y).length ≤ B) :
    (bitEncode (r8 uθ ut y)).length ≤
      uθ.length * (2 * (ut.length * (B + z0.length)) + 1) := by
  induction uθ generalizing y with
  | nil =>
    simp [r8, r9]
  | cons _ uθ ih =>
    obtain ⟨hrow, hrest⟩ := t4 ut y B hy
    have hrec := ih (q8 ut y).2 (le_trans hrest hy)
    simp only [r8, q7, List.length_append, length_delimit, List.length_cons]
    rw [Nat.add_one_mul uθ.length]
    omega

private def t0 : List Bool → List Bool → List Bool
  | [], acc => false :: acc
  | b :: bs, acc => t0 bs (b :: true :: acc)

private lemma w1 (L acc : List Bool) :
    t0 L acc = (delimit L).reverse ++ acc := by
  induction L generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    simp only [t0, ih, delimit, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append]

private def v6 (k : Fin 8) : List Bool →
    TM2.Stmt (fun _ : Fin 8 => Bool) (Fin 13) (Option Bool) →
    TM2.Stmt (fun _ : Fin 8 => Bool) (Fin 13) (Option Bool)
  | [], q => q
  | b :: bs, q => .push k (fun _ => b) (v6 k bs q)

private lemma w2 (k : Fin 8) (bs : List Bool)
    (q : TM2.Stmt (fun _ : Fin 8 => Bool) (Fin 13) (Option Bool))
    (v : Option Bool) (S : Fin 8 → List Bool) :
    TM2.stepAux (v6 k bs q) v S =
      TM2.stepAux q v (Function.update S k (bs.reverse ++ S k)) := by
  induction bs generalizing S with
  | nil =>
    simp [v6]
  | cons b bs ih =>
    simp only [v6, TM2.stepAux, ih]
    congr 1
    funext i
    by_cases hi : i = k
    · subst hi
      simp [List.reverse_cons, List.append_assoc]
    · simp [hi]

private def t2 (kSrc kDst : Fin 8) (lSelf lNext : Fin 13) :
    TM2.Stmt (fun _ : Fin 8 => Bool) (Fin 13) (Option Bool) :=
  .pop kSrc (fun _ o => o)
    (.branch (fun v => v.getD false)
      (.pop kSrc (fun _ o => o)
        (.push kDst (fun v => v.getD false)
          (.load (fun _ => none) (.goto (fun _ => lSelf)))))
      (.load (fun _ => none) (.goto (fun _ => lNext))))

private def u2 (kSrc kDst : Fin 8) (lSelf lNext : Fin 13) :
    TM2.Stmt (fun _ : Fin 8 => Bool) (Fin 13) (Option Bool) :=
  .pop kSrc (fun _ o => o)
    (.branch (fun v => v.isSome)
      (.push kDst (fun v => v.getD false)
        (.load (fun _ => none) (.goto (fun _ => lSelf))))
      (.load (fun _ => none) (.goto (fun _ => lNext))))

private def u0 (kSrc : Fin 8) (lSelf lNext : Fin 13) :
    TM2.Stmt (fun _ : Fin 8 => Bool) (Fin 13) (Option Bool) :=
  .pop kSrc (fun _ o => o)
    (.branch (fun v => v.isSome)
      (.load (fun _ => none) (.goto (fun _ => lSelf)))
      (.load (fun _ => none) (.goto (fun _ => lNext))))

private def r4 : Fin 13 → TM2.Stmt (fun _ : Fin 8 => Bool) (Fin 13) (Option Bool)
  | 0 => t2 0 4 0 1
  | 1 => u2 4 1 1 2
  | 2 => t2 0 2 2 3
  | 3 =>
    .pop 1 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.pop 1 (fun _ _ => none)
          (.pop 1 (fun _ _ => none)
            (.load (fun _ => none) (.goto (fun _ => 4)))))
        (.load (fun _ => none) (.goto (fun _ => 10))))
  | 4 =>
    .pop 2 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 4 (fun v => v.getD false)
          (.push 3 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 4)))))
        (.load (fun _ => none) (.goto (fun _ => 5))))
  | 5 => u2 4 2 5 6
  | 6 =>
    .pop 3 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.pop 3 (fun _ _ => none)
          (.pop 3 (fun _ _ => none)
            (.peek 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.load (fun _ => none) (.goto (fun _ => 7)))
                (v6 5 z0 (.load (fun _ => none) (.goto (fun _ => 6))))))))
        (.load (fun _ => none) (.goto (fun _ => 8))))
  | 7 =>
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.getD false)
        (.push 5 (fun _ => true)
          (.pop 0 (fun _ o => o)
            (.push 5 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 7))))))
        (.push 5 (fun _ => false)
          (.load (fun _ => none) (.goto (fun _ => 6)))))
  | 8 => u2 5 4 8 9
  | 9 =>
    .pop 4 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 6 (fun _ => true)
          (.push 6 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 9)))))
        (.push 6 (fun _ => false)
          (.load (fun _ => none) (.goto (fun _ => 3)))))
  | 10 => u0 0 10 11
  | 11 => u0 2 11 12
  | 12 =>
    .pop 6 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 7 (fun v => v.getD false)
          (.load (fun _ => none) (.goto (fun _ => 12))))
        (.load (fun _ => none) .halt))

private abbrev q5 : FinTM2 where
  K := Fin 8
  k₀ := 0
  k₁ := 7
  Γ _ := Bool
  Λ := Fin 13
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := r4

private abbrev q4 (l : Option (Fin 13)) (S : Fin 8 → List Bool) : q5.Cfg :=
  ⟨l, none, S⟩

private def q6 (s0 s1 s2 s3 s4 s5 s6 s7 : List Bool) : Fin 8 → List Bool
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | 4 => s4
  | 5 => s5
  | 6 => s6
  | 7 => s7

private lemma w7 (s0 s1 s2 a b c d s4 s5 s6 s7 : List Bool) :
    Function.update (Function.update (Function.update
      (q6 s0 s1 s2 a s4 s5 s6 s7) 3 b) 3 c) 3 d =
      q6 s0 s1 s2 d s4 s5 s6 s7 := by
  funext i; fin_cases i <;> rfl

private lemma t8 (kSrc kDst : Fin 8) (lSelf lNext : Fin 13)
    (hm : r4 lSelf = t2 kSrc kDst lSelf lNext) (hne : kSrc ≠ kDst)
    (xs rest : List Bool) (S : Fin 8 → List Bool) (hSrc : S kSrc = delimit xs ++ rest) :
    q0 q5.step (xs.length + 1)
      (q4 (some lSelf) S)
      (q4 (some lNext)
        (Function.update (Function.update S kSrc rest) kDst (xs.reverse ++ S kDst))) := by
  induction xs generalizing S with
  | nil =>
    have hstep : q5.step (q4 (some lSelf) S) =
        some (q4 (some lNext)
          (Function.update (Function.update S kSrc rest) kDst ([] ++ S kDst))) := by
      change TM2.step r4 ⟨some lSelf, none, S⟩ = _
      simp only [TM2.step, hm, t2, TM2.stepAux, hSrc, delimit, List.cons_append,
        List.nil_append, List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons]
      dsimp only [q4]
      congr 2
      funext i
      by_cases hi : i = kDst
      · subst hi; simp [hne.symm]
      · simp [hi]
    simpa using q0.step1 hstep
  | cons b xs ih =>
    let S' := Function.update (Function.update S kSrc (delimit xs ++ rest)) kDst (b :: S kDst)
    have hstep : q5.step (q4 (some lSelf) S) = some (q4 (some lSelf) S') := by
      change TM2.step r4 ⟨some lSelf, none, S⟩ = _
      simp only [TM2.step, hm, t2, TM2.stepAux, hSrc, delimit, List.cons_append,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self]
      dsimp only [q4]
      congr 2
      funext i
      by_cases hi1 : i = kDst
      · subst hi1; simp [S', hne.symm]
      · by_cases hi2 : i = kSrc
        · subst hi2; simp [S', hi1]
        · simp [S', hi1, hi2]
    have hSrc' : S' kSrc = delimit xs ++ rest := by simp [S', hne]
    have hrec := ih S' hSrc'
    have hcomb := q0.trans (q0.step1 hstep) hrec
    have heqS : Function.update (Function.update S' kSrc rest) kDst (xs.reverse ++ S' kDst) =
        Function.update (Function.update S kSrc rest) kDst ((b :: xs).reverse ++ S kDst) := by
      funext i
      by_cases hi1 : i = kDst
      · subst hi1; simp [S', List.reverse_cons, List.append_assoc]
      · by_cases hi2 : i = kSrc
        · subst hi2; simp [S', hi1]
        · simp [S', hi1, hi2]
    rw [heqS] at hcomb
    refine q0.mono ?_ hcomb
    simp only [List.length_cons]
    omega

private lemma t9 (kSrc kDst : Fin 8) (lSelf lNext : Fin 13)
    (hm : r4 lSelf = u2 kSrc kDst lSelf lNext) (hne : kSrc ≠ kDst)
    (xs : List Bool) (S : Fin 8 → List Bool) (hSrc : S kSrc = xs) :
    q0 q5.step (xs.length + 1)
      (q4 (some lSelf) S)
      (q4 (some lNext)
        (Function.update (Function.update S kSrc []) kDst (xs.reverse ++ S kDst))) := by
  induction xs generalizing S with
  | nil =>
    have hstep : q5.step (q4 (some lSelf) S) =
        some (q4 (some lNext)
          (Function.update (Function.update S kSrc []) kDst ([] ++ S kDst))) := by
      change TM2.step r4 ⟨some lSelf, none, S⟩ = _
      simp only [TM2.step, hm, u2, TM2.stepAux, hSrc, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      dsimp only [q4]
      congr 2
      funext i
      by_cases hi : i = kDst
      · subst hi; simp [hne.symm]
      · simp [hi]
    simpa using q0.step1 hstep
  | cons b xs ih =>
    let S' := Function.update (Function.update S kSrc xs) kDst (b :: S kDst)
    have hstep : q5.step (q4 (some lSelf) S) = some (q4 (some lSelf) S') := by
      change TM2.step r4 ⟨some lSelf, none, S⟩ = _
      simp only [TM2.step, hm, u2, TM2.stepAux, hSrc, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.getD_some]
      dsimp only [q4]
      congr 2
      funext i
      by_cases hi1 : i = kDst
      · subst hi1; simp [S', hne.symm]
      · by_cases hi2 : i = kSrc
        · subst hi2; simp [S', hi1]
        · simp [S', hi1, hi2]
    have hSrc' : S' kSrc = xs := by simp [S', hne]
    have hrec := ih S' hSrc'
    have hcomb := q0.trans (q0.step1 hstep) hrec
    have heqS : Function.update (Function.update S' kSrc []) kDst (xs.reverse ++ S' kDst) =
        Function.update (Function.update S kSrc []) kDst ((b :: xs).reverse ++ S kDst) := by
      funext i
      by_cases hi1 : i = kDst
      · subst hi1; simp [S', List.reverse_cons, List.append_assoc]
      · by_cases hi2 : i = kSrc
        · subst hi2; simp [S', hi1]
        · simp [S', hi1, hi2]
    rw [heqS] at hcomb
    refine q0.mono ?_ hcomb
    simp only [List.length_cons]
    omega

private lemma v4 (kSrc : Fin 8) (lSelf lNext : Fin 13)
    (hm : r4 lSelf = u0 kSrc lSelf lNext)
    (xs : List Bool) (S : Fin 8 → List Bool) (hSrc : S kSrc = xs) :
    q0 q5.step (xs.length + 1)
      (q4 (some lSelf) S)
      (q4 (some lNext) (Function.update S kSrc [])) := by
  induction xs generalizing S with
  | nil =>
    have hstep : q5.step (q4 (some lSelf) S) =
        some (q4 (some lNext) (Function.update S kSrc [])) := by
      change TM2.step r4 ⟨some lSelf, none, S⟩ = _
      simp only [TM2.step, hm, u0, TM2.stepAux, hSrc, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      rfl
    simpa using q0.step1 hstep
  | cons b xs ih =>
    let S' := Function.update S kSrc xs
    have hstep : q5.step (q4 (some lSelf) S) = some (q4 (some lSelf) S') := by
      change TM2.step r4 ⟨some lSelf, none, S⟩ = _
      simp only [TM2.step, hm, u0, TM2.stepAux, hSrc, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons]
      rfl
    have hrec := ih S' (by simp [S'])
    have hcomb := q0.trans (q0.step1 hstep) hrec
    have heqS : Function.update S' kSrc [] = Function.update S kSrc [] := by
      funext i
      by_cases hi : i = kSrc
      · subst hi; simp [S']
      · simp [S', hi]
    rw [heqS] at hcomb
    refine q0.mono ?_ hcomb
    simp only [List.length_cons]
    omega

private lemma eval_state4 (xs s0 s1 acc3 acc4 s5 s6 s7 : List Bool) :
    q0 q5.step (xs.length + 1)
      (q4 (some 4) (q6 s0 s1 xs acc3 acc4 s5 s6 s7))
      (q4 (some 5) (q6 s0 s1 [] (xs.reverse ++ acc3) (xs.reverse ++ acc4) s5 s6 s7)) := by
  induction xs generalizing acc3 acc4 with
  | nil =>
    have hstep : q5.step (q4 (some 4) (q6 s0 s1 [] acc3 acc4 s5 s6 s7)) =
        some (q4 (some 5) (q6 s0 s1 [] acc3 acc4 s5 s6 s7)) := by
      change TM2.step r4 ⟨some 4, none, _⟩ = _
      simp only [TM2.step, r4, TM2.stepAux, q6, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      dsimp only [q4]; congr 2; funext i; fin_cases i <;> rfl
    simpa using q0.step1 hstep
  | cons b xs ih =>
    have hstep : q5.step (q4 (some 4) (q6 s0 s1 (b :: xs) acc3 acc4 s5 s6 s7)) =
        some (q4 (some 4) (q6 s0 s1 xs (b :: acc3) (b :: acc4) s5 s6 s7)) := by
      change TM2.step r4 ⟨some 4, none, _⟩ = _
      simp only [TM2.step, r4, TM2.stepAux, q6, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.getD_some]
      dsimp only [q4]; congr 2; funext i; fin_cases i <;> rfl
    have hcomb := q0.trans (q0.step1 hstep) (ih (b :: acc3) (b :: acc4))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hcomb ⊢
    refine q0.mono ?_ hcomb
    simp only [List.length_cons]
    omega

private lemma eval_state7 (qs rest s1 s2 s3 s4 acc s6 s7 : List Bool) :
    q0 q5.step (qs.length + 1)
      (q4 (some 7) (q6 (delimit qs ++ rest) s1 s2 s3 s4 acc s6 s7))
      (q4 (some 6) (q6 rest s1 s2 s3 s4 ((delimit qs).reverse ++ acc) s6 s7)) := by
  induction qs generalizing acc with
  | nil =>
    have hstep : q5.step (q4 (some 7) (q6 (delimit [] ++ rest) s1 s2 s3 s4 acc s6 s7)) =
        some (q4 (some 6) (q6 rest s1 s2 s3 s4 (false :: acc) s6 s7)) := by
      change TM2.step r4 ⟨some 7, none, _⟩ = _
      simp only [TM2.step, r4, TM2.stepAux, q6, delimit, List.cons_append, List.nil_append,
        List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons]
      dsimp only [q4]; congr 2; funext i; fin_cases i <;> rfl
    simpa [delimit] using q0.step1 hstep
  | cons b qs ih =>
    have hstep : q5.step
        (q4 (some 7) (q6 (delimit (b :: qs) ++ rest) s1 s2 s3 s4 acc s6 s7)) =
        some (q4 (some 7) (q6 (delimit qs ++ rest) s1 s2 s3 s4 (b :: true :: acc) s6 s7)) := by
      change TM2.step r4 ⟨some 7, none, _⟩ = _
      simp only [TM2.step, r4, TM2.stepAux, q6, delimit, List.cons_append, List.head?_cons,
        Option.getD_some, Bool.cond_true, List.tail_cons]
      dsimp only [q4]; congr 2; funext i; fin_cases i <;> rfl
    have hcomb := q0.trans (q0.step1 hstep) (ih (b :: true :: acc))
    have hrev : (delimit qs).reverse ++ (b :: true :: acc) =
        (delimit (b :: qs)).reverse ++ acc := by
      simp [delimit, List.reverse_cons, List.append_assoc]
    rw [hrev] at hcomb
    refine q0.mono ?_ hcomb
    simp only [List.length_cons]
    omega

private lemma eval_state6 (ut : List Bool) (y : List ℚ) (B : ℕ) (hy : (bitEncode y).length ≤ B)
    (s1 s2 acc s6 s7 : List Bool) :
    q0 q5.step (ut.length * (B + 2) + 1)
      (q4 (some 6) (q6 (bitEncode y) s1 s2 (bitEncode ut) [] acc s6 s7))
      (q4 (some 8) (q6 (bitEncode (q8 ut y).2) s1 s2 [] []
        ((bitEncode (q8 ut y).1).reverse ++ acc) s6 s7)) := by
  induction ut generalizing y acc with
  | nil =>
    have hstep : q5.step (q4 (some 6) (q6 (bitEncode y) s1 s2 [] [] acc s6 s7)) =
        some (q4 (some 8) (q6 (bitEncode y) s1 s2 [] [] acc s6 s7)) := by
      change TM2.step r4 ⟨some 6, none, _⟩ = _
      simp only [TM2.step, r4, TM2.stepAux, q6, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      dsimp only [q4]; congr 2; funext i; fin_cases i <;> rfl
    simpa [q8, r9] using q0.step1 hstep
  | cons b ut ih =>
    rcases y with _ | ⟨q, y⟩
    · have hstep : q5.step
          (q4 (some 6) (q6 [] s1 s2 (bitEncode (b :: ut)) [] acc s6 s7)) =
          some (q4 (some 6) (q6 [] s1 s2 (bitEncode ut) [] (z0.reverse ++ acc) s6 s7)) := by
        rw [s8]
        change TM2.step r4 ⟨some 6, none, _⟩ = _
        simp only [TM2.step, r4, TM2.stepAux, q6, List.head?_cons, Option.isSome_some,
          Bool.cond_true, List.tail_cons, w7, List.head?_nil, Option.isSome_none,
          Bool.cond_false, w2]
        dsimp only [q4]; congr 2; funext i; fin_cases i <;> rfl
      have hrec := ih [] (by simp [r9]) (z0.reverse ++ acc)
      have hcomb := q0.trans (q0.step1 hstep) hrec
      have hout : (bitEncode (q8 ut []).1).reverse ++ (z0.reverse ++ acc) =
          (bitEncode (q8 (b :: ut) []).1).reverse ++ acc := by
        simp [q8, q7, z0, List.reverse_append, List.append_assoc]
      rw [hout] at hcomb
      change q0 q5.step ((b :: ut).length * (B + 2) + 1) _ _
      refine q0.mono ?_ hcomb
      simp only [List.length_cons, Nat.succ_mul]
      omega
    · have hqy : (bitEncode (q :: y)).length =
          2 * (bitEncode q).length + 1 + (bitEncode y).length := by
        simp [q7]
      have hy' : (bitEncode y).length ≤ B := by omega
      have hhead := t5 (bitEncode q) (bitEncode y)
      have hstep : q5.step
          (q4 (some 6) (q6 (bitEncode (q :: y)) s1 s2 (bitEncode (b :: ut)) [] acc s6 s7)) =
          some (q4 (some 7)
            (q6 (delimit (bitEncode q) ++ bitEncode y) s1 s2 (bitEncode ut) [] acc s6 s7)) := by
        rw [q7, s8]
        change TM2.step r4 ⟨some 6, none, _⟩ = _
        simp only [TM2.step, r4, TM2.stepAux, q6, List.head?_cons, Option.isSome_some,
          Bool.cond_true, List.tail_cons, w7, hhead]
        rfl
      have hcopy := eval_state7 (bitEncode q) (bitEncode y) s1 s2 (bitEncode ut) [] acc s6 s7
      have hrec := ih y hy' ((delimit (bitEncode q)).reverse ++ acc)
      have hcomb := q0.trans (q0.step1 hstep) (q0.trans hcopy hrec)
      have hout : (bitEncode (q8 ut y).1).reverse ++ ((delimit (bitEncode q)).reverse ++ acc) =
          (bitEncode (q8 (b :: ut) (q :: y)).1).reverse ++ acc := by
        simp [q8, q7, List.reverse_append, List.append_assoc]
      rw [hout] at hcomb
      change q0 q5.step ((b :: ut).length * (B + 2) + 1) _ _
      refine q0.mono ?_ hcomb
      simp only [List.length_cons, Nat.succ_mul]
      omega

private lemma eval_state9 (xs s0 s1 s2 s3 s5 acc6 s7 : List Bool) :
    q0 q5.step (xs.length + 1)
      (q4 (some 9) (q6 s0 s1 s2 s3 xs s5 acc6 s7))
      (q4 (some 3) (q6 s0 s1 s2 s3 [] s5 ((delimit xs).reverse ++ acc6) s7)) := by
  suffices h : q0 q5.step (xs.length + 1)
      (q4 (some 9) (q6 s0 s1 s2 s3 xs s5 acc6 s7))
      (q4 (some 3) (q6 s0 s1 s2 s3 [] s5 (t0 xs acc6) s7)) by
    rwa [w1] at h
  induction xs generalizing acc6 with
  | nil =>
    have hstep : q5.step (q4 (some 9) (q6 s0 s1 s2 s3 [] s5 acc6 s7)) =
        some (q4 (some 3) (q6 s0 s1 s2 s3 [] s5 (false :: acc6) s7)) := by
      change TM2.step r4 ⟨some 9, none, _⟩ = _
      simp only [TM2.step, r4, TM2.stepAux, q6, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      dsimp only [q4]; congr 2; funext i; fin_cases i <;> rfl
    simpa [t0] using q0.step1 hstep
  | cons b xs ih =>
    have hstep : q5.step (q4 (some 9) (q6 s0 s1 s2 s3 (b :: xs) s5 acc6 s7)) =
        some (q4 (some 9) (q6 s0 s1 s2 s3 xs s5 (b :: true :: acc6) s7)) := by
      change TM2.step r4 ⟨some 9, none, _⟩ = _
      simp only [TM2.step, r4, TM2.stepAux, q6, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.getD_some, Function.update_self]
      dsimp only [q4]; congr 2; funext i; fin_cases i <;> rfl
    have hcomb := q0.trans (q0.step1 hstep) (ih (b :: true :: acc6))
    refine q0.mono ?_ hcomb
    simp only [List.length_cons]
    omega

private def s9 (m B : ℕ) : ℕ :=
  1 + (3 * m + 1) + (3 * m + 1) + (m * (B + 2) + 1) +
    (m * (B + z0.length) + 1) + (m * (B + z0.length) + 1)

private lemma eval_state3 (uθ ut : List Bool) (y : List ℚ) (B : ℕ) (hy : (bitEncode y).length ≤ B)
    (acc6 : List Bool) :
    ∃ yRem : List ℚ, (bitEncode yRem).length ≤ B ∧
      q0 q5.step (uθ.length * s9 ut.length B + 1)
        (q4 (some 3) (q6 (bitEncode y) (bitEncode uθ) (bitEncode ut).reverse [] [] [] acc6 []))
        (q4 (some 10) (q6 (bitEncode yRem) [] (bitEncode ut).reverse [] [] []
          ((bitEncode (r8 uθ ut y)).reverse ++ acc6) [])) := by
  induction uθ generalizing y acc6 with
  | nil =>
    refine ⟨y, hy, ?_⟩
    have hstep : q5.step
        (q4 (some 3) (q6 (bitEncode y) [] (bitEncode ut).reverse [] [] [] acc6 [])) =
        some (q4 (some 10) (q6 (bitEncode y) [] (bitEncode ut).reverse [] [] [] acc6 [])) := by
      change TM2.step r4 ⟨some 3, none, _⟩ = _
      simp only [TM2.step, r4, TM2.stepAux, q6, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      dsimp only [q4]; congr 2; funext i; fin_cases i <;> rfl
    simpa [r8, r9] using q0.step1 hstep
  | cons b uθ ih =>
    let row := (q8 ut y).1
    let y' := (q8 ut y).2
    obtain ⟨hrowLen, hy'Len0⟩ := t4 ut y B hy
    have hy' : (bitEncode y').length ≤ B := le_trans hy'Len0 hy
    have h34 : q5.step
        (q4 (some 3)
          (q6 (bitEncode y) (bitEncode (b :: uθ)) (bitEncode ut).reverse [] [] [] acc6 [])) =
        some (q4 (some 4)
          (q6 (bitEncode y) (bitEncode uθ) (bitEncode ut).reverse [] [] [] acc6 [])) := by
      change TM2.step r4 ⟨some 3, none, _⟩ = _
      simp only [TM2.step, r4, TM2.stepAux, q6, s8, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, Function.update_self]
      dsimp only [q4]; congr 2; funext i; fin_cases i <;> rfl
    have h45 := eval_state4 (bitEncode ut).reverse (bitEncode y) (bitEncode uθ) [] [] [] acc6 []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse,
      r1] at h45
    have h56_raw := t9 4 2 5 6 rfl (by decide) (bitEncode ut)
      (q6 (bitEncode y) (bitEncode uθ) [] (bitEncode ut) (bitEncode ut) [] acc6 []) rfl
    dsimp only [q6] at h56_raw
    have h56_eq : Function.update (Function.update
        (q6 (bitEncode y) (bitEncode uθ) [] (bitEncode ut) (bitEncode ut) [] acc6 []) 4 [])
        2 ((bitEncode ut).reverse ++ []) =
        q6 (bitEncode y) (bitEncode uθ) (bitEncode ut).reverse (bitEncode ut) [] [] acc6 [] := by
      simp only [List.append_nil]
      funext i; fin_cases i <;> rfl
    rw [h56_eq, r1] at h56_raw
    have h68 := eval_state6 ut y B hy (bitEncode uθ) (bitEncode ut).reverse [] acc6 []
    rw [List.append_nil] at h68
    have h89_raw := t9 5 4 8 9 rfl (by decide) (bitEncode row).reverse
      (q6 (bitEncode y') (bitEncode uθ) (bitEncode ut).reverse [] [] (bitEncode row).reverse
        acc6 []) rfl
    dsimp only [q6] at h89_raw
    have h89_eq : Function.update (Function.update
        (q6 (bitEncode y') (bitEncode uθ) (bitEncode ut).reverse [] [] (bitEncode row).reverse
          acc6 []) 5 [])
        4 ((bitEncode row).reverse.reverse ++ []) =
        q6 (bitEncode y') (bitEncode uθ) (bitEncode ut).reverse [] (bitEncode row) [] acc6 [] := by
      simp only [List.reverse_reverse, List.append_nil]
      funext i; fin_cases i <;> rfl
    rw [h89_eq, List.length_reverse] at h89_raw
    have h89 := q0.mono (Nat.add_le_add_right hrowLen 1) h89_raw
    have h93_raw := eval_state9 (bitEncode row) (bitEncode y') (bitEncode uθ)
      (bitEncode ut).reverse [] [] acc6 []
    have h93 := q0.mono (Nat.add_le_add_right hrowLen 1) h93_raw
    have honeRow : q0 q5.step (s9 ut.length B)
        (q4 (some 3)
          (q6 (bitEncode y) (bitEncode (b :: uθ)) (bitEncode ut).reverse [] [] [] acc6 []))
        (q4 (some 3)
          (q6 (bitEncode y') (bitEncode uθ) (bitEncode ut).reverse [] [] []
            ((delimit (bitEncode row)).reverse ++ acc6) [])) := by
      have hc := q0.trans (q0.step1 h34)
        (q0.trans h45 (q0.trans h56_raw
          (q0.trans h68 (q0.trans h89 h93))))
      refine q0.mono ?_ hc
      dsimp only [s9]
      omega
    obtain ⟨yRem, hyRem, hrec⟩ := ih y' hy' ((delimit (bitEncode row)).reverse ++ acc6)
    refine ⟨yRem, hyRem, ?_⟩
    have hcomb := q0.trans honeRow hrec
    have hout : (bitEncode (r8 uθ ut y')).reverse ++
        ((delimit (bitEncode row)).reverse ++ acc6) =
        (bitEncode (r8 (b :: uθ) ut y)).reverse ++ acc6 := by
      simp [r8, row, y', q7, List.reverse_append, List.append_assoc]
    rw [hout] at hcomb
    refine q0.mono ?_ hcomb
    simp only [List.length_cons, Nat.succ_mul]
    omega

private lemma eval_state12 (xs acc7 : List Bool) :
    q0 q5.step (xs.length + 1)
      (q4 (some 12) (q6 [] [] [] [] [] [] xs acc7))
      (q4 none (q6 [] [] [] [] [] [] [] (xs.reverse ++ acc7))) := by
  induction xs generalizing acc7 with
  | nil =>
    have hstep : q5.step (q4 (some 12) (q6 [] [] [] [] [] [] [] acc7)) =
        some (q4 none (q6 [] [] [] [] [] [] [] acc7)) := by
      change TM2.step r4 ⟨some 12, none, _⟩ = _
      simp only [TM2.step, r4, TM2.stepAux, q6, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      dsimp only [q4]; congr 2; funext i; fin_cases i <;> rfl
    simpa using q0.step1 hstep
  | cons b xs ih =>
    have hstep : q5.step (q4 (some 12) (q6 [] [] [] [] [] [] (b :: xs) acc7)) =
        some (q4 (some 12) (q6 [] [] [] [] [] [] xs (b :: acc7))) := by
      change TM2.step r4 ⟨some 12, none, _⟩ = _
      simp only [TM2.step, r4, TM2.stepAux, q6, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.getD_some]
      dsimp only [q4]; congr 2; funext i; fin_cases i <;> rfl
    have hcomb := q0.trans (q0.step1 hstep) (ih (b :: acc7))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hcomb ⊢
    refine q0.mono ?_ hcomb
    simp only [List.length_cons]
    omega

theorem isPolyTime_reshape : IsPolyTime w3 := by
  let X : Polynomial ℕ := Polynomial.X
  let C : ℕ → Polynomial ℕ := Polynomial.C
  let P_row : Polynomial ℕ :=
    C 1 + (C 3 * X + C 1) + (C 3 * X + C 1) + (X * (X + C 2) + C 1) +
      (X * (X + C z0.length) + C 1) + (X * (X + C z0.length) + C 1)
  let P_total : Polynomial ℕ :=
    (X + C 1) + ((X + C 1) + ((X + C 1) + ((X * P_row + C 1) +
      ((X + C 1) + ((C 3 * X + C 1) + (X * (C 2 * (X * (X + C z0.length)) + C 1) + C 1))))))
  have hout : ∀ inp : List Bool × (List Bool × List ℚ),
      Nonempty (TM2OutputsInTime q5
        (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding (α := List Bool × (List Bool × List ℚ))).encode inp))
        (some (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding (α := List (List ℚ))).encode (w3 inp))))
        (P_total.eval
          ((BitstringEncoding.toEncoding
            (α := List Bool × (List Bool × List ℚ))).encode inp).length)) := fun inp => by
    rcases inp with ⟨uθ, ut, y⟩
    let Uθ := bitEncode uθ
    let Ut := bitEncode ut
    let Y := bitEncode y
    let Inp := delimit Uθ ++ (delimit Ut ++ Y)
    let Out := bitEncode (r8 uθ ut y)
    change Nonempty (TM2OutputsInTime q5
      (List.map (Equiv.refl Bool).invFun Inp)
      (some (List.map (Equiv.refl Bool).invFun Out))
      (P_total.eval Inp.length))
    simp only [Equiv.refl, List.map_id]
    let N := Inp.length
    have hN_eq : N = (2 * Uθ.length + 1) + ((2 * Ut.length + 1) + Y.length) := by
      simp [N, Inp, length_delimit]
    have hUθ_len : Uθ.length = 3 * uθ.length := r1 uθ
    have hUt_len : Ut.length = 3 * ut.length := r1 ut
    have hUθ_le : Uθ.length ≤ N := by omega
    have hUt_le : Ut.length ≤ N := by omega
    have huθ_le : uθ.length ≤ N := by omega
    have hut_le : ut.length ≤ N := by omega
    have hY_le : Y.length ≤ N := by omega
    have hinit : initList q5 Inp = q4 (some 0) (q6 Inp [] [] [] [] [] [] []) := by
      dsimp only [initList, q4, q5]
      congr 1; funext i; fin_cases i <;> rfl
    have hhalt : q4 none (q6 [] [] [] [] [] [] [] Out) = haltList q5 Out := by
      dsimp only [haltList, q4, q5]
      congr 1; funext i; fin_cases i <;> rfl
    have hp0 := t8 0 4 0 1 rfl (by decide) Uθ (delimit Ut ++ Y)
      (q6 Inp [] [] [] [] [] [] []) rfl
    dsimp only [q6] at hp0
    have hp0_eq : Function.update (Function.update (q6 Inp [] [] [] [] [] [] []) 0
        (delimit Ut ++ Y)) 4 (Uθ.reverse ++ []) =
        q6 (delimit Ut ++ Y) [] [] [] Uθ.reverse [] [] [] := by
      simp only [List.append_nil]; funext i; fin_cases i <;> rfl
    rw [hp0_eq] at hp0
    have hp1 := t9 4 1 1 2 rfl (by decide) Uθ.reverse
      (q6 (delimit Ut ++ Y) [] [] [] Uθ.reverse [] [] []) rfl
    dsimp only [q6] at hp1
    have hp1_eq : Function.update (Function.update
        (q6 (delimit Ut ++ Y) [] [] [] Uθ.reverse [] [] []) 4 [])
        1 (Uθ.reverse.reverse ++ []) =
        q6 (delimit Ut ++ Y) Uθ [] [] [] [] [] [] := by
      simp only [List.reverse_reverse, List.append_nil]; funext i; fin_cases i <;> rfl
    rw [hp1_eq, List.length_reverse] at hp1
    have hp2 := t8 0 2 2 3 rfl (by decide) Ut Y
      (q6 (delimit Ut ++ Y) Uθ [] [] [] [] [] []) rfl
    dsimp only [q6] at hp2
    have hp2_eq : Function.update (Function.update
        (q6 (delimit Ut ++ Y) Uθ [] [] [] [] [] []) 0 Y) 2 (Ut.reverse ++ []) =
        q6 Y Uθ Ut.reverse [] [] [] [] [] := by
      simp only [List.append_nil]; funext i; fin_cases i <;> rfl
    rw [hp2_eq] at hp2
    obtain ⟨yRem, hyRem, hp3⟩ := eval_state3 uθ ut y Y.length le_rfl []
    rw [List.append_nil] at hp3
    have hp10_raw := v4 0 10 11 rfl (bitEncode yRem)
      (q6 (bitEncode yRem) [] Ut.reverse [] [] [] Out.reverse []) rfl
    have hp10_eq : Function.update
        (q6 (bitEncode yRem) [] Ut.reverse [] [] [] Out.reverse []) 0 [] =
        q6 [] [] Ut.reverse [] [] [] Out.reverse [] := by
      funext i; fin_cases i <;> rfl
    rw [hp10_eq] at hp10_raw
    have hp10 := q0.mono (Nat.add_le_add_right hyRem 1) hp10_raw
    have hp11 := v4 2 11 12 rfl Ut.reverse
      (q6 [] [] Ut.reverse [] [] [] Out.reverse []) rfl
    have hp11_eq : Function.update (q6 [] [] Ut.reverse [] [] [] Out.reverse []) 2 [] =
        q6 [] [] [] [] [] [] Out.reverse [] := by
      funext i; fin_cases i <;> rfl
    rw [hp11_eq, List.length_reverse, hUt_len] at hp11
    have hp12_raw := eval_state12 Out.reverse []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp12_raw
    have hOut_len : Out.length ≤ uθ.length * (2 * (ut.length * (Y.length + z0.length)) + 1) :=
      u3 uθ ut y Y.length le_rfl
    have hp12 := q0.mono (Nat.add_le_add_right hOut_len 1) hp12_raw
    have hAll := q0.trans hp0 (q0.trans hp1 (q0.trans hp2
      (q0.trans hp3 (q0.trans hp10 (q0.trans hp11 hp12)))))
    rw [← hinit, hhalt] at hAll
    rcases hAll with ⟨s, hs, heval⟩
    refine ⟨⟨⟨s, heval⟩, le_trans hs ?_⟩⟩
    have hrow_mono : s9 ut.length Y.length ≤ s9 N N := by
      dsimp only [s9]
      gcongr
    simp only [P_total, P_row, X, C, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
    change _ ≤ (N + 1) + ((N + 1) + ((N + 1) + ((N * s9 N N + 1) +
      ((N + 1) + ((3 * N + 1) + (N * (2 * (N * (N + z0.length)) + 1) + 1))))))
    gcongr
  exact ⟨{
    tm := q5
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := P_total
    outputsFun := fun inp => Classical.choice (hout inp)
  }⟩

theorem isPolyTime_main :
    OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H2_R1.H3 := by
  intro bP lpSolve hbP hlp
  let Dom := (GameInput × ℚ) × List ℚ
  have hY := isPolyTime_comp hbP hlp
  have hz1 : IsPolyTime (Prod.fst : Dom → GameInput × ℚ) := isPolyTime_fst
  have hg : IsPolyTime (fun z : Dom => z.1.1) := isPolyTime_comp hz1 isPolyTime_fst
  have hg2 : IsPolyTime (fun z : Dom => z.1.1.2) := isPolyTime_comp hg isPolyTime_snd
  have hTargetsList : IsPolyTime (fun z : Dom => z.1.1.2.1) := isPolyTime_comp hg2 isPolyTime_fst
  have hTypesList : IsPolyTime (fun z : Dom => z.1.1.2.2) := isPolyTime_comp hg2 isPolyTime_snd
  have huTargets := isPolyTime_comp hTargetsList isPolyTime_toUnary
  have huTypes := isPolyTime_comp hTypesList isPolyTime_toUnary
  have hInp := isPolyTime_pair huTypes (isPolyTime_pair huTargets hY)
  have hRes := isPolyTime_comp hInp isPolyTime_reshape
  have hEq :
      (fun z : Dom =>
        w3
          (List.replicate z.1.1.2.2.length false,
            (List.replicate z.1.1.2.1.length false, lpSolve (bP z)))) =
      (fun z : Dom =>
        List.ofFn fun θ : Fin z.1.1.numTypes =>
          List.ofFn fun t : Fin z.1.1.numTargets =>
            (lpSolve (bP z))[θ.val * z.1.1.numTargets + t.val]?.getD 0) := by
    funext z
    rw [w3, takeRows_eq]
    refine v5 (by simp [GameInput.numTypes]) _ _ (fun θ => ?_)
    refine v5 (by simp [GameInput.numTargets]) _ _ (fun t => ?_)
    simp [GameInput.numTargets]
  rw [hEq] at hRes
  exact hRes

end OMA.Helpers

theorem OMA.solution : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H2_R1.H3 :=
  OMA.Helpers.isPolyTime_main
