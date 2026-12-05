import OMAReductions.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1

-- Step Arxiv.2610.08796.exists_isPolyTime_bayesNash.R2.H2.R1.H2
-- Credit: @amtamasi

/-!
Exact polynomial-time attacker recovery, for the fixed threshold and coverage in board step
Arxiv.2610.08796.exists_isPolyTime_bayesNash.R2.H2.R1.H2.
The first section reproduces finite-machine combinators and best-target selection from
@paynebrowning's merged open-math-agents PR #35697. Its original formalization credits
Shiva Kintali, SecurityGames-short.pdf (24 November 2026).
The interval transportation formulation follows @paynebrowning's reduction #3491.
The proof below constructs a binary-scaling flow solver for this particular recovery problem.
-/

namespace PolyTimeLib


open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators

local instance instKFin (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin

private lemma iterate_bind_none {σ : Type*} (step : σ → Option σ) (t : ℕ) :
    (flip bind step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private lemma flip_bind_some {σ : Type*} (step : σ → Option σ) (x : σ) :
    flip bind step (some x) = step x := rfl

private def stmtPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1
      exact h1
  | load a q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases p v
    · simp only [Bool.cond_false]
      have h2 := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have h1 := ih₁ v S
      omega
  | goto _ =>
    simp [stmtPushes]
  | halt =>
    simp [stmtPushes]

private def maxPushes (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => stmtPushes (tm.m l)

private lemma evals_stk_length_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * maxPushes tm := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval
    rcases c with ⟨l_opt, v, S⟩
    rcases l_opt with _ | l
    · change (flip bind tm.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval
      cases heval
    · change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l) v S)) = some c' at heval
      have hrec := ih (TM2.stepAux (tm.m l) v S) heval
      have hstep := stepAux_stk_length_le (tm.m l) v S k
      have hle : stmtPushes (tm.m l) ≤ maxPushes tm :=
        Finset.le_sup (f := fun l : tm.Λ => stmtPushes (tm.m l)) (Finset.mem_univ l)
      dsimp only
      rw [Nat.succ_mul]
      omega

private lemma initList_stk_length_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  by_cases hk : k = tm.k₀
  · subst hk
    simp [initList]
  · simp [initList, hk]

private lemma haltList_stk_k1 (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (haltList tm L).stk tm.k₁ = L := by
  simp [haltList]

private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

private def delimitRevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimitRevAux rest (true :: b :: acc)

private lemma delimitRevAux_append (xs ys acc : List Bool) :
    delimitRevAux (xs ++ ys) acc = delimitRevAux ys (delimitRevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: b :: acc)

private lemma delimitRevAux_reverse (L acc : List Bool) :
    delimitRevAux L.reverse (false :: acc) = delimit L ++ acc := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimitRevAux_append, ih, delimitRevAux, delimit,
      List.cons_append]

/- ### 1. Composition `x ↦ g (f x)` -/

private structure CompData where
  tmF : FinTM2
  tmG : FinTM2
  outF : tmF.Γ tmF.k₁ ≃ Bool
  inG : tmG.Γ tmG.k₀ ≃ Bool

private abbrev CompData.CK (C : CompData) : Type := Unit ⊕ C.tmF.K ⊕ C.tmG.K
private abbrev CompData.CΛ (C : CompData) : Type := Fin 2 ⊕ C.tmF.Λ ⊕ C.tmG.Λ
private abbrev CompData.Cσ (C : CompData) : Type := Option Bool × C.tmF.σ × C.tmG.σ

private abbrev CompData.cΓ (C : CompData) : C.CK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl kf) => C.tmF.Γ kf
  | Sum.inr (Sum.inr kg) => C.tmG.Γ kg

private def CompData.liftF (C : CompData) (next : C.CΛ) :
    TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftF next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftF next q₁) (C.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)

private def CompData.liftG (C : CompData) :
    TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftG q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftG q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftG q₁) (C.liftG q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .halt

private def CompData.cStmt (C : CompData) : C.CΛ → TM2.Stmt C.cΓ C.CΛ C.Cσ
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

private abbrev CompData.cTM (C : CompData) : FinTM2 where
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

private abbrev CompData.mkCfg (C : CompData) (l : Option C.CΛ) (v : C.Cσ)
    (S : ∀ k : C.CK, List (C.cΓ k)) : C.cTM.Cfg :=
  ⟨l, v, S⟩

private abbrev CompData.initVar (C : CompData) : C.Cσ :=
  (none, C.tmF.initialState, C.tmG.initialState)

@[simp]
private def CompData.mergeF (C : CompData)
    (Sf : ∀ kf, List (C.tmF.Γ kf)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inl kf) => Sf kf
  | _ => []

private def CompData.embedF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (c : C.tmF.Cfg) : C.cTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some lf => some (Sum.inr (Sum.inl lf))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeF c.stk)

private lemma comp_stepAux_liftF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (q : TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ) (vf : C.tmF.σ) (Sf : ∀ kf, List (C.tmF.Γ kf)) :
    TM2.stepAux (C.liftF next q) (v1, vf, v3) (C.mergeF Sf) =
      C.embedF next v1 v3 (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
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
  | peek _ _ _ ih => simp only [CompData.liftF, TM2.stepAux, CompData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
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
  | load _ _ ih => simp only [CompData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl

private lemma comp_sim_tmF (C : CompData) (v1 : Option Bool) (v3 : C.tmG.σ)
    (s : ℕ) (c c' : C.tmF.Cfg)
    (heval : (flip bind C.tmF.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedF (Sum.inl 0) v1 v3 c)) =
      some (C.embedF (Sum.inl 0) v1 v3 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind C.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmF.step)^[s] (some (TM2.stepAux (C.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : C.cTM.step (C.embedF (Sum.inl 0) v1 v3 ⟨some lf, vf, Sf⟩) =
          some (C.embedF (Sum.inl 0) v1 v3 (TM2.stepAux (C.tmF.m lf) vf Sf)) :=
        congrArg some (comp_stepAux_liftF C (Sum.inl 0) v1 v3 (C.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval

@[simp]
private def CompData.mergeG (C : CompData)
    (Sg : ∀ kg, List (C.tmG.Γ kg)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inr kg) => Sg kg
  | _ => []

private def CompData.embedG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (c : C.tmG.Cfg) : C.cTM.Cfg :=
  C.mkCfg (c.l.map fun lg => Sum.inr (Sum.inr lg)) (v1, v2, c.var) (C.mergeG c.stk)

private lemma comp_stepAux_liftG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (q : TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ) (vg : C.tmG.σ) (Sg : ∀ kg, List (C.tmG.Γ kg)) :
    TM2.stepAux (C.liftG q) (v1, v2, vg) (C.mergeG Sg) =
      C.embedG v1 v2 (TM2.stepAux q vg Sg) := by
  induction q generalizing vg Sg with
  | push kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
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
  | peek _ _ _ ih => simp only [CompData.liftG, TM2.stepAux, CompData.mergeG]; exact ih _ Sg
  | pop kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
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
  | load _ _ ih => simp only [CompData.liftG, TM2.stepAux]; exact ih _ Sg
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftG, TM2.stepAux]
    cases p vg
    · simp only [Bool.cond_false]; exact ih₂ vg Sg
    · simp only [Bool.cond_true]; exact ih₁ vg Sg
  | goto _ => rfl
  | halt => rfl

private lemma comp_sim_tmG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (s : ℕ) (c c' : C.tmG.Cfg)
    (heval : (flip bind C.tmG.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedG v1 v2 c)) =
      some (C.embedG v1 v2 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lg, vg, Sg⟩
    · change (flip bind C.tmG.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmG.step)^[s] (some (TM2.stepAux (C.tmG.m lg) vg Sg)) = some c' at heval
      have hstep : C.cTM.step (C.embedG v1 v2 ⟨some lg, vg, Sg⟩) =
          some (C.embedG v1 v2 (TM2.stepAux (C.tmG.m lg) vg Sg)) :=
        congrArg some (comp_stepAux_liftG C v1 v2 (C.tmG.m lg) vg Sg)
      rw [hstep]; exact ih _ heval

private lemma comp_phase0 (C : CompData) (ws : List Bool)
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
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) []⟩
      simp [CompData.cStmt, hw]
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
      simp [CompData.cStmt, hw, S']
    have hS'kf1 : S' (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun := by simp [S']
    have hS'0 : S' (Sum.inl ()) = b :: S (Sum.inl ()) := by simp [S']
    obtain ⟨S₁, heval, h1kf1, h10, h1other⟩ := ih S' hS'kf1
    refine ⟨S₁, ?_, h1kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h10, hS'0, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk0
      rw [h1other k hkf1 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hkf1]

private lemma comp_phase1 (C : CompData) (zs : List Bool)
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
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmG.main)), C.initVar, Function.update S (Sum.inl ()) []⟩
      simp [CompData.cStmt, hz]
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
      simp [CompData.cStmt, hz, S']
    have hS'0 : S' (Sum.inl ()) = zs := by simp [S']
    have hS'kg0 : S' (Sum.inr (Sum.inr C.tmG.k₀)) =
        C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)) := by simp [S']
    obtain ⟨S₂, heval, h20, h2kg0, h2other⟩ := ih S' hS'0
    refine ⟨S₂, ?_, h20, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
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
  let C : CompData := {
    tmF := Mf.tm
    tmG := Mg.tm
    outF := Mf.outputAlphabet
    inG := Mg.inputAlphabet
  }
  let Bf : ℕ := maxPushes C.tmF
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
      have hlen1 := evals_stk_length_le C.tmF hMf_out.steps _ _ hMf_out.evals_in_steps C.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le C.tmF (L.map Mf.inputAlphabet.invFun) C.tmF.k₁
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
      exact le_trans hMg_out.steps_le_m (poly_eval_mono Mg.time hY_poly)
    have hinit_eq : initList C.cTM (L.map Mf.inputAlphabet.invFun) =
        C.embedF (Sum.inl 0) none C.tmG.initialState
          (initList C.tmF (L.map Mf.inputAlphabet.invFun)) := by
      dsimp [CompData.embedF, CompData.mkCfg, initList, CompData.cTM]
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
      dsimp [c1, CompData.embedF]; simp [haltList]
    obtain ⟨S₁, hp1, hS1_kf1, hS1_0, hS1_other⟩ := comp_phase0 C Y c1.stk hc1_kf1
    have hc1_0 : c1.stk (Sum.inl ()) = [] := rfl
    rw [hc1_0, List.append_nil] at hS1_0
    obtain ⟨S₂, hp2, hS2_0, hS2_kg0, hS2_other⟩ := comp_phase1 C Y.reverse S₁ hS1_0
    have hS1_kg0 : S₁ (Sum.inr (Sum.inr C.tmG.k₀)) = [] := by
      rw [hS1_other _ (by simp) (by simp)]; rfl
    rw [List.reverse_reverse, hS1_kg0, List.append_nil] at hS2_kg0
    have hcfg3_eq : C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂ =
        C.embedG none C.tmF.initialState (initList C.tmG (Y.map C.inG.invFun)) := by
      dsimp [CompData.embedG, CompData.mkCfg, CompData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf | kg)
      · simp [hS2_0]
      · simp only [CompData.mergeG]
        rw [hS2_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = C.tmF.k₁
        · subst hkf1; exact hS1_kf1
        · rw [hS1_other _ (by simp [hkf1]) (by simp)]
          dsimp [c1, CompData.embedF, haltList]; simp [hkf1]
      · by_cases hkg0 : kg = C.tmG.k₀
        · subst hkg0; simp [hS2_kg0]
        · simp only [CompData.mergeG, hkg0, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkg0]), hS1_other _ (by simp) (by simp)]
          rfl
    have hp3 := comp_sim_tmG C none C.tmF.initialState hMg_out.steps _ _ hMg_out.evals_in_steps
    have hhalt_eq : C.embedG none C.tmF.initialState
        (haltList C.tmG (Z.map Mg.outputAlphabet.invFun)) =
        haltList C.cTM (Z.map Mg.outputAlphabet.invFun) := by
      dsimp [CompData.embedG, CompData.mkCfg, haltList, CompData.cTM]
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

private structure PairIdData where
  tmF : FinTM2
  inF : tmF.Γ tmF.k₀ ≃ Bool
  outF : tmF.Γ tmF.k₁ ≃ Bool

private abbrev PairIdData.PK (D : PairIdData) : Type := Fin 4 ⊕ D.tmF.K
private abbrev PairIdData.PΛ (D : PairIdData) : Type := Fin 5 ⊕ D.tmF.Λ
private abbrev PairIdData.Pσ (D : PairIdData) : Type := Option Bool × D.tmF.σ

private abbrev PairIdData.pΓ (D : PairIdData) : D.PK → Type
  | Sum.inl _ => Bool
  | Sum.inr kf => D.tmF.Γ kf

private def PairIdData.liftF (D : PairIdData) (next : D.PΛ) :
    TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ → TM2.Stmt D.pΓ D.PΛ D.Pσ
  | .push k f q => .push (Sum.inr k) (fun v => f v.2) (D.liftF next q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2)) (D.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2) (D.liftF next q₁) (D.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (l v.2))
  | .halt => .goto (fun _ => next)

private def PairIdData.pStmt (D : PairIdData) : D.PΛ → TM2.Stmt D.pΓ D.PΛ D.Pσ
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

private abbrev PairIdData.pTM (D : PairIdData) : FinTM2 where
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

private abbrev PairIdData.mkCfg (D : PairIdData) (l : Option D.PΛ) (v : D.Pσ)
    (S : ∀ k : D.PK, List (D.pΓ k)) : D.pTM.Cfg :=
  ⟨l, v, S⟩

private abbrev PairIdData.initVar (D : PairIdData) : D.Pσ :=
  (none, D.tmF.initialState)

@[simp]
private def PairIdData.mergeF (D : PairIdData)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (Sf : ∀ kf, List (D.tmF.Γ kf)) : ∀ k : D.PK, List (D.pΓ k)
  | Sum.inr kf => Sf kf
  | other => baseStk other

private def PairIdData.embedF (D : PairIdData) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k)) (c : D.tmF.Cfg) : D.pTM.Cfg :=
  D.mkCfg
    (match c.l with
      | some lf => some (Sum.inr lf)
      | none => some next)
    (v1, c.var)
    (D.mergeF baseStk c.stk)

private lemma pairId_stepAux_liftF (D : PairIdData) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (q : TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ) (vf : D.tmF.σ) (Sf : ∀ kf, List (D.tmF.Γ kf)) :
    TM2.stepAux (D.liftF next q) (v1, vf) (D.mergeF baseStk Sf) =
      D.embedF next v1 baseStk (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [PairIdData.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (f vf :: D.mergeF baseStk Sf (Sum.inr kf)) =
        D.mergeF baseStk (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [PairIdData.liftF, TM2.stepAux, PairIdData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [PairIdData.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (D.mergeF baseStk Sf (Sum.inr kf)).tail =
        D.mergeF baseStk (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [PairIdData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [PairIdData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl

private lemma pairId_sim_tmF (D : PairIdData) (v1 : Option Bool)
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
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind D.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind D.tmF.step)^[s] (some (TM2.stepAux (D.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : D.pTM.step (D.embedF (Sum.inl 2) v1 baseStk ⟨some lf, vf, Sf⟩) =
          some (D.embedF (Sum.inl 2) v1 baseStk (TM2.stepAux (D.tmF.m lf) vf Sf)) :=
        congrArg some (pairId_stepAux_liftF D (Sum.inl 2) v1 baseStk (D.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval

private lemma pairId_p0 (D : PairIdData) (xs : List Bool)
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
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 0), D.initVar, S⟩ =
        some ⟨some (Sum.inl 1), D.initVar, Function.update S (Sum.inl 0) []⟩
      simp [PairIdData.pStmt, h0]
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
      simp [PairIdData.pStmt, h0, S']
    have hS'0 : S' (Sum.inl 0) = xs := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    have hS'2 : S' (Sum.inl 2) = b :: S (Sum.inl 2) := by simp [S']
    obtain ⟨S₁, heval, h10, h11, h12, h1other⟩ := ih S' hS'0
    refine ⟨S₁, ?_, h10, ?_, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · rw [h12, hS'2, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk0 hk1 hk2
      rw [h1other k hk0 hk1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hk1, Function.update_of_ne hk0]

private lemma pairId_p1 (D : PairIdData) (ys : List Bool)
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
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 1), D.initVar, S⟩ =
        some ⟨some (Sum.inr D.tmF.main), D.initVar, Function.update S (Sum.inl 1) []⟩
      simp [PairIdData.pStmt, h1]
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
      simp [PairIdData.pStmt, h1, S']
    have hS'1 : S' (Sum.inl 1) = ys := by simp [S']
    have hS'kf : S' (Sum.inr D.tmF.k₀) = D.inF.invFun b :: S (Sum.inr D.tmF.k₀) := by simp [S']
    obtain ⟨S₂, heval, h21, h2kf, h2other⟩ := ih S' hS'1
    refine ⟨S₂, ?_, h21, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2kf, hS'kf, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk1 hkf
      rw [h2other k hk1 hkf]
      simp [S', Function.update_of_ne hkf, Function.update_of_ne hk1]

private lemma pairId_p2 (D : PairIdData) (ws : List Bool)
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
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 2), D.initVar, S⟩ =
        some ⟨some (Sum.inl 3), D.initVar, Function.update S (Sum.inr D.tmF.k₁) []⟩
      simp [PairIdData.pStmt, hw]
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
      simp [PairIdData.pStmt, hw, S']
    have hS'kf1 : S' (Sum.inr D.tmF.k₁) = ws.map D.outF.invFun := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    obtain ⟨S₄, heval, h4kf1, h41, h4other⟩ := ih S' hS'kf1
    refine ⟨S₄, ?_, h4kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h41, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk1
      rw [h4other k hkf1 hk1]
      simp [S', Function.update_of_ne hk1, Function.update_of_ne hkf1]

private lemma pairId_p3 (D : PairIdData) (zs : List Bool)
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
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 3), D.initVar, S⟩ =
        some ⟨some (Sum.inl 4), D.initVar, S₅⟩
      simp [PairIdData.pStmt, hz, S₅]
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
      simp [PairIdData.pStmt, hz, S']
    have hS'1 : S' (Sum.inl 1) = zs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = b :: S (Sum.inl 3) := by simp [S']
    obtain ⟨S₅, heval, h51, h53, h5other⟩ := ih S' hS'1
    refine ⟨S₅, ?_, h51, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h53, hS'3, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk1 hk3
      rw [h5other k hk1 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk1]

private lemma pairId_p4 (D : PairIdData) (rs acc : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k))
    (hr : S (Sum.inl 2) = rs) (hacc : S (Sum.inl 3) = acc) :
    ∃ S₆ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[rs.length + 1] (some (D.mkCfg (some (Sum.inl 4)) D.initVar S)) =
        some (D.mkCfg none D.initVar S₆) ∧
      S₆ (Sum.inl 2) = [] ∧
      S₆ (Sum.inl 3) = delimitRevAux rs acc ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inl 3 → S₆ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 2) [], ?_, by simp, by simp [delimitRevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 4), D.initVar, S⟩ =
        some ⟨none, D.initVar, Function.update S (Sum.inl 2) []⟩
      simp [PairIdData.pStmt, hr]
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
      simp [PairIdData.pStmt, hr, S']
    have hS'2 : S' (Sum.inl 2) = rs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = true :: b :: acc := by simp [S', hacc]
    obtain ⟨S₆, heval, h62, h63, h6other⟩ := ih (true :: b :: acc) S' hS'2 hS'3
    refine ⟨S₆, ?_, h62, h63, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk2 hk3
      rw [h6other k hk2 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk2]

theorem isPolyTime_pairId {α β : Type}
    [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (x, f x)) := by
  rcases hf with ⟨Mf⟩
  let D : PairIdData := {
    tmF := Mf.tm
    inF := Mf.inputAlphabet
    outF := Mf.outputAlphabet
  }
  let Bf : ℕ := maxPushes D.tmF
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
      have hlen1 := evals_stk_length_le D.tmF hMf_out.steps _ _ hMf_out.evals_in_steps D.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le D.tmF (L.map D.inF.invFun) D.tmF.k₁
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
    have hc0_in : c0.stk (Sum.inl 0) = L := by simp [c0, PairIdData.pTM, initList]
    have hc0_other : ∀ k : D.PK, k ≠ Sum.inl 0 → c0.stk k = [] := by
      intro k hk; simp [c0, PairIdData.pTM, initList, hk]
    obtain ⟨S₁, hp0, hS1_0, hS1_1, hS1_2, hS1_other⟩ := pairId_p0 D L c0.stk hc0_in
    rw [hc0_other (Sum.inl 1) (by simp), List.append_nil] at hS1_1
    rw [hc0_other (Sum.inl 2) (by simp), List.append_nil] at hS1_2
    obtain ⟨S₂, hp1, hS2_1, hS2_kf0, hS2_other⟩ := pairId_p1 D L.reverse S₁ hS1_1
    have hS1_kf0 : S₁ (Sum.inr D.tmF.k₀) = [] := by
      rw [hS1_other _ (by simp) (by simp) (by simp)]; exact hc0_other _ (by simp)
    rw [List.reverse_reverse, hS1_kf0, List.append_nil] at hS2_kf0
    have hcfg2_eq : D.mkCfg (some (Sum.inr D.tmF.main)) D.initVar S₂ =
        D.embedF (Sum.inl 2) none S₂ (initList D.tmF (L.map D.inF.invFun)) := by
      dsimp [PairIdData.embedF, PairIdData.mkCfg, PairIdData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf)
      · rfl
      · by_cases hkf : kf = D.tmF.k₀
        · subst hkf; simp [hS2_kf0]
        · simp only [PairIdData.mergeF, hkf, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkf]),
            hS1_other _ (by simp) (by simp) (by simp), hc0_other _ (by simp)]
    have hp2 := pairId_sim_tmF D none S₂ hMf_out.steps _ _ hMf_out.evals_in_steps
    let c3 := D.embedF (Sum.inl 2) none S₂ (haltList D.tmF (Y.map D.outF.invFun))
    have hc3_eq : c3 = D.mkCfg (some (Sum.inl 2)) D.initVar c3.stk := rfl
    have hc3_kf1 : c3.stk (Sum.inr D.tmF.k₁) = Y.map D.outF.invFun := by
      dsimp [c3, PairIdData.embedF]; simp [haltList]
    obtain ⟨S₄, hp3, hS4_kf1, hS4_1, hS4_other⟩ := pairId_p2 D Y c3.stk hc3_kf1
    have hc3_1 : c3.stk (Sum.inl 1) = [] := by
      dsimp [c3, PairIdData.embedF]; exact hS2_1
    rw [hc3_1, List.append_nil] at hS4_1
    obtain ⟨S₅, hp4, hS5_1, hS5_3, hS5_other⟩ := pairId_p3 D Y.reverse S₄ hS4_1
    have hS4_3 : S₄ (Sum.inl 3) = [] := by
      rw [hS4_other _ (by simp) (by simp)]
      dsimp [c3, PairIdData.embedF]
      rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
        hc0_other _ (by simp)]
    rw [List.reverse_reverse, hS4_3, List.append_nil] at hS5_3
    have hS5_2 : S₅ (Sum.inl 2) = L.reverse := by
      rw [hS5_other _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]
      dsimp [c3, PairIdData.embedF]
      rw [hS2_other _ (by simp) (by simp)]; exact hS1_2
    obtain ⟨S₆, hp5, hS6_2, hS6_3, hS6_other⟩ :=
      pairId_p4 D L.reverse (false :: Y) S₅ hS5_2 hS5_3
    rw [delimitRevAux_reverse] at hS6_3
    have hhalt_eq : D.mkCfg none D.initVar S₆ = haltList D.pTM (delimit L ++ Y) := by
      dsimp [PairIdData.mkCfg, PairIdData.initVar, haltList, PairIdData.pTM]
      congr 1; funext k; rcases k with (i | kf)
      · fin_cases i
        · rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
            hS4_other _ (by simp) (by simp)]
          dsimp [c3, PairIdData.embedF]
          rw [hS2_other _ (by simp) (by simp)]; exact hS1_0
        · rw [hS6_other _ (by simp) (by simp)]; exact hS5_1
        · exact hS6_2
        · simp [hS6_3]
      · simp only [show (Sum.inr kf : D.PK) ≠ Sum.inl 3 by simp, ↓reduceDIte]
        rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = D.tmF.k₁
        · subst hkf1; exact hS4_kf1
        · rw [hS4_other _ (by simp [hkf1]) (by simp)]
          dsimp [c3, PairIdData.embedF, haltList]; simp [hkf1]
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

/- ### 3. `Prod.fst` and `dropFirst : ((x, u), v) ↦ (u, v)` -/

private abbrev fstTM : FinTM2 where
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

private abbrev mkFstCfg (l : Option (Fin 3)) (v : Option Bool) (s0 s1 : List Bool) :
    fstTM.Cfg :=
  ⟨l, v, fun i => if i = 0 then s0 else s1⟩

private lemma fst_phase0 (xs rest acc : List Bool) :
    (flip bind fstTM.step)^[xs.length + 1] (some (mkFstCfg (some 0) none (delimit xs ++ rest) acc)) =
      some (mkFstCfg (some 1) none rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [fstTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : fstTM.step (mkFstCfg (some 0) none (delimit (b :: xs) ++ rest) acc) =
        some (mkFstCfg (some 0) none (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step fstTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [fstTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma fst_phase1 (rest s1 : List Bool) :
    (flip bind fstTM.step)^[rest.length + 1] (some (mkFstCfg (some 1) none rest s1)) =
      some (mkFstCfg (some 2) none [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [fstTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rest ih =>
    have hstep : fstTM.step (mkFstCfg (some 1) none (b :: rest) s1) =
        some (mkFstCfg (some 1) none rest s1) := by
      change TM2.step fstTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [fstTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

private lemma fst_phase2 (zs acc : List Bool) :
    (flip bind fstTM.step)^[zs.length + 1] (some (mkFstCfg (some 2) none acc zs)) =
      some (mkFstCfg none none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 2, none, _⟩ = some ⟨none, none, _⟩
    simp only [fstTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : fstTM.step (mkFstCfg (some 2) none acc (b :: zs)) =
        some (mkFstCfg (some 2) none (b :: acc) zs) := by
      change TM2.step fstTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [fstTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  refine ⟨{
    tm := fstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime fstTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun X))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList fstTM (delimit X ++ U) = mkFstCfg (some 0) none (delimit X ++ U) [] := rfl
  have hhalt : mkFstCfg none none X [] = haltList fstTM X := rfl
  have hp0 := fst_phase0 X U []
  rw [List.append_nil] at hp0
  have hp1 := fst_phase1 U X.reverse
  have hp2 := fst_phase2 X.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp2
  let e0 : EvalsTo fstTM.step (initList fstTM (delimit X ++ U))
      (some (mkFstCfg (some 1) none U X.reverse)) := ⟨X.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo fstTM.step (mkFstCfg (some 1) none U X.reverse)
      (some (mkFstCfg (some 2) none [] X.reverse)) := ⟨U.length + 1, hp1⟩
  let e2 : EvalsTo fstTM.step (mkFstCfg (some 2) none [] X.reverse)
      (some (haltList fstTM X)) := ⟨X.reverse.length + 1, hp2⟩
  let eAll := EvalsTo.trans fstTM.step _ _ _ e0 (EvalsTo.trans fstTM.step _ _ _ e1 e2)
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
  rw [List.length_reverse, List.length_append, length_delimit]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private abbrev dropFirstTM : FinTM2 where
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

private abbrev mkDropCfg (l : Option Unit) (s : List Bool) : dropFirstTM.Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma dropFirst_eval (xs u v : List Bool) :
    (flip bind dropFirstTM.step)^[xs.length + 1]
      (some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v))) =
      some (mkDropCfg none (delimit u ++ v)) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step dropFirstTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [dropFirstTM, delimit, List.cons_append, TM2.step,
      TM2.stepAux, Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some,
      Bool.cond_false, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : dropFirstTM.step
        (mkDropCfg (some ()) (delimit (delimit (b :: xs) ++ u) ++ v)) =
        some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v)) := by
      change TM2.step dropFirstTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [dropFirstTM, delimit, List.cons_append, TM2.step, TM2.stepAux,
        Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_dropFirst {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ] :
    IsPolyTime (fun p : (α × β) × γ => (p.1.2, p.2)) := by
  refine ⟨{
    tm := dropFirstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1.1
  let U : List Bool := bitEncode p.1.2
  let V : List Bool := bitEncode p.2
  change TM2OutputsInTime dropFirstTM
    (List.map (Equiv.refl Bool).invFun (delimit (delimit X ++ U) ++ V))
    (some (List.map (Equiv.refl Bool).invFun (delimit U ++ V)))
    ((Polynomial.X + Polynomial.C 1).eval (delimit (delimit X ++ U) ++ V).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList dropFirstTM (delimit (delimit X ++ U) ++ V) =
      mkDropCfg (some ()) (delimit (delimit X ++ U) ++ V) := rfl
  have hhalt : mkDropCfg none (delimit U ++ V) = haltList dropFirstTM (delimit U ++ V) := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact dropFirst_eval X U V⟩, ?_⟩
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

/- ### 4. Basic encoding lemmas, `snd`, `const`, `ite`, `singleton`, `append` -/

private def delimit2RevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimit2RevAux rest (true :: true :: true :: b :: acc)

private lemma delimit2RevAux_append (xs ys acc : List Bool) :
    delimit2RevAux (xs ++ ys) acc = delimit2RevAux ys (delimit2RevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: true :: true :: b :: acc)

private lemma delimit2RevAux_reverse (A B G : List Bool) :
    delimit2RevAux A.reverse (true :: false :: (delimit B ++ G)) =
      delimit (delimit A ++ B) ++ G := by
  induction A with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimit2RevAux_append, ih, delimit2RevAux, delimit,
      List.cons_append]

lemma bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

lemma bitEncode_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

lemma bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

lemma bitEncode_singleton {α : Type} [BitstringEncoding α] (a : α) :
    bitEncode [a] = delimit (bitEncode a) := by
  simp [bitEncode_cons, bitEncode_nil]

lemma bitEncode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, bitEncode_cons, ih, List.append_assoc]

lemma list_length_le_bitEncode_length {α : Type} [BitstringEncoding α] (xs : List α) :
    xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons]
    omega

lemma elem_bitEncode_le_list_bitEncode {α : Type} [BitstringEncoding α]
    {a : α} {xs : List α} (ha : a ∈ xs) :
    (bitEncode a).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp ha with rfl | hmem
    · omega
    · have h1 := ih hmem; omega

private def evalsInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private abbrev sndTM : FinTM2 where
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
        (.pop () (fun _ _ => none) (.goto (fun _ => ())))
        (.load (fun _ => none) .halt))

private abbrev mkSndCfg (l : Option Unit) (s : List Bool) : sndTM.Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma snd_eval (xs u : List Bool) :
    (flip bind sndTM.step)^[xs.length + 1] (some (mkSndCfg (some ()) (delimit xs ++ u))) =
      some (mkSndCfg none u) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step sndTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [sndTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, Function.update_self,
      List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : sndTM.step (mkSndCfg (some ()) (delimit (b :: xs) ++ u)) =
        some (mkSndCfg (some ()) (delimit xs ++ u)) := by
      change TM2.step sndTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [sndTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine ⟨{
    tm := sndTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime sndTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun U))
    ((Polynomial.X + Polynomial.C 1).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList sndTM (delimit X ++ U) = mkSndCfg (some ()) (delimit X ++ U) := rfl
  have hhalt : mkSndCfg none U = haltList sndTM U := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact snd_eval X U⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega

private def pushFoldrStmt (zs : List Bool) :
    TM2.Stmt (fun _ : Unit => Bool) (Fin 2) (Option Bool) :=
  zs.foldr (fun b q => .push () (fun _ => b) q) .halt

private lemma stepAux_pushFoldr (zs : List Bool) (S : Unit → List Bool) :
    TM2.stepAux (pushFoldrStmt zs) none S = ⟨none, none, fun _ => zs.reverse ++ S ()⟩ := by
  induction zs generalizing S with
  | nil =>
    simp only [pushFoldrStmt, List.foldr_nil, TM2.stepAux, List.reverse_nil, List.nil_append]
  | cons b zs ih =>
    rw [pushFoldrStmt, List.foldr_cons]
    change TM2.stepAux (.push () (fun _ => b) (pushFoldrStmt zs)) none S = _
    rw [TM2.stepAux, ih]
    simp only [Function.update_self, List.reverse_cons, List.append_assoc, List.singleton_append]

private abbrev constTM (w : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop () (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 0)))
          (.goto (fun _ => 1)))
    | 1 => pushFoldrStmt w.reverse

private abbrev mkConstCfg (w : List Bool) (l : Option (Fin 2)) (s : List Bool) : (constTM w).Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma constTM_drain (w xs : List Bool) :
    (flip bind (constTM w).step)^[xs.length + 1] (some (mkConstCfg w (some 0) xs)) =
      some (mkConstCfg w (some 1) []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step (constTM w).m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [constTM, TM2.step, TM2.stepAux, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u; cases u; rfl
  | cons b xs ih =>
    have hstep : (constTM w).step (mkConstCfg w (some 0) (b :: xs)) =
        some (mkConstCfg w (some 0) xs) := by
      change TM2.step (constTM w).m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [constTM, TM2.step, TM2.stepAux, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext u; cases u; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  let W : List Bool := bitEncode c
  refine ⟨{
    tm := constTM W
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let L : List Bool := bitEncode x
  change TM2OutputsInTime (constTM W) (List.map (Equiv.refl Bool).invFun L)
    (some (List.map (Equiv.refl Bool).invFun W))
    ((Polynomial.X + Polynomial.C 2).eval L.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (constTM W) L = mkConstCfg W (some 0) L := rfl
  have hhalt : mkConstCfg W none W = haltList (constTM W) W := rfl
  have hp0 := constTM_drain W L
  rw [← hinit] at hp0
  have hp1 : (flip bind (constTM W).step)^[1] (some (mkConstCfg W (some 1) [])) =
      some (haltList (constTM W) W) := by
    rw [Function.iterate_one, flip_bind_some]
    change some (TM2.stepAux (pushFoldrStmt W.reverse) none (fun _ => [])) = _
    rw [stepAux_pushFoldr, List.reverse_reverse, List.append_nil]
    exact congrArg some hhalt
  let eAll := EvalsTo.trans (constTM W).step _ _ _ ⟨L.length + 1, hp0⟩ ⟨1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private abbrev selectTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 5
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ _ => none)
        (.pop 0 (fun _ o => o)
          (.pop 0 (fun v _ => v)
            (.branch (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 1)))
              (.load (fun _ => none) (.goto (fun _ => 4))))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          (.load (fun _ => none) (.goto (fun _ => 2))))
    | 2 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 2)))
          (.goto (fun _ => 3)))
    | 3 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 3))))
          .halt)
    | 4 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ _ => none) (.goto (fun _ => 4)))
          (.load (fun _ => none) .halt))

private abbrev mkSelCfg (l : Option (Fin 5)) (s0 s1 : List Bool) : selectTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma sel_p1 (xs rest acc : List Bool) :
    (flip bind selectTM.step)^[xs.length + 1]
      (some (mkSelCfg (some 1) (delimit xs ++ rest) acc)) =
      some (mkSelCfg (some 2) rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [selectTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : selectTM.step (mkSelCfg (some 1) (delimit (b :: xs) ++ rest) acc) =
        some (mkSelCfg (some 1) (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step selectTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [selectTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sel_p2 (rest s1 : List Bool) :
    (flip bind selectTM.step)^[rest.length + 1] (some (mkSelCfg (some 2) rest s1)) =
      some (mkSelCfg (some 3) [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 2, none, _⟩ = some ⟨some 3, none, _⟩
    simp only [selectTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rest ih =>
    have hstep : selectTM.step (mkSelCfg (some 2) (b :: rest) s1) =
        some (mkSelCfg (some 2) rest s1) := by
      change TM2.step selectTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [selectTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

private lemma sel_p3 (zs acc : List Bool) :
    (flip bind selectTM.step)^[zs.length + 1] (some (mkSelCfg (some 3) acc zs)) =
      some (mkSelCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 3, none, _⟩ = some ⟨none, none, _⟩
    simp only [selectTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : selectTM.step (mkSelCfg (some 3) acc (b :: zs)) =
        some (mkSelCfg (some 3) (b :: acc) zs) := by
      change TM2.step selectTM.m ⟨some 3, none, _⟩ = some ⟨some 3, none, _⟩
      simp only [selectTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sel_p4 (xs u : List Bool) :
    (flip bind selectTM.step)^[xs.length + 1] (some (mkSelCfg (some 4) (delimit xs ++ u) [])) =
      some (mkSelCfg none u []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 4, none, _⟩ = some ⟨none, none, _⟩
    simp only [selectTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : selectTM.step (mkSelCfg (some 4) (delimit (b :: xs) ++ u) []) =
        some (mkSelCfg (some 4) (delimit xs ++ u) []) := by
      change TM2.step selectTM.m ⟨some 4, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [selectTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_select {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  refine ⟨{
    tm := selectTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 4
    outputsFun := fun p => ?_
  }⟩
  rcases p with ⟨b, u, v⟩
  let U : List Bool := bitEncode u
  let V : List Bool := bitEncode v
  let inp : List Bool := true :: b :: false :: (delimit U ++ V)
  change TM2OutputsInTime selectTM (List.map (Equiv.refl Bool).invFun inp)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (if b then u else v))))
    ((Polynomial.X + Polynomial.C 4).eval inp.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList selectTM inp = mkSelCfg (some 0) inp [] := rfl
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hhalt : mkSelCfg none V [] = haltList selectTM V := rfl
    have hp0 : (flip bind selectTM.step)^[1] (some (mkSelCfg (some 0) inp [])) =
        some (mkSelCfg (some 4) (delimit U ++ V) []) := by
      rw [Function.iterate_one, flip_bind_some]
      change TM2.step selectTM.m ⟨some 0, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [selectTM, inp, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [← hinit] at hp0
    have hp4 := sel_p4 U V
    rw [hhalt] at hp4
    let eAll := EvalsTo.trans selectTM.step _ _ _ ⟨1, hp0⟩ ⟨U.length + 1, hp4⟩
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, EvalsTo.trans]
    simp only [inp, List.length_cons, List.length_append, length_delimit, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    omega
  · simp only [↓reduceIte]
    have hhalt : mkSelCfg none U [] = haltList selectTM U := rfl
    have hp0 : (flip bind selectTM.step)^[1] (some (mkSelCfg (some 0) inp [])) =
        some (mkSelCfg (some 1) (delimit U ++ V) []) := by
      rw [Function.iterate_one, flip_bind_some]
      change TM2.step selectTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [selectTM, inp, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [← hinit] at hp0
    have hp1 := sel_p1 U V []
    rw [List.append_nil] at hp1
    have hp2 := sel_p2 V U.reverse
    have hp3 := sel_p3 U.reverse []
    rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
    let e01 := EvalsTo.trans selectTM.step _ _ _ ⟨1, hp0⟩ ⟨U.length + 1, hp1⟩
    let e23 := EvalsTo.trans selectTM.step _ _ _ ⟨V.length + 1, hp2⟩ ⟨U.reverse.length + 1, hp3⟩
    let eAll := EvalsTo.trans selectTM.step _ _ _ e01 e23
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, e01, e23, EvalsTo.trans]
    simp only [inp, List.length_reverse, List.length_cons, List.length_append, length_delimit,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

theorem isPolyTime_ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {t e : α → β}
    (hc : IsPolyTime c) (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun x => if c x then t x else e x) :=
  isPolyTime_comp (isPolyTime_pair hc (isPolyTime_pair ht he)) isPolyTime_select

private abbrev singletonTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 0))))
          (.push 0 (fun _ => false) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.push 0 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          .halt)

private abbrev mkSingCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : singletonTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma sing_p0 (xs acc : List Bool) :
    (flip bind singletonTM.step)^[xs.length + 1] (some (mkSingCfg (some 0) xs acc)) =
      some (mkSingCfg (some 1) [false] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step singletonTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : singletonTM.step (mkSingCfg (some 0) (b :: xs) acc) =
        some (mkSingCfg (some 0) xs (b :: acc)) := by
      change TM2.step singletonTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sing_p1 (rs acc : List Bool) :
    (flip bind singletonTM.step)^[rs.length + 1] (some (mkSingCfg (some 1) acc rs)) =
      some (mkSingCfg none (delimitRevAux rs acc) []) := by
  induction rs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step singletonTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [singletonTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, delimitRevAux,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rs ih =>
    have hstep : singletonTM.step (mkSingCfg (some 1) acc (b :: rs)) =
        some (mkSingCfg (some 1) (true :: b :: acc) rs) := by
      change TM2.step singletonTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [singletonTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih, delimitRevAux]

theorem isPolyTime_singleton {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => [x]) := by
  refine ⟨{
    tm := singletonTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let X : List Bool := bitEncode x
  change TM2OutputsInTime singletonTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode [x])))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval X.length)
  rw [bitEncode_singleton]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList singletonTM X = mkSingCfg (some 0) X [] := rfl
  have hhalt : mkSingCfg none (delimit X) [] = haltList singletonTM (delimit X) := rfl
  have hp0 := sing_p0 X []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := sing_p1 X.reverse [false]
  rw [delimitRevAux_reverse, List.append_nil, hhalt] at hp1
  let eAll := EvalsTo.trans singletonTM.step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega

private abbrev appendTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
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
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 1))))
          .halt)

private abbrev mkAppCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : appendTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma app_p0 (xs rest acc : List Bool) :
    (flip bind appendTM.step)^[xs.length + 1]
      (some (mkAppCfg (some 0) (delimit xs ++ rest) acc)) =
      some (mkAppCfg (some 1) rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step appendTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [appendTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : appendTM.step (mkAppCfg (some 0) (delimit (b :: xs) ++ rest) acc) =
        some (mkAppCfg (some 0) (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step appendTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [appendTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma app_p1 (zs acc : List Bool) :
    (flip bind appendTM.step)^[zs.length + 1] (some (mkAppCfg (some 1) acc zs)) =
      some (mkAppCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step appendTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [appendTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : appendTM.step (mkAppCfg (some 1) acc (b :: zs)) =
        some (mkAppCfg (some 1) (b :: acc) zs) := by
      change TM2.step appendTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [appendTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem isPolyTime_append {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := by
  refine ⟨{
    tm := appendTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let Y : List Bool := bitEncode p.2
  change TM2OutputsInTime appendTM (List.map (Equiv.refl Bool).invFun (delimit X ++ Y))
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (p.1 ++ p.2))))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ Y).length)
  rw [bitEncode_append]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList appendTM (delimit X ++ Y) = mkAppCfg (some 0) (delimit X ++ Y) [] := rfl
  have hhalt : mkAppCfg none (X ++ Y) [] = haltList appendTM (X ++ Y) := rfl
  have hp0 := app_p0 X Y []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := app_p1 X.reverse Y
  rw [List.reverse_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans appendTM.step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  omega

/- ### 5. Bounded contextual list fold `isPolyTime_foldlCtx` and list combinators -/

private structure FoldData where
  tmI : FinTM2
  tmS : FinTM2
  inI : tmI.Γ tmI.k₀ ≃ Bool
  outI : tmI.Γ tmI.k₁ ≃ Bool
  inS : tmS.Γ tmS.k₀ ≃ Bool
  outS : tmS.Γ tmS.k₁ ≃ Bool

private abbrev FoldData.FK (C : FoldData) : Type := Fin 5 ⊕ C.tmI.K ⊕ C.tmS.K
private abbrev FoldData.FΛ (C : FoldData) : Type := Fin 12 ⊕ C.tmI.Λ ⊕ C.tmS.Λ
private abbrev FoldData.Fσ (C : FoldData) : Type := Option Bool × C.tmI.σ × C.tmS.σ

private abbrev FoldData.fΓ (C : FoldData) : C.FK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl ki) => C.tmI.Γ ki
  | Sum.inr (Sum.inr ks) => C.tmS.Γ ks

private def FoldData.liftI (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftI next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftI next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftI next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftI next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftI next q₁) (C.liftI next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)

private def FoldData.liftS (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftS next q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftS next q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftS next q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftS next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftS next q₁) (C.liftS next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .goto (fun _ => next)

private def FoldData.fStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 1) (fun v => v.1.getD false)
            (.push (Sum.inl 4) (fun v => v.1.getD false)
              (.load (fun v => (none, v.2.1, v.2.2))
                (.goto (fun _ => Sum.inl 0))))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 1))))
  | Sum.inl 1 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inl C.tmI.k₀)) (fun v => C.inI.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inl C.tmI.main))))
  | Sum.inl 2 =>
    .pop (Sum.inr (Sum.inl C.tmI.k₁)) (fun v o => (o.map C.outI.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .peek (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 4)))
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 10))))
  | Sum.inl 4 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 3) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 4)))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 5))))
  | Sum.inl 5 =>
    .pop (Sum.inl 3) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 5))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.goto (fun _ => Sum.inl 6))))
  | Sum.inl 6 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 6)))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.goto (fun _ => Sum.inl 7)))))
  | Sum.inl 7 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 4) (fun v => v.1.getD false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
            (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
              (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                  (.load (fun v => (none, v.2.1, v.2.2))
                    (.goto (fun _ => Sum.inl 7))))))))
        (.goto (fun _ => Sum.inl 8)))
  | Sum.inl 8 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 8))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmS.main))))
  | Sum.inl 9 =>
    .pop (Sum.inr (Sum.inr C.tmS.k₁)) (fun v o => (o.map C.outS.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 9))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 10 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 10)))
        (.goto (fun _ => Sum.inl 11)))
  | Sum.inl 11 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 0) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 11))))
        .halt)
  | Sum.inr (Sum.inl li) => C.liftI (Sum.inl 2) (C.tmI.m li)
  | Sum.inr (Sum.inr ls) => C.liftS (Sum.inl 9) (C.tmS.m ls)

private abbrev FoldData.fTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 0
  Γ := C.fΓ
  Λ := C.FΛ
  main := Sum.inl 0
  σ := C.Fσ
  initialState := (none, C.tmI.initialState, C.tmS.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := C.fStmt

private abbrev FoldData.mkCfg (C : FoldData) (l : Option C.FΛ) (v : C.Fσ)
    (S : ∀ k : C.FK, List (C.fΓ k)) : C.fTM.Cfg :=
  ⟨l, v, S⟩

private abbrev FoldData.initVar (C : FoldData) : C.Fσ :=
  (none, C.tmI.initialState, C.tmS.initialState)

@[simp]
private def FoldData.mergeI (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Si : ∀ ki, List (C.tmI.Γ ki)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inl ki) => Si ki
  | other => baseStk other

private def FoldData.embedI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmI.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some li => some (Sum.inr (Sum.inl li))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeI baseStk c.stk)

private lemma fold_stepAux_liftI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ) (vi : C.tmI.σ) (Si : ∀ ki, List (C.tmI.Γ ki)) :
    TM2.stepAux (C.liftI next q) (v1, vi, v3) (C.mergeI baseStk Si) =
      C.embedI next v1 v3 baseStk (TM2.stepAux q vi Si) := by
  induction q generalizing vi Si with
  | push ki f q ih =>
    simp only [FoldData.liftI, TM2.stepAux]
    have hupd : Function.update (C.mergeI baseStk Si) (Sum.inr (Sum.inl ki))
        (f vi :: C.mergeI baseStk Si (Sum.inr (Sum.inl ki))) =
        C.mergeI baseStk (Function.update Si ki (f vi :: Si ki)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = ki
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vi _
  | peek _ _ _ ih => simp only [FoldData.liftI, TM2.stepAux, FoldData.mergeI]; exact ih _ Si
  | pop ki f q ih =>
    simp only [FoldData.liftI, TM2.stepAux]
    have hupd : Function.update (C.mergeI baseStk Si) (Sum.inr (Sum.inl ki))
        (C.mergeI baseStk Si (Sum.inr (Sum.inl ki))).tail =
        C.mergeI baseStk (Function.update Si ki (Si ki).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = ki
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [FoldData.liftI, TM2.stepAux]; exact ih _ Si
  | branch p _ _ ih₁ ih₂ =>
    simp only [FoldData.liftI, TM2.stepAux]
    cases p vi
    · simp only [Bool.cond_false]; exact ih₂ vi Si
    · simp only [Bool.cond_true]; exact ih₁ vi Si
  | goto _ => rfl
  | halt => rfl

private lemma fold_sim_tmI (C : FoldData) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmI.Cfg)
    (heval : (flip bind C.tmI.step)^[s] (some c) = some c') :
    (flip bind C.fTM.step)^[s] (some (C.embedI (Sum.inl 2) v1 v3 baseStk c)) =
      some (C.embedI (Sum.inl 2) v1 v3 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | li, vi, Si⟩
    · change (flip bind C.tmI.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmI.step)^[s] (some (TM2.stepAux (C.tmI.m li) vi Si)) = some c' at heval
      have hstep : C.fTM.step (C.embedI (Sum.inl 2) v1 v3 baseStk ⟨some li, vi, Si⟩) =
          some (C.embedI (Sum.inl 2) v1 v3 baseStk (TM2.stepAux (C.tmI.m li) vi Si)) :=
        congrArg some (fold_stepAux_liftI C (Sum.inl 2) v1 v3 baseStk (C.tmI.m li) vi Si)
      rw [hstep]; exact ih _ heval

@[simp]
private def FoldData.mergeS (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Ss : ∀ ks, List (C.tmS.Γ ks)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inr ks) => Ss ks
  | other => baseStk other

private def FoldData.embedS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmS.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some ls => some (Sum.inr (Sum.inr ls))
      | none => some next)
    (v1, v2, c.var)
    (C.mergeS baseStk c.stk)

private lemma fold_stepAux_liftS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ) (vs : C.tmS.σ) (Ss : ∀ ks, List (C.tmS.Γ ks)) :
    TM2.stepAux (C.liftS next q) (v1, v2, vs) (C.mergeS baseStk Ss) =
      C.embedS next v1 v2 baseStk (TM2.stepAux q vs Ss) := by
  induction q generalizing vs Ss with
  | push ks f q ih =>
    simp only [FoldData.liftS, TM2.stepAux]
    have hupd : Function.update (C.mergeS baseStk Ss) (Sum.inr (Sum.inr ks))
        (f vs :: C.mergeS baseStk Ss (Sum.inr (Sum.inr ks))) =
        C.mergeS baseStk (Function.update Ss ks (f vs :: Ss ks)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = ks
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vs _
  | peek _ _ _ ih => simp only [FoldData.liftS, TM2.stepAux, FoldData.mergeS]; exact ih _ Ss
  | pop ks f q ih =>
    simp only [FoldData.liftS, TM2.stepAux]
    have hupd : Function.update (C.mergeS baseStk Ss) (Sum.inr (Sum.inr ks))
        (C.mergeS baseStk Ss (Sum.inr (Sum.inr ks))).tail =
        C.mergeS baseStk (Function.update Ss ks (Ss ks).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = ks
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [FoldData.liftS, TM2.stepAux]; exact ih _ Ss
  | branch p _ _ ih₁ ih₂ =>
    simp only [FoldData.liftS, TM2.stepAux]
    cases p vs
    · simp only [Bool.cond_false]; exact ih₂ vs Ss
    · simp only [Bool.cond_true]; exact ih₁ vs Ss
  | goto _ => rfl
  | halt => rfl

private lemma fold_sim_tmS (C : FoldData) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmS.Cfg)
    (heval : (flip bind C.tmS.step)^[s] (some c) = some c') :
    (flip bind C.fTM.step)^[s] (some (C.embedS (Sum.inl 9) v1 v2 baseStk c)) =
      some (C.embedS (Sum.inl 9) v1 v2 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | ls, vs, Ss⟩
    · change (flip bind C.tmS.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmS.step)^[s] (some (TM2.stepAux (C.tmS.m ls) vs Ss)) = some c' at heval
      have hstep : C.fTM.step (C.embedS (Sum.inl 9) v1 v2 baseStk ⟨some ls, vs, Ss⟩) =
          some (C.embedS (Sum.inl 9) v1 v2 baseStk (TM2.stepAux (C.tmS.m ls) vs Ss)) :=
        congrArg some (fold_stepAux_liftS C (Sum.inl 9) v1 v2 baseStk (C.tmS.m ls) vs Ss)
      rw [hstep]; exact ih _ heval

@[simp]
private def FoldData.loopStk (C : FoldData) (A rem B : List Bool) :
    ∀ k : C.FK, List (C.fΓ k)
  | Sum.inl 0 => rem
  | Sum.inl 1 => A.reverse
  | Sum.inl 2 => B.reverse
  | _ => []

private abbrev FoldData.loopCfg (C : FoldData) (A rem B : List Bool) : C.fTM.Cfg :=
  C.mkCfg (some (Sum.inl 3)) C.initVar (C.loopStk A rem B)

private lemma fold_p0 (C : FoldData) (xs rest : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h0 : S (Sum.inl 0) = delimit xs ++ rest) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[xs.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inl 0) = rest ∧
      S₁ (Sum.inl 1) = xs.reverse ++ S (Sum.inl 1) ∧
      S₁ (Sum.inl 4) = xs.reverse ++ S (Sum.inl 4) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 1 → k ≠ Sum.inl 4 → S₁ k = S k := by
  induction xs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) rest, ?_, by simp, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inl 0) rest⟩
      simp [FoldData.fStmt, h0, delimit]
    · intro k hk0 _ _
      exact Function.update_of_ne hk0 _ _
  | cons b xs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) :=
      Function.update
        (Function.update
          (Function.update S (Sum.inl 0) (delimit xs ++ rest))
          (Sum.inl 1) (b :: S (Sum.inl 1)))
        (Sum.inl 4) (b :: S (Sum.inl 4))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [FoldData.fStmt, h0, delimit, S']
    obtain ⟨S₁, heval, h10, h11, h14, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h10, ?_, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, show S' (Sum.inl 1) = b :: S (Sum.inl 1) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · rw [h14, show S' (Sum.inl 4) = b :: S (Sum.inl 4) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk0 hk1 hk4
      rw [h1other k hk0 hk1 hk4]
      simp [S', Function.update_of_ne hk4, Function.update_of_ne hk1, Function.update_of_ne hk0]

private lemma fold_p1 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h4 : S (Sum.inl 4) = ys) :
    ∃ S₂ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inl C.tmI.main))) C.initVar S₂) ∧
      S₂ (Sum.inl 4) = [] ∧
      S₂ (Sum.inr (Sum.inl C.tmI.k₀)) =
        ys.reverse.map C.inI.invFun ++ S (Sum.inr (Sum.inl C.tmI.k₀)) ∧
      ∀ k, k ≠ Sum.inl 4 → k ≠ Sum.inr (Sum.inl C.tmI.k₀) → S₂ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 4) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inl C.tmI.main)), C.initVar, Function.update S (Sum.inl 4) []⟩
      simp [FoldData.fStmt, h4]
    · intro k hk4 _; exact Function.update_of_ne hk4 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 4) ys)
      (Sum.inr (Sum.inl C.tmI.k₀))
      (C.inI.invFun b :: S (Sum.inr (Sum.inl C.tmI.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [FoldData.fStmt, h4, S']
    obtain ⟨S₂, heval, h24, h2ki, h2other⟩ := ih S' (by simp [S'])
    have hS'ki : S' (Sum.inr (Sum.inl C.tmI.k₀)) =
        C.inI.invFun b :: S (Sum.inr (Sum.inl C.tmI.k₀)) := by simp [S']
    refine ⟨S₂, ?_, h24, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2ki, hS'ki, List.reverse_cons,
        List.map_append, List.append_assoc, List.map_singleton, List.singleton_append]
    · intro k hk4 hki
      rw [h2other k hk4 hki]
      simp [S', Function.update_of_ne hki, Function.update_of_ne hk4]

private lemma fold_p2 (C : FoldData) (ws : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmI.k₁)) = ws.map C.outI.invFun) :
    ∃ S₃ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 2)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 3)) C.initVar S₃) ∧
      S₃ (Sum.inr (Sum.inl C.tmI.k₁)) = [] ∧
      S₃ (Sum.inl 2) = ws.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmI.k₁) → k ≠ Sum.inl 2 → S₃ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 2), C.initVar, S⟩ =
        some ⟨some (Sum.inl 3), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) []⟩
      simp [FoldData.fStmt, hw]
    · intro k hki1 _; exact Function.update_of_ne hki1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) (ws.map C.outI.invFun))
      (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 2)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 2)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 2), C.initVar, S⟩ =
        some ⟨some (Sum.inl 2), C.initVar, S'⟩
      simp [FoldData.fStmt, hw, S']
    obtain ⟨S₃, heval, h3ki1, h32, h3other⟩ := ih S' (by simp [S'])
    refine ⟨S₃, ?_, h3ki1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h32, show S' (Sum.inl 2) = b :: S (Sum.inl 2) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hki1 hk2
      rw [h3other k hki1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hki1]

private lemma fold_p4 (C : FoldData) (gs rest : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h0 : S (Sum.inl 0) = delimit gs ++ rest) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[gs.length + 1] (some (C.mkCfg (some (Sum.inl 4)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 5)) C.initVar S₁) ∧
      S₁ (Sum.inl 0) = rest ∧
      S₁ (Sum.inl 3) = gs.reverse ++ S (Sum.inl 3) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 3 → S₁ k = S k := by
  induction gs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) rest, ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 4), C.initVar, S⟩ =
        some ⟨some (Sum.inl 5), C.initVar, Function.update S (Sum.inl 0) rest⟩
      simp [FoldData.fStmt, h0, delimit]
    · intro k hk0 _; exact Function.update_of_ne hk0 _ _
  | cons b gs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 0) (delimit gs ++ rest))
      (Sum.inl 3) (b :: S (Sum.inl 3))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 4)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 4)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 4), C.initVar, S⟩ =
        some ⟨some (Sum.inl 4), C.initVar, S'⟩
      simp [FoldData.fStmt, h0, delimit, S']
    obtain ⟨S₁, heval, h10, h13, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h10, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h13, show S' (Sum.inl 3) = b :: S (Sum.inl 3) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk0 hk3
      rw [h1other k hk0 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk0]

private lemma fold_p5 (C : FoldData) (zs : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (hz : S (Sum.inl 3) = zs) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 5)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 6)) C.initVar S₁) ∧
      S₁ (Sum.inl 3) = [] ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) =
        C.inS.invFun false :: (zs.reverse.map C.inS.invFun ++ S (Sum.inr (Sum.inr C.tmS.k₀))) ∧
      ∀ k, k ≠ Sum.inl 3 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction zs generalizing S with
  | nil =>
    let S₁ : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 3) [])
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun false :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    refine ⟨S₁, ?_, by simp [S₁], by simp [S₁], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 5), C.initVar, S⟩ =
        some ⟨some (Sum.inl 6), C.initVar, S₁⟩
      simp [FoldData.fStmt, hz, S₁]
    · intro k hk3 hks0
      simp [S₁, Function.update_of_ne hks0, Function.update_of_ne hk3]
  | cons b zs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 3) zs)
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 5)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 5)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 5), C.initVar, S⟩ =
        some ⟨some (Sum.inl 5), C.initVar, S'⟩
      simp [FoldData.fStmt, hz, S']
    obtain ⟨S₁, heval, h13, h1ks0, h1other⟩ := ih S' (by simp [S'])
    have hS'ks : S' (Sum.inr (Sum.inr C.tmS.k₀)) =
        C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)) := by simp [S']
    refine ⟨S₁, ?_, h13, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h1ks0, hS'ks, List.reverse_cons,
        List.map_append, List.append_assoc, List.map_singleton, List.singleton_append]
    · intro k hk3 hks0
      rw [h1other k hk3 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk3]

private lemma fold_p6 (C : FoldData) (rs acc : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hr : S (Sum.inl 2) = rs)
    (hacc : S (Sum.inr (Sum.inr C.tmS.k₀)) = acc.map C.inS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[rs.length + 1] (some (C.mkCfg (some (Sum.inl 6)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 7)) C.initVar S₁) ∧
      S₁ (Sum.inl 2) = [] ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) =
        (true :: false :: delimitRevAux rs acc).map C.inS.invFun ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    let S₁ : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) [])
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun true :: C.inS.invFun false :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    refine ⟨S₁, ?_, by simp [S₁], by simp [S₁, delimitRevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 6), C.initVar, S⟩ =
        some ⟨some (Sum.inl 7), C.initVar, S₁⟩
      simp [FoldData.fStmt, hr, S₁]
    · intro k hk2 hks0
      simp [S₁, Function.update_of_ne hks0, Function.update_of_ne hk2]
  | cons b rs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) rs)
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun true :: C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 6)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 6)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 6), C.initVar, S⟩ =
        some ⟨some (Sum.inl 6), C.initVar, S'⟩
      simp [FoldData.fStmt, hr, S']
    obtain ⟨S₁, heval, h12, h1ks0, h1other⟩ :=
      ih (true :: b :: acc) S' (by simp [S']) (by simp [S', hacc])
    refine ⟨S₁, ?_, h12, h1ks0, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk2 hks0
      rw [h1other k hk2 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk2]

private lemma fold_p7 (C : FoldData) (rs acc : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hr : S (Sum.inl 1) = rs)
    (hacc : S (Sum.inr (Sum.inr C.tmS.k₀)) = acc.map C.inS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[rs.length + 1] (some (C.mkCfg (some (Sum.inl 7)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 8)) C.initVar S₁) ∧
      S₁ (Sum.inl 1) = [] ∧
      S₁ (Sum.inl 4) = rs.reverse ++ S (Sum.inl 4) ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) = (delimit2RevAux rs acc).map C.inS.invFun ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inl 4 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, by simp,
      by simp [delimit2RevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 7), C.initVar, S⟩ =
        some ⟨some (Sum.inl 8), C.initVar, Function.update S (Sum.inl 1) []⟩
      simp [FoldData.fStmt, hr]
    · intro k hk1 _ _; exact Function.update_of_ne hk1 _ _
  | cons b rs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) :=
      Function.update
        (Function.update
          (Function.update S (Sum.inl 1) rs)
          (Sum.inl 4) (b :: S (Sum.inl 4)))
        (Sum.inr (Sum.inr C.tmS.k₀))
        (C.inS.invFun true :: C.inS.invFun true :: C.inS.invFun true :: C.inS.invFun b ::
          S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 7)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 7)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 7), C.initVar, S⟩ =
        some ⟨some (Sum.inl 7), C.initVar, S'⟩
      simp [FoldData.fStmt, hr, S']
    obtain ⟨S₁, heval, h11, h14, h1ks0, h1other⟩ :=
      ih (true :: true :: true :: b :: acc) S' (by simp [S']) (by simp [S', hacc])
    refine ⟨S₁, ?_, h11, ?_, h1ks0, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h14, show S' (Sum.inl 4) = b :: S (Sum.inl 4) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk1 hk4 hks0
      rw [h1other k hk1 hk4 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk4, Function.update_of_ne hk1]

private lemma fold_p8 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h4 : S (Sum.inl 4) = ys) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 8)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmS.main))) C.initVar S₁) ∧
      S₁ (Sum.inl 4) = [] ∧
      S₁ (Sum.inl 1) = ys.reverse ++ S (Sum.inl 1) ∧
      ∀ k, k ≠ Sum.inl 4 → k ≠ Sum.inl 1 → S₁ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 4) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 8), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmS.main)), C.initVar, Function.update S (Sum.inl 4) []⟩
      simp [FoldData.fStmt, h4]
    · intro k hk4 _; exact Function.update_of_ne hk4 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 4) ys)
      (Sum.inl 1) (b :: S (Sum.inl 1))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 8)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 8)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 8), C.initVar, S⟩ =
        some ⟨some (Sum.inl 8), C.initVar, S'⟩
      simp [FoldData.fStmt, h4, S']
    obtain ⟨S₁, heval, h14, h11, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h14, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, show S' (Sum.inl 1) = b :: S (Sum.inl 1) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk4 hk1
      rw [h1other k hk4 hk1]
      simp [S', Function.update_of_ne hk1, Function.update_of_ne hk4]

private lemma fold_p9 (C : FoldData) (ws : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hw : S (Sum.inr (Sum.inr C.tmS.k₁)) = ws.map C.outS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 9)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 3)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₁)) = [] ∧
      S₁ (Sum.inl 2) = ws.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inr (Sum.inr C.tmS.k₁) → k ≠ Sum.inl 2 → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 9), C.initVar, S⟩ =
        some ⟨some (Sum.inl 3), C.initVar, Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) []⟩
      simp [FoldData.fStmt, hw]
    · intro k hks1 _; exact Function.update_of_ne hks1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) (ws.map C.outS.invFun))
      (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 9)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 9)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 9), C.initVar, S⟩ =
        some ⟨some (Sum.inl 9), C.initVar, S'⟩
      simp [FoldData.fStmt, hw, S']
    obtain ⟨S₁, heval, h1ks1, h12, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h1ks1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h12, show S' (Sum.inl 2) = b :: S (Sum.inl 2) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hks1 hk2
      rw [h1other k hks1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hks1]

private lemma fold_p10 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h1 : S (Sum.inl 1) = ys) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 10)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 11)) C.initVar S₁) ∧
      S₁ (Sum.inl 1) = [] ∧
      ∀ k, k ≠ Sum.inl 1 → S₁ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 10), C.initVar, S⟩ =
        some ⟨some (Sum.inl 11), C.initVar, Function.update S (Sum.inl 1) []⟩
      simp [FoldData.fStmt, h1]
    · intro k hk1; exact Function.update_of_ne hk1 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update S (Sum.inl 1) ys
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 10)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 10)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 10), C.initVar, S⟩ =
        some ⟨some (Sum.inl 10), C.initVar, S'⟩
      simp [FoldData.fStmt, h1, S']
    obtain ⟨S₁, heval, h11, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h11, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk1
      rw [h1other k hk1]
      exact Function.update_of_ne hk1 _ _

private lemma fold_p11 (C : FoldData) (zs : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h2 : S (Sum.inl 2) = zs) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 11)) C.initVar S)) =
        some (C.mkCfg none C.initVar S₁) ∧
      S₁ (Sum.inl 2) = [] ∧
      S₁ (Sum.inl 0) = zs.reverse ++ S (Sum.inl 0) ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inl 0 → S₁ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 2) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 11), C.initVar, S⟩ =
        some ⟨none, C.initVar, Function.update S (Sum.inl 2) []⟩
      simp [FoldData.fStmt, h2]
    · intro k hk2 _; exact Function.update_of_ne hk2 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) zs)
      (Sum.inl 0) (b :: S (Sum.inl 0))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 11)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 11)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 11), C.initVar, S⟩ =
        some ⟨some (Sum.inl 11), C.initVar, S'⟩
      simp [FoldData.fStmt, h2, S']
    obtain ⟨S₁, heval, h12, h10, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h12, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h10, show S' (Sum.inl 0) = b :: S (Sum.inl 0) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk2 hk0
      rw [h1other k hk2 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hk2]

private lemma fold_one_iter (C : FoldData) (ps : Polynomial ℕ) (N M : ℕ)
    (A G rem B B' : List Bool)
    (hA : A.length ≤ N) (hG : G.length ≤ N) (hB : B.length ≤ M) (hB' : B'.length ≤ M)
    (hMs : TM2OutputsInTime C.tmS ((delimit (delimit A ++ B) ++ G).map C.inS.invFun)
      (some (B'.map C.outS.invFun)) (ps.eval (delimit (delimit A ++ B) ++ G).length)) :
    Nonempty (EvalsToInTime C.fTM.step
      (C.loopCfg A (delimit G ++ rem) B)
      (some (C.loopCfg A rem B'))
      (4 * N + 2 * M + 8 + ps.eval (5 * N + 2 * M + 3))) := by
  have hp3 : (flip bind C.fTM.step)^[1] (some (C.loopCfg A (delimit G ++ rem) B)) =
      some (C.mkCfg (some (Sum.inl 4)) C.initVar (C.loopStk A (delimit G ++ rem) B)) := by
    rw [Function.iterate_one, flip_bind_some]
    change TM2.step C.fStmt ⟨some (Sum.inl 3), C.initVar, _⟩ = _
    cases G <;> (simp [FoldData.fStmt, delimit, FoldData.loopStk]; rfl)
  obtain ⟨S₄, hp4, hS4_0, hS4_3, hS4_other⟩ :=
    fold_p4 C G rem (C.loopStk A (delimit G ++ rem) B) rfl
  simp only [FoldData.loopStk, List.append_nil] at hS4_3
  obtain ⟨S₅, hp5, hS5_3, hS5_ks0, hS5_other⟩ := fold_p5 C G.reverse S₄ hS4_3
  have hS4_ks0 : S₄ (Sum.inr (Sum.inr C.tmS.k₀)) = [] := by
    rw [hS4_other _ (by simp) (by simp)]; rfl
  rw [List.reverse_reverse, hS4_ks0, List.append_nil] at hS5_ks0
  have hS5_ks0' : S₅ (Sum.inr (Sum.inr C.tmS.k₀)) = (false :: G).map C.inS.invFun := by
    simpa only [List.map_cons] using hS5_ks0
  have hS5_2 : S₅ (Sum.inl 2) = B.reverse := by
    rw [hS5_other _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]; rfl
  obtain ⟨S₆, hp6, hS6_2, hS6_ks0, hS6_other⟩ := fold_p6 C B.reverse (false :: G) S₅ hS5_2 hS5_ks0'
  rw [delimitRevAux_reverse] at hS6_ks0
  have hS6_1 : S₆ (Sum.inl 1) = A.reverse := by
    rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
      hS4_other _ (by simp) (by simp)]; rfl
  obtain ⟨S₇, hp7, hS7_1, hS7_4, hS7_ks0, hS7_other⟩ :=
    fold_p7 C A.reverse (true :: false :: (delimit B ++ G)) S₆ hS6_1 hS6_ks0
  rw [delimit2RevAux_reverse] at hS7_ks0
  have hS6_4 : S₆ (Sum.inl 4) = [] := by
    rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
      hS4_other _ (by simp) (by simp)]; rfl
  rw [List.reverse_reverse, hS6_4, List.append_nil] at hS7_4
  obtain ⟨S₈, hp8, hS8_4, hS8_1, hS8_other⟩ := fold_p8 C A S₇ hS7_4
  rw [hS7_1, List.append_nil] at hS8_1
  let inpS := delimit (delimit A ++ B) ++ G
  have hcfg8 : C.mkCfg (some (Sum.inr (Sum.inr C.tmS.main))) C.initVar S₈ =
      C.embedS (Sum.inl 9) none C.tmI.initialState S₈ (initList C.tmS (inpS.map C.inS.invFun)) := by
    dsimp [FoldData.embedS, FoldData.mkCfg, FoldData.initVar, initList]
    congr 1; funext k; rcases k with (_ | _ | ks)
    · rfl
    · rfl
    · by_cases hks0 : ks = C.tmS.k₀
      · subst hks0
        dsimp [FoldData.mergeS]
        rw [hS8_other _ (by simp) (by simp), hS7_ks0]
        simp [inpS]
      · simp only [FoldData.mergeS, hks0, ↓reduceDIte]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp [hks0]),
          hS6_other _ (by simp) (by simp [hks0]), hS5_other _ (by simp) (by simp [hks0]),
          hS4_other _ (by simp) (by simp)]
        rfl
  have hpS := fold_sim_tmS C none C.tmI.initialState S₈ hMs.steps _ _ hMs.evals_in_steps
  let c9 := C.embedS (Sum.inl 9) none C.tmI.initialState S₈ (haltList C.tmS (B'.map C.outS.invFun))
  have hc9_eq : c9 = C.mkCfg (some (Sum.inl 9)) C.initVar c9.stk := rfl
  have hc9_ks1 : c9.stk (Sum.inr (Sum.inr C.tmS.k₁)) = B'.map C.outS.invFun := by
    dsimp [c9, FoldData.embedS]; simp [haltList]
  obtain ⟨S₉, hp9, hS9_ks1, hS9_2, hS9_other⟩ := fold_p9 C B' c9.stk hc9_ks1
  have hc9_2 : c9.stk (Sum.inl 2) = [] := by
    dsimp [c9, FoldData.embedS]
    rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp)]
    exact hS6_2
  rw [hc9_2, List.append_nil] at hS9_2
  have hcfg9 : C.mkCfg (some (Sum.inl 3)) C.initVar S₉ = C.loopCfg A rem B' := by
    dsimp [FoldData.loopCfg, FoldData.mkCfg]
    congr 1; funext k; rcases k with (i | ki | ks)
    · fin_cases i
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
          hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp)]
        exact hS4_0
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        exact hS8_1
      · exact hS9_2
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
          hS6_other _ (by simp) (by simp)]
        exact hS5_3
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        exact hS8_4
    · simp only [FoldData.loopStk]
      rw [hS9_other _ (by simp) (by simp)]
      dsimp [c9, FoldData.embedS]
      rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
        hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
        hS4_other _ (by simp) (by simp)]
      rfl
    · simp only [FoldData.loopStk]
      by_cases hks1 : ks = C.tmS.k₁
      · subst hks1; exact hS9_ks1
      · rw [hS9_other _ (by simp [hks1]) (by simp)]
        dsimp [c9, FoldData.embedS, haltList]
        simp [hks1]
  have hinpS_len : inpS.length ≤ 5 * N + 2 * M + 3 := by
    simp only [inpS, List.length_append, length_delimit]
    omega
  have hMs_le : hMs.steps ≤ ps.eval (5 * N + 2 * M + 3) :=
    le_trans hMs.steps_le_m (poly_eval_mono ps hinpS_len)
  let e34 := EvalsTo.trans C.fTM.step _ _ _ ⟨1, hp3⟩ ⟨G.length + 1, hp4⟩
  let e56 := EvalsTo.trans C.fTM.step _ _ _ ⟨G.reverse.length + 1, hp5⟩ ⟨B.reverse.length + 1, hp6⟩
  let e78 := EvalsTo.trans C.fTM.step _ _ _ ⟨A.reverse.length + 1, hp7⟩ ⟨A.length + 1, hp8⟩
  rw [← hcfg8] at hpS
  rw [← hc9_eq, hcfg9] at hp9
  let eS9 := EvalsTo.trans C.fTM.step _ _ _ ⟨hMs.steps, hpS⟩ ⟨B'.length + 1, hp9⟩
  let eAll := EvalsTo.trans C.fTM.step _ _ _
    (EvalsTo.trans C.fTM.step _ _ _ e34 e56)
    (EvalsTo.trans C.fTM.step _ _ _ e78 eS9)
  refine ⟨⟨eAll, ?_⟩⟩
  dsimp only [eAll, e34, e56, e78, eS9, EvalsTo.trans]
  simp only [List.length_reverse]
  omega

theorem isPolyTime_foldlCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {init : α → β} {step : (α × β) × γ → β}
    (hinit : IsPolyTime init) (hstep : IsPolyTime step)
    (B : Polynomial ℕ)
    (hB : ∀ (a : α) (done rem : List γ),
      (bitEncode (done.foldl (fun b g => step ((a, b), g)) (init a))).length ≤
        B.eval (bitEncode (a, done ++ rem)).length) :
    IsPolyTime (fun p : α × List γ => p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)) := by
  rcases hinit with ⟨Mi⟩
  rcases hstep with ⟨Ms⟩
  let C : FoldData := {
    tmI := Mi.tm
    tmS := Ms.tm
    inI := Mi.inputAlphabet
    outI := Mi.outputAlphabet
    inS := Ms.inputAlphabet
    outS := Ms.outputAlphabet
  }
  let polySIn : Polynomial ℕ := Polynomial.C 5 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 3
  let polyIter : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 8 + Ms.time.comp polySIn
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 6 +
      Mi.time + Polynomial.X * polyIter
  have hout : ∀ p : α × List γ, Nonempty (TM2OutputsInTime C.fTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α × List γ)).encode p))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := β)).encode
          (p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α × List γ)).encode p).length)) :=
    fun ⟨a, gs⟩ => by
      let A : List Bool := bitEncode a
      let GS : List Bool := bitEncode gs
      let N : ℕ := (delimit A ++ GS).length
      let M : ℕ := B.eval N
      let fStep := fun (b : β) (g : γ) => step ((a, b), g)
      let res : β := gs.foldl fStep (init a)
      change Nonempty (TM2OutputsInTime C.fTM (List.map (Equiv.refl Bool).invFun (delimit A ++ GS))
        (some (List.map (Equiv.refl Bool).invFun (bitEncode res))) (totalTime.eval N))
      simp only [Equiv.refl, List.map_id]
      have hA_le : A.length ≤ N := by simp only [N, List.length_append, length_delimit]; omega
      have hGS_le : GS.length ≤ N := by simp only [N, List.length_append]; omega
      have hgs_len : gs.length ≤ N := le_trans (list_length_le_bitEncode_length gs) hGS_le
      let c0 := initList C.fTM (delimit A ++ GS)
      have hc0_eq : c0 = C.mkCfg (some (Sum.inl 0)) C.initVar c0.stk := rfl
      have hc0_in : c0.stk (Sum.inl 0) = delimit A ++ GS := by simp [c0, FoldData.fTM, initList]
      have hc0_other : ∀ k : C.FK, k ≠ Sum.inl 0 → c0.stk k = [] := by
        intro k hk; simp [c0, FoldData.fTM, initList, hk]
      obtain ⟨S₁, hp0, hS1_0, hS1_1, hS1_4, hS1_other⟩ := fold_p0 C A GS c0.stk hc0_in
      rw [hc0_other (Sum.inl 1) (by simp), List.append_nil] at hS1_1
      rw [hc0_other (Sum.inl 4) (by simp), List.append_nil] at hS1_4
      obtain ⟨S₂, hp1, hS2_4, hS2_ki0, hS2_other⟩ := fold_p1 C A.reverse S₁ hS1_4
      have hS1_ki0 : S₁ (Sum.inr (Sum.inl C.tmI.k₀)) = [] := by
        rw [hS1_other _ (by simp) (by simp) (by simp)]; exact hc0_other _ (by simp)
      rw [List.reverse_reverse, hS1_ki0, List.append_nil] at hS2_ki0
      have hMi_out : TM2OutputsInTime C.tmI (A.map C.inI.invFun)
          (some ((bitEncode (init a)).map C.outI.invFun)) (Mi.time.eval A.length) :=
        Mi.outputsFun a
      have hMi_le : hMi_out.steps ≤ Mi.time.eval N :=
        le_trans hMi_out.steps_le_m (poly_eval_mono Mi.time hA_le)
      have hcfg2 : C.mkCfg (some (Sum.inr (Sum.inl C.tmI.main))) C.initVar S₂ =
          C.embedI (Sum.inl 2) none C.tmS.initialState S₂ (initList C.tmI (A.map C.inI.invFun)) := by
        dsimp [FoldData.embedI, FoldData.mkCfg, FoldData.initVar, initList]
        congr 1; funext k; rcases k with (_ | ki | _)
        · rfl
        · by_cases hki0 : ki = C.tmI.k₀
          · subst hki0; simp [hS2_ki0]
          · simp only [FoldData.mergeI, hki0, ↓reduceDIte]
            rw [hS2_other _ (by simp) (by simp [hki0]),
              hS1_other _ (by simp) (by simp) (by simp), hc0_other _ (by simp)]
        · rfl
      have hpI := fold_sim_tmI C none C.tmS.initialState S₂ hMi_out.steps _ _ hMi_out.evals_in_steps
      let B₀ := bitEncode (init a)
      let c2 := C.embedI (Sum.inl 2) none C.tmS.initialState S₂
        (haltList C.tmI (B₀.map C.outI.invFun))
      have hc2_eq : c2 = C.mkCfg (some (Sum.inl 2)) C.initVar c2.stk := rfl
      have hc2_ki1 : c2.stk (Sum.inr (Sum.inl C.tmI.k₁)) = B₀.map C.outI.invFun := by
        dsimp [c2, FoldData.embedI]; simp [haltList]
      obtain ⟨S₃, hp2, hS3_ki1, hS3_2, hS3_other⟩ := fold_p2 C B₀ c2.stk hc2_ki1
      have hc2_2 : c2.stk (Sum.inl 2) = [] := by
        dsimp [c2, FoldData.embedI]
        rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
          hc0_other _ (by simp)]
      rw [hc2_2, List.append_nil] at hS3_2
      have hcfg3 : C.mkCfg (some (Sum.inl 3)) C.initVar S₃ = C.loopCfg A GS B₀ := by
        dsimp [FoldData.loopCfg, FoldData.mkCfg]
        congr 1; funext k; rcases k with (i | ki | ks)
        · fin_cases i
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp)]; exact hS1_0
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp)]; exact hS1_1
          · exact hS3_2
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
              hc0_other _ (by simp)]
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]; exact hS2_4
        · simp only [FoldData.loopStk]
          by_cases hki1 : ki = C.tmI.k₁
          · subst hki1; exact hS3_ki1
          · rw [hS3_other _ (by simp [hki1]) (by simp)]
            dsimp [c2, FoldData.embedI, haltList]; simp [hki1]
        · simp only [FoldData.loopStk]
          rw [hS3_other _ (by simp) (by simp)]
          dsimp [c2, FoldData.embedI]
          rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
            hc0_other _ (by simp)]
      have hB0_le : B₀.length ≤ M := by
        have h1 := hB a [] gs
        rw [List.nil_append, List.foldl_nil] at h1
        exact h1
      let stepBound := 4 * N + 2 * M + 8 + Ms.time.eval (5 * N + 2 * M + 3)
      have hLoop : ∀ (rem done : List γ), done ++ rem = gs →
          Nonempty (EvalsToInTime C.fTM.step
            (C.loopCfg A (bitEncode rem) (bitEncode (done.foldl fStep (init a))))
            (some (C.loopCfg A [] (bitEncode res)))
            (rem.length * stepBound)) := by
        intro rem
        induction rem with
        | nil =>
          intro done hdone
          rw [List.append_nil] at hdone
          subst hdone
          simp only [bitEncode_nil, List.length_nil, zero_mul]
          exact ⟨EvalsToInTime.refl _ _⟩
        | cons g rem' ih =>
          intro done hdone
          let acc := done.foldl fStep (init a)
          let acc' := (done ++ [g]).foldl fStep (init a)
          have hacc' : acc' = step ((a, acc), g) := by
            simp [acc', acc, fStep]
          have hG_mem : g ∈ gs := by
            rw [← hdone]; exact List.mem_append_right _ List.mem_cons_self
          have hG_le : (bitEncode g).length ≤ N :=
            le_trans (elem_bitEncode_le_list_bitEncode hG_mem) hGS_le
          have hB_cur : (bitEncode acc).length ≤ M := by
            have h1 := hB a done (g :: rem')
            rw [hdone] at h1; exact h1
          have hdone' : (done ++ [g]) ++ rem' = gs := by
            rw [List.append_assoc, List.singleton_append]; exact hdone
          have hB_nxt : (bitEncode acc').length ≤ M := by
            have h1 := hB a (done ++ [g]) rem'
            rw [hdone'] at h1; exact h1
          have hMs_g : TM2OutputsInTime C.tmS
              ((delimit (delimit A ++ bitEncode acc) ++ bitEncode g).map C.inS.invFun)
              (some ((bitEncode acc').map C.outS.invFun))
              (Ms.time.eval (delimit (delimit A ++ bitEncode acc) ++ bitEncode g).length) := by
            rw [hacc']
            exact Ms.outputsFun ((a, acc), g)
          obtain ⟨hone⟩ := fold_one_iter C Ms.time N M A (bitEncode g) (bitEncode rem')
            (bitEncode acc) (bitEncode acc') hA_le hG_le hB_cur hB_nxt hMs_g
          rw [bitEncode_cons]
          obtain ⟨hrest⟩ := ih (done ++ [g]) hdone'
          have hcomb := EvalsToInTime.trans C.fTM.step _ _ _ _ _ hone hrest
          refine ⟨evalsInTime_mono hcomb ?_⟩
          have hmul : (g :: rem').length * stepBound = rem'.length * stepBound + stepBound := by
            rw [List.length_cons]; ring
          rw [hmul]
      obtain ⟨hLoop0⟩ := hLoop gs [] (List.nil_append gs)
      let B_fin := bitEncode res
      have hBfin_le : B_fin.length ≤ M := by
        have h1 := hB a gs []
        rw [List.append_nil] at h1; exact h1
      have hpEnd0 : (flip bind C.fTM.step)^[1] (some (C.loopCfg A [] B_fin)) =
          some (C.mkCfg (some (Sum.inl 10)) C.initVar (C.loopStk A [] B_fin)) := by
        rw [Function.iterate_one, flip_bind_some]
        change TM2.step C.fStmt ⟨some (Sum.inl 3), C.initVar, _⟩ = _
        simp [FoldData.fStmt, FoldData.loopStk]; rfl
      obtain ⟨S₁₀, hp10, hS10_1, hS10_other⟩ := fold_p10 C A.reverse (C.loopStk A [] B_fin) rfl
      have hS10_2 : S₁₀ (Sum.inl 2) = B_fin.reverse := by
        rw [hS10_other _ (by simp)]; rfl
      obtain ⟨S₁₁, hp11, hS11_2, hS11_0, hS11_other⟩ := fold_p11 C B_fin.reverse S₁₀ hS10_2
      have hS10_0 : S₁₀ (Sum.inl 0) = [] := by
        rw [hS10_other _ (by simp)]; rfl
      rw [List.reverse_reverse, hS10_0, List.append_nil] at hS11_0
      have hhalt : C.mkCfg none C.initVar S₁₁ = haltList C.fTM B_fin := by
        dsimp [FoldData.mkCfg, FoldData.initVar, haltList, FoldData.fTM]
        congr 1; funext k; rcases k with (i | ki | ks)
        · fin_cases i <;> dsimp only
          · simp [hS11_0]
          · rw [hS11_other _ (by simp) (by simp)]; exact hS10_1
          · exact hS11_2
          · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
          · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
        · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
        · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
      rw [← hc0_eq] at hp0
      rw [← hcfg2] at hpI
      rw [← hc2_eq, hcfg3] at hp2
      rw [hhalt] at hp11
      let eInit0 := EvalsTo.trans C.fTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
      let eInit1 := EvalsTo.trans C.fTM.step _ _ _ ⟨hMi_out.steps, hpI⟩ ⟨B₀.length + 1, hp2⟩
      let eInit : EvalsToInTime C.fTM.step c0 (some (C.loopCfg A GS B₀))
          (2 * N + M + 3 + Mi.time.eval N) :=
        ⟨EvalsTo.trans C.fTM.step _ _ _ eInit0 eInit1, by
          dsimp only [eInit0, eInit1, EvalsTo.trans]
          simp only [List.length_reverse]; omega⟩
      let eEnd0 := EvalsTo.trans C.fTM.step _ _ _ ⟨1, hpEnd0⟩ ⟨A.reverse.length + 1, hp10⟩
      let eEnd : EvalsToInTime C.fTM.step (C.loopCfg A [] B_fin) (some (haltList C.fTM B_fin))
          (N + M + 3) :=
        ⟨EvalsTo.trans C.fTM.step _ _ _ eEnd0 ⟨B_fin.reverse.length + 1, hp11⟩,
          by dsimp only [eEnd0, EvalsTo.trans]; simp only [List.length_reverse]; omega⟩
      let eAll := EvalsToInTime.trans C.fTM.step _ _ _ _ _
        (EvalsToInTime.trans C.fTM.step _ _ _ _ _ eInit hLoop0) eEnd
      refine ⟨evalsInTime_mono eAll ?_⟩
      have hLoopBound : gs.length * stepBound ≤ N * polyIter.eval N := by
        refine Nat.mul_le_mul hgs_len ?_
        simp only [stepBound, polyIter, polySIn, M, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
        omega
      simp only [totalTime, M, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
  exact ⟨{
    tm := C.fTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun p => Classical.choice (hout p)
  }⟩

private lemma foldl_append_flatMap {γ δ : Type} (h : γ → List δ) (xs : List γ) (acc : List δ) :
    xs.foldl (fun b g => b ++ h g) acc = acc ++ xs.flatMap h := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]

theorem isPolyTime_flatMap {γ δ : Type} [BitstringEncoding γ] [BitstringEncoding δ]
    {h : γ → List δ} (hh : IsPolyTime h) :
    IsPolyTime (fun xs : List γ => xs.flatMap h) := by
  rcases hh with ⟨Mh⟩
  have hh' : IsPolyTime h := ⟨Mh⟩
  let Bh : ℕ := maxPushes Mh.tm
  let polyH : Polynomial ℕ := Polynomial.X + Mh.time * Polynomial.C Bh
  let B : Polynomial ℕ := Polynomial.X * polyH
  have hStep : IsPolyTime (fun p : (Bool × List δ) × γ => p.1.2 ++ h p.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_snd hh'))
      isPolyTime_append
  have hFold : IsPolyTime
      (fun p : Bool × List γ => p.2.foldl (fun b g => b ++ h g) ([] : List δ)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const []) hStep B ?_
    intro a done rem
    rw [foldl_append_flatMap, List.nil_append]
    let N := (bitEncode (a, done ++ rem)).length
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have helem : ∀ g ∈ done, (bitEncode (h g)).length ≤ polyH.eval N := by
      intro g hg
      have hg_mem : g ∈ done ++ rem := List.mem_append_left _ hg
      have hg_len : (bitEncode g).length ≤ N :=
        le_trans (elem_bitEncode_le_list_bitEncode hg_mem) hrem_le
      have hout := Mh.outputsFun g
      have h1 := evals_stk_length_le Mh.tm hout.steps _ _ hout.evals_in_steps Mh.tm.k₁
      rw [haltList_stk_k1, List.length_map] at h1
      have h0 := initList_stk_length_le Mh.tm
        ((bitEncode g).map Mh.inputAlphabet.invFun) Mh.tm.k₁
      rw [List.length_map] at h0
      have h2 : (bitEncode (h g)).length ≤ (bitEncode g).length + hout.steps * Bh :=
        le_trans h1 (Nat.add_le_add_right h0 _)
      have h3 : hout.steps ≤ Mh.time.eval N :=
        le_trans hout.steps_le_m (poly_eval_mono Mh.time hg_len)
      have h4 : hout.steps * Bh ≤ Mh.time.eval N * Bh := Nat.mul_le_mul_right Bh h3
      simp only [polyH, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hsum : ∀ sub : List γ, (∀ g ∈ sub, (bitEncode (h g)).length ≤ polyH.eval N) →
        (bitEncode (sub.flatMap h)).length ≤ sub.length * polyH.eval N := by
      intro sub hsub
      induction sub with
      | nil => simp [bitEncode_nil]
      | cons g sub ih =>
        rw [List.flatMap_cons, bitEncode_append, List.length_append, List.length_cons,
          Nat.succ_mul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have hbound := hsum done helem
    have hmul : done.length * polyH.eval N ≤ N * polyH.eval N :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_X]
    exact le_trans hbound hmul
  have hPair : IsPolyTime (fun xs : List γ => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp hPair hFold
  have heq : (fun xs : List γ => xs.foldl (fun b g => b ++ h g) []) = (fun xs => xs.flatMap h) := by
    funext xs; rw [foldl_append_flatMap, List.nil_append]
  exact heq ▸ hComp

theorem isPolyTime_map {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {g : α → β} (hg : IsPolyTime g) :
    IsPolyTime (fun xs : List α => xs.map g) := by
  have h1 : IsPolyTime (fun xs : List α => xs.flatMap (fun a => [g a])) :=
    isPolyTime_flatMap (isPolyTime_comp hg isPolyTime_singleton)
  have heq : (fun xs : List α => xs.flatMap (fun a => [g a])) = List.map g := by
    funext xs; induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih]
  exact heq ▸ h1

theorem isPolyTime_filter {α : Type} [BitstringEncoding α]
    {p : α → Bool} (hp : IsPolyTime p) :
    IsPolyTime (fun xs : List α => xs.filter p) := by
  have h1 : IsPolyTime (fun xs : List α => xs.flatMap (fun a => if p a then [a] else [])) :=
    isPolyTime_flatMap (isPolyTime_ite hp isPolyTime_singleton (isPolyTime_const []))
  have heq : (fun xs : List α => xs.flatMap (fun a => if p a then [a] else [])) = List.filter p := by
    funext xs; induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.flatMap_cons, List.filter_cons, ih]
      cases p a <;> simp
  exact heq ▸ h1

private lemma foldl_append_mapPair {α β : Type} (a : α) (xs : List β) (acc : List (α × β)) :
    xs.foldl (fun b g => b ++ [(a, g)]) acc = acc ++ xs.map (fun g => (a, g)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih => simp only [List.foldl_cons, List.map_cons, ih, List.append_assoc,
      List.singleton_append]

theorem isPolyTime_distribRight {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (fun p : α × List β => p.2.map (fun b => (p.1, b))) := by
  let B : Polynomial ℕ :=
    Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3)
  have hStep : IsPolyTime (fun q : (α × List (α × β)) × β => q.1.2 ++ [(q.1.1, q.2)]) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp
          (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
          isPolyTime_singleton))
      isPolyTime_append
  have hFold := isPolyTime_foldlCtx (isPolyTime_const ([] : List (α × β))) hStep B ?_
  · have heq : (fun p : α × List β => p.2.foldl (fun b g => b ++ [(p.1, g)]) []) =
        (fun p : α × List β => p.2.map (fun b => (p.1, b))) := by
      funext ⟨a, xs⟩; rw [foldl_append_mapPair, List.nil_append]
    exact heq ▸ hFold
  · intro a done rem
    rw [foldl_append_mapPair, List.nil_append]
    let N := (bitEncode (a, done ++ rem)).length
    have hA_le : (bitEncode a).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have hsum : ∀ sub : List β, (∀ g ∈ sub, (bitEncode g).length ≤ N) →
        (bitEncode (sub.map (fun g => (a, g)))).length ≤ sub.length * (6 * N + 3) := by
      intro sub hsub
      induction sub with
      | nil => simp [bitEncode_nil]
      | cons g sub ih =>
        rw [List.map_cons, bitEncode_cons, List.length_append, length_delimit, bitEncode_pair,
          List.length_append, length_delimit]
        have hmul : (g :: sub).length * (6 * N + 3) = sub.length * (6 * N + 3) + (6 * N + 3) := by
          rw [List.length_cons]; ring
        rw [hmul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have hbound := hsum done (fun g hg =>
      le_trans (elem_bitEncode_le_list_bitEncode (List.mem_append_left _ hg)) hrem_le)
    have hmul : done.length * (6 * N + 3) ≤ N * (6 * N + 3) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    exact le_trans hbound hmul

/- ### 6. Canonical little-endian binary encoding of `ℕ` and arithmetic combinators -/

def ofBitsLE : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBitsLE bs

private lemma getLast?_cons_nonempty {α : Type*} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl

lemma getLast?_ne_nil {α : Type*} {l : List α} {x : α} (h : l.getLast? = some x) :
    l ≠ [] := by
  intro h0; subst h0; cases h

lemma bitEncode_nat_eq (n : ℕ) : bitEncode n = encodeNat n := rfl

private lemma ofBitsLE_encodePosNum (p : PosNum) : ofBitsLE (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    change 0 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ)
    omega
  | bit1 q ih =>
    change 1 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ) + 1
    omega

lemma ofBitsLE_encodeNat (n : ℕ) : ofBitsLE (encodeNat n) = n := by
  unfold encodeNat
  have hm : ((n : Num) : ℕ) = n := Num.to_of_nat n
  cases h : (n : Num) with
  | zero =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE] using hm
  | pos p =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE_encodePosNum] using hm

private lemma encodePosNum_getLast (p : PosNum) : (encodePosNum p).getLast? = some true := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
  | bit1 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih

lemma encodeNat_canonical (n : ℕ) :
    encodeNat n = [] ∨ (encodeNat n).getLast? = some true := by
  unfold encodeNat
  cases (n : Num) with
  | zero => exact Or.inl rfl
  | pos p => exact Or.inr (encodePosNum_getLast p)

private lemma ofBitsLE_pos_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    0 < ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      rw [ofBitsLE]
      omega

private lemma tail_canonical {b : Bool} {bs : List Bool}
    (h : (b :: bs).getLast? = some true) : bs = [] ∨ bs.getLast? = some true := by
  cases bs with
  | nil => exact Or.inl rfl
  | cons c cs => exact Or.inr h

private lemma ofBitsLE_inj_canonical {xs ys : List Bool}
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true)
    (heq : ofBitsLE xs = ofBitsLE ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    rcases hy with rfl | hyl
    · rfl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hyl
      change 0 = ofBitsLE ys at heq
      omega
  | cons a xs ih =>
    have hxl : (a :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    rcases hy with rfl | hyl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hxl
      change ofBitsLE (a :: xs) = 0 at heq
      omega
    · cases ys with
      | nil => cases hyl
      | cons b ys =>
        rw [ofBitsLE, ofBitsLE] at heq
        have hab : a = b := by cases a <;> cases b <;> simp at heq ⊢ <;> omega
        have hrest : ofBitsLE xs = ofBitsLE ys := by cases a <;> cases b <;> simp at heq <;> omega
        rw [hab, ih (tail_canonical hxl) (tail_canonical hyl) hrest]

private lemma encodeNat_eq_of_ofBitsLE {n : ℕ} {bs : List Bool}
    (hbs : bs = [] ∨ bs.getLast? = some true) (hval : ofBitsLE bs = n) :
    encodeNat n = bs :=
  ofBitsLE_inj_canonical (encodeNat_canonical n) hbs (by rw [ofBitsLE_encodeNat, hval])

lemma encodeNat_zero : encodeNat 0 = [] := rfl

private lemma encodeNat_ne_nil_of_pos {n : ℕ} (hn : n ≠ 0) : encodeNat n ≠ [] := by
  intro h
  have h0 := ofBitsLE_encodeNat n
  rw [h, ofBitsLE] at h0
  exact hn h0.symm

lemma ofBitsLE_lt_two_pow (bs : List Bool) : ofBitsLE bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [ofBitsLE]
  | cons b bs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [ofBitsLE, List.length_cons, Nat.pow_succ]
    omega

lemma two_pow_pred_le_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    2 ^ (bs.length - 1) ≤ ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      simp only [List.length_cons, Nat.add_sub_cancel, ofBitsLE] at h1 ⊢
      rw [Nat.pow_succ]
      omega

lemma encodeNat_length_le_of_lt_two_pow (n m : ℕ) (h : n < 2 ^ m) :
    (encodeNat n).length ≤ m := by
  rcases encodeNat_canonical n with h0 | hlast
  · rw [h0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hlast
    rw [ofBitsLE_encodeNat] at h1
    have hne : (encodeNat n).length ≠ 0 :=
      List.length_pos_iff.mpr (getLast?_ne_nil hlast) |> Nat.ne_of_gt
    have hlt : (encodeNat n).length - 1 < m :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h)
    omega

private lemma ofBitsLE_replicate_false_append (k : ℕ) (bs : List Bool) :
    ofBitsLE (List.replicate k false ++ bs) = 2 ^ k * ofBitsLE bs := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, ofBitsLE, Bool.toNat_false, zero_add, ih,
      Nat.pow_succ]
    ring

private lemma getLast?_append_of_ne_nil {α : Type*} (xs : List α) {ys : List α} (hys : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append, getLast?_cons_nonempty _ (List.append_ne_nil_of_right_ne_nil xs hys), ih]

private lemma encodeNat_pos_decomp {n : ℕ} (hn : n ≠ 0) :
    encodeNat n = List.replicate (padicValNat 2 n) false ++ encodeNat (n.divMaxPow 2) ∧
      ∃ tail, encodeNat (n.divMaxPow 2) = true :: tail := by
  let v := padicValNat 2 n
  let u := n.divMaxPow 2
  have hfac : 2 ^ v * u = n := Nat.pow_padicValNat_mul_divMaxPow 2 n
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfac; exact hn hfac.symm
  have hodd : ¬ 2 ∣ u := Nat.not_dvd_divMaxPow (by decide : 1 < 2) hn
  have hne : encodeNat u ≠ [] := encodeNat_ne_nil_of_pos hu0
  cases hEu : encodeNat u with
  | nil => exact absurd hEu hne
  | cons b tail =>
    have hb_val : b.toNat + 2 * ofBitsLE tail = u := by
      rw [← ofBitsLE, ← hEu, ofBitsLE_encodeNat]
    have hb_true : b = true := by
      cases b
      · exfalso; apply hodd; refine ⟨ofBitsLE tail, ?_⟩; simp at hb_val; omega
      · rfl
    subst hb_true
    have hulast : (true :: tail).getLast? = some true := by
      have h1 := (encodeNat_canonical u).resolve_left hne
      rwa [hEu] at h1
    refine ⟨?_, tail, rfl⟩
    apply encodeNat_eq_of_ofBitsLE
    · right
      rw [getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      exact hulast
    · rw [ofBitsLE_replicate_false_append, ofBitsLE, hb_val]
      exact hfac

private lemma encodeNat_divMaxPow2 (n : ℕ) :
    encodeNat (n.divMaxPow 2) = (encodeNat n).dropWhile (!·) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [encodeNat_zero]
  · obtain ⟨hdec, tail, htail⟩ := encodeNat_pos_decomp hn
    rw [hdec, htail]
    induction (padicValNat 2 n) with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append]
      dsimp only [List.dropWhile]
      exact ih

private lemma encodeNat_ones (m : ℕ) : encodeNat (2 ^ m - 1) = List.replicate m true := by
  apply encodeNat_eq_of_ofBitsLE
  · cases m with
    | zero => exact Or.inl rfl
    | succ k =>
      right
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, getLast?_cons_nonempty _ (by simp)]
        exact ih
  · induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, ofBitsLE, Bool.toNat_true, ih, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega

/- #### 6a. `isPolyTime_addNat` -/

private def addBits : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, x :: xs, [] => xor x c :: addBits (x && c) xs []
  | c, [], y :: ys => xor y c :: addBits (y && c) [] ys
  | c, x :: xs, y :: ys =>
    xor (xor x y) c :: addBits ((x && y) || (x && c) || (y && c)) xs ys

private lemma ofBitsLE_addBits (c : Bool) (xs ys : List Bool) :
    ofBitsLE (addBits c xs ys) = c.toNat + ofBitsLE xs + ofBitsLE ys := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits, ofBitsLE]
    | cons y ys ihy =>
      simp only [addBits, ofBitsLE, ihy]
      cases c <;> cases y <;> (simp; try omega)
  | cons x xs ihx =>
    cases ys with
    | nil =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> (simp; try omega)
    | cons y ys =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> cases y <;> (simp; try omega)

private lemma addBits_getLast_true (c : Bool) (xs ys : List Bool)
    (hne : c = true ∨ xs ≠ [] ∨ ys ≠ [])
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true) :
    (addBits c xs ys).getLast? = some true := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil =>
      rcases hne with rfl | h | h
      · simp [addBits]
      · contradiction
      · contradiction
    | cons y ys ihy =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases ys with
      | nil =>
        have hy_true : y = true := by cases y; cases hyl; rfl
        subst hy_true
        cases c <;> simp [addBits]
      | cons y2 ys2 =>
        have hrec := ihy (y && c) (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inr hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
  | cons x xs ihx =>
    have hxl : (x :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    cases ys with
    | nil =>
      cases xs with
      | nil =>
        have hx_true : x = true := by cases x; cases hxl; rfl
        subst hx_true
        cases c <;> simp [addBits]
      | cons x2 xs2 =>
        have hrec := ihx (x && c) [] (Or.inr (Or.inl (List.cons_ne_nil _ _)))
          (Or.inr hxl) (Or.inl rfl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
    | cons y ys =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          have hx_true : x = true := by cases x; cases hxl; rfl
          have hy_true : y = true := by cases y; cases hyl; rfl
          subst hx_true; subst hy_true
          cases c <;> simp [addBits]
        | cons y2 ys2 =>
          have hrec := ihx ((x && y) || (x && c) || (y && c)) (y2 :: ys2)
            (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inl rfl) (Or.inr hyl)
          rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
          exact hrec
      | cons x2 xs2 =>
        have hrec := ihx ((x && y) || (x && c) || (y && c)) ys
          (Or.inr (Or.inl (List.cons_ne_nil _ _))) (Or.inr hxl) (tail_canonical hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec

private lemma encodeNat_add (a b : ℕ) :
    encodeNat (a + b) = addBits false (encodeNat a) (encodeNat b) := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp [encodeNat_zero, addBits]
  · have hne : false = true ∨ encodeNat a ≠ [] ∨ encodeNat b ≠ [] := by
      rcases eq_or_ne a 0 with rfl | ha
      · have hb : b ≠ 0 := fun hb => hab ⟨rfl, hb⟩
        exact Or.inr (Or.inr (encodeNat_ne_nil_of_pos hb))
      · exact Or.inr (Or.inl (encodeNat_ne_nil_of_pos ha))
    apply encodeNat_eq_of_ofBitsLE
    · exact Or.inr (addBits_getLast_true false _ _ hne
        (encodeNat_canonical a) (encodeNat_canonical b))
    · rw [ofBitsLE_addBits, Bool.toNat_false, zero_add, ofBitsLE_encodeNat, ofBitsLE_encodeNat]

private abbrev addNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.push 1 (fun v => xor (xor (v.1.getD false) (v.2.1.getD false)) v.2.2)
              (.load (fun v =>
                let x := v.1.getD false
                let y := v.2.1.getD false
                let c := v.2.2
                (none, none, (x && y) || (x && c) || (y && c)))
                (.goto (fun _ => 2))))
            (.branch (fun v => v.2.2)
              (.push 1 (fun _ => true)
                (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))))
    | 3 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 0 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
          .halt)

private abbrev mkAddCfg (l : Option (Fin 4)) (c : Bool) (s0 s1 s2 : List Bool) : addNatTM.Cfg :=
  ⟨l, (none, none, c), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩

private lemma add_p0 (xs rest acc : List Bool) :
    (flip bind addNatTM.step)^[xs.length + 1]
      (some (mkAddCfg (some 0) false (delimit xs ++ rest) acc [])) =
      some (mkAddCfg (some 1) false rest (xs.reverse ++ acc) []) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp only [addNatTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 0) false (delimit (b :: xs) ++ rest) acc []) =
        some (mkAddCfg (some 0) false (delimit xs ++ rest) (b :: acc) []) := by
      change TM2.step addNatTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp only [addNatTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma add_p1 (zs s0 acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 1) false s0 zs acc)) =
      some (mkAddCfg (some 2) false s0 [] (zs.reverse ++ acc)) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 1, _, _⟩ = some ⟨some 2, _, _⟩
    simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 1) false s0 (b :: zs) acc) =
        some (mkAddCfg (some 1) false s0 zs (b :: acc)) := by
      change TM2.step addNatTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma add_p2 (c : Bool) (xs ys acc : List Bool) :
    (flip bind addNatTM.step)^[max xs.length ys.length + 1]
      (some (mkAddCfg (some 2) c ys acc xs)) =
      some (mkAddCfg (some 3) false [] ((addBits c xs ys).reverse ++ acc) []) := by
  induction xs generalizing c ys acc with
  | nil =>
    induction ys generalizing c acc with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      cases c <;>
        (change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 3, _, _⟩
         simp [addNatTM, addBits, TM2.step, TM2.stepAux]
         funext i; fin_cases i <;> simp)
    | cons y ys ihy =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc []) =
          some (mkAddCfg (some 2) (y && c) ys (xor y c :: acc) []) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (y && c) (xor y c :: acc)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c [] acc (x :: xs)) =
          some (mkAddCfg (some 2) (x && c) [] (xor x c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (x && c) [] (xor x c :: acc)
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
    | cons y ys =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc (x :: xs)) =
          some (mkAddCfg (some 2) ((x && y) || (x && c) || (y && c)) ys
            (xor (xor x y) c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, addBits, List.reverse_cons, List.append_assoc,
        List.singleton_append]

private lemma add_p3 (zs acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 3) false acc zs [])) =
      some (mkAddCfg none false (zs.reverse ++ acc) [] []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 3, _, _⟩ = some ⟨none, _, _⟩
    simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 3) false acc (b :: zs) []) =
        some (mkAddCfg (some 3) false (b :: acc) zs []) := by
      change TM2.step addNatTM.m ⟨some 3, _, _⟩ = some ⟨some 3, _, _⟩
      simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma addBits_length_le (c : Bool) (xs ys : List Bool) :
    (addBits c xs ys).length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits]
    | cons y ys ihy =>
      have h1 := ihy (y && c)
      simp only [addBits, List.length_nil, List.length_cons, Nat.zero_max] at h1 ⊢
      omega
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have h1 := ihx (x && c) []
      simp only [addBits, List.length_cons, List.length_nil, Nat.max_zero] at h1 ⊢
      omega
    | cons y ys =>
      have h1 := ihx ((x && y) || (x && c) || (y && c)) ys
      simp only [addBits, List.length_cons, Nat.succ_max_succ]
      omega

theorem isPolyTime_addNat : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  refine ⟨{
    tm := addNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun ⟨a, b⟩ => ?_
  }⟩
  let A := encodeNat a
  let B := encodeNat b
  let S := addBits false A B
  change TM2OutputsInTime addNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun (encodeNat (a + b))))
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 5).eval (delimit A ++ B).length)
  rw [encodeNat_add]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList addNatTM (delimit A ++ B) = mkAddCfg (some 0) false (delimit A ++ B) [] [] := by
    dsimp [initList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkAddCfg none false S [] [] = haltList addNatTM S := by
    dsimp [haltList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := add_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := add_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := add_p2 false A B []
  rw [List.append_nil] at hp2
  have hp3 := add_p3 S.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
  let e01 := EvalsTo.trans addNatTM.step _ _ _
    ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let e23 := EvalsTo.trans addNatTM.step _ _ _
    ⟨max A.length B.length + 1, hp2⟩ ⟨S.reverse.length + 1, hp3⟩
  let eAll := EvalsTo.trans addNatTM.step _ _ _ e01 e23
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, e23, EvalsTo.trans]
  have hSlen : S.length ≤ max A.length B.length + 1 := addBits_length_le false A B
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/- #### 6b. `bitsMSB` and `isPolyTime_mulNat` -/

private abbrev bitsMSBTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 1 (fun _ => false)
          (.push 1 (fun v => v.getD false)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => ()))))))
        .halt)

private abbrev mkMSB (l : Option Unit) (s0 s1 : List Bool) : bitsMSBTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma msb_eval (xs : List Bool) (acc : List Bool) :
    (flip bind bitsMSBTM.step)^[xs.length + 1] (some (mkMSB (some ()) xs acc)) =
      some (mkMSB none [] (bitEncode xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step bitsMSBTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [bitsMSBTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, bitEncode_nil, List.nil_append,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : bitsMSBTM.step (mkMSB (some ()) (b :: xs) acc) =
        some (mkMSB (some ()) xs ([true, b, false] ++ acc)) := by
      change TM2.step bitsMSBTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [bitsMSBTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.getD_some, List.cons_append, List.nil_append,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, bitEncode_append, List.append_assoc, bitEncode_singleton]
    rfl

theorem isPolyTime_bitsMSB : IsPolyTime (fun n : ℕ => (encodeNat n).reverse) := by
  refine ⟨{
    tm := bitsMSBTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun n => ?_
  }⟩
  let X := encodeNat n
  change TM2OutputsInTime bitsMSBTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode X.reverse)))
    ((Polynomial.X + Polynomial.C 1).eval X.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList bitsMSBTM X = mkMSB (some ()) X [] := rfl
  have hhalt : mkMSB none [] (bitEncode X.reverse) = haltList bitsMSBTM (bitEncode X.reverse) := by
    dsimp [haltList, mkMSB, bitsMSBTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp := msb_eval X []
  rw [List.append_nil, hhalt] at hp
  refine ⟨⟨X.length + 1, by rw [hinit]; exact hp⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private def ofBitsMSB (bs : List Bool) : ℕ :=
  bs.foldl (fun q bit => 2 * q + bit.toNat) 0

private lemma foldl_horner_mul (a : ℕ) (bs : List Bool) (q : ℕ) :
    bs.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) (a * q) =
      a * bs.foldl (fun r bit => 2 * r + bit.toNat) q := by
  induction bs generalizing q with
  | nil => rfl
  | cons bit bs ih =>
    simp only [List.foldl_cons]
    have hstep : (a * q + a * q) + (if bit then a else 0) = a * (2 * q + bit.toNat) := by
      cases bit <;> simp <;> ring
    rw [hstep, ih]

private lemma ofBitsMSB_reverse (bs : List Bool) : ofBitsMSB bs.reverse = ofBitsLE bs := by
  unfold ofBitsMSB
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, ofBitsLE]
    omega

private lemma ofBitsMSB_lt_two_pow (bs : List Bool) : ofBitsMSB bs < 2 ^ bs.length := by
  unfold ofBitsMSB
  have hgen : ∀ (xs : List Bool) (q : ℕ), q < 2 ^ 0 →
      xs.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ xs.length := by
    intro xs
    have haux : ∀ (ys : List Bool) (k q : ℕ), q < 2 ^ k →
        ys.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ (k + ys.length) := by
      intro ys
      induction ys with
      | nil => intro k q hq; simpa using hq
      | cons b ys ih =>
        intro k q hq
        simp only [List.foldl_cons, List.length_cons]
        have hb : b.toNat ≤ 1 := by cases b <;> decide
        have hq' : 2 * q + b.toNat < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have hrec := ih (k + 1) (2 * q + b.toNat) hq'
        have heq : k + 1 + ys.length = k + (ys.length + 1) := by omega
        rwa [heq] at hrec
    intro q hq
    simpa using haux xs 0 q hq
  exact hgen bs 0 (by decide)

theorem isPolyTime_mulNat : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := by
  have hAcc2 : IsPolyTime (fun q : (ℕ × ℕ) × Bool => q.1.2 + q.1.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd))
      isPolyTime_addNat
  have hAddA : IsPolyTime (fun q : (ℕ × ℕ) × Bool => if q.2 then q.1.1 else 0) :=
    isPolyTime_ite isPolyTime_snd
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      (isPolyTime_const 0)
  have hStep : IsPolyTime
      (fun q : (ℕ × ℕ) × Bool => (q.1.2 + q.1.2) + (if q.2 then q.1.1 else 0)) :=
    isPolyTime_comp (isPolyTime_pair hAcc2 hAddA) isPolyTime_addNat
  have hFold : IsPolyTime (fun p : ℕ × List Bool =>
      p.2.foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep Polynomial.X ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hval : done.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) 0 =
        a * ofBitsMSB done := by
      simpa [ofBitsMSB] using foldl_horner_mul a done 0
    rw [hval, bitEncode_nat_eq]
    apply encodeNat_length_le_of_lt_two_pow
    simp only [Polynomial.eval_X]
    have ha : a < 2 ^ (encodeNat a).length := by
      have h1 := ofBitsLE_lt_two_pow (encodeNat a)
      rwa [ofBitsLE_encodeNat] at h1
    have hd : ofBitsMSB done < 2 ^ done.length := ofBitsMSB_lt_two_pow done
    have hmul : a * ofBitsMSB done < 2 ^ ((encodeNat a).length + done.length) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul'' ha hd
    have hlen : (encodeNat a).length + done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      simp only [N, bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]
      omega
    exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide : 0 < 2) hlen)
  have hMSB2 := isPolyTime_comp (isPolyTime_snd (α := ℕ) (β := ℕ)) isPolyTime_bitsMSB
  have hPrep : IsPolyTime (fun p : ℕ × ℕ => (p.1, (encodeNat p.2).reverse)) :=
    isPolyTime_pair isPolyTime_fst hMSB2
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun p : ℕ × ℕ =>
      ((encodeNat p.2).reverse).foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) =
      (fun p : ℕ × ℕ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have h1 := foldl_horner_mul a (encodeNat b).reverse 0
    rw [Nat.mul_zero] at h1
    rw [h1, show (encodeNat b).reverse.foldl (fun r bit => 2 * r + bit.toNat) 0 =
      ofBitsMSB (encodeNat b).reverse from rfl, ofBitsMSB_reverse, ofBitsLE_encodeNat]
  exact heq ▸ hComp

/- #### 6c. `isPolyTime_leNat`, `divMaxPow2`, `padicValNat 2`, and `modOneNat` -/

private def leBits : Bool → List Bool → List Bool → Bool
  | res, [], [] => res
  | res, x :: xs, [] => leBits (if x == false then res else false) xs []
  | res, [], y :: ys => leBits (if false == y then res else y) [] ys
  | res, x :: xs, y :: ys => leBits (if x == y then res else y) xs ys

private lemma leBits_spec (xs ys : List Bool) :
    leBits true xs ys = decide (ofBitsLE xs ≤ ofBitsLE ys) ∧
      leBits false xs ys = decide (ofBitsLE xs < ofBitsLE ys) := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [leBits, ofBitsLE]
    | cons y ys ihy =>
      obtain ⟨ht, hf⟩ := ihy
      cases y
      · rw [leBits, leBits]; change leBits true [] ys = _ ∧ leBits false [] ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true [] ys = _ ∧ leBits true [] ys = _; rw [ht]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
  | cons x xs ihx =>
    cases ys with
    | nil =>
      obtain ⟨ht, hf⟩ := ihx []
      cases x
      · rw [leBits, leBits]; change leBits true xs [] = _ ∧ leBits false xs [] = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits false xs [] = _ ∧ leBits false xs [] = _; rw [hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
    | cons y ys =>
      obtain ⟨ht, hf⟩ := ihx ys
      cases x <;> cases y
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits false xs ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits true xs ys = _; rw [ht]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits false xs ys = _ ∧ leBits false xs ys = _; rw [hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits false xs ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩

private abbrev leNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, true)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, true)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.load (fun v =>
              let x := v.1.getD false
              let y := v.2.1.getD false
              (none, none, if x == y then v.2.2 else y))
              (.goto (fun _ => 2)))
            (.push 0 (fun v => v.2.2)
              (.load (fun _ => (none, none, true)) .halt))))

private abbrev mkLeCfg (l : Option (Fin 3)) (res : Bool) (s0 s1 s2 : List Bool) : leNatTM.Cfg :=
  ⟨l, (none, none, res), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩

private lemma le_p0 (xs rest acc : List Bool) :
    (flip bind leNatTM.step)^[xs.length + 1]
      (some (mkLeCfg (some 0) true (delimit xs ++ rest) acc [])) =
      some (mkLeCfg (some 1) true rest (xs.reverse ++ acc) []) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step leNatTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp only [leNatTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 0) true (delimit (b :: xs) ++ rest) acc []) =
        some (mkLeCfg (some 0) true (delimit xs ++ rest) (b :: acc) []) := by
      change TM2.step leNatTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp only [leNatTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma le_p1 (zs s0 acc : List Bool) :
    (flip bind leNatTM.step)^[zs.length + 1] (some (mkLeCfg (some 1) true s0 zs acc)) =
      some (mkLeCfg (some 2) true s0 [] (zs.reverse ++ acc)) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step leNatTM.m ⟨some 1, _, _⟩ = some ⟨some 2, _, _⟩
    simp only [leNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 1) true s0 (b :: zs) acc) =
        some (mkLeCfg (some 1) true s0 zs (b :: acc)) := by
      change TM2.step leNatTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp only [leNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma le_p2 (res : Bool) (xs ys : List Bool) :
    (flip bind leNatTM.step)^[max xs.length ys.length + 1]
      (some (mkLeCfg (some 2) res ys [] xs)) =
      some (mkLeCfg none true [leBits res xs ys] [] []) := by
  induction xs generalizing res ys with
  | nil =>
    induction ys generalizing res with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨none, _, _⟩
      simp [leNatTM, leBits, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    | cons y ys ihy =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] []) =
          some (mkLeCfg (some 2) (if false == y then res else y) ys [] []) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (if false == y then res else y)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, leBits]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res [] [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == false then res else false) [] [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (if x == false then res else false) []
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, leBits]
    | cons y ys =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == y then res else y) ys [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, leBits]

theorem isPolyTime_leNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  refine ⟨{
    tm := leNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun ⟨a, b⟩ => ?_
  }⟩
  let A := encodeNat a
  let B := encodeNat b
  change TM2OutputsInTime leNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun [decide (a ≤ b)]))
    ((Polynomial.C 3 * Polynomial.X + Polynomial.C 3).eval (delimit A ++ B).length)
  simp only [Equiv.refl, List.map_id]
  have hspec : leBits true A B = decide (a ≤ b) := by
    rw [(leBits_spec A B).1, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
  rw [← hspec]
  have hinit : initList leNatTM (delimit A ++ B) = mkLeCfg (some 0) true (delimit A ++ B) [] [] := by
    dsimp [initList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkLeCfg none true [leBits true A B] [] [] = haltList leNatTM [leBits true A B] := by
    dsimp [haltList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := le_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := le_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := le_p2 true A B
  rw [hhalt] at hp2
  let e01 := EvalsTo.trans leNatTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let eAll := EvalsTo.trans leNatTM.step _ _ _ e01 ⟨max A.length B.length + 1, hp2⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/- #### 6d. `listSum`, `listLength`, unary `pow2`, and binary-search `Nat.sqrt` -/

private lemma foldl_add_eq_sum (xs : List ℕ) (acc : ℕ) :
    xs.foldl (· + ·) acc = acc + xs.sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    omega

theorem isPolyTime_listSum : IsPolyTime (fun xs : List ℕ => xs.sum) := by
  let B : Polynomial ℕ := Polynomial.C 2 * Polynomial.X
  have hStep : IsPolyTime (fun q : (Bool × ℕ) × ℕ => q.1.2 + q.2) :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_addNat
  have hFold : IsPolyTime (fun p : Bool × List ℕ => p.2.foldl (· + ·) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep B ?_
    intro a done rem
    rw [foldl_add_eq_sum, zero_add, bitEncode_nat_eq]
    let N := (bitEncode (a, done ++ rem)).length
    apply encodeNat_length_le_of_lt_two_pow
    simp only [B, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have hsum_le : ∀ sub : List ℕ, (∀ g ∈ sub, g < 2 ^ N) → sub.sum ≤ sub.length * 2 ^ N := by
      intro sub hsub
      induction sub with
      | nil => simp
      | cons g sub ih =>
        rw [List.sum_cons, List.length_cons, Nat.succ_mul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have helem : ∀ g ∈ done, g < 2 ^ N := by
      intro g hg
      have hg_len : (encodeNat g).length ≤ N :=
        le_trans (elem_bitEncode_le_list_bitEncode (List.mem_append_left _ hg)) hrem_le
      have hg_lt := ofBitsLE_lt_two_pow (encodeNat g)
      rw [ofBitsLE_encodeNat] at hg_lt
      exact lt_of_lt_of_le hg_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hg_len)
    have h1 : done.sum ≤ done.length * 2 ^ N := hsum_le done helem
    have h2 : done.length < 2 ^ N := lt_of_le_of_lt hdone_len Nat.lt_two_pow_self
    have h3 : done.length * 2 ^ N < 2 ^ N * 2 ^ N :=
      Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide : 0 < 2))
    rw [show 2 * N = N + N by omega, Nat.pow_add]
    exact lt_of_le_of_lt h1 h3
  have hPair : IsPolyTime (fun xs : List ℕ => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp hPair hFold
  have heq : (fun xs : List ℕ => xs.foldl (· + ·) 0) = List.sum := by
    funext xs; rw [foldl_add_eq_sum, zero_add]
  exact heq ▸ hComp

theorem isPolyTime_listLength {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.length) := by
  have h1 : IsPolyTime (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) :=
    isPolyTime_comp (isPolyTime_map (isPolyTime_const (1 : ℕ))) isPolyTime_listSum
  have heq : (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) = List.length := by
    funext xs
    induction xs with
    | nil => rfl
    | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  exact heq ▸ h1

private def unaryBlocks : ℕ → List Bool
  | 0 => []
  | m + 1 => true :: true :: false :: unaryBlocks m

private lemma bitEncode_replicate_true (m : ℕ) :
    bitEncode (List.replicate m true) = unaryBlocks m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, bitEncode_cons, ih]
    rfl

private abbrev unarySuccTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 1 (fun _ => false)
          (.push 1 (fun _ => true)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => ()))))))
        (.push 1 (fun _ => false)
          (.push 1 (fun _ => true)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) .halt)))))

private abbrev mkUSCfg (l : Option Unit) (s0 s1 : List Bool) : unarySuccTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma unarySucc_eval (xs : List Bool) (k : ℕ) :
    (flip bind unarySuccTM.step)^[xs.length + 1] (some (mkUSCfg (some ()) xs (unaryBlocks k))) =
      some (mkUSCfg none [] (unaryBlocks (xs.length + 1 + k))) := by
  induction xs generalizing k with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step unarySuccTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [unarySuccTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Nat.add_comm 1 k, unaryBlocks, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : unarySuccTM.step (mkUSCfg (some ()) (b :: xs) (unaryBlocks k)) =
        some (mkUSCfg (some ()) xs (unaryBlocks (k + 1))) := by
      change TM2.step unarySuccTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [unarySuccTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, unaryBlocks, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih (k + 1)]
    have heq : xs.length + 1 + (k + 1) = xs.length + 1 + 1 + k := by omega
    rw [heq]

theorem isPolyTime_unaryBitLenSucc {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => List.replicate ((bitEncode x).length + 1) true) := by
  refine ⟨{
    tm := unarySuccTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun x => ?_
  }⟩
  let L := bitEncode x
  change TM2OutputsInTime unarySuccTM (List.map (Equiv.refl Bool).invFun L)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (List.replicate (L.length + 1) true))))
    ((Polynomial.X + Polynomial.C 1).eval L.length)
  rw [bitEncode_replicate_true]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList unarySuccTM L = mkUSCfg (some ()) L (unaryBlocks 0) := rfl
  have hhalt : mkUSCfg none [] (unaryBlocks (L.length + 1)) =
      haltList unarySuccTM (unaryBlocks (L.length + 1)) := by
    dsimp [haltList, mkUSCfg, unarySuccTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp := unarySucc_eval L 0
  rw [Nat.add_zero, ← hinit, hhalt] at hp
  refine ⟨⟨L.length + 1, hp⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private lemma encodeNat_two_pow (m : ℕ) :
    encodeNat (2 ^ m) = List.replicate m false ++ [true] := by
  apply encodeNat_eq_of_ofBitsLE
  · right
    rw [getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  · rw [ofBitsLE_replicate_false_append, ofBitsLE, ofBitsLE, Bool.toNat_true, mul_zero, add_zero,
      mul_one]

private abbrev pow2LenTM : FinTM2 where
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
    | 0 => .push 1 (fun _ => true) (.goto (fun _ => 1))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.pop 0 (fun _ _ => none)
            (.pop 0 (fun _ _ => none)
              (.push 1 (fun _ => false) (.goto (fun _ => 1)))))
          .halt)

private abbrev mkPow2Cfg (l : Option (Fin 2)) (s0 s1 : List Bool) : pow2LenTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma pow2Len_p1 (us : List Bool) (k : ℕ) :
    (flip bind pow2LenTM.step)^[us.length + 1]
      (some (mkPow2Cfg (some 1) (bitEncode us) (List.replicate k false ++ [true]))) =
      some (mkPow2Cfg none [] (List.replicate (us.length + k) false ++ [true])) := by
  induction us generalizing k with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step pow2LenTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [pow2LenTM, bitEncode_nil, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil,
      Option.isSome_none, Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq,
      true_and]
    funext i; fin_cases i <;> simp
  | cons b us ih =>
    have hstep : pow2LenTM.step
        (mkPow2Cfg (some 1) (bitEncode (b :: us)) (List.replicate k false ++ [true])) =
        some (mkPow2Cfg (some 1) (bitEncode us) (List.replicate (k + 1) false ++ [true])) := by
      change TM2.step pow2LenTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      have hcons : bitEncode (b :: us) = true :: b :: false :: bitEncode us := rfl
      rw [hcons]
      simp only [pow2LenTM, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, List.replicate_succ,
        List.cons_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih (k + 1)]
    have heq : us.length + (k + 1) = us.length + 1 + k := by omega
    rw [heq]

theorem isPolyTime_pow2Len : IsPolyTime (fun us : List Bool => 2 ^ us.length) := by
  refine ⟨{
    tm := pow2LenTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun us => ?_
  }⟩
  let U := bitEncode us
  change TM2OutputsInTime pow2LenTM (List.map (Equiv.refl Bool).invFun U)
    (some (List.map (Equiv.refl Bool).invFun (encodeNat (2 ^ us.length))))
    ((Polynomial.X + Polynomial.C 2).eval U.length)
  rw [encodeNat_two_pow]
  simp only [Equiv.refl, List.map_id]
  have hp0 : (flip bind pow2LenTM.step)^[1] (some (initList pow2LenTM U)) =
      some (mkPow2Cfg (some 1) U (List.replicate 0 false ++ [true])) := by
    rw [Function.iterate_one, flip_bind_some]
    change TM2.step pow2LenTM.m (initList pow2LenTM U) = _
    simp [pow2LenTM, initList, TM2.step, TM2.stepAux]
    dsimp [mkPow2Cfg]; congr 1; congr 1; funext i; fin_cases i <;> simp
  have hp1 := pow2Len_p1 us 0
  have hhalt : mkPow2Cfg none [] (List.replicate us.length false ++ [true]) =
      haltList pow2LenTM (List.replicate us.length false ++ [true]) := by
    dsimp [haltList, mkPow2Cfg, pow2LenTM]; congr 1; funext i; fin_cases i <;> rfl
  simp only [add_zero] at hp1
  rw [hhalt] at hp1
  let eAll := EvalsTo.trans pow2LenTM.step _ _ _ ⟨1, hp0⟩ ⟨us.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  have hlen : us.length ≤ U.length := list_length_le_bitEncode_length us
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private lemma replicate_flatMap_replicate (a b : ℕ) :
    (List.replicate a true).flatMap (fun _ => List.replicate b true) =
      List.replicate (a * b) true := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, ← List.replicate_add, Nat.succ_mul,
      Nat.add_comm]

theorem isPolyTime_unaryPowSucc {α : Type} [BitstringEncoding α] (d : ℕ) :
    IsPolyTime (fun x : α => List.replicate (((bitEncode x).length + 1) ^ (d + 1)) true) := by
  induction d with
  | zero =>
    simpa only [zero_add, pow_one] using (isPolyTime_unaryBitLenSucc (α := α))
  | succ d ih =>
    have hBase : IsPolyTime (fun x : α => List.replicate ((bitEncode x).length + 1) true) :=
      isPolyTime_unaryBitLenSucc
    have hMul := isPolyTime_comp
      (isPolyTime_comp (isPolyTime_pair ih hBase) isPolyTime_distribRight)
      (isPolyTime_flatMap isPolyTime_fst)
    have heq : (fun x : α =>
        ((List.replicate ((bitEncode x).length + 1) true).map (fun b =>
          (List.replicate (((bitEncode x).length + 1) ^ (d + 1)) true, b))).flatMap Prod.fst) =
        (fun x : α => List.replicate (((bitEncode x).length + 1) ^ (d + 2)) true) := by
      funext x
      rw [List.flatMap_map, replicate_flatMap_replicate]
      congr 1; ring
    exact heq ▸ hMul

theorem isPolyTime_pow2BitLenPow {α : Type} [BitstringEncoding α] (d : ℕ) :
    IsPolyTime (fun x : α => 2 ^ (((bitEncode x).length + 1) ^ (d + 1))) := by
  have h1 := isPolyTime_comp (isPolyTime_unaryPowSucc (α := α) d) isPolyTime_pow2Len
  have heq : (fun x : α =>
      2 ^ (List.replicate (((bitEncode x).length + 1) ^ (d + 1)) true).length) =
      (fun x : α => 2 ^ (((bitEncode x).length + 1) ^ (d + 1))) := by
    funext x; rw [List.length_replicate]
  exact heq ▸ h1

/- #### 6e. Binary-search `isPolyTime_sqrtNat` -/

def revPows : ℕ → List ℕ
  | 0 => []
  | k + 1 => 2 ^ k :: revPows k

private lemma foldl_build_revPows (bs : List Bool) :
    bs.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ)) =
      (2 ^ bs.length, revPows bs.length) := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.length_append,
      List.length_singleton, revPows, List.singleton_append, Nat.pow_succ]
    congr 1
    omega

private lemma bitEncode_revPows_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (revPows k)).length ≤ k * (2 * N + 3) := by
  induction k with
  | zero => simp [revPows, bitEncode_nil]
  | succ k ih =>
    rw [revPows, bitEncode_cons, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton,
      Nat.succ_mul]
    have h1 := ih (by omega)
    nlinarith

theorem isPolyTime_powersDesc : IsPolyTime (fun n : ℕ => revPows (encodeNat n).length) := by
  let B : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3)
  have hDouble : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => q.1.2.1 + q.1.2.1) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst))
      isPolyTime_addNat
  have hCons : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => [q.1.2.1] ++ q.1.2.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
          isPolyTime_singleton)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd))
      isPolyTime_append
  have hStep := isPolyTime_pair hDouble hCons
  have hFold : IsPolyTime (fun p : Bool × List Bool =>
      p.2.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((1 : ℕ), ([] : List ℕ))) hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    rw [foldl_build_revPows, bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton]
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hrev := bitEncode_revPows_len done.length N hdone_len
    have hmul : done.length * (2 * N + 3) ≤ N * (2 * N + 3) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hPrep : IsPolyTime (fun n : ℕ => (false, (encodeNat n).reverse)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_bitsMSB
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun n : ℕ =>
      (((encodeNat n).reverse).foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2))
        ((1 : ℕ), ([] : List ℕ))).2) =
      (fun n : ℕ => revPows (encodeNat n).length) := by
    funext n
    rw [foldl_build_revPows, List.length_reverse]
  exact heq ▸ hComp


end PolyTimeLib

namespace PolyTimeRatLib

open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
open PolyTimeLib

/- ### 1. Transport and context combinators -/

theorem isPolyTime_of_bitEncode_eq_cod {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : α → γ} (hg : IsPolyTime g)
    (h : ∀ a, bitEncode (f a) = bitEncode (g a)) : IsPolyTime f := by
  rcases hg with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
  have hout := M.outputsFun a
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [h a]
  exact hout

theorem isPolyTime_of_bitEncode_eq_dom {α δ β : Type}
    [BitstringEncoding α] [BitstringEncoding δ] [BitstringEncoding β]
    {f : α → β} {g : δ → β} {enc : α → δ} (hg : IsPolyTime g)
    (he : ∀ a, bitEncode (enc a) = bitEncode a) (hf : ∀ a, f a = g (enc a)) :
    IsPolyTime f := by
  rcases hg with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
  have hout := M.outputsFun (enc a)
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [← he a, hf a]
  exact hout

theorem isPolyTime_mapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {g : α × β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x).map fun b => g (x, b)) := by
  have h1 : IsPolyTime (fun x => (x, f x)) := isPolyTime_pair isPolyTime_id hf
  have h2 : IsPolyTime (fun x => (f x).map fun b => (x, b)) :=
    isPolyTime_comp h1 isPolyTime_distribRight
  have h3 : IsPolyTime (fun x => ((f x).map fun b => (x, b)).map g) :=
    isPolyTime_comp h2 (isPolyTime_map hg)
  have heq : (fun x => ((f x).map fun b => (x, b)).map g) =
      (fun x => (f x).map fun b => g (x, b)) := by
    funext x; simp
  exact heq ▸ h3

theorem isPolyTime_flatMapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {h : α × β → List γ}
    (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => (f x).flatMap fun b => h (x, b)) := by
  have h1 : IsPolyTime (fun x => (x, f x)) := isPolyTime_pair isPolyTime_id hf
  have h2 : IsPolyTime (fun x => (f x).map fun b => (x, b)) :=
    isPolyTime_comp h1 isPolyTime_distribRight
  have h3 : IsPolyTime (fun x => ((f x).map fun b => (x, b)).flatMap h) :=
    isPolyTime_comp h2 (isPolyTime_flatMap hh)
  have heq : (fun x => ((f x).map fun b => (x, b)).flatMap h) =
      (fun x => (f x).flatMap fun b => h (x, b)) := by
    funext x; simp [List.flatMap_map]
  exact heq ▸ h3

/- ### 2. Boolean and equality combinators -/

theorem isPolyTime_not : IsPolyTime (fun b : Bool => !b) := by
  have h1 : IsPolyTime (fun b : Bool => if b then false else true) :=
    isPolyTime_ite isPolyTime_id (isPolyTime_const false) (isPolyTime_const true)
  have heq : (fun b : Bool => if b then false else true) = (fun b : Bool => !b) := by
    funext b; cases b <;> rfl
  exact heq ▸ h1

theorem isPolyTime_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then p.2 else false) :=
    isPolyTime_ite isPolyTime_fst isPolyTime_snd (isPolyTime_const false)
  have heq : (fun p : Bool × Bool => if p.1 then p.2 else false) = (fun p : Bool × Bool => p.1 && p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1

theorem isPolyTime_or : IsPolyTime (fun p : Bool × Bool => p.1 || p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then true else p.2) :=
    isPolyTime_ite isPolyTime_fst (isPolyTime_const true) isPolyTime_snd
  have heq : (fun p : Bool × Bool => if p.1 then true else p.2) = (fun p : Bool × Bool => p.1 || p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1

theorem isPolyTime_eqNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) :=
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_leNat
        (isPolyTime_comp (isPolyTime_pair isPolyTime_snd isPolyTime_fst) isPolyTime_leNat))
      isPolyTime_and
  have heq : (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) =
      (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, decide_false]
      by_cases hle : a ≤ b
      · have hgt : ¬ (b ≤ a) := fun hba => hab (Nat.le_antisymm hle hba)
        simp [hle, hgt]
      · simp [hle]
  exact heq ▸ h1

/- ### 3. `ℕ` subtraction, division, modulo, and GCD -/

lemma encodeNat_length_mono {m n : ℕ} (h : m ≤ n) :
    (encodeNat m).length ≤ (encodeNat n).length := by
  rcases encodeNat_canonical m with hm0 | hmlast
  · rw [hm0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hmlast
    rw [ofBitsLE_encodeNat] at h1
    have h2 := ofBitsLE_lt_two_pow (encodeNat n)
    rw [ofBitsLE_encodeNat] at h2
    have hne : (encodeNat m).length ≠ 0 :=
      Nat.ne_of_gt (List.length_pos_iff.mpr (getLast?_ne_nil hmlast))
    have hlt : (encodeNat m).length - 1 < (encodeNat n).length :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt (le_trans h1 h) h2)
    omega

private def subStep (ab : ℕ × ℕ) (r p : ℕ) : ℕ :=
  if decide (ab.2 + (r + p) ≤ ab.1) then r + p else r

private lemma foldl_subStep_le (ab : ℕ × ℕ) (xs : List ℕ) (r : ℕ) (hr : r ≤ ab.1) :
    xs.foldl (subStep ab) r ≤ ab.1 := by
  induction xs generalizing r with
  | nil => exact hr
  | cons p xs ih =>
    simp only [List.foldl_cons]
    apply ih
    dsimp only [subStep]
    by_cases h : ab.2 + (r + p) ≤ ab.1 <;> simp [h, hr]; omega

private lemma foldl_subStep_gt (ab : ℕ × ℕ) (xs : List ℕ) (hgt : ab.1 < ab.2) :
    xs.foldl (subStep ab) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.foldl_cons, subStep]
    have hnot : ¬ (ab.2 + (0 + p) ≤ ab.1) := by omega
    simp only [Nat.zero_add]
    have hnot' : ¬ (ab.2 + p ≤ ab.1) := by omega
    simp [hnot', ih]

private lemma foldl_subStep_le_spec (ab : ℕ × ℕ) (hle : ab.2 ≤ ab.1) (k r : ℕ)
    (hlo : r ≤ ab.1 - ab.2) (hhi : ab.1 - ab.2 < r + 2 ^ k) :
    (revPows k).foldl (subStep ab) r = ab.1 - ab.2 := by
  induction k generalizing r with
  | zero =>
    simp only [revPows, List.foldl_nil]
    omega
  | succ k ih =>
    rw [revPows, List.foldl_cons]
    dsimp only [subStep]
    by_cases h : ab.2 + (r + 2 ^ k) ≤ ab.1
    · simp only [h, decide_true, ↓reduceIte]
      apply ih (r + 2 ^ k) (by omega)
      rw [Nat.pow_succ] at hhi
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih r hlo (by omega)

theorem isPolyTime_subNat : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) := by
  have hCand : IsPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 + q.2) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_addNat
  have hCond : IsPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => decide (q.1.1.2 + (q.1.2 + q.2) ≤ q.1.1.1)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp
          (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) hCand)
          isPolyTime_addNat)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst))
      isPolyTime_leNat
  have hStep : IsPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => subStep q.1.1 q.1.2 q.2) :=
    isPolyTime_ite hCond hCand (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.foldl (subStep p.1) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep Polynomial.X ?_
    intro ab done rem
    let N := (bitEncode (ab, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => subStep ab b g) 0 = done.foldl (subStep ab) 0 := rfl
    rw [hfold_eq]
    have hle : done.foldl (subStep ab) 0 ≤ ab.1 := foldl_subStep_le ab done 0 (Nat.zero_le _)
    have hlen1 : (bitEncode (done.foldl (subStep ab) 0)).length ≤ (encodeNat ab.1).length := by
      rw [bitEncode_nat_eq]; exact encodeNat_length_mono hle
    have hlen2 : (encodeNat ab.1).length ≤ (bitEncode ab).length := by
      rw [bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]; omega
    have hlen3 : (bitEncode ab).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    simp only [Polynomial.eval_X]
    omega
  have hPows : IsPolyTime (fun ab : ℕ × ℕ => revPows (encodeNat ab.1).length) :=
    isPolyTime_comp (f := Prod.fst) (g := fun n : ℕ => revPows (encodeNat n).length)
      isPolyTime_fst isPolyTime_powersDesc
  have hPrep : IsPolyTime (fun ab : ℕ × ℕ => (ab, revPows (encodeNat ab.1).length)) :=
    isPolyTime_pair isPolyTime_id hPows
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun ab : ℕ × ℕ => (revPows (encodeNat ab.1).length).foldl (subStep ab) 0) =
      (fun ab : ℕ × ℕ => ab.1 - ab.2) := by
    funext ⟨a, b⟩
    by_cases h : b ≤ a
    · apply foldl_subStep_le_spec (a, b) h _ 0 (Nat.zero_le _)
      rw [zero_add]
      have hlt := ofBitsLE_lt_two_pow (encodeNat a)
      rw [ofBitsLE_encodeNat] at hlt
      exact lt_of_le_of_lt (Nat.sub_le a b) hlt
    · have hgt : a < b := Nat.lt_of_not_ge h
      rw [foldl_subStep_gt (a, b) _ hgt, Nat.sub_eq_zero_of_le (le_of_lt hgt)]
  exact heq ▸ hComp

private def divModStep (b : ℕ) (qr : ℕ × ℕ) (p : ℕ) : ℕ × ℕ :=
  if decide (b = 0) then qr else
    if decide (p * b ≤ qr.2) then (qr.1 + p, qr.2 - p * b) else qr

private lemma divModStep_zero (qr : ℕ × ℕ) (p : ℕ) : divModStep 0 qr p = qr := rfl

private lemma divModStep_pos {b : ℕ} (hb : b ≠ 0) (qr : ℕ × ℕ) (p : ℕ) :
    divModStep b qr p = if p * b ≤ qr.2 then (qr.1 + p, qr.2 - p * b) else qr := by
  simp [divModStep, hb]

private lemma foldl_divModStep_inv (a b : ℕ) (xs : List ℕ) (q r : ℕ)
    (hinv : b = 0 ∧ q = 0 ∧ r = a ∨ 0 < b ∧ q * b + r = a) :
    let res := xs.foldl (divModStep b) (q, r)
    b = 0 ∧ res.1 = 0 ∧ res.2 = a ∨ 0 < b ∧ res.1 * b + res.2 = a := by
  induction xs generalizing q r with
  | nil => exact hinv
  | cons p xs ih =>
    simp only [List.foldl_cons]
    rcases hinv with ⟨rfl, rfl, rfl⟩ | ⟨hb, heq⟩
    · rw [divModStep_zero]
      exact ih 0 r (Or.inl ⟨rfl, rfl, rfl⟩)
    · have hbnz : b ≠ 0 := Nat.ne_of_gt hb
      rw [divModStep_pos hbnz]
      by_cases hle : p * b ≤ r
      · rw [if_pos hle]
        exact ih (q + p) (r - p * b) (Or.inr ⟨hb, by rw [Nat.add_mul]; omega⟩)
      · rw [if_neg hle]
        exact ih q r (Or.inr ⟨hb, heq⟩)

private lemma foldl_divModStep_spec (a b : ℕ) (hb : 0 < b) (k q r : ℕ)
    (heq : q * b + r = a) (hrem : r < 2 ^ k * b) :
    (revPows k).foldl (divModStep b) (q, r) = (a / b, a % b) := by
  induction k generalizing q r with
  | zero =>
    simp only [revPows, List.foldl_nil, Nat.pow_zero, one_mul] at hrem ⊢
    have hdiv : q = a / b ∧ r = a % b := by
      have h1 : a / b = q := by
        rw [← heq, mul_comm q b, Nat.mul_add_div hb, Nat.div_eq_of_lt hrem, add_zero]
      have h2 : a % b = r := by
        rw [← heq, mul_comm q b, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
      exact ⟨h1.symm, h2.symm⟩
    exact Prod.ext hdiv.1 hdiv.2
  | succ k ih =>
    rw [revPows, List.foldl_cons]
    have hbnz : b ≠ 0 := Nat.ne_of_gt hb
    by_cases hle : 2 ^ k * b ≤ r
    · have hstep : divModStep b (q, r) (2 ^ k) = (q + 2 ^ k, r - 2 ^ k * b) := by
        simp [divModStep, hbnz, hle]
      rw [hstep]
      apply ih (q + 2 ^ k) (r - 2 ^ k * b)
      · rw [Nat.add_mul]; omega
      · have h2 : 2 ^ (k + 1) * b = 2 ^ k * b + 2 ^ k * b := by rw [Nat.pow_succ]; ring
        rw [h2] at hrem
        omega
    · have hstep : divModStep b (q, r) (2 ^ k) = (q, r) := by
        simp [divModStep, hbnz, hle]
      rw [hstep]
      exact ih q r heq (Nat.lt_of_not_ge hle)

theorem isPolyTime_divModNat : IsPolyTime (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2)) := by
  have hPb : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.2 * q.1.1.2) :=
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_snd
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd))
      isPolyTime_mulNat
  have hNewQ : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.1 + q.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        isPolyTime_snd)
      isPolyTime_addNat
  have hNewR : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.2 - q.2 * q.1.1.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        hPb)
      isPolyTime_subNat
  have hCondLe : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => decide (q.2 * q.1.1.2 ≤ q.1.2.2)) :=
    isPolyTime_comp
      (isPolyTime_pair hPb
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd))
      isPolyTime_leNat
  have hCondB0 : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => decide (q.1.1.2 = 0)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
        (isPolyTime_const 0))
      isPolyTime_eqNat
  have hQR : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hInner : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
      if decide (q.2 * q.1.1.2 ≤ q.1.2.2) then (q.1.2.1 + q.2, q.1.2.2 - q.2 * q.1.1.2) else q.1.2) :=
    isPolyTime_ite hCondLe (isPolyTime_pair hNewQ hNewR) hQR
  have hStep : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => divModStep q.1.1.2 q.1.2 q.2) :=
    isPolyTime_ite hCondB0 hQR hInner
  have hInit : IsPolyTime (fun ab : ℕ × ℕ => (0, ab.1)) :=
    isPolyTime_pair (isPolyTime_const 0) isPolyTime_fst
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.foldl (divModStep p.1.2) (0, p.1.1)) := by
    refine isPolyTime_foldlCtx hInit hStep B ?_
    intro ab done rem
    let N := (bitEncode (ab, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => divModStep ab.2 b g) (0, ab.1) =
        done.foldl (divModStep ab.2) (0, ab.1) := rfl
    rw [hfold_eq]
    have hinit_inv : ab.2 = 0 ∧ 0 = 0 ∧ ab.1 = ab.1 ∨ 0 < ab.2 ∧ 0 * ab.2 + ab.1 = ab.1 := by
      rcases Nat.eq_zero_or_pos ab.2 with h0 | hb
      · exact Or.inl ⟨h0, rfl, rfl⟩
      · exact Or.inr ⟨hb, by ring⟩
    have hinv := foldl_divModStep_inv ab.1 ab.2 done 0 ab.1 hinit_inv
    have hq_le : (done.foldl (divModStep ab.2) (0, ab.1)).1 ≤ ab.1 := by
      rcases hinv with ⟨_, hq, _⟩ | ⟨hb, heq⟩
      · omega
      · have h1 : (done.foldl (divModStep ab.2) (0, ab.1)).1 ≤
            (done.foldl (divModStep ab.2) (0, ab.1)).1 * ab.2 := Nat.le_mul_of_pos_right _ hb
        omega
    have hr_le : (done.foldl (divModStep ab.2) (0, ab.1)).2 ≤ ab.1 := by
      rcases hinv with ⟨_, _, hr⟩ | ⟨_, heq⟩ <;> omega
    have hlen_a : (encodeNat ab.1).length ≤ N := by
      have h1 : (encodeNat ab.1).length ≤ (bitEncode ab).length := by
        rw [bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]; omega
      have h2 : (bitEncode ab).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
      omega
    have hq_len : (encodeNat (done.foldl (divModStep ab.2) (0, ab.1)).1).length ≤ N :=
      le_trans (encodeNat_length_mono hq_le) hlen_a
    have hr_len : (encodeNat (done.foldl (divModStep ab.2) (0, ab.1)).2).length ≤ N :=
      le_trans (encodeNat_length_mono hr_le) hlen_a
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, bitEncode_nat_eq]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPows : IsPolyTime (fun ab : ℕ × ℕ => revPows (encodeNat ab.1).length) :=
    isPolyTime_comp (f := Prod.fst) (g := fun n : ℕ => revPows (encodeNat n).length)
      isPolyTime_fst isPolyTime_powersDesc
  have hPrep : IsPolyTime (fun ab : ℕ × ℕ => (ab, revPows (encodeNat ab.1).length)) :=
    isPolyTime_pair isPolyTime_id hPows
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun ab : ℕ × ℕ => (revPows (encodeNat ab.1).length).foldl (divModStep ab.2) (0, ab.1)) =
      (fun ab : ℕ × ℕ => (ab.1 / ab.2, ab.1 % ab.2)) := by
    funext ⟨a, b⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have hinv := foldl_divModStep_inv a 0 (revPows (encodeNat a).length) 0 a (Or.inl ⟨rfl, rfl, rfl⟩)
      rcases hinv with ⟨_, h1, h2⟩ | ⟨hc, _⟩
      · simp [Prod.ext_iff, h1, h2]
      · omega
    · apply foldl_divModStep_spec a b hb _ 0 a (by ring)
      have hlt := ofBitsLE_lt_two_pow (encodeNat a)
      rw [ofBitsLE_encodeNat] at hlt
      exact lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right _ hb)
  exact heq ▸ hComp

theorem isPolyTime_divNat : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2) :=
  isPolyTime_comp isPolyTime_divModNat isPolyTime_fst

theorem isPolyTime_modNat : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2) :=
  isPolyTime_comp isPolyTime_divModNat isPolyTime_snd

private def euclidStep (xy : ℕ × ℕ) (_ : Bool) : ℕ × ℕ :=
  if decide (xy.2 = 0) then xy else (xy.2, xy.1 % xy.2)

private lemma euclidStep_zero (x : ℕ) (c : Bool) : euclidStep (x, 0) c = (x, 0) := rfl

private lemma euclidStep_pos {x y : ℕ} (hy : y ≠ 0) (c : Bool) :
    euclidStep (x, y) c = (y, x % y) := by
  simp [euclidStep, hy]

private lemma foldl_euclidStep_inv (a b : ℕ) (xs : List Bool) (x y : ℕ)
    (hgcd : Nat.gcd x y = Nat.gcd a b) (hmax : x ≤ max a b ∧ y ≤ max a b) :
    let res := xs.foldl euclidStep (x, y)
    Nat.gcd res.1 res.2 = Nat.gcd a b ∧ res.1 ≤ max a b ∧ res.2 ≤ max a b := by
  induction xs generalizing x y with
  | nil => exact ⟨hgcd, hmax⟩
  | cons c xs ih =>
    simp only [List.foldl_cons]
    by_cases hy : y = 0
    · subst hy
      rw [euclidStep_zero]
      exact ih x 0 hgcd hmax
    · rw [euclidStep_pos hy]
      apply ih
      · rw [Nat.gcd_comm y (x % y), ← Nat.gcd_rec, Nat.gcd_comm]
        exact hgcd
      · exact ⟨hmax.2, le_trans (Nat.mod_le x y) hmax.1⟩

private lemma euclidStep_two_steps_mod {x y : ℕ} (_hx : 0 < x) (hy : 0 < y) (hle : y ≤ x) :
    2 * (y * (x % y)) < x * y := by
  have h1 : x = y * (x / y) + x % y := (Nat.div_add_mod x y).symm
  have hdiv : 1 ≤ x / y := Nat.div_pos hle hy
  have h2 : y + x % y ≤ x := by
    calc y + x % y = y * 1 + x % y := by ring
      _ ≤ y * (x / y) + x % y := Nat.add_le_add_right (Nat.mul_le_mul_left y hdiv) _
      _ = x := h1.symm
  have hmod : x % y < y := Nat.mod_lt x hy
  have hlt : 2 * (x % y) < x := by omega
  calc 2 * (y * (x % y)) = (2 * (x % y)) * y := by ring
    _ < x * y := Nat.mul_lt_mul_of_pos_right hlt hy

private lemma foldl_euclidStep_zero_of_pos (t : ℕ) (xs : List Bool) (x y : ℕ)
    (_hx : 0 < x) (hlt : 2 * x * y < 2 ^ t) (hlen : 2 * t ≤ xs.length) :
    (xs.foldl euclidStep (x, y)).2 = 0 := by
  induction t generalizing xs x y with
  | zero =>
    simp only [Nat.pow_zero] at hlt
    have hy0 : y = 0 := by nlinarith
    subst hy0
    clear hlt hlen _hx
    induction xs with
    | nil => rfl
    | cons c xs ih =>
      simp only [List.foldl_cons, euclidStep_zero]
      exact ih
  | succ t ih =>
    rcases eq_or_ne y 0 with rfl | hy0
    · clear hlt hlen _hx
      induction xs with
      | nil => rfl
      | cons c xs ih =>
        simp only [List.foldl_cons, euclidStep_zero]
        exact ih
    · have hy : 0 < y := Nat.pos_of_ne_zero hy0
      have hx : 0 < x := _hx
      rcases xs with _ | ⟨c1, _ | ⟨c2, xs⟩⟩
      · simp at hlen
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      simp only [List.foldl_cons]
      have hlen' : 2 * t ≤ xs.length := by simp only [List.length_cons] at hlen; omega
      by_cases hle : y ≤ x
      · have hmod := euclidStep_two_steps_mod hx hy hle
        rw [euclidStep_pos hy0 c1]
        by_cases hm0 : x % y = 0
        · rw [hm0, euclidStep_zero]
          clear ih hlt hlen hlen' hmod
          induction xs with
          | nil => rfl
          | cons c xs ihs => simp only [List.foldl_cons, euclidStep_zero]; exact ihs
        · have hmpos : 0 < x % y := Nat.pos_of_ne_zero hm0
          rw [euclidStep_pos hm0 c2]
          have hlt2 : 2 * (x % y) * (y % (x % y)) < 2 ^ t := by
            have h1 : y % (x % y) < y := lt_trans (Nat.mod_lt y hmpos) (Nat.mod_lt x hy)
            have h2 : (x % y) * (y % (x % y)) < (x % y) * y :=
              Nat.mul_lt_mul_of_pos_left h1 hmpos
            have h3 : 2 * ((x % y) * (y % (x % y))) < x * y := by
              calc 2 * ((x % y) * (y % (x % y))) < 2 * ((x % y) * y) := by omega
                _ = 2 * (y * (x % y)) := by ring
                _ < x * y := hmod
            have h4 : 2 * (x * y) < 2 * 2 ^ t := by
              calc 2 * (x * y) = 2 * x * y := by ring
                _ < 2 ^ (t + 1) := hlt
                _ = 2 * 2 ^ t := by rw [Nat.pow_succ]; ring
            calc 2 * (x % y) * (y % (x % y)) = 2 * ((x % y) * (y % (x % y))) := by ring
              _ < 2 ^ t := by omega
          exact ih xs (x % y) (y % (x % y)) hmpos hlt2 hlen'
      · have hxy : x < y := Nat.lt_of_not_ge hle
        have hx0 : x ≠ 0 := Nat.ne_of_gt hx
        rw [euclidStep_pos hy0 c1, Nat.mod_eq_of_lt hxy, euclidStep_pos hx0 c2]
        have hmod := euclidStep_two_steps_mod hy hx (le_of_lt hxy)
        have hlt2 : 2 * x * (y % x) < 2 ^ t := by
          have h3 : 2 * (x * (y % x)) < x * y := by
            calc 2 * (x * (y % x)) < y * x := hmod
              _ = x * y := by ring
          have h4 : 2 * (x * y) < 2 * 2 ^ t := by
            calc 2 * (x * y) = 2 * x * y := by ring
              _ < 2 ^ (t + 1) := hlt
              _ = 2 * 2 ^ t := by rw [Nat.pow_succ]; ring
          calc 2 * x * (y % x) = 2 * (x * (y % x)) := by ring
            _ < 2 ^ t := by omega
        exact ih xs x (y % x) hx hlt2 hlen'

theorem isPolyTime_gcdNat : IsPolyTime (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) := by
  have hCond : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => decide (q.1.2.2 = 0)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        (isPolyTime_const 0))
      isPolyTime_eqNat
  have hXY : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hNext : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool =>
      (q.1.2.2, q.1.2.1 % q.1.2.2)) :=
    isPolyTime_pair
      (isPolyTime_comp hXY isPolyTime_snd)
      (isPolyTime_comp hXY isPolyTime_modNat)
  have hStep : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => euclidStep q.1.2 q.2) :=
    isPolyTime_ite hCond hXY hNext
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2.foldl euclidStep p.1) := by
    refine isPolyTime_foldlCtx isPolyTime_id hStep B ?_
    intro ab done rem
    let N := (bitEncode (ab, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => euclidStep b g) (id ab) = done.foldl euclidStep ab := rfl
    rw [hfold_eq]
    have hinv := foldl_euclidStep_inv ab.1 ab.2 done ab.1 ab.2 rfl ⟨le_max_left _ _, le_max_right _ _⟩
    have hlen_max : (encodeNat (max ab.1 ab.2)).length ≤ (bitEncode ab).length := by
      rw [bitEncode_pair, bitEncode_nat_eq, bitEncode_nat_eq, List.length_append, length_delimit]
      rcases max_choice ab.1 ab.2 with hmax | hmax <;> rw [hmax] <;> omega
    have hlen_ab : (bitEncode ab).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    have h1 : (encodeNat (done.foldl euclidStep ab).1).length ≤ N :=
      le_trans (encodeNat_length_mono hinv.2.1) (le_trans hlen_max hlen_ab)
    have h2 : (encodeNat (done.foldl euclidStep ab).2).length ≤ N :=
      le_trans (encodeNat_length_mono hinv.2.2) (le_trans hlen_max hlen_ab)
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, bitEncode_nat_eq]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  let uFn : (ℕ × ℕ) → List Bool := fun ab => List.replicate ((bitEncode ab).length + 1) true
  have huFn : IsPolyTime uFn := isPolyTime_unaryBitLenSucc
  have hLenList : IsPolyTime (fun ab : ℕ × ℕ => uFn ab ++ uFn ab) :=
    isPolyTime_comp (f := fun ab : ℕ × ℕ => (uFn ab, uFn ab)) (g := fun p : List Bool × List Bool => p.1 ++ p.2)
      (isPolyTime_pair huFn huFn) isPolyTime_append
  have hPrep : IsPolyTime (fun ab : ℕ × ℕ => (ab, uFn ab ++ uFn ab)) :=
    isPolyTime_pair isPolyTime_id hLenList
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_fst
  have heq : (fun ab : ℕ × ℕ => ((uFn ab ++ uFn ab).foldl euclidStep ab).1) =
      (fun ab : ℕ × ℕ => Nat.gcd ab.1 ab.2) := by
    funext ⟨a, b⟩
    set xs := uFn (a, b) ++ uFn (a, b)
    have hinv := foldl_euclidStep_inv a b xs a b rfl ⟨le_max_left _ _, le_max_right _ _⟩
    have hzero : (xs.foldl euclidStep (a, b)).2 = 0 := by
      rcases eq_or_ne b 0 with rfl | hb0
      · clear hinv
        induction xs with
        | nil => rfl
        | cons _ xs ih => simp only [List.foldl_cons, euclidStep, decide_true, ↓reduceIte]; exact ih
      · rcases eq_or_ne a 0 with rfl | ha0
        · have hne : xs ≠ [] := by simp [xs, uFn]
          rcases List.exists_cons_of_ne_nil hne with ⟨hd, tl, hxs⟩
          rw [hxs, List.foldl_cons]
          have hstep : euclidStep (0, b) hd = (b, 0) := by simp [euclidStep, hb0]
          rw [hstep]
          clear hinv hxs hne hstep
          induction tl with
          | nil => rfl
          | cons _ tl ih => simp only [List.foldl_cons, euclidStep_zero]; exact ih
        · have ha : 0 < a := Nat.pos_of_ne_zero ha0
          have ha_lt := ofBitsLE_lt_two_pow (encodeNat a)
          have hb_lt := ofBitsLE_lt_two_pow (encodeNat b)
          rw [ofBitsLE_encodeNat] at ha_lt hb_lt
          have hmul : 2 * a * b < 2 ^ ((encodeNat a).length + (encodeNat b).length + 1) := by
            calc 2 * a * b = 2 * (a * b) := by ring
              _ < 2 * (2 ^ (encodeNat a).length * 2 ^ (encodeNat b).length) := by
                  have hprod := Nat.mul_lt_mul'' ha_lt hb_lt; omega
              _ = 2 ^ ((encodeNat a).length + (encodeNat b).length + 1) := by
                  rw [Nat.pow_add, Nat.pow_succ]; ring
          have hlen : 2 * ((encodeNat a).length + (encodeNat b).length + 1) ≤ xs.length := by
            simp only [xs, uFn, List.length_append, List.length_replicate, bitEncode_pair,
              length_delimit, bitEncode_nat_eq]
            omega
          exact foldl_euclidStep_zero_of_pos ((encodeNat a).length + (encodeNat b).length + 1)
            xs a b ha hmul hlen
    rw [← hinv.1, hzero, Nat.gcd_zero_right]
  exact heq ▸ hComp

/- ### 4. `ℤ` arithmetic combinators -/

theorem isPolyTime_intToNat : IsPolyTime Int.toNat :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_fst (enc := fun z : ℤ => (z.toNat, (-z).toNat))
    (fun _ => rfl) (fun _ => rfl)

theorem isPolyTime_intNegToNat : IsPolyTime (fun z : ℤ => (-z).toNat) :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_snd (enc := fun z : ℤ => (z.toNat, (-z).toNat))
    (fun _ => rfl) (fun _ => rfl)

theorem isPolyTime_intFromPair : IsPolyTime (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => (p.1 - p.2, p.2 - p.1)) :=
    isPolyTime_pair isPolyTime_subNat
      (isPolyTime_comp (isPolyTime_pair isPolyTime_snd isPolyTime_fst) isPolyTime_subNat)
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro ⟨a, b⟩
  change bitEncode ((((a : ℤ) - (b : ℤ)).toNat, (-((a : ℤ) - (b : ℤ))).toNat)) =
    bitEncode (a - b, b - a)
  congr 1; ext <;> dsimp only <;> omega

theorem isPolyTime_natToInt : IsPolyTime (fun n : ℕ => (n : ℤ)) := by
  have h1 : IsPolyTime (fun n : ℕ => (n, (0 : ℕ))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const (0 : ℕ))
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro n
  change bitEncode (((n : ℤ).toNat, (-(n : ℤ)).toNat)) = bitEncode (n, (0 : ℕ))
  congr 1; ext <;> dsimp only <;> omega

theorem isPolyTime_negInt : IsPolyTime (fun z : ℤ => -z) := by
  have h1 : IsPolyTime (fun z : ℤ => ((-z).toNat, z.toNat)) :=
    isPolyTime_pair isPolyTime_intNegToNat isPolyTime_intToNat
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro z
  change bitEncode (((-z).toNat, (-(-z)).toNat)) = bitEncode ((-z).toNat, z.toNat)
  rw [neg_neg]

theorem isPolyTime_addInt : IsPolyTime (fun p : ℤ × ℤ => p.1 + p.2) := by
  have hPos : IsPolyTime (fun p : ℤ × ℤ => p.1.toNat + p.2.toNat) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat)
        (isPolyTime_comp isPolyTime_snd isPolyTime_intToNat))
      isPolyTime_addNat
  have hNeg : IsPolyTime (fun p : ℤ × ℤ => (-p.1).toNat + (-p.2).toNat) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
        (isPolyTime_comp (f := Prod.snd) (g := fun z : ℤ => (-z).toNat) isPolyTime_snd isPolyTime_intNegToNat))
      isPolyTime_addNat
  have h1 : IsPolyTime (fun p : ℤ × ℤ =>
      ((p.1.toNat + p.2.toNat : ℕ) : ℤ) - ((((-p.1).toNat + (-p.2).toNat : ℕ) : ℤ))) :=
    isPolyTime_comp (isPolyTime_pair hPos hNeg) isPolyTime_intFromPair
  have heq : (fun p : ℤ × ℤ =>
      ((p.1.toNat + p.2.toNat : ℕ) : ℤ) - ((((-p.1).toNat + (-p.2).toNat : ℕ) : ℤ))) =
      (fun p : ℤ × ℤ => p.1 + p.2) := by
    funext ⟨a, b⟩; omega
  exact heq ▸ h1

theorem isPolyTime_subInt : IsPolyTime (fun p : ℤ × ℤ => p.1 - p.2) := by
  have h1 : IsPolyTime (fun p : ℤ × ℤ => p.1 + (-p.2)) :=
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_negInt))
      isPolyTime_addInt
  have heq : (fun p : ℤ × ℤ => p.1 + (-p.2)) = (fun p : ℤ × ℤ => p.1 - p.2) := by
    funext ⟨a, b⟩; ring
  exact heq ▸ h1

theorem isPolyTime_mulInt : IsPolyTime (fun p : ℤ × ℤ => p.1 * p.2) := by
  let aPos : ℤ × ℤ → ℕ := fun p => p.1.toNat
  let aNeg : ℤ × ℤ → ℕ := fun p => (-p.1).toNat
  let bPos : ℤ × ℤ → ℕ := fun p => p.2.toNat
  let bNeg : ℤ × ℤ → ℕ := fun p => (-p.2).toNat
  have haPos : IsPolyTime aPos := isPolyTime_comp isPolyTime_fst isPolyTime_intToNat
  have haNeg : IsPolyTime aNeg :=
    isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat
  have hbPos : IsPolyTime bPos := isPolyTime_comp isPolyTime_snd isPolyTime_intToNat
  have hbNeg : IsPolyTime bNeg :=
    isPolyTime_comp (f := Prod.snd) (g := fun z : ℤ => (-z).toNat) isPolyTime_snd isPolyTime_intNegToNat
  have hPP : IsPolyTime (fun p => aPos p * bPos p) := isPolyTime_comp (isPolyTime_pair haPos hbPos) isPolyTime_mulNat
  have hNN : IsPolyTime (fun p => aNeg p * bNeg p) := isPolyTime_comp (isPolyTime_pair haNeg hbNeg) isPolyTime_mulNat
  have hPN : IsPolyTime (fun p => aPos p * bNeg p) := isPolyTime_comp (isPolyTime_pair haPos hbNeg) isPolyTime_mulNat
  have hNP : IsPolyTime (fun p => aNeg p * bPos p) := isPolyTime_comp (isPolyTime_pair haNeg hbPos) isPolyTime_mulNat
  have hPos : IsPolyTime (fun p => aPos p * bPos p + aNeg p * bNeg p) :=
    isPolyTime_comp (isPolyTime_pair hPP hNN) isPolyTime_addNat
  have hNeg : IsPolyTime (fun p => aPos p * bNeg p + aNeg p * bPos p) :=
    isPolyTime_comp (isPolyTime_pair hPN hNP) isPolyTime_addNat
  have h1 : IsPolyTime (fun p : ℤ × ℤ =>
      ((aPos p * bPos p + aNeg p * bNeg p : ℕ) : ℤ) -
        ((aPos p * bNeg p + aNeg p * bPos p : ℕ) : ℤ)) :=
    isPolyTime_comp (isPolyTime_pair hPos hNeg) isPolyTime_intFromPair
  have heq : (fun p : ℤ × ℤ =>
      ((aPos p * bPos p + aNeg p * bNeg p : ℕ) : ℤ) -
        ((aPos p * bNeg p + aNeg p * bPos p : ℕ) : ℤ)) =
      (fun p : ℤ × ℤ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have ha : a = (a.toNat : ℤ) - ((-a).toNat : ℤ) := by omega
    have hb : b = (b.toNat : ℤ) - ((-b).toNat : ℤ) := by omega
    conv_rhs => rw [ha, hb]
    push_cast [aPos, aNeg, bPos, bNeg]
    ring
  exact heq ▸ h1

theorem isPolyTime_intNatAbs : IsPolyTime Int.natAbs := by
  have h1 : IsPolyTime (fun z : ℤ => z.toNat + (-z).toNat) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_intToNat isPolyTime_intNegToNat) isPolyTime_addNat
  have heq : (fun z : ℤ => z.toNat + (-z).toNat) = Int.natAbs := by
    funext z; omega
  exact heq ▸ h1

/- ### 5. `ℚ` arithmetic combinators -/

theorem isPolyTime_ratNum : IsPolyTime Rat.num :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_fst (enc := fun q : ℚ => (q.num, q.den))
    (fun _ => rfl) (fun _ => rfl)

theorem isPolyTime_ratDen : IsPolyTime Rat.den :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_snd (enc := fun q : ℚ => (q.num, q.den))
    (fun _ => rfl) (fun _ => rfl)

theorem isPolyTime_intCastRat : IsPolyTime (fun z : ℤ => (z : ℚ)) := by
  have h1 : IsPolyTime (fun z : ℤ => (z, (1 : ℕ))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const (1 : ℕ))
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro z
  change bitEncode (((z : ℚ).num, (z : ℚ).den)) = bitEncode (z, (1 : ℕ))
  simp

theorem isPolyTime_natToRat : IsPolyTime (fun n : ℕ => (n : ℚ)) :=
  isPolyTime_comp (f := fun n : ℕ => (n : ℤ)) (g := fun z : ℤ => (z : ℚ))
    isPolyTime_natToInt isPolyTime_intCastRat

theorem isPolyTime_negRat : IsPolyTime (fun q : ℚ => -q) := by
  have h1 : IsPolyTime (fun q : ℚ => (-q.num, q.den)) :=
    isPolyTime_pair (isPolyTime_comp isPolyTime_ratNum isPolyTime_negInt) isPolyTime_ratDen
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro q
  change bitEncode (((-q).num, (-q).den)) = bitEncode (-q.num, q.den)
  simp

private lemma rat_div_nat_num_den (z : ℤ) (d : ℕ) (hd : d ≠ 0) :
    let g := Nat.gcd z.natAbs d
    let qNum : ℤ := if (-z).toNat = 0 then ((z.toNat / g : ℕ) : ℤ) else -(((-z).toNat / g : ℕ) : ℤ)
    let qDen : ℕ := d / g
    ((z : ℚ) / (d : ℚ)).num = qNum ∧ ((z : ℚ) / (d : ℚ)).den = qDen := by
  intro g qNum qDen
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right z.natAbs hd_pos
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right z.natAbs d
  have hg_dvd_z : g ∣ z.natAbs := Nat.gcd_dvd_left z.natAbs d
  have hqDen_nz : qDen ≠ 0 := by
    have hle : g ≤ d := Nat.le_of_dvd hd_pos hg_dvd_d
    exact Nat.ne_of_gt (Nat.div_pos hle hg_pos)
  have hqNum_abs : qNum.natAbs = z.natAbs / g := by
    dsimp only [qNum]
    split_ifs with h0
    · rw [Int.natAbs_natCast]
      congr 1; omega
    · rw [Int.natAbs_neg, Int.natAbs_natCast]
      congr 1; omega
  have hcop : qNum.natAbs.Coprime qDen := by
    rw [hqNum_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  let q : ℚ := ⟨qNum, qDen, hqDen_nz, hcop⟩
  have hcross : qNum * (d : ℤ) = z * (qDen : ℤ) := by
    have h1 : (qDen : ℤ) * (g : ℤ) = (d : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel hg_dvd_d
    have h2 : qNum * (g : ℤ) = z := by
      dsimp only [qNum]
      split_ifs with h0
      · have hzdvd : g ∣ z.toNat := by
          have : z.natAbs = z.toNat := by omega
          rwa [← this]
        have hmul : (z.toNat / g : ℕ) * g = z.toNat := Nat.div_mul_cancel hzdvd
        have hmulz : ((z.toNat / g : ℕ) : ℤ) * (g : ℤ) = (z.toNat : ℤ) := by exact_mod_cast hmul
        omega
      · have hzdvd : g ∣ (-z).toNat := by
          have : z.natAbs = (-z).toNat := by omega
          rwa [← this]
        have hmul : ((-z).toNat / g : ℕ) * g = (-z).toNat := Nat.div_mul_cancel hzdvd
        have hmulz : (((-z).toNat / g : ℕ) : ℤ) * (g : ℤ) = ((-z).toNat : ℤ) := by exact_mod_cast hmul
        calc -((((-z).toNat / g : ℕ) : ℤ)) * (g : ℤ) = -(((((-z).toNat / g : ℕ) : ℤ)) * (g : ℤ)) := by ring
          _ = -((-z).toNat : ℤ) := by rw [hmulz]
          _ = z := by omega
    have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
    apply mul_right_cancel₀ hg_ne
    calc qNum * (d : ℤ) * (g : ℤ) = (qNum * (g : ℤ)) * (d : ℤ) := by ring
      _ = z * ((qDen : ℤ) * (g : ℤ)) := by rw [h2, h1]
      _ = z * (qDen : ℤ) * (g : ℤ) := by ring
  have hq_eq : (z : ℚ) / (d : ℚ) = q := by
    have hqd_eq : (q : ℚ) = (qNum : ℚ) / (qDen : ℚ) := (Rat.num_div_den q).symm
    rw [hqd_eq]
    have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hqDen_q : (qDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqDen_nz
    rw [div_eq_div_iff hd_q hqDen_q]
    have hcross_q : (z : ℚ) * (qDen : ℚ) = (qNum : ℚ) * (d : ℚ) := by
      exact_mod_cast hcross.symm
    exact hcross_q
  rw [hq_eq]
  exact ⟨rfl, rfl⟩

theorem isPolyTime_divIntRat : IsPolyTime (fun p : ℤ × ℕ => (p.1 : ℚ) / (p.2 : ℚ)) := by
  let gFn : ℤ × ℕ → ℕ := fun p => Nat.gcd p.1.natAbs p.2
  have hgFn : IsPolyTime gFn :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_intNatAbs) isPolyTime_snd)
      isPolyTime_gcdNat
  have hCondD0 : IsPolyTime (fun p : ℤ × ℕ => decide (p.2 = 0)) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_snd (isPolyTime_const 0)) isPolyTime_eqNat
  have hCondNeg : IsPolyTime (fun p : ℤ × ℕ => decide ((-p.1).toNat = 0)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
        (isPolyTime_const 0))
      isPolyTime_eqNat
  have hPosNum : IsPolyTime (fun p : ℤ × ℕ => ((p.1.toNat / gFn p : ℕ) : ℤ)) :=
    isPolyTime_comp (f := fun p : ℤ × ℕ => p.1.toNat / gFn p) (g := fun n : ℕ => (n : ℤ))
      (isPolyTime_comp
        (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat) hgFn)
        isPolyTime_divNat)
      isPolyTime_natToInt
  have hNegNum : IsPolyTime (fun p : ℤ × ℕ => -((((-p.1).toNat / gFn p : ℕ) : ℤ))) :=
    isPolyTime_comp
      (isPolyTime_comp (f := fun p : ℤ × ℕ => (-p.1).toNat / gFn p) (g := fun n : ℕ => (n : ℤ))
        (isPolyTime_comp
          (isPolyTime_pair
            (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
            hgFn)
          isPolyTime_divNat)
        isPolyTime_natToInt)
      isPolyTime_negInt
  have hNum : IsPolyTime (fun p : ℤ × ℕ =>
      if decide (p.2 = 0) then (0 : ℤ)
      else if decide ((-p.1).toNat = 0) then ((p.1.toNat / gFn p : ℕ) : ℤ)
      else -((((-p.1).toNat / gFn p : ℕ) : ℤ))) :=
    isPolyTime_ite hCondD0 (isPolyTime_const (0 : ℤ)) (isPolyTime_ite hCondNeg hPosNum hNegNum)
  have hDen : IsPolyTime (fun p : ℤ × ℕ => if decide (p.2 = 0) then (1 : ℕ) else p.2 / gFn p) :=
    isPolyTime_ite hCondD0 (isPolyTime_const (1 : ℕ))
      (isPolyTime_comp (isPolyTime_pair isPolyTime_snd hgFn) isPolyTime_divNat)
  refine isPolyTime_of_bitEncode_eq_cod (isPolyTime_pair hNum hDen) ?_
  intro ⟨z, d⟩
  change bitEncode (((z : ℚ) / (d : ℚ)).num, ((z : ℚ) / (d : ℚ)).den) = bitEncode _
  by_cases hd : d = 0
  · subst hd; simp
  · obtain ⟨hn, hd'⟩ := rat_div_nat_num_den z d hd
    simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte, hn, hd', gFn, decide_eq_true_eq]

theorem isPolyTime_subRat : IsPolyTime (fun p : ℚ × ℚ => p.1 - p.2) := by
  have hAnum : IsPolyTime (fun p : ℚ × ℚ => p.1.num * (p.2.den : ℤ)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.2.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen) isPolyTime_natToInt))
      isPolyTime_mulInt
  have hBnum : IsPolyTime (fun p : ℚ × ℚ => p.2.num * (p.1.den : ℤ)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.1.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen) isPolyTime_natToInt))
      isPolyTime_mulInt
  have hNum : IsPolyTime (fun p : ℚ × ℚ => p.1.num * (p.2.den : ℤ) - p.2.num * (p.1.den : ℤ)) :=
    isPolyTime_comp (isPolyTime_pair hAnum hBnum) isPolyTime_subInt
  have hDen : IsPolyTime (fun p : ℚ × ℚ => p.1.den * p.2.den) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen))
      isPolyTime_mulNat
  have h1 := isPolyTime_comp (isPolyTime_pair hNum hDen) isPolyTime_divIntRat
  have heq : (fun p : ℚ × ℚ =>
      ((p.1.num * (p.2.den : ℤ) - p.2.num * (p.1.den : ℤ) : ℤ) : ℚ) /
        ((p.1.den * p.2.den : ℕ) : ℚ)) =
      (fun p : ℚ × ℚ => p.1 - p.2) := by
    funext ⟨a, b⟩
    have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
    have hb : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
    have had : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hbd : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    conv_rhs => rw [ha, hb]
    push_cast
    field_simp
  exact heq ▸ h1

theorem isPolyTime_mulRat : IsPolyTime (fun p : ℚ × ℚ => p.1 * p.2) := by
  have hNum : IsPolyTime (fun p : ℚ × ℚ => p.1.num * p.2.num) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_ratNum)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum))
      isPolyTime_mulInt
  have hDen : IsPolyTime (fun p : ℚ × ℚ => p.1.den * p.2.den) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen))
      isPolyTime_mulNat
  have h1 := isPolyTime_comp (isPolyTime_pair hNum hDen) isPolyTime_divIntRat
  have heq : (fun p : ℚ × ℚ =>
      ((p.1.num * p.2.num : ℤ) : ℚ) / ((p.1.den * p.2.den : ℕ) : ℚ)) =
      (fun p : ℚ × ℚ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
    have hb : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
    conv_rhs => rw [ha, hb]
    push_cast
    ring
  exact heq ▸ h1

/- ### 6. List indexing and range combinators -/

private lemma foldl_indices_spec {α : Type*} (xs : List α) (k : ℕ) (acc : List ℕ) :
    xs.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (acc, k) =
      (acc ++ (List.range xs.length).map (k + ·), k + xs.length) := by
  induction xs generalizing k acc with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.foldl_cons, ih, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.append_assoc, List.singleton_append, Function.comp_def, Nat.add_zero]
    refine Prod.ext ?_ (by omega)
    have hmap : List.map (fun x => k + 1 + x) (List.range xs.length) =
        List.map ((fun x => k + x) ∘ Nat.succ) (List.range xs.length) :=
      List.map_congr_left fun i _ => by simp [Nat.add_assoc, Nat.add_comm 1 i]
    rw [hmap]
    rfl

private lemma bitEncode_range_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (List.range k)).length ≤ k * (2 * N + 1) := by
  induction k with
  | zero => simp [bitEncode_nil]
  | succ k ih =>
    rw [List.range_succ, bitEncode_append, List.length_append, bitEncode_singleton, length_delimit,
      Nat.succ_mul]
    have h1 := ih (by omega)
    have hlt : k < 2 ^ N := lt_trans hk (Nat.lt_two_pow_self (n := N))
    have hlen : (bitEncode k).length ≤ N := by
      rw [bitEncode_nat_eq]; exact encodeNat_length_le_of_lt_two_pow k N hlt
    nlinarith

theorem isPolyTime_listIndices {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => List.range xs.length) := by
  have hAcc : IsPolyTime (fun q : (Bool × (List ℕ × ℕ)) × α => q.1.2.1 ++ [q.1.2.2]) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
          isPolyTime_singleton))
      isPolyTime_append
  have hK : IsPolyTime (fun q : (Bool × (List ℕ × ℕ)) × α => q.1.2.2 + 1) :=
    isPolyTime_comp
      (f := fun q : (Bool × (List ℕ × ℕ)) × α => (q.1.2.2, (1 : ℕ)))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        (isPolyTime_const (1 : ℕ)))
      isPolyTime_addNat
  have hStep := isPolyTime_pair hAcc hK
  let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (([] : List ℕ), (0 : ℕ))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (([] : List ℕ), (0 : ℕ))) hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hfold_eq : done.foldl (fun b _ => (b.1 ++ [b.2], b.2 + 1)) (([] : List ℕ), (0 : ℕ)) =
        done.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (([] : List ℕ), (0 : ℕ)) := rfl
    rw [hfold_eq, foldl_indices_spec, List.nil_append, zero_add]
    have heq_map : (List.range done.length).map (0 + ·) = List.range done.length := by
      simp
    rw [heq_map]
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hrange := bitEncode_range_len done.length N hdone_len
    have hlen_k : (encodeNat done.length).length ≤ N := by
      have hlt : done.length < 2 ^ N := lt_of_le_of_lt hdone_len Nat.lt_two_pow_self
      exact encodeNat_length_le_of_lt_two_pow done.length N hlt
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq]
    have hmul : done.length * (2 * N + 1) ≤ N * (2 * N + 1) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hPrep : IsPolyTime (fun xs : List α => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_fst
  have heq : (fun xs : List α =>
      (xs.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1))
        (([] : List ℕ), (0 : ℕ))).1) =
      (fun xs : List α => List.range xs.length) := by
    funext xs; rw [foldl_indices_spec]; simp
  exact heq ▸ hComp

private lemma foldl_getD_spec {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    (xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)).2 =
      if k ≤ i ∧ i < k + xs.length then xs[i - k]?.getD cur else cur := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    by_cases hki : k = i
    · subst hki
      simp only [decide_true, ↓reduceIte]
      have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + xs.length) := by omega
      have hyes : k ≤ k ∧ k < k + (xs.length + 1) := by omega
      rw [if_neg hnot, if_pos hyes]
      simp
    · simp only [hki, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : k + 1 ≤ i ∧ i < k + 1 + xs.length
      · have hle' : k ≤ i ∧ i < k + (xs.length + 1) := by omega
        rw [if_pos hle, if_pos hle']
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        rw [hsub]
        rfl
      · have hnot' : ¬ (k ≤ i ∧ i < k + (xs.length + 1)) := by omega
        rw [if_neg hle, if_neg hnot']

private lemma foldl_getD_inv {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    let res := xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)
    res.1 = k + xs.length ∧ (res.2 = cur ∨ res.2 ∈ xs) := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (k + 1) (if decide (k = i) then x else cur)
    refine ⟨by omega, ?_⟩
    rcases h1.2 with heq | hmem
    · rw [heq]
      by_cases h : k = i
      · simp [h]
      · simp [h]
    · exact Or.inr (List.mem_cons_of_mem _ hmem)

theorem isPolyTime_listGetD {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
  have hCond : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => decide (q.1.2.1 = q.1.1)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst))
      isPolyTime_eqNat
  have hK : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => q.1.2.1 + 1) :=
    isPolyTime_comp
      (f := fun q : (ℕ × (ℕ × α)) × α => (q.1.2.1, (1 : ℕ)))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_const (1 : ℕ)))
      isPolyTime_addNat
  have hCur : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α =>
      if decide (q.1.2.1 = q.1.1) then q.2 else q.1.2.2) :=
    isPolyTime_ite hCond isPolyTime_snd
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
  have hStep := isPolyTime_pair hK hCur
  let D : ℕ := (bitEncode d).length
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C (D + 1)
  have hFold : IsPolyTime (fun p : ℕ × List α =>
      p.2.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.1) then x else st.2)) ((0 : ℕ), d)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), d)) hStep B ?_
    intro i done rem
    let N := (bitEncode (i, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => (b.1 + 1, if decide (b.1 = i) then g else b.2)) ((0 : ℕ), d) =
        done.foldl (fun (st : ℕ × α) (x : α) =>
          (st.1 + 1, if decide (st.1 = i) then x else st.2)) ((0 : ℕ), d) := rfl
    rw [hfold_eq]
    obtain ⟨hk, hmem⟩ := foldl_getD_inv i done 0 d
    rw [zero_add] at hk
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hk_len : (encodeNat done.length).length ≤ N :=
      encodeNat_length_le_of_lt_two_pow done.length N (lt_of_le_of_lt hdone_len Nat.lt_two_pow_self)
    have hcur_len : (bitEncode (done.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = i) then x else st.2)) (0, d)).2).length ≤ D + N := by
      rcases hmem with heq | hmem
      · rw [heq]; omega
      · have h1 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hmem)
        have h2 : (bitEncode (done ++ rem)).length ≤ N := by
          simp only [N, bitEncode_pair, List.length_append]; omega
        omega
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, hk]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPrep : IsPolyTime (fun p : List α × ℕ => (p.2, p.1)) :=
    isPolyTime_pair isPolyTime_snd isPolyTime_fst
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun p : List α × ℕ =>
      (p.1.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.2) then x else st.2)) ((0 : ℕ), d)).2) =
      (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
    funext ⟨xs, i⟩
    rw [foldl_getD_spec]
    by_cases hi : i < xs.length
    · simp [hi]
    · simp [hi]
  exact heq ▸ hComp
end PolyTimeRatLib

namespace KintaliPolyExt

open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
open PolyTimeLib PolyTimeRatLib

theorem isPolyTime_addRat : IsPolyTime (fun p : ℚ × ℚ => p.1 + p.2) := by
  have h1 : IsPolyTime (fun p : ℚ × ℚ => p.1 - (-p.2)) :=
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_negRat))
      isPolyTime_subRat
  have heq : (fun p : ℚ × ℚ => p.1 - (-p.2)) = (fun p : ℚ × ℚ => p.1 + p.2) := by
    funext ⟨a, b⟩; ring
  exact heq ▸ h1

theorem isPolyTime_leInt : IsPolyTime (fun p : ℤ × ℤ => decide (p.1 ≤ p.2)) := by
  have hL : IsPolyTime (fun p : ℤ × ℤ => p.1.toNat + (-p.2).toNat) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat)
        (isPolyTime_comp (f := Prod.snd) (g := fun z : ℤ => (-z).toNat) isPolyTime_snd isPolyTime_intNegToNat))
      isPolyTime_addNat
  have hR : IsPolyTime (fun p : ℤ × ℤ => p.2.toNat + (-p.1).toNat) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_snd isPolyTime_intToNat)
        (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat))
      isPolyTime_addNat
  have h1 : IsPolyTime (fun p : ℤ × ℤ => decide (p.1.toNat + (-p.2).toNat ≤ p.2.toNat + (-p.1).toNat)) :=
    isPolyTime_comp (isPolyTime_pair hL hR) isPolyTime_leNat
  have heq : (fun p : ℤ × ℤ => decide (p.1.toNat + (-p.2).toNat ≤ p.2.toNat + (-p.1).toNat)) =
      (fun p : ℤ × ℤ => decide (p.1 ≤ p.2)) := by
    funext ⟨a, b⟩
    by_cases h : a ≤ b
    · have h' : a.toNat + (-b).toNat ≤ b.toNat + (-a).toNat := by omega
      simp [h, h']
    · have h' : ¬ (a.toNat + (-b).toNat ≤ b.toNat + (-a).toNat) := by omega
      simp [h, h']
  exact heq ▸ h1

theorem isPolyTime_leRat : IsPolyTime (fun p : ℚ × ℚ => decide (p.1 ≤ p.2)) := by
  have hL : IsPolyTime (fun p : ℚ × ℚ => p.1.num * (p.2.den : ℤ)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.2.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen) isPolyTime_natToInt))
      isPolyTime_mulInt
  have hR : IsPolyTime (fun p : ℚ × ℚ => p.2.num * (p.1.den : ℤ)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.1.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen) isPolyTime_natToInt))
      isPolyTime_mulInt
  have h1 : IsPolyTime (fun p : ℚ × ℚ => decide (p.1.num * (p.2.den : ℤ) ≤ p.2.num * (p.1.den : ℤ))) :=
    isPolyTime_comp (isPolyTime_pair hL hR) isPolyTime_leInt
  have heq : (fun p : ℚ × ℚ => decide (p.1.num * (p.2.den : ℤ) ≤ p.2.num * (p.1.den : ℤ))) =
      (fun p : ℚ × ℚ => decide (p.1 ≤ p.2)) := by
    funext ⟨a, b⟩
    have hiff : a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ) ↔ a ≤ b := by
      have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
      have hb : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
      have hda : (0 : ℚ) < (a.den : ℚ) := Nat.cast_pos.mpr a.den_pos
      have hdb : (0 : ℚ) < (b.den : ℚ) := Nat.cast_pos.mpr b.den_pos
      conv_rhs => rw [ha, hb]
      rw [div_le_div_iff₀ hda hdb]
      exact_mod_cast Iff.rfl
    by_cases h : a ≤ b
    · simp [h, hiff.mpr h]
    · have h' : ¬ (a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ)) := fun hc => h (hiff.mp hc)
      simp [h, h']
  exact heq ▸ h1

theorem isPolyTime_eqRat : IsPolyTime (fun p : ℚ × ℚ => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : ℚ × ℚ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) :=
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_leRat
        (isPolyTime_comp (isPolyTime_pair isPolyTime_snd isPolyTime_fst) isPolyTime_leRat))
      isPolyTime_and
  have heq : (fun p : ℚ × ℚ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) =
      (fun p : ℚ × ℚ => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩
    by_cases h : a = b
    · subst h; simp
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · simp [le_of_lt hlt, not_le_of_gt hlt, h]
      · simp [le_of_lt hgt, not_le_of_gt hgt, h]
  exact heq ▸ h1
end KintaliPolyExt

namespace KintaliPatternDefs
open Arxiv.«2610.08796» BigOperators BitstringEncoding

/-- Attacker utility of type `θ` at target `t` under coverage list `x`. -/
def atkUtil (g : GameInput) (x : List ℚ) (θ t : ℕ) : ℚ :=
  let c := x[t]?.getD 0
  let p := ((g.2.2[θ]?.getD ((0 : ℚ), [])).2)[t]?.getD ((0 : ℚ), (0 : ℚ))
  ((1 : ℚ) - c) * p.1 + c * p.2

/-- Index `j_θ ∈ {0, ..., m - 1}` maximizing `atkUtil g x θ t`. -/
def bestTarget (g : GameInput) (x : List ℚ) (θ : ℕ) : ℕ :=
  (List.range g.2.1.length).foldl
    (fun best t => if decide (atkUtil g x θ t ≤ atkUtil g x θ best) then best else t) 0

lemma attackerPayoff_eq (g : GameInput) (θ : Fin g.numTypes) (t : Fin g.numTargets) :
    g.attackerPayoff θ t =
      ((g.2.2[θ.val]?.getD ((0 : ℚ), [])).2)[t.val]?.getD ((0 : ℚ), (0 : ℚ)) := by
  simp only [GameInput.attackerPayoff, GameInput.attackerPayoffs, List.getElem?_eq_getElem θ.isLt,
    Option.getD_some]; rfl

lemma defenderPayoff_eq (g : GameInput) (t : Fin g.numTargets) :
    g.defenderPayoff t = g.2.1[t.val]?.getD ((0 : ℚ), (0 : ℚ)) := by
  simp only [GameInput.defenderPayoff, List.getElem?_eq_getElem t.isLt, Option.getD_some]; rfl

lemma prior_eq (g : GameInput) (θ : Fin g.numTypes) :
    g.prior θ = (g.2.2[θ.val]?.getD ((0 : ℚ), [])).1 := by
  simp only [GameInput.prior, List.getElem?_eq_getElem θ.isLt, Option.getD_some]; rfl

lemma atkUtil_eq (g : GameInput) (x : List ℚ) (θ : Fin g.numTypes) (t : Fin g.numTargets) :
    atkUtil g x θ.val t.val =
      (1 - x[t.val]?.getD 0) * (g.attackerPayoff θ t).1 +
        x[t.val]?.getD 0 * (g.attackerPayoff θ t).2 := by
  simp only [atkUtil, attackerPayoff_eq]

private lemma bestTarget_fold_spec (f : ℕ → ℚ) :
    ∀ k : ℕ, 0 < k →
      let b := (List.range k).foldl (fun best t => if decide (f t ≤ f best) then best else t) 0
      b < k ∧ ∀ t < k, f t ≤ f b
  | 0, hk => absurd hk (lt_irrefl 0)
  | 1, _ => by
    simp only [List.range_one, List.foldl_cons, List.foldl_nil, le_refl, decide_true, ↓reduceIte]
    exact ⟨Nat.zero_lt_one, fun t ht => by
      have ht0 : t = 0 := by omega
      subst ht0; exact le_rfl⟩
  | k + 2, _ => by
    obtain ⟨hb_lt, hb_max⟩ := bestTarget_fold_spec f (k + 1) (Nat.succ_pos k)
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set b := (List.range (k + 1)).foldl (fun best t => if decide (f t ≤ f best) then best else t) 0
    by_cases h : f (k + 1) ≤ f b
    · simp only [h, decide_true, ↓reduceIte]
      refine ⟨by omega, fun t ht => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
      · exact hb_max t hlt
      · exact h
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hgt : f b < f (k + 1) := lt_of_not_ge h
      refine ⟨Nat.lt_succ_self (k + 1), fun t ht => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
      · exact le_trans (hb_max t hlt) (le_of_lt hgt)
      · exact le_rfl

lemma bestTarget_spec (g : GameInput) (hg : g.Valid) (x : List ℚ) (θ : ℕ) :
    bestTarget g x θ < g.numTargets ∧
      ∀ t < g.numTargets, atkUtil g x θ t ≤ atkUtil g x θ (bestTarget g x θ) :=
  bestTarget_fold_spec (atkUtil g x θ) g.numTargets hg.1

end KintaliPatternDefs

namespace KintaliPolyTime

open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
open Arxiv.«2610.08796»
open PolyTimeLib PolyTimeRatLib KintaliPolyExt KintaliPatternDefs

private abbrev Inp := GameInput × List ℚ
private abbrev Row := List ℚ × ℚ

private lemma pt_fst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x).1) :=
  isPolyTime_comp (β := β × γ) hf isPolyTime_fst

private lemma pt_snd {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x).2) :=
  isPolyTime_comp (β := β × γ) hf isPolyTime_snd

private lemma pt_getD {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (d : β)
    {f : α → List β} {i : α → ℕ} (hf : IsPolyTime f) (hi : IsPolyTime i) :
    IsPolyTime (fun x => (f x)[i x]?.getD d) :=
  isPolyTime_comp (β := List β × ℕ) (isPolyTime_pair hf hi) (isPolyTime_listGetD d)

private lemma pt_eqNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => decide (a x = b x)) :=
  isPolyTime_comp (β := ℕ × ℕ) (isPolyTime_pair ha hb) isPolyTime_eqNat

private lemma pt_addNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x + b x) :=
  isPolyTime_comp (β := ℕ × ℕ) (isPolyTime_pair ha hb) isPolyTime_addNat

private lemma pt_mulNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x * b x) :=
  isPolyTime_comp (β := ℕ × ℕ) (isPolyTime_pair ha hb) isPolyTime_mulNat

private lemma pt_addRat {α : Type} [BitstringEncoding α] {a b : α → ℚ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x + b x) :=
  isPolyTime_comp (β := ℚ × ℚ) (isPolyTime_pair ha hb) isPolyTime_addRat

private lemma pt_subRat {α : Type} [BitstringEncoding α] {a b : α → ℚ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x - b x) :=
  isPolyTime_comp (β := ℚ × ℚ) (isPolyTime_pair ha hb) isPolyTime_subRat

private lemma pt_mulRat {α : Type} [BitstringEncoding α] {a b : α → ℚ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x * b x) :=
  isPolyTime_comp (β := ℚ × ℚ) (isPolyTime_pair ha hb) isPolyTime_mulRat

private lemma pt_negRat {α : Type} [BitstringEncoding α] {a : α → ℚ}
    (ha : IsPolyTime a) : IsPolyTime (fun x => -(a x)) :=
  isPolyTime_comp (β := ℚ) ha isPolyTime_negRat

private lemma pt_leRat {α : Type} [BitstringEncoding α] {a b : α → ℚ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => decide (a x ≤ b x)) :=
  isPolyTime_comp (β := ℚ × ℚ) (isPolyTime_pair ha hb) isPolyTime_leRat

private lemma pt_eqRat {α : Type} [BitstringEncoding α] {a b : α → ℚ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => decide (a x = b x)) :=
  isPolyTime_comp (β := ℚ × ℚ) (isPolyTime_pair ha hb) isPolyTime_eqRat

private lemma pt_not {α : Type} [BitstringEncoding α] {a : α → Bool}
    (ha : IsPolyTime a) : IsPolyTime (fun x => !(a x)) :=
  isPolyTime_comp (β := Bool) ha isPolyTime_not

private lemma pt_and {α : Type} [BitstringEncoding α] {a b : α → Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x && b x) :=
  isPolyTime_comp (β := Bool × Bool) (isPolyTime_pair ha hb) isPolyTime_and

private lemma pt_append {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a b : α → List β} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => a x ++ b x) :=
  isPolyTime_comp (β := List β × List β) (isPolyTime_pair ha hb) isPolyTime_append

private lemma pt_singleton {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : α → β} (ha : IsPolyTime a) : IsPolyTime (fun x => [a x]) :=
  isPolyTime_comp (β := β) ha isPolyTime_singleton

private lemma isPolyTime_idcsM : IsPolyTime (fun p : Inp => List.range p.1.2.1.length) :=
  isPolyTime_comp (β := List PayoffPair)
    (pt_fst (pt_snd (isPolyTime_fst (α := GameInput) (β := List ℚ)))) isPolyTime_listIndices

private lemma isPolyTime_atkUtil :
    IsPolyTime (fun p : (Inp × ℕ) × ℕ => atkUtil p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hP : IsPolyTime (fun p : (Inp × ℕ) × ℕ => p) := isPolyTime_id
  have hG := pt_fst (pt_fst (pt_fst hP))
  have hX := pt_snd (pt_fst (pt_fst hP))
  have hTh := pt_snd (pt_fst hP)
  have hT := pt_snd hP
  have hC := pt_getD (0 : ℚ) hX hT
  have hPayRow := pt_snd (pt_getD ((0 : ℚ), ([] : List PayoffPair)) (pt_snd (pt_snd hG)) hTh)
  have hPair := pt_getD ((0 : ℚ), (0 : ℚ)) hPayRow hT
  exact pt_addRat
    (pt_mulRat (pt_subRat (isPolyTime_const (1 : ℚ)) hC) (pt_fst hPair))
    (pt_mulRat hC (pt_snd hPair))

private lemma pt_atkUtil {α : Type} [BitstringEncoding α]
    {inp : α → Inp} {θ t : α → ℕ}
    (hi : IsPolyTime inp) (hθ : IsPolyTime θ) (ht : IsPolyTime t) :
    IsPolyTime (fun x => atkUtil (inp x).1 (inp x).2 (θ x) (t x)) :=
  isPolyTime_comp (β := (Inp × ℕ) × ℕ) (isPolyTime_pair (isPolyTime_pair hi hθ) ht) isPolyTime_atkUtil

private lemma foldl_bestTarget_mem (f : ℕ → ℚ) (xs : List ℕ) (init : ℕ) :
    let res := xs.foldl (fun best t => if decide (f t ≤ f best) then best else t) init
    res = init ∨ res ∈ xs := by
  induction xs generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases ih (if decide (f a ≤ f init) then init else a) with h | h
    · rw [h]; by_cases hc : f a ≤ f init <;> simp [hc]
    · exact Or.inr (List.mem_cons_of_mem a h)

private lemma isPolyTime_bestTarget :
    IsPolyTime (fun p : Inp × ℕ => bestTarget p.1.1 p.1.2 p.2) := by
  have hQ : IsPolyTime (fun q : ((Inp × ℕ) × ℕ) × ℕ => q) := isPolyTime_id
  have hCtx := pt_fst (pt_fst hQ)
  have hBest := pt_snd (pt_fst hQ)
  have hT := pt_snd hQ
  have hUt := pt_atkUtil (pt_fst hCtx) (pt_snd hCtx) hT
  have hUb := pt_atkUtil (pt_fst hCtx) (pt_snd hCtx) hBest
  have hStep : IsPolyTime (fun q : ((Inp × ℕ) × ℕ) × ℕ =>
      if decide (atkUtil q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 ≤
        atkUtil q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2) then q.1.2 else q.2) :=
    isPolyTime_ite (pt_leRat hUt hUb) hBest hT
  have hFold : IsPolyTime (fun r : (Inp × ℕ) × List ℕ =>
      r.2.foldl (fun best t =>
        if decide (atkUtil r.1.1.1 r.1.1.2 r.1.2 t ≤ atkUtil r.1.1.1 r.1.1.2 r.1.2 best)
        then best else t) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (0 : ℕ)) hStep Polynomial.X ?_
    intro ctx done rem
    let N := (bitEncode (ctx, done ++ rem)).length
    have hmem := foldl_bestTarget_mem (atkUtil ctx.1.1 ctx.1.2 ctx.2) done 0
    simp only [Polynomial.eval_X]
    rcases hmem with h0 | hm
    · rw [h0]; change (Computability.encodeNat 0).length ≤ N; simp [Computability.encodeNat, Computability.encodeNum]
    · have h1 : (bitEncode (done.foldl (fun best t =>
          if decide (atkUtil ctx.1.1 ctx.1.2 ctx.2 t ≤ atkUtil ctx.1.1 ctx.1.2 ctx.2 best)
          then best else t) 0)).length ≤ (bitEncode (done ++ rem)).length :=
        elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hm)
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
  have hPrep : IsPolyTime (fun p : Inp × ℕ => (p, List.range p.1.1.2.1.length)) :=
    isPolyTime_pair isPolyTime_id
      (isPolyTime_comp (β := Inp) (isPolyTime_fst (α := Inp) (β := ℕ)) isPolyTime_idcsM)
  exact isPolyTime_comp hPrep hFold

end KintaliPolyTime


/- Private adapter exposing two already proved cost lemmas to the local development. -/
namespace KintaliPolyTime
open ComplexityTheory Arxiv.«2610.08796» KintaliPatternDefs
theorem publicBestCost : IsPolyTime (fun p : (GameInput × List ℚ) × ℕ =>
    bestTarget p.1.1 p.1.2 p.2) := isPolyTime_bestTarget
theorem publicUtilityCost : IsPolyTime (fun p : ((GameInput × List ℚ) × ℕ) × ℕ =>
    atkUtil p.1.1.1 p.1.1.2 p.1.2 p.2) := isPolyTime_atkUtil
end KintaliPolyTime


/- A general reduction of fixed-coverage attack recovery to interval transportation.
The machine predicate is the board's canonical binary finite-machine predicate. -/

namespace FixedCoverage

open Arxiv.«2610.08796» ComplexityTheory KintaliPatternDefs

abbrev Input := (GameInput × ℚ) × List ℚ
abbrev Rows := List (List ℚ)
-- One supply per row, one interval per column, and a row-by-column eligibility matrix.
abbrev Transport := List ℚ × List (ℚ × ℚ) × List (List Bool)

def atRow (q : Rows) (i j : ℕ) := ((q[i]?.getD [])[j]?.getD 0 : ℚ)

def tab {α : Type} (n : ℕ) (f : ℕ → α) := (List.range n).map f

@[simp] lemma tab_len {α : Type} (n : ℕ) (f : ℕ → α) : (tab n f).length = n := by
  simp [tab]

lemma tab_get {α : Type} (n : ℕ) (f : ℕ → α) (i : Fin n) (d : α) :
    ((tab n f)[i.val]?).getD d = f i.val := by simp [tab, i.isLt]

def priorAt (g : GameInput) (i : ℕ) := (g.2.2[i]?.getD (0, [])).1

def delta (g : GameInput) (j : ℕ) :=
  let pair := g.2.1[j]?.getD (0, 0)
  pair.2 - pair.1

def eligible (g : GameInput) (x : List ℚ) (i j : ℕ) :=
  decide (atkUtil g x i (bestTarget g x i) ≤ atkUtil g x i j)

-- For a nonpositive gain the pressure tests are constant. Retain impossible tests
-- as impossible intervals. For positive gains retain the exact mass threshold.
def interval (lam c d : ℚ) : ℚ × ℚ :=
  let lo := if c ≤ 0 then 0 else if d ≤ 0 then (if lam ≤ 0 then 0 else 2)
            else max 0 (lam / d)
  let hi := if 1 ≤ c then 1 else if d ≤ 0 then (if 0 ≤ lam then 1 else -1)
            else min 1 (lam / d)
  (lo, hi)

theorem interval_exact (lam c d v : ℚ) (hd : 0 ≤ d) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    ((interval lam c d).1 ≤ v ∧ v ≤ (interval lam c d).2) ↔
    ((0 < c → lam ≤ v*d) ∧ (c < 1 → v*d ≤ lam)) := by
  rcases hd.eq_or_lt with h | h
  · subst d
    simp only [interval, le_rfl, ↓reduceIte, mul_zero]
    split_ifs <;> constructor <;> intro H <;> constructor <;> intros <;> grind
  · simp only [interval, not_le.mpr h, ↓reduceIte]
    split_ifs <;> simp_all [div_le_iff₀ h, le_div_iff₀ h]

def build (z : Input) : Transport :=
  let g := z.1.1
  let x := z.2
  (tab g.numTypes (priorAt g),
   tab g.numTargets (fun j => interval z.1.2 (x[j]?.getD 0) (delta g j)),
   tab g.numTypes (fun i => tab g.numTargets (eligible g x i)))

def recover (z : Input) (q : Rows) : Rows :=
  let g := z.1.1
  tab g.numTypes fun i => tab g.numTargets fun j =>
    if priorAt g i = 0 then (if bestTarget g z.2 i = j then 1 else 0)
    else atRow q i j / priorAt g i

def TransportOKAt (n m : ℕ) (b : Transport) (q : Rows) : Prop :=
  q.length = n ∧
  (∀ i : Fin n, (q[i.val]?.getD []).length = m ∧
    (∑ j : Fin m, atRow q i j) = b.1[i.val]?.getD 0 ∧
    ∀ j : Fin m, 0 ≤ atRow q i j ∧
      (0 < atRow q i j → (b.2.2[i.val]?.getD [])[j.val]?.getD false = true)) ∧
  ∀ j : Fin m, let v := ∑ i : Fin n, atRow q i j
    let bound := b.2.1[j.val]?.getD (0,0)
    bound.1 ≤ v ∧ v ≤ bound.2

def TransportOK (b : Transport) (q : Rows) : Prop :=
  TransportOKAt b.1.length b.2.1.length b q

-- The board's recovery predicate factored into coverage, row, support and pressure tests.
def ProfileOK (g : GameInput) (lam : ℚ) (x : List ℚ) (p : Rows) : Prop :=
  let c (j : Fin g.numTargets) := x[j.val]?.getD 0
  let u (i : Fin g.numTypes) (j : Fin g.numTargets) :=
    (1 - c j) * (g.attackerPayoff i j).1 + c j * (g.attackerPayoff i j).2
  let gain (j : Fin g.numTargets) :=
    (∑ i : Fin g.numTypes, g.prior i * atRow p i j) *
      ((g.defenderPayoff j).2 - (g.defenderPayoff j).1)
  x.length = g.numTargets ∧ p.length = g.numTypes ∧ (∑ j, c j) = g.1 ∧
    (∀ j, 0 ≤ c j ∧ c j ≤ 1) ∧
    (∀ i : Fin g.numTypes, (p[i.val]?.getD []).length = g.numTargets ∧
      (∑ j : Fin g.numTargets, atRow p i j) = 1 ∧ ∀ j : Fin g.numTargets, 0 ≤ atRow p i j) ∧
    (∀ (i : Fin g.numTypes) (t s : Fin g.numTargets), 0 < atRow p i t → u i s ≤ u i t) ∧
    (∀ j, 0 < c j → lam ≤ gain j) ∧ (∀ j, c j < 1 → gain j ≤ lam)

lemma prior_eq (g : GameInput) (i : Fin g.numTypes) : priorAt g i = g.prior i := by
  simp only [priorAt, GameInput.prior, List.getElem?_eq_getElem i.isLt, Option.getD_some]; rfl

lemma delta_eq (g : GameInput) (j : Fin g.numTargets) :
    delta g j = (g.defenderPayoff j).2 - (g.defenderPayoff j).1 := by
  simp only [delta, GameInput.defenderPayoff, List.getElem?_eq_getElem j.isLt, Option.getD_some]; rfl

lemma col_mem {n m : ℕ} (q : Fin n → Fin m → ℚ) (w : Fin n → ℚ)
    (nonneg : ∀ i j, 0 ≤ q i j) (rows : ∀ i, ∑ j, q i j = w i)
    (total : ∑ i, w i = 1) (j : Fin m) :
    0 ≤ ∑ i, q i j ∧ (∑ i, q i j) ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun i _ => nonneg i j), ?_⟩
  rw [← total]
  apply Finset.sum_le_sum
  intro i _
  rw [← rows]
  exact Finset.single_le_sum (fun k _ => nonneg i k) (Finset.mem_univ j)

def joint (g : GameInput) (p : Rows) : Rows :=
  tab g.numTypes fun i => tab g.numTargets fun j => priorAt g i * atRow p i j

lemma joint_get (g : GameInput) (p : Rows) (i : Fin g.numTypes) (j : Fin g.numTargets) :
    atRow (joint g p) i j = g.prior i * atRow p i j := by
  simp only [atRow, joint, tab_get, prior_eq]

theorem encode_feasible (g : GameInput) (lam : ℚ) (x : List ℚ) (p : Rows)
    (hg : g.Valid) (h : ProfileOK g lam x p) :
    TransportOK (build ((g,lam),x)) (joint g p) := by
  obtain ⟨_, _, _, _, hr, hs, hl, hu⟩ := h
  have ⟨_, _, htotal, hgain, htypes⟩ := hg

  have hnn (i : Fin g.numTypes) (j : Fin g.numTargets) :
      0 ≤ atRow (joint g p) i j := by
    rw [joint_get]; exact mul_nonneg (htypes i).1 ((hr i).2.2 j)
  have hrow (i : Fin g.numTypes) : (∑ j : Fin g.numTargets, atRow (joint g p) i j) = g.prior i := by
    simp only [joint_get, ← Finset.mul_sum, (hr i).2.1, mul_one]
  simp only [TransportOK, build, tab_len]
  simp only [TransportOKAt, tab_get]
  refine ⟨by simp [joint], fun i => ⟨by simp only [joint, tab_get, tab_len],
    (hrow i).trans (prior_eq g i).symm, fun j => ⟨hnn i j, ?_⟩⟩, ?_⟩
  · intro hpos
    rw [joint_get] at hpos
    have hp := pos_of_mul_pos_right hpos (htypes i).1
    let k : Fin g.numTargets := ⟨bestTarget g x i, (bestTarget_spec g hg x i).1⟩
    simpa [eligible, ← atkUtil_eq g x i k, ← atkUtil_eq g x i j] using hs i j k hp
  · intro j
    have hv := col_mem _ _ hnn hrow htotal j
    apply (interval_exact _ _ _ _ (by rw [delta_eq]; exact sub_nonneg.mpr (hgain j)) hv.1 hv.2).2
    simpa only [joint_get, delta_eq] using And.intro (hl j) (hu j)

lemma recover_get (g : GameInput) (lam : ℚ) (x : List ℚ) (q : Rows)
    (i : Fin g.numTypes) (j : Fin g.numTargets) :
    atRow (recover ((g,lam),x) q) i j =
      if g.prior i = 0 then (if bestTarget g x i = j.val then 1 else 0)
      else atRow q i j / g.prior i := by
  simp only [atRow, recover, tab_get, prior_eq]

theorem decode_feasible (g : GameInput) (lam : ℚ) (x : List ℚ) (q : Rows)
    (hg : g.Valid) (hx : x.length = g.numTargets)
    (budget : (∑ j : Fin g.numTargets, x[j.val]?.getD 0) = (g.1 : ℚ))
    (box : ∀ j : Fin g.numTargets, 0 ≤ x[j.val]?.getD 0 ∧ x[j.val]?.getD 0 ≤ 1)
    (flow : TransportOK (build ((g,lam),x)) q) :
    ProfileOK g lam x (recover ((g,lam),x) q) := by
  simp only [TransportOK, build, tab_len] at flow
  simp only [TransportOKAt, tab_get, prior_eq] at flow
  obtain ⟨_, rows, cols⟩ := flow
  have w (i : Fin g.numTypes) := (hg.2.2.2.2 i).1
  have hn (i : Fin g.numTypes) (j : Fin g.numTargets) := ((rows i).2.2 j).1
  have mass (i : Fin g.numTypes) (j : Fin g.numTargets) :
      g.prior i * atRow (recover ((g,lam),x) q) i j = atRow q i j := by
    rw [recover_get]
    split_ifs with h h'
    · have hj := Finset.single_le_sum (fun k _ => hn i k) (Finset.mem_univ j)
      rw [(rows i).2.1, h] at hj
      linarith [hn i j]
    · have hj := Finset.single_le_sum (fun k _ => hn i k) (Finset.mem_univ j)
      rw [(rows i).2.1, h] at hj
      linarith [hn i j]
    · field_simp
  have thresholds (j : Fin g.numTargets) :
      (0 < x[j.val]?.getD 0 → lam ≤ (∑ i : Fin g.numTypes, atRow q i j) * delta g j) ∧
      (x[j.val]?.getD 0 < 1 → (∑ i : Fin g.numTypes, atRow q i j) * delta g j ≤ lam) := by
    have hv := col_mem _ _ hn (fun i => (rows i).2.1) hg.2.2.1 j
    have hd : 0 ≤ delta g j := by rw [delta_eq]; exact sub_nonneg.mpr (hg.2.2.2.1 j)
    exact (interval_exact _ _ _ _ hd hv.1 hv.2).1 (cols j)
  refine ⟨hx, by simp [recover], budget, box, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨by simp only [recover, tab_get, tab_len], ?_, ?_⟩
    · by_cases h : g.prior i = 0
      · let k : Fin g.numTargets := ⟨_, (bestTarget_spec g hg x i).1⟩
        have heq (j : Fin g.numTargets) : bestTarget g x i = j.val ↔ k = j := by change k.val = j.val ↔ k = j; exact Fin.ext_iff.symm
        simp [recover_get, h, heq]
      · simp only [recover_get, if_neg h, ← Finset.sum_div, (rows i).2.1, div_self h]
    · intro j
      rw [recover_get]
      split_ifs <;> first | exact div_nonneg (hn i j) (w i) | norm_num
  · intro i j s hpos
    dsimp only
    rw [← atkUtil_eq g x i s, ← atkUtil_eq g x i j]
    have hmax := (bestTarget_spec g hg x i).2 s s.isLt
    by_cases h : g.prior i = 0
    · rw [recover_get, if_pos h] at hpos
      split_ifs at hpos with heq
      · simpa only [heq] using hmax
      · exact (lt_irrefl _ hpos).elim
    · have hq : 0 < atRow q i j := (mass i j) ▸ mul_pos (lt_of_le_of_ne (w i) (Ne.symm h)) hpos
      have hgood := ((rows i).2.2 j).2 hq
      exact hmax.trans (of_decide_eq_true hgood)
  · intro j h
    simpa only [mass, delta_eq] using (thresholds j).1 h
  · intro j h
    simpa only [mass, delta_eq] using (thresholds j).2 h

/-- A standard search problem with row supplies, column intervals and allowed edges.
Even malformed instances may be supplied to the total function. -/
def TransportSearch : Prop :=
  ∃ f : Transport → Rows, IsPolyTime f ∧
    ∀ b, (∃ q, TransportOK b q) → TransportOK b (f b)


section Machine
open PolyTimeLib PolyTimeRatLib KintaliPolyExt

-- All costs in this section unfold to Mathlib's canonical binary TM2 machine predicate.
private theorem first {A B C : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] {f : A → B × C} (h : IsPolyTime f) :
    IsPolyTime (fun a => (f a).1) := isPolyTime_comp h isPolyTime_fst

private theorem second {A B C : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] {f : A → B × C} (h : IsPolyTime f) :
    IsPolyTime (fun a => (f a).2) := isPolyTime_comp h isPolyTime_snd

private theorem lookup {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    (d : B) {f : A → List B} {j : A → ℕ} (h : IsPolyTime f) (k : IsPolyTime j) :
    IsPolyTime (fun a => (f a)[j a]?.getD d) :=
  isPolyTime_comp (isPolyTime_pair h k) (isPolyTime_listGetD d)

private theorem leTest {A : Type} [BitstringEncoding A] {a b : A → ℚ}
    (h : IsPolyTime a) (k : IsPolyTime b) : IsPolyTime (fun z => decide (a z ≤ b z)) :=
  isPolyTime_comp (isPolyTime_pair h k) isPolyTime_leRat

private theorem branchLe {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {a b : A → ℚ} {t e : A → B} (h : IsPolyTime a) (k : IsPolyTime b)
    (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun z => if a z ≤ b z then t z else e z) := by
  simpa only [decide_eq_true_eq] using isPolyTime_ite (leTest h k) ht he

private theorem inverseCost : IsPolyTime (fun q : ℚ => q⁻¹) := by
  let f (q : ℚ) := ((q.den : ℤ) : ℚ) / (q.num.toNat : ℚ)
  have hf : IsPolyTime f := isPolyTime_comp
    (isPolyTime_pair (isPolyTime_comp isPolyTime_ratDen isPolyTime_natToInt)
      (isPolyTime_comp isPolyTime_ratNum isPolyTime_intToNat)) isPolyTime_divIntRat
  have hf_eq (q : ℚ) (h : 0 ≤ q) : f q = q⁻¹ := by
    have hn : 0 ≤ q.num := Rat.num_nonneg.mpr h
    have hh : (q.num.toNat : ℚ) = (q.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn
    calc
      f q = (q.den : ℚ) / (q.num : ℚ) := by simp [f, hh]
      _ = ((q.num : ℚ) / q.den)⁻¹ := (inv_div _ _).symm
      _ = q⁻¹ := by rw [Rat.num_div_den]
  have heq : (fun q : ℚ => if 0 ≤ q then f q else - f (-q)) = (fun q : ℚ => q⁻¹) := by
    funext q
    split_ifs with h
    · exact hf_eq _ h
    · rw [hf_eq _ (by linarith), inv_neg, neg_neg]
  rw [← heq]
  exact branchLe (isPolyTime_const 0) isPolyTime_id hf
    (isPolyTime_comp (isPolyTime_comp isPolyTime_negRat hf) isPolyTime_negRat)

private theorem quotient {A : Type} [BitstringEncoding A] {a b : A → ℚ}
    (h : IsPolyTime a) (k : IsPolyTime b) : IsPolyTime (fun z => a z / b z) := by
  simpa only [div_eq_mul_inv] using isPolyTime_comp (isPolyTime_pair h
    (isPolyTime_comp k inverseCost)) isPolyTime_mulRat

private theorem boundsCost {A : Type} [BitstringEncoding A] {l c d : A → ℚ}
    (hl : IsPolyTime l) (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime (fun z => interval (l z) (c z) (d z)) := by
  have h0 : IsPolyTime (fun _ : A => (0 : ℚ)) := isPolyTime_const 0
  have h1 : IsPolyTime (fun _ : A => (1 : ℚ)) := isPolyTime_const 1
  have hcut := quotient hl hd
  have hmax : IsPolyTime (fun z => max 0 (l z / d z)) := by
    simpa only [max_def] using branchLe h0 hcut hcut h0
  have hmin : IsPolyTime (fun z => min 1 (l z / d z)) := by
    simpa only [min_def] using branchLe h1 hcut h1 hcut
  exact isPolyTime_pair
    (branchLe hc h0 h0 (branchLe hd h0 (branchLe hl h0 h0 (isPolyTime_const 2)) hmax))
    (branchLe h1 hc h1 (branchLe hd h0 (branchLe h0 hl h1 (isPolyTime_const (-1))) hmin))

private theorem priorCost {A : Type} [BitstringEncoding A] {g : A → GameInput} {i : A → ℕ}
    (hg : IsPolyTime g) (hi : IsPolyTime i) : IsPolyTime (fun a => priorAt (g a) (i a)) :=
  first (lookup ((0 : ℚ), ([] : List PayoffPair)) (second (second hg)) hi)

private theorem bestCost {A : Type} [BitstringEncoding A] {g : A → GameInput} {x : A → List ℚ}
    {i : A → ℕ} (hg : IsPolyTime g) (hx : IsPolyTime x) (hi : IsPolyTime i) :
    IsPolyTime (fun a => bestTarget (g a) (x a) (i a)) :=
  isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hg hx) hi) KintaliPolyTime.publicBestCost

private theorem utilityCost {A : Type} [BitstringEncoding A] {g : A → GameInput} {x : A → List ℚ}
    {i j : A → ℕ} (hg : IsPolyTime g) (hx : IsPolyTime x) (hi : IsPolyTime i)
    (hj : IsPolyTime j) : IsPolyTime (fun a => atkUtil (g a) (x a) (i a) (j a)) :=
  isPolyTime_comp (isPolyTime_pair (isPolyTime_pair (isPolyTime_pair hg hx) hi) hj)
    KintaliPolyTime.publicUtilityCost

private theorem targetsCost {A : Type} [BitstringEncoding A] {g : A → GameInput}
    (h : IsPolyTime g) : IsPolyTime (fun a => List.range (g a).numTargets) :=
  isPolyTime_comp (β := List PayoffPair) (first (second h)) isPolyTime_listIndices

private theorem typesCost {A : Type} [BitstringEncoding A] {g : A → GameInput}
    (h : IsPolyTime g) : IsPolyTime (fun a => List.range (g a).numTypes) :=
  isPolyTime_comp (β := List (ℚ × List PayoffPair)) (second (second h)) isPolyTime_listIndices

theorem build_poly : IsPolyTime build := by
  have hz : IsPolyTime (id : Input → Input) := isPolyTime_id
  have hg := first (first hz)
  have hr : IsPolyTime (id : Input × ℕ → Input × ℕ) := isPolyTime_id
  have hg' := first (first (first hr))
  have hj := second hr
  have hx := second (first hr)
  have hd := lookup ((0 : ℚ), (0 : ℚ)) (first (second hg')) hj
  have hgain := isPolyTime_comp (isPolyTime_pair (second hd) (first hd)) isPolyTime_subRat
  have hc := lookup (0 : ℚ) hx hj
  have hi : IsPolyTime (id : (Input × ℕ) × ℕ → (Input × ℕ) × ℕ) := isPolyTime_id
  have gg := first (first (first (first hi)))
  have xx := second (first (first hi))
  have ii := second (first hi)
  have jj := second hi
  have mask := leTest (utilityCost gg xx ii (bestCost gg xx ii)) (utilityCost gg xx ii jj)
  exact isPolyTime_pair (isPolyTime_mapCtx (typesCost hg) (priorCost hg' hj))
    (isPolyTime_pair (isPolyTime_mapCtx (targetsCost hg)
      (boundsCost (second (first (first hr))) hc hgain))
      (isPolyTime_mapCtx (typesCost hg) (isPolyTime_mapCtx (targetsCost hg') mask)))

theorem recover_poly : IsPolyTime (fun z : Input × Rows => recover z.1 z.2) := by
  let A := Input × Rows
  have hz : IsPolyTime (id : A → A) := isPolyTime_id
  have hg := first (first (first hz))
  have hr : IsPolyTime (id : A × ℕ → A × ℕ) := isPolyTime_id
  have hi : IsPolyTime (id : (A × ℕ) × ℕ → (A × ℕ) × ℕ) := isPolyTime_id
  have base := first (first hi)
  have gg := first (first (first base))
  have xx := second (first base)
  have ii := second (first hi)
  have jj := second hi
  have w := priorCost gg ii
  have hzero := isPolyTime_comp (isPolyTime_pair w (isPolyTime_const (0 : ℚ))) isPolyTime_eqRat
  have hbest := isPolyTime_comp (isPolyTime_pair (bestCost gg xx ii) jj) isPolyTime_eqNat
  have hflow := lookup (0 : ℚ) (lookup ([] : List ℚ) (second base) ii) jj
  have cell := isPolyTime_ite hzero
    (isPolyTime_ite hbest (isPolyTime_const (1 : ℚ)) (isPolyTime_const (0 : ℚ))) (quotient hflow w)
  have hrows := isPolyTime_mapCtx (typesCost hg) (isPolyTime_mapCtx
    (targetsCost (first (first (first (first hr))))) cell)
  simpa only [recover, tab, atRow, id_eq, decide_eq_true_eq] using hrows

end Machine

/-- The only algorithmic premise here is search in an ordinary interval transportation table. -/
theorem board_of_transport (ht : TransportSearch) :
    OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1.H2 := by
  obtain ⟨f, hf, correct⟩ := ht
  refine ⟨fun z => recover z (f (build z)), ?_, ?_⟩
  · exact PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair isPolyTime_id
      (PolyTimeLib.isPolyTime_comp build_poly hf)) recover_poly
  · intro g lam x hg feasible
    obtain ⟨p, hp⟩ := feasible
    have h : ProfileOK g lam x p := hp
    exact decode_feasible g lam x _ hg h.1 h.2.2.1 h.2.2.2.1
      (correct _ ⟨_, encode_feasible g lam x p hg h⟩)


end FixedCoverage

/- Integer maximum flow by bit scaling, with unit augmentations and bounded reachability search. -/
namespace ScalingFlow
abbrev V (n : ℕ) := Fin n
abbrev MatrixI (n : ℕ) := V n → V n → ℤ

variable {n : ℕ}
def net (f : MatrixI n) (i : V n) := ∑ j, f i j
def delta (s t i : V n) : ℤ := (if i = s then 1 else 0) - (if i = t then 1 else 0)
def Fits (cap f : MatrixI n) : Prop := ∀ i j, f i j ≤ cap i j
def Skew (f : MatrixI n) : Prop := ∀ i j, f i j = -f j i
def Balanced (f : MatrixI n) (s t : V n) : Prop := ∀ i, i ≠ s → i ≠ t → net f i = 0

def oneEdge (u v i j : V n) : ℤ := if i = u then (if j = v then 1 else 0) else 0
def push (f : MatrixI n) (u v : V n) : MatrixI n :=
  fun i j => f i j + (oneEdge u v i j - oneEdge v u i j)

theorem push_skew {f : MatrixI n} (hf : Skew f) (u v : V n) : Skew (push f u v) := by
  intro i j
  simp only [push, oneEdge]
  have := hf i j
  split_ifs <;> omega

theorem push_net (f : MatrixI n) (u v i : V n) :
    net (push f u v) i = net f i + delta u v i := by
  simp only [net, push, Finset.sum_add_distrib, Finset.sum_sub_distrib, oneEdge, delta]
  split_ifs <;> simp

theorem push_fits {cap f : MatrixI n} (hf : Fits cap f) {u v : V n}
    (hr : f u v < cap u v) : Fits cap (push f u v) := by
  intro i j
  have h := hf i j
  simp only [push, oneEdge]
  split_ifs <;> subst_vars <;> omega

structure Search (n : ℕ) where
  seen : Finset (V n)
  witness : V n → MatrixI n

def initial (f : MatrixI n) (s : V n) : Search n := ⟨{s}, fun _ => f⟩

def extend (z : Search n) (u v : V n) : Search n :=
  let moved := push (z.witness u) u v
  ⟨insert v z.seen, fun w => if w = v then moved else z.witness w⟩

def PathInv (cap f : MatrixI n) (s : V n) (z : Search n) : Prop :=
  s ∈ z.seen ∧ ∀ w ∈ z.seen,
    Fits cap (z.witness w) ∧ Skew (z.witness w) ∧
    (∀ i, net (z.witness w) i = net f i + delta s w i) ∧
    ∀ i j, i ∉ z.seen ∨ j ∉ z.seen → z.witness w i j = f i j

theorem initial_ok {cap f : MatrixI n} (s : V n) (hc : Fits cap f) (hk : Skew f) :
    PathInv cap f s (initial f s) := by
  refine ⟨by simp [initial], ?_⟩
  intro w hw
  have eq : w = s := by simpa [initial] using hw
  subst w
  exact ⟨hc, hk, by simp [initial, delta], fun _ _ _ => rfl⟩

theorem extend_ok {cap f : MatrixI n} {s u v : V n} {z : Search n}
    (h : PathInv cap f s z) (hu : u ∈ z.seen) (hv : v ∉ z.seen)
    (hr : f u v < cap u v) : PathInv cap f s (extend z u v) := by
  obtain ⟨hs, hw⟩ := h
  refine ⟨Finset.mem_insert_of_mem hs, ?_⟩
  intro w hmem
  change w ∈ insert v z.seen at hmem
  by_cases hnew : w = v
  · subst w
    simp only [extend, eq_self, if_true]
    obtain ⟨hfits, hskew, hnet, hout⟩ := hw u hu
    refine ⟨push_fits hfits (?_ : z.witness u u v < cap u v), push_skew hskew u v, ?_, ?_⟩
    · rw [hout _ _ (Or.inr hv)]; exact hr
    · intro i
      rw [push_net, hnet]
      simp only [delta]
      omega
    · intro i j hij
      have old : i ∉ z.seen ∨ j ∉ z.seen := by
        simpa only [Finset.mem_insert] using
          (show i ∉ z.seen ∨ j ∉ z.seen from hij.imp
            (fun h hi => h (Finset.mem_insert_of_mem hi)) (fun h hj => h (Finset.mem_insert_of_mem hj)))
      simp only [push, hout i j old, oneEdge]
      simp only [Finset.mem_insert, not_or] at hij
      rcases hij with ⟨hiv,hi⟩ | ⟨hjv,hj⟩
      · have hiu : i ≠ u := fun h => hi (h ▸ hu)
        simp [hiu, hiv]
      · have hju : j ≠ u := fun h => hj (h ▸ hu)
        simp [hju, hjv]
  · have hold := hw w ((Finset.mem_insert.mp hmem).resolve_left hnew)
    simp only [extend, if_neg hnew]
    refine ⟨hold.1, hold.2.1, hold.2.2.1, fun i j hij => hold.2.2.2 i j ?_⟩
    exact hij.imp (fun h hi => h (Finset.mem_insert_of_mem hi)) (fun h hj => h (Finset.mem_insert_of_mem hj))

def candidates (cap f : MatrixI n) (z : Search n) :=
  (List.finRange n).flatMap fun u => (List.finRange n).filterMap fun v =>
    if u ∈ z.seen ∧ v ∉ z.seen ∧ f u v < cap u v then some (u,v) else none

lemma candidate_iff (cap f : MatrixI n) (z : Search n) (u v : V n) :
    (u,v) ∈ candidates cap f z ↔ u ∈ z.seen ∧ v ∉ z.seen ∧ f u v < cap u v := by
  simp [candidates, List.mem_flatMap, List.mem_filterMap]

def discover (cap f : MatrixI n) (k : ℕ) (z : Search n) : Search n :=
  match k with
  | 0 => z
  | k+1 => match (candidates cap f z).head? with
    | none => z
    | some (u,v) => discover cap f k (extend z u v)

theorem discover_ok {cap f : MatrixI n} {s : V n} {z : Search n}
    (h : PathInv cap f s z) (k : ℕ) : PathInv cap f s (discover cap f k z) := by
  induction k generalizing z with
  | zero => exact h
  | succ k ih =>
    simp only [discover]
    split
    · exact h
    · rename_i u v he
      obtain ⟨hu,hv,hr⟩ := (candidate_iff _ _ _ _ _).mp (List.mem_of_mem_head? he)
      exact ih (extend_ok h hu hv hr)

def Closed (cap f : MatrixI n) (S : Finset (V n)) : Prop :=
  ∀ u ∈ S, ∀ v ∉ S, cap u v ≤ f u v

theorem discover_closed (cap f : MatrixI n) (k : ℕ) (z : Search n)
    (enough : n ≤ z.seen.card + k) : Closed cap f (discover cap f k z).seen := by
  induction k generalizing z with
  | zero =>
    have hfull : z.seen = Finset.univ := Finset.eq_univ_of_card _ (by
      exact le_antisymm (Finset.card_le_univ _) (by simpa using enough))
    simp [discover, Closed, hfull]
  | succ k ih =>
    simp only [discover]
    split
    · rename_i he
      have he' : candidates cap f z = [] := List.head?_eq_none_iff.mp he
      intro u hu v hv
      by_contra! bad
      have hx := (candidate_iff _ _ _ _ _).mpr ⟨hu,hv,bad⟩
      simp [he'] at hx
    · rename_i u v he
      have hv := ((candidate_iff _ _ _ _ _).mp (List.mem_of_mem_head? he)).2.1
      apply ih
      simp [extend, Finset.card_insert_of_notMem hv]
      omega


def cut (S : Finset (V n)) (f : MatrixI n) : ℤ := ∑ i ∈ S, ∑ j ∈ Sᶜ, f i j

theorem cut_eq_net {f : MatrixI n} {s t : V n} {S : Finset (V n)}
    (hk : Skew f) (hb : Balanced f s t) (hs : s ∈ S) (ht : t ∉ S) :
    cut S f = net f s := by
  have cancel : (∑ i ∈ S, ∑ j ∈ S, f i j) = 0 := by
    have flip : (∑ i ∈ S, ∑ j ∈ S, f i j) = -(∑ i ∈ S, ∑ j ∈ S, f i j) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hk j i
    omega
  have total : (∑ i ∈ S, net f i) = net f s := by
    apply Finset.sum_eq_single s
    · intro i hi h
      exact hb i h (fun h => ht (h ▸ hi))
    · simp [hs]
  rw [← total, ← zero_add (cut S f), ← cancel]
  unfold cut net
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_add_sum_compl S _

def Feasible (cap f : MatrixI n) (s t : V n) := Fits cap f ∧ Skew f ∧ Balanced f s t

theorem cut_bound {cap f : MatrixI n} {s t : V n} {S : Finset (V n)}
    (hf : Feasible cap f s t) (hs : s ∈ S) (ht : t ∉ S) : net f s ≤ cut S cap := by
  rw [← cut_eq_net hf.2.1 hf.2.2 hs ht]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hf.1 i j

def Tight (cap f : MatrixI n) (s t : V n) (S : Finset (V n)) :=
  s ∈ S ∧ t ∉ S ∧ cut S cap = net f s

def run (cap : MatrixI n) (s t : V n) : ℕ → MatrixI n → MatrixI n × Finset (V n)
  | 0, f => (f, ∅)
  | k+1, f =>
    let z := discover cap f n (initial f s)
    if t ∈ z.seen then run cap s t k (z.witness t) else (f,z.seen)

theorem run_ok {cap f : MatrixI n} {s t : V n} (hne : s ≠ t)
    (hf : Feasible cap f s t) (k : ℕ) :
    let r := run cap s t k f
    Feasible cap r.1 s t ∧ (Tight cap r.1 s t r.2 ∨ net r.1 s = net f s + k) := by
  induction k generalizing f with
  | zero => exact ⟨hf, Or.inr (by simp [run])⟩
  | succ k ih =>
    let z := discover cap f n (initial f s)
    have inv : PathInv cap f s z := discover_ok (initial_ok s hf.1 hf.2.1) _
    have closed : Closed cap f z.seen := discover_closed _ _ _ _ (by omega)
    change (let r := if t ∈ z.seen then run cap s t k (z.witness t) else (f,z.seen)
            Feasible cap r.1 s t ∧ (Tight cap r.1 s t r.2 ∨ net r.1 s = net f s + ↑(k+1)))
    by_cases ht : t ∈ z.seen
    · simp only [if_pos ht]
      obtain ⟨hc, hk, shift, _⟩ := inv.2 t ht
      have hb : Balanced (z.witness t) s t := by
        intro i his hit
        simp [shift, delta, his, hit, hf.2.2 _ his hit]
      obtain ⟨feas, tight | gain⟩ := ih ⟨hc, hk, hb⟩
      · exact ⟨feas, Or.inl tight⟩
      · exact ⟨feas, Or.inr (by rw [gain, shift]; simp [delta, hne]; omega)⟩
    · simp only [if_neg ht]
      refine ⟨hf, Or.inl ⟨inv.1, ht, ?_⟩⟩
      rw [← cut_eq_net hf.2.1 hf.2.2 inv.1 ht]
      exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
        le_antisymm (closed i hi j (Finset.mem_compl.mp hj)) (hf.1 i j)


abbrev Plane (n : ℕ) := V n → V n → Bool
def bit (b : Bool) : ℤ := if b then 1 else 0
def liftCap (cap : MatrixI n) (b : Plane n) : MatrixI n :=
  fun i j => 2 * cap i j + bit (b i j)
def twice (f : MatrixI n) : MatrixI n := fun i j => 2 * f i j

@[simp] theorem net_twice (f : MatrixI n) (s : V n) : net (twice f) s = 2 * net f s := by
  simp [net, twice, Finset.mul_sum]

theorem lift_feasible {cap f : MatrixI n} {s t : V n} (hf : Feasible cap f s t)
    (b : Plane n) : Feasible (liftCap cap b) (twice f) s t := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have h := hf.1 i j
    simp only [liftCap, twice, bit]
    split <;> omega
  · intro i j
    simp only [twice]
    have h := hf.2.1 i j
    omega
  · intro i hs ht
    simp [hf.2.2 i hs ht]

theorem lift_bound (S : Finset (V n)) (cap : MatrixI n) (b : Plane n) :
    cut S (liftCap cap b) ≤ 2 * cut S cap + (n:ℤ) * n := by
  have one (i j : V n) : bit (b i j) ≤ 1 := by cases b i j <;> simp [bit]
  have bits : (∑ i ∈ S, ∑ j ∈ Sᶜ, bit (b i j)) ≤ ∑ _i ∈ S, ∑ _j ∈ Sᶜ, (1:ℤ) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => one i j
  have hs : S.card ≤ n := by simpa using Finset.card_le_univ S
  have ht : (Sᶜ).card ≤ n := by simpa using Finset.card_le_univ (Sᶜ)
  have size : (S.card : ℤ) * (Sᶜ.card : ℤ) ≤ (n:ℤ)*n := by
    exact_mod_cast Nat.mul_le_mul hs ht
  simp only [cut, liftCap, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp at bits
  linarith

def fuel (n : ℕ) := n*n+1
theorem scale_ok {cap f : MatrixI n} {s t : V n} {S : Finset (V n)}
    (hne : s ≠ t) (hf : Feasible cap f s t) (hS : Tight cap f s t S) (b : Plane n) :
    let cap' := liftCap cap b
    let r := run cap' s t (fuel n) (twice f)
    Feasible cap' r.1 s t ∧ Tight cap' r.1 s t r.2 := by
  obtain ⟨feas, tight | gain⟩ := run_ok hne (lift_feasible hf b) (fuel n)
  · exact ⟨feas, tight⟩
  · have ub := (cut_bound feas hS.1 hS.2.1).trans (lift_bound S cap b)
    rw [hS.2.2, gain, net_twice] at ub
    simp [fuel] at ub

-- Least-significant plane first. The tail is solved before installing its next low bit.
def capacity : List (Plane n) → MatrixI n
  | [] => fun _ _ => 0
  | b :: bs => liftCap (capacity bs) b

structure Solution (n : ℕ) where
  cap : MatrixI n
  flow : MatrixI n
  side : Finset (V n)

def solve (s t : V n) : List (Plane n) → Solution n
  | [] => ⟨fun _ _ => 0, fun _ _ => 0, {s}⟩
  | b :: bs =>
    let prev := solve s t bs
    let cap := liftCap prev.cap b
    let r := run cap s t (fuel n) (twice prev.flow)
    ⟨cap, r.1, r.2⟩

theorem solve_ok {s t : V n} (hne : s ≠ t) (bs : List (Plane n)) :
    let r := solve s t bs
    r.cap = capacity bs ∧ Feasible r.cap r.flow s t ∧ Tight r.cap r.flow s t r.side := by
  induction bs with
  | nil =>
    refine ⟨rfl, ⟨fun _ _ => le_rfl, fun _ _ => rfl, ?_⟩, ?_⟩
    · intro i _ _
      simp [solve, net]
    · simp [solve, Tight, hne.symm, cut, net]
  | cons b bs ih =>
    exact ⟨congrArg (fun c => liftCap c b) ih.1, scale_ok hne ih.2.1 ih.2.2 b⟩

theorem maximum {s t : V n} (hne : s ≠ t) (bs : List (Plane n)) {g : MatrixI n}
    (hg : Feasible (capacity bs) g s t) : net g s ≤ net (solve s t bs).flow s := by
  obtain ⟨he, _, hs, ht, tight⟩ := solve_ok hne bs
  rw [← tight, he]
  exact cut_bound hg hs ht



abbrev Capacities (n : ℕ) := V n → V n → ℕ

def width (c : Capacities n) : ℕ :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => (c i j).size

def planes : ℕ → Capacities n → List (Plane n)
  | 0, _ => []
  | k+1, c =>
    let half := fun i j => c i j / 2
    (fun i j => decide (c i j % 2 = 1)) :: planes k half

@[simp] theorem planes_length (k : ℕ) (c : Capacities n) : (planes k c).length = k := by
  induction k generalizing c <;> simp [planes, *]

theorem capacity_planes (k : ℕ) (c : Capacities n) (h : ∀ i j, c i j < 2 ^ k) :
    capacity (planes k c) = fun i j => (c i j : ℤ) := by
  induction k generalizing c with
  | zero =>
    funext i j
    have := h i j
    simp at this
    simp [planes, capacity, this]
  | succ k ih =>
    let half := fun i j => c i j / 2
    have hhalf : ∀ i j, half i j < 2^k := by
      intro i j
      have := h i j
      rw [pow_succ] at this
      simp [half]
      omega
    funext i j
    simp only [planes, capacity, liftCap]
    rw [ih half hhalf]
    simp only [half, bit, decide_eq_true_eq]
    split <;> omega

theorem capacity_width (c : Capacities n) :
    capacity (planes (width c) c) = fun i j => (c i j : ℤ) := by
  apply capacity_planes
  intro i j
  apply Nat.size_le.mp
  exact (Finset.le_sup (f := fun j => (c i j).size) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun i => Finset.univ.sup fun j => (c i j).size) (Finset.mem_univ i))

def maxFlow (c : Capacities n) (s t : V n) := solve s t (planes (width c) c)

theorem maxFlow_spec (c : Capacities n) {s t : V n} (hne : s ≠ t) :
    let cap : MatrixI n := fun i j => c i j
    let r := maxFlow c s t
    Feasible cap r.flow s t ∧ Tight cap r.flow s t r.side := by
  obtain ⟨eq, hf, hc⟩ := solve_ok hne (planes (width c) c)
  rw [capacity_width] at eq
  exact eq ▸ And.intro hf hc

-- The cut also bounds every fractional competitor. This lets rational feasibility
-- supply the lower bound even when clearing denominator factors of capacities only.
theorem rational_bound (c : Capacities n) {s t : V n} (hne : s ≠ t) (g : V n → V n → ℚ)
    (hc : ∀ i j, g i j ≤ (c i j : ℚ)) (hk : ∀ i j, g i j = -g j i)
    (hb : ∀ i, i ≠ s → i ≠ t → ∑ j, g i j = 0) :
    ∑ j, g s j ≤ (net (maxFlow c s t).flow s : ℚ) := by
  let S := (maxFlow c s t).side
  obtain ⟨_, hs, ht, tight⟩ := maxFlow_spec c hne
  change t ∉ S at ht
  have eqzero : (∑ i ∈ S, ∑ j ∈ S, g i j) = 0 := by
    have h : (∑ i ∈ S, ∑ j ∈ S, g i j) = -(∑ i ∈ S, ∑ j ∈ S, g i j) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hk j i
    linarith
  have allnet : (∑ i ∈ S, ∑ j, g i j) = ∑ j, g s j := by
    apply Finset.sum_eq_single s
    · intro i hi his
      exact hb i his (fun h => ht (h ▸ hi))
    · exact fun h => False.elim (h hs)
  rw [← tight]
  simp only [cut, Int.cast_sum, Int.cast_natCast]
  change ∑ j, g s j ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, (c i j : ℚ)
  rw [← allnet]
  calc
    _ = (∑ i ∈ S, ∑ j ∈ S, g i j) + (∑ i ∈ S, ∑ j ∈ Sᶜ, g i j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_sum_compl S _).symm
    _ ≤ _ := by rw [eqzero, zero_add]; exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hc i j


end ScalingFlow

namespace RationalFlow
open ScalingFlow
variable {n : ℕ}
abbrev QMat (n : ℕ) := V n → V n → ℚ

def denom (c : QMat n) := ∏ i, ∏ j, (c i j).den
theorem denom_pos (c : QMat n) : 0 < denom c :=
  Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (c i j).den_pos

def counts (c : QMat n) : Capacities n := fun i j =>
  (c i j).num.toNat * (denom c / (c i j).den)

theorem counts_eq {c : QMat n} (hc : ∀ i j, 0 ≤ c i j) (i j : V n) :
    (counts c i j : ℚ) = ↑(denom c) * c i j := by
  let q := c i j
  have dvd : q.den ∣ denom c := (Finset.dvd_prod_of_mem
    (fun j => (c i j).den) (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ j, (c i j).den) (Finset.mem_univ i))
  have hd : ((denom c / q.den : ℕ) : ℚ) * q.den = denom c := by
    exact_mod_cast Nat.div_mul_cancel dvd
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr (hc i j)
  change ((q.num.toNat * (denom c / q.den) : ℕ) : ℚ) = ↑(denom c) * q
  rw [Nat.cast_mul, ← Int.cast_natCast, Int.toNat_of_nonneg hnum, ← hd]
  have hnum' : (q.num : ℚ) = (q.den : ℚ) * q := by
    have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hx := (div_eq_iff hden).mp (Rat.num_div_den q)
    rw [hx, mul_comm]
  rw [hnum']
  ring

def solve (c : QMat n) (s t : V n) : QMat n :=
  let f := (maxFlow (counts c) s t).flow
  let d : ℚ := denom c
  fun i j => (f i j : ℚ) / d

def OK {α : Type} [Fintype α] (c f : α → α → ℚ) (s t : α) : Prop :=
  (∀ i j, f i j ≤ c i j) ∧ (∀ i j, f i j = -f j i) ∧
  (∀ i, i ≠ s → i ≠ t → (∑ j, f i j) = 0)

theorem solve_spec {c : QMat n} (hc : ∀ i j, 0 ≤ c i j) {s t : V n} (hne : s ≠ t) :
    OK c (solve c s t) s t ∧
    ∀ g, OK c g s t → (∑ j, g s j) ≤ ∑ j, solve c s t s j := by
  let r := maxFlow (counts c) s t
  have hf := (maxFlow_spec (counts c) hne).1
  let d : ℚ := denom c
  have hd : 0 < d := by dsimp [d]; exact_mod_cast denom_pos c
  have val (i j : V n) : solve c s t i j = (r.flow i j : ℚ) / d := by simp [solve,r,d]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    rw [val, div_le_iff₀ hd, mul_comm, ← counts_eq hc]
    exact_mod_cast hf.1 i j
  · intro i j
    simp only [val]
    rw [hf.2.1 i j, Int.cast_neg, neg_div]
  · intro i hi hj
    simp only [val, ← Finset.sum_div, ← Int.cast_sum]
    change ((net r.flow i : ℤ) : ℚ) / d = 0
    rw [hf.2.2 i hi hj, Int.cast_zero, zero_div]
  · intro g hg
    have h := rational_bound (counts c) hne (fun i j => d * g i j)
      (fun i j => (mul_le_mul_of_nonneg_left (hg.1 i j) hd.le).trans_eq (counts_eq hc i j).symm)
      (fun i j => by rw [hg.2.1 i j, mul_neg])
      (fun i hi hj => by rw [← Finset.mul_sum, hg.2.2 i hi hj, mul_zero])
    simp only [val, ← Finset.sum_div, ← Int.cast_sum]
    rw [le_div_iff₀ hd, mul_comm, Finset.mul_sum]
    exact h

def relabel {α : Type} (e : α ≃ V n) (c : α → α → ℚ) (s t : α) : α → α → ℚ :=
  let f := solve (fun i j => c (e.symm i) (e.symm j)) (e s) (e t)
  fun i j => f (e i) (e j)

theorem relabel_spec {α : Type} [Fintype α] (e : α ≃ V n) {c : α → α → ℚ}
    (hc : ∀ i j, 0 ≤ c i j) {s t : α} (hne : s ≠ t) :
    OK c (relabel e c s t) s t ∧
    ∀ g, OK c g s t → (∑ j, g s j) ≤ ∑ j, relabel e c s t s j := by
  let C : QMat n := fun i j => c (e.symm i) (e.symm j)
  let f := solve C (e s) (e t)
  obtain ⟨hf, best⟩ := solve_spec (c := C) (fun i j => hc _ _) (e.injective.ne hne)
  refine ⟨⟨?_, fun i j => hf.2.1 _ _, ?_⟩, ?_⟩
  · intro i j
    simpa [C,relabel] using hf.1 (e i) (e j)
  · intro i hi hj
    change ∑ j, f (e i) (e j) = 0
    rw [e.sum_comp (f (e i))]
    exact hf.2.2 _ (e.injective.ne hi) (e.injective.ne hj)
  · intro g hg
    let G : QMat n := fun i j => g (e.symm i) (e.symm j)
    have hG : OK C G (e s) (e t) := by
      refine ⟨fun i j => hg.1 _ _, fun i j => hg.2.1 _ _, ?_⟩
      intro i hi hj
      change (∑ j, g (e.symm i) (e.symm j)) = 0
      rw [e.symm.sum_comp]
      exact hg.2.2 _ (fun h => hi (e.symm_apply_eq.mp h)) (fun h => hj (e.symm_apply_eq.mp h))
    have h := best G hG
    simp only [G, Equiv.symm_apply_apply, e.symm.sum_comp] at h
    change (∑ j, g s j) ≤ ∑ j, f (e s) (e j)
    rw [e.sum_comp]
    exact h

end RationalFlow

/- Finite-machine construction for the common denominator of a rational capacity table. -/
namespace CapacityCost
open BitstringEncoding PolyTimeLib PolyTimeRatLib ComplexityTheory Computability
open FixedCoverage

private theorem product_bound (xs : List ℕ) : xs.prod ≤ 2 ^ (bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons x xs ih =>
    have hx := ofBitsLE_lt_two_pow (encodeNat x)
    rw [ofBitsLE_encodeNat] at hx
    have hmul := Nat.mul_le_mul hx.le ih
    rw [← Nat.pow_add] at hmul
    simp only [List.prod_cons, bitEncode_cons, List.length_append, length_delimit, bitEncode_nat_eq]
    exact hmul.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem fold_prod (xs : List ℕ) (a : ℕ) : xs.foldl (· * ·) a = a * xs.prod := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_assoc]

theorem product_poly : IsPolyTime (fun xs : List ℕ => xs.prod) := by
  let step := fun p : (Bool × ℕ) × ℕ => p.1.2 * p.2
  have hs : IsPolyTime step := isPolyTime_comp
    (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_mulNat
  have hfold : IsPolyTime (fun p : Bool × List ℕ => p.2.foldl (· * ·) 1) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 1) hs (Polynomial.X + 1) ?_
    intro a done rem
    simp only [step, fold_prod, one_mul, bitEncode_nat_eq, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X]
    apply encodeNat_length_le_of_lt_two_pow
    have hd := product_bound done
    have lt : (bitEncode done).length < (bitEncode (a,done++rem)).length + 1 := by
      simp only [bitEncode_pair, bitEncode_append, List.length_append]
      omega
    exact hd.trans_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr lt)
  have combined := isPolyTime_comp (isPolyTime_pair (α := List ℕ) (isPolyTime_const false)
    isPolyTime_id) hfold
  simpa only [fold_prod, one_mul, id_eq] using combined

def denList (xs : List ℚ) := (xs.map Rat.den).prod

theorem denList_poly : IsPolyTime denList := by
  refine isPolyTime_comp (f := fun xs : List ℚ => xs.map Rat.den) ?_ product_poly
  simpa only [id_eq] using isPolyTime_mapCtx (isPolyTime_id (α := List ℚ))
    (isPolyTime_comp (isPolyTime_snd (α := List ℚ) (β := ℚ)) isPolyTime_ratDen)

def denTable (xs : List (List ℚ)) := (xs.map denList).prod

theorem denTable_poly : IsPolyTime denTable := by
  refine isPolyTime_comp (f := fun xs : List (List ℚ) => xs.map denList) ?_ product_poly
  simpa only [id_eq] using isPolyTime_mapCtx (isPolyTime_id (α := List (List ℚ)))
    (isPolyTime_comp (isPolyTime_snd (α := List (List ℚ)) (β := List ℚ)) denList_poly)

theorem denTable_matrix {n : ℕ} (c : RationalFlow.QMat n) :
    denTable (List.ofFn fun i => List.ofFn (c i)) = RationalFlow.denom c := by
  simp [denTable, denList, RationalFlow.denom, List.map_ofFn, List.prod_ofFn, Function.comp_def]

def scaleCell (d : ℕ) (q : ℚ) := q.num.toNat * (d / q.den)
def integerTable (xs : List (List ℚ)) :=
  let d := denTable xs
  xs.map fun row => row.map (scaleCell d)

theorem integerTable_poly : IsPolyTime integerTable := by
  have cell : IsPolyTime (fun p : (List (List ℚ) × List ℚ) × ℚ =>
      scaleCell (denTable p.1.1) p.2) := by
    have num := isPolyTime_comp (isPolyTime_comp
      (isPolyTime_snd (α := List (List ℚ) × List ℚ)) isPolyTime_ratNum) isPolyTime_intToNat
    have dd : IsPolyTime (fun p : (List (List ℚ) × List ℚ) × ℚ => denTable p.1.1) := isPolyTime_comp (isPolyTime_comp isPolyTime_fst
      (isPolyTime_fst (β := List ℚ))) denTable_poly
    exact isPolyTime_comp (isPolyTime_pair num (isPolyTime_comp (isPolyTime_pair dd
      (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen)) isPolyTime_divNat)) isPolyTime_mulNat
  exact isPolyTime_mapCtx (isPolyTime_id (α := List (List ℚ))) (isPolyTime_mapCtx isPolyTime_snd cell)

theorem integerTable_matrix {n : ℕ} (c : RationalFlow.QMat n) :
    integerTable (List.ofFn fun i => List.ofFn (c i)) =
      List.ofFn fun i => List.ofFn (RationalFlow.counts c i) := by
  simp [integerTable, denTable_matrix, List.map_ofFn, scaleCell,
    Function.comp_def]
  rfl

def fractionalTable (p : ℕ × List (List ℤ)) :=
  p.2.map fun row => row.map fun (z : ℤ) => (z : ℚ) / (p.1 : ℚ)

theorem fractionalTable_poly : IsPolyTime fractionalTable := by
  have cell : IsPolyTime (fun p : ((ℕ × List (List ℤ)) × List ℤ) × ℤ => (p.2 : ℚ) / p.1.1.1) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_snd
      (isPolyTime_comp isPolyTime_fst (isPolyTime_comp isPolyTime_fst isPolyTime_fst))) isPolyTime_divIntRat
  unfold fractionalTable
  simpa only [Int.cast_natCast] using isPolyTime_mapCtx (isPolyTime_snd (α := ℕ) (β := List (List ℤ))) (isPolyTime_mapCtx isPolyTime_snd cell)

end CapacityCost

/- A capacitated bipartite flow construction for every feasible rational transportation table. -/
namespace Transportation
open RationalFlow FixedCoverage
variable {n m : ℕ}
abbrev Table (n m : ℕ) := Fin n → Fin m → ℚ
abbrev Vertex (n m : ℕ) := Option (Fin n) ⊕ Option (Fin m)
def labels : Vertex n m ≃ Fin ((n+1)+(m+1)) :=
  ((finSuccEquiv n).symm.sumCongr (finSuccEquiv m).symm).trans finSumFinEquiv
abbrev src : Vertex n m := .inl none
abbrev sink : Vertex n m := .inr none
abbrev row (i : Fin n) : Vertex n m := .inl (some i)
abbrev col (j : Fin m) : Vertex n m := .inr (some j)

def arcs (a : Fin n → ℚ) (x : Table n m) (b : Fin m → ℚ) :
    Vertex n m → Vertex n m → ℚ
  | .inl none, .inl (some i) => a i
  | .inl (some i), .inr (some j) => x i j
  | .inr (some j), .inr none => b j
  | _, _ => 0

def skewArcs (a : Fin n → ℚ) (x : Table n m) (b : Fin m → ℚ) (u v : Vertex n m) :=
  arcs a x b u v - arcs a x b v u

def Margins (a : Fin n → ℚ) (b : Fin m → ℚ) (c x : Table n m) : Prop :=
  (∀ i j, 0 ≤ x i j ∧ x i j ≤ c i j) ∧ (∀ i, ∑ j, x i j = a i) ∧
  (∀ j, ∑ i, x i j = b j)

def matrixSolve (a : Fin n → ℚ) (b : Fin m → ℚ) (c : Table n m) : Table n m :=
  let f := relabel labels (arcs a c b) src sink
  fun i j => f (row i) (col j)

private theorem by_vertex {P : Vertex n m → Prop} (a : P src) (b : ∀ i, P (row i))
    (c : ∀ j, P (col j)) (d : P sink) : ∀ v, P v := by
  rintro ((⟨⟩ | ⟨i⟩) | (⟨⟩ | ⟨j⟩))
  exacts [a,b i,d,c j]

private theorem net_src (a : Fin n → ℚ) (x : Table n m) (b : Fin m → ℚ) :
    (∑ v, skewArcs a x b src v) = ∑ i, a i := by
  simp [Fintype.sum_sum_type,Fintype.sum_option,skewArcs,arcs]
private theorem net_row (a : Fin n → ℚ) (x : Table n m) (b : Fin m → ℚ) (i : Fin n) :
    (∑ v, skewArcs a x b (row i) v) = -a i + ∑ j, x i j := by
  simp [Fintype.sum_sum_type,Fintype.sum_option,skewArcs,arcs]
  ring
private theorem net_col (a : Fin n → ℚ) (x : Table n m) (b : Fin m → ℚ) (j : Fin m) :
    (∑ v, skewArcs a x b (col j) v) = b j - ∑ i, x i j := by
  simp [Fintype.sum_sum_type,Fintype.sum_option,skewArcs,arcs]

theorem matrixSolve_spec {a : Fin n → ℚ} {b : Fin m → ℚ} {c x : Table n m}
    (hx : Margins a b c x) : Margins a b c (matrixSolve a b c) := by
  obtain ⟨box, rows, cols⟩ := hx
  have ha i : 0 ≤ a i := rows i ▸ Finset.sum_nonneg fun j _ => (box i j).1
  have hb j : 0 ≤ b j := cols j ▸ Finset.sum_nonneg fun i _ => (box i j).1
  have hc i j := (box i j).1.trans (box i j).2
  have nonneg : ∀ u v, 0 ≤ arcs a c b u v := by
    rintro ((⟨⟩ | ⟨i⟩) | (⟨⟩ | ⟨j⟩)) ((⟨⟩ | ⟨k⟩) | (⟨⟩ | ⟨l⟩)) <;>
      simp [arcs, ha, hb, hc]
  let f := relabel labels (arcs a c b) src sink
  obtain ⟨hf, best⟩ := relabel_spec labels nonneg (show (src : Vertex n m) ≠ sink by simp)
  change OK (arcs a c b) f src sink at hf
  let A := fun i => f src (row i)
  let X := fun i j => f (row i) (col j)
  let B := fun j => f (col j) sink
  have eqf : ∀ u v, f u v = skewArcs A X B u v := by
    intro u v
    have h1 := hf.1 u v
    have h2 := hf.1 v u
    have h3 := hf.2.1 u v
    rcases u with (⟨⟩ | ⟨i⟩) | (⟨⟩ | ⟨j⟩) <;>
      rcases v with (⟨⟩ | ⟨k⟩) | (⟨⟩ | ⟨l⟩) <;>
      simp only [arcs, skewArcs, A, X, B, sub_zero, zero_sub] at * <;> linarith only [h1,h2,h3]
  have gOK : OK (arcs a c b) (skewArcs a x b) src sink := by
    refine ⟨?_, fun i j => by simp [skewArcs], ?_⟩
    · rintro ((⟨⟩ | ⟨i⟩) | (⟨⟩ | ⟨j⟩)) ((⟨⟩ | ⟨k⟩) | (⟨⟩ | ⟨l⟩))
      all_goals simp [skewArcs, arcs, ha, hb, fun i j => (box i j).1, fun i j => (box i j).2]
    · apply by_vertex
      · simp
      · intro i _ _
        rw [net_row, rows, neg_add_cancel]
      · intro j _ _
        rw [net_col, cols, sub_self]
      · simp
  have mev := best _ gOK
  change (∑ v, skewArcs a x b src v) ≤ ∑ v, f src v at mev
  simp only [eqf, net_src] at mev
  have Ale i : A i ≤ a i := hf.1 src (row i)
  have Ble j : B j ≤ b j := hf.1 (col j) sink
  have eqA : ∀ i, A i = a i := by
    intro i
    by_contra! bad
    exact (not_lt_of_ge mev) (Finset.sum_lt_sum (fun j _ => Ale j)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (Ale i) bad⟩)
  have Xrows i : (∑ j, X i j) = a i := by
    have h := hf.2.2 (row i) (by simp) (by simp)
    simp only [eqf,net_row,eqA] at h
    linarith
  have Xcols j : (∑ i, X i j) = B j := by
    have h := hf.2.2 (col j) (by simp) (by simp)
    simp only [eqf,net_col] at h
    linarith
  have eqtot : (∑ j, B j) = ∑ j, b j := by
    simp only [← Xcols, ← cols]
    rw [Finset.sum_comm (f := fun j i => X i j), Finset.sum_comm (f := fun j i => x i j)]
    simp only [Xrows, rows]
  refine ⟨fun i j => ⟨?_, hf.1 (row i) (col j)⟩, Xrows, fun j => (Xcols j).trans ?_⟩
  · have h := hf.1 (col j) (row i)
    rw [hf.2.1] at h
    change -(X i j) ≤ 0 at h
    change 0 ≤ X i j
    linarith
  · by_contra! bad
    exact (ne_of_lt (Finset.sum_lt_sum (fun k _ => Ble k)
      ⟨j, Finset.mem_univ _, lt_of_le_of_ne (Ble j) bad⟩)) eqtot


def weight (b : Transport) (i : Fin b.1.length) := b.1[i.val]?.getD 0
def lo (b : Transport) (j : Fin b.2.1.length) := (b.2.1[j.val]?.getD (0,0)).1
def hi (b : Transport) (j : Fin b.2.1.length) := (b.2.1[j.val]?.getD (0,0)).2
def edge (b : Transport) (i : Fin b.1.length) (j : Fin b.2.1.length) :=
  (b.2.2[i.val]?.getD [])[j.val]?.getD false
def supply (b : Transport) : Fin (b.1.length+1) → ℚ :=
  Fin.cons ((∑ j, hi b j) - ∑ i, weight b i) (weight b)
def upper (b : Transport) : Table (b.1.length+1) b.2.1.length :=
  Fin.cons (fun j => hi b j - max 0 (lo b j)) (fun i j => if edge b i j then weight b i else 0)

def transport (b : Transport) : Rows :=
  let x := matrixSolve (supply b) (hi b) (upper b)
  List.ofFn fun i : Fin b.1.length => List.ofFn fun j : Fin b.2.1.length => x i.succ j

set_option maxHeartbeats 800000 in
theorem transport_correct (b : Transport) {q : Rows} (hq : TransportOK b q) :
    TransportOK b (transport b) := by
  obtain ⟨_,hr,hc⟩ := hq
  let p (i : Fin b.1.length) (j : Fin b.2.1.length) := atRow q i j
  let mass (j : Fin b.2.1.length) := ∑ i, p i j
  have hn i j : 0 ≤ p i j := ((hr i).2.2 j).1
  have hrs i : (∑ j, p i j) = weight b i := (hr i).2.1
  have hcs j : lo b j ≤ mass j ∧ mass j ≤ hi b j := hc j
  have unsupported i j (h : edge b i j = false) : p i j = 0 := by
    apply le_antisymm _ (hn i j)
    by_contra! pos
    have eql : edge b i j = true := ((hr i).2.2 j).2 pos
    simp [h] at eql
  let slack := fun j => hi b j - mass j
  let y : Table (b.1.length+1) b.2.1.length := Fin.cons slack p
  have htotal : (∑ j, mass j) = ∑ i, weight b i := by
    simp only [mass, Finset.sum_comm (f := fun j i => p i j), hrs]
  have margins : Margins (supply b) (hi b) (upper b) y := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun k j => ?_) i
      · intro j
        have hpos : 0 ≤ mass j := Finset.sum_nonneg fun i _ => hn i j
        have hmin := max_le hpos (hcs j).1
        simpa [y, upper, slack] using And.intro (sub_nonneg.mpr (hcs j).2)
          (sub_le_sub_left hmin (hi b j))
      · simp only [y, upper, Fin.cons_succ]
        refine ⟨hn k j, ?_⟩
        cases he : edge b k j
        · simp [unsupported k j he]
        · simp only [↓reduceIte]
          rw [← hrs]
          exact Finset.single_le_sum (fun l _ => hn k l) (Finset.mem_univ j)
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [y, supply, slack, Finset.sum_sub_distrib, htotal]
      · simpa [supply, y] using hrs k
    · intro j
      simp [y, Fin.sum_univ_succ, slack, mass]
  let x := matrixSolve (supply b) (hi b) (upper b)
  obtain ⟨bx,rx,cx⟩ := matrixSolve_spec margins
  change ∀ i j, 0 ≤ x i j ∧ x i j ≤ upper b i j at bx
  change ∀ i, ∑ j, x i j = supply b i at rx
  change ∀ j, ∑ i, x i j = hi b j at cx
  have get (i : Fin b.1.length) (j : Fin b.2.1.length) :
      atRow (transport b) i j = x i.succ j := by simp [atRow,transport,x]
  refine ⟨by simp [transport], fun i => ⟨by simp [transport], ?_, ?_⟩, ?_⟩
  · simp only [get]
    exact (rx i.succ).trans (by simp [supply,weight])
  · intro j
    rw [get]
    refine ⟨(bx _ _).1, fun h => ?_⟩
    change edge b i j = true
    cases he : edge b i j
    · have bound := (bx i.succ j).2
      simp [upper, he] at bound
      linarith
    · rfl
  · intro j
    simp only [get]
    change lo b j ≤ (∑ i : Fin b.1.length, x i.succ j) ∧ (∑ i : Fin b.1.length, x i.succ j) ≤ hi b j
    have h := cx j
    rw [Fin.sum_univ_succ] at h
    have left := (bx 0 j).1
    have right := (bx 0 j).2
    simp only [upper, Fin.cons_zero] at right
    constructor <;> linarith [le_max_right (0:ℚ) (lo b j)]

def attacker (z : Input) : Rows := recover z (transport (build z))

theorem attacker_correct (g : Arxiv.«2610.08796».GameInput) (lam : ℚ) (x : List ℚ)
    (hg : g.Valid) (promise : ∃ p, ProfileOK g lam x p) : ProfileOK g lam x (attacker ((g,lam),x)) := by
  obtain ⟨p,hp⟩ := promise
  exact decode_feasible g lam x _ hg hp.1 hp.2.2.1 hp.2.2.2.1
    (transport_correct _ (encode_feasible g lam x p hg hp))

theorem board_of_machine (h : ComplexityTheory.IsPolyTime transport) :
    OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1.H2 :=
  board_of_transport ⟨transport,h,fun b ⟨_,hq⟩ => transport_correct b hq⟩


end Transportation

/- A finite-machine iteration combinator with an encoded workspace budget. -/
namespace BoundedMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

theorem fstP {f : A → B × C} (h : IsPolyTime f) : IsPolyTime (fun x => (f x).1) :=
  isPolyTime_comp h isPolyTime_fst
theorem sndP {f : A → B × C} (h : IsPolyTime f) : IsPolyTime (fun x => (f x).2) :=
  isPolyTime_comp h isPolyTime_snd
def get (d : B) (l : List B) (i : ℕ) := l[i]?.getD d
theorem getP (d : B) {f : A → List B} {g : A → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => get d (f x) (g x)) :=
  isPolyTime_comp (isPolyTime_pair hf hg) (isPolyTime_listGetD d)
theorem idsP {f : A → List B} (hf : IsPolyTime f) :
    IsPolyTime (fun x => List.range (f x).length) := isPolyTime_comp (g := fun l : List B => List.range l.length) hf isPolyTime_listIndices
theorem lenP {f : A → List B} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).length) := isPolyTime_comp hf isPolyTime_listLength
theorem eqP {f g : A → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => decide (f x = g x)) := isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_eqNat
theorem andP {f g : A → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x && g x) := isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_and
theorem notP {f : A → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => !(f x)) := isPolyTime_comp hf isPolyTime_not
theorem ltP {f g : A → ℤ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => decide (f x < g x)) := by
  simpa only [← decide_not, not_le] using notP (isPolyTime_comp (isPolyTime_pair hg hf) isPolyTime_leInt)
theorem addP {f g : A → ℤ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x + g x) := isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_addInt
theorem subP {f g : A → ℤ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x - g x) := isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_subInt
theorem ifP {f : A → Bool} {g h : A → B} (hf : IsPolyTime f) (hg : IsPolyTime g) (hh : IsPolyTime h) :
    IsPolyTime (fun x => if f x then g x else h x) := isPolyTime_ite hf hg hh
theorem singletonP {f : A → B} (hf : IsPolyTime f) :
    IsPolyTime (fun x => [f x]) := isPolyTime_comp hf isPolyTime_singleton

-- Successor of the actual canonical bit length, including all delimiters.
def size1 (x : A) := (bitEncode x).length + 1
theorem sizeP : IsPolyTime (size1 (A := A)) := by
  unfold size1
  simpa only [List.length_replicate] using lenP (isPolyTime_unaryBitLenSucc (α := A))

-- A fixed input may carry any budget object. Measuring that object's encoding
-- prevents an exponentially large binary integer from authorizing excessive space.
def clip (budget : A) (fallback : B) (v : B) :=
  if size1 v ≤ size1 budget then v else fallback

theorem clipP : IsPolyTime (fun p : (A × B) × B => clip p.1.1 p.1.2 p.2) := by
  have test := isPolyTime_comp (isPolyTime_pair
    (isPolyTime_comp (isPolyTime_snd (α := A × B) (β := B)) sizeP)
    (isPolyTime_comp (fstP (isPolyTime_fst (α := A × B) (β := B))) sizeP)) isPolyTime_leNat
  simpa only [clip, decide_eq_true_eq] using isPolyTime_ite test isPolyTime_snd (sndP isPolyTime_fst)

def boundedFold (init : A → B) (step : (A × B) × C → B) (budget : A → List Bool)
    (a : A) (ticks : List C) :=
  ticks.foldl (fun b t => clip (budget a) (init a) (step ((a,b),t))) (init a)

theorem boundedFold_poly {init : A → B} {step : (A × B) × C → B} {budget : A → List Bool}
    (hi : IsPolyTime init) (hs : IsPolyTime step) (hp : IsPolyTime budget) :
    IsPolyTime (fun p : A × List C => boundedFold init step budget p.1 p.2) := by
  let packed := fun a => ((a, init a), budget a)
  let upd := fun p : ((((A × B) × List Bool) × B) × C) =>
    clip p.1.1.2 p.1.1.1.2 (step ((p.1.1.1.1,p.1.2),p.2))
  have hctx : IsPolyTime packed := isPolyTime_pair (isPolyTime_pair isPolyTime_id hi) hp
  have hv : IsPolyTime (fun p : ((((A × B) × List Bool) × B) × C) => p.1.1) := fstP isPolyTime_fst
  have hu : IsPolyTime upd := isPolyTime_comp (isPolyTime_pair
    (isPolyTime_pair (sndP hv) (sndP (fstP hv)))
    (isPolyTime_comp (isPolyTime_pair (isPolyTime_pair (fstP (fstP hv)) (sndP isPolyTime_fst))
      isPolyTime_snd) hs)) clipP
  have hfold := isPolyTime_foldlCtx (sndP (isPolyTime_fst (α := A × B) (β := List Bool)))
    hu Polynomial.X (by
      intro p done rem
      let bound := max (bitEncode p.1.2).length (bitEncode p.2).length
      have h : (bitEncode (done.foldl (fun b t => upd ((p,b),t)) p.1.2)).length ≤ bound := by
        induction done using List.reverseRecOn with
        | nil => exact le_max_left _ _
        | append_singleton l t ih =>
          rw [List.foldl_append]
          let v := step ((p.1.1,l.foldl (fun b t => upd ((p,b),t)) p.1.2),t)
          change (bitEncode (clip p.2 p.1.2 v)).length ≤ bound
          by_cases hv : size1 v ≤ size1 p.2
          · rw [clip, if_pos hv]
            exact (Nat.le_of_succ_le_succ hv).trans (le_max_right _ _)
          · rw [clip, if_neg hv]
            exact le_max_left _ _
      apply h.trans
      rcases p with ⟨⟨a,b⟩,pad⟩
      simp only [Polynomial.eval_X, bound, bitEncode_pair, List.length_append, length_delimit]
      omega)
  exact isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hctx) isPolyTime_snd) hfold

omit [BitstringEncoding A] [BitstringEncoding C] in
theorem boundedFold_eq {init : A → B} {step : (A × B) × C → B} {budget : A → List Bool}
    (a : A) (ticks : List C) (safe : ∀ pre tail t, ticks = pre ++ t :: tail →
      size1 (step ((a,pre.foldl (fun b t => step ((a,b),t)) (init a)),t)) ≤ size1 (budget a)) :
    boundedFold init step budget a ticks = ticks.foldl (fun b t => step ((a,b),t)) (init a) := by
  induction ticks using List.reverseRecOn with
  | nil => rfl
  | append_singleton l t ih =>
    simp only [boundedFold, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change clip _ _ (step ((a,boundedFold init step budget a l),t)) = _
    rw [ih (fun pre tail x he => safe pre (tail ++ [t]) x (by simp [he, List.append_assoc]))]
    exact if_pos (safe l [] t rfl)


end BoundedMachine

/- The residual search on dense canonical tables and its finite-machine implementation. -/
namespace FlowMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine
variable {A : Type} [BitstringEncoding A]

abbrev Grid := List (List ℤ)
abbrev Marks := List Bool × List Grid
abbrev Network := Grid × Grid

def cell (a : Grid) (i j : ℕ) := BoundedMachine.get 0 (BoundedMachine.get [] a i) j
def indices (a : Network) := List.range a.1.length

-- Boolean edge tests use the base flow; candidate paths use a separate matrix per endpoint.
def permitted (a : Network) (z : Marks) (i j : ℕ) : Bool :=
  BoundedMachine.get false z.1 i && !(BoundedMachine.get false z.1 j) && decide (cell a.2 i j < cell a.1 i j)

def frontier (p : Network × Marks) : List (ℕ × ℕ) :=
  (indices p.1).flatMap fun i => (indices p.1).flatMap fun j =>
    if permitted p.1 p.2 i j then [(i,j)] else []

def indicator (i j u v : ℕ) : ℤ := if decide (i = u) && decide (j = v) then 1 else 0

def move (a : Network) (z : Marks) (e : ℕ × ℕ) : Marks :=
  let is := indices a
  let src := BoundedMachine.get [] z.2 e.1
  let moved := is.map fun i => is.map fun j =>
    cell src i j + (indicator i j e.1 e.2 - indicator i j e.2 e.1)
  (is.map (fun w => if decide (w = e.2) then true else BoundedMachine.get false z.1 w),
   is.map (fun w => if decide (w = e.2) then moved else BoundedMachine.get [] z.2 w))

def advance (p : Network × Marks) : Marks :=
  let es := frontier p
  if decide (es.length = 0) then p.2 else move p.1 p.2 (BoundedMachine.get (0,0) es 0)

def seed (a : Network) (s : ℕ) : Marks :=
  ((indices a).map (fun w => decide (w = s)), (indices a).map (fun _ => a.2))

private theorem cellP {f : A → Grid} {i j : A → ℕ} (h : IsPolyTime f) (hi : IsPolyTime i)
    (hj : IsPolyTime j) : IsPolyTime (fun x => cell (f x) (i x) (j x)) := getP _ (getP _ h hi) hj

theorem indicesP {f : A → Network} (h : IsPolyTime f) :
    IsPolyTime (fun x => indices (f x)) := idsP (fstP h)
private theorem permittedP {a : A → Network} {z : A → Marks} {i j : A → ℕ}
    (ha : IsPolyTime a) (hz : IsPolyTime z) (hi : IsPolyTime i) (hj : IsPolyTime j) :
    IsPolyTime (fun x => permitted (a x) (z x) (i x) (j x)) :=
  andP (andP (getP _ (fstP hz) hi) (notP (getP _ (fstP hz) hj)))
    (ltP (cellP (sndP ha) hi hj) (cellP (fstP ha) hi hj))

theorem frontier_poly : IsPolyTime frontier := by
  have source : IsPolyTime (fun p : ((Network × Marks) × ℕ) × ℕ => p.1.1.1) := fstP (fstP isPolyTime_fst)
  have edge := ifP (permittedP source (sndP (fstP isPolyTime_fst)) (sndP isPolyTime_fst) isPolyTime_snd)
    (singletonP (isPolyTime_pair (sndP isPolyTime_fst) isPolyTime_snd)) (isPolyTime_const [])
  exact isPolyTime_flatMapCtx (indicesP isPolyTime_fst)
    (isPolyTime_flatMapCtx (indicesP (fstP isPolyTime_fst)) edge)

private theorem indicatorP {i j u v : A → ℕ} (hi : IsPolyTime i) (hj : IsPolyTime j)
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime (fun x => indicator (i x) (j x) (u x) (v x)) :=
  ifP (andP (eqP hi hu) (eqP hj hv)) (isPolyTime_const 1) (isPolyTime_const 0)

private theorem moveP {a : A → Network} {z : A → Marks} {e : A → ℕ × ℕ}
    (ha : IsPolyTime a) (hz : IsPolyTime z) (he : IsPolyTime e) :
    IsPolyTime (fun x => move (a x) (z x) (e x)) := by
  let moved := fun x => (indices (a x)).map fun i => (indices (a x)).map fun j =>
    cell (BoundedMachine.get [] (z x).2 (e x).1) i j +
      (indicator i j (e x).1 (e x).2 - indicator i j (e x).2 (e x).1)
  have hm : IsPolyTime moved := by
    have parent : IsPolyTime (fun p : (A × ℕ) × ℕ => p.1.1) := fstP isPolyTime_fst
    have hpair := isPolyTime_comp parent he
    have base := getP [] (sndP (isPolyTime_comp parent hz)) (fstP hpair)
    have entry := addP (cellP base (sndP isPolyTime_fst) isPolyTime_snd)
      (subP (indicatorP (sndP isPolyTime_fst) isPolyTime_snd (fstP hpair) (sndP hpair))
        (indicatorP (sndP isPolyTime_fst) isPolyTime_snd (sndP hpair) (fstP hpair)))
    exact isPolyTime_mapCtx (indicesP ha) (isPolyTime_mapCtx (indicesP (isPolyTime_comp isPolyTime_fst ha)) entry)
  have hsel : IsPolyTime (fun p : A × ℕ => decide (p.2 = (e p.1).2)) :=
    eqP isPolyTime_snd (sndP (isPolyTime_comp isPolyTime_fst he))
  have hprev := isPolyTime_comp (isPolyTime_fst (α := A) (β := ℕ)) hz
  exact isPolyTime_pair
    (isPolyTime_mapCtx (indicesP ha) (ifP hsel (isPolyTime_const true) (getP false (fstP hprev) isPolyTime_snd)))
    (isPolyTime_mapCtx (indicesP ha) (ifP hsel (isPolyTime_comp isPolyTime_fst hm)
      (getP [] (sndP hprev) isPolyTime_snd)))

theorem advance_poly : IsPolyTime advance :=
  ifP (eqP (lenP frontier_poly) (isPolyTime_const 0)) isPolyTime_snd
    (moveP isPolyTime_fst isPolyTime_snd (getP _ frontier_poly (isPolyTime_const 0)))

theorem seed_poly : IsPolyTime (fun p : Network × ℕ => seed p.1 p.2) :=
  isPolyTime_pair
    (isPolyTime_mapCtx (indicesP isPolyTime_fst) (eqP isPolyTime_snd (sndP isPolyTime_fst)))
    (isPolyTime_mapCtx (indicesP isPolyTime_fst) (sndP (fstP isPolyTime_fst)))

section Semantics
open ScalingFlow
variable {n : ℕ}

def grid (f : MatrixI n) : Grid := List.ofFn fun i => List.ofFn (f i)
def graph (c f : MatrixI n) : Network := (grid c, grid f)
def mark (z : Search n) : Marks := (List.ofFn fun i => decide (i ∈ z.seen), List.ofFn fun i => grid (z.witness i))

@[simp] lemma grid_cell (f : MatrixI n) (i j : Fin n) : cell (grid f) i j = f i j := by
  simp [grid,cell,BoundedMachine.get]
@[simp] lemma ids_graph (c f : MatrixI n) : indices (graph c f) = List.range n := by
  simp [indices,graph,grid]
@[simp] lemma permitted_graph (c f : MatrixI n) (z : Search n) (i j : Fin n) :
    permitted (graph c f) (mark z) i j =
      decide (i ∈ z.seen ∧ j ∉ z.seen ∧ f i j < c i j) := by
  simp [permitted,graph,mark,BoundedMachine.get, Bool.and_assoc]
lemma range_map {α : Type} (h : ℕ → α) :
    (List.range n).map h = List.ofFn (fun i : Fin n => h i.val) := by
  apply List.ext_getElem <;> simp
lemma range_flat {α : Type} (h : ℕ → List α) :
    (List.range n).flatMap h = (List.finRange n).flatMap fun i => h i.val := by
  rw [← List.flatMap_map (f := Fin.val)]
  congr 1
  exact List.ext_getElem (by simp) (by intros; simp)

lemma frontier_graph (c f : MatrixI n) (z : Search n) :
    frontier (graph c f,mark z) = (candidates c f z).map fun e => (e.1.val,e.2.val) := by
  simp only [frontier,ids_graph,candidates,List.map_flatMap]
  rw [range_flat]
  apply List.flatMap_congr
  intro i _
  rw [range_flat]
  induction List.finRange n with
  | nil => rfl
  | cons j js ih =>
    simp only [List.flatMap_cons,List.filterMap_cons]
    rw [permitted_graph]
    rw [ih]
    by_cases h : i ∈ z.seen ∧ j ∉ z.seen ∧ f i j < c i j <;> simp [h]

lemma indicator_eq (k l i j : Fin n) :
    indicator k.val l.val i.val j.val = oneEdge i j k l := by
  by_cases h : k = i <;> by_cases t : l = j <;> simp [indicator,oneEdge,Fin.val_inj,h,t]

lemma move_graph (c f : MatrixI n) (z : Search n) (i j : Fin n) :
    move (graph c f) (mark z) (i.val,j.val) = mark (extend z i j) := by
  simp only [move,ids_graph,mark,range_map]
  congr 1
  · congr 1
    funext w
    by_cases hw : w = j <;> simp [extend, hw,BoundedMachine.get,Fin.val_inj]
  · congr 1
    funext w
    by_cases hw : w = j
    · subst w
      simp [extend,BoundedMachine.get,grid,cell,indicator_eq]
      rfl
    · simp [extend,hw,BoundedMachine.get,Fin.val_inj]

def step (c f : MatrixI n) (z : Search n) : Search n :=
  match (candidates c f z).head? with
  | some (u,v) => extend z u v
  | none => z

theorem advance_graph (c f : MatrixI n) (z : Search n) :
    advance (graph c f,mark z) = mark (step c f z) := by
  simp only [advance,frontier_graph, step]
  cases h : candidates c f z with
  | nil => rfl
  | cons e es => exact move_graph c f z e.1 e.2

theorem seed_graph (c f : MatrixI n) (s : Fin n) :
    seed (graph c f) s = mark (initial f s) := by
  simp only [seed,ids_graph,range_map]
  simp [mark,initial,graph,Fin.val_inj]

end Semantics

end FlowMachine

/- Bounded encoding of reachable flow witnesses and compilation of residual search. -/
namespace FlowMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib BoundedMachine
variable {A : Type} [BitstringEncoding A]

section SearchClock
open ScalingFlow Computability
variable {n : ℕ}

def ticks (p : Network × ℕ) := indices p.1
def iterateSearch (p : Network × ℕ) :=
  (ticks p).foldl (fun z _ => advance (p.1,z)) (seed p.1 p.2)

-- A prefix of the residual search is represented by the exact same reachable
-- set and by a complete matrix for each endpoint, including those not yet seen.
theorem fold_discover (c f : MatrixI n) (z : Search n) (xs : List ℕ) :
    xs.foldl (fun w _ => advance (graph c f,w)) (mark z) = mark (discover c f xs.length z) := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, advance_graph, List.length_cons, discover]
    cases h : (candidates c f z).head? with
    | some uv => simpa only [step,h] using ih (extend z uv.1 uv.2)
    | none =>
      have hstop (k : ℕ) : discover c f k z = z := by cases k <;> simp [discover,h]
      simpa only [step,h,hstop] using ih z

theorem unseen (c f : MatrixI n) (z : Search n)
    (h : ∀ w ∉ z.seen, z.witness w = f) (k : ℕ) :
    ∀ w ∉ (discover c f k z).seen, (discover c f k z).witness w = f := by
  induction k generalizing z with
  | zero => exact h
  | succ k ih =>
    simp only [discover]
    split
    · exact h
    · apply ih
      intro w hw
      simp only [extend, Finset.mem_insert, not_or] at hw
      simp [extend, hw.1, h w hw.2]

theorem prefix_fits (c f : MatrixI n) (s : Fin n) (hc : Fits c f) (hk : Skew f) (k : ℕ) :
    let z := discover c f k (initial f s)
    ∀ w, Fits c (z.witness w) ∧ Skew (z.witness w) := by
  intro z w
  by_cases h : w ∈ z.seen
  · have inv := (discover_ok (initial_ok s hc hk) k).2 w h
    exact ⟨inv.1,inv.2.1⟩
  · rw [unseen c f (initial f s) (fun _ _ => rfl) k w h]
    exact ⟨hc,hk⟩

lemma list_bits {α : Type} [BitstringEncoding α] (xs : List α) (k : ℕ)
    (h : ∀ x ∈ xs, (bitEncode x).length ≤ k) :
    (bitEncode xs).length ≤ xs.length * (2*k+1) := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [bitEncode_cons,List.length_append,length_delimit,List.length_cons]
    rw [Nat.succ_mul xs.length (2*k+1)]
    omega

lemma ofFn_bits {α : Type} [BitstringEncoding α] (f : Fin n → α) (k : ℕ)
    (h : ∀ i, (bitEncode (f i)).length ≤ k) :
    (bitEncode (List.ofFn f)).length ≤ n * (2*k+1) := by
  have b := list_bits (List.ofFn f) k (by simpa using h)
  simpa using b

lemma int_bits (v : ℤ) : (bitEncode v).length =
    2 * (encodeNat v.toNat).length + 1 + (encodeNat (-v).toNat).length := by
  change (bitEncode (v.toNat,(-v).toNat)).length = _
  simp [bitEncode_pair,length_delimit,bitEncode_nat_eq]

lemma cell_bits (x : MatrixI n) (i j : Fin n) : (bitEncode (x i j)).length ≤ (bitEncode (grid x)).length := by
  have h := elem_bitEncode_le_list_bitEncode (xs := List.ofFn (x i)) (a := x i j)
    (List.mem_ofFn.mpr ⟨j,rfl⟩)
  exact h.trans (elem_bitEncode_le_list_bitEncode (xs := grid x) (List.mem_ofFn.mpr ⟨i,rfl⟩))

lemma fits_bits {c f : MatrixI n} (hc : Fits c f) (hk : Skew f) (i j : Fin n) :
    (bitEncode (f i j)).length ≤ 3 * (bitEncode (grid c)).length + 1 := by
  have a := encodeNat_length_mono (Int.toNat_le_toNat (hc i j))
  have b := encodeNat_length_mono (Int.toNat_le_toNat (show -(f i j) ≤ c j i by rw [hk i j, neg_neg]; exact hc j i))
  have x := cell_bits c i j
  have y := cell_bits c j i
  rw [int_bits] at x y ⊢
  omega

lemma mark_bound {c : MatrixI n} {z : Search n}
    (h : ∀ w, Fits c (z.witness w) ∧ Skew (z.witness w)) :
    (bitEncode (mark z)).length ≤ 100 * ((bitEncode (grid c)).length + 1)^4 := by
  let L := (bitEncode (grid c)).length
  have hn : n ≤ L := by simpa [grid,L] using list_length_le_bitEncode_length (grid c)
  let bound := n * (2 * (n * (2 * (3*L+1)+1))+1)
  have hg w : (bitEncode (grid (z.witness w))).length ≤ bound :=
    ofFn_bits _ _ (fun i => ofFn_bits _ _ (fun j => fits_bits (h w).1 (h w).2 i j))
  have hw := ofFn_bits _ _ hg
  have hm := ofFn_bits (fun i => decide (i ∈ z.seen)) 1 (fun i => by simp [bitEncode_bool])
  change (bitEncode (_, _)).length ≤ _
  rw [bitEncode_pair, List.length_append, length_delimit]
  apply (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) 1) hw).trans
  dsimp only [bound]
  change _ ≤ 100*(L+1)^4
  calc
    _ ≤ 2 * (L * (2*1+1)) + 1 + L * (2*(L*(2*(L*(2*(3*L+1)+1))+1))+1) := by gcongr
    _ ≤ _ := by ring_nf; omega

def pad (a : A) := (List.replicate 100 true).flatMap fun _ => List.replicate (size1 a ^ 4) true

theorem pad_poly : IsPolyTime (pad (A := A)) :=
  isPolyTime_flatMapCtx (isPolyTime_const (List.replicate 100 true)) (isPolyTime_comp isPolyTime_fst
    (isPolyTime_unaryPowSucc 3))

lemma pad_len (a : A) : (pad a).length = 100 * (size1 a)^4 := by
  have bound (k : ℕ) : ((List.replicate k true).flatMap fun _ => List.replicate (size1 a ^ 4) true).length =
      k * (size1 a)^4 := by
    induction k with
    | zero => simp
    | succ k ih => simp only [List.replicate_succ,List.flatMap_cons,List.length_append,List.length_replicate,ih]; rw [Nat.succ_mul, Nat.add_comm]
  exact bound 100

-- Compute the size guard numerically. Its witness in the machine proof is a
-- polynomial-length unary list; the executable never needs to allocate that list.
def clipSmall {B : Type} [BitstringEncoding B] (a : A) (fallback v : B) :=
  if (bitEncode v).length ≤ 300 * (size1 a)^4 then v else fallback

lemma clipSmall_eq {B : Type} [BitstringEncoding B] (a : A) (fallback v : B) :
    clipSmall a fallback v = clip (pad a) fallback v := by
  have bl (xs : List Bool) : (bitEncode xs).length = 3*xs.length := by
    induction xs with
    | nil => rfl
    | cons b xs ih => simp only [bitEncode_cons,List.length_append,length_delimit,bitEncode_bool,
        List.length_nil,List.length_cons,ih]; omega
  have hp : (bitEncode (pad a)).length = 300*(size1 a)^4 := by rw [bl,pad_len]; ring
  unfold clipSmall clip
  change _ = if (bitEncode v).length + 1 ≤ (bitEncode (pad a)).length + 1 then v else fallback
  rw [hp]
  by_cases h : (bitEncode v).length ≤ 300 * (size1 a)^4
  · rw [if_pos h, if_pos (Nat.succ_le_succ h)]
  · rw [if_neg h, if_neg (fun h' => h (Nat.le_of_succ_le_succ h'))]

def fastFold {B C : Type} [BitstringEncoding B] (init : A → B) (step : (A × B) × C → B)
    (a : A) (ticks : List C) :=
  ticks.foldl (fun b t => clipSmall a (init a) (step ((a,b),t))) (init a)

lemma fastFold_eq {B C : Type} [BitstringEncoding B] (init : A → B) (step : (A × B) × C → B)
    (a : A) (ticks : List C) :
    fastFold init step a ticks = boundedFold init step pad a ticks := by
  simp only [fastFold,boundedFold,clipSmall_eq]

def search (p : Network × ℕ) : Marks :=
  fastFold (fun p : Network × ℕ => seed p.1 p.2)
    (fun q => advance (q.1.1.1,q.1.2)) p (ticks p)

theorem search_poly : IsPolyTime search := by
  have hs : IsPolyTime (fun q : ((Network × ℕ) × Marks) × ℕ => advance (q.1.1.1,q.1.2)) :=
    isPolyTime_comp (isPolyTime_pair (fstP (fstP isPolyTime_fst)) (sndP isPolyTime_fst)) advance_poly
  change IsPolyTime (fun p => search p)
  simp only [search,fastFold_eq]
  exact isPolyTime_comp (isPolyTime_pair (isPolyTime_id (α := Network × ℕ)) (indicesP isPolyTime_fst))
    (boundedFold_poly seed_poly hs pad_poly)

theorem search_graph (c f : MatrixI n) (s : Fin n) (hc : Fits c f) (hk : Skew f) :
    search (graph c f,s.val) = mark (discover c f n (initial f s)) := by
  unfold search
  rw [fastFold_eq,boundedFold_eq]
  · simp only [ticks,ids_graph,seed_graph,fold_discover,List.length_range]
  · intro pre tail x _
    simp only [seed_graph,size1]
    have post := fold_discover c f (initial f s) (pre ++ [x])
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at post
    rw [post]
    have hm := mark_bound (prefix_fits c f s hc hk (pre ++ [x]).length)
    have hlen : (bitEncode (grid c)).length ≤ (bitEncode (graph c f,s.val)).length := by
      simp [graph,bitEncode_pair,length_delimit]
      omega
    have hs := list_length_le_bitEncode_length (pad (graph c f,s.val))
    rw [pad_len] at hs
    exact Nat.succ_le_succ (hm.trans ((Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (by
      simpa [size1] using Nat.succ_le_succ hlen) 4)).trans hs))

end SearchClock

end FlowMachine

/- Compilation of a complete binary-capacity augmentation phase. -/
namespace FlowMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib BoundedMachine
variable {A : Type} [BitstringEncoding A]

section Augmentation
open ScalingFlow
variable {n : ℕ}

abbrev Request := Network × (ℕ × ℕ)
def update (p : Request) : Grid :=
  let z := search (p.1,p.2.1)
  if get false z.1 p.2.2 then get [] z.2 p.2.2 else p.1.2

theorem update_poly : IsPolyTime update := by
  have hs : IsPolyTime (fun p : Request => search (p.1,p.2.1)) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_fst (fstP isPolyTime_snd)) search_poly
  exact ifP (getP false (fstP hs) (sndP isPolyTime_snd))
    (getP [] (sndP hs) (sndP isPolyTime_snd)) (sndP isPolyTime_fst)

def one (c f : MatrixI n) (s t : Fin n) :=
  let z := discover c f n (initial f s)
  if t ∈ z.seen then z.witness t else f

theorem update_graph {c f : MatrixI n} (s t : Fin n) (hc : Fits c f) (hk : Skew f) :
    update (graph c f,s.val,t.val) = grid (one c f s t) := by
  simp only [update,search_graph c f s hc hk]
  simp [mark,BoundedMachine.get,one,apply_ite grid,graph]

theorem one_ok {c f : MatrixI n} {s t : Fin n} (h : Feasible c f s t) :
    Feasible c (one c f s t) s t := by
  unfold one
  dsimp only
  split
  · rename_i seen
    obtain ⟨fits, skew, eqn, _⟩ := (discover_ok (initial_ok s h.1 h.2.1) n).2 t seen
    exact ⟨fits,skew,fun i hi hj => by simp [eqn,delta,hi,hj,h.2.2 i hi hj]⟩
  · exact h

def clock (p : Request) : List Bool :=
  [true] ++ (indices p.1).flatMap fun _ => (indices p.1).map fun _ => true

theorem clock_poly : IsPolyTime clock := by
  have h : IsPolyTime (fun p : Request => (indices p.1).flatMap fun _ => (indices p.1).map fun _ => true) :=
    isPolyTime_flatMapCtx (indicesP isPolyTime_fst)
      (isPolyTime_mapCtx (indicesP (fstP isPolyTime_fst)) (isPolyTime_const true))
  unfold clock
  exact isPolyTime_comp (g := fun p : List Bool × List Bool => p.1 ++ p.2) (isPolyTime_pair (isPolyTime_const [true]) h) isPolyTime_append

lemma clock_len (p : Request) : (clock p).length = fuel p.1.1.length := by
  simp [clock, indices, fuel, List.length_flatMap]

def augment (p : Request) :=
  fastFold (fun q : Request => q.1.2)
    (fun q => update ((q.1.1.1.1,q.1.2),q.1.1.2)) p (clock p)

theorem augment_poly : IsPolyTime augment := by
  have hs : IsPolyTime (fun q : (Request × Grid) × Bool => update ((q.1.1.1.1,q.1.2),q.1.1.2)) :=
    isPolyTime_comp (isPolyTime_pair
      (isPolyTime_pair (fstP (fstP (fstP isPolyTime_fst))) (sndP isPolyTime_fst))
      (sndP (fstP isPolyTime_fst))) update_poly
  change IsPolyTime (fun p => augment p)
  simp only [augment,fastFold_eq]
  exact isPolyTime_comp (isPolyTime_pair (isPolyTime_id (α := Request)) clock_poly)
    (boundedFold_poly (sndP isPolyTime_fst) hs pad_poly)

lemma fold_one (c f : MatrixI n) (s t : Fin n) (xs : List Bool) :
    xs.foldl (fun g _ => one c g s t) f = (run c s t xs.length f).1 := by
  induction xs generalizing f with
  | nil => rfl
  | cons u xs ih =>
    simp only [List.foldl_cons,List.length_cons,run,one]
    split
    · exact ih _
    · rename_i ht
      by_cases e : xs.length = 0
      · simp [List.length_eq_zero_iff.mp e]
      · change xs.foldl (fun g _ => one c g s t) f = f
        rw [ih]
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero e
        simp [hk,run,ht]

lemma fold_one_grid {c f : MatrixI n} {s t : Fin n} (h : Feasible c f s t) (xs : List Bool) :
    xs.foldl (fun g _ => update ((grid c,g),s.val,t.val)) (grid f) =
      grid (xs.foldl (fun g _ => one c g s t) f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons u xs ih =>
    simp only [List.foldl_cons]
    rw [show update ((grid c,grid f),s.val,t.val) = _ from update_graph s t h.1 h.2.1]
    exact ih (one_ok h)

theorem augment_graph {c f : MatrixI n} {s t : Fin n} (hne : s ≠ t) (h : Feasible c f s t) :
    augment (graph c f,s.val,t.val) = grid (run c s t (fuel n) f).1 := by
  unfold augment
  rw [fastFold_eq,boundedFold_eq]
  · change (clock _).foldl (fun g _ => update ((grid c,g),s.val,t.val)) (grid f) = _
    rw [fold_one_grid h,fold_one,clock_len]
    simp [graph,grid]
  · intro pre tail tick _
    change size1 (update ((grid c,pre.foldl (fun g _ => update ((grid c,g),s.val,t.val)) (grid f)),s.val,t.val)) ≤ _
    rw [fold_one_grid h, fold_one]
    have hr := (run_ok hne h pre.length).1
    rw [show update ((grid c,grid (run c s t pre.length f).1),s.val,t.val) = _ from update_graph s t hr.1 hr.2.1]
    have hz := one_ok hr
    let g := one c (run c s t pre.length f).1 s t
    have b := mark_bound (c := c) (z := initial g s) (fun _ => ⟨hz.1,hz.2.1⟩)
    have member : grid g ∈ (mark (initial g s)).2 := by
      exact List.mem_ofFn.mpr ⟨s,rfl⟩
    have small := elem_bitEncode_le_list_bitEncode member
    have pair := bitEncode_pair (mark (initial g s)).1 (mark (initial g s)).2
    have hpacked : (bitEncode (mark (initial g s)).2).length ≤ (bitEncode (mark (initial g s))).length := by
      rw [pair,List.length_append]; omega
    have L : (bitEncode (grid c)).length ≤ (bitEncode (graph c f,s.val,t.val)).length := by
      simp [graph,bitEncode_pair,length_delimit]
      omega
    have large := list_length_le_bitEncode_length (pad (graph c f,s.val,t.val))
    rw [pad_len] at large
    exact Nat.succ_le_succ ((small.trans hpacked).trans (b.trans
      ((Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (by
        simpa [size1] using Nat.succ_le_succ L) 4)).trans large)))

end Augmentation

end FlowMachine

/- Binary capacity scaling on canonical integer lists. -/
namespace IntegerMachine
open FlowMachine BoundedMachine ScalingFlow
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib Computability
abbrev NatGrid := List (List ℕ)
abbrev Terminals := ℕ × ℕ
abbrev Query := NatGrid × Terminals
abbrev Stage := Grid × Terminals

def largest (xs : List ℕ) := xs.foldl max 0
lemma fold_max_mem (xs : List ℕ) (a : ℕ) : xs.foldl max a = a ∨ xs.foldl max a ∈ xs := by
  induction xs generalizing a with
  | nil => exact Or.inl rfl
  | cons b bs ih =>
    obtain h | h := ih (max a b)
    · rcases le_total a b with hab | hba
      · exact Or.inr (List.mem_cons.mpr (Or.inl (h.trans (max_eq_right hab))))
      · exact Or.inl (h.trans (max_eq_left hba))
    · exact Or.inr (List.mem_cons_of_mem _ h)

lemma fold_max_le (xs : List ℕ) (a k : ℕ) :
    xs.foldl max a ≤ k ↔ a ≤ k ∧ ∀ x ∈ xs, x ≤ k := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih => simp [ih, and_assoc]

theorem largest_poly : IsPolyTime largest := by
  have hmax : IsPolyTime (fun p : (Bool × ℕ) × ℕ => max p.1.2 p.2) := by
    have test := isPolyTime_comp (isPolyTime_pair (sndP (isPolyTime_fst (α := Bool × ℕ) (β := ℕ))) isPolyTime_snd) isPolyTime_leNat
    simpa only [max_def,decide_eq_true_eq] using isPolyTime_ite test isPolyTime_snd (sndP isPolyTime_fst)
  have h := isPolyTime_foldlCtx (isPolyTime_const 0) hmax Polynomial.X (by
    intro a done rem
    obtain eq | mem := fold_max_mem done 0
    · change (bitEncode (done.foldl max 0)).length ≤ _
      rw [eq]; exact Nat.zero_le _
    · have b := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem mem)
      exact b.trans (by simp [bitEncode_pair]))
  exact isPolyTime_comp (f := fun xs : List ℕ => (false,xs)) (g := fun p : Bool × List ℕ => p.2.foldl max 0) (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) h

def factors (c : NatGrid) := revPows (encodeNat (largest (c.map largest))).length
theorem factors_poly : IsPolyTime factors :=
  isPolyTime_comp (g := fun k : ℕ => revPows (encodeNat k).length) (isPolyTime_comp (isPolyTime_map largest_poly) largest_poly) isPolyTime_powersDesc

def natGrid {n : ℕ} (c : Capacities n) : NatGrid := List.ofFn fun i => List.ofFn (c i)

lemma bits_size (a : ℕ) : (encodeNat a).length = a.size := by
  apply le_antisymm (encodeNat_length_le_of_lt_two_pow _ _ (Nat.lt_size_self _))
  apply Nat.size_le.mpr
  have h := ofBitsLE_lt_two_pow (encodeNat a)
  rwa [ofBitsLE_encodeNat] at h

lemma factors_grid {n : ℕ} (c : Capacities n) : factors (natGrid c) = revPows (width c) := by
  rw [factors,bits_size]
  congr 1
  let a := largest ((natGrid c).map largest)
  have eq (k : ℕ) : a ≤ k ↔ ∀ i j, c i j ≤ k := by
    simp [a,natGrid,largest,fold_max_le,List.mem_ofFn]
  apply le_antisymm
  · obtain h | h := fold_max_mem ((natGrid c).map largest) 0
    · change a.size ≤ _
      have ha : a = 0 := h
      simp [ha]
    · obtain ⟨r,hr,e⟩ := List.mem_map.mp h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
      obtain z | z := fold_max_mem (List.ofFn (c i)) 0
      · have ha : a = 0 := e.symm.trans z
        change a.size ≤ _
        simp [ha]
      · obtain ⟨j,hej⟩ := List.mem_ofFn.mp z
        have ha : a = c i j := e.symm.trans hej.symm
        change a.size ≤ _
        rw [ha]
        exact (Finset.le_sup (f := fun j => (c i j).size) (Finset.mem_univ j)).trans
          (Finset.le_sup (f := fun i => Finset.univ.sup fun j => (c i j).size) (Finset.mem_univ i))
  · apply Finset.sup_le
    intro i _
    apply Finset.sup_le
    intro j _
    exact Nat.size_le_size ((eq a).mp le_rfl i j)

def divided (p : NatGrid × ℕ) : Grid :=
  p.1.map fun row => row.map fun v => ((v / p.2 : ℕ) : ℤ)

theorem divided_poly : IsPolyTime divided := by
  have cell : IsPolyTime (fun p : ((NatGrid × ℕ) × List ℕ) × ℕ => ((p.2 / p.1.1.2 : ℕ) : ℤ)) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_pair isPolyTime_snd (sndP (fstP isPolyTime_fst)))
      isPolyTime_divNat) isPolyTime_natToInt
  exact isPolyTime_mapCtx isPolyTime_fst (isPolyTime_mapCtx isPolyTime_snd cell)

def twiceGrid (f : Grid) : Grid := f.map fun r => r.map fun v => v+v
theorem twiceGrid_poly : IsPolyTime twiceGrid :=
  isPolyTime_map (isPolyTime_map (addP isPolyTime_id isPolyTime_id))

def stages (p : Query) : List Stage := (factors p.1).map fun d => (divided (p.1,d), p.2)
theorem stages_poly : IsPolyTime stages :=
  isPolyTime_mapCtx (isPolyTime_comp isPolyTime_fst factors_poly)
    (isPolyTime_pair (isPolyTime_comp (isPolyTime_pair (fstP isPolyTime_fst) isPolyTime_snd) divided_poly)
      (sndP isPolyTime_fst))

-- The step-local budget depends only on the current capacity table and terminals.
def phase (f : Grid) (a : Stage) : Grid :=
  clipSmall a [] (augment ((a.1,twiceGrid f),a.2))

theorem phase_poly : IsPolyTime (fun p : Grid × Stage => phase p.1 p.2) := by
  simp only [phase,clipSmall_eq]
  exact isPolyTime_comp (isPolyTime_pair (isPolyTime_pair (isPolyTime_comp isPolyTime_snd pad_poly) (isPolyTime_const []))
    (isPolyTime_comp (isPolyTime_pair
      (isPolyTime_pair (fstP isPolyTime_snd) (isPolyTime_comp isPolyTime_fst twiceGrid_poly))
      (sndP isPolyTime_snd)) augment_poly)) clipP

lemma pad_bits {A : Type} [BitstringEncoding A] (a : A) :
    (bitEncode (pad a)).length ≤ 300*(size1 a)^4 := by
  have h := list_bits (pad a) 1 (fun b _ => by simp [bitEncode_bool])
  rw [pad_len] at h
  exact h.trans_eq (by ring)

theorem phases_poly : IsPolyTime (fun p : Grid × List Stage => p.2.foldl phase p.1) := by
  have hs := isPolyTime_comp (isPolyTime_pair (sndP (isPolyTime_fst (α := Grid × Grid) (β := Stage))) isPolyTime_snd) phase_poly
  refine isPolyTime_foldlCtx isPolyTime_id hs (Polynomial.C 300 * (Polynomial.X + 1)^4 + Polynomial.X) ?_
  intro a done rem
  let L := (bitEncode (a, done ++ rem)).length
  change (bitEncode (done.foldl phase a)).length ≤ _
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_one,Polynomial.eval_X]
  change _ ≤ 300*(L+1)^4+L
  cases done using List.reverseRecOn with
  | nil =>
    have le : (bitEncode a).length ≤ L := by simp [L,bitEncode_pair,length_delimit]; omega
    exact le.trans (Nat.le_add_left _ _)
  | append_singleton xs t =>
    have mem : t ∈ (xs ++ [t]) ++ rem := List.mem_append_left _ (by simp)
    have le := elem_bitEncode_le_list_bitEncode mem
    have le' : (bitEncode ((xs++[t])++rem)).length ≤ L := by simp [L,bitEncode_pair]
    have b := pad_bits t
    rw [List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,phase,clipSmall_eq,clip]
    split_ifs with hh
    · have bv := Nat.le_of_succ_le_succ hh
      exact (bv.trans (b.trans (Nat.mul_le_mul_left 300 (Nat.pow_le_pow_left (Nat.succ_le_succ (le.trans le')) 4)))).trans (Nat.le_add_right _ _)
    · simp [bitEncode_nil]

def zeroGrid (c : NatGrid) : Grid := c.map fun r => r.map fun _ => 0
theorem zero_poly : IsPolyTime zeroGrid := isPolyTime_map (isPolyTime_map (isPolyTime_const (0 : ℤ)))

def integerSolve (p : Query) := (stages p).foldl phase (zeroGrid p.1)
theorem integer_poly : IsPolyTime integerSolve :=
  isPolyTime_comp (g := fun p : Grid × List Stage => p.2.foldl phase p.1) (isPolyTime_pair (isPolyTime_comp (g := zeroGrid) isPolyTime_fst zero_poly) stages_poly) phases_poly


section Correctness
variable {n : ℕ}
def ints (c : Capacities n) : MatrixI n := fun i j => (c i j : ℤ)
def half (c : Capacities n) : Capacities n := fun i j => c i j / 2
def low (c : Capacities n) : Plane n := fun i j => decide (c i j % 2 = 1)

lemma divided_grid (c : Capacities n) (d : ℕ) :
    divided (natGrid c,d) = grid (fun i j => (c i j / d : ℕ)) := by
  simp [divided,natGrid,grid,List.map_ofFn,Function.comp_def]

lemma twice_grid (f : MatrixI n) : twiceGrid (grid f) = grid (twice f) := by
  have eq : twice f = fun i j => f i j + f i j := by funext i j; simp [twice,two_mul]
  simp [eq,twiceGrid,grid,List.map_ofFn,Function.comp_def]

lemma phase_grid (c f : MatrixI n) {s t : Fin n} (hne : s ≠ t) (hf : Feasible c (twice f) s t) :
    phase (grid f) (grid c,s.val,t.val) = grid (run c s t (fuel n) (twice f)).1 := by
  unfold phase
  rw [clipSmall_eq,twice_grid, show augment ((grid c,grid (twice f)),s.val,t.val) = _ from augment_graph hne hf]
  apply if_pos
  have h := (run_ok hne hf (fuel n)).1
  let g := (run c s t (fuel n) (twice f)).1
  have b := mark_bound (c := c) (z := initial g s) (fun _ => ⟨h.1,h.2.1⟩)
  have member : grid g ∈ (mark (initial g s)).2 := List.mem_ofFn.mpr ⟨s,rfl⟩
  have small := elem_bitEncode_le_list_bitEncode member
  have hpacked : (bitEncode (mark (initial g s)).2).length ≤ (bitEncode (mark (initial g s))).length := by
    rw [bitEncode_pair (mark (initial g s)).1 (mark (initial g s)).2,List.length_append]; omega
  have L : (bitEncode (grid c)).length ≤ (bitEncode (grid c,s.val,t.val)).length := by
    simp [bitEncode_pair,length_delimit]; omega
  have large := list_length_le_bitEncode_length (pad (grid c,s.val,t.val))
  rw [pad_len] at large
  exact Nat.succ_le_succ ((small.trans hpacked).trans (b.trans
    ((Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.succ_le_succ L) 4)).trans large)))

lemma revPows_double (k : ℕ) : revPows (k+1) = (revPows k).map (2*·) ++ [1] := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [revPows,pow_succ,Nat.mul_comm] using congrArg (List.cons (2^(k+1))) ih

def schedule (c : Capacities n) (s t : Fin n) (k : ℕ) : List Stage :=
  (revPows k).map fun d => (grid (fun i j => (c i j / d : ℕ)),s.val,t.val)

lemma schedule_succ (c : Capacities n) (s t : Fin n) (k : ℕ) :
    schedule c s t (k+1) = schedule (half c) s t k ++ [(grid (ints c),s.val,t.val)] := by
  simp [schedule,revPows_double,List.map_map,Function.comp_def,half,Nat.div_div_eq_div_mul]
  rfl

lemma lift_ints (c : Capacities n) : liftCap (ints (half c)) (low c) = ints c := by
  funext i j
  simp only [liftCap,ints,half,low,bit,decide_eq_true_eq]
  split <;> omega

lemma zero_natGrid (c : Capacities n) : zeroGrid (natGrid c) = grid (fun _ _ : Fin n => 0) := by
  simp [zeroGrid,natGrid,grid,List.map_ofFn,Function.comp_def]

theorem schedule_spec (k : ℕ) (c : Capacities n) {s t : Fin n} (hne : s ≠ t)
    (bound : ∀ i j, c i j < 2^k) :
    (schedule c s t k).foldl phase (grid (fun _ _ : Fin n => 0)) = grid (solve s t (planes k c)).flow := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    have hb i j : half c i j < 2^k := by
      have h := bound i j
      rw [pow_succ] at h
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr h
    rw [schedule_succ,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil]
    rw [ih (half c) hb]
    let prev := solve s t (planes k (half c))
    obtain ⟨he,feas,_⟩ := solve_ok hne (planes k (half c))
    have eqcap : prev.cap = ints (half c) := he.trans (capacity_planes k (half c) hb)
    have lift : liftCap prev.cap (low c) = ints c := by rw [eqcap,lift_ints]
    have hf : Feasible (ints c) (twice prev.flow) s t := lift ▸ lift_feasible feas (low c)
    change phase (grid prev.flow) (grid (ints c),s.val,t.val) =
      grid (run (liftCap prev.cap (low c)) s t (fuel n) (twice prev.flow)).1
    rw [lift]
    exact phase_grid _ _ hne hf

theorem integer_spec (c : Capacities n) {s t : Fin n} (hne : s ≠ t) :
    integerSolve (natGrid c,s.val,t.val) = grid (maxFlow c s t).flow := by
  have sched : stages (natGrid c,s.val,t.val) = schedule c s t (width c) := by
    simp [stages,factors_grid,schedule,divided_grid]
  rw [integerSolve,sched,zero_natGrid]
  apply schedule_spec _ _ hne
  intro i j
  apply Nat.size_le.mp
  exact (Finset.le_sup (f := fun j => (c i j).size) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun i => Finset.univ.sup fun j => (c i j).size) (Finset.mem_univ i))

end Correctness

end IntegerMachine

/- The finite-machine solver for the pinned fixed-coverage recovery target. -/
namespace RecoveryMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine FlowMachine IntegerMachine CapacityCost FixedCoverage Transportation

def posSum (xs : List ℤ) := (xs.map Int.toNat).sum
def negSum (xs : List ℤ) := (xs.map fun z => (-z).toNat).sum

lemma signed_sum (xs : List ℤ) : xs.sum = (posSum xs : ℤ) - (negSum xs : ℤ) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change a + xs.sum = ((a.toNat + posSum xs : ℕ) : ℤ) - (((-a).toNat + negSum xs : ℕ) : ℤ)
    rw [ih]; omega

theorem intSum_poly : IsPolyTime (fun xs : List ℤ => xs.sum) := by
  have he : (fun xs : List ℤ => xs.sum) = fun xs => (posSum xs : ℤ) - (negSum xs : ℤ) := funext signed_sum
  rw [he]
  exact isPolyTime_comp (isPolyTime_pair
    (isPolyTime_comp (isPolyTime_map isPolyTime_intToNat) isPolyTime_listSum)
    (isPolyTime_comp (isPolyTime_map isPolyTime_intNegToNat) isPolyTime_listSum)) isPolyTime_intFromPair

def scaled (d : ℕ) (q : ℚ) : ℤ := q.num * (d / q.den : ℕ)
lemma scaled_eq {d : ℕ} {q : ℚ} (h : q.den ∣ d) : (scaled d q : ℚ) = d * q := by
  have hd : ((d / q.den : ℕ) : ℚ) * q.den = d := by exact_mod_cast Nat.div_mul_cancel h
  have hn : (q.num : ℚ) = q * q.den := (div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp (Rat.num_div_den q)
  simp only [scaled, Int.cast_mul, Int.cast_natCast]
  rw [hn,← hd]
  ring

theorem ratSum_poly : IsPolyTime (fun xs : List ℚ => xs.sum) := by
  have scale : IsPolyTime (fun p : List ℚ × ℚ => scaled (denList p.1) p.2) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
      (isPolyTime_comp (isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_fst denList_poly)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen)) isPolyTime_divNat) isPolyTime_natToInt)) isPolyTime_mulInt
  have h := isPolyTime_comp (isPolyTime_pair
    (isPolyTime_comp (isPolyTime_mapCtx (isPolyTime_id (α := List ℚ)) scale) intSum_poly)
    denList_poly) isPolyTime_divIntRat
  convert h using 1
  funext xs
  let d := denList xs
  have positive : 0 < d := by
    unfold d denList
    exact List.prod_pos (fun b hb => by obtain ⟨q,_,rfl⟩ := List.mem_map.mp hb; exact q.den_pos)
  symm
  apply (div_eq_iff (by exact_mod_cast positive.ne' : (d : ℚ) ≠ 0)).mpr
  change (((xs.map (scaled d)).sum : ℤ) : ℚ) = xs.sum * d
  rw [Int.cast_list_sum, List.map_map]
  calc
    _ = (xs.map (fun q => (d:ℚ) * q)).sum := by
      congr 1
      apply List.map_congr_left
      intro q hq
      apply scaled_eq
      exact List.dvd_prod (List.mem_map_of_mem hq : q.den ∈ xs.map Rat.den)
    _ = _ := by
      have sumlaw (ds : ℚ) (l : List ℚ) : (l.map (fun q => ds*q)).sum = l.sum * ds := by
        induction l with
        | nil => simp
        | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; ring
      exact sumlaw _ _

def realRow (b : Transport) (i j : ℕ) : ℚ :=
  if BoundedMachine.get false (BoundedMachine.get [] b.2.2 i) j then BoundedMachine.get 0 b.1 i else 0

def dummyCol (p : ℚ × ℚ) := p.2 - max 0 p.1
def zeros {A : Type} (xs : List A) := xs.map fun _ => (0:ℚ)

-- Label order follows Transportation.labels: source, extra row, real rows, sink, columns.
def table (b : Transport) : List (List ℚ) :=
  let zL := [(0:ℚ),0] ++ zeros b.1
  let zR := zeros b.2.1
  let left := zL ++ [0]
  let src := ([0, (b.2.1.map Prod.snd).sum - b.1.sum] ++ b.1) ++ ([0] ++ zR)
  let extra := left ++ b.2.1.map dummyCol
  let real := (List.range b.1.length).map fun i =>
    left ++ (List.range b.2.1.length).map (realRow b i)
  let sink := left ++ zR
  let cols := b.2.1.map fun p => (zL ++ [p.2]) ++ zR
  ([src,extra] ++ real) ++ ([sink] ++ cols)

def rowLabel (i : ℕ) := i + 2
def sinkLabel (b : Transport) := b.1.length + 2
def colLabel (b : Transport) (j : ℕ) := b.1.length + 3 + j

def result (b : Transport) : Rows :=
  let c := table b
  let f := integerSolve (integerTable c,0,sinkLabel b)
  let q := fractionalTable (denTable c,f)
  (List.range b.1.length).map fun i => (List.range b.2.1.length).map fun j =>
    BoundedMachine.get 0 (BoundedMachine.get [] q (rowLabel i)) (colLabel b j)

section Machines
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
private theorem appP {f g : A → List B} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a => f a ++ g a) := isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_append
private theorem zerosP {f : A → List B} (hf : IsPolyTime f) : IsPolyTime (fun a => zeros (f a)) :=
  isPolyTime_mapCtx hf (isPolyTime_const 0)
private theorem pairListP {f g : A → B} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a => [f a,g a]) := appP (singletonP hf) (singletonP hg)
private theorem plusP {f g : A → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a => f a + g a) := isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_addNat

theorem table_poly : IsPolyTime table := by
  have hW : IsPolyTime (fun b : Transport => b.1) := isPolyTime_fst
  have hB : IsPolyTime (fun b : Transport => b.2.1) := fstP isPolyTime_snd
  have l := appP (isPolyTime_const [(0:ℚ),0]) (zerosP hW)
  have left := appP l (isPolyTime_const [(0:ℚ)])
  have right := zerosP hB
  have hi := isPolyTime_mapCtx hB (sndP isPolyTime_snd)
  have extra := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp hi ratSum_poly)
    (isPolyTime_comp hW ratSum_poly)) isPolyTime_subRat
  have src := appP (appP (pairListP (isPolyTime_const (0:ℚ)) extra) hW)
    (appP (isPolyTime_const [(0:ℚ)]) right)
  have hmax : IsPolyTime (fun p : ℚ × ℚ => max 0 p.1) := by
    have test := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (0:ℚ))
      (isPolyTime_fst (α := ℚ) (β := ℚ))) isPolyTime_leRat
    simpa only [max_def,decide_eq_true_eq] using isPolyTime_ite test isPolyTime_fst (isPolyTime_const (0:ℚ))
  have dummy : IsPolyTime dummyCol := isPolyTime_comp (g := fun p : ℚ × ℚ => p.1-p.2) (isPolyTime_pair isPolyTime_snd hmax) isPolyTime_subRat
  have hx := appP left (isPolyTime_comp hB (isPolyTime_map dummy))
  have hp : IsPolyTime (fun p : (Transport × ℕ) × ℕ => p.1.1) := fstP isPolyTime_fst
  have i := sndP (isPolyTime_fst (α := Transport × ℕ) (β := ℕ))
  have j := isPolyTime_snd (α := Transport × ℕ) (β := ℕ)
  have val : IsPolyTime (fun p : (Transport × ℕ) × ℕ => realRow p.1.1 p.1.2 p.2) :=
    ifP (getP false (getP [] (sndP (sndP hp)) i) j) (getP 0 (fstP hp) i) (isPolyTime_const 0)
  have real := isPolyTime_mapCtx (idsP hW) (appP (isPolyTime_comp isPolyTime_fst left)
    (isPolyTime_mapCtx (idsP (isPolyTime_comp isPolyTime_fst hB)) val))
  have cols := isPolyTime_mapCtx hB (appP (appP (isPolyTime_comp isPolyTime_fst l)
    (singletonP (sndP isPolyTime_snd))) (isPolyTime_comp isPolyTime_fst right))
  exact appP (appP (pairListP src hx) real) (appP (singletonP (appP left right)) cols)

theorem result_poly : IsPolyTime result := by
  have hN : IsPolyTime (fun b : Transport => b.1.length) := lenP isPolyTime_fst
  have f := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp table_poly integerTable_poly)
    (isPolyTime_pair (isPolyTime_const 0) (plusP hN (isPolyTime_const 2)))) integer_poly
  have q := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp table_poly denTable_poly) f) fractionalTable_poly
  have parent : IsPolyTime (fun p : (Transport × ℕ) × ℕ => p.1.1) := fstP isPolyTime_fst
  have i := plusP (sndP (isPolyTime_fst (α := Transport × ℕ) (β := ℕ))) (isPolyTime_const 2)
  have j := plusP (plusP (isPolyTime_comp parent hN) (isPolyTime_const 3)) isPolyTime_snd
  exact isPolyTime_mapCtx (idsP isPolyTime_fst) (isPolyTime_mapCtx (idsP (fstP (sndP isPolyTime_fst)))
    (getP 0 (getP [] (isPolyTime_comp parent q) i) j))

end Machines

section Serialization
variable {n m : ℕ}
abbrev Node (b : Transport) := Vertex (b.1.length+1) b.2.1.length
def cap (b : Transport) (v w : Node b) := arcs (supply b) (upper b) (hi b) v w
def capacityMatrix (b : Transport) : RationalFlow.QMat ((b.1.length+2)+(b.2.1.length+1)) :=
  fun i j => cap b (labels.symm i) (labels.symm j)
def enumerate {α : Type} (f : Vertex (n+1) m → α) := List.ofFn fun i => f (labels.symm i)

lemma enumerate_eq {α : Type} (f : Vertex (n+1) m → α) :
    enumerate f = ([f src,f (row 0)] ++ (List.ofFn fun i : Fin n => f (row i.succ))) ++
      ([f sink] ++ (List.ofFn fun j : Fin m => f (col j))) := by
  unfold enumerate
  rw [List.ofFn_add]
  change (List.ofFn fun i : Fin (n+2) => f (labels.symm (Fin.castAdd (m+1) i))) ++
    (List.ofFn fun j : Fin (m+1) => f (labels.symm (Fin.natAdd (n+2) j))) = _
  simp only [List.ofFn_succ]
  simp [labels]
  exact congrArg (fun x => f (Sum.inl x)) (finSuccEquiv_succ (0 : Fin (n+1)))

lemma ofFn_lookup {α β : Type} (xs : List α) (d : α) (h : α → β) :
    (List.ofFn fun i : Fin xs.length => h (BoundedMachine.get d xs i)) = xs.map h := by
  apply List.ext_getElem <;> simp [BoundedMachine.get]

lemma ofFn_zeros {α : Type} (xs : List α) :
    (List.ofFn fun _ : Fin xs.length => (0:ℚ)) = zeros xs := by
  apply List.ext_getElem <;> simp [zeros]

lemma weights (b : Transport) : List.ofFn (weight b) = b.1 := by
  change (List.ofFn fun i : Fin b.1.length => b.1[i.val]?.getD 0) = _
  apply List.ext_getElem <;> simp
lemma highs (b : Transport) : List.ofFn (hi b) = b.2.1.map Prod.snd := by
  exact ofFn_lookup _ (0,0) Prod.snd
lemma extras (b : Transport) : (List.ofFn fun j => hi b j - max 0 (lo b j)) = b.2.1.map dummyCol :=
  ofFn_lookup _ (0,0) dummyCol

lemma table_matrix (b : Transport) : table b = List.ofFn fun i => List.ofFn (capacityMatrix b i) := by
  change table b = enumerate (fun v : Node b => enumerate (cap b v))
  rw [enumerate_eq]
  simp only [enumerate_eq,cap,arcs,supply,upper,Fin.cons_zero,Fin.cons_succ,ofFn_zeros,extras,
    weights,highs,← List.sum_ofFn]
  unfold table
  simp only [range_map]
  simp [realRow,edge,weight,hi,BoundedMachine.get,zeros,List.append_assoc]
  apply List.ext_getElem <;> simp

lemma labels_source (b : Transport) : ((labels (src : Node b)).val) = 0 := by simp [labels]
lemma labels_sink (b : Transport) : ((labels (sink : Node b)).val) = sinkLabel b := by simp [labels,sinkLabel]
lemma labels_row (b : Transport) (i : Fin b.1.length) :
    (labels (row i.succ : Node b)).val = rowLabel i := by simp [labels,rowLabel]
lemma labels_col (b : Transport) (j : Fin b.2.1.length) :
    (labels (col j : Node b)).val = colLabel b j := by simp [labels,colLabel]; omega

lemma frac_cell (d : ℕ) (f : ScalingFlow.MatrixI n) (i j : Fin n) :
    BoundedMachine.get 0 (BoundedMachine.get [] (fractionalTable (d,grid f)) i.val) j.val =
      (f i j : ℚ) / d := by
  simp [fractionalTable,grid,List.map_ofFn,Function.comp_def,BoundedMachine.get]

theorem result_eq (b : Transport) : result b = transport b := by
  let c := capacityMatrix b
  let s := labels (src : Node b)
  let t := labels (sink : Node b)
  have hne : s ≠ t := labels.injective.ne (by simp)
  have tab : table b = List.ofFn fun i => List.ofFn (c i) := table_matrix b
  have intEq : integerTable (table b) = natGrid (RationalFlow.counts c) := by
    rw [tab,integerTable_matrix]; rfl
  have denEq : denTable (table b) = RationalFlow.denom c := by rw [tab,denTable_matrix]
  have flowEq : integerSolve (integerTable (table b),0,sinkLabel b) =
      grid (ScalingFlow.maxFlow (RationalFlow.counts c) s t).flow := by
    rw [intEq,← labels_source b,← labels_sink b]
    exact integer_spec _ hne
  unfold result
  dsimp only
  rw [flowEq,denEq]
  simp only [range_map]
  unfold transport
  congr 1
  funext i
  congr 1
  funext j
  rw [← labels_row b i,← labels_col b j]
  rw [frac_cell]
  rfl

end Serialization

/-- Exact, unconditional match to the fixed-coverage recovery step on the pinned board. -/
theorem recovery : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1.H2 := by
  apply board_of_machine
  rw [← show result = transport from funext result_eq]
  exact result_poly


end RecoveryMachine

theorem OMA.solution : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1.H2 :=
  RecoveryMachine.recovery
