import OMAReductions.R_ComplexityTheory_P_ne_NP_R5
import Mathlib

/-!
# Streaming MCSP[s(n)] under P = NP (`R5.H1`)

This file proves that `P = NP` implies the existence of a uniform one-pass polynomial-time
streaming algorithm for truth-table `MCSP[s(n)]` (fan-in-2 NAND circuits) with `poly(s(n))` state:

1. `streaming_mcsp_of_P_eq_NP`: Generic theorem for any threshold `s : ℕ → ℕ` satisfying
   `∀ n, 1 ≤ s n ∧ s n ≤ 2 ^ n`, `∃ p₀ : Polynomial ℕ, ∀ n, n ≤ p₀.eval (s n)`, and
   `IsPolyTime (fun p : ℕ × List Bool => decide (p.2.length < s p.1))`.
2. `r5_h1_nat_sqrt`: Unconditional instantiation for `s(n) = 2 ^ Nat.sqrt n` (zero extra
   hypotheses, strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`).
3. `r5_h1_ceil_real_of_threshold_poly`: Conditional bridge yielding the exact `H1` statement of
   PR #167253 (`s(n) = Nat.ceil ((2 : ℝ) ^ Real.sqrt n)`) from a single poly-time threshold
   predicate for `Nat.ceil ((2 : ℝ) ^ Real.sqrt n)` (isolating the effective transcendence /
   Baker–Wüstholz irrationality-measure dependency for `2^√n`).
-/

open BitstringEncoding Computability ComplexityTheory StateTransition Turing

namespace R5H1

/- ## Section 1: `FinTM2` Subroutine Embedding and Composition Engine -/

section TM2Engine

lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) where
  steps := hrest.steps + 1
  evals_in_steps := by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[hrest.steps] (f a) = c
    rw [hstep]
    exact hrest.evals_in_steps
  steps_le_m := Nat.add_le_add_right hrest.steps_le_m 1

def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

def evalsToInTime_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m n : ℕ}
    (h1 : EvalsToInTime f a (some b) m) (h2 : EvalsToInTime f b c n) :
    EvalsToInTime f a c (m + n) :=
  evalsToInTime_mono (h1.trans _ _ _ _ _ _ h2) (by omega)

lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_bind_none f n

def stmtMaxPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPushes q
  | .peek _ _ q => stmtMaxPushes q
  | .pop _ _ q => stmtMaxPushes q
  | .load _ q => stmtMaxPushes q
  | .branch _ q₁ q₂ => max (stmtMaxPushes q₁) (stmtMaxPushes q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih v (Function.update S k' (f v :: S k'))
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_cons] at h1; omega
      · simp only [Function.update_of_ne hk] at h1; omega
  | peek k' f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v (S k').head?) S
  | pop k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_tail] at h1; omega
      · simp only [Function.update_of_ne hk] at h1; omega
  | load f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, stmtMaxPushes]
      cases f v
      · simp only [cond_false]; have := ih₂ v S; omega
      · simp only [cond_true]; have := ih₁ v S; omega
  | goto f => simp [TM2.stepAux, stmtMaxPushes]
  | halt => simp [TM2.stepAux, stmtMaxPushes]

def tmMaxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtMaxPushes (tm.m l)

lemma stmtMaxPushes_le_tmMaxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ tmMaxPushes tm := by
  unfold tmMaxPushes
  exact Finset.le_sup (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)

lemma iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * tmMaxPushes tm
  | 0, c, c', h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h; simp
  | steps + 1, ⟨cl, cv, cs⟩, c', h => by
      rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[steps] (tm.step ⟨cl, cv, cs⟩) = some c' at h
      cases cl with
      | none =>
          have hstep : tm.step ⟨none, cv, cs⟩ = none := rfl
          rw [hstep, iterate_bind_none] at h; nomatch h
      | some l =>
          have hstep : tm.step ⟨some l, cv, cs⟩ = some (TM2.stepAux (tm.m l) cv cs) := rfl
          rw [hstep] at h
          have hih := iterate_step_stk_length_le tm k steps (TM2.stepAux (tm.m l) cv cs) c' h
          have hone := stepAux_stk_length_le (tm.m l) cv cs k
          have hmax := stmtMaxPushes_le_tmMaxPushes tm l
          calc (c'.stk k).length
              ≤ ((TM2.stepAux (tm.m l) cv cs).stk k).length + steps * tmMaxPushes tm := hih
            _ ≤ (cs k).length + stmtMaxPushes (tm.m l) + steps * tmMaxPushes tm :=
                Nat.add_le_add_right hone _
            _ ≤ (cs k).length + tmMaxPushes tm + steps * tmMaxPushes tm :=
                Nat.add_le_add_right (Nat.add_le_add_left hmax _) _
            _ = (cs k).length + (steps + 1) * tmMaxPushes tm := by rw [Nat.succ_mul]; omega

private lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList; dsimp only; split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

noncomputable def outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + h.time * Polynomial.C (tmMaxPushes h.tm)

lemma output_length_le_outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ (outputPoly h).eval (eα a).length := by
  have hout := h.outputsFun a
  have hlen := iterate_step_stk_length_le h.tm h.tm.k₁ hout.steps
    (initList h.tm (List.map h.inputAlphabet.invFun (eα a)))
    (haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a))))
    hout.evals_in_steps
  have hhalt : ((haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a)))).stk h.tm.k₁).length =
      (eβ (f a)).length := by simp [haltList]
  have hinit : ((initList h.tm (List.map h.inputAlphabet.invFun (eα a))).stk h.tm.k₁).length ≤
      (eα a).length := by
    simpa using initList_stk_length_le h.tm (List.map h.inputAlphabet.invFun (eα a)) h.tm.k₁
  rw [hhalt] at hlen
  have hmul : hout.steps * tmMaxPushes h.tm ≤ h.time.eval (eα a).length * tmMaxPushes h.tm :=
    Nat.mul_le_mul_right _ hout.steps_le_m
  simp only [outputPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

/- ### Universal Subroutine Frame Theorem -/

section SubroutineEmbedding

variable {K_H Λ_H σ_H : Type} {Γ_H : K_H → Type}

def mkStk {M : FinTM2} (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    ∀ k : K_H ⊕ M.K, List (Sum.elim Γ_H M.Γ k)
  | .inl k => S_H k
  | .inr k => S_M k

lemma update_mkStk_inl [DecidableEq K_H] {M : FinTM2}
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k))
    (k : K_H) (l : List (Γ_H k)) :
    Function.update (mkStk S_H S_M) (Sum.inl k) l =
      mkStk (Function.update S_H k l) S_M := by
  funext x
  cases x with
  | inl k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, Function.update]
      · simp [mkStk, Function.update, h]
  | inr k' => simp [mkStk, Function.update]

lemma update_mkStk_inr [DecidableEq K_H] {M : FinTM2}
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k))
    (k : M.K) (l : List (M.Γ k)) :
    Function.update (mkStk S_H S_M) (Sum.inr k) l =
      mkStk S_H (Function.update S_M k l) := by
  funext x
  cases x with
  | inl k' => simp [mkStk, Function.update]
  | inr k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, Function.update]
      · simp [mkStk, Function.update, h]

def embedStmt {M : FinTM2} (retLabel : σ_H → Λ_H) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ)
  | .push k f q => .push (.inr k) (fun s => f s.2) (embedStmt retLabel q)
  | .peek k f q => .peek (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .pop k f q => .pop (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .load f q => .load (fun s => (s.1, f s.2)) (embedStmt retLabel q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (embedStmt retLabel q₁) (embedStmt retLabel q₂)
  | .goto f => .goto (fun s => .inr (f s.2))
  | .halt => .goto (fun s => .inl (retLabel s.1))

lemma stepAux_embedStmt [DecidableEq K_H] {M : FinTM2} (retLabel : σ_H → Λ_H)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v_H : σ_H) (v_M : M.σ)
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    let r := TM2.stepAux q v_M S_M
    TM2.stepAux (embedStmt (Γ_H := Γ_H) retLabel q) (v_H, v_M) (mkStk S_H S_M) =
      ⟨some (r.l.elim (Sum.inl (retLabel v_H)) Sum.inr), (v_H, r.var), mkStk S_H r.stk⟩ := by
  induction q generalizing v_M S_M with
  | push k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih v_M (Function.update S_M k (f v_M :: S_M k))
  | peek k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      exact ih (f v_M (S_M k).head?) S_M
  | pop k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih (f v_M (S_M k).head?) (Function.update S_M k (S_M k).tail)
  | load f q ih =>
      simp only [embedStmt, TM2.stepAux]
      exact ih (f v_M) S_M
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedStmt, TM2.stepAux]
      cases f v_M
      · exact ih₂ v_M S_M
      · exact ih₁ v_M S_M
  | goto f => simp [embedStmt, TM2.stepAux]
  | halt => simp [embedStmt, TM2.stepAux]

lemma iterate_step_embed [DecidableEq K_H] {M : FinTM2}
    (retLabel : σ_H → Λ_H)
    (m_host : Λ_H ⊕ M.Λ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ))
    (hm : ∀ l : M.Λ, m_host (.inr l) = embedStmt (Γ_H := Γ_H) retLabel (M.m l))
    (v_H : σ_H) (S_H : ∀ k : K_H, List (Γ_H k)) :
    ∀ (steps : ℕ) (l : M.Λ) (v_M v_M' : M.σ) (S_M S_M' : ∀ k : M.K, List (M.Γ k)),
      (flip bind M.step)^[steps] (some ⟨some l, v_M, S_M⟩) = some ⟨none, v_M', S_M'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩) =
        some ⟨some (.inl (retLabel v_H)), (v_H, v_M'), mkStk S_H S_M'⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v_M v_M' S_M S_M' h
      simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v_M v_M' S_M S_M' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M.step)^[steps] (M.step ⟨some l, v_M, S_M⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩) = _
      have hMstep : M.step ⟨some l, v_M, S_M⟩ = some (TM2.stepAux (M.m l) v_M S_M) := rfl
      have hHstep : TM2.step m_host ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩ =
          some (TM2.stepAux (embedStmt (Γ_H := Γ_H) retLabel (M.m l)) (v_H, v_M) (mkStk S_H S_M)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedStmt (Γ_H := Γ_H) retLabel (M.m l) v_H v_M S_H S_M]
      rcases hr : TM2.stepAux (M.m l) v_M S_M with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M.step)^[steps'] (M.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' =>
          exact ih l' rv v_M' rs S_M' h

def evalsToInTime_embed [DecidableEq K_H] {M : FinTM2}
    (retLabel : σ_H → Λ_H)
    (m_host : Λ_H ⊕ M.Λ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ))
    (hm : ∀ l : M.Λ, m_host (.inr l) = embedStmt (Γ_H := Γ_H) retLabel (M.m l))
    (v_H : σ_H) (S_H : ∀ k : K_H, List (Γ_H k))
    {l : M.Λ} {v_M v_M' : M.σ} {S_M S_M' : ∀ k : M.K, List (M.Γ k)} {t : ℕ}
    (h : EvalsToInTime M.step ⟨some l, v_M, S_M⟩ (some ⟨none, v_M', S_M'⟩) t) :
    EvalsToInTime (TM2.step m_host)
      ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩
      (some ⟨some (.inl (retLabel v_H)), (v_H, v_M'), mkStk S_H S_M'⟩) t where
  steps := h.steps
  evals_in_steps :=
    iterate_step_embed retLabel m_host hm v_H S_H h.steps l v_M v_M' S_M S_M' h.evals_in_steps
  steps_le_m := h.steps_le_m

end SubroutineEmbedding

/- ### Composition for `Bool`-Alphabet Machines (`IsPolyTime`) -/

section Composition

private inductive CompStack (K₁ K₂ : Type)
  | scratch : CompStack K₁ K₂
  | left : K₁ → CompStack K₁ K₂
  | right : K₂ → CompStack K₁ K₂
  deriving DecidableEq

private inductive CompLabel (Λ₁ Λ₂ : Type)
  | rev1 : CompLabel Λ₁ Λ₂
  | rev2 : CompLabel Λ₁ Λ₂
  | done : CompLabel Λ₁ Λ₂
  | left : Λ₁ → CompLabel Λ₁ Λ₂
  | right : Λ₂ → CompLabel Λ₁ Λ₂

private def CompΓ (M₁ M₂ : FinTM2) : CompStack M₁.K M₂.K → Type
  | .scratch => Bool
  | .left k₁ => M₁.Γ k₁
  | .right k₂ => M₂.Γ k₂

private def embedLeft {M₁ M₂ : FinTM2} :
    TM2.Stmt M₁.Γ M₁.Λ M₁.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.left k) (fun s => f s.2.1) (embedLeft q)
  | .peek k f q => .peek (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .pop k f q => .pop (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (embedLeft q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (embedLeft q₁) (embedLeft q₂)
  | .goto f => .goto (fun s => .left (f s.2.1))
  | .halt => .goto (fun _ => .rev1)

private def embedRight {M₁ M₂ : FinTM2} :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.right k) (fun s => f s.2.2) (embedRight q)
  | .peek k f q => .peek (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .pop k f q => .pop (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (embedRight q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2) (embedRight q₁) (embedRight q₂)
  | .goto f => .goto (fun s => .right (f s.2.2))
  | .halt => .goto (fun _ => .done)

private def mkCompStk {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k : CompStack M₁.K M₂.K, List (CompΓ M₁ M₂ k)
  | .scratch => scr
  | .left k₁ => S₁ k₁
  | .right k₂ => S₂ k₂

private lemma update_mkCompStk_left {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₁.K) (l : List (M₁.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) (.left k) l =
      mkCompStk scr (Function.update S₁ k l) S₂ := by
  funext x; cases x with
  | scratch => simp [mkCompStk, Function.update]; rfl
  | left k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, Function.update]; rfl
      · simp [mkCompStk, Function.update, h]; rfl
  | right k' => simp [mkCompStk, Function.update]; rfl

private lemma update_mkCompStk_right {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₂.K) (l : List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) (.right k) l =
      mkCompStk scr S₁ (Function.update S₂ k l) := by
  funext x; cases x with
  | scratch => simp [mkCompStk, Function.update]; rfl
  | left k' => simp [mkCompStk, Function.update]; rfl
  | right k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, Function.update]; rfl
      · simp [mkCompStk, Function.update, h]; rfl

private lemma update_mkCompStk_scratch {M₁ M₂ : FinTM2}
    (scr scr' : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) .scratch scr' = mkCompStk scr' S₁ S₂ := by
  funext x; cases x <;> (simp [mkCompStk, Function.update]; rfl)

private lemma stepAux_embedLeft {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₁ S₁
    TM2.stepAux (embedLeft (M₂ := M₂) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .rev1 .left), (vo, r.var, v₂), mkCompStk scr r.stk S₂⟩ := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_left]
      exact ih v₁ (Function.update S₁ k (f v₁ :: S₁ k))
  | peek k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]; exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_left]
      exact ih (f v₁ (S₁ k).head?) (Function.update S₁ k (S₁ k).tail)
  | load f q ih => simp only [embedLeft, TM2.stepAux]; exact ih (f v₁) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedLeft, TM2.stepAux]; cases f v₁
      · exact ih₂ v₁ S₁
      · exact ih₁ v₁ S₁
  | goto f => simp [embedLeft, TM2.stepAux]
  | halt => simp [embedLeft, TM2.stepAux]

private lemma stepAux_embedRight {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₂ S₂
    TM2.stepAux (embedRight (M₁ := M₁) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .done .right), (vo, v₁, r.var), mkCompStk scr S₁ r.stk⟩ := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_right]
      exact ih v₂ (Function.update S₂ k (f v₂ :: S₂ k))
  | peek k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]; exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_right]
      exact ih (f v₂ (S₂ k).head?) (Function.update S₂ k (S₂ k).tail)
  | load f q ih => simp only [embedRight, TM2.stepAux]; exact ih (f v₂) S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedRight, TM2.stepAux]; cases f v₂
      · exact ih₂ v₂ S₂
      · exact ih₁ v₂ S₂
  | goto f => simp [embedRight, TM2.stepAux]
  | halt => simp [embedRight, TM2.stepAux]

private lemma iterate_step_embedLeft {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₁.Λ, m_host (.left l) = embedLeft (M₂ := M₂) (M₁.m l)) :
    ∀ (steps : ℕ) (l : M₁.Λ) (v₁ v₁' : M₁.σ) (S₁ S₁' : ∀ k, List (M₁.Γ k)),
      (flip bind M₁.step)^[steps] (some ⟨some l, v₁, S₁⟩) = some ⟨none, v₁', S₁'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.left l), (none, v₁, M₂.initialState),
            mkCompStk [] S₁ (fun _ => [])⟩) =
        some ⟨some .rev1, (none, v₁', M₂.initialState),
          mkCompStk [] S₁' (fun _ => [])⟩ := by
  intro steps; induction steps with
  | zero => intro l v₁ v₁' S₁ S₁' h; simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v₁ v₁' S₁ S₁' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₁.step)^[steps] (M₁.step ⟨some l, v₁, S₁⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩) = _
      have hMstep : M₁.step ⟨some l, v₁, S₁⟩ = some (TM2.stepAux (M₁.m l) v₁ S₁) := rfl
      have hHstep : TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩ =
          some (TM2.stepAux (embedLeft (M₂ := M₂) (M₁.m l))
            (none, v₁, M₂.initialState) (mkCompStk [] S₁ (fun _ => []))) := by
        simp [TM2.step, hm]
      rw [hMstep] at h; rw [hHstep, stepAux_embedLeft]
      rcases hr : TM2.stepAux (M₁.m l) v₁ S₁ with ⟨rl, rv, rs⟩; rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero => simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢; rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M₁.step)^[steps'] (M₁.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₁.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v₁' rs S₁' h

private lemma iterate_step_embedRight {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₂.Λ, m_host (.right l) = embedRight (M₁ := M₁) (M₂.m l)) :
    ∀ (steps : ℕ) (l : M₂.Λ) (v₂ v₂' : M₂.σ) (S₂ S₂' : ∀ k, List (M₂.Γ k)),
      (flip bind M₂.step)^[steps] (some ⟨some l, v₂, S₂⟩) = some ⟨none, v₂', S₂'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.right l), (none, M₁.initialState, v₂),
            mkCompStk [] (fun _ => []) S₂⟩) =
        some ⟨some .done, (none, M₁.initialState, v₂'),
          mkCompStk [] (fun _ => []) S₂'⟩ := by
  intro steps; induction steps with
  | zero => intro l v₂ v₂' S₂ S₂' h; simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v₂ v₂' S₂ S₂' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₂.step)^[steps] (M₂.step ⟨some l, v₂, S₂⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩) = _
      have hMstep : M₂.step ⟨some l, v₂, S₂⟩ = some (TM2.stepAux (M₂.m l) v₂ S₂) := rfl
      have hHstep : TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩ =
          some (TM2.stepAux (embedRight (M₁ := M₁) (M₂.m l))
            (none, M₁.initialState, v₂) (mkCompStk [] (fun _ => []) S₂)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h; rw [hHstep, stepAux_embedRight]
      rcases hr : TM2.stepAux (M₂.m l) v₂ S₂ with ⟨rl, rv, rs⟩; rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero => simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢; rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M₂.step)^[steps'] (M₂.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₂.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v₂' rs S₂' h

theorem tm2_comp_bool
    {α β γ : Type} {eα : α → List Bool} {eβ : β → List Bool}
    {eγ : γ → List Bool} {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f)
    (h2 : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) := by
  let M₁ := h1.tm
  let M₂ := h2.tm
  have : Fintype M₁.K := M₁.kFin
  have : Fintype M₂.K := M₂.kFin
  have : Fintype M₁.Λ := M₁.ΛFin
  have : Fintype M₂.Λ := M₂.ΛFin
  have : Fintype M₁.σ := M₁.σFin
  have : Fintype M₂.σ := M₂.σFin
  have : Fintype (CompStack M₁.K M₂.K) :=
    Fintype.ofEquiv (Unit ⊕ (M₁.K ⊕ M₂.K))
      { toFun := fun | .inl () => .scratch | .inr (.inl k) => .left k | .inr (.inr k) => .right k
        invFun := fun | .scratch => .inl () | .left k => .inr (.inl k) | .right k => .inr (.inr k)
        left_inv := fun x => by rcases x with ⟨⟩ | (k | k) <;> rfl
        right_inv := fun x => by cases x <;> rfl }
  have : Fintype (CompLabel M₁.Λ M₂.Λ) :=
    Fintype.ofEquiv (Fin 3 ⊕ (M₁.Λ ⊕ M₂.Λ))
      { toFun := fun
          | .inl 0 => .rev1 | .inl 1 => .rev2 | .inl 2 => .done
          | .inr (.inl l) => .left l | .inr (.inr l) => .right l
        invFun := fun
          | .rev1 => .inl 0 | .rev2 => .inl 1 | .done => .inl 2
          | .left l => .inr (.inl l) | .right l => .inr (.inr l)
        left_inv := fun x => by
          rcases x with i | (l | l)
          · fin_cases i <;> rfl
          · rfl
          · rfl
        right_inv := fun x => by cases x <;> rfl }
  let tm : FinTM2 :=
    { K := CompStack M₁.K M₂.K
      k₀ := .left M₁.k₀
      k₁ := .right M₂.k₁
      Γ := CompΓ M₁ M₂
      Λ := CompLabel M₁.Λ M₂.Λ
      main := .left M₁.main
      σ := Option Bool × M₁.σ × M₂.σ
      initialState := (none, M₁.initialState, M₂.initialState)
      Γk₀Fin := M₁.Γk₀Fin
      m := fun l => match l with
        | .left l₁ => embedLeft (M₂ := M₂) (M₁.m l₁)
        | .right l₂ => embedRight (M₁ := M₁) (M₂.m l₂)
        | .rev1 =>
            .pop (.left M₁.k₁) (fun s o => (o.map h1.outputAlphabet, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .scratch (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev1)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
        | .rev2 =>
            .pop .scratch (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push (.right M₂.k₀) (fun s => h2.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .right M₂.main)))
        | .done => .halt }
  have hrev1 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
          mkCompStk acc (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
        (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk (xs.reverse ++ acc) (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (fun _ => []) (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk M₁.k₁ = [] := by simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]; simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; erw [update_mkCompStk_left]; congr 1
          funext k
          by_cases hk : k = M₁.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk
                (fun _ => [])⟩ =
            some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: acc) (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk
                (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk M₁.k₁ =
              h1.outputAlphabet.invFun x :: xs.map h1.outputAlphabet.invFun := by simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]; simp only [List.head?_cons, Option.map_some, Option.isSome_some,
            cond_true, Option.getD_some, List.tail_cons]
          congr 1; congr 1; erw [update_mkCompStk_left, update_mkCompStk_scratch]
          dsimp only [mkCompStk]; congr 1
          · exact congrArg (· :: acc) (h1.outputAlphabet.right_inv x)
          · funext k
            by_cases hk : k = M₁.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  have hrev2 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk xs (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
          mkCompStk [] (fun _ => [])
            (initList M₂ ((xs.reverse ++ acc).map h2.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; erw [update_mkCompStk_scratch]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: xs) (fun _ => [])
                (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk xs (fun _ => [])
                (initList M₂ ((x :: acc).map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
          congr 1; congr 1; erw [update_mkCompStk_scratch, update_mkCompStk_right]
          dsimp only [mkCompStk]; congr 1
          funext k
          by_cases hk : k = M₂.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  let T : Polynomial ℕ :=
    h1.time + Polynomial.C 2 * outputPoly h1 + Polynomial.C 3 + h2.time.comp (outputPoly h1)
  refine ⟨{
    tm := tm
    inputAlphabet := h1.inputAlphabet
    outputAlphabet := h2.outputAlphabet
    time := T
    outputsFun := fun a => by
      let n := (eα a).length
      let y := eβ (f a)
      have hinit_eq : initList tm (List.map h1.inputAlphabet.invFun (eα a)) =
          ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (initList M₁ (List.map h1.inputAlphabet.invFun (eα a))).stk
              (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ =>
            by_cases hk : k₁ = M₁.k₀
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
        | right k₂ => simp [tm, mkCompStk]; rfl
      have hhalt_eq : haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a)))) =
          ⟨none, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ => simp [tm, mkCompStk]; rfl
        | right k₂ =>
            by_cases hk : k₂ = M₂.k₁
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
      have hp1_raw := h1.outputsFun a
      have hp1 : EvalsToInTime tm.step
          (initList tm (List.map h1.inputAlphabet.invFun (eα a)))
          (some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩)
          (h1.time.eval n) := by
        rw [hinit_eq]
        exact ⟨⟨hp1_raw.steps, iterate_step_embedLeft tm.m (fun _ => rfl) hp1_raw.steps
          M₁.main M₁.initialState M₁.initialState _ _ hp1_raw.evals_in_steps⟩, hp1_raw.steps_le_m⟩
      have hp2 : EvalsToInTime tm.step
          ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
          (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩)
          (y.length + 1) := by simpa using hrev1 y []
      have hp3 : EvalsToInTime tm.step
          ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩
          (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩)
          (y.length + 1) := by
        have hinit_nil : (initList M₂ ([].map h2.inputAlphabet.invFun)).stk = fun _ => [] := by
          funext k; unfold initList; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have h := hrev2 y.reverse []
        rw [hinit_nil, List.reverse_reverse, List.append_nil, List.length_reverse] at h; exact h
      have hp4_raw := h2.outputsFun (f a)
      have hp4 : EvalsToInTime tm.step
          ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩
          (some ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩)
          (h2.time.eval y.length) :=
        ⟨⟨hp4_raw.steps, iterate_step_embedRight tm.m (fun _ => rfl) hp4_raw.steps
          M₂.main M₂.initialState M₂.initialState _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 : EvalsToInTime tm.step
          ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩
          (some (haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a)))))) 1 := by
        rw [hhalt_eq]; exact evalsToInTime_step rfl (EvalsToInTime.refl _ _)
      have hchain := ((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5)
      have hylen : y.length ≤ (outputPoly h1).eval n := output_length_le_outputPoly h1 a
      have hh2_mono : h2.time.eval y.length ≤ (h2.time.comp (outputPoly h1)).eval n := by
        rw [Polynomial.eval_comp]; exact poly_eval_mono h2.time hylen
      have hbound : 1 + (h2.time.eval y.length + ((y.length + 1) + ((y.length + 1) +
          h1.time.eval n))) ≤ T.eval n := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
      exact evalsToInTime_mono hchain hbound }⟩

theorem isPolyTime_comp {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (g ∘ f) := by
  obtain ⟨m1⟩ := hf; obtain ⟨m2⟩ := hg; exact tm2_comp_bool m1 m2

theorem isPolyTime_not : IsPolyTime Bool.not := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Bool, initialState := false,
      m := fun _ =>
        .pop () (fun _ o => o.getD false)
          (.push () (fun b => !b) (.load (fun _ => false) .halt)) }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun b =>
      { steps := 1, evals_in_steps := by cases b <;> rfl, steps_le_m := by simp } }⟩

theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  let tm : FinTM2 :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := fun _ => Bool, Λ := Fin 3, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ o => o)
                (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 0))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.load (fun _ => none) (.goto fun _ => 1))
              (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 2)))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 : List Bool) : ∀ _ : Fin 3, List Bool | 0 => s0 | 1 => s1 | 2 => s2
  have hupd0 : ∀ s0 s0' s1 s2, Function.update (mkS s0 s1 s2) 0 s0' = mkS s0' s1 s2 := by
    intro s0 s0' s1 s2; funext k; fin_cases k <;> rfl
  have hupd1 : ∀ s0 s1 s1' s2, Function.update (mkS s0 s1 s2) 1 s1' = mkS s0 s1' s2 := by
    intro s0 s1 s1' s2; funext k; fin_cases k <;> rfl
  have hupd2 : ∀ s0 s1 s2 s2', Function.update (mkS s0 s1 s2) 2 s2' = mkS s0 s1 s2' := by
    intro s0 s1 s2 s2'; funext k; fin_cases k <;> rfl
  have hparse : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS (delimit l ++ rest) acc []⟩
        (some ⟨some 1, none, mkS rest (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkS (delimit [] ++ rest) acc []⟩ =
            some ⟨some 1, none, mkS rest acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkS, List.head?_cons, List.tail_cons, hupd0]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkS (delimit (b :: l) ++ rest) acc []⟩ =
            some ⟨some 0, none, mkS (delimit l ++ rest) (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            mkS, List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some,
            hupd0, hupd1]; rfl
        have hrest := ih rest (b :: acc)
        have hrev : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [hrev] at hrest; exact evalsToInTime_step hstep hrest
  have hdrain : ∀ (rest s1 : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS rest s1 []⟩
        (some ⟨some 2, none, mkS [] s1 []⟩) (rest.length + 1) := by
    intro rest; induction rest with
    | nil =>
        intro s1
        have hstep : tm.step ⟨some 1, none, mkS [] s1 []⟩ = some ⟨some 2, none, mkS [] s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd0]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b rest ih =>
        intro s1
        have hstep : tm.step ⟨some 1, none, mkS (b :: rest) s1 []⟩ =
            some ⟨some 1, none, mkS rest s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, hupd0]; rfl
        exact evalsToInTime_step hstep (ih s1)
  have hrev : ∀ (s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS [] s1 acc⟩
        (some ⟨none, none, mkS [] [] (s1.reverse ++ acc)⟩) (s1.length + 1) := by
    intro s1; induction s1 with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 2, none, mkS [] [] acc⟩ = some ⟨none, none, mkS [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd1]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s1 ih =>
        intro acc
        have hstep : tm.step ⟨some 2, none, mkS [] (b :: s1) acc⟩ =
            some ⟨some 2, none, mkS [] s1 (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd1, hupd2]; rfl
        have hrest := ih (b :: acc)
        have hrev_eq : s1.reverse ++ b :: acc = (b :: s1).reverse ++ acc := by simp
        rw [hrev_eq] at hrest; exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode p)) =
          ⟨some 0, none, mkS (delimit (bitEncode p.1) ++ bitEncode p.2) [] []⟩ := by
        change initList tm (List.map id (bitEncode p)) = _; rw [List.map_id]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode p.1)) =
          ⟨none, none, mkS [] [] (bitEncode p.1)⟩ := by
        change haltList tm (List.map id (bitEncode p.1)) = _; rw [List.map_id]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have hp1 := hparse (bitEncode p.1) (bitEncode p.2) []
      have hp2 := hdrain (bitEncode p.2) (bitEncode p.1).reverse
      have hp3 := hrev (bitEncode p.1).reverse []
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hp1 hp3
      have hchain := (hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3
      rw [← hinit, ← hhalt] at hchain
      have hlen : (bitEncode p).length = 2 * (bitEncode p.1).length + 1 + (bitEncode p.2).length := by
        change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
        rw [List.length_append, length_delimit]
      have hbound :
          (bitEncode p.1).length + 1 + ((bitEncode p.2).length + 1 + ((bitEncode p.1).length + 1)) ≤
            (Polynomial.X + Polynomial.C 2).eval (bitEncode p).length := by
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega
      exact evalsToInTime_mono hchain hbound }⟩

theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Option Bool, initialState := none,
      m := fun _ =>
        .pop () (fun _ o => o)
          (.branch (fun v => v == some true)
            (.pop () (fun _ _ => none) (.goto fun _ => ()))
            (.load (fun _ => none) .halt)) }
  have hskip : ∀ (l rest : List Bool),
      EvalsToInTime tm.step ⟨some (), none, fun _ => delimit l ++ rest⟩
        (some ⟨none, none, fun _ => rest⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest
        have hstep : tm.step ⟨some (), none, fun _ => delimit [] ++ rest⟩ =
            some ⟨none, none, fun _ => rest⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, List.head?_cons, List.tail_cons]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest
        have hstep : tm.step ⟨some (), none, fun _ => delimit (b :: l) ++ rest⟩ =
            some ⟨some (), none, fun _ => delimit l ++ rest⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true]; rfl
        exact evalsToInTime_step hstep (ih rest)
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X
    outputsFun := fun p => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode p)) =
          ⟨some (), none, fun _ => delimit (bitEncode p.1) ++ bitEncode p.2⟩ := by
        change initList tm (List.map id (bitEncode p)) = _; rw [List.map_id]; rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode p.2)) =
          ⟨none, none, fun _ => bitEncode p.2⟩ := by
        change haltList tm (List.map id (bitEncode p.2)) = _; rw [List.map_id]; rfl
      have hrun := hskip (bitEncode p.1) (bitEncode p.2)
      rw [← hinit, ← hhalt] at hrun
      have hbound : (bitEncode p.1).length + 1 ≤ Polynomial.X.eval (bitEncode p).length := by
        simp only [Polynomial.eval_X]
        change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
        rw [List.length_append, length_delimit]; omega
      exact evalsToInTime_mono hrun hbound }⟩

theorem isPolyTime_compl {L : DecisionProblem} (hL : L ∈ P) : Lᶜ ∈ P := by
  have heq : Lᶜ = Bool.not ∘ L := by funext x; rfl
  rw [P, Set.mem_ofPred_eq, heq]
  exact isPolyTime_comp hL isPolyTime_not

end Composition

end TM2Engine

/- ## Section 2: Poly-Time Combinator Library & Leaf Primitives -/

section Combinators

lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl
lemma bitEncode_listBool_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl
lemma length_bitEncode_listBool (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [bitEncode_listBool_cons]; simp only [List.length_cons, ih]; omega
lemma bitEncode_listBool_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b l₁ ih => simp [bitEncode_listBool_cons, ih]
lemma bitEncode_pair_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
lemma length_bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  rw [bitEncode_pair_eq, List.length_append, length_delimit]

private def delimitAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: l, acc => true :: b :: delimitAux l acc

private lemma delimitAux_false (l acc : List Bool) :
    delimitAux l (false :: acc) = delimit l ++ acc := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimitAux, delimit, ih]

private lemma delimitAux_snoc (l : List Bool) (b : Bool) (acc : List Bool) :
    delimitAux (l ++ [b]) acc = delimitAux l (true :: b :: acc) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [delimitAux, ih]

private def pushConstStmt : List Bool → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool)
  | [] => .load (fun _ => none) .halt
  | b :: bs => .push () (fun _ => b) (pushConstStmt bs)

private lemma stepAux_pushConstStmt (l acc : List Bool) (v : Option Bool) :
    TM2.stepAux (pushConstStmt l) v (fun _ => acc) =
      ⟨none, none, fun _ => l.reverse ++ acc⟩ := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih =>
      simp only [pushConstStmt, TM2.stepAux]
      have hupd : Function.update (fun _ : Unit => acc) () (b :: acc) = fun _ => b :: acc := by
        funext ⟨⟩; rfl
      rw [hupd, ih (b :: acc)]
      simp

/-- Constant functions are computable in linear (hence polynomial) time. -/
theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Option Bool, initialState := none,
      m := fun _ =>
        .pop () (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.load (fun _ => none) (.goto fun _ => ()))
            (pushConstStmt (bitEncode c).reverse)) }
  have hrun : ∀ l : List Bool,
      EvalsToInTime tm.step ⟨some (), none, fun _ => l⟩
        (some ⟨none, none, fun _ => bitEncode c⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        have hstep : tm.step ⟨some (), none, fun _ => []⟩ =
            some ⟨none, none, fun _ => bitEncode c⟩ := by
          change some (TM2.stepAux (tm.m ()) none (fun _ => [])) = _
          simp only [tm, TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          have hupd : Function.update (fun _ : Unit => ([] : List Bool)) () [] = fun _ => [] := by
            funext ⟨⟩; rfl
          erw [hupd, stepAux_pushConstStmt]; simp; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        have hstep : tm.step ⟨some (), none, fun _ => b :: l⟩ =
            some ⟨some (), none, fun _ => l⟩ := by
          change some (TM2.stepAux (tm.m ()) none (fun _ => b :: l)) = _
          simp only [tm, TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1
        exact evalsToInTime_step hstep ih
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun a => by
      change EvalsToInTime tm.step
        (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode a)))
        (some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode c))))
        ((Polynomial.X + Polynomial.C 1).eval (bitEncode a).length)
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode a)) =
          ⟨some (), none, fun _ => bitEncode a⟩ := by
        change initList tm (List.map id (bitEncode a)) = _; rw [List.map_id]; rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode c)) =
          ⟨none, none, fun _ => bitEncode c⟩ := by
        change haltList tm (List.map id (bitEncode c)) = _; rw [List.map_id]; rfl
      rw [hinit, hhalt]
      exact evalsToInTime_mono (hrun (bitEncode a)) (by simp) }⟩

/-- Diagonal duplication `x ↦ (x, x)` is computable in linear time. -/
theorem isPolyTime_dup {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => (x, x)) := by
  let tm : FinTM2 :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := fun _ => Bool, Λ := Fin 3, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 1 (fun v => v.getD false)
                (.push 2 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 0))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 2 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1)))
              (.push 3 (fun _ => false) (.load (fun _ => none) (.goto fun _ => 2))))
        | 2 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false)
                (.push 3 (fun _ => true)
                  (.load (fun _ => none) (.goto fun _ => 2))))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 s3 : List Bool) : ∀ _ : Fin 4, List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  have h0 : ∀ s0 s0' s1 s2 s3, Function.update (mkS s0 s1 s2 s3) 0 s0' = mkS s0' s1 s2 s3 := by
    intro s0 s0' s1 s2 s3; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2 s3, Function.update (mkS s0 s1 s2 s3) 1 s1' = mkS s0 s1' s2 s3 := by
    intro s0 s1 s1' s2 s3; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2' s3, Function.update (mkS s0 s1 s2 s3) 2 s2' = mkS s0 s1 s2' s3 := by
    intro s0 s1 s2 s2' s3; funext k; fin_cases k <;> rfl
  have h3 : ∀ s0 s1 s2 s3 s3', Function.update (mkS s0 s1 s2 s3) 3 s3' = mkS s0 s1 s2 s3' := by
    intro s0 s1 s2 s3 s3'; funext k; fin_cases k <;> rfl
  have hp0 : ∀ (l a1 a2 : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS l a1 a2 []⟩
        (some ⟨some 1, none, mkS [] (l.reverse ++ a1) (l.reverse ++ a2) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro a1 a2
        have hs : tm.step ⟨some 0, none, mkS [] a1 a2 []⟩ = some ⟨some 1, none, mkS [] a1 a2 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro a1 a2
        have hs : tm.step ⟨some 0, none, mkS (b :: l) a1 a2 []⟩ =
            some ⟨some 0, none, mkS l (b :: a1) (b :: a2) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h0, h1, h2]; rfl
        have hr := ih (b :: a1) (b :: a2)
        have he1 : l.reverse ++ b :: a1 = (b :: l).reverse ++ a1 := by simp
        have he2 : l.reverse ++ b :: a2 = (b :: l).reverse ++ a2 := by simp
        rw [he1, he2] at hr; exact evalsToInTime_step hs hr
  have hp1 : ∀ (l s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS [] s1 l acc⟩
        (some ⟨some 2, none, mkS [] s1 [] (false :: (l.reverse ++ acc))⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS [] s1 [] acc⟩ =
            some ⟨some 2, none, mkS [] s1 [] (false :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h2, h3]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS [] s1 (b :: l) acc⟩ =
            some ⟨some 1, none, mkS [] s1 l (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h2, h3]; rfl
        have hr := ih s1 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp2 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS [] l [] acc⟩
        (some ⟨none, none, mkS [] [] [] (delimitAux l.reverse acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 2, none, mkS [] [] [] acc⟩ = some ⟨none, none, mkS [] [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h1]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 2, none, mkS [] (b :: l) [] acc⟩ =
            some ⟨some 2, none, mkS [] l [] (true :: b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h1, h3]; rfl
        have hr := ih (true :: b :: acc)
        have he : delimitAux l.reverse (true :: b :: acc) = delimitAux (b :: l).reverse acc := by
          rw [List.reverse_cons, delimitAux_snoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun a => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode a)) =
          ⟨some 0, none, mkS (bitEncode a) [] [] []⟩ := by
        change initList tm (List.map id (bitEncode a)) = _; rw [List.map_id]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (a, a))) =
          ⟨none, none, mkS [] [] [] (delimit (bitEncode a) ++ bitEncode a)⟩ := by
        change haltList tm (List.map id (bitEncode (a, a))) = _; rw [List.map_id]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have r0 := hp0 (bitEncode a) [] []
      have r1 := hp1 (bitEncode a).reverse (bitEncode a).reverse []
      have r2 := hp2 (bitEncode a).reverse (false :: bitEncode a)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse, delimitAux_false] at r0 r1 r2
      have hch := evalsToInTime_trans (evalsToInTime_trans r0 r1) r2
      rw [← hinit, ← hhalt] at hch
      exact evalsToInTime_mono hch (by
        change _ ≤ (Polynomial.C 3 * Polynomial.X + Polynomial.C 3).eval (bitEncode a).length
        simp; omega) }⟩

/-- Pair swap `(a, b) ↦ (b, a)` is computable in linear time. -/
theorem isPolyTime_swap {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (fun p : α × β => (p.2, p.1)) := by
  let tm : FinTM2 :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := fun _ => Bool, Λ := Fin 4, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ o => o)
                (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 0))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1)))
              (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 2)))
              (.push 3 (fun _ => false) (.load (fun _ => none) (.goto fun _ => 3))))
        | 3 => .pop 2 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false)
                (.push 3 (fun _ => true) (.load (fun _ => none) (.goto fun _ => 3))))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 s3 : List Bool) : ∀ _ : Fin 4, List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  have h0 : ∀ s0 s0' s1 s2 s3, Function.update (mkS s0 s1 s2 s3) 0 s0' = mkS s0' s1 s2 s3 := by
    intro s0 s0' s1 s2 s3; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2 s3, Function.update (mkS s0 s1 s2 s3) 1 s1' = mkS s0 s1' s2 s3 := by
    intro s0 s1 s1' s2 s3; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2' s3, Function.update (mkS s0 s1 s2 s3) 2 s2' = mkS s0 s1 s2' s3 := by
    intro s0 s1 s2 s2' s3; funext k; fin_cases k <;> rfl
  have h3 : ∀ s0 s1 s2 s3 s3', Function.update (mkS s0 s1 s2 s3) 3 s3' = mkS s0 s1 s2 s3' := by
    intro s0 s1 s2 s3 s3'; funext k; fin_cases k <;> rfl
  have hp0 : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS (delimit l ++ rest) acc [] []⟩
        (some ⟨some 1, none, mkS rest (l.reverse ++ acc) [] []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some 0, none, mkS (delimit [] ++ rest) acc [] []⟩ =
            some ⟨some 1, none, mkS rest acc [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkS, List.head?_cons, List.tail_cons, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some 0, none, mkS (delimit (b :: l) ++ rest) acc [] []⟩ =
            some ⟨some 0, none, mkS (delimit l ++ rest) (b :: acc) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkS,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some, h0, h1]; rfl
        have hr := ih rest (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp1 : ∀ (l s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS l s1 acc []⟩
        (some ⟨some 2, none, mkS [] s1 (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS [] s1 acc []⟩ = some ⟨some 2, none, mkS [] s1 acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS (b :: l) s1 acc []⟩ =
            some ⟨some 1, none, mkS l s1 (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h0, h2]; rfl
        have hr := ih s1 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp2 : ∀ (l s2 acc : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS [] l s2 acc⟩
        (some ⟨some 3, none, mkS [] [] s2 (false :: (l.reverse ++ acc))⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s2 acc
        have hs : tm.step ⟨some 2, none, mkS [] [] s2 acc⟩ =
            some ⟨some 3, none, mkS [] [] s2 (false :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h1, h3]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s2 acc
        have hs : tm.step ⟨some 2, none, mkS [] (b :: l) s2 acc⟩ =
            some ⟨some 2, none, mkS [] l s2 (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h1, h3]; rfl
        have hr := ih s2 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp3 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 3, none, mkS [] [] l acc⟩
        (some ⟨none, none, mkS [] [] [] (delimitAux l.reverse acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] [] [] acc⟩ = some ⟨none, none, mkS [] [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h2]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] [] (b :: l) acc⟩ =
            some ⟨some 3, none, mkS [] [] l (true :: b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h2, h3]; rfl
        have hr := ih (true :: b :: acc)
        have he : delimitAux l.reverse (true :: b :: acc) = delimitAux (b :: l).reverse acc := by
          rw [List.reverse_cons, delimitAux_snoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
    outputsFun := fun ⟨a, b⟩ => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (a, b))) =
          ⟨some 0, none, mkS (delimit (bitEncode a) ++ bitEncode b) [] [] []⟩ := by
        change initList tm (List.map id (bitEncode (a, b))) = _; rw [List.map_id]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (b, a))) =
          ⟨none, none, mkS [] [] [] (delimit (bitEncode b) ++ bitEncode a)⟩ := by
        change haltList tm (List.map id (bitEncode (b, a))) = _; rw [List.map_id]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have r0 := hp0 (bitEncode a) (bitEncode b) []
      have r1 := hp1 (bitEncode b) (bitEncode a).reverse []
      have r2 := hp2 (bitEncode a).reverse (bitEncode b).reverse []
      have r3 := hp3 (bitEncode b).reverse (false :: bitEncode a)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse, delimitAux_false] at r0 r1 r2 r3
      have hch := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans r0 r1) r2) r3
      rw [← hinit, ← hhalt] at hch
      have hlen := length_bitEncode_pair a b
      exact evalsToInTime_mono hch (by
        change _ ≤ (Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval (bitEncode (a, b)).length
        simp; omega) }⟩

/-- Conditional selector `(c, (x, y)) ↦ if c then x else y` is computable in linear time. -/
theorem isPolyTime_select {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : Bool × (α × α) => if p.1 then p.2.1 else p.2.2) := by
  let tm : FinTM2 :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := fun _ => Bool, Λ := Fin 6, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ _ => none)
            (.pop 0 (fun _ o => o)
              (.pop 0 (fun v _ => v)
                (.branch (fun v => v == some true)
                  (.load (fun _ => none) (.goto fun _ => 1))
                  (.load (fun _ => none) (.goto fun _ => 4)))))
        | 1 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ o => o)
                (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1))))
              (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.load (fun _ => none) (.goto fun _ => 2))
              (.load (fun _ => none) (.goto fun _ => 3)))
        | 3 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 3)))
              (.load (fun _ => none) .halt))
        | 4 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ _ => none) (.goto fun _ => 4))
              (.load (fun _ => none) (.goto fun _ => 5)))
        | 5 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 5)))
              (.load (fun _ => none) (.goto fun _ => 3))) }
  let mkS (s0 s1 s2 : List Bool) : ∀ _ : Fin 3, List Bool | 0 => s0 | 1 => s1 | 2 => s2
  have h0 : ∀ s0 s0' s1 s2, Function.update (mkS s0 s1 s2) 0 s0' = mkS s0' s1 s2 := by
    intro s0 s0' s1 s2; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2, Function.update (mkS s0 s1 s2) 1 s1' = mkS s0 s1' s2 := by
    intro s0 s1 s1' s2; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2', Function.update (mkS s0 s1 s2) 2 s2' = mkS s0 s1 s2' := by
    intro s0 s1 s2 s2'; funext k; fin_cases k <;> rfl
  have hp1 : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS (delimit l ++ rest) acc []⟩
        (some ⟨some 2, none, mkS rest (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some 1, none, mkS (delimit [] ++ rest) acc []⟩ =
            some ⟨some 2, none, mkS rest acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkS, List.head?_cons, List.tail_cons, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some 1, none, mkS (delimit (b :: l) ++ rest) acc []⟩ =
            some ⟨some 1, none, mkS (delimit l ++ rest) (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkS,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some, h0, h1]; rfl
        have hr := ih rest (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp2 : ∀ (rest s1 : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS rest s1 []⟩
        (some ⟨some 3, none, mkS [] s1 []⟩) (rest.length + 1) := by
    intro rest; induction rest with
    | nil =>
        intro s1
        have hs : tm.step ⟨some 2, none, mkS [] s1 []⟩ = some ⟨some 3, none, mkS [] s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b rest ih =>
        intro s1
        have hs : tm.step ⟨some 2, none, mkS (b :: rest) s1 []⟩ =
            some ⟨some 2, none, mkS rest s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, h0]; rfl
        exact evalsToInTime_step hs (ih s1)
  have hp3 : ∀ (s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 3, none, mkS [] s1 acc⟩
        (some ⟨none, none, mkS [] [] (s1.reverse ++ acc)⟩) (s1.length + 1) := by
    intro s1; induction s1 with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] [] acc⟩ = some ⟨none, none, mkS [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h1]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b s1 ih =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] (b :: s1) acc⟩ =
            some ⟨some 3, none, mkS [] s1 (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h1, h2]; rfl
        have hr := ih (b :: acc)
        have he : s1.reverse ++ b :: acc = (b :: s1).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp4 : ∀ (l rest : List Bool),
      EvalsToInTime tm.step ⟨some 4, none, mkS (delimit l ++ rest) [] []⟩
        (some ⟨some 5, none, mkS rest [] []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest
        have hs : tm.step ⟨some 4, none, mkS (delimit [] ++ rest) [] []⟩ =
            some ⟨some 5, none, mkS rest [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkS, List.head?_cons, List.tail_cons, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest
        have hs : tm.step ⟨some 4, none, mkS (delimit (b :: l) ++ rest) [] []⟩ =
            some ⟨some 4, none, mkS (delimit l ++ rest) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkS,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, h0]; rfl
        exact evalsToInTime_step hs (ih rest)
  have hp5 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 5, none, mkS l acc []⟩
        (some ⟨some 3, none, mkS [] (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 5, none, mkS [] acc []⟩ = some ⟨some 3, none, mkS [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 5, none, mkS (b :: l) acc []⟩ =
            some ⟨some 5, none, mkS l (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h0, h1]; rfl
        have hr := ih (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
    outputsFun := fun ⟨c, x, y⟩ => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (c, (x, y)))) =
          ⟨some 0, none, mkS (true :: c :: false :: (delimit (bitEncode x) ++ bitEncode y)) [] []⟩ := by
        change initList tm (List.map id (bitEncode (c, (x, y)))) = _; rw [List.map_id]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hlen : (bitEncode (c, (x, y))).length =
          3 + (2 * (bitEncode x).length + 1 + (bitEncode y).length) := by
        change (true :: c :: false :: (delimit (bitEncode x) ++ bitEncode y)).length = _
        simp [length_delimit]; omega
      cases c with
      | true =>
          have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
              ⟨none, none, mkS [] [] (bitEncode x)⟩ := by
            change haltList tm (List.map id (bitEncode x)) = _; rw [List.map_id]
            unfold haltList; congr 1; funext k; fin_cases k <;> rfl
          have hs0 : tm.step ⟨some 0, none, mkS (true :: true :: false :: (delimit (bitEncode x) ++ bitEncode y)) [] []⟩ =
              some ⟨some 1, none, mkS (delimit (bitEncode x) ++ bitEncode y) [] []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
              beq_self_eq_true, cond_true, h0]; rfl
          have r1 := hp1 (bitEncode x) (bitEncode y) []
          have r2 := hp2 (bitEncode y) (bitEncode x).reverse
          have r3 := hp3 (bitEncode x).reverse []
          simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r1 r3
          have hch := evalsToInTime_step hs0 (evalsToInTime_trans (evalsToInTime_trans r1 r2) r3)
          rw [← hinit, ← hhalt] at hch
          exact evalsToInTime_mono hch (by
            change _ ≤ (Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval (bitEncode (true, (x, y))).length
            simp; omega)
      | false =>
          have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode y)) =
              ⟨none, none, mkS [] [] (bitEncode y)⟩ := by
            change haltList tm (List.map id (bitEncode y)) = _; rw [List.map_id]
            unfold haltList; congr 1; funext k; fin_cases k <;> rfl
          have hs0 : tm.step ⟨some 0, none, mkS (true :: false :: false :: (delimit (bitEncode x) ++ bitEncode y)) [] []⟩ =
              some ⟨some 4, none, mkS (delimit (bitEncode x) ++ bitEncode y) [] []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons, h0]; rfl
          have r4 := hp4 (bitEncode x) (bitEncode y)
          have r5 := hp5 (bitEncode y) []
          have r3 := hp3 (bitEncode y).reverse []
          simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r5 r3
          have hch := evalsToInTime_step hs0 (evalsToInTime_trans (evalsToInTime_trans r4 r5) r3)
          rw [← hinit, ← hhalt] at hch
          exact evalsToInTime_mono hch (by
            change _ ≤ (Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval (bitEncode (false, (x, y))).length
            simp; omega) }⟩

/- ### `isPolyTime_mapFst`: Apply a poly-time function to the first component of a pair -/

private inductive MFStack | inp | aRev | cRev | bRev | out deriving DecidableEq
private inductive MFLabel | parseA | readC | loadM | readM | outC | outB deriving DecidableEq

private instance : Fintype MFStack :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun | 0 => .inp | 1 => .aRev | 2 => .cRev | 3 => .bRev | 4 => .out
      invFun := fun | .inp => 0 | .aRev => 1 | .cRev => 2 | .bRev => 3 | .out => 4
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private instance : Fintype MFLabel :=
  Fintype.ofEquiv (Fin 6)
    { toFun := fun | 0 => .parseA | 1 => .readC | 2 => .loadM | 3 => .readM | 4 => .outC | 5 => .outB
      invFun := fun | .parseA => 0 | .readC => 1 | .loadM => 2 | .readM => 3 | .outC => 4 | .outB => 5
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private def mkMFStk (s0 s1 s2 s3 s4 : List Bool) : ∀ _ : MFStack, List Bool
  | .inp => s0 | .aRev => s1 | .cRev => s2 | .bRev => s3 | .out => s4

private lemma upd_MF_inp (s0 s0' s1 s2 s3 s4 : List Bool) :
    Function.update (mkMFStk s0 s1 s2 s3 s4) .inp s0' = mkMFStk s0' s1 s2 s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_MF_aRev (s0 s1 s1' s2 s3 s4 : List Bool) :
    Function.update (mkMFStk s0 s1 s2 s3 s4) .aRev s1' = mkMFStk s0 s1' s2 s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_MF_cRev (s0 s1 s2 s2' s3 s4 : List Bool) :
    Function.update (mkMFStk s0 s1 s2 s3 s4) .cRev s2' = mkMFStk s0 s1 s2' s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_MF_bRev (s0 s1 s2 s3 s3' s4 : List Bool) :
    Function.update (mkMFStk s0 s1 s2 s3 s4) .bRev s3' = mkMFStk s0 s1 s2 s3' s4 := by
  funext k; cases k <;> rfl
private lemma upd_MF_out (s0 s1 s2 s3 s4 s4' : List Bool) :
    Function.update (mkMFStk s0 s1 s2 s3 s4) .out s4' = mkMFStk s0 s1 s2 s3 s4' := by
  funext k; cases k <;> rfl

/-- Applying a poly-time function `f` to the first component of a pair `(a, c) ↦ (f a, c)` is poly-time. -/
theorem isPolyTime_mapFst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × γ => (f p.1, p.2)) := by
  obtain ⟨m⟩ := hf
  let M := m.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  let tm : FinTM2 :=
    { K := MFStack ⊕ M.K
      k₀ := .inl .inp
      k₁ := .inl .out
      Γ := Sum.elim (fun _ => Bool) M.Γ
      Λ := MFLabel ⊕ M.Λ
      main := .inl .parseA
      σ := Option Bool × M.σ
      initialState := (none, M.initialState)
      Γk₀Fin := Bool.fintype
      m := fun
        | .inr l => embedStmt (Γ_H := fun _ : MFStack => Bool) (fun _ => .readM) (M.m l)
        | .inl .parseA =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop (.inl .inp) (fun s o => (o, s.2))
                  (.push (.inl .aRev) (fun s => s.1.getD false)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .parseA))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readC)))
        | .inl .readC =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .cRev) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readC)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loadM)))
        | .inl .loadM =>
            .pop (.inl .aRev) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inr M.k₀) (fun s => m.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loadM)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inr M.main)))
        | .inl .readM =>
            .pop (.inr M.k₁) (fun s o => (o.map m.outputAlphabet, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .bRev) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readM)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .outC)))
        | .inl .outC =>
            .pop (.inl .cRev) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .out) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .outC)))
                (.push (.inl .out) (fun _ => false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .outB))))
        | .inl .outB =>
            .pop (.inl .bRev) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .out) (fun s => s.1.getD false)
                  (.push (.inl .out) (fun _ => true)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .outB))))
                (.load (fun s => (none, s.2)) .halt)) }
  have hparseA : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .parseA), (none, M.initialState), mkStk (mkMFStk (delimit l ++ rest) acc [] [] []) (fun _ => [])⟩
        (some ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk rest (l.reverse ++ acc) [] [] []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some (.inl .parseA), (none, M.initialState),
            mkStk (mkMFStk (delimit [] ++ rest) acc [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk rest acc [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .parseA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, delimit, List.cons_append, List.nil_append,
            List.head?_cons, List.tail_cons]
          simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some (.inl .parseA), (none, M.initialState),
            mkStk (mkMFStk (delimit (b :: l) ++ rest) acc [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .parseA), (none, M.initialState),
              mkStk (mkMFStk (delimit l ++ rest) (b :: acc) [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .parseA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, delimit, List.cons_append,
            List.head?_cons, List.tail_cons]
          simp only [beq_self_eq_true, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_inp, update_mkStk_inl, upd_MF_inp, update_mkStk_inl, upd_MF_aRev]
          rfl
        have hr := ih rest (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hreadC : ∀ (l aR acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk l aR acc [] []) (fun _ => [])⟩
        (some ⟨some (.inl .loadM), (none, M.initialState), mkStk (mkMFStk [] aR (l.reverse ++ acc) [] []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro aR acc
        have hs : tm.step ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk [] aR acc [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .loadM), (none, M.initialState), mkStk (mkMFStk [] aR acc [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readC)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_MF_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro aR acc
        have hs : tm.step ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk (b :: l) aR acc [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk l aR (b :: acc) [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readC)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_inp, update_mkStk_inl, upd_MF_cRev]; rfl
        have hr := ih aR (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hloadM : ∀ (l cR acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .loadM), (none, M.initialState),
          mkStk (mkMFStk [] l cR [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.inr M.main), (none, M.initialState),
          mkStk (mkMFStk [] [] cR [] []) (initList M ((l.reverse ++ acc).map m.inputAlphabet.invFun)).stk⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro cR acc
        have hs : tm.step ⟨some (.inl .loadM), (none, M.initialState),
            mkStk (mkMFStk [] [] cR [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inr M.main), (none, M.initialState),
              mkStk (mkMFStk [] [] cR [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .loadM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_MF_aRev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro cR acc
        have hs : tm.step ⟨some (.inl .loadM), (none, M.initialState),
            mkStk (mkMFStk [] (b :: l) cR [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .loadM), (none, M.initialState),
              mkStk (mkMFStk [] l cR [] []) (initList M ((b :: acc).map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .loadM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_aRev, update_mkStk_inr]
          dsimp only [mkStk]; congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hr := ih cR (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hreadM : ∀ (l cR acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readM), (none, M.initialState),
          mkStk (mkMFStk [] [] cR acc []) (haltList M (l.map m.outputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl .outC), (none, M.initialState),
          mkStk (mkMFStk [] [] cR (l.reverse ++ acc) []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro cR acc
        have hs : tm.step ⟨some (.inl .readM), (none, M.initialState),
            mkStk (mkMFStk [] [] cR acc []) (haltList M ([].map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .outC), (none, M.initialState),
              mkStk (mkMFStk [] [] cR acc []) (fun _ => [])⟩ := by
          have hhd : (haltList M ([].map m.outputAlphabet.invFun)).stk M.k₁ = [] := by simp [haltList]
          change some (TM2.stepAux (tm.m (.inl .readM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim]
          rw [hhd]; simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; erw [update_mkStk_inr]; congr 1
          funext k
          by_cases hk : k = M.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro cR acc
        have hs : tm.step ⟨some (.inl .readM), (none, M.initialState),
            mkStk (mkMFStk [] [] cR acc []) (haltList M ((b :: l).map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .readM), (none, M.initialState),
              mkStk (mkMFStk [] [] cR (b :: acc) []) (haltList M (l.map m.outputAlphabet.invFun)).stk⟩ := by
          have hhd : (haltList M ((b :: l).map m.outputAlphabet.invFun)).stk M.k₁ =
              m.outputAlphabet.invFun b :: l.map m.outputAlphabet.invFun := by simp [haltList]
          change some (TM2.stepAux (tm.m (.inl .readM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim]
          rw [hhd]; simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true,
            Option.getD_some, List.tail_cons]
          congr 1; congr 1; erw [update_mkStk_inr, update_mkStk_inl, upd_MF_bRev]
          dsimp only [mkStk]; congr 1
          · simp [mkMFStk, m.outputAlphabet.apply_symm_apply]
          · funext k
            by_cases hk : k = M.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hr := ih cR (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have houtC : ∀ (l bR acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .outC), (none, M.initialState), mkStk (mkMFStk [] [] l bR acc) (fun _ => [])⟩
        (some ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] bR (false :: (l.reverse ++ acc))) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro bR acc
        have hs : tm.step ⟨some (.inl .outC), (none, M.initialState), mkStk (mkMFStk [] [] [] bR acc) (fun _ => [])⟩ =
            some ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] bR (false :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .outC)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_cRev, update_mkStk_inl, upd_MF_out]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro bR acc
        have hs : tm.step ⟨some (.inl .outC), (none, M.initialState), mkStk (mkMFStk [] [] (b :: l) bR acc) (fun _ => [])⟩ =
            some ⟨some (.inl .outC), (none, M.initialState), mkStk (mkMFStk [] [] l bR (b :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .outC)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_cRev, update_mkStk_inl, upd_MF_out]; rfl
        have hr := ih bR (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have houtB : ∀ (l acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] l acc) (fun _ => [])⟩
        (some ⟨none, (none, M.initialState), mkStk (mkMFStk [] [] [] [] (delimitAux l.reverse acc)) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] [] acc) (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState), mkStk (mkMFStk [] [] [] [] acc) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .outB)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_MF_bRev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] (b :: l) acc) (fun _ => [])⟩ =
            some ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] l (true :: b :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .outB)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_bRev, update_mkStk_inl, upd_MF_out,
            update_mkStk_inl, upd_MF_out]; rfl
        have hr := ih (true :: b :: acc)
        have he : delimitAux l.reverse (true :: b :: acc) = delimitAux (b :: l).reverse acc := by
          rw [List.reverse_cons, delimitAux_snoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  let T : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + m.time + Polynomial.C 2 * outputPoly m + Polynomial.C 6
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun ⟨a, c⟩ => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (a, c))) =
          ⟨some (.inl .parseA), (none, M.initialState),
            mkStk (mkMFStk (delimit (bitEncode a) ++ bitEncode c) [] [] [] []) (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | inl k => cases k <;> (simp [tm, mkStk, mkMFStk, bitEncode_pair_eq]; try rfl)
        | inr k => simp [tm, mkStk]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (f a, c))) =
          ⟨none, (none, M.initialState),
            mkStk (mkMFStk [] [] [] [] (delimit (bitEncode (f a)) ++ bitEncode c)) (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | inl k => cases k <;> (simp [tm, mkStk, mkMFStk, bitEncode_pair_eq]; try rfl)
        | inr k => simp [tm, mkStk]
      have hnilM : (initList M ([].map m.inputAlphabet.invFun)).stk = fun _ => [] := by
        funext k; unfold initList; dsimp only; split_ifs with hk
        · cases hk; rfl
        · rfl
      have r1 := hparseA (bitEncode a) (bitEncode c) []
      have r2 := hreadC (bitEncode c) (bitEncode a).reverse []
      have r3 := hloadM (bitEncode a).reverse (bitEncode c).reverse []
      rw [hnilM] at r3
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r1 r2 r3
      have r4 := evalsToInTime_embed (Γ_H := fun _ : MFStack => Bool)
        (fun _ => .readM) tm.m (fun _ => rfl) none
        (mkMFStk [] [] (bitEncode c).reverse [] []) (m.outputsFun a)
      have r5 := hreadM (bitEncode (f a)) (bitEncode c).reverse []
      have r6 := houtC (bitEncode c).reverse (bitEncode (f a)).reverse []
      have r7 := houtB (bitEncode (f a)).reverse (false :: bitEncode c)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse, delimitAux_false] at r5 r6 r7
      have hch := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans
        (evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans r1 r2) r3) r4) r5) r6) r7
      rw [← hinit, ← hhalt] at hch
      have hlen := length_bitEncode_pair a c
      have ha_le : (bitEncode a).length ≤ (bitEncode (a, c)).length := by omega
      have htm_le : m.time.eval (bitEncode a).length ≤ m.time.eval (bitEncode (a, c)).length :=
        poly_eval_mono m.time ha_le
      have hfa_le : (bitEncode (f a)).length ≤ (outputPoly m).eval (bitEncode (a, c)).length :=
        (output_length_le_outputPoly m a).trans (poly_eval_mono (outputPoly m) ha_le)
      have hbd :
          (bitEncode a).length + 1 + ((bitEncode c).length + 1) + ((bitEncode a).length + 1) +
            m.time.eval (bitEncode a).length + ((bitEncode (f a)).length + 1) +
            ((bitEncode c).length + 1) + ((bitEncode (f a)).length + 1) ≤
          T.eval (bitEncode (a, c)).length := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      exact evalsToInTime_mono hch hbd }⟩

/-- Pairing combinator: if `f` and `g` are poly-time, then `x ↦ (f x, g x)` is poly-time. -/
theorem isPolyTime_pair {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : α → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => (f x, g x)) := by
  have h1 : IsPolyTime ((fun p : α × α => (f p.1, p.2)) ∘ (fun x : α => (x, x))) :=
    isPolyTime_comp isPolyTime_dup (isPolyTime_mapFst hf)
  have h2 : IsPolyTime ((fun p : β × α => (p.2, p.1)) ∘ (fun x : α => (f x, x))) :=
    isPolyTime_comp h1 isPolyTime_swap
  have h3 : IsPolyTime ((fun p : α × β => (g p.1, p.2)) ∘ (fun x : α => (x, f x))) :=
    isPolyTime_comp h2 (isPolyTime_mapFst hg)
  exact isPolyTime_comp h3 isPolyTime_swap

/-- Conditional combinator: `x ↦ if c x then f x else g x` is poly-time. -/
theorem isPolyTime_cond {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {f g : α → β}
    (hc : IsPolyTime c) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => if c x then f x else g x) :=
  isPolyTime_comp (isPolyTime_pair hc (isPolyTime_pair hf hg)) isPolyTime_select

theorem isPolyTime_and {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x && g x) := by
  have heq : (fun x => f x && g x) = (fun x => if f x then g x else false) := by
    funext x; cases f x <;> rfl
  rw [heq]; exact isPolyTime_cond hf hg (isPolyTime_const false)

theorem isPolyTime_or {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x || g x) := by
  have heq : (fun x => f x || g x) = (fun x => if f x then true else g x) := by
    funext x; cases f x <;> rfl
  rw [heq]; exact isPolyTime_cond hf (isPolyTime_const true) hg

theorem isPolyTime_beq_bool {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x == g x) := by
  have heq : (fun x => f x == g x) = (fun x => if f x then g x else !(g x)) := by
    funext x; cases f x <;> cases g x <;> rfl
  rw [heq]; exact isPolyTime_cond hf hg (isPolyTime_comp hg isPolyTime_not)

/- ### `isPolyTime_listFold`: Bounded-State Fold over a `List Bool` -/

/-- Bounded fold over a `List Bool` with constant context `a : α` and accumulator `st : σ`. -/
def listFold {α σ : Type} (step : α × σ × Bool → σ) (p : α × σ × List Bool) : σ :=
  p.2.2.foldl (fun s b => step (p.1, s, b)) p.2.1

lemma listFold_eq_foldl {α σ : Type} (step : α × σ × Bool → σ) (a : α) (st : σ) (bs : List Bool) :
    listFold step (a, st, bs) = bs.foldl (fun s b => step (a, s, b)) st := rfl

private inductive LFStack | inp | aDel | aBak | st | out deriving DecidableEq
private inductive LFLabel | readA | readSt | loop | pushSt | pushA | restA | readM | drainA | revOut
  deriving DecidableEq

private instance : Fintype LFStack :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun | 0 => .inp | 1 => .aDel | 2 => .aBak | 3 => .st | 4 => .out
      invFun := fun | .inp => 0 | .aDel => 1 | .aBak => 2 | .st => 3 | .out => 4
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private instance : Fintype LFLabel :=
  Fintype.ofEquiv (Fin 9)
    { toFun := fun
        | 0 => .readA | 1 => .readSt | 2 => .loop | 3 => .pushSt | 4 => .pushA
        | 5 => .restA | 6 => .readM | 7 => .drainA | 8 => .revOut
      invFun := fun
        | .readA => 0 | .readSt => 1 | .loop => 2 | .pushSt => 3 | .pushA => 4
        | .restA => 5 | .readM => 6 | .drainA => 7 | .revOut => 8
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private def mkLFStk (s0 s1 s2 s3 s4 : List Bool) : ∀ _ : LFStack, List Bool
  | .inp => s0 | .aDel => s1 | .aBak => s2 | .st => s3 | .out => s4

private lemma upd_LF_inp (s0 s0' s1 s2 s3 s4 : List Bool) :
    Function.update (mkLFStk s0 s1 s2 s3 s4) .inp s0' = mkLFStk s0' s1 s2 s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_LF_aDel (s0 s1 s1' s2 s3 s4 : List Bool) :
    Function.update (mkLFStk s0 s1 s2 s3 s4) .aDel s1' = mkLFStk s0 s1' s2 s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_LF_aBak (s0 s1 s2 s2' s3 s4 : List Bool) :
    Function.update (mkLFStk s0 s1 s2 s3 s4) .aBak s2' = mkLFStk s0 s1 s2' s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_LF_st (s0 s1 s2 s3 s3' s4 : List Bool) :
    Function.update (mkLFStk s0 s1 s2 s3 s4) .st s3' = mkLFStk s0 s1 s2 s3' s4 := by
  funext k; cases k <;> rfl
private lemma upd_LF_out (s0 s1 s2 s3 s4 s4' : List Bool) :
    Function.update (mkLFStk s0 s1 s2 s3 s4) .out s4' = mkLFStk s0 s1 s2 s3 s4' := by
  funext k; cases k <;> rfl

/-- If `step` is poly-time and all intermediate accumulator states along any prefix of `bs`
have encoded bit-length bounded by `Q(|input|)`, then `listFold step` is poly-time. -/
theorem isPolyTime_listFold {α σ : Type} [BitstringEncoding α] [BitstringEncoding σ]
    (step : α × σ × Bool → σ) (hstep : IsPolyTime step) (Q : Polynomial ℕ)
    (hQ : ∀ (a : α) (st : σ) (bs pref : List Bool), pref <+: bs →
      (bitEncode (listFold step (a, st, pref))).length ≤ Q.eval (bitEncode (a, st, bs)).length) :
    IsPolyTime (listFold step) := by
  obtain ⟨m⟩ := hstep
  let M := m.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  let tm : FinTM2 :=
    { K := LFStack ⊕ M.K
      k₀ := .inl .inp
      k₁ := .inl .out
      Γ := Sum.elim (fun _ => Bool) M.Γ
      Λ := LFLabel ⊕ M.Λ
      main := .inl .readA
      σ := Option Bool × M.σ
      initialState := (none, M.initialState)
      Γk₀Fin := Bool.fintype
      m := fun
        | .inr l => embedStmt (Γ_H := fun _ : LFStack => Bool) (fun _ => .readM) (M.m l)
        | .inl .readA =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop (.inl .inp) (fun s o => (o, s.2))
                  (.push (.inl .aDel) (fun _ => true)
                    (.push (.inl .aDel) (fun s => s.1.getD false)
                      (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readA)))))
                (.push (.inl .aDel) (fun _ => false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readSt))))
        | .inl .readSt =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop (.inl .inp) (fun s o => (o, s.2))
                  (.push (.inl .st) (fun s => s.1.getD false)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readSt))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loop)))
        | .inl .loop =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.pop (.inl .inp) (fun s o => (o, s.2))
                  (.pop (.inl .inp) (fun s _ => s)
                    (.push (.inr M.k₀) (fun s => m.inputAlphabet.invFun (s.1.getD false))
                      (.push (.inr M.k₀) (fun _ => m.inputAlphabet.invFun false)
                        (.load (fun s => (none, s.2)) (.goto fun _ => .inl .pushSt))))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .drainA)))
        | .inl .pushSt =>
            .pop (.inl .st) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inr M.k₀) (fun s => m.inputAlphabet.invFun (s.1.getD false))
                  (.push (.inr M.k₀) (fun _ => m.inputAlphabet.invFun true)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .pushSt))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .pushA)))
        | .inl .pushA =>
            .pop (.inl .aDel) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .aBak) (fun s => s.1.getD false)
                  (.push (.inr M.k₀) (fun s => m.inputAlphabet.invFun (s.1.getD false))
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .pushA))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .restA)))
        | .inl .restA =>
            .pop (.inl .aBak) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .aDel) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .restA)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inr M.main)))
        | .inl .readM =>
            .pop (.inr M.k₁) (fun s o => (o.map m.outputAlphabet, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .st) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readM)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loop)))
        | .inl .drainA =>
            .pop (.inl .aDel) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .drainA))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .revOut)))
        | .inl .revOut =>
            .pop (.inl .st) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .out) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .revOut)))
                (.load (fun s => (none, s.2)) .halt)) }
  have hreadA : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readA), (none, M.initialState), mkStk (mkLFStk (delimit l ++ rest) acc [] [] []) (fun _ => [])⟩
        (some ⟨some (.inl .readSt), (none, M.initialState),
          mkStk (mkLFStk rest ((delimit l).reverse ++ acc) [] [] []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some (.inl .readA), (none, M.initialState),
            mkStk (mkLFStk (delimit [] ++ rest) acc [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .readSt), (none, M.initialState),
              mkStk (mkLFStk rest (false :: acc) [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, delimit, List.cons_append, List.nil_append,
            List.head?_cons, List.tail_cons]
          simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_aDel]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some (.inl .readA), (none, M.initialState),
            mkStk (mkLFStk (delimit (b :: l) ++ rest) acc [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .readA), (none, M.initialState),
              mkStk (mkLFStk (delimit l ++ rest) (b :: true :: acc) [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, delimit, List.cons_append,
            List.head?_cons, List.tail_cons]
          simp only [beq_self_eq_true, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_inp,
            update_mkStk_inl, upd_LF_aDel, update_mkStk_inl, upd_LF_aDel]; rfl
        have hr := ih rest (b :: true :: acc)
        have he : (delimit l).reverse ++ b :: true :: acc = (delimit (b :: l)).reverse ++ acc := by
          simp [delimit, List.append_assoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hreadSt : ∀ (l rest aD acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readSt), (none, M.initialState), mkStk (mkLFStk (delimit l ++ rest) aD [] acc []) (fun _ => [])⟩
        (some ⟨some (.inl .loop), (none, M.initialState), mkStk (mkLFStk rest aD [] (l.reverse ++ acc) []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest aD acc
        have hs : tm.step ⟨some (.inl .readSt), (none, M.initialState),
            mkStk (mkLFStk (delimit [] ++ rest) aD [] acc []) (fun _ => [])⟩ =
            some ⟨some (.inl .loop), (none, M.initialState), mkStk (mkLFStk rest aD [] acc []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readSt)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, delimit, List.cons_append, List.nil_append,
            List.head?_cons, List.tail_cons]
          simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest aD acc
        have hs : tm.step ⟨some (.inl .readSt), (none, M.initialState),
            mkStk (mkLFStk (delimit (b :: l) ++ rest) aD [] acc []) (fun _ => [])⟩ =
            some ⟨some (.inl .readSt), (none, M.initialState),
              mkStk (mkLFStk (delimit l ++ rest) aD [] (b :: acc) []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readSt)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, delimit, List.cons_append,
            List.head?_cons, List.tail_cons]
          simp only [beq_self_eq_true, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_inp,
            update_mkStk_inl, upd_LF_st]; rfl
        have hr := ih rest aD (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hpushSt : ∀ (l inp aD acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .pushSt), (none, M.initialState),
          mkStk (mkLFStk inp aD [] l []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl .pushA), (none, M.initialState),
          mkStk (mkLFStk inp aD [] [] []) (initList M ((delimitAux l.reverse acc).map m.inputAlphabet.invFun)).stk⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro inp aD acc
        have hs : tm.step ⟨some (.inl .pushSt), (none, M.initialState),
            mkStk (mkLFStk inp aD [] [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .pushA), (none, M.initialState),
              mkStk (mkLFStk inp aD [] [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .pushSt)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_st]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro inp aD acc
        have hs : tm.step ⟨some (.inl .pushSt), (none, M.initialState),
            mkStk (mkLFStk inp aD [] (b :: l) []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .pushSt), (none, M.initialState),
              mkStk (mkLFStk inp aD [] l []) (initList M ((true :: b :: acc).map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .pushSt)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_st, update_mkStk_inr, update_mkStk_inr]
          dsimp only [mkStk]; congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hr := ih inp aD (true :: b :: acc)
        have he : delimitAux l.reverse (true :: b :: acc) = delimitAux (b :: l).reverse acc := by
          rw [List.reverse_cons, delimitAux_snoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hpushA : ∀ (l inp bak acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .pushA), (none, M.initialState),
          mkStk (mkLFStk inp l bak [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl .restA), (none, M.initialState),
          mkStk (mkLFStk inp [] (l.reverse ++ bak) [] [])
            (initList M ((l.reverse ++ acc).map m.inputAlphabet.invFun)).stk⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro inp bak acc
        have hs : tm.step ⟨some (.inl .pushA), (none, M.initialState),
            mkStk (mkLFStk inp [] bak [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .restA), (none, M.initialState),
              mkStk (mkLFStk inp [] bak [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .pushA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aDel]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro inp bak acc
        have hs : tm.step ⟨some (.inl .pushA), (none, M.initialState),
            mkStk (mkLFStk inp (b :: l) bak [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .pushA), (none, M.initialState),
              mkStk (mkLFStk inp l (b :: bak) [] [])
                (initList M ((b :: acc).map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .pushA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aDel, update_mkStk_inl, upd_LF_aBak, update_mkStk_inr]
          dsimp only [mkStk]; congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hr := ih inp (b :: bak) (b :: acc)
        have he1 : l.reverse ++ b :: bak = (b :: l).reverse ++ bak := by simp
        have he2 : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he1, he2] at hr; exact evalsToInTime_step hs hr
  have hrestA : ∀ (l inp aD : List Bool) (sM : ∀ k, List (M.Γ k)),
      EvalsToInTime tm.step
        ⟨some (.inl .restA), (none, M.initialState), mkStk (mkLFStk inp aD l [] []) sM⟩
        (some ⟨some (.inr M.main), (none, M.initialState), mkStk (mkLFStk inp (l.reverse ++ aD) [] [] []) sM⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro inp aD sM
        have hs : tm.step ⟨some (.inl .restA), (none, M.initialState), mkStk (mkLFStk inp aD [] [] []) sM⟩ =
            some ⟨some (.inr M.main), (none, M.initialState), mkStk (mkLFStk inp aD [] [] []) sM⟩ := by
          change some (TM2.stepAux (tm.m (.inl .restA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aBak]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro inp aD sM
        have hs : tm.step ⟨some (.inl .restA), (none, M.initialState), mkStk (mkLFStk inp aD (b :: l) [] []) sM⟩ =
            some ⟨some (.inl .restA), (none, M.initialState), mkStk (mkLFStk inp (b :: aD) l [] []) sM⟩ := by
          change some (TM2.stepAux (tm.m (.inl .restA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aBak, update_mkStk_inl, upd_LF_aDel]; rfl
        have hr := ih inp (b :: aD) sM
        have he : l.reverse ++ b :: aD = (b :: l).reverse ++ aD := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hreadM : ∀ (l inp aD acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readM), (none, M.initialState),
          mkStk (mkLFStk inp aD [] acc []) (haltList M (l.map m.outputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl .loop), (none, M.initialState),
          mkStk (mkLFStk inp aD [] (l.reverse ++ acc) []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro inp aD acc
        have hs : tm.step ⟨some (.inl .readM), (none, M.initialState),
            mkStk (mkLFStk inp aD [] acc []) (haltList M ([].map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .loop), (none, M.initialState), mkStk (mkLFStk inp aD [] acc []) (fun _ => [])⟩ := by
          have hhd : (haltList M ([].map m.outputAlphabet.invFun)).stk M.k₁ = [] := by simp [haltList]
          change some (TM2.stepAux (tm.m (.inl .readM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim]
          rw [hhd]; simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; erw [update_mkStk_inr]; congr 1
          funext k
          by_cases hk : k = M.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro inp aD acc
        have hs : tm.step ⟨some (.inl .readM), (none, M.initialState),
            mkStk (mkLFStk inp aD [] acc []) (haltList M ((b :: l).map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .readM), (none, M.initialState),
              mkStk (mkLFStk inp aD [] (b :: acc) []) (haltList M (l.map m.outputAlphabet.invFun)).stk⟩ := by
          have hhd : (haltList M ((b :: l).map m.outputAlphabet.invFun)).stk M.k₁ =
              m.outputAlphabet.invFun b :: l.map m.outputAlphabet.invFun := by simp [haltList]
          change some (TM2.stepAux (tm.m (.inl .readM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim]
          rw [hhd]; simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true,
            Option.getD_some, List.tail_cons]
          congr 1; congr 1; erw [update_mkStk_inr, update_mkStk_inl, upd_LF_st]
          dsimp only [mkStk]; congr 1
          · simp [mkLFStk, m.outputAlphabet.apply_symm_apply]
          · funext k
            by_cases hk : k = M.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hr := ih inp aD (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hdrainA : ∀ (l st : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .drainA), (none, M.initialState), mkStk (mkLFStk [] l [] st []) (fun _ => [])⟩
        (some ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] st []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro st
        have hs : tm.step ⟨some (.inl .drainA), (none, M.initialState), mkStk (mkLFStk [] [] [] st []) (fun _ => [])⟩ =
            some ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] st []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .drainA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aDel]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro st
        have hs : tm.step ⟨some (.inl .drainA), (none, M.initialState), mkStk (mkLFStk [] (b :: l) [] st []) (fun _ => [])⟩ =
            some ⟨some (.inl .drainA), (none, M.initialState), mkStk (mkLFStk [] l [] st []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .drainA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aDel]
        exact evalsToInTime_step hs (ih st)
  have hrevOut : ∀ (l acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] l acc) (fun _ => [])⟩
        (some ⟨none, (none, M.initialState), mkStk (mkLFStk [] [] [] [] (l.reverse ++ acc)) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] [] acc) (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState), mkStk (mkLFStk [] [] [] [] acc) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .revOut)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_st]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] (b :: l) acc) (fun _ => [])⟩ =
            some ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] l (b :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .revOut)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_st, update_mkStk_inl, upd_LF_out]; rfl
        have hr := ih (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hloop : ∀ (a : α) (B : ℕ) (bs : List Bool) (st : σ),
      (∀ pref : List Bool, pref <+: bs → (bitEncode (listFold step (a, st, pref))).length ≤ B) →
      EvalsToInTime tm.step
        ⟨some (.inl .loop), (none, M.initialState),
          mkStk (mkLFStk (bitEncode bs) (delimit (bitEncode a)).reverse [] (bitEncode st).reverse []) (fun _ => [])⟩
        (some ⟨some (.inl .drainA), (none, M.initialState),
          mkStk (mkLFStk [] (delimit (bitEncode a)).reverse [] (bitEncode (listFold step (a, st, bs))).reverse []) (fun _ => [])⟩)
        (bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
          m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1) := by
    intro a B bs
    induction bs with
    | nil =>
        intro st _
        have hs : tm.step ⟨some (.inl .loop), (none, M.initialState),
            mkStk (mkLFStk [] (delimit (bitEncode a)).reverse [] (bitEncode st).reverse []) (fun _ => [])⟩ =
            some ⟨some (.inl .drainA), (none, M.initialState),
              mkStk (mkLFStk [] (delimit (bitEncode a)).reverse [] (bitEncode st).reverse []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .loop)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp]
        exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
    | cons b bs ih =>
        intro st hB
        let st' := step (a, st, b)
        have hstB : (bitEncode st).length ≤ B := hB [] (List.nil_prefix)
        have hst'B : (bitEncode st').length ≤ B := hB [b] ⟨bs, rfl⟩
        have hB' : ∀ pref : List Bool, pref <+: bs →
            (bitEncode (listFold step (a, st', pref))).length ≤ B := by
          intro pref hp
          rcases hp with ⟨suf, rfl⟩
          exact hB (b :: pref) ⟨suf, rfl⟩
        have hs0 : tm.step ⟨some (.inl .loop), (none, M.initialState),
            mkStk (mkLFStk (bitEncode (b :: bs)) (delimit (bitEncode a)).reverse [] (bitEncode st).reverse []) (fun _ => [])⟩ =
            some ⟨some (.inl .pushSt), (none, M.initialState),
              mkStk (mkLFStk (bitEncode bs) (delimit (bitEncode a)).reverse [] (bitEncode st).reverse [])
                (initList M ([false, b].map m.inputAlphabet.invFun)).stk⟩ := by
          rw [bitEncode_listBool_cons]
          change some (TM2.stepAux (tm.m (.inl .loop)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true]
          congr 1; congr 1
          erw [update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_inp,
            update_mkStk_inr, update_mkStk_inr]
          dsimp only [mkStk]; congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList, Function.update, mkLFStk]
          · simp [initList, Function.update, hk]
        have r1 := hpushSt (bitEncode st).reverse (bitEncode bs) (delimit (bitEncode a)).reverse [false, b]
        rw [List.reverse_reverse, delimitAux_false, List.length_reverse] at r1
        have r2 := hpushA (delimit (bitEncode a)).reverse (bitEncode bs) [] (delimit (bitEncode st) ++ [b])
        rw [List.reverse_reverse, List.append_nil, List.length_reverse] at r2
        have harg : delimit (bitEncode a) ++ (delimit (bitEncode st) ++ [b]) = bitEncode (a, st, b) := by
          simp [bitEncode, BitstringEncoding.toEncoding]
        rw [harg] at r2
        have r3 := hrestA (delimit (bitEncode a)) (bitEncode bs) []
          (initList M ((bitEncode (a, st, b)).map m.inputAlphabet.invFun)).stk
        rw [List.append_nil] at r3
        have r4 := evalsToInTime_embed (Γ_H := fun _ : LFStack => Bool)
          (fun _ => .readM) tm.m (fun _ => rfl) none
          (mkLFStk (bitEncode bs) (delimit (bitEncode a)).reverse [] [] []) (m.outputsFun (a, st, b))
        have r5 := hreadM (bitEncode st') (bitEncode bs) (delimit (bitEncode a)).reverse []
        rw [List.append_nil] at r5
        have r6 := ih st' hB'
        have hch := evalsToInTime_step hs0 (evalsToInTime_trans (evalsToInTime_trans
          (evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans r1 r2) r3) r4) r5) r6)
        have harglen : (bitEncode (a, st, b)).length ≤ (delimit (bitEncode a)).length + 2 * B + 2 := by
          have hdst := length_delimit (bitEncode st)
          rw [← harg, List.length_append, List.length_append, List.length_singleton]
          omega
        have htm : m.time.eval (bitEncode (a, st, b)).length ≤
            m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2) :=
          poly_eval_mono m.time harglen
        have hbd :
            (bitEncode st).length + 1 + ((delimit (bitEncode a)).length + 1) +
              ((delimit (bitEncode a)).length + 1) + m.time.eval (bitEncode (a, st, b)).length +
              ((bitEncode st').length + 1) +
              (bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
                m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1) + 1 ≤
            (b :: bs).length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
              m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1 := by
          rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        exact evalsToInTime_mono hch (by
          change (bitEncode st).length + 1 + ((delimit (bitEncode a)).length + 1) +
              ((delimit (bitEncode a)).length + 1) + m.time.eval (bitEncode (a, st, b)).length +
              ((bitEncode st').length + 1) +
              (bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
                m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1) + 1 ≤ _
          exact hbd)
  let stepArgPoly : Polynomial ℕ := Polynomial.X + Polynomial.C 2 * Q + Polynomial.C 2
  let perIterPoly : Polynomial ℕ :=
    Polynomial.C 2 * Q + Polynomial.C 2 * Polynomial.X + Polynomial.C 5 + m.time.comp stepArgPoly
  let T : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Q + Polynomial.C 5 + Polynomial.X * perIterPoly
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun ⟨a, st, bs⟩ => by
      let N := (bitEncode (a, st, bs)).length
      let B := Q.eval N
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (a, st, bs))) =
          ⟨some (.inl .readA), (none, M.initialState),
            mkStk (mkLFStk (delimit (bitEncode a) ++ (delimit (bitEncode st) ++ bitEncode bs)) [] [] [] [])
              (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | inl k => cases k <;> (simp [tm, mkStk, mkLFStk, bitEncode_pair_eq]; try rfl)
        | inr k => simp [tm, mkStk]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (listFold step (a, st, bs)))) =
          ⟨none, (none, M.initialState),
            mkStk (mkLFStk [] [] [] [] (bitEncode (listFold step (a, st, bs)))) (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | inl k => cases k <;> (simp [tm, mkStk, mkLFStk]; try rfl)
        | inr k => simp [tm, mkStk]
      have r1 := hreadA (bitEncode a) (delimit (bitEncode st) ++ bitEncode bs) []
      have r2 := hreadSt (bitEncode st) (bitEncode bs) (delimit (bitEncode a)).reverse []
      simp only [List.append_nil] at r1 r2
      have r3 := hloop a B bs st (fun pref hp => hQ a st bs pref hp)
      have r4 := hdrainA (delimit (bitEncode a)).reverse (bitEncode (listFold step (a, st, bs))).reverse
      have r5 := hrevOut (bitEncode (listFold step (a, st, bs))).reverse []
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r4 r5
      have hch := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans
        (evalsToInTime_trans r1 r2) r3) r4) r5
      rw [← hinit, ← hhalt] at hch
      have hN : N = (delimit (bitEncode a)).length + (delimit (bitEncode st)).length + 3 * bs.length := by
        change (delimit (bitEncode a) ++ (delimit (bitEncode st) ++ bitEncode bs)).length = _
        rw [List.length_append, List.length_append, length_bitEncode_listBool]; omega
      have hda_len : (delimit (bitEncode a)).length = 2 * (bitEncode a).length + 1 := length_delimit _
      have hdst_len : (delimit (bitEncode st)).length = 2 * (bitEncode st).length + 1 := length_delimit _
      have hda_le : (delimit (bitEncode a)).length ≤ N := by omega
      have hbs_le : bs.length ≤ N := by omega
      have hfin_le : (bitEncode (listFold step (a, st, bs))).length ≤ B := hQ a st bs bs (List.prefix_refl _)
      have htm_le : m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2) ≤
          (m.time.comp stepArgPoly).eval N := by
        rw [Polynomial.eval_comp]
        refine poly_eval_mono m.time ?_
        simp only [stepArgPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, B]
        omega
      have hper_le : 2 * B + 2 * (delimit (bitEncode a)).length + 5 +
          m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2) ≤ perIterPoly.eval N := by
        simp only [perIterPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        change 2 * B + 2 * (delimit (bitEncode a)).length + 5 +
            m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2) ≤
          2 * B + 2 * N + 5 + (m.time.comp stepArgPoly).eval N
        omega
      have hmul_le : bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
          m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) ≤ N * perIterPoly.eval N :=
        Nat.mul_le_mul hbs_le hper_le
      have hbd :
          (bitEncode a).length + 1 + ((bitEncode st).length + 1) +
            (bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
              m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1) +
            ((delimit (bitEncode a)).length + 1) +
            ((bitEncode (listFold step (a, st, bs))).length + 1) ≤ T.eval N := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        change _ ≤ 2 * N + B + 5 + N * perIterPoly.eval N
        omega
      exact evalsToInTime_mono hch hbd }⟩

/- ### Leaf List & Nat Primitives -/

/-- `List.cons : Bool × List Bool → List Bool` is literally the identity on `bitEncode`! -/
theorem isPolyTime_list_cons : IsPolyTime (fun p : Bool × List Bool => p.1 :: p.2) := by
  let idm := idComputableInPolyTime (bitEncode : Bool × List Bool → List Bool)
  refine ⟨{
    tm := idm.tm
    inputAlphabet := idm.inputAlphabet
    outputAlphabet := idm.outputAlphabet
    time := idm.time
    outputsFun := fun ⟨b, l⟩ => idm.outputsFun (b, l) }⟩

/-- `List.isEmpty : List Bool → Bool` is computable in linear time. -/
theorem isPolyTime_list_isEmpty : IsPolyTime (fun l : List Bool => l.isEmpty) := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Fin 2, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop () (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.load (fun _ => none) (.goto fun _ => 1))
              (.push () (fun _ => true) (.load (fun _ => none) .halt)))
        | 1 => .pop () (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.load (fun _ => none) (.goto fun _ => 1))
              (.push () (fun _ => false) (.load (fun _ => none) .halt))) }
  have hdrain : ∀ l : List Bool,
      EvalsToInTime tm.step ⟨some 1, none, fun _ => l⟩
        (some ⟨none, none, fun _ => [false]⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        have hs : tm.step ⟨some 1, none, fun _ => []⟩ = some ⟨none, none, fun _ => [false]⟩ := by
          change some (TM2.stepAux (tm.m 1) none (fun _ => [])) = _
          simp only [tm, TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        have hs : tm.step ⟨some 1, none, fun _ => b :: l⟩ = some ⟨some 1, none, fun _ => l⟩ := by
          change some (TM2.stepAux (tm.m 1) none (fun _ => b :: l)) = _
          simp only [tm, TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1
        exact evalsToInTime_step hs ih
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun l => by
      change EvalsToInTime tm.step
        (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)))
        (some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode l.isEmpty))))
        ((Polynomial.X + Polynomial.C 1).eval (bitEncode l).length)
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
          ⟨some 0, none, fun _ => bitEncode l⟩ := by
        change initList tm (List.map id (bitEncode l)) = _; rw [List.map_id]; rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode l.isEmpty)) =
          ⟨none, none, fun _ => [l.isEmpty]⟩ := by
        change haltList tm (List.map id (bitEncode l.isEmpty)) = _; rw [List.map_id]; rfl
      rw [hinit, hhalt]
      cases l with
      | nil =>
          have hs : tm.step ⟨some 0, none, fun _ => []⟩ = some ⟨none, none, fun _ => [true]⟩ := by
            change some (TM2.stepAux (tm.m 0) none (fun _ => [])) = _
            simp only [tm, TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
            congr 1
          exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
      | cons b l =>
          rw [bitEncode_listBool_cons]
          have hs : tm.step ⟨some 0, none, fun _ => true :: b :: false :: bitEncode l⟩ =
              some ⟨some 1, none, fun _ => b :: false :: bitEncode l⟩ := by
            change some (TM2.stepAux (tm.m 0) none (fun _ => true :: b :: false :: bitEncode l)) = _
            simp only [tm, TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
            congr 1
          have hrun := evalsToInTime_step hs (hdrain (b :: false :: bitEncode l))
          exact evalsToInTime_mono hrun (by simp) }⟩

/-- `headD false : List Bool → Bool` is computable in linear time. -/
theorem isPolyTime_list_headD : IsPolyTime (fun l : List Bool => l.headD false) := by
  let tm2 : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Fin 2, main := 0,
      σ := Bool × Option Bool, initialState := (false, none),
      m := fun
        | 0 => .pop () (fun _ o => (false, o))
            (.branch (fun s => s.2.isSome)
              (.pop () (fun _ o => (o.getD false, none)) (.goto fun _ => 1))
              (.push () (fun _ => false) (.load (fun _ => (false, none)) .halt)))
        | 1 => .pop () (fun s o => (s.1, o))
            (.branch (fun s => s.2.isSome)
              (.load (fun s => (s.1, none)) (.goto fun _ => 1))
              (.push () (fun s => s.1) (.load (fun _ => (false, none)) .halt))) }
  have hdrain : ∀ (b : Bool) (l : List Bool),
      EvalsToInTime tm2.step ⟨some 1, (b, none), fun _ => l⟩
        (some ⟨none, (false, none), fun _ => [b]⟩) (l.length + 1) := by
    intro b l; induction l with
    | nil =>
        have hs : tm2.step ⟨some 1, (b, none), fun _ => []⟩ = some ⟨none, (false, none), fun _ => [b]⟩ := by
          change some (TM2.stepAux (tm2.m 1) (b, none) (fun _ => [])) = _
          simp only [tm2, TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x l ih =>
        have hs : tm2.step ⟨some 1, (b, none), fun _ => x :: l⟩ = some ⟨some 1, (b, none), fun _ => l⟩ := by
          change some (TM2.stepAux (tm2.m 1) (b, none) (fun _ => x :: l)) = _
          simp only [tm2, TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1
        exact evalsToInTime_step hs ih
  refine ⟨{
    tm := tm2
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun l => by
      change EvalsToInTime tm2.step
        (initList tm2 (List.map (Equiv.refl Bool).invFun (bitEncode l)))
        (some (haltList tm2 (List.map (Equiv.refl Bool).invFun (bitEncode (l.headD false)))))
        ((Polynomial.X + Polynomial.C 1).eval (bitEncode l).length)
      have hinit : initList tm2 (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
          ⟨some 0, (false, none), fun _ => bitEncode l⟩ := by
        change initList tm2 (List.map id (bitEncode l)) = _; rw [List.map_id]; rfl
      have hhalt : haltList tm2 (List.map (Equiv.refl Bool).invFun (bitEncode (l.headD false))) =
          ⟨none, (false, none), fun _ => [l.headD false]⟩ := by
        change haltList tm2 (List.map id (bitEncode (l.headD false))) = _; rw [List.map_id]; rfl
      rw [hinit, hhalt]
      cases l with
      | nil =>
          have hs : tm2.step ⟨some 0, (false, none), fun _ => []⟩ =
              some ⟨none, (false, none), fun _ => [false]⟩ := by
            change some (TM2.stepAux (tm2.m 0) (false, none) (fun _ => [])) = _
            simp only [tm2, TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
            congr 1
          exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
      | cons b l =>
          rw [bitEncode_listBool_cons]
          have hs : tm2.step ⟨some 0, (false, none), fun _ => true :: b :: false :: bitEncode l⟩ =
              some ⟨some 1, (b, none), fun _ => false :: bitEncode l⟩ := by
            change some (TM2.stepAux (tm2.m 0) (false, none) (fun _ => true :: b :: false :: bitEncode l)) = _
            simp only [tm2, TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
            congr 1
          have hrun := evalsToInTime_step hs (hdrain b (false :: bitEncode l))
          exact evalsToInTime_mono hrun (by simp) }⟩

/-- `List.tail : List Bool → List Bool` is computable in constant time (1 step!). -/
theorem isPolyTime_list_tail : IsPolyTime (List.tail : List Bool → List Bool) := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Unit, initialState := (),
      m := fun _ => .pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) .halt)) }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun l =>
      { steps := 1
        evals_in_steps := by
          cases l with
          | nil => rfl
          | cons b l =>
              have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (b :: l))) =
                  ⟨some (), (), fun _ => true :: b :: false :: bitEncode l⟩ := by
                change initList tm (List.map id (bitEncode (b :: l))) = _
                rw [List.map_id, bitEncode_listBool_cons]; rfl
              have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
                  ⟨none, (), fun _ => bitEncode l⟩ := by
                change haltList tm (List.map id (bitEncode l)) = _; rw [List.map_id]; rfl
              change tm.step (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (b :: l)))) =
                some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)))
              rw [hinit, hhalt]
              change some (TM2.stepAux (tm.m ()) () (fun _ => true :: b :: false :: bitEncode l)) = _
              simp only [tm, TM2.stepAux, List.tail_cons]
              congr 1
        steps_le_m := by simp } }⟩

/-- `List.append : List Bool × List Bool → List Bool` is computable in linear time. -/
theorem isPolyTime_list_append : IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2) := by
  let tm : FinTM2 :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := fun _ => Bool, Λ := Fin 4, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ o => o)
                (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 0))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1)))
              (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 => .pop 2 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 2)))
              (.load (fun _ => none) (.goto fun _ => 3)))
        | 3 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 3)))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 s3 : List Bool) : ∀ _ : Fin 4, List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  have h0 : ∀ s0 s0' s1 s2 s3, Function.update (mkS s0 s1 s2 s3) 0 s0' = mkS s0' s1 s2 s3 := by
    intro s0 s0' s1 s2 s3; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2 s3, Function.update (mkS s0 s1 s2 s3) 1 s1' = mkS s0 s1' s2 s3 := by
    intro s0 s1 s1' s2 s3; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2' s3, Function.update (mkS s0 s1 s2 s3) 2 s2' = mkS s0 s1 s2' s3 := by
    intro s0 s1 s2 s2' s3; funext k; fin_cases k <;> rfl
  have h3 : ∀ s0 s1 s2 s3 s3', Function.update (mkS s0 s1 s2 s3) 3 s3' = mkS s0 s1 s2 s3' := by
    intro s0 s1 s2 s3 s3'; funext k; fin_cases k <;> rfl
  have hp0 : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS (delimit l ++ rest) acc [] []⟩
        (some ⟨some 1, none, mkS rest (l.reverse ++ acc) [] []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some 0, none, mkS (delimit [] ++ rest) acc [] []⟩ =
            some ⟨some 1, none, mkS rest acc [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkS, List.head?_cons, List.tail_cons, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some 0, none, mkS (delimit (b :: l) ++ rest) acc [] []⟩ =
            some ⟨some 0, none, mkS (delimit l ++ rest) (b :: acc) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkS,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some, h0, h1]; rfl
        have hr := ih rest (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp1 : ∀ (l s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS l s1 acc []⟩
        (some ⟨some 2, none, mkS [] s1 (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS [] s1 acc []⟩ = some ⟨some 2, none, mkS [] s1 acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS (b :: l) s1 acc []⟩ =
            some ⟨some 1, none, mkS l s1 (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h0, h2]; rfl
        have hr := ih s1 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp2 : ∀ (l s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS [] s1 l acc⟩
        (some ⟨some 3, none, mkS [] s1 [] (l.reverse ++ acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s1 acc
        have hs : tm.step ⟨some 2, none, mkS [] s1 [] acc⟩ = some ⟨some 3, none, mkS [] s1 [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h2]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s1 acc
        have hs : tm.step ⟨some 2, none, mkS [] s1 (b :: l) acc⟩ =
            some ⟨some 2, none, mkS [] s1 l (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h2, h3]; rfl
        have hr := ih s1 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp3 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 3, none, mkS [] l [] acc⟩
        (some ⟨none, none, mkS [] [] [] (l.reverse ++ acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] [] [] acc⟩ = some ⟨none, none, mkS [] [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h1]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] (b :: l) [] acc⟩ =
            some ⟨some 3, none, mkS [] l [] (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h1, h3]; rfl
        have hr := ih (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
    outputsFun := fun ⟨l1, l2⟩ => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (l1, l2))) =
          ⟨some 0, none, mkS (delimit (bitEncode l1) ++ bitEncode l2) [] [] []⟩ := by
        change initList tm (List.map id (bitEncode (l1, l2))) = _; rw [List.map_id]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (l1 ++ l2))) =
          ⟨none, none, mkS [] [] [] (bitEncode l1 ++ bitEncode l2)⟩ := by
        change haltList tm (List.map id (bitEncode (l1 ++ l2))) = _
        rw [List.map_id, bitEncode_listBool_append]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have r0 := hp0 (bitEncode l1) (bitEncode l2) []
      have r1 := hp1 (bitEncode l2) (bitEncode l1).reverse []
      have r2 := hp2 (bitEncode l2).reverse (bitEncode l1).reverse []
      have r3 := hp3 (bitEncode l1).reverse (bitEncode l2)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r0 r1 r2 r3
      have hch := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans r0 r1) r2) r3
      rw [← hinit, ← hhalt] at hch
      have hlen := length_bitEncode_pair l1 l2
      exact evalsToInTime_mono hch (by
        change _ ≤ (Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval (bitEncode (l1, l2)).length
        simp; omega) }⟩

/-- Exposing `Computability.encodeNat : ℕ → List Bool` as a `List Bool` is computable in linear time. -/
theorem isPolyTime_encodeNat : IsPolyTime (Computability.encodeNat : ℕ → List Bool) := by
  let tm : FinTM2 :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := fun _ => Bool, Λ := Fin 2, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 1 (fun _ => true)
                (.push 1 (fun v => v.getD false)
                  (.push 1 (fun _ => false) (.load (fun _ => none) (.goto fun _ => 0)))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1)))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 : List Bool) : ∀ _ : Fin 3, List Bool | 0 => s0 | 1 => s1 | 2 => s2
  have h0 : ∀ s0 s0' s1 s2, Function.update (mkS s0 s1 s2) 0 s0' = mkS s0' s1 s2 := by
    intro s0 s0' s1 s2; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2, Function.update (mkS s0 s1 s2) 1 s1' = mkS s0 s1' s2 := by
    intro s0 s1 s1' s2; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2', Function.update (mkS s0 s1 s2) 2 s2' = mkS s0 s1 s2' := by
    intro s0 s1 s2 s2'; funext k; fin_cases k <;> rfl
  have hp0 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS l acc []⟩
        (some ⟨some 1, none, mkS [] ((bitEncode l).reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 0, none, mkS [] acc []⟩ = some ⟨some 1, none, mkS [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 0, none, mkS (b :: l) acc []⟩ =
            some ⟨some 0, none, mkS l (false :: b :: true :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h0, h1]; rfl
        have hr := ih (false :: b :: true :: acc)
        have he : (bitEncode l).reverse ++ false :: b :: true :: acc =
            (bitEncode (b :: l)).reverse ++ acc := by
          rw [bitEncode_listBool_cons]; simp [List.append_assoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp1 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS [] l acc⟩
        (some ⟨none, none, mkS [] [] (l.reverse ++ acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 1, none, mkS [] [] acc⟩ = some ⟨none, none, mkS [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h1]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 1, none, mkS [] (b :: l) acc⟩ =
            some ⟨some 1, none, mkS [] l (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h1, h2]; rfl
        have hr := ih (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 2
    outputsFun := fun n => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode n)) =
          ⟨some 0, none, mkS (Computability.encodeNat n) [] []⟩ := by
        change initList tm (List.map id (Computability.encodeNat n)) = _; rw [List.map_id]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (Computability.encodeNat n))) =
          ⟨none, none, mkS [] [] (bitEncode (Computability.encodeNat n))⟩ := by
        change haltList tm (List.map id (bitEncode (Computability.encodeNat n))) = _; rw [List.map_id]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have r0 := hp0 (Computability.encodeNat n) []
      have r1 := hp1 (bitEncode (Computability.encodeNat n)).reverse []
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r0 r1
      have hch := evalsToInTime_trans r0 r1
      rw [← hinit, ← hhalt] at hch
      have hlen := length_bitEncode_listBool (Computability.encodeNat n)
      exact evalsToInTime_mono hch (by
        change _ ≤ (Polynomial.C 4 * Polynomial.X + Polynomial.C 2).eval (Computability.encodeNat n).length
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega) }⟩

end Combinators

/- ## Section 3: Derived Poly-Time Operations (Combinatorial via `listFold`) -/

section DerivedOps

/- ### Convenience Composition Helpers -/

lemma listFold_nil {α σ : Type} (step : α × σ × Bool → σ) (a : α) (st : σ) :
    listFold step (a, st, []) = st := rfl

lemma listFold_cons {α σ : Type} (step : α × σ × Bool → σ) (a : α) (st : σ) (b : Bool) (bs : List Bool) :
    listFold step (a, st, b :: bs) = listFold step (a, step (a, st, b), bs) := rfl

lemma isPolyTime_comp' {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => g (f x)) :=
  isPolyTime_comp hf hg

lemma isPolyTime_fst_of {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x).1) :=
  isPolyTime_comp hf isPolyTime_fst

lemma isPolyTime_snd_of {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x).2) :=
  isPolyTime_comp hf isPolyTime_snd

lemma isPolyTime_singleton {α : Type} [BitstringEncoding α] {f : α → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => [f x]) :=
  isPolyTime_comp' (isPolyTime_pair hf (isPolyTime_const ([] : List Bool))) isPolyTime_list_cons

lemma isPolyTime_cons_of {α : Type} [BitstringEncoding α] {f : α → Bool} {g : α → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x :: g x) :=
  isPolyTime_comp' (isPolyTime_pair hf hg) isPolyTime_list_cons

lemma isPolyTime_append_of {α : Type} [BitstringEncoding α] {f g : α → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x ++ g x) :=
  isPolyTime_comp' (isPolyTime_pair hf hg) isPolyTime_list_append

lemma isPolyTime_snoc_of {α : Type} [BitstringEncoding α] {f : α → List Bool} {g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x ++ [g x]) :=
  isPolyTime_append_of hf (isPolyTime_singleton hg)

lemma isPolyTime_not_of {α : Type} [BitstringEncoding α] {f : α → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => !(f x)) :=
  isPolyTime_comp' hf isPolyTime_not

lemma isPolyTime_headD_of {α : Type} [BitstringEncoding α] {f : α → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).headD false) :=
  isPolyTime_comp' hf isPolyTime_list_headD

lemma isPolyTime_tail_of {α : Type} [BitstringEncoding α] {f : α → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).tail) :=
  isPolyTime_comp' hf isPolyTime_list_tail

lemma isPolyTime_isEmpty_of {α : Type} [BitstringEncoding α] {f : α → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).isEmpty) :=
  isPolyTime_comp' hf isPolyTime_list_isEmpty

lemma length_bitEncode_bool (b : Bool) : (bitEncode b).length = 1 := rfl

lemma prefix_length_le {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂) : l₁.length ≤ l₂.length := by
  rcases h with ⟨t, rfl⟩; simp

/- ### 1. `delimit` and `popBlock` (Self-Delimiting Packing & Unpacking) -/

private def delimitStep (p : Bool × List Bool × Bool) : List Bool :=
  p.2.1 ++ [true, p.2.2]

private lemma listFold_delimitStep (a : Bool) (acc bs : List Bool) :
    listFold delimitStep (a, acc, bs) ++ [false] = acc ++ delimit bs := by
  induction bs generalizing acc with
  | nil => simp [listFold_nil, delimit]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [delimitStep]
      rw [ih (acc ++ [true, b])]; simp [delimit, List.append_assoc]

private lemma length_listFold_delimitStep (a : Bool) (acc bs : List Bool) :
    (listFold delimitStep (a, acc, bs)).length = acc.length + 2 * bs.length := by
  induction bs generalizing acc with
  | nil => simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [delimitStep]
      rw [ih (acc ++ [true, b])]; simp; omega

theorem isPolyTime_delimit : IsPolyTime delimit := by
  have hstep : IsPolyTime delimitStep :=
    isPolyTime_append_of (isPolyTime_fst_of isPolyTime_snd)
      (isPolyTime_cons_of (isPolyTime_const true) (isPolyTime_singleton (isPolyTime_snd_of isPolyTime_snd)))
  have hfold : IsPolyTime (listFold delimitStep) := by
    refine isPolyTime_listFold delimitStep hstep (Polynomial.C 2 * Polynomial.X) ?_
    intro a st bs pref hp
    have hplen := prefix_length_le hp
    rw [length_bitEncode_listBool, length_listFold_delimitStep,
      length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_bool,
      length_bitEncode_listBool, length_bitEncode_listBool]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have heq : delimit = fun l => listFold delimitStep (false, [], l) ++ [false] := by
    funext l; rw [listFold_delimitStep]; rfl
  rw [heq]
  exact isPolyTime_append_of
    (isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
      (isPolyTime_pair (isPolyTime_const ([] : List Bool)) isPolyTime_id)) hfold)
    (isPolyTime_const [false])

private abbrev PopState := (Bool × Bool) × (List Bool × List Bool)

private def popStep (p : Bool × PopState × Bool) : PopState :=
  let done := p.2.1.1.1
  let readBit := p.2.1.1.2
  let blk := p.2.1.2.1
  let rest := p.2.1.2.2
  let b := p.2.2
  if done then ((true, false), (blk, rest ++ [b]))
  else if readBit then ((false, false), (blk ++ [b], rest))
  else if b then ((false, true), (blk, rest))
  else ((true, false), (blk, rest))

/-- Parse one self-delimiting block from a raw `List Bool`, returning `(ok, blk, rest)`. -/
def popBlock (l : List Bool) : Bool × List Bool × List Bool :=
  let st := listFold popStep (false, ((false, false), ([], [])), l)
  (st.1.1, st.2.1, st.2.2)

private lemma length_popStep_sum (a : Bool) (st : PopState) (bs : List Bool) :
    (listFold popStep (a, st, bs)).2.1.length + (listFold popStep (a, st, bs)).2.2.length ≤
      st.2.1.length + st.2.2.length + bs.length := by
  induction bs generalizing st with
  | nil => simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]
      have h1 := ih (popStep (a, st, b))
      have h2 : (popStep (a, st, b)).2.1.length + (popStep (a, st, b)).2.2.length ≤
          st.2.1.length + st.2.2.length + 1 := by
        unfold popStep
        rcases st with ⟨⟨d, r⟩, ⟨blk, rest⟩⟩
        cases d <;> cases r <;> cases b <;> simp <;> omega
      simp only [List.length_cons]; omega

lemma length_popBlock_le (l : List Bool) :
    (popBlock l).2.1.length + (popBlock l).2.2.length ≤ l.length := by
  have h := length_popStep_sum false ((false, false), ([], [])) l
  simpa [popBlock] using h

lemma listFold_append (step : α × β × Bool → β) (a : α) (s : β) (l₁ l₂ : List Bool) :
    listFold step (a, s, l₁ ++ l₂) = listFold step (a, listFold step (a, s, l₁), l₂) :=
  List.foldl_append

private lemma listFold_popStep_delimit (a : Bool) (blk acc : List Bool) :
    listFold popStep (a, ((false, false), (acc, [])), delimit blk) =
      ((true, false), (acc ++ blk, [])) := by
  induction blk generalizing acc with
  | nil => simp [delimit, listFold_cons, listFold_nil, popStep]
  | cons b blk ih =>
      simp only [delimit]
      rw [listFold_cons, listFold_cons]
      dsimp only [popStep]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (acc ++ [b])]; simp [List.append_assoc]

private lemma listFold_popStep_done (a : Bool) (blk rest accR : List Bool) :
    listFold popStep (a, ((true, false), (blk, accR)), rest) =
      ((true, false), (blk, accR ++ rest)) := by
  induction rest generalizing accR with
  | nil => simp [listFold_nil]
  | cons b rest ih =>
      rw [listFold_cons]; dsimp only [popStep]
      simp only [↓reduceIte]
      rw [ih (accR ++ [b])]; simp [List.append_assoc]

lemma popBlock_delimit_append (blk rest : List Bool) :
    popBlock (delimit blk ++ rest) = (true, blk, rest) := by
  dsimp only [popBlock]
  rw [listFold_append, listFold_popStep_delimit, List.nil_append, listFold_popStep_done, List.nil_append]

theorem isPolyTime_popBlock : IsPolyTime popBlock := by
  have hSt : IsPolyTime (fun p : Bool × PopState × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hDone := isPolyTime_fst_of (isPolyTime_fst_of hSt)
  have hRead := isPolyTime_snd_of (isPolyTime_fst_of hSt)
  have hBlk := isPolyTime_fst_of (isPolyTime_snd_of hSt)
  have hRest := isPolyTime_snd_of (isPolyTime_snd_of hSt)
  have hB : IsPolyTime (fun p : Bool × PopState × Bool => p.2.2) := isPolyTime_snd_of isPolyTime_snd
  have hstep : IsPolyTime popStep := by
    unfold popStep
    exact isPolyTime_cond hDone
      (isPolyTime_pair (isPolyTime_const (true, false)) (isPolyTime_pair hBlk (isPolyTime_snoc_of hRest hB)))
      (isPolyTime_cond hRead
        (isPolyTime_pair (isPolyTime_const (false, false)) (isPolyTime_pair (isPolyTime_snoc_of hBlk hB) hRest))
        (isPolyTime_cond hB
          (isPolyTime_pair (isPolyTime_const (false, true)) (isPolyTime_pair hBlk hRest))
          (isPolyTime_pair (isPolyTime_const (true, false)) (isPolyTime_pair hBlk hRest))))
  have hfold : IsPolyTime (listFold popStep) := by
    refine isPolyTime_listFold popStep hstep (Polynomial.C 3 * Polynomial.X + Polynomial.C 15) ?_
    intro a st bs pref hp
    have hplen := prefix_length_le hp
    have hsum := length_popStep_sum a st pref
    have hstlen : (bitEncode (listFold popStep (a, st, pref))).length =
        10 + 6 * (listFold popStep (a, st, pref)).2.1.length +
          3 * (listFold popStep (a, st, pref)).2.2.length := by
      rcases listFold popStep (a, st, pref) with ⟨⟨d, r⟩, ⟨b1, b2⟩⟩
      simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool]; omega
    have hinplen : (bitEncode (a, st, bs)).length =
        14 + 2 * (6 * st.2.1.length + 3 * st.2.2.length + 10) + 3 * bs.length - 10 := by
      rcases st with ⟨⟨d, r⟩, ⟨b1, b2⟩⟩
      simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool]; omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  unfold popBlock
  have hrun : IsPolyTime (fun l : List Bool => listFold popStep (false, ((false, false), ([], [])), l)) :=
    isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
      (isPolyTime_pair (isPolyTime_const ((false, false), (([] : List Bool), ([] : List Bool)))) isPolyTime_id)) hfold
  exact isPolyTime_pair (isPolyTime_fst_of (isPolyTime_fst_of hrun)) (isPolyTime_snd_of hrun)

/- ### Packing & Unpacking 4-, 5-, and 6-Tuples of `List Bool` -/

def pack4 (p : (List Bool × List Bool) × (List Bool × List Bool)) : List Bool :=
  delimit p.1.1 ++ delimit p.1.2 ++ delimit p.2.1 ++ p.2.2

def unpack4 (x : List Bool) : Bool × (List Bool × List Bool) × (List Bool × List Bool) :=
  let r1 := popBlock x
  let r2 := popBlock r1.2.2
  let r3 := popBlock r2.2.2
  (r1.1 && r2.1 && r3.1, ((r1.2.1, r2.2.1), (r3.2.1, r3.2.2)))

def pack5 (p : (List Bool × List Bool) × (List Bool × (List Bool × List Bool))) : List Bool :=
  delimit p.1.1 ++ delimit p.1.2 ++ delimit p.2.1 ++ delimit p.2.2.1 ++ p.2.2.2

def unpack5 (x : List Bool) : Bool × (List Bool × List Bool) × (List Bool × (List Bool × List Bool)) :=
  let r1 := popBlock x
  let r2 := popBlock r1.2.2
  let r3 := popBlock r2.2.2
  let r4 := popBlock r3.2.2
  (r1.1 && r2.1 && r3.1 && r4.1, ((r1.2.1, r2.2.1), (r3.2.1, (r4.2.1, r4.2.2))))

def pack6 (p : ((List Bool × List Bool) × (List Bool × List Bool)) × (Bool × List Bool)) : List Bool :=
  delimit p.1.1.1 ++ delimit p.1.1.2 ++ delimit p.1.2.1 ++ delimit p.1.2.2 ++ delimit [p.2.1] ++ p.2.2

def unpack6 (x : List Bool) : Bool × ((List Bool × List Bool) × (List Bool × List Bool)) × (Bool × List Bool) :=
  let r1 := popBlock x
  let r2 := popBlock r1.2.2
  let r3 := popBlock r2.2.2
  let r4 := popBlock r3.2.2
  let r5 := popBlock r4.2.2
  (r1.1 && r2.1 && r3.1 && r4.1 && r5.1, (((r1.2.1, r2.2.1), (r3.2.1, r4.2.1)), (r5.2.1.headD false, r5.2.2)))

lemma unpack4_pack4 (a b c d : List Bool) :
    unpack4 (pack4 ((a, b), (c, d))) = (true, ((a, b), (c, d))) := by
  simp [unpack4, pack4, List.append_assoc, popBlock_delimit_append]

lemma unpack5_pack5 (a b c d e : List Bool) :
    unpack5 (pack5 ((a, b), (c, (d, e)))) = (true, ((a, b), (c, (d, e)))) := by
  simp [unpack5, pack5, List.append_assoc, popBlock_delimit_append]

lemma unpack6_pack6 (a b c d : List Bool) (bit : Bool) (pref : List Bool) :
    unpack6 (pack6 (((a, b), (c, d)), (bit, pref))) = (true, (((a, b), (c, d)), (bit, pref))) := by
  simp [unpack6, pack6, List.append_assoc, popBlock_delimit_append]

lemma unpack5_uN_le (x : List Bool) : (unpack5 x).2.1.1.length ≤ x.length := by
  have h := length_popBlock_le x; dsimp [unpack5]; omega

lemma unpack6_uN_uS_le (x : List Bool) :
    (unpack6 x).2.1.1.1.length + (unpack6 x).2.1.1.2.length ≤ x.length := by
  have h1 := length_popBlock_le x
  have h2 := length_popBlock_le (popBlock x).2.2
  dsimp [unpack6]; omega

theorem isPolyTime_pack4 : IsPolyTime pack4 := by
  unfold pack4
  exact isPolyTime_append_of
    (isPolyTime_append_of
      (isPolyTime_append_of
        (isPolyTime_comp' (isPolyTime_fst_of isPolyTime_fst) isPolyTime_delimit)
        (isPolyTime_comp' (isPolyTime_snd_of isPolyTime_fst) isPolyTime_delimit))
      (isPolyTime_comp' (isPolyTime_fst_of isPolyTime_snd) isPolyTime_delimit))
    (isPolyTime_snd_of isPolyTime_snd)

theorem isPolyTime_unpack4 : IsPolyTime unpack4 := by
  have h1 : IsPolyTime popBlock := isPolyTime_popBlock
  have h2 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h1)) isPolyTime_popBlock
  have h3 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h2)) isPolyTime_popBlock
  unfold unpack4
  exact isPolyTime_pair
    (isPolyTime_and (isPolyTime_and (isPolyTime_fst_of h1) (isPolyTime_fst_of h2)) (isPolyTime_fst_of h3))
    (isPolyTime_pair
      (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h1)) (isPolyTime_fst_of (isPolyTime_snd_of h2)))
      (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h3)) (isPolyTime_snd_of (isPolyTime_snd_of h3))))

theorem isPolyTime_pack5 : IsPolyTime pack5 := by
  unfold pack5
  exact isPolyTime_append_of
    (isPolyTime_append_of
      (isPolyTime_append_of
        (isPolyTime_append_of
          (isPolyTime_comp' (isPolyTime_fst_of isPolyTime_fst) isPolyTime_delimit)
          (isPolyTime_comp' (isPolyTime_snd_of isPolyTime_fst) isPolyTime_delimit))
        (isPolyTime_comp' (isPolyTime_fst_of isPolyTime_snd) isPolyTime_delimit))
      (isPolyTime_comp' (isPolyTime_fst_of (isPolyTime_snd_of isPolyTime_snd)) isPolyTime_delimit))
    (isPolyTime_snd_of (isPolyTime_snd_of isPolyTime_snd))

theorem isPolyTime_unpack5 : IsPolyTime unpack5 := by
  have h1 : IsPolyTime popBlock := isPolyTime_popBlock
  have h2 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h1)) isPolyTime_popBlock
  have h3 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h2)) isPolyTime_popBlock
  have h4 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h3)) isPolyTime_popBlock
  unfold unpack5
  exact isPolyTime_pair
    (isPolyTime_and (isPolyTime_and (isPolyTime_and (isPolyTime_fst_of h1) (isPolyTime_fst_of h2))
      (isPolyTime_fst_of h3)) (isPolyTime_fst_of h4))
    (isPolyTime_pair
      (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h1)) (isPolyTime_fst_of (isPolyTime_snd_of h2)))
      (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h3))
        (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h4)) (isPolyTime_snd_of (isPolyTime_snd_of h4)))))

theorem isPolyTime_pack6 : IsPolyTime pack6 := by
  unfold pack6
  exact isPolyTime_append_of
    (isPolyTime_append_of
      (isPolyTime_append_of
        (isPolyTime_append_of
          (isPolyTime_append_of
            (isPolyTime_comp' (isPolyTime_fst_of (isPolyTime_fst_of isPolyTime_fst)) isPolyTime_delimit)
            (isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_fst_of isPolyTime_fst)) isPolyTime_delimit))
          (isPolyTime_comp' (isPolyTime_fst_of (isPolyTime_snd_of isPolyTime_fst)) isPolyTime_delimit))
        (isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of isPolyTime_fst)) isPolyTime_delimit))
      (isPolyTime_comp' (isPolyTime_singleton (isPolyTime_fst_of isPolyTime_snd)) isPolyTime_delimit))
    (isPolyTime_snd_of isPolyTime_snd)

theorem isPolyTime_unpack6 : IsPolyTime unpack6 := by
  have h1 : IsPolyTime popBlock := isPolyTime_popBlock
  have h2 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h1)) isPolyTime_popBlock
  have h3 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h2)) isPolyTime_popBlock
  have h4 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h3)) isPolyTime_popBlock
  have h5 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h4)) isPolyTime_popBlock
  unfold unpack6
  exact isPolyTime_pair
    (isPolyTime_and (isPolyTime_and (isPolyTime_and (isPolyTime_and
      (isPolyTime_fst_of h1) (isPolyTime_fst_of h2))
      (isPolyTime_fst_of h3)) (isPolyTime_fst_of h4)) (isPolyTime_fst_of h5))
    (isPolyTime_pair
      (isPolyTime_pair
        (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h1)) (isPolyTime_fst_of (isPolyTime_snd_of h2)))
        (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h3)) (isPolyTime_fst_of (isPolyTime_snd_of h4))))
      (isPolyTime_pair
        (isPolyTime_headD_of (isPolyTime_fst_of (isPolyTime_snd_of h5)))
        (isPolyTime_snd_of (isPolyTime_snd_of h5))))

/- ### 2. List Comparison, Prefix, Splitting, Indexing, Replication, Unary Polynomials -/

private def lenEqStep (p : Bool × (Bool × List Bool) × Bool) : Bool × List Bool :=
  (p.2.1.1 && !p.2.1.2.isEmpty, p.2.1.2.tail)

def listLenEq (p : List Bool × List Bool) : Bool :=
  let st := listFold lenEqStep (false, (true, p.2), p.1)
  st.1 && st.2.isEmpty

private lemma listFold_lenEqStep_len (a : Bool) (ok : Bool) (rem bs : List Bool) :
    (listFold lenEqStep (a, (ok, rem), bs)).2.length ≤ rem.length := by
  induction bs generalizing ok rem with
  | nil => simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [lenEqStep]
      exact (ih _ rem.tail).trans (by simp)

private lemma listFold_lenEqStep_spec (a : Bool) (ok : Bool) (rem bs : List Bool) :
    ((listFold lenEqStep (a, (ok, rem), bs)).1 && (listFold lenEqStep (a, (ok, rem), bs)).2.isEmpty) =
      (ok && decide (bs.length = rem.length)) := by
  induction bs generalizing ok rem with
  | nil =>
      cases rem <;> cases ok <;> simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [lenEqStep]
      cases rem with
      | nil =>
          simp only [List.isEmpty_nil, Bool.not_true, Bool.and_false, List.tail_nil]
          rw [ih]; simp
      | cons r rem =>
          simp only [List.isEmpty_cons, Bool.not_false, Bool.and_true, List.tail_cons]
          rw [ih]
          cases ok <;> simp

lemma listLenEq_iff (l₁ l₂ : List Bool) : listLenEq (l₁, l₂) = true ↔ l₁.length = l₂.length := by
  unfold listLenEq; rw [listFold_lenEqStep_spec]; simp

theorem isPolyTime_listLenEq : IsPolyTime listLenEq := by
  have hSt : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hstep : IsPolyTime lenEqStep := by
    unfold lenEqStep
    exact isPolyTime_pair
      (isPolyTime_and (isPolyTime_fst_of hSt) (isPolyTime_not_of (isPolyTime_isEmpty_of (isPolyTime_snd_of hSt))))
      (isPolyTime_tail_of (isPolyTime_snd_of hSt))
  have hfold : IsPolyTime (listFold lenEqStep) := by
    refine isPolyTime_listFold lenEqStep hstep (Polynomial.X + Polynomial.C 4) ?_
    intro a ⟨ok, rem⟩ bs pref _
    have hle := listFold_lenEqStep_len a ok rem pref
    rcases hst : listFold lenEqStep (a, (ok, rem), pref) with ⟨ok', rem'⟩
    rw [hst] at hle
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hle ⊢
    omega
  unfold listLenEq
  have hrun := isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_pair (isPolyTime_const true) isPolyTime_snd) isPolyTime_fst)) hfold
  exact isPolyTime_and (isPolyTime_fst_of hrun) (isPolyTime_isEmpty_of (isPolyTime_snd_of hrun))

private def isPrefStep (p : Bool × (Bool × List Bool) × Bool) : Bool × List Bool :=
  (p.2.1.1 && !p.2.1.2.isEmpty && (p.2.1.2.headD false == p.2.2), p.2.1.2.tail)

def listIsPrefix (p : List Bool × List Bool) : Bool :=
  (listFold isPrefStep (false, (true, p.2), p.1)).1

private lemma listFold_isPrefStep_len (a : Bool) (ok : Bool) (rem bs : List Bool) :
    (listFold isPrefStep (a, (ok, rem), bs)).2.length ≤ rem.length := by
  induction bs generalizing ok rem with
  | nil => simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [isPrefStep]
      exact (ih _ rem.tail).trans (by simp)

private lemma listFold_isPrefStep_spec (a : Bool) (ok : Bool) (rem bs : List Bool) :
    (listFold isPrefStep (a, (ok, rem), bs)).1 = true ↔ (ok = true ∧ bs <+: rem) := by
  induction bs generalizing ok rem with
  | nil => simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [isPrefStep]
      rw [ih]
      cases rem with
      | nil => simp
      | cons r rem =>
          simp only [List.isEmpty_cons, Bool.not_false, Bool.and_true, List.headD_cons,
            List.tail_cons, Bool.and_eq_true, beq_iff_eq, List.cons_prefix_cons]
          tauto

lemma listIsPrefix_iff (pref w : List Bool) : listIsPrefix (pref, w) = true ↔ pref <+: w := by
  unfold listIsPrefix; rw [listFold_isPrefStep_spec]; simp

theorem isPolyTime_listIsPrefix : IsPolyTime listIsPrefix := by
  have hSt : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hRem := isPolyTime_snd_of hSt
  have hstep : IsPolyTime isPrefStep := by
    unfold isPrefStep
    exact isPolyTime_pair
      (isPolyTime_and
        (isPolyTime_and (isPolyTime_fst_of hSt) (isPolyTime_not_of (isPolyTime_isEmpty_of hRem)))
        (isPolyTime_beq_bool (isPolyTime_headD_of hRem) (isPolyTime_snd_of isPolyTime_snd)))
      (isPolyTime_tail_of hRem)
  have hfold : IsPolyTime (listFold isPrefStep) := by
    refine isPolyTime_listFold isPrefStep hstep (Polynomial.X + Polynomial.C 4) ?_
    intro a ⟨ok, rem⟩ bs pref _
    have hle := listFold_isPrefStep_len a ok rem pref
    rcases hst : listFold isPrefStep (a, (ok, rem), pref) with ⟨ok', rem'⟩
    rw [hst] at hle
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hle ⊢
    omega
  unfold listIsPrefix
  exact isPolyTime_fst_of (isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_pair (isPolyTime_const true) isPolyTime_snd) isPolyTime_fst)) hfold)

private def takeDropStep (p : Bool × (List Bool × List Bool) × Bool) : List Bool × List Bool :=
  if p.2.1.2.isEmpty then p.2.1
  else (p.2.1.1 ++ [p.2.1.2.headD false], p.2.1.2.tail)

def takeDrop (p : List Bool × List Bool) : List Bool × List Bool :=
  listFold takeDropStep (false, ([], p.2), p.1)

private lemma listFold_takeDropStep_spec (a : Bool) (acc rem u : List Bool) :
    listFold takeDropStep (a, (acc, rem), u) = (acc ++ rem.take u.length, rem.drop u.length) := by
  induction u generalizing acc rem with
  | nil => simp [listFold_nil]
  | cons _ u ih =>
      rw [listFold_cons]; dsimp only [takeDropStep]
      cases rem with
      | nil => simp [ih]
      | cons r rem =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
          rw [ih (acc ++ [r]) rem]
          simp [List.append_assoc]

lemma takeDrop_eq (u l : List Bool) : takeDrop (u, l) = (l.take u.length, l.drop u.length) := by
  unfold takeDrop; rw [listFold_takeDropStep_spec]; simp

theorem isPolyTime_takeDrop : IsPolyTime takeDrop := by
  have hSt : IsPolyTime (fun p : Bool × (List Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hTaken := isPolyTime_fst_of hSt
  have hRem := isPolyTime_snd_of hSt
  have hstep : IsPolyTime takeDropStep := by
    unfold takeDropStep
    exact isPolyTime_cond (isPolyTime_isEmpty_of hRem) hSt
      (isPolyTime_pair (isPolyTime_snoc_of hTaken (isPolyTime_headD_of hRem)) (isPolyTime_tail_of hRem))
  have hfold : IsPolyTime (listFold takeDropStep) := by
    refine isPolyTime_listFold takeDropStep hstep (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) ?_
    intro a ⟨acc, rem⟩ bs pref _
    rw [listFold_takeDropStep_spec]
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool,
      List.length_append, List.length_take, List.length_drop,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  unfold takeDrop
  exact isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_pair (isPolyTime_const ([] : List Bool)) isPolyTime_snd) isPolyTime_fst)) hfold

private def getDCountStep (p : Bool × List Bool × Bool) : List Bool :=
  if p.2.2 then p.2.1.tail else p.2.1

def getDCount (p : List Bool × List Bool) : Bool :=
  (listFold getDCountStep (false, p.1, p.2)).headD false

private lemma listFold_getDCountStep_eq (a : Bool) (w u : List Bool) :
    listFold getDCountStep (a, w, u) = w.drop (u.count true) := by
  induction u generalizing w with
  | nil => simp [listFold_nil]
  | cons b u ih =>
      rw [listFold_cons]; dsimp only [getDCountStep]
      rw [ih]
      cases b with
      | false => simp
      | true => simp [List.drop_tail]

lemma drop_headD_eq_getD (w : List Bool) (k : ℕ) : (w.drop k).headD false = w.getD k false := by
  induction w generalizing k with
  | nil => simp
  | cons x w ih =>
      cases k with
      | zero => simp
      | succ k => simp

lemma getDCount_eq (w u : List Bool) : getDCount (w, u) = w.getD (u.count true) false := by
  unfold getDCount; rw [listFold_getDCountStep_eq, drop_headD_eq_getD]

theorem isPolyTime_getDCount : IsPolyTime getDCount := by
  have hW : IsPolyTime (fun p : Bool × List Bool × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hB : IsPolyTime (fun p : Bool × List Bool × Bool => p.2.2) := isPolyTime_snd_of isPolyTime_snd
  have hstep : IsPolyTime getDCountStep := by
    unfold getDCountStep; exact isPolyTime_cond hB (isPolyTime_tail_of hW) hW
  have hfold : IsPolyTime (listFold getDCountStep) := by
    refine isPolyTime_listFold getDCountStep hstep Polynomial.X ?_
    intro a w bs pref _
    rw [listFold_getDCountStep_eq]
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool,
      List.length_drop, Polynomial.eval_X]
    omega
  unfold getDCount
  exact isPolyTime_headD_of (isPolyTime_comp'
    (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hfold)

private def repStep (c : Bool) (p : Bool × List Bool × Bool) : List Bool := c :: p.2.1

def mapConstList (c : Bool) (l : List Bool) : List Bool :=
  listFold (repStep c) (false, [], l)

private lemma listFold_repStep (c a : Bool) (acc l : List Bool) :
    listFold (repStep c) (a, acc, l) = List.replicate l.length c ++ acc := by
  induction l generalizing acc with
  | nil => simp [listFold_nil]
  | cons _ l ih =>
      rw [listFold_cons]; dsimp only [repStep]
      rw [ih (c :: acc), List.length_cons, List.replicate_succ']
      simp [List.append_assoc]

lemma mapConstList_eq (c : Bool) (l : List Bool) : mapConstList c l = List.replicate l.length c := by
  unfold mapConstList; rw [listFold_repStep]; simp

theorem isPolyTime_mapConstList (c : Bool) : IsPolyTime (mapConstList c) := by
  have hstep : IsPolyTime (repStep c) :=
    isPolyTime_cons_of (isPolyTime_const c) (isPolyTime_fst_of isPolyTime_snd)
  have hfold : IsPolyTime (listFold (repStep c)) := by
    refine isPolyTime_listFold (repStep c) hstep Polynomial.X ?_
    intro a st bs pref hp
    have hplen := prefix_length_le hp
    rw [listFold_repStep]
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool,
      List.length_append, List.length_replicate, Polynomial.eval_X]
    omega
  unfold mapConstList
  exact isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_const ([] : List Bool)) isPolyTime_id)) hfold

private def unaryMulStep (p : List Bool × List Bool × Bool) : List Bool := p.2.1 ++ p.1

def unaryMul (p : List Bool × List Bool) : List Bool :=
  listFold unaryMulStep (p.2, [], p.1)

private lemma length_listFold_unaryMulStep (v acc u : List Bool) :
    (listFold unaryMulStep (v, acc, u)).length = acc.length + u.length * v.length := by
  induction u generalizing acc with
  | nil => simp [listFold_nil]
  | cons _ u ih =>
      rw [listFold_cons]; dsimp only [unaryMulStep]
      rw [ih (acc ++ v)]
      simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

lemma length_unaryMul (u v : List Bool) : (unaryMul (u, v)).length = u.length * v.length := by
  unfold unaryMul; rw [length_listFold_unaryMulStep]; simp

lemma unaryMul_eq_replicate (u v : List Bool) (hv : v = List.replicate v.length true) :
    unaryMul (u, v) = List.replicate (u.length * v.length) true := by
  have haux : ∀ acc k, acc = List.replicate k true →
      listFold unaryMulStep (v, acc, u) = List.replicate (k + u.length * v.length) true := by
    induction u with
    | nil => intro acc k h; simp [listFold_nil, h]
    | cons _ u ih =>
        intro acc k h
        rw [listFold_cons]; dsimp only [unaryMulStep]
        rw [ih (acc ++ v) (k + v.length) (by rw [h, List.replicate_add]; conv_lhs => rw [hv])]
        congr 1; rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  simpa [unaryMul] using haux [] 0 rfl

theorem isPolyTime_unaryMul : IsPolyTime unaryMul := by
  have hstep : IsPolyTime unaryMulStep :=
    isPolyTime_append_of (isPolyTime_fst_of isPolyTime_snd) isPolyTime_fst
  have hfold : IsPolyTime (listFold unaryMulStep) := by
    refine isPolyTime_listFold unaryMulStep hstep (Polynomial.X + Polynomial.X * Polynomial.X) ?_
    intro v st bs pref hp
    have hplen := prefix_length_le hp
    rw [length_bitEncode_listBool, length_listFold_unaryMulStep]
    have hN : (bitEncode (v, st, bs)).length ≥ 3 * v.length + 3 * st.length + 3 * bs.length := by
      simp only [length_bitEncode_pair, length_bitEncode_listBool]; omega
    have hmul : pref.length * v.length ≤ bs.length * v.length := Nat.mul_le_mul_right _ hplen
    have hsq : 3 * (bs.length * v.length) ≤ (bitEncode (v, st, bs)).length * (bitEncode (v, st, bs)).length := by
      have h1 : bs.length ≤ (bitEncode (v, st, bs)).length := by omega
      have h2 : 3 * v.length ≤ (bitEncode (v, st, bs)).length := by omega
      calc 3 * (bs.length * v.length) = bs.length * (3 * v.length) := by ring
        _ ≤ _ := Nat.mul_le_mul h1 h2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    omega
  unfold unaryMul
  exact isPolyTime_comp' (isPolyTime_pair isPolyTime_snd
    (isPolyTime_pair (isPolyTime_const ([] : List Bool)) isPolyTime_fst)) hfold

/-- For any fixed polynomial `p : Polynomial ℕ`, `u ↦ List.replicate (p.eval u.length) true` is poly-time. -/
theorem isPolyTime_unaryPoly (p : Polynomial ℕ) :
    IsPolyTime (fun u : List Bool => List.replicate (p.eval u.length) true) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      have heq : (fun u : List Bool => List.replicate ((p + q).eval u.length) true) =
          (fun u : List Bool => List.replicate (p.eval u.length) true ++ List.replicate (q.eval u.length) true) := by
        funext u; rw [Polynomial.eval_add, List.replicate_add]
      rw [heq]; exact isPolyTime_append_of ihp ihq
  | monomial d c =>
      have hpow : ∀ k : ℕ, IsPolyTime (fun u : List Bool => List.replicate (u.length ^ k) true) := by
        intro k; induction k with
        | zero => simpa using isPolyTime_const [true]
        | succ k ihk =>
            have heq : (fun u : List Bool => List.replicate (u.length ^ (k + 1)) true) =
                (fun u : List Bool => unaryMul (mapConstList true u, List.replicate (u.length ^ k) true)) := by
              funext u
              rw [unaryMul_eq_replicate _ _ (by simp), mapConstList_eq, List.length_replicate,
                List.length_replicate, pow_succ']
            rw [heq]
            exact isPolyTime_comp' (isPolyTime_pair (isPolyTime_mapConstList true) ihk) isPolyTime_unaryMul
      have heq : (fun u : List Bool => List.replicate ((Polynomial.monomial d c).eval u.length) true) =
          (fun u : List Bool => unaryMul (List.replicate c true, List.replicate (u.length ^ d) true)) := by
        funext u
        rw [Polynomial.eval_monomial, unaryMul_eq_replicate _ _ (by simp),
          List.length_replicate, List.length_replicate]
      rw [heq]
      exact isPolyTime_comp' (isPolyTime_pair (isPolyTime_const (List.replicate c true)) (hpow d)) isPolyTime_unaryMul

/- ### 3. Fixed-Width Little-Endian Bit Arithmetic -/

/-- Little-endian binary value of a bitstring (no implicit trailing 1). -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * bitsToNat l

lemma bitsToNat_lt_two_pow (l : List Bool) : bitsToNat l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToNat]
  | cons b l ih => cases b <;> simp [bitsToNat, pow_succ] <;> omega

lemma testBit_bitsToNat (l : List Bool) (k : ℕ) :
    Nat.testBit (bitsToNat l) k = l.getD k false := by
  induction l generalizing k with
  | nil => simp [bitsToNat]
  | cons b l ih =>
      cases k with
      | zero => cases b <;> simp [bitsToNat, Nat.testBit_zero]
      | succ k =>
          rw [bitsToNat, Nat.testBit_succ]
          have hdiv : ((if b then 1 else 0) + 2 * bitsToNat l) / 2 = bitsToNat l := by
            cases b
            · simp
            · simp; omega
          rw [hdiv, ih]; rfl

lemma ofFn_testBit_bitsToNat (l : List Bool) :
    List.ofFn (fun k : Fin l.length => Nat.testBit (bitsToNat l) k.val) = l := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp only [List.getElem_ofFn, testBit_bitsToNat, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

lemma bitsToNat_replicate_false (n : ℕ) : bitsToNat (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bitsToNat, ih]

/-- Convert `j < 2 ^ n` to its fixed-width `n`-bit little-endian representation. -/
def natToBits (n j : ℕ) : List Bool :=
  List.ofFn fun k : Fin n => Nat.testBit j k.val

lemma length_natToBits (n j : ℕ) : (natToBits n j).length = n := by simp [natToBits]

lemma bitsToNat_natToBits {n j : ℕ} (hj : j < 2 ^ n) : bitsToNat (natToBits n j) = j := by
  induction n generalizing j with
  | zero =>
      have : j = 0 := by simp at hj; omega
      subst this; rfl
  | succ n ih =>
      have hcons : natToBits (n + 1) j = Nat.testBit j 0 :: natToBits n (j / 2) := by
        apply List.ext_getElem (by simp [natToBits])
        intro i hi _
        cases i with
        | zero => simp [natToBits]
        | succ i => simp [natToBits, Nat.testBit_succ]
      rw [hcons, bitsToNat, ih (by rw [pow_succ'] at hj; omega)]
      rw [Nat.testBit_zero]
      by_cases hmod : j % 2 = 1
      · simp [hmod]; omega
      · simp [hmod]; omega

lemma natToBits_bitsToNat (l : List Bool) : natToBits l.length (bitsToNat l) = l :=
  ofFn_testBit_bitsToNat l

lemma bitsToNat_encodePosNum (p : PosNum) : bitsToNat (Computability.encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
      simp only [Computability.encodePosNum, bitsToNat, Bool.false_eq_true, ↓reduceIte, zero_add, ih]
      rw [PosNum.cast_bit0]; ring
  | bit1 p ih =>
      simp only [Computability.encodePosNum, bitsToNat, ↓reduceIte, ih]
      rw [PosNum.cast_bit1]; ring

lemma bitsToNat_encodeNat (n : ℕ) : bitsToNat (Computability.encodeNat n) = n := by
  unfold Computability.encodeNat
  cases hn : (n : Num) with
  | zero =>
      have : n = 0 := by
        have := congrArg (fun x : Num => (x : ℕ)) hn
        simpa using this
      subst this; rfl
  | pos p =>
      have hval : (p : ℕ) = n := by
        have := congrArg (fun x : Num => (x : ℕ)) hn
        simpa using this.symm
      simpa [Computability.encodeNum, bitsToNat_encodePosNum] using hval

/- `incBits`: fixed-width little-endian increment -/
private def incStep (p : Bool × (Bool × List Bool) × Bool) : Bool × List Bool :=
  if p.2.1.1 then (p.2.2, p.2.1.2 ++ [!p.2.2]) else (false, p.2.1.2 ++ [p.2.2])

def incBits (l : List Bool) : List Bool :=
  (listFold incStep (false, (true, []), l)).2

private lemma listFold_incStep_spec (a : Bool) (c : Bool) (acc l : List Bool) :
    let r := listFold incStep (a, (c, acc), l)
    r.2.length = acc.length + l.length ∧
    ∃ tail, r.2 = acc ++ tail ∧ tail.length = l.length ∧
      bitsToNat tail + (if r.1 then 2 ^ l.length else 0) = bitsToNat l + (if c then 1 else 0) := by
  induction l generalizing c acc with
  | nil =>
      refine ⟨by simp [listFold_nil], [], by simp [listFold_nil], rfl, ?_⟩
      cases c <;> simp [listFold_nil, bitsToNat]
  | cons b l ih =>
      rw [listFold_cons]; dsimp only [incStep]
      cases c with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases ih false (acc ++ [b]) with ⟨hlen, tail, htail, htlen, hval⟩
          refine ⟨by rw [hlen]; simp; omega, b :: tail, by rw [htail]; simp [List.append_assoc],
            by simp [htlen], ?_⟩
          cases h1 : (listFold incStep (a, (false, acc ++ [b]), l)).1 <;>
            cases b <;>
            simp only [h1, bitsToNat, List.length_cons, pow_succ', Bool.false_eq_true, ↓reduceIte] at hval ⊢ <;>
            omega
      | true =>
          simp only [↓reduceIte]
          rcases ih b (acc ++ [!b]) with ⟨hlen, tail, htail, htlen, hval⟩
          refine ⟨by rw [hlen]; simp; omega, (!b) :: tail, by rw [htail]; simp [List.append_assoc],
            by simp [htlen], ?_⟩
          cases b <;>
          · simp only [Bool.not_false, Bool.not_true] at hval ⊢
            cases h1 : (listFold incStep (a, (_, acc ++ _), l)).1 <;>
            simp only [h1, bitsToNat, List.length_cons, pow_succ', Bool.false_eq_true, ↓reduceIte] at hval ⊢ <;>
            omega

lemma length_incBits (l : List Bool) : (incBits l).length = l.length := by
  have h := (listFold_incStep_spec false true [] l).1
  simpa [incBits] using h

lemma bitsToNat_incBits {l : List Bool} (hlt : bitsToNat l + 1 < 2 ^ l.length) :
    bitsToNat (incBits l) = bitsToNat l + 1 := by
  rcases (listFold_incStep_spec false true [] l).2 with ⟨tail, htail, _, hval⟩
  have heq : incBits l = tail := by simpa [incBits] using htail
  rw [heq]
  cases hc : (listFold incStep (false, (true, []), l)).1
  · simp [hc] at hval; exact hval
  · simp [hc] at hval; omega

theorem isPolyTime_incBits : IsPolyTime incBits := by
  have hSt : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hC := isPolyTime_fst_of hSt
  have hOut := isPolyTime_snd_of hSt
  have hB : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.2) := isPolyTime_snd_of isPolyTime_snd
  have hstep : IsPolyTime incStep := by
    unfold incStep
    exact isPolyTime_cond hC
      (isPolyTime_pair hB (isPolyTime_snoc_of hOut (isPolyTime_not_of hB)))
      (isPolyTime_pair (isPolyTime_const false) (isPolyTime_snoc_of hOut hB))
  have hfold : IsPolyTime (listFold incStep) := by
    refine isPolyTime_listFold incStep hstep (Polynomial.X + Polynomial.C 4) ?_
    intro a ⟨c, acc⟩ bs pref hp
    have hplen := prefix_length_le hp
    have hlen := (listFold_incStep_spec a c acc pref).1
    rcases hst : listFold incStep (a, (c, acc), pref) with ⟨c', out'⟩
    rw [hst] at hlen
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hlen ⊢
    omega
  unfold incBits
  exact isPolyTime_snd_of (isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_const (true, ([] : List Bool))) isPolyTime_id)) hfold)

/- `decBits`: fixed-width little-endian decrement returning `(underflow, out)` -/
private def decStep (p : Bool × (Bool × List Bool) × Bool) : Bool × List Bool :=
  if p.2.1.1 then (!p.2.2, p.2.1.2 ++ [!p.2.2]) else (false, p.2.1.2 ++ [p.2.2])

def decBits (l : List Bool) : Bool × List Bool :=
  listFold decStep (false, (true, []), l)

private lemma listFold_decStep_spec (a : Bool) (bor : Bool) (acc l : List Bool) :
    let r := listFold decStep (a, (bor, acc), l)
    r.2.length = acc.length + l.length ∧
    ∃ tail, r.2 = acc ++ tail ∧ tail.length = l.length ∧
      bitsToNat tail + (if bor then 1 else 0) = bitsToNat l + (if r.1 then 2 ^ l.length else 0) := by
  induction l generalizing bor acc with
  | nil =>
      refine ⟨by simp [listFold_nil], [], by simp [listFold_nil], rfl, ?_⟩
      cases bor <;> simp [listFold_nil, bitsToNat]
  | cons b l ih =>
      rw [listFold_cons]; dsimp only [decStep]
      cases bor with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases ih false (acc ++ [b]) with ⟨hlen, tail, htail, htlen, hval⟩
          refine ⟨by rw [hlen]; simp; omega, b :: tail, by rw [htail]; simp [List.append_assoc],
            by simp [htlen], ?_⟩
          cases h1 : (listFold decStep (a, (false, acc ++ [b]), l)).1 <;>
            cases b <;>
            simp only [h1, bitsToNat, List.length_cons, pow_succ', Bool.false_eq_true, ↓reduceIte] at hval ⊢ <;>
            omega
      | true =>
          simp only [↓reduceIte]
          rcases ih (!b) (acc ++ [!b]) with ⟨hlen, tail, htail, htlen, hval⟩
          refine ⟨by rw [hlen]; simp; omega, (!b) :: tail, by rw [htail]; simp [List.append_assoc],
            by simp [htlen], ?_⟩
          cases b <;>
          · simp only [Bool.not_false, Bool.not_true] at hval ⊢
            cases h1 : (listFold decStep (a, (_, acc ++ _), l)).1 <;>
            simp only [h1, bitsToNat, List.length_cons, pow_succ', Bool.false_eq_true, ↓reduceIte] at hval ⊢ <;>
            omega

lemma decBits_spec (l : List Bool) :
    (decBits l).2.length = l.length ∧
    ((bitsToNat l = 0 → (decBits l).1 = true) ∧
     (bitsToNat l > 0 → (decBits l).1 = false ∧ bitsToNat (decBits l).2 + 1 = bitsToNat l)) := by
  have h1 := (listFold_decStep_spec false true [] l).1
  rcases (listFold_decStep_spec false true [] l).2 with ⟨tail, htail, htlen, hval⟩
  have htail' : (decBits l).2 = tail := by simpa [decBits] using htail
  have hlt := bitsToNat_lt_two_pow tail
  rw [htlen] at hlt
  refine ⟨by simpa [decBits] using h1, ?_, ?_⟩
  · intro hz
    cases hu : (decBits l).1
    · change (listFold decStep (false, (true, []), l)).1 = false at hu
      simp [hu, hz] at hval
    · rfl
  · intro hpos
    cases hu : (decBits l).1
    · refine ⟨rfl, ?_⟩
      change (listFold decStep (false, (true, []), l)).1 = false at hu
      rw [htail']; simp [hu] at hval; omega
    · change (listFold decStep (false, (true, []), l)).1 = true at hu
      simp [hu] at hval
      have := bitsToNat_lt_two_pow l
      omega

theorem isPolyTime_decBits : IsPolyTime decBits := by
  have hSt : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hC := isPolyTime_fst_of hSt
  have hOut := isPolyTime_snd_of hSt
  have hB : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.2) := isPolyTime_snd_of isPolyTime_snd
  have hstep : IsPolyTime decStep := by
    unfold decStep
    exact isPolyTime_cond hC
      (isPolyTime_pair (isPolyTime_not_of hB) (isPolyTime_snoc_of hOut (isPolyTime_not_of hB)))
      (isPolyTime_pair (isPolyTime_const false) (isPolyTime_snoc_of hOut hB))
  have hfold : IsPolyTime (listFold decStep) := by
    refine isPolyTime_listFold decStep hstep (Polynomial.X + Polynomial.C 4) ?_
    intro a ⟨c, acc⟩ bs pref hp
    have hplen := prefix_length_le hp
    have hlen := (listFold_decStep_spec a c acc pref).1
    rcases hst : listFold decStep (a, (c, acc), pref) with ⟨c', out'⟩
    rw [hst] at hlen
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hlen ⊢
    omega
  unfold decBits
  exact isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_const (true, ([] : List Bool))) isPolyTime_id)) hfold

/- `allFalse`: checks if `bitsToNat l = 0` -/
private def allFalseStep (p : Bool × Bool × Bool) : Bool := p.2.1 && !p.2.2

def allFalse (l : List Bool) : Bool :=
  listFold allFalseStep (false, true, l)

private lemma listFold_allFalseStep (a ok : Bool) (l : List Bool) :
    listFold allFalseStep (a, ok, l) = true ↔ (ok = true ∧ bitsToNat l = 0) := by
  induction l generalizing ok with
  | nil => simp [listFold_nil, bitsToNat]
  | cons b l ih =>
      rw [listFold_cons]; dsimp only [allFalseStep]
      rw [ih]; cases b <;> cases ok <;> simp [bitsToNat]

lemma allFalse_iff (l : List Bool) : allFalse l = true ↔ bitsToNat l = 0 := by
  unfold allFalse; rw [listFold_allFalseStep]; simp

theorem isPolyTime_allFalse : IsPolyTime allFalse := by
  have hstep : IsPolyTime allFalseStep :=
    isPolyTime_and (isPolyTime_fst_of isPolyTime_snd)
      (isPolyTime_not_of (isPolyTime_snd_of isPolyTime_snd))
  have hfold : IsPolyTime (listFold allFalseStep) := by
    refine isPolyTime_listFold allFalseStep hstep (Polynomial.C 1) ?_
    intro a st bs pref _; simp [length_bitEncode_bool]
  unfold allFalse
  exact isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_const true) isPolyTime_id)) hfold

/- `ltBits`: single-pass little-endian `<` comparison on equal-length bitstrings -/
private def ltStep (p : Bool × (Bool × List Bool) × Bool) : Bool × List Bool :=
  let yb := p.2.1.2.headD false
  (if p.2.2 == yb then p.2.1.1 else yb, p.2.1.2.tail)

def ltBits (p : List Bool × List Bool) : Bool :=
  (listFold ltStep (false, (false, p.2), p.1)).1

private lemma listFold_ltStep_len (a acc : Bool) (y x : List Bool) :
    (listFold ltStep (a, (acc, y), x)).2.length ≤ y.length := by
  induction x generalizing acc y with
  | nil => simp [listFold_nil]
  | cons b x ih =>
      rw [listFold_cons]; dsimp only [ltStep]
      exact (ih _ y.tail).trans (by simp)

private lemma listFold_ltStep_spec (a acc : Bool) (x y : List Bool) (hlen : x.length = y.length) :
    (listFold ltStep (a, (acc, y), x)).1 = true ↔
      (bitsToNat x < bitsToNat y ∨ (bitsToNat x = bitsToNat y ∧ acc = true)) := by
  induction x generalizing acc y with
  | nil =>
      cases y with
      | nil => simp [listFold_nil, bitsToNat]
      | cons _ _ => simp at hlen
  | cons bx x ih =>
      cases y with
      | nil => simp at hlen
      | cons by_ y =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          rw [listFold_cons]; dsimp only [ltStep]
          simp only [List.headD_cons, List.tail_cons]
          rw [ih _ y hlen]
          cases bx <;> cases by_ <;> simp [bitsToNat] <;> omega

lemma ltBits_iff {x y : List Bool} (hlen : x.length = y.length) :
    ltBits (x, y) = true ↔ bitsToNat x < bitsToNat y := by
  unfold ltBits; rw [listFold_ltStep_spec false false x y hlen]; simp

theorem isPolyTime_ltBits : IsPolyTime ltBits := by
  have hSt : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hAcc := isPolyTime_fst_of hSt
  have hY := isPolyTime_snd_of hSt
  have hB : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.2) := isPolyTime_snd_of isPolyTime_snd
  have hYb := isPolyTime_headD_of hY
  have hstep : IsPolyTime ltStep := by
    unfold ltStep
    exact isPolyTime_pair (isPolyTime_cond (isPolyTime_beq_bool hB hYb) hAcc hYb)
      (isPolyTime_tail_of hY)
  have hfold : IsPolyTime (listFold ltStep) := by
    refine isPolyTime_listFold ltStep hstep (Polynomial.X + Polynomial.C 4) ?_
    intro a ⟨acc, y⟩ bs pref _
    have hle := listFold_ltStep_len a acc y pref
    rcases hst : listFold ltStep (a, (acc, y), pref) with ⟨acc', y'⟩
    rw [hst] at hle
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hle ⊢
    omega
  unfold ltBits
  exact isPolyTime_fst_of (isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_pair (isPolyTime_const false) isPolyTime_snd) isPolyTime_fst)) hfold)

/- `halfList`: drop every other bit (`|halfList l| = |l| / 2`) -/
private def halfStep (p : Bool × (Bool × List Bool) × Bool) : Bool × List Bool :=
  if p.2.1.1 then (false, p.2.1.2 ++ [p.2.2]) else (true, p.2.1.2)

def halfList (l : List Bool) : List Bool :=
  (listFold halfStep (false, (false, []), l)).2

private lemma length_listFold_halfStep (a keep : Bool) (acc l : List Bool) :
    (listFold halfStep (a, (keep, acc), l)).2.length =
      acc.length + (l.length + (if keep then 1 else 0)) / 2 := by
  induction l generalizing keep acc with
  | nil => cases keep <;> simp [listFold_nil]
  | cons b l ih =>
      rw [listFold_cons]; dsimp only [halfStep]
      cases keep with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ih true acc, List.length_cons]
      | true =>
          simp only [↓reduceIte, ih false (acc ++ [b]), List.length_append, List.length_cons,
            List.length_nil, Bool.false_eq_true]
          omega

lemma length_halfList (l : List Bool) : (halfList l).length = l.length / 2 := by
  unfold halfList; rw [length_listFold_halfStep]; simp

theorem isPolyTime_halfList : IsPolyTime halfList := by
  have hSt : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hK := isPolyTime_fst_of hSt
  have hOut := isPolyTime_snd_of hSt
  have hB : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.2) := isPolyTime_snd_of isPolyTime_snd
  have hstep : IsPolyTime halfStep := by
    unfold halfStep
    exact isPolyTime_cond hK
      (isPolyTime_pair (isPolyTime_const false) (isPolyTime_snoc_of hOut hB))
      (isPolyTime_pair (isPolyTime_const true) hOut)
  have hfold : IsPolyTime (listFold halfStep) := by
    refine isPolyTime_listFold halfStep hstep (Polynomial.X + Polynomial.C 4) ?_
    intro a ⟨k, acc⟩ bs pref hp
    have hplen := prefix_length_le hp
    have hlen := length_listFold_halfStep a k acc pref
    rcases hst : listFold halfStep (a, (k, acc), pref) with ⟨k', out'⟩
    rw [hst] at hlen
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hlen ⊢
    cases k <;> simp at hlen <;> omega
  unfold halfList
  exact isPolyTime_snd_of (isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_const (false, ([] : List Bool))) isPolyTime_id)) hfold)

/- `natToUnaryCapped`: convert `n` to unary up to `budget.length`, returning `(n ≤ budget.length, uN)` -/
private def decToUnaryStep (p : Bool × (List Bool × List Bool) × Bool) : List Bool × List Bool :=
  let r := decBits p.2.1.1
  if r.1 then p.2.1 else (r.2, true :: p.2.1.2)

def natToUnaryCapped (p : ℕ × List Bool) : Bool × List Bool :=
  let st := listFold decToUnaryStep (false, (Computability.encodeNat p.1, []), p.2)
  (allFalse st.1, st.2)

private lemma listFold_decToUnaryStep_spec (a : Bool) (nBits uN budget : List Bool) :
    let r := listFold decToUnaryStep (a, (nBits, uN), budget)
    r.1.length = nBits.length ∧
    r.2.length ≤ uN.length + budget.length ∧
    bitsToNat r.1 = bitsToNat nBits - budget.length ∧
    (bitsToNat nBits ≤ budget.length → r.2 = List.replicate (bitsToNat nBits) true ++ uN) := by
  induction budget generalizing nBits uN with
  | nil =>
      refine ⟨rfl, by simp [listFold_nil], by simp [listFold_nil], ?_⟩
      intro h; simp only [List.length_nil] at h; have : bitsToNat nBits = 0 := by omega
      simp [listFold_nil, this]
  | cons _ budget ih =>
      rw [listFold_cons]; dsimp only [decToUnaryStep]
      rcases decBits_spec nBits with ⟨hdlen, hzero, hpos⟩
      by_cases hz : bitsToNat nBits = 0
      · have htrue : (decBits nBits).1 = true := hzero hz
        simp only [htrue, ↓reduceIte]
        rcases ih nBits uN with ⟨h1, h2, h3, h4⟩
        refine ⟨h1, by simp only [List.length_cons]; omega, by rw [h3, hz]; simp, ?_⟩
        intro _; rw [h4 (by omega), hz]
      · have hgt : bitsToNat nBits > 0 := Nat.pos_of_ne_zero hz
        rcases hpos hgt with ⟨hfalse, hval⟩
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        rcases ih (decBits nBits).2 (true :: uN) with ⟨h1, h2, h3, h4⟩
        refine ⟨by rw [h1, hdlen], by simp only [List.length_cons] at h2 ⊢; omega,
          by rw [h3]; simp only [List.length_cons]; omega, ?_⟩
        intro hle
        rw [List.length_cons] at hle
        have hle' : bitsToNat (decBits nBits).2 ≤ budget.length := by omega
        rw [h4 hle']
        have hrep : List.replicate (bitsToNat (decBits nBits).2) true ++ true :: uN =
            List.replicate (bitsToNat nBits) true ++ uN := by
          rw [← hval, List.replicate_succ']; simp [List.append_assoc]
        exact hrep

lemma natToUnaryCapped_iff (n : ℕ) (budget : List Bool) :
    (natToUnaryCapped (n, budget)).1 = true ↔ n ≤ budget.length := by
  unfold natToUnaryCapped
  rw [allFalse_iff]
  have h := (listFold_decToUnaryStep_spec false (Computability.encodeNat n) [] budget).2.2.1
  rw [h, bitsToNat_encodeNat]; omega

lemma natToUnaryCapped_val {n : ℕ} {budget : List Bool} (h : n ≤ budget.length) :
    (natToUnaryCapped (n, budget)).2 = List.replicate n true := by
  unfold natToUnaryCapped
  have h4 := (listFold_decToUnaryStep_spec false (Computability.encodeNat n) [] budget).2.2.2
  rw [bitsToNat_encodeNat] at h4
  simpa using h4 h

theorem isPolyTime_natToUnaryCapped : IsPolyTime natToUnaryCapped := by
  have hSt : IsPolyTime (fun p : Bool × (List Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hNB := isPolyTime_fst_of hSt
  have hUN := isPolyTime_snd_of hSt
  have hDec := isPolyTime_comp' hNB isPolyTime_decBits
  have hstep : IsPolyTime decToUnaryStep := by
    unfold decToUnaryStep
    exact isPolyTime_cond (isPolyTime_fst_of hDec) hSt
      (isPolyTime_pair (isPolyTime_snd_of hDec) (isPolyTime_cons_of (isPolyTime_const true) hUN))
  have hfold : IsPolyTime (listFold decToUnaryStep) := by
    refine isPolyTime_listFold decToUnaryStep hstep (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) ?_
    intro a ⟨nB, uN⟩ bs pref hp
    have hplen := prefix_length_le hp
    have hspec := listFold_decToUnaryStep_spec a nB uN pref
    rcases hst : listFold decToUnaryStep (a, (nB, uN), pref) with ⟨nB', uN'⟩
    rw [hst] at hspec
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hspec ⊢
    omega
  unfold natToUnaryCapped
  have hrun := isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_pair (isPolyTime_comp' isPolyTime_fst isPolyTime_encodeNat)
      (isPolyTime_const ([] : List Bool))) isPolyTime_snd)) hfold
  exact isPolyTime_pair (isPolyTime_comp' (isPolyTime_fst_of hrun) isPolyTime_allFalse) (isPolyTime_snd_of hrun)

end DerivedOps

/- ## Section 4: NAND Circuit Normalization & Fixed-Length Evaluation -/

section NANDCircuits

/-- Exact fan-in-2 NAND circuit evaluation matching `OMA.R_ComplexityTheory_P_ne_NP_R5.H1`. -/
def evalNAND (n : ℕ) (g : List (ℕ × ℕ)) (o : ℕ) (j : ℕ) : Bool :=
  (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
    (false :: true :: List.ofFn fun k : Fin n => Nat.testBit j k.val)).getD o false

/-- Fixed bit-length of a unary-wire-indexed NAND circuit of size `S` on `n` inputs. -/
def circLen (n S : ℕ) : ℕ := (2 * S + 1) * (1 + n + S)

def gateStep (p : List Bool × (List Bool × List Bool) × Bool) : List Bool × List Bool :=
  let uW1 := p.1
  let w := p.2.1.1
  let cRem := p.2.1.2
  let td1 := takeDrop (uW1, cRem)
  let td2 := takeDrop (uW1, td1.2)
  let vA := getDCount (w, td1.1)
  let vB := getDCount (w, td2.1)
  (w ++ [!(vA && vB)], td2.2)

/-- Fixed-length NAND circuit evaluator taking `((uN, uS), (c, jBits))`. -/
def evalCirc (p : (List Bool × List Bool) × (List Bool × List Bool)) : Bool :=
  let uN := p.1.1
  let uS := p.1.2
  let c := p.2.1
  let jBits := p.2.2
  let uW1 := true :: (uN ++ uS)
  let w0 := false :: true :: jBits
  let res := listFold gateStep (uW1, (w0, c), uS)
  let tdO := takeDrop (uW1, res.2)
  getDCount (res.1, tdO.1)

private lemma length_listFold_gateStep (uW1 w c uS : List Bool) :
    (listFold gateStep (uW1, (w, c), uS)).1.length = w.length + uS.length ∧
    (listFold gateStep (uW1, (w, c), uS)).2.length ≤ c.length := by
  induction uS generalizing w c with
  | nil => simp [listFold_nil]
  | cons _ uS ih =>
      rw [listFold_cons]; dsimp only [gateStep]; rw [takeDrop_eq, takeDrop_eq]
      rcases ih (w ++ [!(getDCount (w, c.take uW1.length) &&
          getDCount (w, (c.drop uW1.length).take uW1.length))])
        ((c.drop uW1.length).drop uW1.length) with ⟨h1, h2⟩
      refine ⟨by rw [h1]; simp; omega, h2.trans (by simp)⟩

theorem isPolyTime_evalCirc : IsPolyTime evalCirc := by
  have hUW1 : IsPolyTime (fun p : List Bool × (List Bool × List Bool) × Bool => p.1) := isPolyTime_fst
  have hSt : IsPolyTime (fun p : List Bool × (List Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hW := isPolyTime_fst_of hSt
  have hC := isPolyTime_snd_of hSt
  have hTD1 := isPolyTime_comp' (isPolyTime_pair hUW1 hC) isPolyTime_takeDrop
  have hTD2 := isPolyTime_comp' (isPolyTime_pair hUW1 (isPolyTime_snd_of hTD1)) isPolyTime_takeDrop
  have hVA := isPolyTime_comp' (isPolyTime_pair hW (isPolyTime_fst_of hTD1)) isPolyTime_getDCount
  have hVB := isPolyTime_comp' (isPolyTime_pair hW (isPolyTime_fst_of hTD2)) isPolyTime_getDCount
  have hstep : IsPolyTime gateStep := by
    unfold gateStep
    exact isPolyTime_pair
      (isPolyTime_snoc_of hW (isPolyTime_not_of (isPolyTime_and hVA hVB)))
      (isPolyTime_snd_of hTD2)
  have hfold : IsPolyTime (listFold gateStep) := by
    refine isPolyTime_listFold gateStep hstep (Polynomial.C 3 * Polynomial.X + Polynomial.C 4) ?_
    intro uW1 ⟨w, c⟩ uS pref hp
    have hplen := prefix_length_le hp
    have hlen := length_listFold_gateStep uW1 w c pref
    rcases hst : listFold gateStep (uW1, (w, c), pref) with ⟨w', c'⟩
    rw [hst] at hlen
    simp only [length_bitEncode_pair, length_bitEncode_listBool,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hlen ⊢
    omega
  unfold evalCirc
  have hUN : IsPolyTime (fun p : (List Bool × List Bool) × (List Bool × List Bool) => p.1.1) :=
    isPolyTime_fst_of isPolyTime_fst
  have hUS : IsPolyTime (fun p : (List Bool × List Bool) × (List Bool × List Bool) => p.1.2) :=
    isPolyTime_snd_of isPolyTime_fst
  have hCirc : IsPolyTime (fun p : (List Bool × List Bool) × (List Bool × List Bool) => p.2.1) :=
    isPolyTime_fst_of isPolyTime_snd
  have hJ : IsPolyTime (fun p : (List Bool × List Bool) × (List Bool × List Bool) => p.2.2) :=
    isPolyTime_snd_of isPolyTime_snd
  have hW1 := isPolyTime_cons_of (isPolyTime_const true) (isPolyTime_append_of hUN hUS)
  have hW0 := isPolyTime_cons_of (isPolyTime_const false) (isPolyTime_cons_of (isPolyTime_const true) hJ)
  have hRes := isPolyTime_comp' (isPolyTime_pair hW1 (isPolyTime_pair (isPolyTime_pair hW0 hCirc) hUS)) hfold
  have hTDO := isPolyTime_comp' (isPolyTime_pair hW1 (isPolyTime_snd_of hRes)) isPolyTime_takeDrop
  exact isPolyTime_comp' (isPolyTime_pair (isPolyTime_fst_of hRes) (isPolyTime_fst_of hTDO)) isPolyTime_getDCount

/- ### Decoding `c : List Bool` to a NAND Circuit `(g, o)` of Size `S` -/

def decodeGates (W1 : ℕ) : ℕ → List Bool → List (ℕ × ℕ) × List Bool
  | 0, c => ([], c)
  | S + 1, c =>
      let a := (c.take W1).count true
      let c1 := c.drop W1
      let b := (c1.take W1).count true
      let c2 := c1.drop W1
      let r := decodeGates W1 S c2
      ((a, b) :: r.1, r.2)

def decodeCirc (W1 S : ℕ) (c : List Bool) : List (ℕ × ℕ) × ℕ :=
  let r := decodeGates W1 S c
  (r.1, (r.2.take W1).count true)

lemma length_decodeGates (W1 S : ℕ) (c : List Bool) :
    (decodeGates W1 S c).1.length = S := by
  induction S generalizing c with
  | zero => rfl
  | succ S ih => simp [decodeGates, ih]

private lemma listFold_gateStep_eq_decodeGates (uW1 w c uS : List Bool) :
    listFold gateStep (uW1, (w, c), uS) =
      ((decodeGates uW1.length uS.length c).1.foldl
        (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)]) w,
       (decodeGates uW1.length uS.length c).2) := by
  induction uS generalizing w c with
  | nil => simp [listFold_nil, decodeGates]
  | cons _ uS ih =>
      rw [listFold_cons]; dsimp only [gateStep, decodeGates]
      rw [takeDrop_eq, takeDrop_eq, getDCount_eq, getDCount_eq, ih]
      simp [List.length_cons, decodeGates]

lemma evalCirc_eq_evalNAND (uN uS c jBits : List Bool) (hj : jBits.length = uN.length) :
    evalCirc ((uN, uS), (c, jBits)) =
      evalNAND uN.length (decodeCirc (1 + uN.length + uS.length) uS.length c).1
        (decodeCirc (1 + uN.length + uS.length) uS.length c).2 (bitsToNat jBits) := by
  dsimp only [evalCirc, evalNAND, decodeCirc]
  have hW1 : (true :: (uN ++ uS)).length = 1 + uN.length + uS.length := by simp; omega
  have hofFn : (List.ofFn fun k : Fin uN.length => Nat.testBit (bitsToNat jBits) k.val) = jBits := by
    have h := ofFn_testBit_bitsToNat jBits
    rw [← hj]; exact h
  rw [listFold_gateStep_eq_decodeGates, takeDrop_eq, getDCount_eq, hW1, hofFn]

/- ### Encoding any NAND Circuit `(g, o)` of Size `≤ S` into Fixed Length `circLen n S` -/

private def encodeWireIdx (W1 idx : ℕ) : List Bool :=
  List.replicate idx true ++ List.replicate (W1 - idx) false

private lemma length_encodeWireIdx {W1 idx : ℕ} (h : idx ≤ W1) :
    (encodeWireIdx W1 idx).length = W1 := by
  simp [encodeWireIdx]; omega

private lemma count_encodeWireIdx (W1 idx : ℕ) :
    (encodeWireIdx W1 idx).count true = idx := by
  simp [encodeWireIdx, List.count_append, List.count_replicate]

private lemma take_encodeWireIdx_append {W1 idx : ℕ} (h : idx ≤ W1) (rest : List Bool) :
    (encodeWireIdx W1 idx ++ rest).take W1 = encodeWireIdx W1 idx := by
  rw [List.take_append_of_le_length (by rw [length_encodeWireIdx h]),
    List.take_of_length_le (by rw [length_encodeWireIdx h])]

private lemma drop_encodeWireIdx_append {W1 idx : ℕ} (h : idx ≤ W1) (rest : List Bool) :
    (encodeWireIdx W1 idx ++ rest).drop W1 = rest := by
  rw [List.drop_append_of_le_length (by rw [length_encodeWireIdx h]),
    List.drop_of_length_le (by rw [length_encodeWireIdx h]), List.nil_append]

private def normGates (base : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: rest =>
      (if a < base then a else 0, if b < base then b else 0) :: normGates (base + 1) rest

private lemma length_normGates (base : ℕ) (g : List (ℕ × ℕ)) :
    (normGates base g).length = g.length := by
  induction g generalizing base with
  | nil => rfl
  | cons p g ih => rcases p with ⟨a, b⟩; simp [normGates, ih]

private lemma normGates_lt (base : ℕ) (g : List (ℕ × ℕ)) :
    ∀ p ∈ normGates base g, p.1 < base + g.length ∧ p.2 < base + g.length := by
  induction g generalizing base with
  | nil => simp [normGates]
  | cons q g ih =>
      rcases q with ⟨a, b⟩
      intro p hp
      simp only [normGates, List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp only [List.length_cons]; split_ifs <;> omega
      · have h := ih (base + 1) p hp
        simp only [List.length_cons]; omega

private lemma getD_normIdx (w : List Bool) (h0 : w.head? = some false) (x : ℕ) :
    w.getD (if x < w.length then x else 0) false = w.getD x false := by
  split_ifs with h
  · rfl
  · cases w with
    | nil => simp at h0
    | cons a w =>
        simp only [List.head?_cons, Option.some.injEq] at h0; subst h0
        have hge : (false :: w).length ≤ x := Nat.le_of_not_lt h
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl

private lemma foldl_normGates_eq (g : List (ℕ × ℕ)) (w : List Bool) (h0 : w.head? = some false) :
    (normGates w.length g).foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)]) w =
      g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)]) w := by
  induction g generalizing w with
  | nil => rfl
  | cons q g ih =>
      rcases q with ⟨a, b⟩
      simp only [normGates, List.foldl_cons]
      rw [getD_normIdx w h0 a, getD_normIdx w h0 b]
      let w' := w ++ [!(w.getD a false && w.getD b false)]
      have hw'len : w'.length = w.length + 1 := by simp [w']
      have hw'0 : w'.head? = some false := by
        cases w with
        | nil => simp at h0
        | cons x w => simpa [w'] using h0
      rw [← hw'len]
      exact ih w' hw'0

private lemma foldl_append_prefix (g : List (ℕ × ℕ)) (w : List Bool) :
    w <+: g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)]) w := by
  induction g generalizing w with
  | nil => exact List.prefix_refl _
  | cons q g ih =>
      simp only [List.foldl_cons]
      exact (List.prefix_append w _).trans (ih _)

private lemma getD_of_prefix {w w' : List Bool} (hp : w <+: w') {o : ℕ} (ho : o < w.length) :
    w'.getD o false = w.getD o false := by
  rcases hp with ⟨t, rfl⟩
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left ho]

private lemma foldl_length (g : List (ℕ × ℕ)) (w : List Bool) :
    (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)]) w).length =
      w.length + g.length := by
  induction g generalizing w with
  | nil => simp
  | cons q g ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega

private def encodeGatesBits (W1 : ℕ) : List (ℕ × ℕ) → List Bool
  | [] => []
  | (a, b) :: rest => encodeWireIdx W1 a ++ encodeWireIdx W1 b ++ encodeGatesBits W1 rest

private lemma length_encodeGatesBits (W1 : ℕ) (g : List (ℕ × ℕ))
    (h : ∀ p ∈ g, p.1 ≤ W1 ∧ p.2 ≤ W1) :
    (encodeGatesBits W1 g).length = 2 * g.length * W1 := by
  induction g with
  | nil => simp [encodeGatesBits]
  | cons q g ih =>
      rcases q with ⟨a, b⟩
      have hq := h (a, b) (List.mem_cons_self ..)
      have hrest := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
      simp only [encodeGatesBits, List.length_append, length_encodeWireIdx hq.1,
        length_encodeWireIdx hq.2, hrest, List.length_cons]
      ring

private lemma decodeGates_encodeGatesBits (W1 : ℕ) (g : List (ℕ × ℕ)) (rest : List Bool)
    (h : ∀ p ∈ g, p.1 ≤ W1 ∧ p.2 ≤ W1) :
    decodeGates W1 g.length (encodeGatesBits W1 g ++ rest) = (g, rest) := by
  induction g with
  | nil => simp [encodeGatesBits, decodeGates]
  | cons q g ih =>
      rcases q with ⟨a, b⟩
      have hq := h (a, b) (List.mem_cons_self ..)
      simp only [encodeGatesBits, List.length_cons, decodeGates, List.append_assoc]
      rw [take_encodeWireIdx_append hq.1, drop_encodeWireIdx_append hq.1,
        count_encodeWireIdx, take_encodeWireIdx_append hq.2,
        drop_encodeWireIdx_append hq.2, count_encodeWireIdx,
        ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]

/-- Encode any NAND circuit `(g, o)` of size `g.length ≤ S` into a fixed-length `circLen n S` bitstring. -/
def encodeCirc (n S : ℕ) (g : List (ℕ × ℕ)) (o : ℕ) : List Bool :=
  let W1 := 1 + n + S
  let gNorm := normGates (2 + n) g
  let gPad := gNorm ++ List.replicate (S - g.length) (0, 0)
  let oNorm := if o < 2 + n + g.length then o else 0
  encodeGatesBits W1 gPad ++ encodeWireIdx W1 oNorm

lemma length_encodeCirc {n S : ℕ} {g : List (ℕ × ℕ)} (hg : g.length ≤ S) (o : ℕ) :
    (encodeCirc n S g o).length = circLen n S := by
  dsimp only [encodeCirc, circLen]
  set W1 := 1 + n + S
  set gNorm := normGates (2 + n) g
  set gPad := gNorm ++ List.replicate (S - g.length) (0, 0)
  set oNorm := if o < 2 + n + g.length then o else 0
  have hgp_len : gPad.length = S := by simp [gPad, gNorm, length_normGates]; omega
  have hgp_le : ∀ p ∈ gPad, p.1 ≤ W1 ∧ p.2 ≤ W1 := by
    intro p hp
    simp only [gPad, List.mem_append, List.mem_replicate] at hp
    rcases hp with hp | ⟨_, rfl⟩
    · have h := normGates_lt (2 + n) g p hp; omega
    · simp
  have ho_le : oNorm ≤ W1 := by dsimp only [oNorm]; split_ifs <;> omega
  rw [List.length_append, length_encodeGatesBits W1 gPad hgp_le, hgp_len, length_encodeWireIdx ho_le]
  ring

lemma evalCirc_encodeCirc {n S : ℕ} {uN uS jBits : List Bool}
    (huN : uN.length = n) (huS : uS.length = S) (hj : jBits.length = n)
    {g : List (ℕ × ℕ)} (hg : g.length ≤ S) (o : ℕ) :
    evalCirc ((uN, uS), (encodeCirc n S g o, jBits)) = evalNAND n g o (bitsToNat jBits) := by
  rw [evalCirc_eq_evalNAND uN uS (encodeCirc n S g o) jBits (by omega), huN, huS]
  dsimp only [encodeCirc, decodeCirc]
  set W1 := 1 + n + S
  set gNorm := normGates (2 + n) g
  set gPad := gNorm ++ List.replicate (S - g.length) (0, 0)
  set oNorm := if o < 2 + n + g.length then o else 0
  have hgp_len : gPad.length = S := by simp [gPad, gNorm, length_normGates]; omega
  have hgp_le : ∀ p ∈ gPad, p.1 ≤ W1 ∧ p.2 ≤ W1 := by
    intro p hp
    simp only [gPad, List.mem_append, List.mem_replicate] at hp
    rcases hp with hp | ⟨_, rfl⟩
    · have h := normGates_lt (2 + n) g p hp; omega
    · simp
  have ho_le : oNorm ≤ W1 := by dsimp only [oNorm]; split_ifs <;> omega
  have hdec : decodeGates W1 S (encodeGatesBits W1 gPad ++ encodeWireIdx W1 oNorm) =
      (gPad, encodeWireIdx W1 oNorm) := by
    rw [← hgp_len]; exact decodeGates_encodeGatesBits W1 gPad (encodeWireIdx W1 oNorm) hgp_le
  rw [hdec]
  have htake : ((encodeWireIdx W1 oNorm).take W1).count true = oNorm := by
    rw [List.take_of_length_le (by rw [length_encodeWireIdx ho_le]), count_encodeWireIdx]
  rw [htake]
  unfold evalNAND
  let w0 := false :: true :: List.ofFn fun k : Fin n => Nat.testBit (bitsToNat jBits) k.val
  have hw0_len : w0.length = 2 + n := by simp [w0]; omega
  have hw0_head : w0.head? = some false := rfl
  rw [List.foldl_append]
  have hnorm : gNorm.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)]) w0 =
      g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)]) w0 := by
    dsimp only [gNorm]; rw [← hw0_len]; exact foldl_normGates_eq g w0 hw0_head
  rw [hnorm]
  let wMid := g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)]) w0
  have hwMid_len : wMid.length = 2 + n + g.length := by
    dsimp only [wMid]; rw [foldl_length, hw0_len]
  have hwMid_head : wMid.head? = some false := by
    rcases foldl_append_prefix g w0 with ⟨t, ht⟩
    rw [show wMid = w0 ++ t from ht.symm]
    rfl
  have ho_lt : oNorm < wMid.length := by rw [hwMid_len]; dsimp only [oNorm]; split_ifs <;> omega
  rw [getD_of_prefix (foldl_append_prefix _ wMid) ho_lt]
  have heq : oNorm = if o < wMid.length then o else 0 := by rw [hwMid_len]
  rw [heq, getD_normIdx wMid hwMid_head o]

/-- Equivalence between arbitrary size-`≤ S` NAND circuits and fixed-length `circLen n S` bitstrings. -/
theorem exists_nand_iff_exists_circ {n S : ℕ} {uN uS : List Bool}
    (huN : uN.length = n) (huS : uS.length = S) (k : ℕ) (hk : k ≤ 2 ^ n) (P : ℕ → Bool → Prop) :
    (∃ (g : List (ℕ × ℕ)) (o : ℕ), g.length ≤ S ∧ ∀ j < k, P j (evalNAND n g o j)) ↔
    (∃ c : List Bool, c.length = circLen n S ∧ ∀ j < k, P j (evalCirc ((uN, uS), (c, natToBits n j)))) := by
  constructor
  · rintro ⟨g, o, hg, hP⟩
    refine ⟨encodeCirc n S g o, length_encodeCirc hg o, fun j hj => ?_⟩
    have hj2 : j < 2 ^ n := lt_of_lt_of_le hj hk
    rw [evalCirc_encodeCirc huN huS (length_natToBits n j) hg o, bitsToNat_natToBits hj2]
    exact hP j hj
  · rintro ⟨c, _, hP⟩
    refine ⟨(decodeCirc (1 + n + S) S c).1, (decodeCirc (1 + n + S) S c).2,
      by simp [decodeCirc, length_decodeGates], fun j hj => ?_⟩
    have hj2 : j < 2 ^ n := lt_of_lt_of_le hj hk
    have h := hP j hj
    rw [evalCirc_eq_evalNAND uN uS c (natToBits n j) (by rw [length_natToBits, huN]),
      huN, huS, bitsToNat_natToBits hj2] at h
    exact h

end NANDCircuits

/- ## Section 5: NP Languages (`L_disagree`, `L_agree`, `L_ext`) & Prefix Search -/

section PrefixSearch

/-- Verifier relation for circuit disagreement on some input `i < j`. -/
def R_disagree (p : List Bool × List Bool) : Bool :=
  let u := unpack5 p.1
  let uN := u.2.1.1
  let uS := u.2.1.2
  let jBits := u.2.2.1
  let c := u.2.2.2.1
  let c' := u.2.2.2.2
  let w := p.2
  u.1 && listLenEq (w, uN) && listLenEq (jBits, uN) && ltBits (w, jBits) &&
    !(evalCirc ((uN, uS), (c, w)) == evalCirc ((uN, uS), (c', w)))

theorem isPolyTime_R_disagree : IsPolyTime R_disagree := by
  have hU := isPolyTime_comp' (isPolyTime_fst (α := List Bool) (β := List Bool)) isPolyTime_unpack5
  have hOk := isPolyTime_fst_of hU
  have hPay := isPolyTime_snd_of hU
  have hUN := isPolyTime_fst_of (isPolyTime_fst_of hPay)
  have hUS := isPolyTime_snd_of (isPolyTime_fst_of hPay)
  have hJ := isPolyTime_fst_of (isPolyTime_snd_of hPay)
  have hC := isPolyTime_fst_of (isPolyTime_snd_of (isPolyTime_snd_of hPay))
  have hC' := isPolyTime_snd_of (isPolyTime_snd_of (isPolyTime_snd_of hPay))
  have hW : IsPolyTime (fun p : List Bool × List Bool => p.2) := isPolyTime_snd
  have hE1 := isPolyTime_comp' (isPolyTime_pair (isPolyTime_pair hUN hUS) (isPolyTime_pair hC hW)) isPolyTime_evalCirc
  have hE2 := isPolyTime_comp' (isPolyTime_pair (isPolyTime_pair hUN hUS) (isPolyTime_pair hC' hW)) isPolyTime_evalCirc
  unfold R_disagree
  exact isPolyTime_and
    (isPolyTime_and
      (isPolyTime_and
        (isPolyTime_and hOk (isPolyTime_comp' (isPolyTime_pair hW hUN) isPolyTime_listLenEq))
        (isPolyTime_comp' (isPolyTime_pair hJ hUN) isPolyTime_listLenEq))
      (isPolyTime_comp' (isPolyTime_pair hW hJ) isPolyTime_ltBits))
    (isPolyTime_not_of (isPolyTime_beq_bool hE1 hE2))

/-- Decision problem: do circuits `c` and `c'` disagree on some `i < j`? -/
noncomputable def L_disagree : DecisionProblem := fun x => by
  classical exact decide (∃ w : List Bool, w.length ≤ x.length ∧ R_disagree (x, w) = true)

theorem L_disagree_mem_NP : L_disagree ∈ ComplexityTheory.NP := by
  refine ⟨Polynomial.X, R_disagree, isPolyTime_R_disagree, fun x => ?_⟩
  simp [L_disagree]

/-- Complement of `L_disagree`: circuits `c` and `c'` agree on all `i < j`. -/
noncomputable def L_agree : DecisionProblem := L_disagreeᶜ

theorem isPolyTime_L_agree (hPNP : ComplexityTheory.P = ComplexityTheory.NP) : IsPolyTime L_agree := by
  have hmem : L_disagree ∈ ComplexityTheory.P := hPNP ▸ L_disagree_mem_NP
  exact isPolyTime_compl hmem

lemma L_agree_pack5_iff (uN uS jBits c c' : List Bool) (hj : jBits.length = uN.length) :
    L_agree (pack5 ((uN, uS), (jBits, (c, c')))) = true ↔
      ∀ i < bitsToNat jBits,
        evalCirc ((uN, uS), (c, natToBits uN.length i)) =
          evalCirc ((uN, uS), (c', natToBits uN.length i)) := by
  have hlenUN : uN.length ≤ (pack5 ((uN, uS), (jBits, (c, c')))).length := by
    have h := unpack5_uN_le (pack5 ((uN, uS), (jBits, (c, c'))))
    rw [unpack5_pack5] at h; exact h
  have hneg : L_agree (pack5 ((uN, uS), (jBits, (c, c')))) = true ↔
      ¬ ∃ w : List Bool, w.length ≤ (pack5 ((uN, uS), (jBits, (c, c')))).length ∧
        R_disagree (pack5 ((uN, uS), (jBits, (c, c'))), w) = true := by
    dsimp only [L_agree, Pi.compl_apply]
    cases h : L_disagree (pack5 ((uN, uS), (jBits, (c, c')))) with
    | true =>
        have h' := h; simp only [L_disagree, decide_eq_true_eq] at h'
        simp [h']
    | false =>
        have h' := h; simp only [L_disagree, decide_eq_false_iff_not] at h'
        simp [h']
  rw [hneg]
  constructor
  · intro hno i hi
    by_contra hne
    apply hno
    refine ⟨natToBits uN.length i, by rw [length_natToBits]; exact hlenUN, ?_⟩
    have hi2 : i < 2 ^ uN.length := lt_trans hi (by rw [← hj]; exact bitsToNat_lt_two_pow jBits)
    have hlenW : (natToBits uN.length i).length = uN.length := length_natToBits uN.length i
    simp only [R_disagree, unpack5_pack5, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq, listLenEq_iff, ltBits_iff (hlenW.trans hj.symm),
      bitsToNat_natToBits hi2]
    exact ⟨⟨⟨hlenW, hj⟩, hi⟩, hne⟩
  · intro hall
    rintro ⟨w, _, hR⟩
    simp only [R_disagree, unpack5_pack5, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq, listLenEq_iff] at hR
    rcases hR with ⟨⟨⟨hwlen, _⟩, hlt⟩, hne⟩
    rw [ltBits_iff (hwlen.trans hj.symm)] at hlt
    have heq := hall (bitsToNat w) hlt
    rw [← hwlen, natToBits_bitsToNat] at heq
    exact hne heq

/-- Unary encoding of `circLen uN.length uS.length = (2 * S + 1) * (1 + n + S)`. -/
def uCircLen (p : List Bool × List Bool) : List Bool :=
  unaryMul (true :: (p.2 ++ p.2), true :: (p.1 ++ p.2))

lemma length_uCircLen (uN uS : List Bool) :
    (uCircLen (uN, uS)).length = circLen uN.length uS.length := by
  simp only [uCircLen, circLen, length_unaryMul, List.length_cons, List.length_append]
  ring

theorem isPolyTime_uCircLen : IsPolyTime uCircLen := by
  unfold uCircLen
  exact isPolyTime_comp'
    (isPolyTime_pair
      (isPolyTime_cons_of (isPolyTime_const true) (isPolyTime_append_of isPolyTime_snd isPolyTime_snd))
      (isPolyTime_cons_of (isPolyTime_const true) (isPolyTime_append_of isPolyTime_fst isPolyTime_snd)))
    isPolyTime_unaryMul

/-- Verifier relation for extending prefix `pref` to a size-`S` circuit agreeing with `c` on `< j`
and outputting `b` on `j`. -/
noncomputable def R_ext (p : List Bool × List Bool) : Bool :=
  let u := unpack6 p.1
  let uN := u.2.1.1.1
  let uS := u.2.1.1.2
  let jBits := u.2.1.2.1
  let c := u.2.1.2.2
  let b := u.2.2.1
  let pref := u.2.2.2
  let w := p.2
  u.1 && listLenEq (jBits, uN) && listLenEq (w, uCircLen (uN, uS)) &&
    listIsPrefix (pref, w) &&
    L_agree (pack5 ((uN, uS), (jBits, (c, w)))) &&
    (evalCirc ((uN, uS), (w, jBits)) == b)

theorem isPolyTime_R_ext (hPNP : ComplexityTheory.P = ComplexityTheory.NP) : IsPolyTime R_ext := by
  have hU := isPolyTime_comp' (isPolyTime_fst (α := List Bool) (β := List Bool)) isPolyTime_unpack6
  have hOk := isPolyTime_fst_of hU
  have hPay := isPolyTime_snd_of hU
  have hNS := isPolyTime_fst_of (isPolyTime_fst_of hPay)
  have hUN := isPolyTime_fst_of hNS
  have hUS := isPolyTime_snd_of hNS
  have hJC := isPolyTime_snd_of (isPolyTime_fst_of hPay)
  have hJ := isPolyTime_fst_of hJC
  have hC := isPolyTime_snd_of hJC
  have hB := isPolyTime_fst_of (isPolyTime_snd_of hPay)
  have hPref := isPolyTime_snd_of (isPolyTime_snd_of hPay)
  have hW : IsPolyTime (fun p : List Bool × List Bool => p.2) := isPolyTime_snd
  have hCL := isPolyTime_comp' hNS isPolyTime_uCircLen
  have hPack5 := isPolyTime_comp'
    (isPolyTime_pair hNS (isPolyTime_pair hJ (isPolyTime_pair hC hW))) isPolyTime_pack5
  have hAgree := isPolyTime_comp' hPack5 (isPolyTime_L_agree hPNP)
  have hEval := isPolyTime_comp' (isPolyTime_pair hNS (isPolyTime_pair hW hJ)) isPolyTime_evalCirc
  unfold R_ext
  exact isPolyTime_and
    (isPolyTime_and
      (isPolyTime_and
        (isPolyTime_and
          (isPolyTime_and hOk (isPolyTime_comp' (isPolyTime_pair hJ hUN) isPolyTime_listLenEq))
          (isPolyTime_comp' (isPolyTime_pair hW hCL) isPolyTime_listLenEq))
        (isPolyTime_comp' (isPolyTime_pair hPref hW) isPolyTime_listIsPrefix))
      hAgree)
    (isPolyTime_beq_bool hEval hB)

private noncomputable def extPoly : Polynomial ℕ :=
  (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 1)

/-- Prefix-extension decision problem for search-to-decision circuit recovery. -/
noncomputable def L_ext : DecisionProblem := fun x => by
  classical exact decide (∃ w : List Bool, w.length ≤ extPoly.eval x.length ∧ R_ext (x, w) = true)

theorem L_ext_mem_NP (hPNP : ComplexityTheory.P = ComplexityTheory.NP) :
    L_ext ∈ ComplexityTheory.NP := by
  refine ⟨extPoly, R_ext, isPolyTime_R_ext hPNP, fun x => ?_⟩
  simp [L_ext]

theorem isPolyTime_L_ext (hPNP : ComplexityTheory.P = ComplexityTheory.NP) : IsPolyTime L_ext := by
  have hmem : L_ext ∈ ComplexityTheory.P := hPNP ▸ L_ext_mem_NP hPNP
  exact hmem

lemma L_ext_pack6_iff (uN uS jBits c : List Bool) (b : Bool) (pref : List Bool)
    (hj : jBits.length = uN.length) :
    L_ext (pack6 (((uN, uS), (jBits, c)), (b, pref))) = true ↔
      ∃ w : List Bool, w.length = circLen uN.length uS.length ∧ pref <+: w ∧
        (∀ i < bitsToNat jBits,
          evalCirc ((uN, uS), (c, natToBits uN.length i)) =
            evalCirc ((uN, uS), (w, natToBits uN.length i))) ∧
        evalCirc ((uN, uS), (w, jBits)) = b := by
  set x := pack6 (((uN, uS), (jBits, c)), (b, pref))
  have hsum : uN.length + uS.length ≤ x.length := by
    have h := unpack6_uN_uS_le x
    rw [unpack6_pack6] at h; exact h
  have hcl_le : circLen uN.length uS.length ≤ extPoly.eval x.length := by
    simp only [circLen, extPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X]
    exact Nat.mul_le_mul (by omega) (by omega)
  simp only [L_ext, decide_eq_true_eq]
  constructor
  · rintro ⟨w, _, hR⟩
    simp only [R_ext, x, unpack6_pack6, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
      listLenEq_iff, length_uCircLen, listIsPrefix_iff, L_agree_pack5_iff uN uS jBits c w hj] at hR
    rcases hR with ⟨⟨⟨⟨_, hwlen⟩, hpref⟩, hagree⟩, heval⟩
    exact ⟨w, hwlen, hpref, hagree, heval⟩
  · rintro ⟨w, hwlen, hpref, hagree, heval⟩
    refine ⟨w, by omega, ?_⟩
    simp only [R_ext, x, unpack6_pack6, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
      listLenEq_iff, length_uCircLen, listIsPrefix_iff, L_agree_pack5_iff uN uS jBits c w hj]
    exact ⟨⟨⟨⟨hj, hwlen⟩, hpref⟩, hagree⟩, heval⟩

/- ### Bit-by-Bit Prefix Search (`searchCirc`) and Phase-2 Update (`updateStep`) -/

private noncomputable def searchStep
    (p : (((List Bool × List Bool) × (List Bool × List Bool)) × Bool) × List Bool × Bool) :
    List Bool :=
  let pref0 := p.2.1 ++ [false]
  if L_ext (pack6 (p.1.1, (p.1.2, pref0))) then pref0 else p.2.1 ++ [true]

/-- Recover a consistent size-`S` circuit (if one exists) via prefix search using `L_ext`. -/
noncomputable def searchCirc (p : ((List Bool × List Bool) × (List Bool × List Bool)) × Bool) :
    Bool × List Bool :=
  if L_ext (pack6 (p.1, (p.2, []))) then
    (true, listFold searchStep (p, [], uCircLen p.1.1))
  else
    (false, [])

private lemma length_listFold_searchStep
    (a : ((List Bool × List Bool) × (List Bool × List Bool)) × Bool) (pref u : List Bool) :
    (listFold searchStep (a, pref, u)).length = pref.length + u.length := by
  induction u generalizing pref with
  | nil => simp [listFold_nil]
  | cons _ u ih =>
      rw [listFold_cons]; dsimp only [searchStep]
      split_ifs
      · rw [ih (pref ++ [false])]; simp; omega
      · rw [ih (pref ++ [true])]; simp; omega

lemma length_searchCirc_of_true (p : ((List Bool × List Bool) × (List Bool × List Bool)) × Bool)
    (h : (searchCirc p).1 = true) :
    (searchCirc p).2.length = circLen p.1.1.1.length p.1.1.2.length := by
  unfold searchCirc at h ⊢
  split_ifs at h ⊢ with hok
  rw [length_listFold_searchStep, List.length_nil, zero_add, length_uCircLen]

lemma searchCirc_snd_length_le (p : ((List Bool × List Bool) × (List Bool × List Bool)) × Bool) :
    (searchCirc p).2.length ≤ circLen p.1.1.1.length p.1.1.2.length := by
  unfold searchCirc
  split_ifs
  · rw [length_listFold_searchStep, List.length_nil, zero_add, length_uCircLen]
  · simp

private lemma listFold_searchStep_spec
    (uN uS jBits c : List Bool) (b : Bool) (hj : jBits.length = uN.length)
    (pref u : List Bool) (htot : pref.length + u.length = circLen uN.length uS.length)
    (hex : ∃ w : List Bool, w.length = circLen uN.length uS.length ∧ pref <+: w ∧
      (∀ i < bitsToNat jBits,
        evalCirc ((uN, uS), (c, natToBits uN.length i)) =
          evalCirc ((uN, uS), (w, natToBits uN.length i))) ∧
      evalCirc ((uN, uS), (w, jBits)) = b) :
    let w' := listFold searchStep ((((uN, uS), (jBits, c)), b), pref, u)
    w'.length = circLen uN.length uS.length ∧ pref <+: w' ∧
      (∀ i < bitsToNat jBits,
        evalCirc ((uN, uS), (c, natToBits uN.length i)) =
          evalCirc ((uN, uS), (w', natToBits uN.length i))) ∧
      evalCirc ((uN, uS), (w', jBits)) = b := by
  induction u generalizing pref with
  | nil =>
      rcases hex with ⟨w, hwlen, ⟨t, ht⟩, hagree, heval⟩
      simp only [List.length_nil, add_zero] at htot
      have ht0 : t = [] := by
        have := congrArg List.length ht
        rw [List.length_append, htot, hwlen] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst ht0; simp only [List.append_nil] at ht; subst ht
      exact ⟨htot, List.prefix_refl _, hagree, heval⟩
  | cons _ u ih =>
      rw [listFold_cons]; dsimp only [searchStep]
      have htot' : (pref ++ [false]).length + u.length = circLen uN.length uS.length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at htot ⊢; omega
      have htot'' : (pref ++ [true]).length + u.length = circLen uN.length uS.length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at htot ⊢; omega
      split_ifs with h0
      · rw [L_ext_pack6_iff uN uS jBits c b (pref ++ [false]) hj] at h0
        rcases ih (pref ++ [false]) htot' h0 with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, (List.prefix_append pref [false]).trans h2, h3, h4⟩
      · have hex1 : ∃ w : List Bool, w.length = circLen uN.length uS.length ∧ (pref ++ [true]) <+: w ∧
            (∀ i < bitsToNat jBits,
              evalCirc ((uN, uS), (c, natToBits uN.length i)) =
                evalCirc ((uN, uS), (w, natToBits uN.length i))) ∧
            evalCirc ((uN, uS), (w, jBits)) = b := by
          rcases hex with ⟨w, hwlen, ⟨t, ht⟩, hagree, heval⟩
          cases t with
          | nil =>
              have := congrArg List.length ht
              simp only [List.append_nil, List.length_cons] at this htot
              omega
          | cons bit t =>
              cases bit with
              | false =>
                  exfalso; apply h0
                  rw [L_ext_pack6_iff uN uS jBits c b (pref ++ [false]) hj]
                  exact ⟨w, hwlen, ⟨t, by simpa [List.append_assoc] using ht⟩, hagree, heval⟩
              | true =>
                  exact ⟨w, hwlen, ⟨t, by simpa [List.append_assoc] using ht⟩, hagree, heval⟩
        rcases ih (pref ++ [true]) htot'' hex1 with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, (List.prefix_append pref [true]).trans h2, h3, h4⟩

lemma searchCirc_correct (uN uS jBits c : List Bool) (b : Bool) (hj : jBits.length = uN.length) :
    let r := searchCirc (((uN, uS), (jBits, c)), b)
    (r.1 = true ↔
      ∃ w : List Bool, w.length = circLen uN.length uS.length ∧
        (∀ i < bitsToNat jBits,
          evalCirc ((uN, uS), (c, natToBits uN.length i)) =
            evalCirc ((uN, uS), (w, natToBits uN.length i))) ∧
        evalCirc ((uN, uS), (w, jBits)) = b) ∧
    (r.1 = true →
      r.2.length = circLen uN.length uS.length ∧
      (∀ i < bitsToNat jBits,
        evalCirc ((uN, uS), (c, natToBits uN.length i)) =
          evalCirc ((uN, uS), (r.2, natToBits uN.length i))) ∧
      evalCirc ((uN, uS), (r.2, jBits)) = b) := by
  dsimp only [searchCirc]
  have hiff := L_ext_pack6_iff uN uS jBits c b [] hj
  split_ifs with hok
  · have hex := hiff.mp hok
    rcases listFold_searchStep_spec uN uS jBits c b hj [] (uCircLen (uN, uS))
      (by simp [length_uCircLen]) hex with ⟨h1, _, h3, h4⟩
    refine ⟨⟨fun _ => by rcases hex with ⟨w, hw, _, ha, he⟩; exact ⟨w, hw, ha, he⟩, fun _ => rfl⟩,
      fun _ => ⟨h1, h3, h4⟩⟩
  · refine ⟨⟨fun h => by simp at h, fun ⟨w, hw, ha, he⟩ => ?_⟩, fun h => by simp at h⟩
    exfalso; apply hok
    exact hiff.mpr ⟨w, hw, List.nil_prefix, ha, he⟩

theorem isPolyTime_searchCirc (hPNP : ComplexityTheory.P = ComplexityTheory.NP) :
    IsPolyTime searchCirc := by
  have hArg : IsPolyTime (fun p : (((List Bool × List Bool) × (List Bool × List Bool)) × Bool) × List Bool × Bool => p.1) :=
    isPolyTime_fst
  have hPref : IsPolyTime (fun p : (((List Bool × List Bool) × (List Bool × List Bool)) × Bool) × List Bool × Bool => p.2.1) :=
    isPolyTime_fst_of isPolyTime_snd
  have hPref0 := isPolyTime_snoc_of hPref (isPolyTime_const false)
  have hPref1 := isPolyTime_snoc_of hPref (isPolyTime_const true)
  have hQuery := isPolyTime_comp'
    (isPolyTime_pair (isPolyTime_fst_of hArg) (isPolyTime_pair (isPolyTime_snd_of hArg) hPref0))
    isPolyTime_pack6
  have hstep : IsPolyTime searchStep := by
    unfold searchStep
    exact isPolyTime_cond (isPolyTime_comp' hQuery (isPolyTime_L_ext hPNP)) hPref0 hPref1
  have hfold : IsPolyTime (listFold searchStep) := by
    refine isPolyTime_listFold searchStep hstep (Polynomial.X + Polynomial.C 4) ?_
    intro a pref bs prefB hp
    have hplen := prefix_length_le hp
    rw [length_bitEncode_listBool, length_listFold_searchStep]
    simp only [length_bitEncode_pair, length_bitEncode_listBool, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    omega
  unfold searchCirc
  have hInitQ := isPolyTime_comp'
    (isPolyTime_pair
      (isPolyTime_fst (α := (List Bool × List Bool) × (List Bool × List Bool)) (β := Bool))
      (isPolyTime_pair
        (isPolyTime_snd (α := (List Bool × List Bool) × (List Bool × List Bool)) (β := Bool))
        (isPolyTime_const ([] : List Bool))))
    isPolyTime_pack6
  have hCond := isPolyTime_comp' hInitQ (isPolyTime_L_ext hPNP)
  have hCL := isPolyTime_comp'
    (isPolyTime_fst_of (isPolyTime_fst (α := (List Bool × List Bool) × (List Bool × List Bool)) (β := Bool)))
    isPolyTime_uCircLen
  have hRun := isPolyTime_comp'
    (isPolyTime_pair isPolyTime_id (isPolyTime_pair (isPolyTime_const ([] : List Bool)) hCL)) hfold
  exact isPolyTime_cond hCond
    (isPolyTime_pair (isPolyTime_const true) hRun)
    (isPolyTime_const (false, ([] : List Bool)))

/-- Single-bit Phase-2 state update on `(uN, uS)`, state `(alive, jBits, c)`, and new bit `b`. -/
noncomputable def updateStep
    (p : (List Bool × List Bool) × (Bool × List Bool × List Bool) × Bool) :
    Bool × List Bool × List Bool :=
  let uN := p.1.1
  let uS := p.1.2
  let alive := p.2.1.1
  let jBits := p.2.1.2.1
  let c := p.2.1.2.2
  let b := p.2.2
  if !alive then (false, [], [])
  else if evalCirc ((uN, uS), (c, jBits)) == b then
    (true, incBits jBits, c)
  else
    let r := searchCirc (((uN, uS), (jBits, c)), b)
    if r.1 then (true, incBits jBits, r.2) else (false, [], [])

theorem isPolyTime_updateStep (hPNP : ComplexityTheory.P = ComplexityTheory.NP) :
    IsPolyTime updateStep := by
  have hNS : IsPolyTime (fun p : (List Bool × List Bool) × (Bool × List Bool × List Bool) × Bool => p.1) :=
    isPolyTime_fst
  have hSt : IsPolyTime (fun p : (List Bool × List Bool) × (Bool × List Bool × List Bool) × Bool => p.2.1) :=
    isPolyTime_fst_of isPolyTime_snd
  have hAlive := isPolyTime_fst_of hSt
  have hJ := isPolyTime_fst_of (isPolyTime_snd_of hSt)
  have hC := isPolyTime_snd_of (isPolyTime_snd_of hSt)
  have hB : IsPolyTime (fun p : (List Bool × List Bool) × (Bool × List Bool × List Bool) × Bool => p.2.2) :=
    isPolyTime_snd_of isPolyTime_snd
  have hEval := isPolyTime_comp' (isPolyTime_pair hNS (isPolyTime_pair hC hJ)) isPolyTime_evalCirc
  have hIncJ := isPolyTime_comp' hJ isPolyTime_incBits
  have hSearch := isPolyTime_comp'
    (isPolyTime_pair (isPolyTime_pair hNS (isPolyTime_pair hJ hC)) hB)
    (isPolyTime_searchCirc hPNP)
  unfold updateStep
  exact isPolyTime_cond (isPolyTime_not_of hAlive)
    (isPolyTime_const (false, ([] : List Bool), ([] : List Bool)))
    (isPolyTime_cond (isPolyTime_beq_bool hEval hB)
      (isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair hIncJ hC))
      (isPolyTime_cond (isPolyTime_fst_of hSearch)
        (isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair hIncJ (isPolyTime_snd_of hSearch)))
        (isPolyTime_const (false, ([] : List Bool), ([] : List Bool)))))

private lemma listFold_updateStep_len_bound
    (uN uS : List Bool) (st : Bool × List Bool × List Bool) (bs : List Bool) :
    let r := listFold updateStep ((uN, uS), st, bs)
    r.2.1.length ≤ st.2.1.length ∧
    r.2.2.length ≤ max st.2.2.length (circLen uN.length uS.length) := by
  induction bs generalizing st with
  | nil => simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [updateStep]
      split_ifs with h1 h2 h3
      · rcases ih (false, [], []) with ⟨hJ, hC⟩
        exact ⟨hJ.trans (by simp), hC.trans (by simp)⟩
      · rcases ih (true, incBits st.2.1, st.2.2) with ⟨hJ, hC⟩
        rw [length_incBits] at hJ
        exact ⟨hJ, hC⟩
      · rcases ih (true, incBits st.2.1, (searchCirc (((uN, uS), (st.2.1, st.2.2)), b)).2) with ⟨hJ, hC⟩
        rw [length_incBits] at hJ
        have hsc := searchCirc_snd_length_le (((uN, uS), (st.2.1, st.2.2)), b)
        dsimp only at hsc hC
        exact ⟨hJ, hC.trans (by omega)⟩
      · rcases ih (false, [], []) with ⟨hJ, hC⟩
        exact ⟨hJ.trans (by simp), hC.trans (by simp)⟩

theorem isPolyTime_listFold_updateStep (hPNP : ComplexityTheory.P = ComplexityTheory.NP) :
    IsPolyTime (listFold updateStep) := by
  refine isPolyTime_listFold updateStep (isPolyTime_updateStep hPNP)
    (Polynomial.C 6 * Polynomial.X * Polynomial.X + Polynomial.C 20 * Polynomial.X + Polynomial.C 20) ?_
  intro ⟨uN, uS⟩ ⟨alive, jBits, c⟩ bs pref _
  have hlen := listFold_updateStep_len_bound uN uS (alive, jBits, c) pref
  rcases hst : listFold updateStep ((uN, uS), (alive, jBits, c), pref) with ⟨al', j', c'⟩
  rw [hst] at hlen
  dsimp only at hlen
  set N := (bitEncode ((uN, uS), (alive, jBits, c), bs)).length
  have hN : N ≥ 3 * uN.length + 3 * uS.length + 3 * jBits.length + 3 * c.length := by
    simp only [N, length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool]
    omega
  have hcl : circLen uN.length uS.length ≤ (2 * N + 1) * (N + 1) := by
    dsimp only [circLen]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hsq : 3 * circLen uN.length uS.length ≤ 6 * N * N + 9 * N + 3 := by
    calc 3 * circLen uN.length uS.length
        ≤ 3 * ((2 * N + 1) * (N + 1)) := Nat.mul_le_mul_left 3 hcl
      _ = 6 * N * N + 9 * N + 3 := by ring
  have hstLen : (bitEncode (al', j', c')).length ≤ 6 * j'.length + 3 * c'.length + 10 := by
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool]
    omega
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- Consistency of a fixed-length circuit `c` with a truth-table prefix `tt`. -/
def CircConsistent (n S : ℕ) (uN uS tt c : List Bool) : Prop :=
  c.length = circLen n S ∧
  ∀ i < tt.length, tt.getD i false = evalCirc ((uN, uS), (c, natToBits n i))

lemma updateStep_spec {n S : ℕ} {uN uS tt : List Bool}
    (huN : uN.length = n) (huS : uS.length = S) (htt : tt.length < 2 ^ n)
    (st : Bool × List Bool × List Bool)
    (hAlive : st.1 = true → st.2.1.length = n ∧ st.2.1 = natToBits n tt.length ∧
      CircConsistent n S uN uS tt st.2.2)
    (hDead : st.1 = false → ¬ ∃ c, CircConsistent n S uN uS tt c)
    (b : Bool) :
    let st' := updateStep ((uN, uS), st, b)
    (st'.1 = true →
      st'.2.1.length = n ∧
      (tt.length + 1 < 2 ^ n → st'.2.1 = natToBits n (tt.length + 1)) ∧
      CircConsistent n S uN uS (tt ++ [b]) st'.2.2) ∧
    (st'.1 = false → ¬ ∃ c, CircConsistent n S uN uS (tt ++ [b]) c) := by
  have hnot_ext : (¬ ∃ c, CircConsistent n S uN uS tt c) →
      ¬ ∃ c, CircConsistent n S uN uS (tt ++ [b]) c := by
    intro hno ⟨c, hclen, hceval⟩
    apply hno
    refine ⟨c, hclen, fun i hi => ?_⟩
    have h := hceval i (by simp; omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD] at h
    exact h
  dsimp only [updateStep]
  cases ha : st.1 with
  | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact ⟨fun h => by simp at h, fun _ => hnot_ext (hDead ha)⟩
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases hAlive ha with ⟨hjlen, hjeq, hcons⟩
      have hincLen : (incBits st.2.1).length = n := by rw [length_incBits, hjlen]
      have hincEq : tt.length + 1 < 2 ^ n → incBits st.2.1 = natToBits n (tt.length + 1) := by
        intro hlt
        have hbits : bitsToNat st.2.1 = tt.length := by rw [hjeq, bitsToNat_natToBits htt]
        have hincBits : bitsToNat (incBits st.2.1) = tt.length + 1 := by
          rw [bitsToNat_incBits (by rw [hbits, hjlen]; exact hlt), hbits]
        rw [← hincLen, ← hincBits, natToBits_bitsToNat]
      have hcons_of : ∀ c', c'.length = circLen n S →
          (∀ i < tt.length, evalCirc ((uN, uS), (st.2.2, natToBits n i)) =
            evalCirc ((uN, uS), (c', natToBits n i))) →
          evalCirc ((uN, uS), (c', natToBits n tt.length)) = b →
          CircConsistent n S uN uS (tt ++ [b]) c' := by
        intro c' hc'len hagree hevalb
        refine ⟨hc'len, fun i hi => ?_⟩
        simp only [List.length_append, List.length_cons, List.length_nil] at hi
        by_cases hlt : i < tt.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
          rw [hcons.2 i hlt, hagree i hlt]
        · have heqi : i = tt.length := by omega
          subst heqi
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
          simp [hevalb]
      split_ifs with heq hok
      · simp only [beq_iff_eq] at heq
        refine ⟨fun _ => ⟨hincLen, hincEq, hcons_of st.2.2 hcons.1 (fun _ _ => rfl) (by rw [← hjeq]; exact heq)⟩,
          fun h => by simp at h⟩
      · rcases searchCirc_correct uN uS st.2.1 st.2.2 b (by omega) with ⟨_, hres⟩
        rcases hres hok with ⟨hc'len, hagree, hevalb⟩
        rw [huN, huS] at hc'len
        have hagree' : ∀ i < tt.length, evalCirc ((uN, uS), (st.2.2, natToBits n i)) =
            evalCirc ((uN, uS), ((searchCirc (((uN, uS), (st.2.1, st.2.2)), b)).2, natToBits n i)) := by
          intro i hi
          have h := hagree i (by rw [hjeq, bitsToNat_natToBits htt]; exact hi)
          simpa [huN] using h
        refine ⟨fun _ => ⟨hincLen, hincEq, hcons_of _ hc'len hagree' (by rw [← hjeq]; exact hevalb)⟩,
          fun h => by simp at h⟩
      · refine ⟨fun h => by simp at h, fun _ => ?_⟩
        rintro ⟨c', hc'len, hc'eval⟩
        rcases searchCirc_correct uN uS st.2.1 st.2.2 b (by omega) with ⟨hiff, _⟩
        have htrue : (searchCirc (((uN, uS), (st.2.1, st.2.2)), b)).1 = true := by
          rw [hiff]
          refine ⟨c', by rw [huN, huS]; exact hc'len, fun i hi => ?_, ?_⟩
          · rw [hjeq, bitsToNat_natToBits htt] at hi
            rw [huN, ← hcons.2 i hi]
            have h := hc'eval i (by simp; omega)
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD] at h
            exact h
          · rw [hjeq]
            have h := hc'eval tt.length (by simp)
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)] at h
            simpa using h.symm
        exact hok htrue

lemma listFold_updateStep_spec {n S : ℕ} {uN uS : List Bool}
    (huN : uN.length = n) (huS : uS.length = S)
    (buf : List Bool) (hbuf : buf.length ≤ 2 ^ n) :
    let j0 := List.replicate n false
    let c0 := List.replicate (circLen n S) false
    let r := listFold updateStep ((uN, uS), (true, j0, c0), buf)
    (r.1 = true →
      r.2.1.length = n ∧
      (buf.length < 2 ^ n → r.2.1 = natToBits n buf.length) ∧
      CircConsistent n S uN uS buf r.2.2) ∧
    (r.1 = false → ¬ ∃ c, CircConsistent n S uN uS buf c) := by
  induction buf using List.reverseRecOn with
  | nil =>
      simp only [listFold_nil, List.length_nil, List.length_replicate, true_imp_iff,
        Bool.true_eq_false, false_imp_iff, and_true]
      refine ⟨trivial, fun _ => ?_, by simp [CircConsistent]⟩
      apply List.ext_getElem (by simp [natToBits])
      intro i hi _
      simp [natToBits]
  | append_singleton buf b ih =>
      have hblt : buf.length < 2 ^ n := by simp at hbuf; omega
      rcases ih (le_of_lt hblt) with ⟨hA, hD⟩
      dsimp only
      rw [listFold_append, listFold_cons, listFold_nil]
      simpa [List.length_append] using updateStep_spec huN huS hblt _
        (fun h => let ⟨h1, h2, h3⟩ := hA h; ⟨h1, h2 hblt, h3⟩) hD b

end PrefixSearch

/- ## Section 6: 2-Phase Streaming Algorithm & Generic `streaming_mcsp_of_P_eq_NP` -/

section StreamingAlgorithm

/-- Transition from Phase 1 (buffer `buf` of length `s(n)`) to Phase 2 (compressed circuit state). -/
noncomputable def phase1To2 (p₀ : Polynomial ℕ) (p : ℕ × List Bool) : List Bool :=
  let budget := List.replicate (p₀.eval p.2.length) true
  let rN := natToUnaryCapped (p.1, budget)
  if !rN.1 then [true, false]
  else
    let uN := rN.2
    let uS := mapConstList true p.2
    let j0 := mapConstList false uN
    let c0 := mapConstList false (uCircLen (uN, uS))
    let res := listFold updateStep ((uN, uS), (true, j0, c0), p.2)
    if res.1 then true :: true :: pack4 ((uN, uS), (res.2.1, res.2.2))
    else [true, false]

theorem isPolyTime_phase1To2 (p₀ : Polynomial ℕ) (hPNP : ComplexityTheory.P = ComplexityTheory.NP) :
    IsPolyTime (phase1To2 p₀) := by
  have hBudget := isPolyTime_comp' (isPolyTime_snd (α := ℕ) (β := List Bool)) (isPolyTime_unaryPoly p₀)
  have hRN := isPolyTime_comp' (isPolyTime_pair isPolyTime_fst hBudget) isPolyTime_natToUnaryCapped
  have hUN := isPolyTime_snd_of hRN
  have hUS := isPolyTime_comp' (isPolyTime_snd (α := ℕ) (β := List Bool)) (isPolyTime_mapConstList true)
  have hJ0 := isPolyTime_comp' hUN (isPolyTime_mapConstList false)
  have hCL := isPolyTime_comp' (isPolyTime_pair hUN hUS) isPolyTime_uCircLen
  have hC0 := isPolyTime_comp' hCL (isPolyTime_mapConstList false)
  have hRes := isPolyTime_comp'
    (isPolyTime_pair (isPolyTime_pair hUN hUS)
      (isPolyTime_pair (isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair hJ0 hC0)) isPolyTime_snd))
    (isPolyTime_listFold_updateStep hPNP)
  have hPack := isPolyTime_comp'
    (isPolyTime_pair (isPolyTime_pair hUN hUS) (isPolyTime_snd_of hRes))
    isPolyTime_pack4
  unfold phase1To2
  exact isPolyTime_cond (isPolyTime_not_of (isPolyTime_fst_of hRN))
    (isPolyTime_const [true, false])
    (isPolyTime_cond (isPolyTime_fst_of hRes)
      (isPolyTime_cons_of (isPolyTime_const true) (isPolyTime_cons_of (isPolyTime_const true) hPack))
      (isPolyTime_const [true, false]))

/-- Initial streaming state (Phase 1 with empty buffer). -/
def streamInit : ℕ → List Bool := fun _ => [false]

theorem isPolyTime_streamInit : IsPolyTime streamInit := isPolyTime_const [false]

/-- One-bit streaming transition function parameterized by `p₀` and `ltThresh`. -/
noncomputable def streamStep (p₀ : Polynomial ℕ) (ltThresh : ℕ × List Bool → Bool)
    (p : ℕ × List Bool × Bool) : List Bool :=
  let n := p.1
  let q := p.2.1
  let b := p.2.2
  if !(q.headD false) then
    let buf' := q.tail ++ [b]
    if ltThresh (n, buf') then false :: buf'
    else phase1To2 p₀ (n, buf')
  else if q.tail.headD false then
    let u := unpack4 q.tail.tail
    if !u.1 then [true, false]
    else
      let res := updateStep (u.2.1, (true, u.2.2.1, u.2.2.2), b)
      if res.1 then true :: true :: pack4 (u.2.1, (res.2.1, res.2.2))
      else [true, false]
  else
    [true, false]

theorem isPolyTime_streamStep (p₀ : Polynomial ℕ) {ltThresh : ℕ × List Bool → Bool}
    (hlt : IsPolyTime ltThresh) (hPNP : ComplexityTheory.P = ComplexityTheory.NP) :
    IsPolyTime (streamStep p₀ ltThresh) := by
  have hN : IsPolyTime (fun p : ℕ × List Bool × Bool => p.1) := isPolyTime_fst
  have hQ : IsPolyTime (fun p : ℕ × List Bool × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hB : IsPolyTime (fun p : ℕ × List Bool × Bool => p.2.2) := isPolyTime_snd_of isPolyTime_snd
  have hBuf' := isPolyTime_snoc_of (isPolyTime_tail_of hQ) hB
  have hPhase1 := isPolyTime_cond
    (isPolyTime_comp' (isPolyTime_pair hN hBuf') hlt)
    (isPolyTime_cons_of (isPolyTime_const false) hBuf')
    (isPolyTime_comp' (isPolyTime_pair hN hBuf') (isPolyTime_phase1To2 p₀ hPNP))
  have hU := isPolyTime_comp' (isPolyTime_tail_of (isPolyTime_tail_of hQ)) isPolyTime_unpack4
  have hUPay := isPolyTime_snd_of hU
  have hUpd := isPolyTime_comp'
    (isPolyTime_pair (isPolyTime_fst_of hUPay)
      (isPolyTime_pair (isPolyTime_pair (isPolyTime_const true) (isPolyTime_snd_of hUPay)) hB))
    (isPolyTime_updateStep hPNP)
  have hPack := isPolyTime_comp'
    (isPolyTime_pair (isPolyTime_fst_of hUPay) (isPolyTime_snd_of hUpd))
    isPolyTime_pack4
  have hPhase2Alive := isPolyTime_cond (isPolyTime_not_of (isPolyTime_fst_of hU))
    (isPolyTime_const [true, false])
    (isPolyTime_cond (isPolyTime_fst_of hUpd)
      (isPolyTime_cons_of (isPolyTime_const true) (isPolyTime_cons_of (isPolyTime_const true) hPack))
      (isPolyTime_const [true, false]))
  unfold streamStep
  exact isPolyTime_cond (isPolyTime_not_of (isPolyTime_headD_of hQ))
    hPhase1
    (isPolyTime_cond (isPolyTime_headD_of (isPolyTime_tail_of hQ))
      hPhase2Alive
      (isPolyTime_const [true, false]))

/-- Streaming acceptance predicate (accepts iff in Phase 2 alive state). -/
def streamAcc (p : ℕ × List Bool) : Bool :=
  p.2.headD false && p.2.tail.headD false

theorem isPolyTime_streamAcc : IsPolyTime streamAcc := by
  unfold streamAcc
  exact isPolyTime_and (isPolyTime_headD_of isPolyTime_snd)
    (isPolyTime_headD_of (isPolyTime_tail_of isPolyTime_snd))

/-- Streaming state invariant for prefix `tt` of length `≤ 2 ^ n`. -/
private def StreamInv (s : ℕ → ℕ) (n : ℕ) (tt q : List Bool) : Prop :=
  if tt.length < s n then
    q = false :: tt
  else
    let uN := List.replicate n true
    let uS := List.replicate (s n) true
    (∃ jBits c, q = true :: true :: pack4 ((uN, uS), (jBits, c)) ∧
      jBits.length = n ∧
      (tt.length < 2 ^ n → jBits = natToBits n tt.length) ∧
      CircConsistent n (s n) uN uS tt c) ∨
    (q = [true, false] ∧ ¬ ∃ c, CircConsistent n (s n) uN uS tt c)

private lemma stream_foldl_inv (s : ℕ → ℕ) (p₀ : Polynomial ℕ)
    (hs_pos : ∀ n, 1 ≤ s n) (hn_le : ∀ n, n ≤ p₀.eval (s n))
    (n : ℕ) (tt : List Bool) (htt : tt.length ≤ 2 ^ n) :
    StreamInv s n tt
      (tt.foldl (fun q b => streamStep p₀ (fun p => decide (p.2.length < s p.1)) (n, q, b))
        (streamInit n)) := by
  induction tt using List.reverseRecOn with
  | nil =>
      simp only [List.foldl_nil, streamInit, StreamInv, List.length_nil]
      have hpos : 0 < s n := hs_pos n
      simp [hpos]
  | append_singleton tt b ih =>
      have htt_lt : tt.length < 2 ^ n := by simp at htt; omega
      have hIH := ih (le_of_lt htt_lt)
      set q := tt.foldl (fun q b => streamStep p₀ (fun p => decide (p.2.length < s p.1)) (n, q, b))
        (streamInit n)
      rw [List.foldl_concat]
      change StreamInv s n (tt ++ [b])
        (streamStep p₀ (fun p => decide (p.2.length < s p.1)) (n, q, b))
      by_cases hlt1 : tt.length < s n
      · simp only [StreamInv, hlt1, ↓reduceIte] at hIH
        rw [hIH]
        dsimp only [streamStep]
        simp only [List.headD_cons, Bool.not_false, ↓reduceIte, List.tail_cons]
        by_cases hlt2 : (tt ++ [b]).length < s n
        · simp only [hlt2, decide_true, ↓reduceIte, StreamInv]
        · simp only [hlt2, decide_false, Bool.false_eq_true, ↓reduceIte, StreamInv]
          have hlen_eq : (tt ++ [b]).length = s n := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hlt2 ⊢; omega
          have hbud : n ≤ (List.replicate (p₀.eval (s n)) true).length := by
            rw [List.length_replicate]; exact hn_le n
          have hrN1 : (natToUnaryCapped (n, List.replicate (p₀.eval (s n)) true)).1 = true :=
            (natToUnaryCapped_iff n _).mpr hbud
          have hrN2 : (natToUnaryCapped (n, List.replicate (p₀.eval (s n)) true)).2 =
              List.replicate n true := natToUnaryCapped_val hbud
          set res := listFold updateStep
            ((List.replicate n true, List.replicate (s n) true),
              (true, List.replicate n false, List.replicate (circLen n (s n)) false), tt ++ [b])
          have hph : phase1To2 p₀ (n, tt ++ [b]) =
              if res.1 then true :: true :: pack4 ((List.replicate n true, List.replicate (s n) true), (res.2.1, res.2.2))
              else [true, false] := by
            dsimp only [phase1To2, res]
            rw [hlen_eq, hrN1, hrN2]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mapConstList_eq, hlen_eq,
              List.length_replicate, length_uCircLen]
          rw [hph]
          have hspec := listFold_updateStep_spec
            (uN := List.replicate n true) (uS := List.replicate (s n) true)
            (List.length_replicate) (List.length_replicate) (tt ++ [b]) htt
          cases hres1 : res.1 with
          | true =>
              simp only [↓reduceIte]
              left
              rcases hspec.1 hres1 with ⟨h1, h2, h3⟩
              exact ⟨res.2.1, res.2.2, rfl, h1, h2, h3⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              right
              exact ⟨trivial, hspec.2 hres1⟩
      · have hlt2 : ¬ (tt ++ [b]).length < s n := by simp; omega
        simp only [StreamInv, hlt1, hlt2, ↓reduceIte] at hIH ⊢
        rcases hIH with ⟨jBits, c, hq, hjlen, hjeq, hcons⟩ | ⟨hq, hdead⟩
        · rw [hq]
          dsimp only [streamStep]
          simp only [List.headD_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.tail_cons, unpack4_pack4]
          have hspec := updateStep_spec (n := n) (S := s n)
            (uN := List.replicate n true) (uS := List.replicate (s n) true)
            (List.length_replicate) (List.length_replicate) htt_lt
            (true, jBits, c) (fun _ => ⟨hjlen, hjeq htt_lt, hcons⟩) (fun h => by simp at h) b
          set res := updateStep ((List.replicate n true, List.replicate (s n) true), (true, jBits, c), b)
          cases hres1 : res.1 with
          | true =>
              simp only [↓reduceIte]
              left
              rcases hspec.1 hres1 with ⟨h1, h2, h3⟩
              exact ⟨res.2.1, res.2.2, rfl, h1, by simpa [List.length_append] using h2, h3⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              right
              exact ⟨trivial, hspec.2 hres1⟩
        · rw [hq]
          dsimp only [streamStep]
          simp only [List.headD_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          right
          refine ⟨trivial, fun ⟨c, hclen, hceval⟩ => hdead ⟨c, hclen, fun i hi => ?_⟩⟩
          have h := hceval i (by simp; omega)
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD] at h
          exact h

private lemma length_pack4 (a b c d : List Bool) :
    (pack4 ((a, b), (c, d))).length = 2 * a.length + 2 * b.length + 2 * c.length + d.length + 3 := by
  simp only [pack4, List.length_append, length_delimit]
  omega

/-- **Generic Streaming MCSP Theorem under `P = NP`**:
For any threshold `s : ℕ → ℕ` with `1 ≤ s n ≤ 2 ^ n`, `n ≤ p₀(s n)` for a fixed polynomial `p₀`,
and poly-time decidable length-threshold predicate `buf.length < s n`, `P = NP` yields a uniform
one-pass polynomial-time streaming algorithm for truth-table `MCSP[s(n)]` with `poly(s(n))` state. -/
theorem streaming_mcsp_of_P_eq_NP
    (s : ℕ → ℕ)
    (hs_pos : ∀ n, 1 ≤ s n)
    (hs_le : ∀ n, s n ≤ 2 ^ n)
    (p₀ : Polynomial ℕ)
    (hn_le : ∀ n, n ≤ p₀.eval (s n))
    (hlt : ComplexityTheory.IsPolyTime (fun p : ℕ × List Bool => decide (p.2.length < s p.1)))
    (hPNP : ComplexityTheory.P = ComplexityTheory.NP) :
    let isMCSP : List Bool → Prop := fun tt =>
      ∃ n : ℕ, tt.length = 2 ^ n ∧ ∃ (g : List (ℕ × ℕ)) (o : ℕ),
        g.length ≤ s n ∧ ∀ j < 2 ^ n,
          tt.getD j false = (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
            (false :: true :: List.ofFn fun k : Fin n => Nat.testBit j k.val)).getD o false
    ∃ (init : ℕ → List Bool) (step : ℕ × List Bool × Bool → List Bool)
      (acc : ℕ × List Bool → Bool) (p : Polynomial ℕ),
      ComplexityTheory.IsPolyTime init ∧ ComplexityTheory.IsPolyTime step ∧
      ComplexityTheory.IsPolyTime acc ∧
      (∀ (n : ℕ) (tt : List Bool), tt.length ≤ 2 ^ n →
        (tt.foldl (fun q b => step (n, q, b)) (init n)).length ≤ p.eval (s n)) ∧
      (∀ (n : ℕ) (tt : List Bool), tt.length = 2 ^ n →
        (acc (n, tt.foldl (fun q b => step (n, q, b)) (init n)) = true ↔ isMCSP tt)) := by
  let pState : Polynomial ℕ :=
    Polynomial.C 4 * p₀ + Polynomial.C 2 * Polynomial.X + Polynomial.C 5 +
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) * (Polynomial.C 1 + p₀ + Polynomial.X)
  refine ⟨streamInit, streamStep p₀ (fun p => decide (p.2.length < s p.1)), streamAcc, pState,
    isPolyTime_streamInit, isPolyTime_streamStep p₀ hlt hPNP, isPolyTime_streamAcc, ?_, ?_⟩
  · intro n tt htt
    have hinv := stream_foldl_inv s p₀ hs_pos hn_le n tt htt
    have hpeval : pState.eval (s n) =
        4 * p₀.eval (s n) + 2 * s n + 5 + (2 * s n + 1) * (1 + p₀.eval (s n) + s n) := by
      simp [pState]
    rw [hpeval]
    have hnl := hn_le n
    by_cases hlt' : tt.length < s n
    · simp only [StreamInv, hlt', ↓reduceIte] at hinv
      rw [hinv, List.length_cons]; omega
    · simp only [StreamInv, hlt', ↓reduceIte] at hinv
      rcases hinv with ⟨jBits, c, hq, hjlen, _, hclen, _⟩ | ⟨hq, _⟩
      · rw [hq, List.length_cons, List.length_cons, length_pack4,
          List.length_replicate, List.length_replicate, hjlen, hclen]
        dsimp only [circLen]
        have hmul : (2 * s n + 1) * (1 + n + s n) ≤ (2 * s n + 1) * (1 + p₀.eval (s n) + s n) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      · rw [hq]; simp; omega
  · intro n tt htt
    have hinv := stream_foldl_inv s p₀ hs_pos hn_le n tt (le_of_eq htt)
    have hnotlt : ¬ tt.length < s n := by rw [htt]; exact Nat.not_lt.mpr (hs_le n)
    simp only [StreamInv, hnotlt, ↓reduceIte] at hinv
    have hcirc_iff :
        (∃ c, CircConsistent n (s n) (List.replicate n true) (List.replicate (s n) true) tt c) ↔
        (∃ (g : List (ℕ × ℕ)) (o : ℕ), g.length ≤ s n ∧
          ∀ j < 2 ^ n, tt.getD j false = evalNAND n g o j) := by
      rw [exists_nand_iff_exists_circ (n := n) (S := s n)
        (uN := List.replicate n true) (uS := List.replicate (s n) true)
        List.length_replicate List.length_replicate (2 ^ n) (le_refl _)
        (fun j b => tt.getD j false = b)]
      simp only [CircConsistent, htt]
    have hmcsp_iff :
        (∃ (g : List (ℕ × ℕ)) (o : ℕ), g.length ≤ s n ∧
          ∀ j < 2 ^ n, tt.getD j false = evalNAND n g o j) ↔
        (∃ m : ℕ, tt.length = 2 ^ m ∧ ∃ (g : List (ℕ × ℕ)) (o : ℕ),
          g.length ≤ s m ∧ ∀ j < 2 ^ m,
            tt.getD j false = (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
              (false :: true :: List.ofFn fun k : Fin m => Nat.testBit j k.val)).getD o false) := by
      constructor
      · intro h; exact ⟨n, htt, h⟩
      · rintro ⟨m, hm, h⟩
        have hnm : n = m := Nat.pow_right_injective (by norm_num : 1 < 2) (htt.symm.trans hm)
        subst hnm; exact h
    rcases hinv with ⟨jBits, c, hq, _, _, hcons⟩ | ⟨hq, hdead⟩
    · rw [hq]
      simp only [streamAcc, List.headD_cons, List.tail_cons, Bool.and_true, true_iff]
      exact hmcsp_iff.mp (hcirc_iff.mp ⟨c, hcons⟩)
    · rw [hq]
      simp only [streamAcc, List.headD_cons, List.tail_cons, Bool.true_and, Bool.false_eq_true,
        false_iff]
      intro hm
      exact hdead (hcirc_iff.mpr (hmcsp_iff.mpr hm))

end StreamingAlgorithm

/- ## Section 7: Instantiations (`2 ^ Nat.sqrt n` & PR #167253 Conditional Bridge) -/

section Instantiations

/- ### 1. Poly-Time Threshold Predicate for `s(n) = 2 ^ Nat.sqrt n` -/

private def halveCountStep (p : Bool × (List Bool × List Bool) × Bool) : List Bool × List Bool :=
  if p.2.1.1.isEmpty then p.2.1 else (halfList p.2.1.1, true :: p.2.1.2)

/-- Returns a unary list of length `⌊log₂(buf.length)⌋ + 1` for nonempty `buf` (and `[]` for `[]`). -/
def halveCount (buf : List Bool) : List Bool :=
  (listFold halveCountStep (false, (buf, []), buf)).2

private lemma listFold_halveCountStep_len (a : Bool) (rem uK steps : List Bool) :
    (listFold halveCountStep (a, (rem, uK), steps)).1.length ≤ rem.length ∧
    (listFold halveCountStep (a, (rem, uK), steps)).2.length ≤ uK.length + steps.length := by
  induction steps generalizing rem uK with
  | nil => simp [listFold_nil]
  | cons _ steps ih =>
      rw [listFold_cons]; dsimp only [halveCountStep]
      split_ifs
      · rcases ih rem uK with ⟨h1, h2⟩
        exact ⟨h1, by simp only [List.length_cons]; omega⟩
      · rcases ih (halfList rem) (true :: uK) with ⟨h1, h2⟩
        rw [length_halfList] at h1
        exact ⟨by omega, by simp only [List.length_cons] at h2 ⊢; omega⟩

private lemma listFold_halveCountStep_spec (a : Bool) (rem uK steps : List Bool)
    (hsteps : rem.length ≤ steps.length) :
    let uK' := (listFold halveCountStep (a, (rem, uK), steps)).2
    uK.length ≤ uK'.length ∧
    rem.length < 2 ^ (uK'.length - uK.length) ∧
    (rem.length > 0 → 1 ≤ uK'.length - uK.length ∧ 2 ^ (uK'.length - uK.length - 1) ≤ rem.length) := by
  induction steps generalizing rem uK with
  | nil =>
      simp only [List.length_nil] at hsteps
      have hrem : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hrem
      simp [listFold_nil]
  | cons _ steps ih =>
      rw [listFold_cons]; dsimp only [halveCountStep]
      cases rem with
      | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte]
          exact ih [] uK (by simp)
      | cons b rem =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          have hremLen : (halfList (b :: rem)).length ≤ steps.length := by
            rw [length_halfList, List.length_cons]
            simp only [List.length_cons] at hsteps
            omega
          rcases ih (halfList (b :: rem)) (true :: uK) hremLen with ⟨hle, hlt, hpos⟩
          simp only [List.length_cons, length_halfList] at hle hlt hpos ⊢
          set k' := (listFold halveCountStep (a, (halfList (b :: rem), true :: uK), steps)).2.length - (uK.length + 1)
          have hsub : (listFold halveCountStep (a, (halfList (b :: rem), true :: uK), steps)).2.length - uK.length =
              k' + 1 := by omega
          rw [hsub]
          refine ⟨by omega, ?_, fun _ => ⟨by omega, ?_⟩⟩
          · rw [pow_succ']; omega
          · simp only [Nat.add_sub_cancel]
            by_cases hdiv : (rem.length + 1) / 2 = 0
            · have : rem.length = 0 := by omega
              have hk0 : k' = 0 := by
                have hzero : halfList (b :: rem) = [] :=
                  List.eq_nil_of_length_eq_zero (by rw [length_halfList, List.length_cons]; omega)
                have hnoop : ∀ (s : List Bool) (u : List Bool),
                    (listFold halveCountStep (a, ([], u), s)).2 = u := by
                  intro s; induction s with
                  | nil => intro u; rfl
                  | cons _ s ihs => intro u; rw [listFold_cons]; dsimp only [halveCountStep]; simp [ihs]
                have := hnoop steps (true :: uK)
                dsimp only [k']
                rw [hzero, this]; simp
              rw [hk0]; simp
            · rcases hpos (Nat.pos_of_ne_zero hdiv) with ⟨hk1, hpow⟩
              have hpow' : 2 ^ k' = 2 * 2 ^ (k' - 1) := by
                have hk_eq : k' = (k' - 1) + 1 := by omega
                conv_lhs => rw [hk_eq]
                rw [pow_succ']
              rw [hpow']; omega

theorem isPolyTime_halveCount : IsPolyTime halveCount := by
  have hSt : IsPolyTime (fun p : Bool × (List Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hRem := isPolyTime_fst_of hSt
  have hUK := isPolyTime_snd_of hSt
  have hstep : IsPolyTime halveCountStep := by
    unfold halveCountStep
    exact isPolyTime_cond (isPolyTime_isEmpty_of hRem) hSt
      (isPolyTime_pair (isPolyTime_comp' hRem isPolyTime_halfList)
        (isPolyTime_cons_of (isPolyTime_const true) hUK))
  have hfold : IsPolyTime (listFold halveCountStep) := by
    refine isPolyTime_listFold halveCountStep hstep (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) ?_
    intro a ⟨rem, uK⟩ bs pref hp
    have hplen := prefix_length_le hp
    have hlen := listFold_halveCountStep_len a rem uK pref
    rcases hst : listFold halveCountStep (a, (rem, uK), pref) with ⟨rem', uK'⟩
    rw [hst] at hlen
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hlen ⊢
    omega
  unfold halveCount
  exact isPolyTime_snd_of (isPolyTime_comp'
    (isPolyTime_pair (isPolyTime_const false)
      (isPolyTime_pair (isPolyTime_pair isPolyTime_id (isPolyTime_const ([] : List Bool))) isPolyTime_id))
    hfold)

/-- Exact poly-time decision procedure for `buf.length < 2 ^ Nat.sqrt n`. -/
def ltThreshNatSqrt (p : ℕ × List Bool) : Bool :=
  if p.2.isEmpty then true
  else
    let uK := halveCount p.2
    let uSq := unaryMul (uK, uK)
    !(natToUnaryCapped (p.1, uSq.tail)).1

lemma ltThreshNatSqrt_eq (p : ℕ × List Bool) :
    ltThreshNatSqrt p = decide (p.2.length < 2 ^ Nat.sqrt p.1) := by
  rcases p with ⟨n, buf⟩
  unfold ltThreshNatSqrt
  cases buf with
  | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, List.length_nil]
      have hpos : 0 < 2 ^ Nat.sqrt n := Nat.one_le_two_pow
      simp [hpos]
  | cons b buf =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hspec := listFold_halveCountStep_spec false (b :: buf) [] (b :: buf) (le_refl _)
      change _ ∧ (b :: buf).length < 2 ^ ((halveCount (b :: buf)).length - 0) ∧ _ at hspec
      rcases hspec with ⟨_, hlt, hpos⟩
      rcases hpos (by simp) with ⟨hk1, hge⟩
      simp only [Nat.sub_zero] at hlt hk1 hge
      set k := (halveCount (b :: buf)).length
      have hsq_pos : 1 ≤ k * k := Nat.mul_pos hk1 hk1
      have htail_len : (unaryMul (halveCount (b :: buf), halveCount (b :: buf))).tail.length = k * k - 1 := by
        rw [List.length_tail, length_unaryMul]
      have hiff : (b :: buf).length < 2 ^ Nat.sqrt n ↔ k * k ≤ n := by
        rw [← Nat.le_sqrt]
        constructor
        · intro h
          have h2 : 2 ^ (k - 1) < 2 ^ Nat.sqrt n := lt_of_le_of_lt hge h
          have hlt' : k - 1 < Nat.sqrt n :=
            (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
          omega
        · intro h
          exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) h)
      rw [Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decide_eq_true_eq,
        natToUnaryCapped_iff, htail_len, hiff]
      omega

theorem isPolyTime_ltThreshNatSqrt :
    ComplexityTheory.IsPolyTime (fun p : ℕ × List Bool => decide (p.2.length < 2 ^ Nat.sqrt p.1)) := by
  have heq : (fun p : ℕ × List Bool => decide (p.2.length < 2 ^ Nat.sqrt p.1)) = ltThreshNatSqrt := by
    funext p; exact (ltThreshNatSqrt_eq p).symm
  rw [heq]
  unfold ltThreshNatSqrt
  have hUK := isPolyTime_comp' (isPolyTime_snd (α := ℕ) (β := List Bool)) isPolyTime_halveCount
  have hUSq := isPolyTime_comp' (isPolyTime_pair hUK hUK) isPolyTime_unaryMul
  have hCap := isPolyTime_comp'
    (isPolyTime_pair isPolyTime_fst (isPolyTime_tail_of hUSq)) isPolyTime_natToUnaryCapped
  exact isPolyTime_cond (isPolyTime_isEmpty_of isPolyTime_snd)
    (isPolyTime_const true)
    (isPolyTime_not_of (isPolyTime_fst_of hCap))

/- ### 2. Elementary Threshold Growth Bounds -/

private lemma sq_succ_le_two_mul_two_pow (k : ℕ) : (k + 1) ^ 2 ≤ 2 * 2 ^ k + 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rcases k with _ | _ | k
      · norm_num
      · norm_num
      · have h1 : (k + 1 + 1 + 1 + 1) ^ 2 + 1 + (k * k + 4 * k + 1) = 2 * (k + 1 + 1 + 1) ^ 2 := by ring
        have h2 : 2 * 2 ^ (k + 1 + 1 + 1) = 2 * (2 * 2 ^ (k + 1 + 1)) := by ring
        omega

private lemma nat_le_two_mul_two_pow_sqrt (n : ℕ) : n ≤ 2 * 2 ^ Nat.sqrt n := by
  have hlt : n < (Nat.sqrt n + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt n
  have hbd := sq_succ_le_two_mul_two_pow (Nat.sqrt n)
  omega

private lemma two_pow_nat_sqrt_le_ceil_real (n : ℕ) :
    2 ^ Nat.sqrt n ≤ Nat.ceil ((2 : ℝ) ^ Real.sqrt n) := by
  have hsqrt : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
    refine Real.le_sqrt_of_sq_le ?_
    have hle : ((Nat.sqrt n * Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le n
    simpa [sq] using hle
  have hle : ((2 ^ Nat.sqrt n : ℕ) : ℝ) ≤ (2 : ℝ) ^ Real.sqrt n := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (Nat.sqrt n)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hsqrt
  exact_mod_cast hle.trans (Nat.le_ceil _)

private lemma ceil_real_two_pow_sqrt_le_two_pow (n : ℕ) :
    Nat.ceil ((2 : ℝ) ^ Real.sqrt n) ≤ 2 ^ n := by
  refine Nat.ceil_le.mpr ?_
  have hsqrt : Real.sqrt n ≤ (n : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n, ?_⟩
    have hle : n ≤ n * n := Nat.le_mul_self n
    have hcast : (n : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hle
    simpa [sq] using hcast
  calc (2 : ℝ) ^ Real.sqrt n
      ≤ (2 : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hsqrt
    _ = ((2 ^ n : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast

/- ### 3. Unconditional `r5_h1_nat_sqrt` (`s(n) = 2 ^ Nat.sqrt n`) -/

/-- **Unconditional `R5.H1` for `s(n) = 2 ^ Nat.sqrt n`**:
Under `P = NP`, truth-table `MCSP[2^⌊√n⌋]` (fan-in-2 NAND circuits) admits a uniform one-pass
polynomial-time streaming algorithm with `poly(2^⌊√n⌋)` state. Zero extra hypotheses. -/
theorem r5_h1_nat_sqrt :
    let isMCSP : List Bool → Prop := fun tt =>
      ∃ n : ℕ, tt.length = 2 ^ n ∧ ∃ (g : List (ℕ × ℕ)) (o : ℕ),
        g.length ≤ 2 ^ Nat.sqrt n ∧ ∀ j < 2 ^ n,
          tt.getD j false = (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
            (false :: true :: List.ofFn fun k : Fin n => Nat.testBit j k.val)).getD o false
    let hasStream : Prop :=
      ∃ (init : ℕ → List Bool) (step : ℕ × List Bool × Bool → List Bool)
        (acc : ℕ × List Bool → Bool) (p : Polynomial ℕ),
        ComplexityTheory.IsPolyTime init ∧ ComplexityTheory.IsPolyTime step ∧
        ComplexityTheory.IsPolyTime acc ∧
        (∀ (n : ℕ) (tt : List Bool), tt.length ≤ 2 ^ n →
          (tt.foldl (fun q b => step (n, q, b)) (init n)).length ≤ p.eval (2 ^ Nat.sqrt n)) ∧
        (∀ (n : ℕ) (tt : List Bool), tt.length = 2 ^ n →
          (acc (n, tt.foldl (fun q b => step (n, q, b)) (init n)) = true ↔ isMCSP tt))
    ComplexityTheory.P = ComplexityTheory.NP → hasStream :=
  streaming_mcsp_of_P_eq_NP
    (fun n => 2 ^ Nat.sqrt n)
    (fun _ => Nat.one_le_two_pow)
    (fun n => Nat.pow_le_pow_right (by norm_num) (Nat.sqrt_le_self n))
    (Polynomial.C 2 * Polynomial.X)
    (fun n => by simpa using nat_le_two_mul_two_pow_sqrt n)
    isPolyTime_ltThreshNatSqrt

/- ### 4. Conditional Bridge to PR #167253's Exact `OMA.R_ComplexityTheory_P_ne_NP_R5.H1` -/

/-- **Conditional Bridge to PR #167253's Exact `R5.H1` (`s(n) = Nat.ceil ((2 : ℝ) ^ Real.sqrt n)`)**:
The exact `OMA.R_ComplexityTheory_P_ne_NP_R5.H1` statement follows directly from
`streaming_mcsp_of_P_eq_NP` plus a single poly-time threshold oracle deciding
`buf.length < Nat.ceil ((2 : ℝ) ^ Real.sqrt n)`.

*Mathematical note on the threshold oracle*: For non-square `n`, `2 ^ √n` is transcendental by the
Gelfond–Schneider theorem, and deciding whether a given integer `m` satisfies `m < ⌈2^√n⌉` in
`poly(m)` time requires an effective lower bound on `|2^√n - m|` (a Baker–Wüstholz linear-forms-in-
logarithms irrationality measure for `2^√n`, which is not currently in Mathlib). By contrast,
replacing `Nat.ceil ((2 : ℝ) ^ Real.sqrt n)` with `2 ^ Nat.sqrt n` eliminates the transcendence
dependency entirely while preserving the identical asymptotic reduction (`r5_h1_nat_sqrt`). -/
theorem r5_h1_ceil_real_of_threshold_poly
    (hThresh : ComplexityTheory.IsPolyTime
      (fun p : ℕ × List Bool => decide (p.2.length < Nat.ceil ((2 : ℝ) ^ Real.sqrt p.1)))) :
    let isMCSP : List Bool → Prop := fun tt =>
      ∃ n : ℕ, tt.length = 2 ^ n ∧ ∃ (g : List (ℕ × ℕ)) (o : ℕ),
        g.length ≤ Nat.ceil ((2 : ℝ) ^ Real.sqrt n) ∧ ∀ j < 2 ^ n,
          tt.getD j false = (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
            (false :: true :: List.ofFn fun k : Fin n => Nat.testBit j k.val)).getD o false
    let hasStream : Prop :=
      ∃ (init : ℕ → List Bool) (step : ℕ × List Bool × Bool → List Bool)
        (acc : ℕ × List Bool → Bool) (p : Polynomial ℕ),
        ComplexityTheory.IsPolyTime init ∧ ComplexityTheory.IsPolyTime step ∧
        ComplexityTheory.IsPolyTime acc ∧
        (∀ (n : ℕ) (tt : List Bool), tt.length ≤ 2 ^ n →
          (tt.foldl (fun q b => step (n, q, b)) (init n)).length ≤
            p.eval (Nat.ceil ((2 : ℝ) ^ Real.sqrt n))) ∧
        (∀ (n : ℕ) (tt : List Bool), tt.length = 2 ^ n →
          (acc (n, tt.foldl (fun q b => step (n, q, b)) (init n)) = true ↔ isMCSP tt))
    ComplexityTheory.P = ComplexityTheory.NP → hasStream :=
  streaming_mcsp_of_P_eq_NP
    (fun n => Nat.ceil ((2 : ℝ) ^ Real.sqrt n))
    (fun n => le_trans Nat.one_le_two_pow (two_pow_nat_sqrt_le_ceil_real n))
    ceil_real_two_pow_sqrt_le_two_pow
    (Polynomial.C 2 * Polynomial.X)
    (fun n => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact (nat_le_two_mul_two_pow_sqrt n).trans
        (Nat.mul_le_mul_left 2 (two_pow_nat_sqrt_le_ceil_real n)))
    hThresh

end Instantiations

end R5H1

export R5H1 (streaming_mcsp_of_P_eq_NP r5_h1_nat_sqrt r5_h1_ceil_real_of_threshold_poly)




theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R5.H1 :=
  R5H1.r5_h1_nat_sqrt
