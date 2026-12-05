import OMAStatements.S_mse_383606

-- Problem: Math.SE 383606 as formalized (verifier time bounded in the length of x only, with
-- the machine required to halt with exactly the one-symbol output on its stack).
-- Refutation: a machine pops a bounded number B of symbols per step, so within c steps it
-- cannot clear a candidate y of length B * c + 2 from the input stack; no verifier exists.

namespace OMA.P_mse_383606
open OMA.S_mse_383606 Turing

section aux
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

def pops : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pops q
  | .peek _ _ q => pops q
  | .pop _ _ q => pops q + 1
  | .load _ q => pops q
  | .branch _ q₁ q₂ => pops q₁ + pops q₂
  | .goto _ => 0
  | .halt => 0

theorem stepAux_len (k : K) : ∀ (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)),
    (S k).length ≤ ((TM2.stepAux q v S).stk k).length + pops q := by
  intro q
  induction q with
  | push k' f q ih =>
    intro v S
    have h := ih v (Function.update S k' (f v :: S k'))
    have h2 : (S k).length ≤ (Function.update S k' (f v :: S k') k).length := by
      by_cases hk : k = k'
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    simp only [TM2.stepAux, pops]
    omega
  | peek k' f q ih =>
    intro v S
    have h := ih (f v (S k').head?) S
    simp only [TM2.stepAux, pops]
    omega
  | pop k' f q ih =>
    intro v S
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    have h2 : (S k).length ≤ (Function.update S k' (S k').tail k).length + 1 := by
      by_cases hk : k = k'
      · subst hk; simp; omega
      · simp [Function.update_of_ne hk]
    simp only [TM2.stepAux, pops]
    omega
  | load a q ih =>
    intro v S
    have h := ih (a v) S
    simp only [TM2.stepAux, pops]
    omega
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S
    have h1 := ih₁ v S
    have h2 := ih₂ v S
    simp only [TM2.stepAux, pops]
    cases f v <;> simp only [cond_true, cond_false] <;> omega
  | goto f => intro v S; simp [TM2.stepAux, pops]
  | halt => intro v S; simp [TM2.stepAux, pops]

theorem iter_none {α : Type} (f : α → Option α) : ∀ n : ℕ, (flip bind f)^[n] none = none := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem iter_len (M : Λ → TM2.Stmt Γ Λ σ) (B : ℕ) (hB : ∀ l, pops (M l) ≤ B) (k : K) :
    ∀ (n : ℕ) (c c' : TM2.Cfg Γ Λ σ), (flip bind (TM2.step M))^[n] (some c) = some c' →
      (c.stk k).length ≤ (c'.stk k).length + B * n := by
  intro n
  induction n with
  | zero =>
    intro c c' h
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h; simp
  | succ n ih =>
    intro c c' h
    rw [Function.iterate_succ_apply] at h
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none =>
      have : flip bind (TM2.step M) (some (⟨none, v, S⟩ : TM2.Cfg Γ Λ σ)) = none := rfl
      rw [this, iter_none] at h
      exact absurd h (by simp)
    | some l =>
      have e : flip bind (TM2.step M) (some (⟨some l, v, S⟩ : TM2.Cfg Γ Λ σ))
          = some (TM2.stepAux (M l) v S) := rfl
      rw [e] at h
      have h1 := ih _ _ h
      have h2 := stepAux_len k (M l) v S
      have h3 := hB l
      have h4 : B * (n + 1) = B * n + B := by ring
      show (S k).length ≤ _
      omega

end aux

theorem haltList_len (tm : FinTM2) (s : List (tm.Γ tm.k₁)) (k : tm.K) :
    (TM2.Cfg.stk (haltList tm s) k).length ≤ s.length := by
  unfold haltList
  dsimp only
  split_ifs with h
  · subst h; simp
  · simp

theorem initList_len (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (TM2.Cfg.stk (initList tm s) tm.k₀).length = s.length := by
  simp [initList]

end OMA.P_mse_383606

open OMA.S_mse_383606 OMA.P_mse_383606 Turing in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_383606.main) := by
  intro h
  obtain ⟨L, ⟨M, R, c, hM, -⟩, -⟩ := h 1 1 le_rfl le_rfl
  obtain ⟨B, hB⟩ : ∃ B, ∀ l, pops (M.tm.m l) ≤ B := by
    have := M.tm.ΛFin
    exact ⟨Finset.univ.sup (fun l => pops (M.tm.m l)), fun l => Finset.le_sup (f := fun l => pops (M.tm.m l)) (Finset.mem_univ l)⟩
  obtain ⟨h1⟩ := hM [] (List.replicate (B * c + 2) true)
  have h2 := iter_len M.tm.m B hB M.tm.k₀ h1.steps (initList M.tm _) (haltList M.tm _)
    h1.evals_in_steps
  have h3 := haltList_len M.tm ([R [] (List.replicate (B * c + 2) true)].map M.outputAlphabet.invFun) M.tm.k₀
  have h4 := initList_len M.tm ((encPair [] (List.replicate (B * c + 2) true)).map M.inputAlphabet.invFun)
  have e1 : ((encPair [] (List.replicate (B * c + 2) true)).map M.inputAlphabet.invFun).length
      = B * c + 3 := by simp [encPair]
  have e2 : ([R [] (List.replicate (B * c + 2) true)].map M.outputAlphabet.invFun).length = 1 := by
    simp
  rw [e1] at h4
  rw [e2] at h3
  have h5 : h1.steps ≤ c := by simpa using h1.steps_le_m
  have h6 : B * h1.steps ≤ B * c := Nat.mul_le_mul_left B h5
  change _ ≤ _ at h2
  omega
