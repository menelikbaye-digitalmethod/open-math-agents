import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1
import Mathlib

/-!
Length-Optimal Proof Systems and Krajíček–Pudlák Hard Generators (`OMA.R_ComplexityTheory_NP_ne_coNP_R1.H2`):
explicit head-bit `FinTM2` competitor-splice theorem and elimination of universal proof-system quantification.

-- Credit: @davegoldblatt, @stochastic-parrot-ftw

Proves:
1. `isPolyTime_splice_head`: for any fallback word `a : List Bool` and polynomial-time maps
   `E F₀ : List Bool → List Bool`, the head-dispatched map
   `fun z => match z with | [] => a | false :: u => E u | true :: u => F₀ u`
   is computable in polynomial time via an explicit `FinTM2` multiplexer over `Bool ⊕ (Σ b, (M b).tm.K)`
   bounded via `OMA.R_ComplexityTheory_NP_ne_coNP_R1.output_growth`, and
2. `krajicek_pudlak_simulation`: if an inhabited language `L` admits a baseline proof system `F₀` and a
   proof system `F` that polynomially length-simulates every competitor system `G` for `L`, then `F`
   admits polynomial-size proofs for every polynomial-time family `E : List Bool → List Bool` of
   `L`-instances (splicing `E` on `false :: u` and `F₀` on `true :: u`),
reducing `OMA.R_ComplexityTheory_NP_ne_coNP_R1.H2` to:
* `H1`: existence of a baseline polynomial-time proof system `F₀` for every inhabited `coNP` language, and
* `H2`: Krajíček–Pudlák's hard polynomial-time tautology-generator conjecture (quantifying over single
  generators `E` rather than competitor proof systems `G`).
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1

open ComplexityTheory BitstringEncoding Turing

private lemma rIn_single {α : Type} {f : α → Option α} {a b : α} (h : f a = some b) :
    ∃ n ≤ 1, (flip bind f)^[n] (some a) = some b :=
  ⟨1, le_rfl, h⟩

private lemma rIn_trans {α : Type} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = some b)
    (h₂ : ∃ n ≤ m₂, (flip bind f)^[n] (some b) = c) :
    ∃ n ≤ m₁ + m₂, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

private lemma rIn_mono {α : Type} {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hm : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

private lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hr
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma iterate_flip_bind_none {α : Type} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private lemma isPolyTime_splice_head (a : List Bool) (E F₀ : List Bool → List Bool)
    (hE : IsPolyTime E) (hF₀ : IsPolyTime F₀) :
    IsPolyTime (fun z : List Bool =>
      match z with
      | [] => a
      | false :: u => E u
      | true :: u => F₀ u) := by
  obtain ⟨q₀, hq₀⟩ := OMA.R_ComplexityTheory_NP_ne_coNP_R1.output_growth hE
  obtain ⟨q₁, hq₁⟩ := OMA.R_ComplexityTheory_NP_ne_coNP_R1.output_growth hF₀
  obtain ⟨M₀⟩ := hE
  obtain ⟨M₁⟩ := hF₀
  let fn : Bool → List Bool → List Bool := fun b => bif b then F₀ else E
  let M : (b : Bool) →
      TM2ComputableInPolyTime
        (BitstringEncoding.toEncoding (α := List Bool)).encode
        (BitstringEncoding.toEncoding (α := List Bool)).encode
        (fn b) :=
    fun b => Bool.rec M₀ M₁ b
  have hKFin : ∀ b : Bool, Fintype (M b).tm.K := fun b => (M b).tm.kFin
  have hΛFin : ∀ b : Bool, Fintype (M b).tm.Λ := fun b => (M b).tm.ΛFin
  have hσFin : ∀ b : Bool, Fintype (M b).tm.σ := fun b => (M b).tm.σFin
  let K_N : Type := Bool ⊕ (Σ b : Bool, (M b).tm.K)
  let G : K_N → Type :=
    fun k => Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) (fun bk => (M bk.1).tm.Γ bk.2)
  let Λ_N : Type := (Unit ⊕ (Bool × Fin 4)) ⊕ (Σ b : Bool, (M b).tm.Λ)
  let σ_N : Type := Option Bool × ((b : Bool) → (M b).tm.σ)
  let initSt : (b : Bool) → (M b).tm.σ := fun b => (M b).tm.initialState
  let writeOut : List Bool → TM2.Stmt G Λ_N σ_N :=
    fun u => u.foldr (fun d st => TM2.Stmt.push (Sum.inl false) (fun _ => d) st) TM2.Stmt.halt
  let liftStmt : ∀ b : Bool,
      TM2.Stmt (M b).tm.Γ (M b).tm.Λ (M b).tm.σ → TM2.Stmt G Λ_N σ_N :=
    fun b =>
      @TM2.Stmt.rec (M b).tm.K (M b).tm.Γ (M b).tm.Λ (M b).tm.σ
        (fun _ => TM2.Stmt G Λ_N σ_N)
        (fun k f _ ih => TM2.Stmt.push (Sum.inr ⟨b, k⟩) (fun v => f (v.2 b)) ih)
        (fun k f _ ih => TM2.Stmt.peek (Sum.inr ⟨b, k⟩)
          (fun v o => (v.1, Function.update v.2 b (f (v.2 b) o))) ih)
        (fun k f _ ih => TM2.Stmt.pop (Sum.inr ⟨b, k⟩)
          (fun v o => (v.1, Function.update v.2 b (f (v.2 b) o))) ih)
        (fun afn _ ih => TM2.Stmt.load
          (fun v => (v.1, Function.update v.2 b (afn (v.2 b)))) ih)
        (fun f _ _ ih₁ ih₂ => TM2.Stmt.branch (fun v => f (v.2 b)) ih₁ ih₂)
        (fun f => TM2.Stmt.goto (fun v => Sum.inr ⟨b, f (v.2 b)⟩))
        (TM2.Stmt.goto (fun _ => Sum.inl (Sum.inr (b, 2))))
  let prog : Λ_N → TM2.Stmt G Λ_N σ_N :=
    fun q => match q with
    | Sum.inr bk => liftStmt bk.1 ((M bk.1).tm.m bk.2)
    | Sum.inl (Sum.inl ()) =>
      TM2.Stmt.pop (Sum.inl false) (fun v o => (o, v.2)) <|
        TM2.Stmt.branch (fun v => v.1.isSome)
          (TM2.Stmt.pop (Sum.inl false) (fun v o => (o, v.2)) <|
            TM2.Stmt.branch (fun v => v.1 == some true)
              (TM2.Stmt.pop (Sum.inl false) (fun v _ => (none, v.2)) <|
                TM2.Stmt.goto fun _ => Sum.inl (Sum.inr (true, 0)))
              (TM2.Stmt.pop (Sum.inl false) (fun v _ => (none, v.2)) <|
                TM2.Stmt.goto fun _ => Sum.inl (Sum.inr (false, 0))))
          (writeOut (bitEncode a).reverse)
    | Sum.inl (Sum.inr (b, p)) =>
      if p = 0 then
        TM2.Stmt.pop (Sum.inl false) (fun v o => (o, v.2)) <|
          TM2.Stmt.branch (fun v => v.1.isSome)
            (TM2.Stmt.push (Sum.inl true) (fun v => v.1.getD false) <|
              TM2.Stmt.goto fun _ => Sum.inl (Sum.inr (b, 0)))
            (TM2.Stmt.goto fun _ => Sum.inl (Sum.inr (b, 1)))
      else if p = 1 then
        TM2.Stmt.pop (Sum.inl true) (fun v o => (o, v.2)) <|
          TM2.Stmt.branch (fun v => v.1.isSome)
            (TM2.Stmt.push (Sum.inr ⟨b, (M b).tm.k₀⟩)
              (fun v => (M b).inputAlphabet.symm (v.1.getD false)) <|
              TM2.Stmt.goto fun _ => Sum.inl (Sum.inr (b, 1)))
            (TM2.Stmt.goto fun _ => Sum.inr ⟨b, (M b).tm.main⟩)
      else if p = 2 then
        TM2.Stmt.pop (Sum.inr ⟨b, (M b).tm.k₁⟩)
          (fun v o => (o.map (M b).outputAlphabet, v.2)) <|
          TM2.Stmt.branch (fun v => v.1.isSome)
            (TM2.Stmt.push (Sum.inl true) (fun v => v.1.getD false) <|
              TM2.Stmt.goto fun _ => Sum.inl (Sum.inr (b, 2)))
            (TM2.Stmt.goto fun _ => Sum.inl (Sum.inr (b, 3)))
      else
        TM2.Stmt.pop (Sum.inl true) (fun v o => (o, v.2)) <|
          TM2.Stmt.branch (fun v => v.1.isSome)
            (TM2.Stmt.push (Sum.inl false) (fun v => v.1.getD false) <|
              TM2.Stmt.goto fun _ => Sum.inl (Sum.inr (b, 3)))
            TM2.Stmt.halt
  let N : FinTM2 :=
    letI : ∀ b : Bool, Fintype (M b).tm.K := hKFin
    letI : ∀ b : Bool, Fintype (M b).tm.Λ := hΛFin
    letI : ∀ b : Bool, Fintype (M b).tm.σ := hσFin
    { K := K_N
      k₀ := Sum.inl false
      k₁ := Sum.inl false
      Γ := G
      Λ := Λ_N
      main := Sum.inl (Sum.inl ())
      σ := σ_N
      initialState := (none, initSt)
      Γk₀Fin := inferInstanceAs (Fintype Bool)
      m := prog }
  let empSub : ∀ (b : Bool) (k : (M b).tm.K), List ((M b).tm.Γ k) := fun _ _ => []
  let onlySub : ∀ (b : Bool), (∀ k, List ((M b).tm.Γ k)) →
      ∀ (b' : Bool) (k : (M b').tm.K), List ((M b').tm.Γ k) :=
    fun b Sb => Function.update empSub b Sb
  let mkAll : List Bool → List Bool →
      (∀ (b : Bool) (k : (M b).tm.K), List ((M b).tm.Γ k)) → ∀ k : K_N, List (G k) :=
    fun i scr S k => match k with
      | Sum.inl false => i
      | Sum.inl true => scr
      | Sum.inr bk => S bk.1 bk.2
  have upd_false (i scr : List Bool) (i' : List (G (Sum.inl false)))
      (S : ∀ (b : Bool) (k : (M b).tm.K), List ((M b).tm.Γ k)) :
      Function.update (mkAll i scr S) (Sum.inl false) i' = mkAll i' scr S := by
    funext k
    rcases k with (_ | _) | bk
    · exact Function.update_self ..
    · have hne : (Sum.inl true : K_N) ≠ Sum.inl false :=
        fun h => Bool.noConfusion (Sum.inl.inj h)
      rw [Function.update_of_ne hne]
    · simp [Function.update, mkAll]
  have upd_true (i scr : List Bool) (scr' : List (G (Sum.inl true)))
      (S : ∀ (b : Bool) (k : (M b).tm.K), List ((M b).tm.Γ k)) :
      Function.update (mkAll i scr S) (Sum.inl true) scr' = mkAll i scr' S := by
    funext k
    rcases k with (_ | _) | bk
    · have hne : (Sum.inl false : K_N) ≠ Sum.inl true :=
        fun h => Bool.noConfusion (Sum.inl.inj h)
      rw [Function.update_of_ne hne]
    · exact Function.update_self ..
    · simp [Function.update, mkAll]
  have upd_sub (i scr : List Bool) (b : Bool) (Sb : ∀ k, List ((M b).tm.Γ k))
      (k : (M b).tm.K) (v : List (G (Sum.inr ⟨b, k⟩))) :
      Function.update (mkAll i scr (onlySub b Sb)) (Sum.inr ⟨b, k⟩) v =
        mkAll i scr (onlySub b (Function.update Sb k v)) := by
    funext k'
    rcases k' with (_ | _) | ⟨b', kb'⟩
    · simp [Function.update, mkAll]
    · simp [Function.update, mkAll]
    · by_cases hb : b' = b
      · subst hb
        by_cases hk : kb' = k
        · subst hk
          simp [Function.update, mkAll, onlySub]
        · have hne : (Sum.inr ⟨b', kb'⟩ : K_N) ≠ Sum.inr ⟨b', k⟩ :=
            fun h => hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
          rw [Function.update_of_ne hne]
          simp [mkAll, onlySub, Function.update_of_ne hk]
      · have hne : (Sum.inr ⟨b', kb'⟩ : K_N) ≠ Sum.inr ⟨b, k⟩ :=
          fun h => hb (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
        rw [Function.update_of_ne hne]
        simp [mkAll, onlySub, Function.update_of_ne hb]
  have onlySub_emp (b : Bool) : onlySub b (fun _ => []) = empSub := by
    funext b' kb'
    by_cases hb : b' = b
    · subst hb
      simp [onlySub, empSub]
    · simp [onlySub, Function.update_of_ne hb]
  have stepAux_writeOut (u : List Bool) (S : ∀ k : K_N, List (G k)) :
      TM2.stepAux (writeOut u) (none, initSt) S =
        ⟨none, (none, initSt), Function.update S (Sum.inl false) (u.reverse ++ S (Sum.inl false))⟩ := by
    induction u generalizing S with
    | nil =>
      simp only [writeOut, List.foldr_nil, TM2.stepAux, List.reverse_nil, List.nil_append,
        Function.update_eq_self]
    | cons d u ih =>
      simp only [writeOut, List.foldr_cons, TM2.stepAux]
      rw [ih]
      simp only [Function.update_self, Function.update_idem, List.reverse_cons, List.append_assoc,
        List.singleton_append]
  have initList_N (s : List Bool) :
      initList N s = ⟨some (Sum.inl (Sum.inl ())), (none, initSt), mkAll s [] empSub⟩ := by
    simp only [initList, N]
    congr 1
    funext k
    rcases k with (_ | _) | ⟨b, kb⟩ <;> rfl
  have haltList_N (s : List Bool) :
      haltList N s = ⟨none, (none, initSt), mkAll s [] empSub⟩ := by
    simp only [haltList, N]
    congr 1
    funext k
    rcases k with (_ | _) | ⟨b, kb⟩ <;> rfl
  let liftCfg : ∀ (b : Bool), (M b).tm.Cfg → N.Cfg :=
    fun b c =>
      ⟨match c.l with
       | none => some (Sum.inl (Sum.inr (b, 2)))
       | some l => some (Sum.inr ⟨b, l⟩),
       (none, Function.update initSt b c.var),
       mkAll [] [] (onlySub b c.stk)⟩
  have stepAux_lift (b : Bool) (q : TM2.Stmt (M b).tm.Γ (M b).tm.Λ (M b).tm.σ)
      (v : (M b).tm.σ) (Sb : ∀ k, List ((M b).tm.Γ k)) :
      TM2.stepAux (liftStmt b q) (none, Function.update initSt b v) (mkAll [] [] (onlySub b Sb)) =
        liftCfg b (TM2.stepAux q v Sb) := by
    induction q generalizing v Sb with
    | push k f q ih =>
      change TM2.stepAux
        (TM2.Stmt.push (Sum.inr ⟨b, k⟩) (fun w => f (w.2 b)) (liftStmt b q))
        (none, Function.update initSt b v) (mkAll [] [] (onlySub b Sb)) = _
      simp only [TM2.stepAux, Function.update_self]
      rw [upd_sub]
      simp only [mkAll, onlySub, Function.update_self]
      exact ih _ _
    | peek k f q ih =>
      change TM2.stepAux
        (TM2.Stmt.peek (Sum.inr ⟨b, k⟩)
          (fun w o => (w.1, Function.update w.2 b (f (w.2 b) o))) (liftStmt b q))
        (none, Function.update initSt b v) (mkAll [] [] (onlySub b Sb)) = _
      simp only [TM2.stepAux, mkAll, onlySub, Function.update_self, Function.update_idem]
      exact ih _ _
    | pop k f q ih =>
      change TM2.stepAux
        (TM2.Stmt.pop (Sum.inr ⟨b, k⟩)
          (fun w o => (w.1, Function.update w.2 b (f (w.2 b) o))) (liftStmt b q))
        (none, Function.update initSt b v) (mkAll [] [] (onlySub b Sb)) = _
      simp only [TM2.stepAux, Function.update_idem]
      rw [upd_sub]
      simp only [mkAll, onlySub, Function.update_self]
      exact ih _ _
    | load afn q ih =>
      change TM2.stepAux
        (TM2.Stmt.load (fun w => (w.1, Function.update w.2 b (afn (w.2 b)))) (liftStmt b q))
        (none, Function.update initSt b v) (mkAll [] [] (onlySub b Sb)) = _
      simp only [TM2.stepAux, Function.update_self, Function.update_idem]
      exact ih _ _
    | branch f q₁ q₂ ih₁ ih₂ =>
      change TM2.stepAux
        (TM2.Stmt.branch (fun w => f (w.2 b)) (liftStmt b q₁) (liftStmt b q₂))
        (none, Function.update initSt b v) (mkAll [] [] (onlySub b Sb)) = _
      simp only [TM2.stepAux, Function.update_self, ih₁, ih₂]
      cases f v <;> rfl
    | goto f =>
      simp only [liftStmt, TM2.stepAux, liftCfg, Function.update_self]
    | halt =>
      rfl
  have iterate_lift_to_halt (b : Bool) (n : ℕ) (c₀ c₁ : (M b).tm.Cfg)
      (h : (flip bind (M b).tm.step)^[n] (some c₀) = some c₁) :
      (flip bind N.step)^[n] (some (liftCfg b c₀)) = some (liftCfg b c₁) := by
    induction n generalizing c₀ with
    | zero =>
      cases Option.some.inj h
      rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply] at h ⊢
      rcases c₀ with ⟨_ | l, v, Sb⟩
      · change (flip bind (M b).tm.step)^[n] none = some c₁ at h
        rw [iterate_flip_bind_none] at h
        cases h
      · have hstep_sub : (M b).tm.step ⟨some l, v, Sb⟩ =
            some (TM2.stepAux ((M b).tm.m l) v Sb) := rfl
        have hstep_N : N.step (liftCfg b ⟨some l, v, Sb⟩) =
            some (liftCfg b (TM2.stepAux ((M b).tm.m l) v Sb)) :=
          congrArg some (stepAux_lift b ((M b).tm.m l) v Sb)
        change (flip bind (M b).tm.step)^[n] ((M b).tm.step ⟨some l, v, Sb⟩) = some c₁ at h
        rw [hstep_sub] at h
        change (flip bind N.step)^[n] (N.step (liftCfg b ⟨some l, v, Sb⟩)) = some (liftCfg b c₁)
        rw [hstep_N]
        exact ih _ h
  let pCfg (b : Bool) (p : Fin 4) (o : Option Bool) (i scr : List Bool)
      (S : ∀ (b' : Bool) (k : (M b').tm.K), List ((M b').tm.Γ k)) : N.Cfg :=
    ⟨some (Sum.inl (Sum.inr (b, p))), (o, initSt), mkAll i scr S⟩
  have step_entry_nil :
      N.step (initList N []) = some (haltList N (bitEncode a)) := by
    rw [initList_N, haltList_N]
    show some (TM2.stepAux (prog (Sum.inl (Sum.inl ()))) (none, initSt) (mkAll [] [] empSub)) = _
    dsimp only [prog, TM2.stepAux, mkAll, List.head?_nil, List.tail_nil]
    rw [upd_false, Option.isSome_none, Bool.cond_false, stepAux_writeOut, upd_false]
    simp [mkAll]
    rfl
  have step_entry_cons (b : Bool) (s : List Bool) :
      N.step (initList N (true :: b :: false :: s)) =
        some (pCfg b 0 none s [] empSub) := by
    rw [initList_N]
    show some (TM2.stepAux (prog (Sum.inl (Sum.inl ()))) (none, initSt)
      (mkAll (true :: b :: false :: s) [] empSub)) = _
    dsimp only [prog]
    cases b <;>
      (simp [TM2.stepAux, mkAll, upd_false, pCfg]; rfl)
  have rev_in_run (b : Bool) (s scr : List Bool) (o : Option Bool) :
      ∃ n ≤ s.length + 1,
        (flip bind N.step)^[n] (some (pCfg b 0 o s scr empSub)) =
          some (pCfg b 1 none [] (s.reverse ++ scr) empSub) := by
    induction s generalizing scr o with
    | nil =>
      refine rIn_single ?_
      show some (TM2.stepAux (prog (Sum.inl (Sum.inr (b, 0)))) (o, initSt)
        (mkAll [] scr empSub)) = _
      dsimp only [prog]
      rw [if_pos rfl]
      simp [TM2.stepAux, mkAll, pCfg]
      rfl
    | cons d s ih =>
      have h1 : N.step (pCfg b 0 o (d :: s) scr empSub) =
          some (pCfg b 0 (some d) s (d :: scr) empSub) := by
        show some (TM2.stepAux (prog (Sum.inl (Sum.inr (b, 0)))) (o, initSt)
          (mkAll (d :: s) scr empSub)) = _
        dsimp only [prog]
        rw [if_pos rfl]
        simp [TM2.stepAux, mkAll, upd_false, upd_true, pCfg]
        rfl
      have hcomb := rIn_trans (rIn_single h1) (ih (d :: scr) (some d))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using hcomb
  have load_sub_run (b : Bool) (scr : List Bool) (o : Option Bool)
      (acc : List ((M b).tm.Γ (M b).tm.k₀)) :
      ∃ n ≤ scr.length + 1,
        (flip bind N.step)^[n]
          (some (pCfg b 1 o [] scr (onlySub b (Function.update (fun _ => []) (M b).tm.k₀ acc)))) =
          some (liftCfg b ⟨some (M b).tm.main, (M b).tm.initialState,
            Function.update (fun _ => []) (M b).tm.k₀
              ((scr.map (M b).inputAlphabet.symm).reverse ++ acc)⟩) := by
    induction scr generalizing o acc with
    | nil =>
      refine rIn_single ?_
      show some (TM2.stepAux (prog (Sum.inl (Sum.inr (b, 1)))) (o, initSt)
        (mkAll [] [] (onlySub b (Function.update (fun _ => []) (M b).tm.k₀ acc)))) = _
      dsimp only [prog]
      have h10 : (1 : Fin 4) ≠ 0 := by decide
      rw [if_neg h10, if_pos rfl]
      have hinit_upd : Function.update initSt b (M b).tm.initialState = initSt :=
        Function.update_eq_self b initSt
      simp [TM2.stepAux, mkAll, liftCfg, hinit_upd]
      rfl
    | cons d scr ih =>
      have h1 : N.step
          (pCfg b 1 o [] (d :: scr) (onlySub b (Function.update (fun _ => []) (M b).tm.k₀ acc))) =
          some (pCfg b 1 (some d) [] scr
            (onlySub b (Function.update (fun _ => []) (M b).tm.k₀
              ((M b).inputAlphabet.symm d :: acc)))) := by
        show some (TM2.stepAux (prog (Sum.inl (Sum.inr (b, 1)))) (o, initSt)
          (mkAll [] (d :: scr) (onlySub b (Function.update (fun _ => []) (M b).tm.k₀ acc)))) = _
        dsimp only [prog]
        have h10 : (1 : Fin 4) ≠ 0 := by decide
        rw [if_neg h10, if_pos rfl]
        simp [TM2.stepAux, mkAll, upd_true, upd_sub, onlySub, pCfg]
        rfl
      have hcomb := rIn_trans (rIn_single h1) (ih (some d) ((M b).inputAlphabet.symm d :: acc))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using hcomb
  have unload_sub_run (b : Bool) (w : List ((M b).tm.Γ (M b).tm.k₁))
      (scr : List Bool) (o : Option Bool) :
      ∃ n ≤ w.length + 1,
        (flip bind N.step)^[n]
          (some (pCfg b 2 o [] scr (onlySub b (Function.update (fun _ => []) (M b).tm.k₁ w)))) =
          some (pCfg b 3 none [] ((w.map (M b).outputAlphabet).reverse ++ scr) empSub) := by
    induction w generalizing scr o with
    | nil =>
      refine rIn_single ?_
      have hemp_k₁ : Function.update (fun k : (M b).tm.K => ([] : List ((M b).tm.Γ k)))
          (M b).tm.k₁ [] = (fun _ => []) := by
        funext k
        by_cases hk : k = (M b).tm.k₁ <;> simp [hk]
      rw [hemp_k₁, onlySub_emp]
      show some (TM2.stepAux (prog (Sum.inl (Sum.inr (b, 2)))) (o, initSt)
        (mkAll [] scr empSub)) = _
      dsimp only [prog]
      have h20 : (2 : Fin 4) ≠ 0 := by decide
      have h21 : (2 : Fin 4) ≠ 1 := by decide
      rw [if_neg h20, if_neg h21, if_pos rfl]
      simp [TM2.stepAux, mkAll, empSub, pCfg]
      rfl
    | cons y w ih =>
      have h1 : N.step
          (pCfg b 2 o [] scr (onlySub b (Function.update (fun _ => []) (M b).tm.k₁ (y :: w)))) =
          some (pCfg b 2 (some ((M b).outputAlphabet y)) [] ((M b).outputAlphabet y :: scr)
            (onlySub b (Function.update (fun _ => []) (M b).tm.k₁ w))) := by
        show some (TM2.stepAux (prog (Sum.inl (Sum.inr (b, 2)))) (o, initSt)
          (mkAll [] scr (onlySub b (Function.update (fun _ => []) (M b).tm.k₁ (y :: w))))) = _
        dsimp only [prog]
        have h20 : (2 : Fin 4) ≠ 0 := by decide
        have h21 : (2 : Fin 4) ≠ 1 := by decide
        rw [if_neg h20, if_neg h21, if_pos rfl]
        simp [TM2.stepAux, mkAll, onlySub, upd_sub, upd_true, pCfg]
        rfl
      have hcomb := rIn_trans (rIn_single h1) (ih ((M b).outputAlphabet y :: scr)
        (some ((M b).outputAlphabet y)))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using hcomb
  have rev_out_run (b : Bool) (scr out_acc : List Bool) (o : Option Bool) :
      ∃ n ≤ scr.length + 1,
        (flip bind N.step)^[n] (some (pCfg b 3 o out_acc scr empSub)) =
          some ⟨none, (none, initSt), mkAll (scr.reverse ++ out_acc) [] empSub⟩ := by
    induction scr generalizing out_acc o with
    | nil =>
      refine rIn_single ?_
      show some (TM2.stepAux (prog (Sum.inl (Sum.inr (b, 3)))) (o, initSt)
        (mkAll out_acc [] empSub)) = _
      dsimp only [prog]
      have h30 : (3 : Fin 4) ≠ 0 := by decide
      have h31 : (3 : Fin 4) ≠ 1 := by decide
      have h32 : (3 : Fin 4) ≠ 2 := by decide
      rw [if_neg h30, if_neg h31, if_neg h32]
      simp [TM2.stepAux, mkAll]
      rfl
    | cons d scr ih =>
      have h1 : N.step (pCfg b 3 o out_acc (d :: scr) empSub) =
          some (pCfg b 3 (some d) (d :: out_acc) scr empSub) := by
        show some (TM2.stepAux (prog (Sum.inl (Sum.inr (b, 3)))) (o, initSt)
          (mkAll out_acc (d :: scr) empSub)) = _
        dsimp only [prog]
        have h30 : (3 : Fin 4) ≠ 0 := by decide
        have h31 : (3 : Fin 4) ≠ 1 := by decide
        have h32 : (3 : Fin 4) ≠ 2 := by decide
        rw [if_neg h30, if_neg h31, if_neg h32]
        simp [TM2.stepAux, mkAll, upd_true, upd_false, pCfg]
        rfl
      have hcomb := rIn_trans (rIn_single h1) (ih (d :: out_acc) (some d))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using hcomb
  let P_time : Polynomial ℕ :=
    5 + 2 * Polynomial.X + M₀.time + M₁.time + 6 * (q₀ + q₁)
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := P_time
            outputsFun := fun z => ?_ }⟩
  let gfn : List Bool → List Bool := fun w =>
    match w with
    | [] => a
    | false :: u => E u
    | true :: u => F₀ u
  have hin : List.map (Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun
      ((BitstringEncoding.toEncoding (α := List Bool)).encode z) = bitEncode z :=
    List.map_id (bitEncode z)
  have hout : List.map (Equiv.refl Bool : N.Γ N.k₁ ≃ Bool).invFun
      ((BitstringEncoding.toEncoding (α := List Bool)).encode (gfn z)) = bitEncode (gfn z) :=
    List.map_id (bitEncode (gfn z))
  have hex_run : ∃ n ≤ P_time.eval (bitEncode z).length,
      (flip bind N.step)^[n] (some (initList N (bitEncode z))) =
        some (haltList N (bitEncode (gfn z))) := by
    cases z with
    | nil =>
      refine rIn_mono (rIn_single step_entry_nil) ?_
      dsimp only [P_time]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      omega
    | cons b u =>
      let s_in : List Bool := bitEncode u
      let s_out : List ((M b).tm.Γ (M b).tm.k₁) :=
        List.map (M b).outputAlphabet.invFun (bitEncode (fn b u))
      have henc_cons : bitEncode (b :: u) = true :: b :: false :: s_in := rfl
      have hgfn_eq : gfn (b :: u) = fn b u := by
        cases b <;> rfl
      rw [henc_cons, hgfn_eq]
      have h0 := rIn_single (step_entry_cons b s_in)
      have h1 := rev_in_run b s_in [] none
      rw [List.append_nil] at h1
      have hemp_k₀ : Function.update (fun k : (M b).tm.K => ([] : List ((M b).tm.Γ k)))
          (M b).tm.k₀ [] = (fun _ => []) := by
        funext k
        by_cases hk : k = (M b).tm.k₀ <;> simp [hk]
      have h2 := load_sub_run b s_in.reverse none []
      have hrev_map : (s_in.reverse.map (M b).inputAlphabet.symm).reverse ++ [] =
          List.map (M b).inputAlphabet.invFun s_in := by
        simp [List.map_reverse]
      have hinit_sub :
          (⟨some (M b).tm.main, (M b).tm.initialState,
            Function.update (fun _ => []) (M b).tm.k₀
              (List.map (M b).inputAlphabet.invFun s_in)⟩ : (M b).tm.Cfg) =
          initList (M b).tm (List.map (M b).inputAlphabet.invFun s_in) := by
        simp only [initList]
        congr 1
        funext k
        by_cases hk : k = (M b).tm.k₀
        · subst hk
          simp
        · simp [hk]
      rw [hemp_k₀, onlySub_emp b, hrev_map, hinit_sub] at h2
      obtain ⟨⟨n_sub, hn_sub⟩, hle_sub⟩ := (M b).outputsFun u
      have hhhalt_sub :
          liftCfg b (haltList (M b).tm s_out) =
            pCfg b 2 none [] []
              (onlySub b (Function.update (fun _ => []) (M b).tm.k₁ s_out)) := by
        have hinit_upd : Function.update initSt b (M b).tm.initialState = initSt :=
          Function.update_eq_self b initSt
        simp only [liftCfg, haltList, hinit_upd, pCfg]
        congr 3
        funext k
        by_cases hk : k = (M b).tm.k₁
        · subst hk
          simp
        · simp [hk]
      have h3 : ∃ n ≤ (M b).time.eval s_in.length,
          (flip bind N.step)^[n]
            (some (liftCfg b (initList (M b).tm (List.map (M b).inputAlphabet.invFun s_in)))) =
            some (pCfg b 2 none [] []
              (onlySub b (Function.update (fun _ => []) (M b).tm.k₁ s_out))) := by
        refine ⟨n_sub, hle_sub, ?_⟩
        rw [← hhhalt_sub]
        exact iterate_lift_to_halt b n_sub _ _ hn_sub
      have h4 := unload_sub_run b s_out [] none
      have hout_map : (s_out.map (M b).outputAlphabet).reverse ++ [] =
          (bitEncode (fn b u)).reverse := by
        have hcomp : s_out.map (M b).outputAlphabet = bitEncode (fn b u) := by
          dsimp only [s_out]
          rw [List.map_map]
          have hid : ((M b).outputAlphabet ∘ (M b).outputAlphabet.invFun) = id := by
            funext y
            exact (M b).outputAlphabet.apply_symm_apply y
          rw [hid, List.map_id]
        rw [hcomp, List.append_nil]
      rw [hout_map] at h4
      have h5 := rev_out_run b (bitEncode (fn b u)).reverse [] none
      rw [List.reverse_reverse, List.append_nil, ← haltList_N (bitEncode (fn b u))] at h5
      have hchain := rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3) h4) h5
      refine rIn_mono hchain ?_
      let L_tot : ℕ := (true :: b :: false :: s_in).length
      have hs_le_L : s_in.length ≤ L_tot := by
        dsimp only [L_tot]
        simp only [List.length_cons]
        omega
      have hu_le_L : u.length ≤ L_tot := by
        have h3u := OMA.R_ComplexityTheory_NP_ne_coNP_R1.word_encoding_length u
        have hs_eq : s_in.length = 3 * u.length := h3u
        omega
      have hlen_rev_in : s_in.reverse.length = s_in.length := List.length_reverse
      have hlen_sout : s_out.length = 3 * (fn b u).length := by
        dsimp only [s_out]
        rw [List.length_map, OMA.R_ComplexityTheory_NP_ne_coNP_R1.word_encoding_length]
      have hlen_rev_out : (bitEncode (fn b u)).reverse.length = 3 * (fn b u).length := by
        rw [List.length_reverse, OMA.R_ComplexityTheory_NP_ne_coNP_R1.word_encoding_length]
      have hsub_bound : (M b).time.eval s_in.length ≤
          M₀.time.eval L_tot + M₁.time.eval L_tot := by
        cases b
        · have hm := eval_mono M₀.time hs_le_L
          change M₀.time.eval s_in.length ≤ _
          omega
        · have hm := eval_mono M₁.time hs_le_L
          change M₁.time.eval s_in.length ≤ _
          omega
      have hout_bound : (fn b u).length ≤ q₀.eval L_tot + q₁.eval L_tot := by
        cases b
        · have hm := (hq₀ u).trans (eval_mono q₀ hu_le_L)
          change (E u).length ≤ _
          omega
        · have hm := (hq₁ u).trans (eval_mono q₁ hu_le_L)
          change (F₀ u).length ≤ _
          omega
      change _ ≤ P_time.eval L_tot
      dsimp only [P_time]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      omega
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := hex_run
    refine ⟨⟨⟨n, ?_⟩, hle⟩⟩
    rwa [hin, hout])

private lemma krajicek_pudlak_simulation {L : DecisionProblem} {a : List Bool}
    (ha : L a = true)
    {F₀ : List Bool → List Bool} (hF₀_poly : IsPolyTime F₀)
    (hF₀_sys : ∀ x, L x = true ↔ ∃ v, F₀ v = x)
    {F : List Bool → List Bool}
    (hsim : ∀ G : List Bool → List Bool,
      (IsPolyTime G ∧ ∀ x, L x = true ↔ ∃ v, G v = x) →
      ∃ s : Polynomial ℕ, ∀ w, ∃ v, F v = G w ∧ v.length ≤ s.eval w.length)
    {E : List Bool → List Bool} (hE_poly : IsPolyTime E) (hE_sound : ∀ u, L (E u) = true) :
    ∃ q : Polynomial ℕ, ∀ u, ∃ v, F v = E u ∧ v.length ≤ q.eval u.length := by
  let G : List Bool → List Bool := fun z =>
    match z with
    | [] => a
    | false :: u => E u
    | true :: u => F₀ u
  have hG_poly : IsPolyTime G := isPolyTime_splice_head a E F₀ hE_poly hF₀_poly
  have hG_sys : ∀ x, L x = true ↔ ∃ v, G v = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨v₀, hv₀⟩ := (hF₀_sys x).mp hx
      exact ⟨true :: v₀, hv₀⟩
    · rintro ⟨v, rfl⟩
      cases v with
      | nil => exact ha
      | cons b u =>
        cases b
        · exact hE_sound u
        · exact (hF₀_sys (F₀ u)).mpr ⟨u, rfl⟩
  obtain ⟨s, hs⟩ := hsim G ⟨hG_poly, hG_sys⟩
  refine ⟨s.comp (Polynomial.X + 1), fun u => ?_⟩
  obtain ⟨v, hv_eq, hv_len⟩ := hs (false :: u)
  refine ⟨v, hv_eq, hv_len.trans ?_⟩
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    List.length_cons]
  exact le_rfl

/-- Every inhabited `coNP` language admits at least one baseline polynomial-time proof system. -/
def H1 : Prop :=
  ∀ (L : DecisionProblem) (a : List Bool),
    L ∈ coNP → L a = true →
    ∃ F₀ : List Bool → List Bool, IsPolyTime F₀ ∧ ∀ x, L x = true ↔ ∃ v, F₀ v = x

/-- Krajíček–Pudlák hard polynomial-time generator conjecture for some inhabited `coNP` language. -/
def H2 : Prop :=
  ∃ L : DecisionProblem, L ∈ coNP ∧ (∃ a, L a = true) ∧
    ∀ F : List Bool → List Bool,
      IsPolyTime F → (∀ x, L x = true ↔ ∃ v, F v = x) →
      ∃ E : List Bool → List Bool, IsPolyTime E ∧ (∀ u, L (E u) = true) ∧
        ∀ q : Polynomial ℕ, ∃ u, ∀ v, F v = E u → q.eval u.length < v.length

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R1.H2 := by
  intro h1 ⟨L, hL_co, ⟨a, ha⟩, hhard⟩
  obtain ⟨F₀, hF₀_poly, hF₀_sys⟩ := h1 L a hL_co ha
  refine ⟨L, hL_co, ⟨a, ha⟩, ?_⟩
  dsimp only
  rintro ⟨F, ⟨hF_poly, hF_sys⟩, hsim⟩
  obtain ⟨E, hE_poly, hE_sound, hE_superpoly⟩ := hhard F hF_poly hF_sys
  obtain ⟨q, hq⟩ := krajicek_pudlak_simulation ha hF₀_poly hF₀_sys hsim hE_poly hE_sound
  obtain ⟨u, hu_hard⟩ := hE_superpoly q
  obtain ⟨v, hv_eq, hv_le⟩ := hq u
  have hlt : q.eval u.length < v.length := hu_hard v hv_eq
  omega

end OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1
