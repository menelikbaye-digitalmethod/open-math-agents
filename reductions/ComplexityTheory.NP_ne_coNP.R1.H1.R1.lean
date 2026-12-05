import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1
import Mathlib

/-!
Cook–Reckhow Verifier Proof System Step (`OMA.R_ComplexityTheory_NP_ne_coNP_R1.H1`):
explicit constant-output `FinTM2` theorem and modular separation of polynomial witness-length
filtering from delimited output selection.

-- Credit: @davegoldblatt, @stochastic-parrot-ftw

Proves `isPolyTime_const` (`∀ a : List Bool, IsPolyTime (fun _ : List Bool => a)`) via an explicit
`1`-stack `FinTM2` running in `s.length + 2` steps, resolving `OMA.R_ComplexityTheory_NP_ne_coNP_R1.H1`
unconditionally whenever no witness pair `(x, w)` with `w.length ≤ p.eval x.length` and `R (x, w) = true`
produces a word `x ≠ a` (including all unsatisfiable verifiers and all `{a}`-valued verifiers), and
decomposes the remaining general case into two orthogonal polynomial-time closure principles:
1. `H1`: polynomial witness-length filter closure on `List Bool × List Bool → Bool` (no `undelimit`
   or fallback word `a`), and
2. `H2`: polynomial-free delimited conditional witness selection on `List Bool → List Bool` (no
   `Polynomial ℕ` or `p.eval`).
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1_H1_R1

open ComplexityTheory BitstringEncoding Turing

private lemma isPolyTime_const (a : List Bool) : IsPolyTime (fun _ : List Bool => a) := by
  let writeRev : List Bool → TM2.Stmt (fun _ : Unit => Bool) (Fin 2) (Option Bool) :=
    fun u => u.foldr (fun b st => TM2.Stmt.push () (fun _ => b) st) TM2.Stmt.halt
  have stepAux_writeRev : ∀ (u : List Bool) (S : Unit → List Bool),
      TM2.stepAux (writeRev u) none S = ⟨none, none, fun _ => u.reverse ++ S ()⟩ := by
    intro u S
    induction u generalizing S with
    | nil =>
      simp only [writeRev, List.foldr_nil, TM2.stepAux, List.reverse_nil, List.nil_append]
    | cons b u ih =>
      simp only [writeRev, List.foldr_cons, TM2.stepAux]
      rw [ih]
      simp only [Function.update_self, List.reverse_cons, List.append_assoc, List.singleton_append]
  let prog : Fin 2 → TM2.Stmt (fun _ : Unit => Bool) (Fin 2) (Option Bool) :=
    fun q =>
      if q = 0 then
        TM2.Stmt.pop () (fun _ o => o)
          (TM2.Stmt.branch Option.isSome
            (TM2.Stmt.goto fun _ => 0)
            (TM2.Stmt.goto fun _ => 1))
      else
        writeRev (bitEncode a).reverse
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let cfg : Fin 2 → Option Bool → List Bool → tm.Cfg :=
    fun q v s => ⟨some q, v, fun _ => s⟩
  have step_pop_cons : ∀ (v : Option Bool) (b : Bool) (s : List Bool),
      tm.step (cfg 0 v (b :: s)) = some (cfg 0 (some b) s) := by
    intro v b s
    show some (TM2.stepAux (prog 0) v (fun _ => b :: s)) = some (cfg 0 (some b) s)
    dsimp only [prog]
    rw [if_pos rfl]
    dsimp only [TM2.stepAux, List.head?_cons, List.tail_cons]
    have hupd : Function.update (fun _ : Unit => b :: s) () s = fun _ => s := by
      funext ⟨⟩
      rfl
    rw [hupd]
    rfl
  have step_pop_nil : ∀ v : Option Bool,
      tm.step (cfg 0 v []) = some (cfg 1 none []) := by
    intro v
    show some (TM2.stepAux (prog 0) v (fun _ => [])) = some (cfg 1 none [])
    dsimp only [prog]
    rw [if_pos rfl]
    dsimp only [TM2.stepAux, List.head?_nil, List.tail_nil]
    have hupd : Function.update (fun _ : Unit => ([] : List Bool)) () [] = fun _ => [] := by
      funext ⟨⟩
      rfl
    rw [hupd]
    rfl
  have step_write : tm.step (cfg 1 none []) = some (haltList tm (bitEncode a)) := by
    show some (TM2.stepAux (prog 1) none (fun _ => [])) = some (haltList tm (bitEncode a))
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    dsimp only [prog]
    rw [if_neg h10, stepAux_writeRev]
    simp only [List.reverse_reverse, List.append_nil, haltList, tm]
    congr 2
  have init_eq : ∀ s : List Bool, initList tm s = cfg 0 none s := by
    intro s
    simp only [initList, cfg, tm]
    congr 1
  have drain_run : ∀ (s : List Bool) (v : Option Bool),
      (flip bind tm.step)^[s.length + 1] (some (cfg 0 v s)) = some (cfg 1 none []) := by
    intro s
    induction s with
    | nil =>
      intro v
      exact step_pop_nil v
    | cons b s ih =>
      intro v
      rw [List.length_cons, Function.iterate_succ_apply]
      change (flip bind tm.step)^[s.length + 1] (tm.step (cfg 0 v (b :: s))) = some (cfg 1 none [])
      rw [step_pop_cons v b s]
      exact ih (some b)
  refine ⟨{ tm := tm
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 2
            outputsFun := fun x => ?_ }⟩
  let s : List Bool := (BitstringEncoding.toEncoding (α := List Bool)).encode x
  have hin : List.map (Equiv.refl Bool : tm.Γ tm.k₀ ≃ Bool).invFun s = s := List.map_id s
  have hout : List.map (Equiv.refl Bool : tm.Γ tm.k₁ ≃ Bool).invFun
      ((BitstringEncoding.toEncoding (α := List Bool)).encode a) = bitEncode a :=
    List.map_id (bitEncode a)
  have hrun : (flip bind tm.step)^[s.length + 2]
      (some (initList tm (List.map (Equiv.refl Bool : tm.Γ tm.k₀ ≃ Bool).invFun s))) =
      some (haltList tm (List.map (Equiv.refl Bool : tm.Γ tm.k₁ ≃ Bool).invFun
        ((BitstringEncoding.toEncoding (α := List Bool)).encode a))) := by
    rw [hin, hout, init_eq s]
    have hsucc : s.length + 2 = (s.length + 1) + 1 := rfl
    rw [hsucc, Function.iterate_succ_apply', drain_run s none]
    exact step_write
  have htime : s.length + 2 ≤ (Polynomial.X + 2 : Polynomial ℕ).eval s.length := by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    exact le_rfl
  exact ⟨⟨s.length + 2, hrun⟩, htime⟩

/-- Polynomial witness-length filter closure for polynomial-time binary relations. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R →
    IsPolyTime (fun xw : List Bool × List Bool =>
      decide (xw.2.length ≤ p.eval xw.1.length) && R xw)

/-- Delimited conditional witness selector for polynomial-time predicates admitting a non-fallback accepted claim. -/
def H2 : Prop :=
  ∀ (Q : List Bool × List Bool → Bool) (a : List Bool),
    IsPolyTime Q →
    (∃ x w : List Bool, Q (x, w) = true ∧ x ≠ a) →
    IsPolyTime (fun z : List Bool =>
      match undelimit z with
      | none => a
      | some (x, w) => if Q (x, w) = true then x else a)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R1.H1 := by
  intro h1 h2 p R a hR
  by_cases hex : ∃ x w : List Bool, (w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧ x ≠ a
  · let Q : List Bool × List Bool → Bool :=
      fun xw => decide (xw.2.length ≤ p.eval xw.1.length) && R xw
    have hQ : IsPolyTime Q := h1 p R hR
    obtain ⟨x₀, w₀, ⟨hw₀, hR₀⟩, hne₀⟩ := hex
    have hexQ : ∃ x w : List Bool, Q (x, w) = true ∧ x ≠ a :=
      ⟨x₀, w₀, by simp [Q, hw₀, hR₀], hne₀⟩
    have hsel : IsPolyTime (fun z : List Bool =>
        match undelimit z with
        | none => a
        | some (x, w) => if Q (x, w) = true then x else a) :=
      h2 Q a hQ hexQ
    convert hsel using 1
    funext z
    cases undelimit z with
    | none => rfl
    | some pair =>
      rcases pair with ⟨x, w⟩
      simp [Q]
  · convert isPolyTime_const a using 1
    funext z
    cases undelimit z with
    | none => rfl
    | some pair =>
      rcases pair with ⟨x, w⟩
      dsimp only
      split
      · rename_i hcond
        by_contra hne
        exact hex ⟨x, w, hcond, hne⟩
      · rfl

end OMA.R_ComplexityTheory_NP_ne_coNP_R1_H1_R1
