import OMAReductions.R_mo_104415_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Proof of mo-104415.R1.H1: Subcubic signed sparse triangle counting on a Word RAM

We formalize a deterministic Word-RAM algorithm for counting signed triangles in a
sparse oriented graph with `m` edges and vertex labels in `0 .. 4m + 1`, running in
`O(m * Delta + (m / Delta)^(log2 7))` steps with `Delta = 2^floor(12 * ceil(log2 m) / 25)`.

Architecture:
1. Structured imperative language `Stmt` compiled to `List Instr` with big-step
   semantics `Eval`, partial-loop relation `WhileSteps`, soundness theorem, and
   syntactic register-preservation frame lemma.
2. Pure combinatorial decomposition of the signed triangle sum into light-light (LL),
   light-heavy (LH), and heavy-heavy-heavy (HHH) triangles without sorting or binary search.
3. Exact Strassen block-multiplication identity over `ZMod M`.
4. Explicit Word-RAM program and verification for all phases:
   - Phase 0: Constants, layout bases, degree threshold `Delta = 2^k`.
   - Phase 1: Linear-time undirected CSR construction (`deg`, `off`, `adj`).
   - Phase 2: Heavy vertex indexing, power-of-2 padding `P = 2^s`, matrices `L` and `R`.
   - Phase 3: Light-touching triangles via Chiba-Nishizeki marker array + `O(1)` heavy lookup.
   - Phase 4: Iterative explicit-stack Strassen computing `C = L * R` mod `M` in `O(7^s)` steps.
   - Phase 5: Heavy-heavy-heavy triangle sum from `C` in `O(m)` steps.
   - Phase 6: Modular sign check converting `T mod M` to `T.toNat` in register 0.
5. Pure natural-number exponent ledger establishing `t^100 <= K * (n + 2)^299`.
-/

namespace OMA.P_mo_104415_R1_H1

open OMA.S_mo_104415

/-! ## Section 1: Structured Imperative Language and Verified Compiler -/

inductive Stmt where
  | nop
  | instr (i : Instr)
  | seq (a b : Stmt)
  | ifLT (l r : ℕ) (thn els : Stmt)
  | whileLT (l r : ℕ) (body : Stmt)

def Stmt.len : Stmt → ℕ
  | .nop => 0
  | .instr _ => 1
  | .seq a b => a.len + b.len
  | .ifLT _ _ thn els => 2 + els.len + thn.len
  | .whileLT _ _ body => 3 + body.len

def compile (base : ℕ) : Stmt → List Instr
  | .nop => []
  | .instr i => [i]
  | .seq a b =>
      let ca := compile base a
      ca ++ compile (base + a.len) b
  | .ifLT l r thn els =>
      let elsBase := base + 1
      let ce := compile elsBase els
      let thnBase := base + 2 + els.len
      let ct := compile thnBase thn
      let endLabel := thnBase + thn.len
      [.jumpLT l r thnBase] ++ ce ++ [.jump endLabel] ++ ct
  | .whileLT l r body =>
      let bodyBase := base + 2
      let cb := compile bodyBase body
      let endLabel := base + 3 + body.len
      [.jumpLT l r bodyBase, .jump endLabel] ++ cb ++ [.jump base]

lemma compile_length (base : ℕ) (s : Stmt) : (compile base s).length = s.len := by
  induction s generalizing base with
  | nop => rfl
  | instr _ => rfl
  | seq a b iha ihb =>
      simp [compile, Stmt.len, iha, ihb]
  | ifLT l r thn els iht ihe =>
      simp only [compile, Stmt.len, List.length_append, List.length_cons, List.length_nil, iht, ihe]
      omega
  | whileLT l r body ihb =>
      simp only [compile, Stmt.len, List.length_append, List.length_cons, List.length_nil, ihb]
      omega

def CodeAt (prog : List Instr) (base : ℕ) (code : List Instr) : Prop :=
  ∀ i (hi : i < code.length), prog[base + i]? = some code[i]

lemma codeAt_self (code suffix : List Instr) : CodeAt (code ++ suffix) 0 code := by
  intro i hi
  simp only [Nat.zero_add]
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

lemma codeAt_append_left {prog : List Instr} {base : ℕ} {c1 c2 : List Instr}
    (h : CodeAt prog base (c1 ++ c2)) : CodeAt prog base c1 := by
  intro i hi
  have hi' : i < (c1 ++ c2).length := by simp only [List.length_append]; omega
  have h1 := h i hi'
  rw [List.getElem_append_left hi] at h1
  exact h1

lemma codeAt_append_right {prog : List Instr} {base : ℕ} {c1 c2 : List Instr}
    (h : CodeAt prog base (c1 ++ c2)) : CodeAt prog (base + c1.length) c2 := by
  intro i hi
  have hi' : c1.length + i < (c1 ++ c2).length := by simp only [List.length_append]; omega
  have h1 := h (c1.length + i) hi'
  have hle : c1.length ≤ c1.length + i := Nat.le_add_right _ _
  rw [List.getElem_append_right hle] at h1
  simp only [Nat.add_sub_cancel_left] at h1
  rw [← Nat.add_assoc] at h1
  exact h1

lemma codeAt_singleton {prog : List Instr} {base : ℕ} {x : Instr}
    (h : CodeAt prog base [x]) : prog[base]? = some x := by
  have h0 := h 0 (by simp)
  simpa using h0

structure State where
  reg : ℕ → ℕ
  mem : ℕ → ℕ

inductive Eval (M : ℕ) : Stmt → State → State → ℕ → Prop where
  | nop (st : State) : Eval M .nop st st 0
  | const (dst val : ℕ) (st : State) :
      Eval M (.instr (.const dst val)) st
        { st with reg := Function.update st.reg dst (val % M) } 1
  | binop (op : WordOp) (dst l r : ℕ) (st : State) :
      Eval M (.instr (.calc op dst l r)) st
        { st with reg := Function.update st.reg dst (wordOp M op (st.reg l) (st.reg r)) } 1
  | load (dst addr : ℕ) (st : State) :
      Eval M (.instr (.load dst addr)) st
        { st with reg := Function.update st.reg dst (st.mem (st.reg addr)) } 1
  | store (addr src : ℕ) (st : State) :
      Eval M (.instr (.store addr src)) st
        { st with mem := Function.update st.mem (st.reg addr) (st.reg src) } 1
  | seq {a b : Stmt} {st1 st2 st3 : State} {t1 t2 : ℕ} :
      Eval M a st1 st2 t1 → Eval M b st2 st3 t2 → Eval M (.seq a b) st1 st3 (t1 + t2)
  | ifLT_true {l r : ℕ} {thn els : Stmt} {st st' : State} {t : ℕ} :
      st.reg l < st.reg r → Eval M thn st st' t → Eval M (.ifLT l r thn els) st st' (1 + t)
  | ifLT_false {l r : ℕ} {thn els : Stmt} {st st' : State} {t : ℕ} :
      ¬ (st.reg l < st.reg r) → Eval M els st st' t →
      Eval M (.ifLT l r thn els) st st' (1 + t + 1)
  | whileLT_false {l r : ℕ} {body : Stmt} {st : State} :
      ¬ (st.reg l < st.reg r) → Eval M (.whileLT l r body) st st 2
  | whileLT_true {l r : ℕ} {body : Stmt} {st1 st2 st3 : State} {t1 t2 : ℕ} :
      st1.reg l < st1.reg r → Eval M body st1 st2 t1 →
      Eval M (.whileLT l r body) st2 st3 t2 →
      Eval M (.whileLT l r body) st1 st3 (1 + t1 + 1 + t2)

theorem eval_sound {M : ℕ} {s : Stmt} {st st' : State} {t : ℕ}
    (h : Eval M s st st' t) :
    ∀ prog base, CodeAt prog base (compile base s) →
      (step prog M)^[t] ⟨base, st.reg, st.mem, false⟩ =
        ⟨base + s.len, st'.reg, st'.mem, false⟩ := by
  induction h with
  | nop st =>
      intro prog base _
      simp [Stmt.len]
  | const dst val st =>
      intro prog base hc
      have hi := codeAt_singleton hc
      simp [step, writeReg, Stmt.len, hi]
  | binop op dst l r st =>
      intro prog base hc
      have hi := codeAt_singleton hc
      simp [step, writeReg, Stmt.len, hi]
  | load dst addr st =>
      intro prog base hc
      have hi := codeAt_singleton hc
      simp [step, writeReg, Stmt.len, hi]
  | store addr src st =>
      intro prog base hc
      have hi := codeAt_singleton hc
      simp [step, Stmt.len, hi]
  | @seq a b st1 st2 st3 t1 t2 ha hb iha ihb =>
      intro prog base hc
      have hca : CodeAt prog base (compile base a) := codeAt_append_left hc
      have hcb : CodeAt prog (base + a.len) (compile (base + a.len) b) := by
        have h1 := codeAt_append_right hc
        rwa [compile_length] at h1
      rw [Nat.add_comm t1 t2, Function.iterate_add_apply, iha prog base hca, ihb prog _ hcb]
      simp [Stmt.len, Nat.add_assoc]
  | @ifLT_true l r thn els st st' t hlt ht iht =>
      intro prog base hc
      have hc' : CodeAt prog base
          (([.jumpLT l r (base + 2 + els.len)] ++ compile (base + 1) els) ++
           ([.jump (base + 2 + els.len + thn.len)] ++ compile (base + 2 + els.len) thn)) := by
        simpa [compile, List.append_assoc] using hc
      have h0 : prog[base]? = some (.jumpLT l r (base + 2 + els.len)) :=
        codeAt_singleton (codeAt_append_left (codeAt_append_left hc'))
      have hct : CodeAt prog (base + 2 + els.len) (compile (base + 2 + els.len) thn) := by
        have h1 := codeAt_append_right hc'
        have h2 := codeAt_append_right h1
        simp only [List.length_append, List.length_cons, List.length_nil, compile_length] at h2
        have heq : base + (1 + els.len) + 1 = base + 2 + els.len := by omega
        rwa [heq] at h2
      rw [Nat.add_comm 1 t, Function.iterate_add_apply, Function.iterate_one]
      have hstep : step prog M ⟨base, st.reg, st.mem, false⟩ =
          ⟨base + 2 + els.len, st.reg, st.mem, false⟩ := by
        simp [step, h0, hlt]
      rw [hstep, iht prog _ hct]
      simp [Stmt.len, Nat.add_assoc]
  | @ifLT_false l r thn els st st' t hlt he ihe =>
      intro prog base hc
      have hc' : CodeAt prog base
          (([.jumpLT l r (base + 2 + els.len)] ++ compile (base + 1) els) ++
           ([.jump (base + 2 + els.len + thn.len)] ++ compile (base + 2 + els.len) thn)) := by
        simpa [compile, List.append_assoc] using hc
      have h0 : prog[base]? = some (.jumpLT l r (base + 2 + els.len)) :=
        codeAt_singleton (codeAt_append_left (codeAt_append_left hc'))
      have hce : CodeAt prog (base + 1) (compile (base + 1) els) := by
        have h1 := codeAt_append_right (codeAt_append_left hc')
        simpa using h1
      have hj : prog[base + 1 + els.len]? = some (.jump (base + 2 + els.len + thn.len)) := by
        have h1 := codeAt_append_left (codeAt_append_right hc')
        have h2 := codeAt_singleton h1
        simp only [List.length_append, List.length_cons, List.length_nil, compile_length] at h2
        have heq : base + (1 + els.len) = base + 1 + els.len := by omega
        rwa [heq] at h2
      have hstep1 : step prog M ⟨base, st.reg, st.mem, false⟩ =
          ⟨base + 1, st.reg, st.mem, false⟩ := by
        simp [step, h0, hlt]
      have hstep2 : step prog M ⟨base + 1 + els.len, st'.reg, st'.mem, false⟩ =
          ⟨base + 2 + els.len + thn.len, st'.reg, st'.mem, false⟩ := by
        simp [step, hj]
      calc
        (step prog M)^[1 + t + 1] ⟨base, st.reg, st.mem, false⟩
            = step prog M ((step prog M)^[t] (step prog M ⟨base, st.reg, st.mem, false⟩)) := by
              rw [Function.iterate_succ_apply', Nat.add_comm 1 t, Function.iterate_add_apply,
                  Function.iterate_one]
        _ = step prog M ((step prog M)^[t] ⟨base + 1, st.reg, st.mem, false⟩) := by rw [hstep1]
        _ = step prog M ⟨base + 1 + els.len, st'.reg, st'.mem, false⟩ := by rw [ihe prog _ hce]
        _ = ⟨base + (2 + els.len + thn.len), st'.reg, st'.mem, false⟩ := by
              rw [hstep2]; simp [Nat.add_assoc]
  | @whileLT_false l r body st hlt =>
      intro prog base hc
      have hc' : CodeAt prog base
          (([.jumpLT l r (base + 2)] ++ [.jump (base + 3 + body.len)]) ++
           (compile (base + 2) body ++ [.jump base])) := by
        simpa [compile, List.append_assoc] using hc
      have h0 : prog[base]? = some (.jumpLT l r (base + 2)) :=
        codeAt_singleton (codeAt_append_left (codeAt_append_left hc'))
      have h1 : prog[base + 1]? = some (.jump (base + 3 + body.len)) := by
        have h := codeAt_singleton (codeAt_append_right (codeAt_append_left hc'))
        simpa using h
      simp [Function.iterate_succ_apply, step, h0, h1, hlt, Stmt.len, Nat.add_assoc]
  | @whileLT_true l r body st1 st2 st3 t1 t2 hlt hb hw ihb ihw =>
      intro prog base hc
      have hc' : CodeAt prog base
          (([.jumpLT l r (base + 2)] ++ [.jump (base + 3 + body.len)]) ++
           (compile (base + 2) body ++ [.jump base])) := by
        simpa [compile, List.append_assoc] using hc
      have h0 : prog[base]? = some (.jumpLT l r (base + 2)) :=
        codeAt_singleton (codeAt_append_left (codeAt_append_left hc'))
      have hcb : CodeAt prog (base + 2) (compile (base + 2) body) := by
        have h := codeAt_append_left (codeAt_append_right hc')
        simpa using h
      have hback : prog[base + 2 + body.len]? = some (.jump base) := by
        have h := codeAt_singleton (codeAt_append_right (codeAt_append_right hc'))
        simp only [List.length_append, List.length_cons, List.length_nil, compile_length] at h
        have heq : base + (1 + 1) + body.len = base + 2 + body.len := by omega
        rwa [heq] at h
      have hstep1 : step prog M ⟨base, st1.reg, st1.mem, false⟩ =
          ⟨base + 2, st1.reg, st1.mem, false⟩ := by
        simp [step, h0, hlt]
      have hstep2 : step prog M ⟨base + 2 + body.len, st2.reg, st2.mem, false⟩ =
          ⟨base, st2.reg, st2.mem, false⟩ := by
        simp [step, hback]
      calc
        (step prog M)^[1 + t1 + 1 + t2] ⟨base, st1.reg, st1.mem, false⟩
            = (step prog M)^[t2] (step prog M ((step prog M)^[t1]
                (step prog M ⟨base, st1.reg, st1.mem, false⟩))) := by
              rw [Nat.add_comm (1 + t1 + 1) t2, Function.iterate_add_apply,
                  Function.iterate_succ_apply', Nat.add_comm 1 t1, Function.iterate_add_apply,
                  Function.iterate_one]
        _ = (step prog M)^[t2] (step prog M ((step prog M)^[t1] ⟨base + 2, st1.reg, st1.mem, false⟩)) := by
              rw [hstep1]
        _ = (step prog M)^[t2] (step prog M ⟨base + 2 + body.len, st2.reg, st2.mem, false⟩) := by
              rw [ihb prog _ hcb]
        _ = (step prog M)^[t2] ⟨base, st2.reg, st2.mem, false⟩ := by rw [hstep2]
        _ = ⟨base + (3 + body.len), st3.reg, st3.mem, false⟩ := ihw prog base hc

theorem eval_program_halt {M : ℕ} {s : Stmt} {st0 st1 : State} {t : ℕ}
    (h : Eval M s st0 st1 t) :
    let prog := compile 0 s ++ [.halt]
    (step prog M)^[t + 1] ⟨0, st0.reg, st0.mem, false⟩ =
      ⟨s.len, st1.reg, st1.mem, true⟩ := by
  intro prog
  have hc : CodeAt prog 0 (compile 0 s) := codeAt_self _ _
  have hrun := eval_sound h prog 0 hc
  simp only [Nat.zero_add] at hrun
  have hhalt : prog[s.len]? = some .halt := by
    have hlen : (compile 0 s).length = s.len := compile_length 0 s
    rw [show prog = compile 0 s ++ [.halt] from rfl]
    rw [List.getElem?_append_right (by omega)]
    simp [hlen]
  rw [Function.iterate_succ_apply', hrun]
  simp [step, hhalt]

/-! ### Partial while-loop execution (for iterative recursion) -/

inductive WhileSteps (M l r : ℕ) (body : Stmt) : State → State → ℕ → Prop where
  | zero (st : State) : WhileSteps M l r body st st 0
  | step {st1 st2 st3 : State} {t1 t2 : ℕ} :
      st1.reg l < st1.reg r →
      Eval M body st1 st2 t1 →
      WhileSteps M l r body st2 st3 t2 →
      WhileSteps M l r body st1 st3 (1 + t1 + 1 + t2)

lemma WhileSteps.single {M l r : ℕ} {body : Stmt} {st1 st2 : State} {t : ℕ}
    (hlt : st1.reg l < st1.reg r) (hb : Eval M body st1 st2 t) :
    WhileSteps M l r body st1 st2 (t + 2) := by
  have h := WhileSteps.step hlt hb (WhileSteps.zero st2)
  have heq : 1 + t + 1 + 0 = t + 2 := by omega
  rwa [heq] at h

lemma WhileSteps.trans {M l r : ℕ} {body : Stmt} {st1 st2 st3 : State} {t1 t2 : ℕ}
    (h1 : WhileSteps M l r body st1 st2 t1) (h2 : WhileSteps M l r body st2 st3 t2) :
    WhileSteps M l r body st1 st3 (t1 + t2) := by
  induction h1 with
  | zero _ => simpa using h2
  | @step _ _ _ s1 s2 hlt hb _ ih =>
      have h := WhileSteps.step hlt hb (ih h2)
      have heq : 1 + s1 + 1 + (s2 + t2) = (1 + s1 + 1 + s2) + t2 := by omega
      rwa [heq] at h

lemma WhileSteps.finish {M l r : ℕ} {body : Stmt} {st1 st2 : State} {t : ℕ}
    (h : WhileSteps M l r body st1 st2 t) (hstop : ¬ (st2.reg l < st2.reg r)) :
    Eval M (.whileLT l r body) st1 st2 (t + 2) := by
  induction h with
  | zero st =>
      simpa using Eval.whileLT_false hstop
  | @step _ _ _ s1 s2 hlt hb _ ih =>
      have h' := Eval.whileLT_true hlt hb (ih hstop)
      have heq : 1 + s1 + 1 + (s2 + 2) = (1 + s1 + 1 + s2) + 2 := by omega
      rwa [heq] at h'

/-! ### Syntactic register and memory frame lemmas -/

def Stmt.writesReg (r : ℕ) : Stmt → Bool
  | .nop => false
  | .instr (.const d _) => decide (d = r)
  | .instr (.calc _ d _ _) => decide (d = r)
  | .instr (.load d _) => decide (d = r)
  | .instr _ => false
  | .seq a b => a.writesReg r || b.writesReg r
  | .ifLT _ _ t e => t.writesReg r || e.writesReg r
  | .whileLT _ _ b => b.writesReg r

lemma Eval.reg_unchanged {M : ℕ} {s : Stmt} {st st' : State} {t r : ℕ}
    (h : Eval M s st st' t) (hr : s.writesReg r = false) : st'.reg r = st.reg r := by
  induction h with
  | nop _ => rfl
  | const dst _ st =>
      simp only [Stmt.writesReg, decide_eq_false_iff_not] at hr
      simp [Function.update_of_ne (Ne.symm hr)]
  | binop _ dst _ _ st =>
      simp only [Stmt.writesReg, decide_eq_false_iff_not] at hr
      simp [Function.update_of_ne (Ne.symm hr)]
  | load dst _ st =>
      simp only [Stmt.writesReg, decide_eq_false_iff_not] at hr
      simp [Function.update_of_ne (Ne.symm hr)]
  | store _ _ _ => rfl
  | seq _ _ iha ihb =>
      simp only [Stmt.writesReg, Bool.or_eq_false_iff] at hr
      rw [ihb hr.2, iha hr.1]
  | ifLT_true _ _ iht =>
      simp only [Stmt.writesReg, Bool.or_eq_false_iff] at hr
      exact iht hr.1
  | ifLT_false _ _ ihe =>
      simp only [Stmt.writesReg, Bool.or_eq_false_iff] at hr
      exact ihe hr.2
  | whileLT_false _ => rfl
  | whileLT_true _ _ _ ihb ihw =>
      simp only [Stmt.writesReg] at hr
      rw [ihw hr, ihb hr]

def Stmt.writesRegLt (bound : ℕ) : Stmt → Bool
  | .nop => false
  | .instr (.const d _) => decide (d < bound)
  | .instr (.calc _ d _ _) => decide (d < bound)
  | .instr (.load d _) => decide (d < bound)
  | .instr _ => false
  | .seq a b => a.writesRegLt bound || b.writesRegLt bound
  | .ifLT _ _ t e => t.writesRegLt bound || e.writesRegLt bound
  | .whileLT _ _ b => b.writesRegLt bound

lemma Eval.reg_unchanged_lt {M bound : ℕ} {s : Stmt} {st st' : State} {t r : ℕ}
    (h : Eval M s st st' t) (hs : s.writesRegLt bound = false) (hr : r < bound) :
    st'.reg r = st.reg r := by
  induction h with
  | nop _ => rfl
  | const dst _ st =>
      simp only [Stmt.writesRegLt, decide_eq_false_iff_not] at hs
      simp [Function.update_of_ne (show r ≠ dst by omega)]
  | binop _ dst _ _ st =>
      simp only [Stmt.writesRegLt, decide_eq_false_iff_not] at hs
      simp [Function.update_of_ne (show r ≠ dst by omega)]
  | load dst _ st =>
      simp only [Stmt.writesRegLt, decide_eq_false_iff_not] at hs
      simp [Function.update_of_ne (show r ≠ dst by omega)]
  | store _ _ _ => rfl
  | seq _ _ iha ihb =>
      simp only [Stmt.writesRegLt, Bool.or_eq_false_iff] at hs
      rw [ihb hs.2, iha hs.1]
  | ifLT_true _ _ iht =>
      simp only [Stmt.writesRegLt, Bool.or_eq_false_iff] at hs
      exact iht hs.1
  | ifLT_false _ _ ihe =>
      simp only [Stmt.writesRegLt, Bool.or_eq_false_iff] at hs
      exact ihe hs.2
  | whileLT_false _ => rfl
  | whileLT_true _ _ _ ihb ihw =>
      simp only [Stmt.writesRegLt] at hs
      rw [ihw hs, ihb hs]

def Stmt.writesRegRange (lo hi : ℕ) : Stmt → Bool
  | .nop => false
  | .instr (.const d _) => decide (lo ≤ d ∧ d < hi)
  | .instr (.calc _ d _ _) => decide (lo ≤ d ∧ d < hi)
  | .instr (.load d _) => decide (lo ≤ d ∧ d < hi)
  | .instr _ => false
  | .seq a b => a.writesRegRange lo hi || b.writesRegRange lo hi
  | .ifLT _ _ t e => t.writesRegRange lo hi || e.writesRegRange lo hi
  | .whileLT _ _ b => b.writesRegRange lo hi

lemma Eval.reg_unchanged_range {M lo hi : ℕ} {s : Stmt} {st st' : State} {t r : ℕ}
    (h : Eval M s st st' t) (hs : s.writesRegRange lo hi = false) (hlo : lo ≤ r) (hhi : r < hi) :
    st'.reg r = st.reg r := by
  induction h with
  | nop _ => rfl
  | const dst _ st =>
      simp only [Stmt.writesRegRange, decide_eq_false_iff_not] at hs
      simp [Function.update_of_ne (show r ≠ dst by omega)]
  | binop _ dst _ _ st =>
      simp only [Stmt.writesRegRange, decide_eq_false_iff_not] at hs
      simp [Function.update_of_ne (show r ≠ dst by omega)]
  | load dst _ st =>
      simp only [Stmt.writesRegRange, decide_eq_false_iff_not] at hs
      simp [Function.update_of_ne (show r ≠ dst by omega)]
  | store _ _ _ => rfl
  | seq _ _ iha ihb =>
      simp only [Stmt.writesRegRange, Bool.or_eq_false_iff] at hs
      rw [ihb hs.2, iha hs.1]
  | ifLT_true _ _ iht =>
      simp only [Stmt.writesRegRange, Bool.or_eq_false_iff] at hs
      exact iht hs.1
  | ifLT_false _ _ ihe =>
      simp only [Stmt.writesRegRange, Bool.or_eq_false_iff] at hs
      exact ihe hs.2
  | whileLT_false _ => rfl
  | whileLT_true _ _ _ ihb ihw =>
      simp only [Stmt.writesRegRange] at hs
      rw [ihw hs, ihb hs]

def Stmt.writesMem : Stmt → Bool
  | .nop => false
  | .instr (.store _ _) => true
  | .instr _ => false
  | .seq a b => a.writesMem || b.writesMem
  | .ifLT _ _ t e => t.writesMem || e.writesMem
  | .whileLT _ _ b => b.writesMem

lemma Eval.mem_unchanged {M : ℕ} {s : Stmt} {st st' : State} {t : ℕ}
    (h : Eval M s st st' t) (hm : s.writesMem = false) : st'.mem = st.mem := by
  induction h with
  | nop _ => rfl
  | const _ _ _ => rfl
  | binop _ _ _ _ _ => rfl
  | load _ _ _ => rfl
  | store _ _ _ => simp [Stmt.writesMem] at hm
  | seq _ _ iha ihb =>
      simp only [Stmt.writesMem, Bool.or_eq_false_iff] at hm
      rw [ihb hm.2, iha hm.1]
  | ifLT_true _ _ iht =>
      simp only [Stmt.writesMem, Bool.or_eq_false_iff] at hm
      exact iht hm.1
  | ifLT_false _ _ ihe =>
      simp only [Stmt.writesMem, Bool.or_eq_false_iff] at hm
      exact ihe hm.2
  | whileLT_false _ => rfl
  | whileLT_true _ _ _ ihb ihw =>
      simp only [Stmt.writesMem] at hm
      rw [ihw hm, ihb hm]

/-! ### Statement combinators and reusable loop lemmas -/

def stmts : List Stmt → Stmt
  | [] => .nop
  | [s] => s
  | s :: rest => .seq s (stmts rest)

def sConst (dst val : ℕ) : Stmt := .instr (.const dst val)
def sAdd (dst l r : ℕ) : Stmt := .instr (.calc .add dst l r)
def sSub (dst l r : ℕ) : Stmt := .instr (.calc .sub dst l r)
def sMul (dst l r : ℕ) : Stmt := .instr (.calc .mul dst l r)
def sDiv (dst l r : ℕ) : Stmt := .instr (.calc .div dst l r)
def sRem (dst l r : ℕ) : Stmt := .instr (.calc .rem dst l r)
def sLoad (dst addr : ℕ) : Stmt := .instr (.load dst addr)
def sStore (addr src : ℕ) : Stmt := .instr (.store addr src)

def ifLE (l r : ℕ) (thn els : Stmt) : Stmt := .ifLT r l els thn
def ifEQ (l r : ℕ) (thn els : Stmt) : Stmt := .ifLT l r els (.ifLT r l els thn)

/-- Reusable counted for-loop: `while reg idx < reg stop do (body; reg idx := reg idx + reg rOne)`. -/
def whileInc (idx stop rOne : ℕ) (body : Stmt) : Stmt :=
  .whileLT idx stop (.seq body (sAdd idx idx rOne))

lemma eval_whileInc {M idx stop rOne : ℕ} {body : Stmt}
    (Inv : ℕ → State → Prop) (bound : ℕ → ℕ)
    (hidx_ne_stop : idx ≠ stop) (hidx_ne_one : idx ≠ rOne)
    (hi_le : ∀ {i st}, Inv i st → st.reg idx = i → st.reg rOne = 1 →
      i < st.reg stop → st.reg stop < M →
      ∃ st' t, Eval M body st st' t ∧ t ≤ bound i ∧
        st'.reg idx = i ∧ st'.reg stop = st.reg stop ∧ st'.reg rOne = 1 ∧
        Inv (i + 1) { st' with reg := Function.update st'.reg idx (i + 1) }) :
    ∀ {lo hi : ℕ} {st : State},
      lo ≤ hi → hi < M → st.reg idx = lo → st.reg stop = hi → st.reg rOne = 1 →
      Inv lo st →
      ∃ st' t, Eval M (whileInc idx stop rOne body) st st' t ∧
        t ≤ 2 + ∑ i ∈ Finset.Ico lo hi, (bound i + 3) ∧
        st'.reg idx = hi ∧ st'.reg stop = hi ∧ st'.reg rOne = 1 ∧ Inv hi st' := by
  intro lo hi
  suffices ∀ d (lo : ℕ) (st : State),
      lo + d = hi → hi < M → st.reg idx = lo → st.reg stop = hi → st.reg rOne = 1 →
      Inv lo st →
      ∃ st' t, Eval M (whileInc idx stop rOne body) st st' t ∧
        t ≤ 2 + ∑ i ∈ Finset.Ico lo hi, (bound i + 3) ∧
        st'.reg idx = hi ∧ st'.reg stop = hi ∧ st'.reg rOne = 1 ∧ Inv hi st' by
    intro st hle hhi hidx hstop hone hinv
    exact this (hi - lo) lo st (by omega) hhi hidx hstop hone hinv
  intro d
  induction d with
  | zero =>
      intro lo st heq hhi hidx hstop hone hinv
      subst heq
      refine ⟨st, 2, Eval.whileLT_false (by rw [hidx, hstop]; omega), by simp,
        hidx, hstop, hone, hinv⟩
  | succ d ih =>
      intro lo st heq hhi hidx hstop hone hinv
      have hlt : lo < st.reg stop := by rw [hstop]; omega
      obtain ⟨st1, t1, hb, ht1, hidx1, hstop1, hone1, hinv1⟩ :=
        hi_le hinv hidx hone hlt (by rw [hstop]; exact hhi)
      have hmod : (lo + 1) % M = lo + 1 := Nat.mod_eq_of_lt (by omega)
      have hinc : Eval M (sAdd idx idx rOne) st1
          { st1 with reg := Function.update st1.reg idx (lo + 1) } 1 := by
        have h := Eval.binop (M := M) .add idx idx rOne st1
        simp only [wordOp, hidx1, hone1, hmod] at h
        exact h
      set st2 : State := { st1 with reg := Function.update st1.reg idx (lo + 1) }
      have hidx2 : st2.reg idx = lo + 1 := by simp [st2]
      have hstop2 : st2.reg stop = hi := by
        simp [st2, Function.update_of_ne (Ne.symm hidx_ne_stop), hstop1, hstop]
      have hone2 : st2.reg rOne = 1 := by
        simp [st2, Function.update_of_ne (Ne.symm hidx_ne_one), hone1]
      obtain ⟨st3, t2, hw, ht2, hidx3, hstop3, hone3, hinv3⟩ :=
        ih (lo + 1) st2 (by omega) hhi hidx2 hstop2 hone2 hinv1
      refine ⟨st3, 1 + (t1 + 1) + 1 + t2,
        Eval.whileLT_true (by rw [hidx]; exact hlt) (Eval.seq hb hinc) hw, ?_,
        hidx3, hstop3, hone3, hinv3⟩
      have hsum : ∑ i ∈ Finset.Ico lo hi, (bound i + 3) =
          (bound lo + 3) + ∑ i ∈ Finset.Ico (lo + 1) hi, (bound i + 3) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      omega

/-! ### Word arithmetic lemmas (exact Nat and ZMod M) -/

lemma wordOp_add_eq {M a b : ℕ} (h : a + b < M) : wordOp M .add a b = a + b :=
  Nat.mod_eq_of_lt h

lemma wordOp_mul_eq {M a b : ℕ} (h : a * b < M) : wordOp M .mul a b = a * b :=
  Nat.mod_eq_of_lt h

lemma wordOp_sub_eq {M a b : ℕ} (hab : b ≤ a) (ha : a < M) : wordOp M .sub a b = a - b := by
  simp only [wordOp]
  have h1 : a + M - b = (a - b) + M := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma wordOp_add_zmod (M a b : ℕ) :
    ((wordOp M .add a b : ℕ) : ZMod M) = (a : ZMod M) + (b : ZMod M) := by
  simp [wordOp, ZMod.natCast_mod]

lemma wordOp_mul_zmod (M a b : ℕ) :
    ((wordOp M .mul a b : ℕ) : ZMod M) = (a : ZMod M) * (b : ZMod M) := by
  simp [wordOp, ZMod.natCast_mod]

lemma wordOp_sub_zmod {M a b : ℕ} (hb : b ≤ M) :
    ((wordOp M .sub a b : ℕ) : ZMod M) = (a : ZMod M) - (b : ZMod M) := by
  simp only [wordOp, ZMod.natCast_mod]
  apply eq_sub_of_add_eq
  rw [← Nat.cast_add]
  have h1 : a + M - b + b = a + M := by omega
  rw [h1, Nat.cast_add, ZMod.natCast_self, add_zero]

lemma wordOp_add_lt {M a b : ℕ} (hM : 0 < M) : wordOp M .add a b < M :=
  Nat.mod_lt _ hM

lemma wordOp_sub_lt {M a b : ℕ} (hM : 0 < M) : wordOp M .sub a b < M :=
  Nat.mod_lt _ hM

lemma wordOp_mul_lt {M a b : ℕ} (hM : 0 < M) : wordOp M .mul a b < M :=
  Nat.mod_lt _ hM

/-! ## Section 2: Combinatorial Graph Definitions and Signed Triangle Partition -/

def ValidEdges (E : List (ℕ × ℕ)) : Prop :=
  E.Nodup ∧ ∀ e ∈ E, e.1 < e.2 ∧ e.2 ≤ 4 * E.length + 1

def nbrs (E : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  E.filterMap (fun e => if e.1 = v then some e.2 else if e.2 = v then some e.1 else none)

def degE (E : List (ℕ × ℕ)) (v : ℕ) : ℕ := (nbrs E v).length

def offE (E : List (ℕ × ℕ)) (v : ℕ) : ℕ := ∑ u ∈ Finset.range v, degE E u

def heavyId (E : List (ℕ × ℕ)) (Δ v : ℕ) : ℕ :=
  ((Finset.range v).filter (fun u => Δ < degE E u)).card

def heavyCount (E : List (ℕ × ℕ)) (Δ : ℕ) : ℕ :=
  heavyId E Δ (4 * E.length + 2)

def targetSum (E : List (ℕ × ℕ)) : ℤ :=
  (E.map (fun e => ((E.filter (fun f => f.1 = e.2 ∧ (e.1, f.2) ∈ E)).map
      (fun f => (-1 : ℤ) ^ (e.1 + e.2 + f.2))).sum)).sum

lemma nbrs_append (E1 E2 : List (ℕ × ℕ)) (v : ℕ) :
    nbrs (E1 ++ E2) v = nbrs E1 v ++ nbrs E2 v := by
  simp [nbrs, List.filterMap_append]

lemma mem_nbrs_iff {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < e.2) {v w : ℕ} :
    w ∈ nbrs E v ↔ (v, w) ∈ E ∨ (w, v) ∈ E := by
  simp only [nbrs, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, hab, h⟩
    by_cases ha : a = v
    · simp only [ha, ↓reduceIte, Option.some.injEq] at h
      left; subst ha; subst h; exact hab
    · simp only [ha, ↓reduceIte] at h
      by_cases hb : b = v
      · simp only [hb, ↓reduceIte, Option.some.injEq] at h
        right; subst hb; subst h; exact hab
      · simp [hb] at h
  · rintro (h | h)
    · refine ⟨(v, w), h, ?_⟩
      simp
    · refine ⟨(w, v), h, ?_⟩
      have hlt := hE (w, v) h
      have hne : w ≠ v := Nat.ne_of_lt hlt
      simp [hne]

lemma nbrs_nodup {E : List (ℕ × ℕ)} (hnd : E.Nodup) (hlt : ∀ e ∈ E, e.1 < e.2) (v : ℕ) :
    (nbrs E v).Nodup := by
  induction E with
  | nil => simp [nbrs]
  | cons e rest ih =>
      rw [List.nodup_cons] at hnd
      have hlt_e : e.1 < e.2 := hlt e (List.mem_cons_self ..)
      have hlt_r : ∀ x ∈ rest, x.1 < x.2 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
      have ihr := ih hnd.2 hlt_r
      simp only [nbrs, List.filterMap_cons]
      by_cases h1 : e.1 = v
      · simp only [h1, ↓reduceIte, List.nodup_cons]
        refine ⟨?_, ihr⟩
        change e.2 ∉ nbrs rest v
        rw [mem_nbrs_iff hlt_r]
        rintro (h | h)
        · exact hnd.1 (by rwa [← h1, Prod.mk.eta] at h)
        · have := hlt_r (e.2, v) h; omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : e.2 = v
        · simp only [h2, ↓reduceIte, List.nodup_cons]
          refine ⟨?_, ihr⟩
          change e.1 ∉ nbrs rest v
          rw [mem_nbrs_iff hlt_r]
          rintro (h | h)
          · have := hlt_r (v, e.1) h; omega
          · exact hnd.1 (by rwa [← h2, Prod.mk.eta] at h)
        · simp only [h2, ↓reduceIte]
          exact ihr

lemma sum_degE_aux (V : ℕ) (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < V) :
    ∑ v ∈ Finset.range V, degE E v = 2 * E.length := by
  induction E with
  | nil => simp [degE, nbrs]
  | cons e rest ih =>
      have he := hE e (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, x.1 < x.2 ∧ x.2 < V := fun x hx => hE x (List.mem_cons_of_mem _ hx)
      have h1 : ∀ v, degE (e :: rest) v =
          degE rest v + (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0) := by
        intro v
        simp only [degE, nbrs, List.filterMap_cons]
        by_cases h1 : e.1 = v
        · have h2 : e.2 ≠ v := by omega
          simp [h1, h2]
        · by_cases h2 : e.2 = v
          · simp [h1, h2]
          · simp [h1, h2]
      simp_rw [h1, Finset.sum_add_distrib]
      rw [ih hrest]
      have hs1 : ∑ v ∈ Finset.range V, (if e.1 = v then 1 else 0) = 1 := by
        rw [Finset.sum_ite_eq]
        simp [Finset.mem_range, show e.1 < V by omega]
      have hs2 : ∑ v ∈ Finset.range V, (if e.2 = v then 1 else 0) = 1 := by
        rw [Finset.sum_ite_eq]
        simp [Finset.mem_range, he.2]
      rw [hs1, hs2]
      simp only [List.length_cons]
      omega

lemma sum_degE_eq_two_mul {E : List (ℕ × ℕ)} (hE : ValidEdges E) :
    ∑ v ∈ Finset.range (4 * E.length + 2), degE E v = 2 * E.length := by
  apply sum_degE_aux
  intro e he
  have h := hE.2 e he
  omega

lemma offE_succ (E : List (ℕ × ℕ)) (v : ℕ) : offE E (v + 1) = offE E v + degE E v := by
  simp [offE, Finset.sum_range_succ]

lemma offE_le_two_mul {E : List (ℕ × ℕ)} (hE : ValidEdges E) {v : ℕ}
    (hv : v ≤ 4 * E.length + 2) : offE E v ≤ 2 * E.length := by
  calc
    offE E v = ∑ u ∈ Finset.range v, degE E u := rfl
    _ ≤ ∑ u ∈ Finset.range (4 * E.length + 2), degE E u :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hv)
    _ = 2 * E.length := sum_degE_eq_two_mul hE

lemma heavyId_succ (E : List (ℕ × ℕ)) (Δ v : ℕ) :
    heavyId E Δ (v + 1) = heavyId E Δ v + if Δ < degE E v then 1 else 0 := by
  simp only [heavyId, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

lemma heavyId_strictMono {E : List (ℕ × ℕ)} {Δ u v : ℕ}
    (huv : u < v) (hu : Δ < degE E u) : heavyId E Δ u < heavyId E Δ v := by
  unfold heavyId
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_of_lt huv)), ?_⟩
  intro heq
  have hmem : u ∈ (Finset.range v).filter (fun x => Δ < degE E x) := by
    simp [Finset.mem_filter, Finset.mem_range, huv, hu]
  rw [← heq] at hmem
  simp at hmem

lemma heavyId_lt_heavyCount {E : List (ℕ × ℕ)} {Δ v : ℕ}
    (hv : v < 4 * E.length + 2) (hh : Δ < degE E v) : heavyId E Δ v < heavyCount E Δ :=
  heavyId_strictMono hv hh

lemma heavyId_inj {E : List (ℕ × ℕ)} {Δ u v : ℕ}
    (hu : Δ < degE E u) (hv : Δ < degE E v) (heq : heavyId E Δ u = heavyId E Δ v) : u = v := by
  rcases lt_trichotomy u v with h | rfl | h
  · exact absurd heq (Nat.ne_of_lt (heavyId_strictMono h hu))
  · rfl
  · exact absurd heq.symm (Nat.ne_of_lt (heavyId_strictMono h hv))

lemma heavyCount_mul_le {E : List (ℕ × ℕ)} (hE : ValidEdges E) (Δ : ℕ) :
    heavyCount E Δ * (Δ + 1) ≤ 2 * E.length := by
  set V := 4 * E.length + 2
  set H := (Finset.range V).filter (fun u => Δ < degE E u)
  calc
    heavyCount E Δ * (Δ + 1) = ∑ _u ∈ H, (Δ + 1) := by simp [heavyCount, heavyId, H, V]
    _ ≤ ∑ u ∈ H, degE E u := by
        apply Finset.sum_le_sum
        intro u hu
        simp only [Finset.mem_filter, H] at hu
        omega
    _ ≤ ∑ u ∈ Finset.range V, degE E u :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = 2 * E.length := sum_degE_eq_two_mul hE

/-- Canonical set of oriented triangles `(a, b, c)` with `(a,b), (b,c), (a,c) ∈ E`. -/
def triSet (E : List (ℕ × ℕ)) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (4 * E.length + 2) ×ˢ
    (Finset.range (4 * E.length + 2) ×ˢ Finset.range (4 * E.length + 2))).filter
    (fun t => (t.1, t.2.1) ∈ E ∧ (t.2.1, t.2.2) ∈ E ∧ (t.1, t.2.2) ∈ E))

lemma targetSum_eq_triSet {E : List (ℕ × ℕ)} (hE : ValidEdges E) :
    targetSum E = ∑ t ∈ triSet E, (-1 : ℤ) ^ (t.1 + t.2.1 + t.2.2) := by
  unfold targetSum
  rw [← List.sum_toFinset _ hE.1]
  have hinner : ∀ e ∈ E.toFinset,
      ((E.filter (fun f => f.1 = e.2 ∧ (e.1, f.2) ∈ E)).map
        (fun f => (-1 : ℤ) ^ (e.1 + e.2 + f.2))).sum =
      ∑ f ∈ E.toFinset.filter (fun f => f.1 = e.2 ∧ (e.1, f.2) ∈ E),
        (-1 : ℤ) ^ (e.1 + e.2 + f.2) := by
    intro e _
    have hnd : (E.filter (fun f => decide (f.1 = e.2 ∧ (e.1, f.2) ∈ E))).Nodup :=
      hE.1.filter _
    rw [← List.sum_toFinset _ hnd]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext f
    simp
  rw [Finset.sum_congr rfl hinner]
  rw [show (∑ e ∈ E.toFinset, ∑ f ∈ E.toFinset.filter (fun f => f.1 = e.2 ∧ (e.1, f.2) ∈ E),
        (-1 : ℤ) ^ (e.1 + e.2 + f.2)) =
      ∑ p ∈ E.toFinset.sigma (fun e => E.toFinset.filter (fun f => f.1 = e.2 ∧ (e.1, f.2) ∈ E)),
        (-1 : ℤ) ^ (p.1.1 + p.1.2 + p.2.2) from Finset.sum_sigma' ..]
  refine Finset.sum_bij (fun p _ => (p.1.1, p.1.2, p.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨b', c⟩⟩ hp
    simp only [Finset.mem_sigma, List.mem_toFinset, Finset.mem_filter] at hp
    obtain ⟨hab, ⟨hbc, hb', hac⟩⟩ := hp
    subst hb'
    have h1 := hE.2 (a, b') hab
    have h2 := hE.2 (b', c) hbc
    simp only [triSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega, by omega⟩, hab, hbc, hac⟩
  · rintro ⟨⟨a1, b1⟩, ⟨b1', c1⟩⟩ hp1 ⟨⟨a2, b2⟩, ⟨b2', c2⟩⟩ hp2 heq
    simp only [Finset.mem_sigma, List.mem_toFinset, Finset.mem_filter] at hp1 hp2
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    have hb1 : b1' = b1 := hp1.2.2.1
    have hb2 : b2' = b1 := hp2.2.2.1
    subst hb1; subst hb2; rfl
  · rintro ⟨a, b, c⟩ ht
    simp only [triSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    refine ⟨⟨(a, b), (b, c)⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, List.mem_toFinset, Finset.mem_filter]
    exact ⟨ht.2.1, ht.2.2.1, trivial, ht.2.2.2⟩
  · rintro ⟨⟨a, b⟩, ⟨b', c⟩⟩ _
    rfl

lemma targetSum_abs_le (E : List (ℕ × ℕ)) : |targetSum E| ≤ (E.length : ℤ) ^ 2 := by
  unfold targetSum
  have h1 : ∀ (L : List ℤ) (B : ℤ), (∀ x ∈ L, |x| ≤ B) → |L.sum| ≤ (L.length : ℤ) * B := by
    intro L B hB
    induction L with
    | nil => simp
    | cons a t ih =>
        simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have ha := hB a (List.mem_cons_self ..)
        have ht := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
        have htri := abs_add_le a t.sum
        linarith
  have houter := h1 (E.map (fun e => ((E.filter (fun f => f.1 = e.2 ∧ (e.1, f.2) ∈ E)).map
      (fun f => (-1 : ℤ) ^ (e.1 + e.2 + f.2))).sum)) (E.length : ℤ) (by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨e, _, rfl⟩ := hy
    have hinner := h1 ((E.filter (fun f => f.1 = e.2 ∧ (e.1, f.2) ∈ E)).map
        (fun f => (-1 : ℤ) ^ (e.1 + e.2 + f.2))) 1 (by
      intro z hz
      rw [List.mem_map] at hz
      obtain ⟨f, _, rfl⟩ := hz
      simp)
    have hlen : ((E.filter (fun f => f.1 = e.2 ∧ (e.1, f.2) ∈ E)).map
        (fun f => (-1 : ℤ) ^ (e.1 + e.2 + f.2))).length ≤ E.length := by
      rw [List.length_map]
      exact List.length_filter_le _ _
    have hlenZ : (((E.filter (fun f => f.1 = e.2 ∧ (e.1, f.2) ∈ E)).map
        (fun f => (-1 : ℤ) ^ (e.1 + e.2 + f.2))).length : ℤ) ≤ (E.length : ℤ) :=
      Int.ofNat_le.mpr hlen
    linarith)
  rw [List.length_map] at houter
  nlinarith

/-- Branch A (LL): triangles with at least two light vertices. -/
def sumLL (E : List (ℕ × ℕ)) (Δ : ℕ) : ℤ :=
  ∑ x ∈ Finset.range (4 * E.length + 2),
    if degE E x ≤ Δ then
      ∑ y ∈ (nbrs E x).toFinset,
        if degE E y ≤ Δ ∧ x < y then
          ∑ z ∈ (nbrs E y).toFinset,
            if z ∈ nbrs E x ∧ (Δ < degE E z ∨ y < z) then (-1 : ℤ) ^ (x + y + z) else 0
        else 0
    else 0

/-- Branch B (LH): triangles with exactly one light vertex and two heavy vertices. -/
def sumLH (E : List (ℕ × ℕ)) (Δ : ℕ) : ℤ :=
  ∑ x ∈ Finset.range (4 * E.length + 2),
    if degE E x ≤ Δ then
      ∑ y ∈ (nbrs E x).toFinset,
        if Δ < degE E y then
          ∑ z ∈ (nbrs E x).toFinset,
            if Δ < degE E z ∧ y < z ∧ (y, z) ∈ E then (-1 : ℤ) ^ (x + y + z) else 0
        else 0
    else 0

/-- Heavy (HHH): triangles with three heavy vertices. -/
def sumHHH (E : List (ℕ × ℕ)) (Δ : ℕ) : ℤ :=
  ∑ e ∈ E.toFinset,
    if Δ < degE E e.1 ∧ Δ < degE E e.2 then
      (-1 : ℤ) ^ (e.1 + e.2) *
        ∑ b ∈ Finset.range (4 * E.length + 2),
          if Δ < degE E b ∧ (e.1, b) ∈ E ∧ (b, e.2) ∈ E then (-1 : ℤ) ^ b else 0
    else 0

/-- Combined Light Phase sum matching the exact nested list traversal of Phase 3. -/
def sumLight (E : List (ℕ × ℕ)) (Δ : ℕ) : ℤ :=
  ∑ x ∈ Finset.range (4 * E.length + 2),
    if degE E x ≤ Δ then
      ((nbrs E x).map (fun y =>
        if degE E y ≤ Δ then
          if x < y then
            ((nbrs E y).map (fun z =>
              if z ∈ nbrs E x ∧ (Δ < degE E z ∨ y < z) then (-1 : ℤ) ^ (x + y + z) else 0)).sum
          else 0
        else
          ((nbrs E x).map (fun z =>
            if Δ < degE E z ∧ y < z ∧ (y, z) ∈ E then (-1 : ℤ) ^ (x + y + z) else 0)).sum)).sum
    else 0

lemma sumLight_eq_sumLL_add_sumLH {E : List (ℕ × ℕ)} (hE : ValidEdges E) (Δ : ℕ) :
    sumLight E Δ = sumLL E Δ + sumLH E Δ := by
  unfold sumLight sumLL sumLH
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : degE E x ≤ Δ
  · simp only [hx, ↓reduceIte]
    have hnd_x : (nbrs E x).Nodup := nbrs_nodup hE.1 (fun e he => (hE.2 e he).1) x
    rw [← List.sum_toFinset _ hnd_x, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : degE E y ≤ Δ
    · have hny : ¬ (Δ < degE E y) := by omega
      simp only [hy, hny, ↓reduceIte, add_zero, true_and]
      by_cases hxy : x < y
      · simp only [hxy, ↓reduceIte]
        have hnd_y : (nbrs E y).Nodup := nbrs_nodup hE.1 (fun e he => (hE.2 e he).1) y
        rw [← List.sum_toFinset _ hnd_y]
      · simp [hxy]
    · have hygt : Δ < degE E y := by omega
      simp only [hy, hygt, ↓reduceIte, false_and, zero_add]
      rw [← List.sum_toFinset _ hnd_x]
  · simp [hx]

lemma sumLL_eq_filter {E : List (ℕ × ℕ)} (hE : ValidEdges E) (Δ : ℕ) :
    sumLL E Δ = ∑ t ∈ (triSet E).filter (fun t =>
      (degE E t.1 ≤ Δ ∧ degE E t.2.1 ≤ Δ) ∨
      (degE E t.1 ≤ Δ ∧ degE E t.2.2 ≤ Δ) ∨
      (degE E t.2.1 ≤ Δ ∧ degE E t.2.2 ≤ Δ)),
      (-1 : ℤ) ^ (t.1 + t.2.1 + t.2.2) := by
  have hlt : ∀ e ∈ E, e.1 < e.2 := fun e he => (hE.2 e he).1
  set V := 4 * E.length + 2
  set S_ll : Finset (ℕ × ℕ × ℕ) :=
    ((Finset.range V ×ˢ (Finset.range V ×ˢ Finset.range V)).filter
      (fun p => degE E p.1 ≤ Δ ∧ degE E p.2.1 ≤ Δ ∧ p.1 < p.2.1 ∧
        p.2.1 ∈ nbrs E p.1 ∧ p.2.2 ∈ nbrs E p.2.1 ∧ p.2.2 ∈ nbrs E p.1 ∧
        (Δ < degE E p.2.2 ∨ p.2.1 < p.2.2)))
  have h_eq1 : sumLL E Δ = ∑ p ∈ S_ll, (-1 : ℤ) ^ (p.1 + p.2.1 + p.2.2) := by
    unfold sumLL
    have hmemV : ∀ u w, w ∈ nbrs E u → w < V := by
      intro u w hw
      rw [mem_nbrs_iff hlt] at hw
      rcases hw with h | h
      · have := hE.2 (u, w) h; omega
      · have := hE.2 (w, u) h; omega
    calc
      ∑ x ∈ Finset.range V, (if degE E x ≤ Δ then
          ∑ y ∈ (nbrs E x).toFinset, if degE E y ≤ Δ ∧ x < y then
            ∑ z ∈ (nbrs E y).toFinset, if z ∈ nbrs E x ∧ (Δ < degE E z ∨ y < z) then
              (-1 : ℤ) ^ (x + y + z) else 0 else 0 else 0)
        = ∑ x ∈ Finset.range V, ∑ y ∈ Finset.range V, ∑ z ∈ Finset.range V,
            if degE E x ≤ Δ ∧ degE E y ≤ Δ ∧ x < y ∧ y ∈ nbrs E x ∧ z ∈ nbrs E y ∧
               z ∈ nbrs E x ∧ (Δ < degE E z ∨ y < z)
            then (-1 : ℤ) ^ (x + y + z) else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : degE E x ≤ Δ
          · simp only [hx, ↓reduceIte, true_and]
            rw [← Finset.sum_subset (s₂ := Finset.range V)]
            · apply Finset.sum_congr rfl
              intro y hy
              have hyx : y ∈ nbrs E x := List.mem_toFinset.mp hy
              by_cases hyl : degE E y ≤ Δ ∧ x < y
              · simp only [hyl, hyx, ↓reduceIte, true_and]
                rw [← Finset.sum_subset (s₂ := Finset.range V)]
                · apply Finset.sum_congr rfl
                  intro z hz
                  have hzy : z ∈ nbrs E y := List.mem_toFinset.mp hz
                  simp [hzy]
                · intro z hz
                  exact Finset.mem_range.mpr (hmemV y z (List.mem_toFinset.mp hz))
                · intro z _ hz
                  have hzy : z ∉ nbrs E y := fun h => hz (List.mem_toFinset.mpr h)
                  simp [hzy]
              · simp only [hyl, ↓reduceIte]
                symm
                apply Finset.sum_eq_zero
                intro z _
                simp [show ¬ (degE E y ≤ Δ ∧ x < y ∧ y ∈ nbrs E x ∧ z ∈ nbrs E y ∧
                    z ∈ nbrs E x ∧ (Δ < degE E z ∨ y < z)) by tauto]
            · intro y hy
              exact Finset.mem_range.mpr (hmemV x y (List.mem_toFinset.mp hy))
            · intro y _ hy
              have hyx : y ∉ nbrs E x := fun h => hy (List.mem_toFinset.mpr h)
              apply Finset.sum_eq_zero
              intro z _
              simp [hyx]
          · simp only [hx, ↓reduceIte, false_and]
            simp
      _ = ∑ p ∈ S_ll, (-1 : ℤ) ^ (p.1 + p.2.1 + p.2.2) := by
          rw [Finset.sum_filter]
          simp_rw [Finset.sum_product]
  rw [h_eq1]
  -- Sort each triple (x, y, z) ∈ S_ll (where x < y) into (a, b, c) with a < b < c
  let f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun p =>
    if p.2.2 < p.1 then (p.2.2, p.1, p.2.1)
    else if p.2.2 < p.2.1 then (p.1, p.2.2, p.2.1)
    else (p.1, p.2.1, p.2.2)
  refine Finset.sum_bij (fun p _ => f p) ?_ ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ hp
    simp only [S_ll, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨hxV, hyV, hzV⟩, hxl, hyl, hxy, hyx, hzy, hzx, hcond⟩ := hp
    rw [mem_nbrs_iff hlt] at hyx hzy hzx
    have hexy : (x, y) ∈ E := by
      rcases hyx with h | h
      · exact h
      · have := hlt _ h; omega
    have hxz_ne : x ≠ z := by
      rintro rfl
      rcases hzx with h | h <;> exact absurd (hlt _ h) (by omega)
    have hyz_ne : y ≠ z := by
      rintro rfl
      rcases hzy with h | h <;> exact absurd (hlt _ h) (by omega)
    simp only [f, Finset.mem_filter, triSet, Finset.mem_product, Finset.mem_range]
    split_ifs with h1 h2
    · have hezx : (z, x) ∈ E := by
        rcases hzx with h | h
        · exact absurd (hlt _ h) (by omega)
        · exact h
      have hezy : (z, y) ∈ E := by
        rcases hzy with h | h
        · exact absurd (hlt _ h) (by omega)
        · exact h
      exact ⟨⟨⟨hzV, hxV, hyV⟩, hezx, hexy, hezy⟩, Or.inr (Or.inr ⟨hxl, hyl⟩)⟩
    · have hexz : (x, z) ∈ E := by
        rcases hzx with h | h
        · exact h
        · exact absurd (hlt _ h) (by omega)
      have hezy : (z, y) ∈ E := by
        rcases hzy with h | h
        · exact absurd (hlt _ h) (by omega)
        · exact h
      exact ⟨⟨⟨hxV, hzV, hyV⟩, hexz, hezy, hexy⟩, Or.inr (Or.inl ⟨hxl, hyl⟩)⟩
    · have hexz : (x, z) ∈ E := by
        rcases hzx with h | h
        · exact h
        · exact absurd (hlt _ h) (by omega)
      have heyz : (y, z) ∈ E := by
        rcases hzy with h | h
        · exact h
        · exact absurd (hlt _ h) (by omega)
      exact ⟨⟨⟨hxV, hyV, hzV⟩, hexy, heyz, hexz⟩, Or.inl ⟨hxl, hyl⟩⟩
  · rintro ⟨x1, y1, z1⟩ hp1 ⟨x2, y2, z2⟩ hp2 heq
    simp only [S_ll, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
    obtain ⟨_, hx1, hy1, hxy1, _, _, _, hc1⟩ := hp1
    obtain ⟨_, hx2, hy2, hxy2, _, _, _, hc2⟩ := hp2
    simp only [f] at heq
    split_ifs at heq <;>
      simp only [Prod.mk.injEq] at heq <;>
      rcases heq with ⟨rfl, rfl, rfl⟩ <;>
      first | rfl | (rcases hc1 with hc1 | hc1 <;> rcases hc2 with hc2 | hc2 <;> omega)
  · rintro ⟨a, b, c⟩ ht
    simp only [Finset.mem_filter, triSet, Finset.mem_product, Finset.mem_range] at ht
    obtain ⟨⟨⟨haV, hbV, hcV⟩, hab, hbc, hac⟩, hlight⟩ := ht
    have hlt_ab : a < b := hlt _ hab
    have hlt_bc : b < c := hlt _ hbc
    have hb_na : b ∈ nbrs E a := (mem_nbrs_iff hlt).mpr (Or.inl hab)
    have hc_na : c ∈ nbrs E a := (mem_nbrs_iff hlt).mpr (Or.inl hac)
    have hc_nb : c ∈ nbrs E b := (mem_nbrs_iff hlt).mpr (Or.inl hbc)
    have ha_nb : a ∈ nbrs E b := (mem_nbrs_iff hlt).mpr (Or.inr hab)
    have ha_nc : a ∈ nbrs E c := (mem_nbrs_iff hlt).mpr (Or.inr hac)
    have hb_nc : b ∈ nbrs E c := (mem_nbrs_iff hlt).mpr (Or.inr hbc)
    by_cases ha : degE E a ≤ Δ
    · by_cases hb : degE E b ≤ Δ
      · refine ⟨(a, b, c), ?_, ?_⟩
        · simp only [S_ll, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨haV, hbV, hcV⟩, ha, hb, hlt_ab, hb_na, hc_nb, hc_na, Or.inr hlt_bc⟩
        · simp only [f]
          rw [if_neg (by omega), if_neg (by omega)]
      · have hc : degE E c ≤ Δ := by tauto
        refine ⟨(a, c, b), ?_, ?_⟩
        · simp only [S_ll, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨haV, hcV, hbV⟩, ha, hc, by omega, hc_na, hb_nc, hb_na, Or.inl (by omega)⟩
        · simp only [f]
          rw [if_neg (by omega), if_pos hlt_bc]
    · have hbc_l : degE E b ≤ Δ ∧ degE E c ≤ Δ := by tauto
      refine ⟨(b, c, a), ?_, ?_⟩
      · simp only [S_ll, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨hbV, hcV, haV⟩, hbc_l.1, hbc_l.2, hlt_bc, hc_nb, ha_nc, ha_nb, Or.inl (by omega)⟩
      · simp only [f]
        rw [if_pos hlt_ab]
  · rintro ⟨x, y, z⟩ _
    dsimp only [f]
    split_ifs <;> dsimp only <;> congr 1 <;> omega

lemma sumLH_eq_filter {E : List (ℕ × ℕ)} (hE : ValidEdges E) (Δ : ℕ) :
    sumLH E Δ = ∑ t ∈ (triSet E).filter (fun t =>
      (degE E t.1 ≤ Δ ∧ Δ < degE E t.2.1 ∧ Δ < degE E t.2.2) ∨
      (Δ < degE E t.1 ∧ degE E t.2.1 ≤ Δ ∧ Δ < degE E t.2.2) ∨
      (Δ < degE E t.1 ∧ Δ < degE E t.2.1 ∧ degE E t.2.2 ≤ Δ)),
      (-1 : ℤ) ^ (t.1 + t.2.1 + t.2.2) := by
  have hlt : ∀ e ∈ E, e.1 < e.2 := fun e he => (hE.2 e he).1
  set V := 4 * E.length + 2
  set S_lh : Finset (ℕ × ℕ × ℕ) :=
    ((Finset.range V ×ˢ (Finset.range V ×ˢ Finset.range V)).filter
      (fun p => degE E p.1 ≤ Δ ∧ Δ < degE E p.2.1 ∧ Δ < degE E p.2.2 ∧
        p.2.1 < p.2.2 ∧ p.2.1 ∈ nbrs E p.1 ∧ p.2.2 ∈ nbrs E p.1 ∧ (p.2.1, p.2.2) ∈ E))
  have h_eq1 : sumLH E Δ = ∑ p ∈ S_lh, (-1 : ℤ) ^ (p.1 + p.2.1 + p.2.2) := by
    unfold sumLH
    have hmemV : ∀ u w, w ∈ nbrs E u → w < V := by
      intro u w hw
      rw [mem_nbrs_iff hlt] at hw
      rcases hw with h | h
      · have := hE.2 (u, w) h; omega
      · have := hE.2 (w, u) h; omega
    calc
      ∑ x ∈ Finset.range V, (if degE E x ≤ Δ then
          ∑ y ∈ (nbrs E x).toFinset, if Δ < degE E y then
            ∑ z ∈ (nbrs E x).toFinset, if Δ < degE E z ∧ y < z ∧ (y, z) ∈ E then
              (-1 : ℤ) ^ (x + y + z) else 0 else 0 else 0)
        = ∑ x ∈ Finset.range V, ∑ y ∈ Finset.range V, ∑ z ∈ Finset.range V,
            if degE E x ≤ Δ ∧ Δ < degE E y ∧ Δ < degE E z ∧ y < z ∧
               y ∈ nbrs E x ∧ z ∈ nbrs E x ∧ (y, z) ∈ E
            then (-1 : ℤ) ^ (x + y + z) else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : degE E x ≤ Δ
          · simp only [hx, ↓reduceIte, true_and]
            rw [← Finset.sum_subset (s₂ := Finset.range V)]
            · apply Finset.sum_congr rfl
              intro y hy
              have hyx : y ∈ nbrs E x := List.mem_toFinset.mp hy
              by_cases hyh : Δ < degE E y
              · simp only [hyh, hyx, ↓reduceIte, true_and]
                rw [← Finset.sum_subset (s₂ := Finset.range V)]
                · apply Finset.sum_congr rfl
                  intro z hz
                  have hzx : z ∈ nbrs E x := List.mem_toFinset.mp hz
                  simp [hzx]
                · intro z hz
                  exact Finset.mem_range.mpr (hmemV x z (List.mem_toFinset.mp hz))
                · intro z _ hz
                  have hzx : z ∉ nbrs E x := fun h => hz (List.mem_toFinset.mpr h)
                  simp [hzx]
              · simp only [hyh, ↓reduceIte]
                symm
                apply Finset.sum_eq_zero
                intro z _
                simp [hyh]
            · intro y hy
              exact Finset.mem_range.mpr (hmemV x y (List.mem_toFinset.mp hy))
            · intro y _ hy
              have hyx : y ∉ nbrs E x := fun h => hy (List.mem_toFinset.mpr h)
              apply Finset.sum_eq_zero
              intro z _
              simp [hyx]
          · simp only [hx, ↓reduceIte, false_and]
            simp
      _ = ∑ p ∈ S_lh, (-1 : ℤ) ^ (p.1 + p.2.1 + p.2.2) := by
          rw [Finset.sum_filter]
          simp_rw [Finset.sum_product]
  rw [h_eq1]
  let f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun p =>
    if p.1 < p.2.1 then (p.1, p.2.1, p.2.2)
    else if p.1 < p.2.2 then (p.2.1, p.1, p.2.2)
    else (p.2.1, p.2.2, p.1)
  refine Finset.sum_bij (fun p _ => f p) ?_ ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ hp
    simp only [S_lh, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨hxV, hyV, hzV⟩, hxl, hyh, hzh, hyz, hyx, hzx, heyz⟩ := hp
    rw [mem_nbrs_iff hlt] at hyx hzx
    have hxy_ne : x ≠ y := by rintro rfl; omega
    have hxz_ne : x ≠ z := by rintro rfl; omega
    simp only [f, Finset.mem_filter, triSet, Finset.mem_product, Finset.mem_range]
    split_ifs with h1 h2
    · have hexy : (x, y) ∈ E := by
        rcases hyx with h | h
        · exact h
        · exact absurd (hlt _ h) (by omega)
      have hexz : (x, z) ∈ E := by
        rcases hzx with h | h
        · exact h
        · exact absurd (hlt _ h) (by omega)
      exact ⟨⟨⟨hxV, hyV, hzV⟩, hexy, heyz, hexz⟩, Or.inl ⟨hxl, hyh, hzh⟩⟩
    · have heyx : (y, x) ∈ E := by
        rcases hyx with h | h
        · exact absurd (hlt _ h) (by omega)
        · exact h
      have hexz : (x, z) ∈ E := by
        rcases hzx with h | h
        · exact h
        · exact absurd (hlt _ h) (by omega)
      exact ⟨⟨⟨hyV, hxV, hzV⟩, heyx, hexz, heyz⟩, Or.inr (Or.inl ⟨hyh, hxl, hzh⟩)⟩
    · have heyx : (y, x) ∈ E := by
        rcases hyx with h | h
        · exact absurd (hlt _ h) (by omega)
        · exact h
      have hezx : (z, x) ∈ E := by
        rcases hzx with h | h
        · exact absurd (hlt _ h) (by omega)
        · exact h
      exact ⟨⟨⟨hyV, hzV, hxV⟩, heyz, hezx, heyx⟩, Or.inr (Or.inr ⟨hyh, hzh, hxl⟩)⟩
  · rintro ⟨x1, y1, z1⟩ hp1 ⟨x2, y2, z2⟩ hp2 heq
    simp only [S_lh, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
    obtain ⟨_, hx1, hy1, hz1, _, _, _, _⟩ := hp1
    obtain ⟨_, hx2, hy2, hz2, _, _, _, _⟩ := hp2
    simp only [f] at heq
    split_ifs at heq <;>
      simp only [Prod.mk.injEq] at heq <;>
      rcases heq with ⟨rfl, rfl, rfl⟩ <;>
      first | rfl | omega
  · rintro ⟨a, b, c⟩ ht
    simp only [Finset.mem_filter, triSet, Finset.mem_product, Finset.mem_range] at ht
    obtain ⟨⟨⟨haV, hbV, hcV⟩, hab, hbc, hac⟩, hcase⟩ := ht
    have hlt_ab : a < b := hlt _ hab
    have hlt_bc : b < c := hlt _ hbc
    rcases hcase with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · refine ⟨(a, b, c), ?_, ?_⟩
      · simp only [S_lh, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨haV, hbV, hcV⟩, ha, hb, hc, hlt_bc,
          (mem_nbrs_iff hlt).mpr (Or.inl hab), (mem_nbrs_iff hlt).mpr (Or.inl hac), hbc⟩
      · simp only [f]; rw [if_pos hlt_ab]
    · refine ⟨(b, a, c), ?_, ?_⟩
      · simp only [S_lh, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨hbV, haV, hcV⟩, hb, ha, hc, by omega,
          (mem_nbrs_iff hlt).mpr (Or.inr hab), (mem_nbrs_iff hlt).mpr (Or.inl hbc), hac⟩
      · simp only [f]; rw [if_neg (by omega), if_pos hlt_bc]
    · refine ⟨(c, a, b), ?_, ?_⟩
      · simp only [S_lh, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨hcV, haV, hbV⟩, hc, ha, hb, hlt_ab,
          (mem_nbrs_iff hlt).mpr (Or.inr hac), (mem_nbrs_iff hlt).mpr (Or.inr hbc), hab⟩
      · simp only [f]; rw [if_neg (by omega), if_neg (by omega)]
  · rintro ⟨x, y, z⟩ _
    dsimp only [f]
    split_ifs <;> dsimp only <;> congr 1 <;> omega

lemma sumHHH_eq_filter {E : List (ℕ × ℕ)} (hE : ValidEdges E) (Δ : ℕ) :
    sumHHH E Δ = ∑ t ∈ (triSet E).filter (fun t =>
      Δ < degE E t.1 ∧ Δ < degE E t.2.1 ∧ Δ < degE E t.2.2),
      (-1 : ℤ) ^ (t.1 + t.2.1 + t.2.2) := by
  unfold sumHHH
  set V := 4 * E.length + 2
  calc
    ∑ e ∈ E.toFinset, (if Δ < degE E e.1 ∧ Δ < degE E e.2 then
        (-1 : ℤ) ^ (e.1 + e.2) *
          ∑ b ∈ Finset.range V,
            if Δ < degE E b ∧ (e.1, b) ∈ E ∧ (b, e.2) ∈ E then (-1 : ℤ) ^ b else 0
        else 0)
      = ∑ e ∈ E.toFinset, ∑ b ∈ Finset.range V,
          if Δ < degE E e.1 ∧ Δ < degE E b ∧ Δ < degE E e.2 ∧ (e.1, b) ∈ E ∧ (b, e.2) ∈ E
          then (-1 : ℤ) ^ (e.1 + b + e.2) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : Δ < degE E e.1 ∧ Δ < degE E e.2
        · simp only [he, ↓reduceIte, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          by_cases hb : Δ < degE E b ∧ (e.1, b) ∈ E ∧ (b, e.2) ∈ E
          · simp only [hb, he.1, he.2, ↓reduceIte, and_self]
            rw [← pow_add]
            congr 1; omega
          · have hnb : ¬ (Δ < degE E e.1 ∧ Δ < degE E b ∧ Δ < degE E e.2 ∧
                (e.1, b) ∈ E ∧ (b, e.2) ∈ E) := by tauto
            simp [hb, hnb]
        · simp only [he, ↓reduceIte]
          symm
          apply Finset.sum_eq_zero
          intro b _
          have hnb : ¬ (Δ < degE E e.1 ∧ Δ < degE E b ∧ Δ < degE E e.2 ∧
              (e.1, b) ∈ E ∧ (b, e.2) ∈ E) := by tauto
          simp [hnb]
    _ = ∑ p ∈ (E.toFinset ×ˢ Finset.range V).filter (fun p =>
          Δ < degE E p.1.1 ∧ Δ < degE E p.2 ∧ Δ < degE E p.1.2 ∧
          (p.1.1, p.2) ∈ E ∧ (p.2, p.1.2) ∈ E),
          (-1 : ℤ) ^ (p.1.1 + p.2 + p.1.2) := by
        rw [Finset.sum_filter, Finset.sum_product]
    _ = ∑ t ∈ (triSet E).filter (fun t =>
          Δ < degE E t.1 ∧ Δ < degE E t.2.1 ∧ Δ < degE E t.2.2),
          (-1 : ℤ) ^ (t.1 + t.2.1 + t.2.2) := by
        refine Finset.sum_bij (fun p _ => (p.1.1, p.2, p.1.2)) ?_ ?_ ?_ ?_
        · rintro ⟨⟨a, c⟩, b⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, Finset.mem_range] at hp
          have hac := hE.2 (a, c) hp.1.1
          simp only [Finset.mem_filter, triSet, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨⟨by omega, hp.1.2, by omega⟩, hp.2.2.2.2.1, hp.2.2.2.2.2, hp.1.1⟩,
            hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
        · rintro ⟨⟨a1, c1⟩, b1⟩ _ ⟨⟨a2, c2⟩, b2⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩; rfl
        · rintro ⟨a, b, c⟩ ht
          simp only [Finset.mem_filter, triSet, Finset.mem_product, Finset.mem_range] at ht
          refine ⟨((a, c), b), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, Finset.mem_range]
          exact ⟨⟨ht.1.2.2.2, ht.1.1.2.1⟩, ht.2.1, ht.2.2.1, ht.2.2.2, ht.1.2.1, ht.1.2.2.1⟩
        · intro _ _; rfl

theorem triangle_partition {E : List (ℕ × ℕ)} (hE : ValidEdges E) (Δ : ℕ) :
    sumLight E Δ + sumHHH E Δ = targetSum E := by
  rw [sumLight_eq_sumLL_add_sumLH hE, sumLL_eq_filter hE, sumLH_eq_filter hE,
      sumHHH_eq_filter hE, targetSum_eq_triSet hE]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h1 : degE E t.1 ≤ Δ <;> by_cases h2 : degE E t.2.1 ≤ Δ <;>
    by_cases h3 : degE E t.2.2 ≤ Δ
  · have n1 : ¬ (Δ < degE E t.1) := by omega
    have n2 : ¬ (Δ < degE E t.2.1) := by omega
    have n3 : ¬ (Δ < degE E t.2.2) := by omega
    simp [h1, h2, h3, n1, n2, n3]
  · have n1 : ¬ (Δ < degE E t.1) := by omega
    have n2 : ¬ (Δ < degE E t.2.1) := by omega
    have g3 : Δ < degE E t.2.2 := by omega
    simp [h1, h2, h3, n1, n2, g3]
  · have n1 : ¬ (Δ < degE E t.1) := by omega
    have g2 : Δ < degE E t.2.1 := by omega
    have n3 : ¬ (Δ < degE E t.2.2) := by omega
    simp [h1, h2, h3, n1, g2, n3]
  · have n1 : ¬ (Δ < degE E t.1) := by omega
    have g2 : Δ < degE E t.2.1 := by omega
    have g3 : Δ < degE E t.2.2 := by omega
    simp [h1, h2, h3, n1, g2, g3]
  · have g1 : Δ < degE E t.1 := by omega
    have n2 : ¬ (Δ < degE E t.2.1) := by omega
    have n3 : ¬ (Δ < degE E t.2.2) := by omega
    simp [h1, h2, h3, g1, n2, n3]
  · have g1 : Δ < degE E t.1 := by omega
    have n2 : ¬ (Δ < degE E t.2.1) := by omega
    have g3 : Δ < degE E t.2.2 := by omega
    simp [h1, h2, h3, g1, n2, g3]
  · have g1 : Δ < degE E t.1 := by omega
    have g2 : Δ < degE E t.2.1 := by omega
    have n3 : ¬ (Δ < degE E t.2.2) := by omega
    simp [h1, h2, h3, g1, g2, n3]
  · have g1 : Δ < degE E t.1 := by omega
    have g2 : Δ < degE E t.2.1 := by omega
    have g3 : Δ < degE E t.2.2 := by omega
    simp [h1, h2, h3, g1, g2, g3]

/-! ## Section 3: Pure Algebra of Strassen Block Multiplication over `ZMod M` -/

def matMul {M : ℕ} (n : ℕ) (A B : ℕ → ℕ → ZMod M) (i j : ℕ) : ZMod M :=
  ∑ k ∈ Finset.range n, A i k * B k j

def quadOf {α : Type*} (F : ℕ → ℕ → α) (half r c i j : ℕ) : α :=
  F (r * half + i) (c * half + j)

def matView (M : ℕ) (mem : ℕ → ℕ) (base stride i j : ℕ) : ZMod M :=
  (mem (base + i * stride + j) : ZMod M)

lemma matView_quad (M : ℕ) (mem : ℕ → ℕ) (base stride half r c i j : ℕ) :
    matView M mem (base + r * half * stride + c * half) stride i j =
      quadOf (matView M mem base stride) half r c i j := by
  simp only [matView, quadOf]
  congr 1
  ring

lemma strassen_quad00 {M : ℕ} (half : ℕ) (A B : ℕ → ℕ → ZMod M) (i j : ℕ) :
    let A00 := quadOf A half 0 0; let A01 := quadOf A half 0 1
    let A11 := quadOf A half 1 1
    let B00 := quadOf B half 0 0
    let B10 := quadOf B half 1 0; let B11 := quadOf B half 1 1
    let M1 := matMul half (fun r c => A00 r c + A11 r c) (fun r c => B00 r c + B11 r c)
    let M4 := matMul half A11 (fun r c => B10 r c - B00 r c)
    let M5 := matMul half (fun r c => A00 r c + A01 r c) B11
    let M7 := matMul half (fun r c => A01 r c - A11 r c) (fun r c => B10 r c + B11 r c)
    matMul (2 * half) A B i j = (M1 i j + M4 i j) + (M7 i j - M5 i j) := by
  intro A00 A01 A11 B00 B10 B11 M1 M4 M5 M7
  simp only [matMul, M1, M4, M5, M7, A00, A01, A11, B00, B10, B11,
    quadOf, zero_mul, one_mul, zero_add]
  rw [show 2 * half = half + half by omega, Finset.sum_range_add]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma strassen_quad01 {M : ℕ} (half : ℕ) (A B : ℕ → ℕ → ZMod M) (i j : ℕ) :
    let A00 := quadOf A half 0 0; let A01 := quadOf A half 0 1
    let B01 := quadOf B half 0 1; let B11 := quadOf B half 1 1
    let M3 := matMul half A00 (fun r c => B01 r c - B11 r c)
    let M5 := matMul half (fun r c => A00 r c + A01 r c) B11
    matMul (2 * half) A B i (half + j) = M3 i j + M5 i j := by
  intro A00 A01 B01 B11 M3 M5
  simp only [matMul, M3, M5, A00, A01, B01, B11, quadOf, zero_mul, one_mul, zero_add]
  rw [show 2 * half = half + half by omega, Finset.sum_range_add]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma strassen_quad10 {M : ℕ} (half : ℕ) (A B : ℕ → ℕ → ZMod M) (i j : ℕ) :
    let A10 := quadOf A half 1 0; let A11 := quadOf A half 1 1
    let B00 := quadOf B half 0 0; let B10 := quadOf B half 1 0
    let M2 := matMul half (fun r c => A10 r c + A11 r c) B00
    let M4 := matMul half A11 (fun r c => B10 r c - B00 r c)
    matMul (2 * half) A B (half + i) j = M2 i j + M4 i j := by
  intro A10 A11 B00 B10 M2 M4
  simp only [matMul, M2, M4, A10, A11, B00, B10, quadOf, zero_mul, one_mul, zero_add]
  rw [show 2 * half = half + half by omega, Finset.sum_range_add]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma strassen_quad11 {M : ℕ} (half : ℕ) (A B : ℕ → ℕ → ZMod M) (i j : ℕ) :
    let A00 := quadOf A half 0 0; let A10 := quadOf A half 1 0; let A11 := quadOf A half 1 1
    let B00 := quadOf B half 0 0; let B01 := quadOf B half 0 1; let B11 := quadOf B half 1 1
    let M1 := matMul half (fun r c => A00 r c + A11 r c) (fun r c => B00 r c + B11 r c)
    let M2 := matMul half (fun r c => A10 r c + A11 r c) B00
    let M3 := matMul half A00 (fun r c => B01 r c - B11 r c)
    let M6 := matMul half (fun r c => A10 r c - A00 r c) (fun r c => B00 r c + B01 r c)
    matMul (2 * half) A B (half + i) (half + j) = (M1 i j - M2 i j) + (M3 i j + M6 i j) := by
  intro A00 A10 A11 B00 B01 B11 M1 M2 M3 M6
  simp only [matMul, M1, M2, M3, M6, A00, A10, A11, B00, B01, B11,
    quadOf, zero_mul, one_mul, zero_add]
  rw [show 2 * half = half + half by omega, Finset.sum_range_add]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-! ## Section 4: Word-RAM Program Infrastructure, Register Map, and Phases 0-2 -/

def StateBounded (M : ℕ) (st : State) : Prop :=
  (∀ r, st.reg r < M) ∧ (∀ a, st.mem a < M)

lemma Eval.stateBounded {M : ℕ} (hM : 0 < M) {s : Stmt} {st st' : State} {t : ℕ}
    (h : Eval M s st st' t) (hb : StateBounded M st) : StateBounded M st' := by
  induction h with
  | nop _ => exact hb
  | const dst val st =>
      refine ⟨fun r => ?_, hb.2⟩
      by_cases hr : r = dst
      · subst hr; simp [Nat.mod_lt _ hM]
      · simp [Function.update_of_ne hr, hb.1]
  | binop op dst l r st =>
      refine ⟨fun k => ?_, hb.2⟩
      by_cases hk : k = dst
      · subst hk
        simp only [Function.update_self]
        cases op with
        | add | sub | mul => exact Nat.mod_lt _ hM
        | div => exact lt_of_le_of_lt (Nat.div_le_self _ _) (hb.1 l)
        | rem => exact lt_of_le_of_lt (Nat.mod_le _ _) (hb.1 l)
      · simp [Function.update_of_ne hk, hb.1]
  | load dst addr st =>
      refine ⟨fun r => ?_, hb.2⟩
      by_cases hr : r = dst
      · subst hr; simp [hb.2]
      · simp [Function.update_of_ne hr, hb.1]
  | store addr src st =>
      refine ⟨hb.1, fun a => ?_⟩
      by_cases ha : a = st.reg addr
      · subst ha; simp [hb.1]
      · simp [Function.update_of_ne ha, hb.2]
  | seq _ _ iha ihb => exact ihb (iha hb)
  | ifLT_true _ _ iht => exact iht hb
  | ifLT_false _ _ ihe => exact ihe hb
  | whileLT_false _ => exact hb
  | whileLT_true _ _ _ ihb ihw => exact ihw (ihb hb)

def isStraight : Instr → Bool
  | .const _ _ | .calc _ _ _ _ | .load _ _ | .store _ _ => true
  | _ => false

def stepInstr (M : ℕ) (i : Instr) (st : State) : State :=
  match i with
  | .const dst val => { st with reg := Function.update st.reg dst (val % M) }
  | .calc op dst l r =>
      { st with reg := Function.update st.reg dst (wordOp M op (st.reg l) (st.reg r)) }
  | .load dst addr => { st with reg := Function.update st.reg dst (st.mem (st.reg addr)) }
  | .store addr src => { st with mem := Function.update st.mem (st.reg addr) (st.reg src) }
  | _ => st

def runStraight (M : ℕ) (is : List Instr) (st : State) : State :=
  is.foldl (fun s i => stepInstr M i s) st

def sBlock : List Instr → Stmt
  | [] => .nop
  | i :: rest => .seq (.instr i) (sBlock rest)

lemma eval_stepInstr {M : ℕ} {i : Instr} (hi : isStraight i = true) (st : State) :
    Eval M (.instr i) st (stepInstr M i st) 1 := by
  match i with
  | .const dst val => exact Eval.const dst val st
  | .calc op dst l r => exact Eval.binop op dst l r st
  | .load dst addr => exact Eval.load dst addr st
  | .store addr src => exact Eval.store addr src st
  | .jump _ | .jumpLT _ _ _ | .halt => simp [isStraight] at hi

@[simp] lemma stepInstr_const_reg (M dst val st r) :
    (stepInstr M (.const dst val) st).reg r = if r = dst then val % M else st.reg r := by
  by_cases h : r = dst <;> simp [stepInstr, h]

@[simp] lemma stepInstr_const_mem (M dst val st) :
    (stepInstr M (.const dst val) st).mem = st.mem := rfl

@[simp] lemma stepInstr_calc_reg (M op dst l r st k) :
    (stepInstr M (.calc op dst l r) st).reg k =
      if k = dst then wordOp M op (st.reg l) (st.reg r) else st.reg k := by
  by_cases h : k = dst <;> simp [stepInstr, h]

@[simp] lemma stepInstr_calc_mem (M op dst l r st) :
    (stepInstr M (.calc op dst l r) st).mem = st.mem := rfl

@[simp] lemma stepInstr_load_reg (M dst addr st k) :
    (stepInstr M (.load dst addr) st).reg k =
      if k = dst then st.mem (st.reg addr) else st.reg k := by
  by_cases h : k = dst <;> simp [stepInstr, h]

@[simp] lemma stepInstr_load_mem (M dst addr st) :
    (stepInstr M (.load dst addr) st).mem = st.mem := rfl

@[simp] lemma stepInstr_store_reg (M addr src st) :
    (stepInstr M (.store addr src) st).reg = st.reg := rfl

@[simp] lemma stepInstr_store_mem (M addr src st) :
    (stepInstr M (.store addr src) st).mem =
      Function.update st.mem (st.reg addr) (st.reg src) := rfl

lemma eval_sBlock {M : ℕ} (is : List Instr) (his : ∀ i ∈ is, isStraight i = true) (st : State) :
    Eval M (sBlock is) st (runStraight M is st) is.length := by
  induction is generalizing st with
  | nil => exact Eval.nop st
  | cons i rest ih =>
      have hi : isStraight i = true := his i (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, isStraight x = true := fun x hx => his x (List.mem_cons_of_mem _ hx)
      have h1 := eval_stepInstr (M := M) hi st
      have h2 := ih hrest (stepInstr M i st)
      have hseq := Eval.seq h1 h2
      have hlen : 1 + rest.length = (i :: rest).length := by simp [Nat.add_comm]
      rw [hlen] at hseq
      exact hseq

/-! ### Fixed Register Allocation -/

abbrev R_OUT   : ℕ := 0
abbrev R_ZERO  : ℕ := 1
abbrev R_ONE   : ℕ := 2
abbrev R_TWO   : ℕ := 3
abbrev R_FOUR  : ℕ := 4
abbrev R_NINE  : ℕ := 5
abbrev R_12    : ℕ := 6
abbrev R_25    : ℕ := 7
abbrev R_M1    : ℕ := 8
abbrev R_HALFM : ℕ := 9

abbrev R_M     : ℕ := 10
abbrev R_V     : ℕ := 11
abbrev R_2M    : ℕ := 12
abbrev R_DEG   : ℕ := 13
abbrev R_OFF   : ℕ := 14
abbrev R_CUR   : ℕ := 15
abbrev R_ADJ   : ℕ := 16
abbrev R_MARK  : ℕ := 17
abbrev R_HID   : ℕ := 18
abbrev R_MAT   : ℕ := 19
abbrev R_DELTA : ℕ := 20
abbrev R_ACC   : ℕ := 21
abbrev R_H     : ℕ := 22
abbrev R_P     : ℕ := 23
abbrev R_Q     : ℕ := 24
abbrev R_LBASE : ℕ := 25
abbrev R_RBASE : ℕ := 26
abbrev R_CBASE : ℕ := 27
abbrev R_WBASE : ℕ := 28
abbrev R_SBASE : ℕ := 29

abbrev R_I     : ℕ := 30
abbrev R_J     : ℕ := 31
abbrev R_U     : ℕ := 32
abbrev R_W     : ℕ := 33
abbrev R_T1    : ℕ := 34
abbrev R_T2    : ℕ := 35
abbrev R_T3    : ℕ := 36
abbrev R_T4    : ℕ := 37
abbrev R_T5    : ℕ := 38
abbrev R_SUM   : ℕ := 39

abbrev R_LX    : ℕ := 50
abbrev R_LX1   : ℕ := 51
abbrev R_LXP   : ℕ := 52
abbrev R_LXEND : ℕ := 53
abbrev R_LY    : ℕ := 54
abbrev R_LYP   : ℕ := 55
abbrev R_LYEND : ℕ := 56
abbrev R_LZ    : ℕ := 57
abbrev R_LT1   : ℕ := 58
abbrev R_LT2   : ℕ := 59
abbrev R_LT3   : ℕ := 60
abbrev R_LT4   : ℕ := 61
abbrev R_LDEGX : ℕ := 62
abbrev R_LDEGY : ℕ := 63
abbrev R_LDEGZ : ℕ := 64
abbrev R_LHIDY : ℕ := 65

abbrev R_DEPTH  : ℕ := 80
abbrev R_FADDR  : ℕ := 81
abbrev R_STAGE  : ℕ := 82
abbrev R_K      : ℕ := 83
abbrev R_AB     : ℕ := 84
abbrev R_AS     : ℕ := 85
abbrev R_BB     : ℕ := 86
abbrev R_BS     : ℕ := 87
abbrev R_CB     : ℕ := 88
abbrev R_CS     : ℕ := 89
abbrev R_WB     : ℕ := 90
abbrev R_HALF   : ℕ := 91
abbrev R_HQ     : ℕ := 92
abbrev R_A01    : ℕ := 93
abbrev R_A10    : ℕ := 94
abbrev R_A11    : ℕ := 95
abbrev R_B01    : ℕ := 96
abbrev R_B10    : ℕ := 97
abbrev R_B11    : ℕ := 98
abbrev R_C01    : ℕ := 99
abbrev R_C10    : ℕ := 100
abbrev R_C11    : ℕ := 101
abbrev R_MT1    : ℕ := 102
abbrev R_MT2    : ℕ := 103
abbrev R_MM1    : ℕ := 104
abbrev R_MM2    : ℕ := 105
abbrev R_MM3    : ℕ := 106
abbrev R_MM4    : ℕ := 107
abbrev R_MM5    : ℕ := 108
abbrev R_MM6    : ℕ := 109
abbrev R_MM7    : ℕ := 110
abbrev R_MCW    : ℕ := 111
abbrev R_MI     : ℕ := 112
abbrev R_MJ     : ℕ := 113
abbrev R_MP1    : ℕ := 114
abbrev R_MP2    : ℕ := 115
abbrev R_MP3    : ℕ := 116
abbrev R_MV1    : ℕ := 117
abbrev R_MV2    : ℕ := 118
abbrev R_MV3    : ℕ := 119
abbrev R_SCONST : ℕ := 120
abbrev R_NFADDR : ℕ := 121

/-! ### Memory Layout Functions -/

def Vof (m : ℕ) : ℕ := 4 * m + 2
def degBase (m : ℕ) : ℕ := 2 * m + 2
def offBase (m : ℕ) : ℕ := degBase m + Vof m
def curBase (m : ℕ) : ℕ := offBase m + (Vof m + 1)
def adjBase (m : ℕ) : ℕ := curBase m + Vof m
def markBase (m : ℕ) : ℕ := adjBase m + 2 * m
def hidBase (m : ℕ) : ℕ := markBase m + Vof m
def matBase (m : ℕ) : ℕ := hidBase m + Vof m

def inputData (n : ℕ) (E : List (ℕ × ℕ)) : List ℕ :=
  n :: E.length :: E.flatMap (fun e => [e.1, e.2])

lemma inputData_length (n : ℕ) (E : List (ℕ × ℕ)) :
    (inputData n E).length = 2 * E.length + 2 := by
  unfold inputData
  have hfm : (E.flatMap (fun e => [e.1, e.2])).length = 2 * E.length := by
    induction E with
    | nil => rfl
    | cons _ rest ih => simp [List.flatMap_cons, ih]; omega
  simp [hfm]

lemma inputData_getD_ge (n : ℕ) (E : List (ℕ × ℕ)) {a : ℕ} (ha : 2 * E.length + 2 ≤ a) :
    (inputData n E).getD a 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [inputData_length]; exact ha)]
  rfl

lemma inputData_getD_one (n : ℕ) (E : List (ℕ × ℕ)) :
    (inputData n E).getD 1 0 = E.length := by
  simp [inputData]

lemma flatMap_pair_getElem (E : List (ℕ × ℕ)) (i : ℕ) (hi : i < E.length) :
    (E.flatMap (fun e => [e.1, e.2])).getD (2 * i) 0 = E[i].1 ∧
    (E.flatMap (fun e => [e.1, e.2])).getD (2 * i + 1) 0 = E[i].2 := by
  induction E generalizing i with
  | nil => simp at hi
  | cons e rest ih =>
      cases i with
      | zero => simp
      | succ i =>
          have hi' : i < rest.length := by simp at hi; omega
          have h := ih i hi'
          rw [show 2 * (i + 1) = (2 * i) + 2 by omega,
              show (2 * i + 2) + 1 = (2 * i + 1) + 2 by omega]
          simpa [List.flatMap_cons] using h

lemma inputData_getD_edge (n : ℕ) (E : List (ℕ × ℕ)) (i : ℕ) (hi : i < E.length) :
    (inputData n E).getD (2 + 2 * i) 0 = E[i].1 ∧
    (inputData n E).getD (2 + 2 * i + 1) 0 = E[i].2 := by
  have h := flatMap_pair_getElem E i hi
  unfold inputData
  rw [show 2 + 2 * i = (2 * i) + 2 by omega,
      show (2 * i + 2) + 1 = (2 * i + 1) + 2 by omega]
  simpa using h

/-! ### Global Invariant Predicates -/

def ConstsOk (M : ℕ) (st : State) : Prop :=
  st.reg R_ZERO = 0 ∧ st.reg R_ONE = 1 ∧ st.reg R_TWO = 2 ∧ st.reg R_FOUR = 4 ∧
  st.reg R_NINE = 9 ∧ st.reg R_12 = 12 ∧ st.reg R_25 = 25 ∧
  st.reg R_M1 = M - 1 ∧ st.reg R_HALFM = (M - 1) / 2

def LayoutOk (E : List (ℕ × ℕ)) (Δ : ℕ) (st : State) : Prop :=
  let m := E.length
  st.reg R_M = m ∧ st.reg R_V = Vof m ∧ st.reg R_2M = 2 * m ∧
  st.reg R_DEG = degBase m ∧ st.reg R_OFF = offBase m ∧ st.reg R_CUR = curBase m ∧
  st.reg R_ADJ = adjBase m ∧ st.reg R_MARK = markBase m ∧ st.reg R_HID = hidBase m ∧
  st.reg R_MAT = matBase m ∧ st.reg R_DELTA = Δ

def InputMemOk (n : ℕ) (E : List (ℕ × ℕ)) (mem : ℕ → ℕ) : Prop :=
  ∀ a < 2 * E.length + 2, mem a = (inputData n E).getD a 0

def CSROk (E : List (ℕ × ℕ)) (mem : ℕ → ℕ) : Prop :=
  let m := E.length
  (∀ v < Vof m, mem (degBase m + v) = degE E v) ∧
  (∀ v ≤ Vof m, mem (offBase m + v) = offE E v) ∧
  (∀ v < Vof m, ∀ t < degE E v,
    mem (adjBase m + offE E v + t) = (nbrs E v).getD t 0)

def HeavyRegsOk (m h P : ℕ) (st : State) : Prop :=
  st.reg R_H = h ∧ st.reg R_P = P ∧ st.reg R_Q = P * P ∧
  st.reg R_LBASE = matBase m ∧ st.reg R_RBASE = matBase m + P * P ∧
  st.reg R_CBASE = matBase m + 2 * (P * P) ∧
  st.reg R_WBASE = matBase m + 3 * (P * P) ∧
  st.reg R_SBASE = matBase m + 6 * (P * P)

def HeavyMemOk (M : ℕ) (E : List (ℕ × ℕ)) (Δ P : ℕ) (mem : ℕ → ℕ) : Prop :=
  let m := E.length
  let h := heavyCount E Δ
  (∀ v < Vof m, Δ < degE E v → mem (hidBase m + v) = heavyId E Δ v) ∧
  (0 < h → h ≤ P ∧
    (∀ u < Vof m, ∀ v < Vof m, Δ < degE E u → Δ < degE E v →
      mem (matBase m + heavyId E Δ u * P + heavyId E Δ v) = if (u, v) ∈ E then 1 else 0) ∧
    (∀ u < Vof m, ∀ v < Vof m, Δ < degE E u → Δ < degE E v →
      (mem (matBase m + P * P + heavyId E Δ u * P + heavyId E Δ v) : ZMod M) =
        if (u, v) ∈ E then (-1 : ZMod M) ^ u else 0) ∧
    (∀ i < P, ∀ j < P, (h ≤ i ∨ h ≤ j) →
      mem (matBase m + i * P + j) = 0 ∧ mem (matBase m + P * P + i * P + j) = 0))

lemma ConstsOk.of_reg_eq {M : ℕ} {st st' : State} (h : ConstsOk M st)
    (heq : ∀ r < 10, st'.reg r = st.reg r) : ConstsOk M st' :=
  ⟨(heq _ (by decide)).trans h.1, (heq _ (by decide)).trans h.2.1,
   (heq _ (by decide)).trans h.2.2.1, (heq _ (by decide)).trans h.2.2.2.1,
   (heq _ (by decide)).trans h.2.2.2.2.1, (heq _ (by decide)).trans h.2.2.2.2.2.1,
   (heq _ (by decide)).trans h.2.2.2.2.2.2.1, (heq _ (by decide)).trans h.2.2.2.2.2.2.2.1,
   (heq _ (by decide)).trans h.2.2.2.2.2.2.2.2⟩

lemma LayoutOk.of_reg_eq {E : List (ℕ × ℕ)} {Δ : ℕ} {st st' : State} (h : LayoutOk E Δ st)
    (heq : ∀ r < 21, st'.reg r = st.reg r) : LayoutOk E Δ st' :=
  ⟨(heq _ (by decide)).trans h.1, (heq _ (by decide)).trans h.2.1,
   (heq _ (by decide)).trans h.2.2.1, (heq _ (by decide)).trans h.2.2.2.1,
   (heq _ (by decide)).trans h.2.2.2.2.1, (heq _ (by decide)).trans h.2.2.2.2.2.1,
   (heq _ (by decide)).trans h.2.2.2.2.2.2.1, (heq _ (by decide)).trans h.2.2.2.2.2.2.2.1,
   (heq _ (by decide)).trans h.2.2.2.2.2.2.2.2.1, (heq _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.1,
   (heq _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2⟩

lemma HeavyRegsOk.of_reg_eq {m h P : ℕ} {st st' : State} (hr : HeavyRegsOk m h P st)
    (heq : ∀ r, 22 ≤ r → r < 30 → st'.reg r = st.reg r) : HeavyRegsOk m h P st' :=
  ⟨(heq _ (by decide) (by decide)).trans hr.1,
   (heq _ (by decide) (by decide)).trans hr.2.1,
   (heq _ (by decide) (by decide)).trans hr.2.2.1,
   (heq _ (by decide) (by decide)).trans hr.2.2.2.1,
   (heq _ (by decide) (by decide)).trans hr.2.2.2.2.1,
   (heq _ (by decide) (by decide)).trans hr.2.2.2.2.2.1,
   (heq _ (by decide) (by decide)).trans hr.2.2.2.2.2.2.1,
   (heq _ (by decide) (by decide)).trans hr.2.2.2.2.2.2.2⟩

lemma InputMemOk.of_mem_eq_lt {n : ℕ} {E : List (ℕ × ℕ)} {mem mem' : ℕ → ℕ}
    (hin : InputMemOk n E mem) (heq : ∀ a < degBase E.length, mem' a = mem a) :
    InputMemOk n E mem' :=
  fun a ha => (heq a (by simp only [degBase]; omega)).trans (hin a ha)

lemma CSROk.of_mem_eq_lt {E : List (ℕ × ℕ)} (hE : ValidEdges E) {mem mem' : ℕ → ℕ}
    (hcsr : CSROk E mem) (heq : ∀ a < markBase E.length, mem' a = mem a) :
    CSROk E mem' := by
  refine ⟨fun v hv => (heq _ (by simp only [markBase, adjBase, curBase, offBase, degBase, Vof] at *; omega)).trans (hcsr.1 v hv),
    fun v hv => (heq _ (by simp only [markBase, adjBase, curBase, offBase, degBase, Vof] at *; omega)).trans (hcsr.2.1 v hv),
    fun v hv t ht => ?_⟩
  have hle := offE_le_two_mul hE (show v + 1 ≤ 4 * E.length + 2 by simp only [Vof] at *; omega)
  rw [offE_succ] at hle
  exact (heq _ (by simp only [markBase, adjBase, curBase, offBase, degBase, Vof] at *; omega)).trans (hcsr.2.2 v hv t ht)

lemma HeavyMemOk.of_mem_eq_ge {M : ℕ} {E : List (ℕ × ℕ)} {Δ P : ℕ} {mem mem' : ℕ → ℕ}
    (hH : HeavyMemOk M E Δ P mem) (heq : ∀ a ≥ hidBase E.length, mem' a = mem a) :
    HeavyMemOk M E Δ P mem' := by
  have hhm : hidBase E.length ≤ matBase E.length := by simp only [matBase, hidBase]; omega
  refine ⟨fun v hv hvh => (heq _ (by omega)).trans (hH.1 v hv hvh), fun hh => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hH.2 hh
  refine ⟨h1,
    fun u hu v hv hhu hhv => (heq _ (by omega)).trans (h2 u hu v hv hhu hhv),
    fun u hu v hv hhu hhv => by rw [heq _ (by omega)]; exact h3 u hu v hv hhu hhv,
    fun p hp q hq hpq => by rw [heq _ (by omega), heq _ (by omega)]; exact h4 p hp q hq hpq⟩

lemma HeavyMemOk.of_mem_eq_lt {M : ℕ} {E : List (ℕ × ℕ)} {Δ P : ℕ} {mem mem' : ℕ → ℕ}
    (hH : HeavyMemOk M E Δ P mem) (heq : ∀ a < matBase E.length + 2 * (P * P), mem' a = mem a) :
    HeavyMemOk M E Δ P mem' := by
  have hhm : hidBase E.length + Vof E.length = matBase E.length := rfl
  refine ⟨fun v hv hvh => (heq _ (by omega)).trans (hH.1 v hv hvh), fun hh => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hH.2 hh
  have hlt_ij : ∀ i < P, ∀ j < P, i * P + j < P * P := fun i hi j hj => by
    have : (i + 1) * P ≤ P * P := Nat.mul_le_mul_right P hi
    nlinarith only [this, hj]
  refine ⟨h1,
    fun u hu v hv hhu hhv => ?_,
    fun u hu v hv hhu hhv => ?_,
    fun p hp q hq hpq => ?_⟩
  · have := hlt_ij _ (lt_of_lt_of_le (heavyId_lt_heavyCount hu hhu) h1) _ (lt_of_lt_of_le (heavyId_lt_heavyCount hv hhv) h1)
    exact (heq _ (by omega)).trans (h2 u hu v hv hhu hhv)
  · have := hlt_ij _ (lt_of_lt_of_le (heavyId_lt_heavyCount hu hhu) h1) _ (lt_of_lt_of_le (heavyId_lt_heavyCount hv hhv) h1)
    rw [heq _ (by omega)]; exact h3 u hu v hv hhu hhv
  · have := hlt_ij p hp q hq
    rw [heq _ (by omega), heq _ (by omega)]; exact h4 p hp q hq hpq

lemma rowMajor_inj {P i1 j1 i2 j2 : ℕ} (hj1 : j1 < P) (hj2 : j2 < P)
    (heq : i1 * P + j1 = i2 * P + j2) : i1 = i2 ∧ j1 = j2 := by
  have hi : i1 = i2 := by
    rcases lt_trichotomy i1 i2 with h | rfl | h
    · have : (i1 + 1) * P ≤ i2 * P := Nat.mul_le_mul_right P h
      nlinarith only [this, heq, hj1]
    · rfl
    · have : (i2 + 1) * P ≤ i1 * P := Nat.mul_le_mul_right P h
      nlinarith only [this, heq, hj2]
  exact ⟨hi, by nlinarith only [heq, hi]⟩

lemma markBase_le_matBase (m : ℕ) : markBase m ≤ matBase m := by
  simp only [matBase, hidBase]; omega

lemma degBase_le_matBase (m : ℕ) : degBase m ≤ matBase m := by
  simp only [matBase, hidBase, markBase, adjBase, curBase, offBase]; omega

lemma mem_bound_of_M {m M : ℕ} (hM : 1000 * (m + 1) ^ 2 + 1000 < M) :
    matBase m + 100 * (m + 1) ^ 2 + 100 < M := by
  simp only [matBase, hidBase, markBase, adjBase, curBase, offBase, degBase, Vof]
  nlinarith

/-! ### Phase 0: Initialize Constants, Layout Bases, and Threshold Delta -/

def phase0InitList1 : List Instr := [
  .const R_ZERO 0,
  .const R_ONE 1,
  .const R_TWO 2,
  .const R_FOUR 4,
  .const R_NINE 9
]

def phase0InitList2 : List Instr := [
  .const R_12 12,
  .const R_25 25,
  .calc .sub R_M1 R_ZERO R_ONE,
  .calc .div R_HALFM R_M1 R_TWO,
  .load R_M R_ONE
]

def phase0InitStmt : Stmt := .seq (sBlock phase0InitList1) (sBlock phase0InitList2)

def phase0LayoutList1 : List Instr := [
  .calc .mul R_2M R_TWO R_M,
  .calc .mul R_V R_FOUR R_M,
  .calc .add R_V R_V R_TWO,
  .calc .add R_DEG R_2M R_TWO,
  .calc .add R_OFF R_DEG R_V,
  .calc .add R_CUR R_OFF R_V
]

def phase0LayoutList2 : List Instr := [
  .calc .add R_CUR R_CUR R_ONE,
  .calc .add R_ADJ R_CUR R_V,
  .calc .add R_MARK R_ADJ R_2M,
  .calc .add R_HID R_MARK R_V,
  .calc .add R_MAT R_HID R_V,
  .const R_ACC 0
]

def phase0LayoutStmt : Stmt := .seq (sBlock phase0LayoutList1) (sBlock phase0LayoutList2)

/-- Compute `r = ceil(log2 m)` (smallest `r` with `m ≤ 2^r`), `k = (12 * r) / 25`, `Δ = 2^k`. -/
def phase0DeltaStmt : Stmt :=
  stmts [
    sBlock [
      .const R_I 0,
      .const R_T1 1
    ],
    .whileLT R_T1 R_M (sBlock [
      .calc .mul R_T1 R_T1 R_TWO,
      .calc .add R_I R_I R_ONE
    ]),
    sBlock [
      .calc .mul R_T2 R_12 R_I,
      .calc .div R_J R_T2 R_25,
      .const R_DELTA 1,
      .const R_T3 0
    ],
    .whileLT R_T3 R_J (sBlock [
      .calc .mul R_DELTA R_DELTA R_TWO,
      .calc .add R_T3 R_T3 R_ONE
    ])
  ]

lemma eval_phase0Init {M n : ℕ} {E : List (ℕ × ℕ)}
    (hM : 1000 * (E.length + 1) ^ 2 + 1000 < M)
    (st : State) (hmem : InputMemOk n E st.mem) :
    ∃ st', Eval M phase0InitStmt st st' 10 ∧
      ConstsOk M st' ∧ st'.reg R_M = E.length ∧ st'.mem = st.mem := by
  have h1 := eval_sBlock (M := M) phase0InitList1 (by decide) st
  set st1 := runStraight M phase0InitList1 st
  have h2 := eval_sBlock (M := M) phase0InitList2 (by decide) st1
  set st2 := runStraight M phase0InitList2 st1
  have hM25 : 25 < M := by nlinarith
  have hm_lt : ∀ k ≤ 25, k % M = k := fun k hk => Nat.mod_eq_of_lt (by omega)
  have hst1_0 : st1.reg R_ZERO = 0 := by simp [st1, phase0InitList1, runStraight]
  have hst1_1 : st1.reg R_ONE = 1 := by simp [st1, phase0InitList1, runStraight, hm_lt 1 (by omega)]
  have hst1_2 : st1.reg R_TWO = 2 := by simp [st1, phase0InitList1, runStraight, hm_lt 2 (by omega)]
  have hst1_4 : st1.reg R_FOUR = 4 := by simp [st1, phase0InitList1, runStraight, hm_lt 4 (by omega)]
  have hst1_9 : st1.reg R_NINE = 9 := by simp [st1, phase0InitList1, runStraight, hm_lt 9 (by omega)]
  have hst1_mem : st1.mem = st.mem := Eval.mem_unchanged h1 (by decide)
  have hM1 : wordOp M .sub 0 1 = M - 1 := by
    simp [wordOp, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
  have hmem1 : st1.mem 1 = E.length := by
    rw [hst1_mem, hmem 1 (by omega), inputData_getD_one]
  refine ⟨st2, Eval.seq h1 h2, ?_, ?_, (Eval.mem_unchanged h2 (by decide)).trans hst1_mem⟩
  · refine ⟨
      (Eval.reg_unchanged h2 (by decide)).trans hst1_0,
      (Eval.reg_unchanged h2 (by decide)).trans hst1_1,
      (Eval.reg_unchanged h2 (by decide)).trans hst1_2,
      (Eval.reg_unchanged h2 (by decide)).trans hst1_4,
      (Eval.reg_unchanged h2 (by decide)).trans hst1_9,
      by simp [st2, phase0InitList2, runStraight, hm_lt 12 (by omega)],
      by simp [st2, phase0InitList2, runStraight, hm_lt 25 (by omega)],
      by simp [st2, phase0InitList2, runStraight, hst1_0, hst1_1, hM1],
      by simp [st2, phase0InitList2, runStraight, hst1_0, hst1_1, hst1_2, hM1, wordOp]⟩
  · simp [st2, phase0InitList2, runStraight, hst1_1, hmem1]

lemma eval_phase0Layout {M : ℕ} {E : List (ℕ × ℕ)}
    (hM : 1000 * (E.length + 1) ^ 2 + 1000 < M)
    {st : State} (hc : ConstsOk M st) (hm : st.reg R_M = E.length) :
    ∃ st', Eval M phase0LayoutStmt st st' 12 ∧
      ConstsOk M st' ∧
      st'.reg R_M = E.length ∧ st'.reg R_V = Vof E.length ∧ st'.reg R_2M = 2 * E.length ∧
      st'.reg R_DEG = degBase E.length ∧ st'.reg R_OFF = offBase E.length ∧
      st'.reg R_CUR = curBase E.length ∧ st'.reg R_ADJ = adjBase E.length ∧
      st'.reg R_MARK = markBase E.length ∧ st'.reg R_HID = hidBase E.length ∧
      st'.reg R_MAT = matBase E.length ∧ st'.reg R_ACC = 0 ∧ st'.mem = st.mem := by
  have h1 := eval_sBlock (M := M) phase0LayoutList1 (by decide) st
  set st1 := runStraight M phase0LayoutList1 st
  have h2 := eval_sBlock (M := M) phase0LayoutList2 (by decide) st1
  set st2 := runStraight M phase0LayoutList2 st1
  have hall : Eval M phase0LayoutStmt st st2 12 := Eval.seq h1 h2
  have hlt1 : ∀ r < 11, st1.reg r = st.reg r := fun r hr => Eval.reg_unchanged_lt h1 (by decide) hr
  have hlt2 : ∀ r < 15, st2.reg r = st1.reg r := fun r hr => Eval.reg_unchanged_lt h2 (by decide) hr
  set m := E.length
  have hMlin : 100 * m + 100 < M := by nlinarith only [hM]
  have h2m : wordOp M .mul 2 m = 2 * m := wordOp_mul_eq (by omega)
  have h4m : wordOp M .mul 4 m = 4 * m := wordOp_mul_eq (by omega)
  have hv : wordOp M .add (4 * m) 2 = Vof m := wordOp_add_eq (by omega)
  have hdeg : wordOp M .add (2 * m) 2 = degBase m := wordOp_add_eq (by omega)
  have hoff : wordOp M .add (degBase m) (Vof m) = offBase m :=
    wordOp_add_eq (by simp only [degBase, Vof]; omega)
  have hcur1 : wordOp M .add (offBase m) (Vof m) = offBase m + Vof m :=
    wordOp_add_eq (by simp only [offBase, degBase, Vof]; omega)
  have hcur2 : wordOp M .add (offBase m + Vof m) 1 = curBase m := by
    rw [wordOp_add_eq (by simp only [offBase, degBase, Vof]; omega)]
    simp only [curBase]; omega
  have hadj : wordOp M .add (curBase m) (Vof m) = adjBase m :=
    wordOp_add_eq (by simp only [curBase, offBase, degBase, Vof]; omega)
  have hmark : wordOp M .add (adjBase m) (2 * m) = markBase m :=
    wordOp_add_eq (by simp only [adjBase, curBase, offBase, degBase, Vof]; omega)
  have hhid : wordOp M .add (markBase m) (Vof m) = hidBase m :=
    wordOp_add_eq (by simp only [markBase, adjBase, curBase, offBase, degBase, Vof]; omega)
  have hmat : wordOp M .add (hidBase m) (Vof m) = matBase m :=
    wordOp_add_eq (by simp only [hidBase, markBase, adjBase, curBase, offBase, degBase, Vof]; omega)
  have hs1_2m : st1.reg R_2M = 2 * m := by
    simp [st1, phase0LayoutList1, runStraight, hc.2.2.1, hm, m, h2m]
  have hs1_v : st1.reg R_V = Vof m := by
    simp [st1, phase0LayoutList1, runStraight, hc.2.2.1, hc.2.2.2.1, hm, m, h4m, hv]
  have hs1_deg : st1.reg R_DEG = degBase m := by
    simp [st1, phase0LayoutList1, runStraight, hc.2.2.1, hm, m, h2m, hdeg]
  have hs1_off : st1.reg R_OFF = offBase m := by
    simp [st1, phase0LayoutList1, runStraight, hc.2.2.1, hc.2.2.2.1, hm, m, h2m, h4m, hv, hdeg, hoff]
  have hs1_cur : st1.reg R_CUR = offBase m + Vof m := by
    simp [st1, phase0LayoutList1, runStraight, hc.2.2.1, hc.2.2.2.1, hm, m, h2m, h4m, hv, hdeg, hoff, hcur1]
  have hs1_1 : st1.reg R_ONE = 1 := (hlt1 R_ONE (by decide)).trans hc.2.1
  refine ⟨st2, hall,
    ⟨(hlt2 _ (by decide)).trans ((hlt1 _ (by decide)).trans hc.1),
     (hlt2 _ (by decide)).trans ((hlt1 _ (by decide)).trans hc.2.1),
     (hlt2 _ (by decide)).trans ((hlt1 _ (by decide)).trans hc.2.2.1),
     (hlt2 _ (by decide)).trans ((hlt1 _ (by decide)).trans hc.2.2.2.1),
     (hlt2 _ (by decide)).trans ((hlt1 _ (by decide)).trans hc.2.2.2.2.1),
     (hlt2 _ (by decide)).trans ((hlt1 _ (by decide)).trans hc.2.2.2.2.2.1),
     (hlt2 _ (by decide)).trans ((hlt1 _ (by decide)).trans hc.2.2.2.2.2.2.1),
     (hlt2 _ (by decide)).trans ((hlt1 _ (by decide)).trans hc.2.2.2.2.2.2.2.1),
     (hlt2 _ (by decide)).trans ((hlt1 _ (by decide)).trans hc.2.2.2.2.2.2.2.2)⟩,
    (hlt2 _ (by decide)).trans ((hlt1 _ (by decide)).trans hm),
    (hlt2 _ (by decide)).trans hs1_v,
    (hlt2 _ (by decide)).trans hs1_2m,
    (hlt2 _ (by decide)).trans hs1_deg,
    (hlt2 _ (by decide)).trans hs1_off,
    by simp [st2, phase0LayoutList2, runStraight, hs1_cur, hs1_1, hcur2],
    by simp [st2, phase0LayoutList2, runStraight, hs1_cur, hs1_1, hs1_v, hcur2, hadj],
    by simp [st2, phase0LayoutList2, runStraight, hs1_cur, hs1_1, hs1_v, hs1_2m, hcur2, hadj, hmark],
    by simp [st2, phase0LayoutList2, runStraight, hs1_cur, hs1_1, hs1_v, hs1_2m, hcur2, hadj, hmark, hhid],
    by simp [st2, phase0LayoutList2, runStraight, hs1_cur, hs1_1, hs1_v, hs1_2m, hcur2, hadj, hmark, hhid, hmat],
    by simp [st2, phase0LayoutList2, runStraight],
    (Eval.mem_unchanged h2 (by decide)).trans (Eval.mem_unchanged h1 (by decide))⟩

/-- Generic power-of-2 doubling loop: `while reg rPow < reg rLim do (rPow *= 2; rCnt += 1)`. -/
lemma eval_pow2_loop {M rPow rLim rTwo rCnt rOne : ℕ}
    (h_ne1 : rPow ≠ rLim) (h_ne2 : rPow ≠ rTwo) (h_ne3 : rPow ≠ rCnt) (h_ne4 : rPow ≠ rOne)
    (h_ne5 : rCnt ≠ rLim) (h_ne6 : rCnt ≠ rTwo) (h_ne7 : rCnt ≠ rOne)
    {lim : ℕ} (hlim_pos : 0 < lim) (hM : 2 * lim < M)
    {st : State} (hp0 : st.reg rPow = 1) (hc0 : st.reg rCnt = 0)
    (hl : st.reg rLim = lim) (htwo : st.reg rTwo = 2) (hone : st.reg rOne = 1) :
    ∃ r st' t, Eval M (.whileLT rPow rLim (sBlock [
        .calc .mul rPow rPow rTwo,
        .calc .add rCnt rCnt rOne])) st st' t ∧
      lim ≤ 2 ^ r ∧ 2 ^ r ≤ 2 * lim ∧ r ≤ lim ∧ t ≤ 4 * r + 2 ∧
      st'.reg rPow = 2 ^ r ∧ st'.reg rCnt = r ∧
      st'.mem = st.mem ∧
      (∀ reg, reg ≠ rPow → reg ≠ rCnt → st'.reg reg = st.reg reg) := by
  suffices ∀ fuel (c : ℕ) (s : State),
      s.reg rPow = 2 ^ c → s.reg rCnt = c → s.reg rLim = lim →
      s.reg rTwo = 2 → s.reg rOne = 1 →
      (c = 0 ∨ 2 ^ c < 2 * lim) → 2 ^ c + fuel ≥ lim →
      ∃ r s' t, Eval M (.whileLT rPow rLim (sBlock [
          .calc .mul rPow rPow rTwo,
          .calc .add rCnt rCnt rOne])) s s' t ∧
        lim ≤ 2 ^ r ∧ 2 ^ r ≤ 2 * lim ∧ r ≤ lim ∧ t ≤ 4 * (r - c) + 2 ∧
        s'.reg rPow = 2 ^ r ∧ s'.reg rCnt = r ∧
        s'.mem = s.mem ∧
        (∀ reg, reg ≠ rPow → reg ≠ rCnt → s'.reg reg = s.reg reg) by
    obtain ⟨r, st', t, hev, h1, h2, h3, ht, hp, hc, hmem, hfr⟩ :=
      this lim 0 st (by simpa using hp0) hc0 hl htwo hone (Or.inl rfl) (by omega)
    exact ⟨r, st', t, hev, h1, h2, h3, by simpa using ht, hp, hc, hmem, hfr⟩
  intro fuel
  induction fuel with
  | zero =>
      intro c s hp hc hlm ht2 h1 hor hge
      have hle : lim ≤ 2 ^ c := by omega
      have h2le : 2 ^ c ≤ 2 * lim := by
        rcases hor with rfl | h
        · omega
        · omega
      have hcle : c ≤ lim := by
        have hlt : c < 2 ^ c := Nat.lt_two_pow_self
        have : c ≤ 2 ^ c - 1 := by omega
        rcases hor with rfl | h
        · omega
        · have : c < 2 * lim := by omega
          by_cases hc1 : c ≤ lim
          · exact hc1
          · have h2c : 2 ^ (lim + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) (by omega)
            have : 2 * lim < 2 ^ (lim + 1) := by
              rw [pow_succ']
              have := Nat.lt_two_pow_self (n := lim)
              omega
            omega
      refine ⟨c, s, 2, Eval.whileLT_false (by rw [hp, hlm]; omega),
        hle, h2le, hcle, by omega, hp, hc, rfl, fun _ _ _ => rfl⟩
  | succ fuel ih =>
      intro c s hp hc hlm ht2 h1 hor hge
      by_cases hlt : 2 ^ c < lim
      · have hbody := eval_sBlock (M := M) [
            .calc .mul rPow rPow rTwo,
            .calc .add rCnt rCnt rOne] (by simp [isStraight]) s
        set s1 := runStraight M [.calc .mul rPow rPow rTwo, .calc .add rCnt rCnt rOne] s
        have hmul_lt : 2 ^ c * 2 < M := by omega
        have hpow_pos : 1 ≤ 2 ^ c := Nat.one_le_two_pow
        have hc_lt : c + 1 < M := by
          have : c < 2 ^ c := Nat.lt_two_pow_self
          omega
        have hp1 : s1.reg rPow = 2 ^ (c + 1) := by
          simp [s1, runStraight, h_ne3, hp, ht2, wordOp_mul_eq hmul_lt, pow_succ]
        have hc1 : s1.reg rCnt = c + 1 := by
          simp [s1, runStraight, h_ne3.symm, h_ne4.symm, hc, h1, wordOp_add_eq hc_lt]
        have hfr1 : ∀ reg, reg ≠ rPow → reg ≠ rCnt → s1.reg reg = s.reg reg := by
          intro reg hr1 hr2
          simp [s1, runStraight, hr1, hr2]
        have hge' : 2 ^ (c + 1) + fuel ≥ lim := by
          rw [pow_succ]; omega
        obtain ⟨r, s2, t2, hw, hlim1, hlim2, hrle, ht2', hp2, hc2, hmem2, hfr2⟩ :=
          ih (c + 1) s1 hp1 hc1
            ((hfr1 rLim h_ne1.symm h_ne5.symm).trans hlm)
            ((hfr1 rTwo h_ne2.symm h_ne6.symm).trans ht2)
            ((hfr1 rOne h_ne4.symm h_ne7.symm).trans h1)
            (Or.inr (by rw [pow_succ]; omega)) hge'
        have hcr : c + 1 ≤ r := by
          by_contra hcon
          have : r ≤ c := by omega
          have : 2 ^ r ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) this
          omega
        refine ⟨r, s2, 1 + 2 + 1 + t2,
          Eval.whileLT_true (by rw [hp, hlm]; exact hlt) hbody hw,
          hlim1, hlim2, hrle, by omega, hp2, hc2, hmem2, fun reg hr1 hr2 =>
            (hfr2 reg hr1 hr2).trans (hfr1 reg hr1 hr2)⟩
      · have hle : lim ≤ 2 ^ c := by omega
        have h2le : 2 ^ c ≤ 2 * lim := by
          rcases hor with rfl | h <;> omega
        have hcle : c ≤ lim := by
          rcases hor with rfl | h
          · omega
          · by_cases hc1 : c ≤ lim
            · exact hc1
            · have h2c : 2 ^ (lim + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) (by omega)
              have : 2 * lim < 2 ^ (lim + 1) := by
                rw [pow_succ']
                have := Nat.lt_two_pow_self (n := lim)
                omega
              omega
        refine ⟨c, s, 2, Eval.whileLT_false (by rw [hp, hlm]; omega),
          hle, h2le, hcle, by omega, hp, hc, rfl, fun _ _ _ => rfl⟩

lemma eval_phase0Delta {M : ℕ} {E : List (ℕ × ℕ)} (hm_pos : 0 < E.length)
    (hM : 1000 * (E.length + 1) ^ 2 + 1000 < M)
    {st : State} (hc : ConstsOk M st)
    (hm : st.reg R_M = E.length) :
    ∃ r st' t, Eval M phase0DeltaStmt st st' t ∧
      E.length ≤ 2 ^ r ∧ 2 ^ r ≤ 2 * E.length ∧ r ≤ E.length ∧
      st'.reg R_DELTA = 2 ^ ((12 * r) / 25) ∧
      t ≤ 8 * E.length + 20 ∧
      st'.mem = st.mem ∧
      (∀ reg, reg < 30 → reg ≠ R_DELTA → st'.reg reg = st.reg reg) := by
  obtain ⟨h0, h1, h2, h4, h9, h12, h25, hm1, hhm⟩ := hc
  -- Step 1: init r = 0, pow = 1
  have hinit := eval_sBlock (M := M) [.const R_I 0, .const R_T1 1] (by decide) st
  set st1 := runStraight M [.const R_I 0, .const R_T1 1] st
  have hst1_pres : ∀ reg, reg ≠ R_I → reg ≠ R_T1 → st1.reg reg = st.reg reg := by
    intro reg hr1 hr2
    simp [st1, runStraight, hr1, hr2]
  have hst1_i : st1.reg R_I = 0 := by simp [st1, runStraight]
  have hMlin : 100 * E.length + 100 < M := by nlinarith only [hM]
  have hst1_t1 : st1.reg R_T1 = 1 := by simp [st1, runStraight, Nat.mod_eq_of_lt (by omega : 1 < M)]
  -- Step 2: doubling loop for r
  obtain ⟨r, st2, t1, hw1, hr1, hr2, hrle, ht1, _, hst2_i, hst2_mem, hst2_fr⟩ :=
    eval_pow2_loop (M := M) (rPow := R_T1) (rLim := R_M) (rTwo := R_TWO) (rCnt := R_I) (rOne := R_ONE)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hm_pos (by omega) hst1_t1 hst1_i
      ((hst1_pres R_M (by decide) (by decide)).trans hm)
      ((hst1_pres R_TWO (by decide) (by decide)).trans h2)
      ((hst1_pres R_ONE (by decide) (by decide)).trans h1)
  -- Step 3: compute k = (12 * r) / 25, init delta = 1, t3 = 0
  have hmid := eval_sBlock (M := M) [
      .calc .mul R_T2 R_12 R_I,
      .calc .div R_J R_T2 R_25,
      .const R_DELTA 1,
      .const R_T3 0] (by decide) st2
  set st3 := runStraight M [
      .calc .mul R_T2 R_12 R_I,
      .calc .div R_J R_T2 R_25,
      .const R_DELTA 1,
      .const R_T3 0] st2
  set k := (12 * r) / 25
  have h12r_lt : 12 * r < M := by omega
  have hk_le_r : k ≤ r := by omega
  have hst2_12 : st2.reg R_12 = 12 := (hst2_fr R_12 (by decide) (by decide)).trans ((hst1_pres R_12 (by decide) (by decide)).trans h12)
  have hst2_25 : st2.reg R_25 = 25 := (hst2_fr R_25 (by decide) (by decide)).trans ((hst1_pres R_25 (by decide) (by decide)).trans h25)
  have hst3_j : st3.reg R_J = k := by
    simp [st3, runStraight, hst2_12, hst2_25, hst2_i, wordOp, Nat.mod_eq_of_lt h12r_lt, k]
  have hst3_d : st3.reg R_DELTA = 1 := by
    simp [st3, runStraight, Nat.mod_eq_of_lt (by omega : 1 < M)]
  have hst3_t3 : st3.reg R_T3 = 0 := by
    simp [st3, runStraight]
  have hst3_one : st3.reg R_ONE = 1 :=
    (Eval.reg_unchanged hmid (by decide)).trans
      ((hst2_fr R_ONE (by decide) (by decide)).trans ((hst1_pres R_ONE (by decide) (by decide)).trans h1))
  have hst3_two : st3.reg R_TWO = 2 :=
    (Eval.reg_unchanged hmid (by decide)).trans
      ((hst2_fr R_TWO (by decide) (by decide)).trans ((hst1_pres R_TWO (by decide) (by decide)).trans h2))
  -- Step 4: compute delta = 2^k via while loop
  have hpowk_lt : 2 ^ k < M := by
    have h1 : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hk_le_r
    omega
  have hw2_ex : ∃ st4 t2, Eval M (.whileLT R_T3 R_J (sBlock [
      .calc .mul R_DELTA R_DELTA R_TWO,
      .calc .add R_T3 R_T3 R_ONE])) st3 st4 t2 ∧
      t2 ≤ 4 * k + 2 ∧ st4.reg R_DELTA = 2 ^ k ∧ st4.mem = st3.mem ∧
      (∀ reg, reg ≠ R_DELTA → reg ≠ R_T3 → st4.reg reg = st3.reg reg) := by
    suffices ∀ d (c : ℕ) (s : State),
        c + d = k → s.reg R_T3 = c → s.reg R_J = k → s.reg R_DELTA = 2 ^ c →
        s.reg R_TWO = 2 → s.reg R_ONE = 1 →
        ∃ s' t, Eval M (.whileLT R_T3 R_J (sBlock [
            .calc .mul R_DELTA R_DELTA R_TWO,
            .calc .add R_T3 R_T3 R_ONE])) s s' t ∧
          t ≤ 4 * d + 2 ∧ s'.reg R_DELTA = 2 ^ k ∧ s'.mem = s.mem ∧
          (∀ reg, reg ≠ R_DELTA → reg ≠ R_T3 → s'.reg reg = s.reg reg) by
      exact this k 0 st3 (by omega) hst3_t3 hst3_j (by simpa using hst3_d) hst3_two hst3_one
    intro d
    induction d with
    | zero =>
        intro c s hcd hc hj hd _ _
        have hck : c = k := by omega
        subst hck
        exact ⟨s, 2, Eval.whileLT_false (by rw [hc, hj]; omega), by omega, hd, rfl, fun _ _ _ => rfl⟩
    | succ d ih =>
        intro c s hcd hc hj hd htw ho
        have hbody := eval_sBlock (M := M) [
            .calc .mul R_DELTA R_DELTA R_TWO,
            .calc .add R_T3 R_T3 R_ONE] (by decide) s
        set s1 := runStraight M [.calc .mul R_DELTA R_DELTA R_TWO, .calc .add R_T3 R_T3 R_ONE] s
        have h2c1 : 2 ^ (c + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have hmul_lt : 2 ^ c * 2 < M := by rw [← pow_succ]; omega
        have hc1_lt : c + 1 < M := by omega
        have hd1 : s1.reg R_DELTA = 2 ^ (c + 1) := by
          simp [s1, runStraight, hd, htw, wordOp_mul_eq hmul_lt, pow_succ]
        have hc1 : s1.reg R_T3 = c + 1 := by
          simp [s1, runStraight, hc, ho, wordOp_add_eq hc1_lt]
        have hfr1 : ∀ reg, reg ≠ R_DELTA → reg ≠ R_T3 → s1.reg reg = s.reg reg := by
          intro reg hr1 hr2
          simp [s1, runStraight, hr1, hr2]
        obtain ⟨s2, t2, hw, ht2, hd2, hmem2, hfr2⟩ :=
          ih (c + 1) s1 (by omega) hc1
            ((hfr1 R_J (by decide) (by decide)).trans hj) hd1
            ((hfr1 R_TWO (by decide) (by decide)).trans htw)
            ((hfr1 R_ONE (by decide) (by decide)).trans ho)
        refine ⟨s2, 1 + 2 + 1 + t2, Eval.whileLT_true (by rw [hc, hj]; omega) hbody hw,
          by omega, hd2, hmem2, fun reg hr1 hr2 => (hfr2 reg hr1 hr2).trans (hfr1 reg hr1 hr2)⟩
  obtain ⟨st4, t2, hw2, ht2, hst4_d, hst4_mem, hst4_fr⟩ := hw2_ex
  have hall : Eval M phase0DeltaStmt st st4 (2 + (t1 + (4 + t2))) :=
    Eval.seq hinit (Eval.seq hw1 (Eval.seq hmid hw2))
  refine ⟨r, st4, 2 + (t1 + (4 + t2)), hall, hr1, hr2, hrle, hst4_d, by omega, ?_, ?_⟩
  · rw [hst4_mem]; simp [st3, runStraight, hst2_mem, st1]
  · intro reg hreg hne
    have hne1 : reg ≠ R_I := by dsimp only [R_I]; omega
    have hne2 : reg ≠ R_T1 := by dsimp only [R_T1]; omega
    have hne3 : reg ≠ R_T2 := by dsimp only [R_T2]; omega
    have hne4 : reg ≠ R_J := by dsimp only [R_J]; omega
    have hne5 : reg ≠ R_T3 := by dsimp only [R_T3]; omega
    rw [hst4_fr reg hne hne5]
    have hmid_pres : st3.reg reg = st2.reg reg := by
      simp [st3, runStraight, hne3, hne4, hne, hne5]
    rw [hmid_pres, hst2_fr reg hne2 hne1, hst1_pres reg hne1 hne2]

/-! ### Phase 1: Build Undirected CSR Graph (`deg`, `off`, `adj`) -/

def loadEdgeList : List Instr := [
  .calc .mul R_T1 R_I R_TWO,
  .calc .add R_T2 R_T1 R_TWO,
  .load R_U R_T2,
  .calc .add R_T2 R_T2 R_ONE,
  .load R_W R_T2
]

def loadEdgeStmt : Stmt := sBlock loadEdgeList

def incMemList (rBase rIdx : ℕ) : List Instr := [
  .calc .add R_T3 rBase rIdx,
  .load R_T4 R_T3,
  .calc .add R_T4 R_T4 R_ONE,
  .store R_T3 R_T4
]

def incMemStmt (rBase rIdx : ℕ) : Stmt := sBlock (incMemList rBase rIdx)

def pushAdjList (rSrc rDst : ℕ) : List Instr := [
  .calc .add R_T3 R_CUR rSrc,
  .load R_T4 R_T3,
  .calc .add R_T5 R_ADJ R_T4,
  .store R_T5 rDst,
  .calc .add R_T4 R_T4 R_ONE,
  .store R_T3 R_T4
]

def pushAdjStmt (rSrc rDst : ℕ) : Stmt := sBlock (pushAdjList rSrc rDst)

def pass1Body : Stmt := stmts [loadEdgeStmt, incMemStmt R_DEG R_U, incMemStmt R_DEG R_W]

def prefixList : List Instr := [
  .calc .add R_T1 R_OFF R_I,
  .store R_T1 R_SUM,
  .calc .add R_T2 R_CUR R_I,
  .store R_T2 R_SUM,
  .calc .add R_T3 R_DEG R_I,
  .load R_T4 R_T3,
  .calc .add R_SUM R_SUM R_T4
]

def prefixBody : Stmt := sBlock prefixList

def pass2Body : Stmt := stmts [loadEdgeStmt, pushAdjStmt R_U R_W, pushAdjStmt R_W R_U]

def phase1CSRStmt : Stmt :=
  stmts [
    sConst R_I 0,
    whileInc R_I R_M R_ONE pass1Body,
    sBlock [.const R_I 0, .const R_SUM 0],
    whileInc R_I R_V R_ONE prefixBody,
    sBlock [.calc .add R_T1 R_OFF R_V, .store R_T1 R_SUM, .const R_I 0],
    whileInc R_I R_M R_ONE pass2Body
  ]

lemma eval_loadEdge {M n : ℕ} {E : List (ℕ × ℕ)} {i : ℕ} (hi : i < E.length)
    (hM : 2 * E.length + 2 < M)
    {st : State} (hin : InputMemOk n E st.mem)
    (h1 : st.reg R_ONE = 1) (h2 : st.reg R_TWO = 2) (hri : st.reg R_I = i) :
    ∃ st', Eval M loadEdgeStmt st st' 5 ∧
      st'.reg R_U = E[i].1 ∧ st'.reg R_W = E[i].2 ∧
      st'.mem = st.mem ∧
      (∀ r < 32, st'.reg r = st.reg r) := by
  have hev := eval_sBlock (M := M) loadEdgeList (by decide) st
  set st' := runStraight M loadEdgeList st
  have hm1 : wordOp M .mul i 2 = 2 * i := by rw [wordOp_mul_eq (by omega)]; ring
  have hm2 : wordOp M .add (2 * i) 2 = 2 + 2 * i := by rw [wordOp_add_eq (by omega)]; ring
  have hm3 : wordOp M .add (2 + 2 * i) 1 = 2 + 2 * i + 1 := wordOp_add_eq (by omega)
  have ha1 : st.mem (2 + 2 * i) = E[i].1 := by
    rw [hin (2 + 2 * i) (by omega)]; exact (inputData_getD_edge n E i hi).1
  have ha2 : st.mem (2 + 2 * i + 1) = E[i].2 := by
    rw [hin (2 + 2 * i + 1) (by omega)]; exact (inputData_getD_edge n E i hi).2
  refine ⟨st', hev, ?_, ?_, Eval.mem_unchanged hev (by decide),
    fun r hr => Eval.reg_unchanged_lt hev (by decide) hr⟩
  · simp [st', loadEdgeList, runStraight, h2, hri, hm1, hm2, ha1]
  · simp [st', loadEdgeList, runStraight, h1, h2, hri, hm1, hm2, hm3, ha2]

lemma eval_incMem {M rBase rIdx : ℕ}
    (hb_lt : rBase < 34) (hi_lt : rIdx < 34)
    {st : State} (h1 : st.reg R_ONE = 1)
    (haddr_lt : st.reg rBase + st.reg rIdx < M)
    (hval_lt : st.mem (st.reg rBase + st.reg rIdx) + 1 < M) :
    ∃ st', Eval M (incMemStmt rBase rIdx) st st' 4 ∧
      st'.mem = Function.update st.mem (st.reg rBase + st.reg rIdx)
        (st.mem (st.reg rBase + st.reg rIdx) + 1) ∧
      (∀ r < 34, st'.reg r = st.reg r) := by
  have hev := eval_sBlock (M := M) (incMemList rBase rIdx) (by simp [incMemList, isStraight]) st
  set st' := runStraight M (incMemList rBase rIdx) st
  have hreg : ∀ r < 34, st'.reg r = st.reg r := by
    intro r hr
    apply Eval.reg_unchanged_lt hev _ hr
    simp [incMemStmt, incMemList, sBlock, Stmt.writesRegLt, R_T3, R_T4]
  have ha : wordOp M .add (st.reg rBase) (st.reg rIdx) = st.reg rBase + st.reg rIdx :=
    wordOp_add_eq haddr_lt
  have hv : wordOp M .add (st.mem (st.reg rBase + st.reg rIdx)) 1 =
      st.mem (st.reg rBase + st.reg rIdx) + 1 := wordOp_add_eq hval_lt
  refine ⟨st', hev, ?_, hreg⟩
  simp [st', incMemList, runStraight, h1, ha, hv]

lemma eval_pushAdj {M rSrc rDst : ℕ}
    (hs_lt : rSrc < 34) (hd_lt : rDst < 34)
    {st : State} (h1 : st.reg R_ONE = 1)
    (hc_addr : st.reg R_CUR + st.reg rSrc < M)
    (hpos_addr : st.reg R_ADJ + st.mem (st.reg R_CUR + st.reg rSrc) < M)
    (hpos_inc : st.mem (st.reg R_CUR + st.reg rSrc) + 1 < M) :
    ∃ st', Eval M (pushAdjStmt rSrc rDst) st st' 6 ∧
      st'.mem = Function.update
        (Function.update st.mem (st.reg R_ADJ + st.mem (st.reg R_CUR + st.reg rSrc)) (st.reg rDst))
        (st.reg R_CUR + st.reg rSrc) (st.mem (st.reg R_CUR + st.reg rSrc) + 1) ∧
      (∀ r < 34, st'.reg r = st.reg r) := by
  have hev := eval_sBlock (M := M) (pushAdjList rSrc rDst) (by simp [pushAdjList, isStraight]) st
  set st' := runStraight M (pushAdjList rSrc rDst) st
  have hreg : ∀ r < 34, st'.reg r = st.reg r := by
    intro r hr
    apply Eval.reg_unchanged_lt hev _ hr
    simp [pushAdjStmt, pushAdjList, sBlock, Stmt.writesRegLt, R_T3, R_T4, R_T5]
  have hca : wordOp M .add (st.reg R_CUR) (st.reg rSrc) = st.reg R_CUR + st.reg rSrc :=
    wordOp_add_eq hc_addr
  have hpa : wordOp M .add (st.reg R_ADJ) (st.mem (st.reg R_CUR + st.reg rSrc)) =
      st.reg R_ADJ + st.mem (st.reg R_CUR + st.reg rSrc) := wordOp_add_eq hpos_addr
  have hpi : wordOp M .add (st.mem (st.reg R_CUR + st.reg rSrc)) 1 =
      st.mem (st.reg R_CUR + st.reg rSrc) + 1 := wordOp_add_eq hpos_inc
  have hne_d1 : rDst ≠ R_T3 := by dsimp only [R_T3]; omega
  have hne_d2 : rDst ≠ R_T4 := by dsimp only [R_T4]; omega
  have hne_d3 : rDst ≠ R_T5 := by dsimp only [R_T5]; omega
  refine ⟨st', hev, ?_, hreg⟩
  simp [st', pushAdjList, runStraight, h1, hca, hpa, hpi, hne_d1, hne_d2, hne_d3]

lemma degE_take_succ (E : List (ℕ × ℕ)) (i : ℕ) (hi : i < E.length) (v : ℕ)
    (huv : E[i].1 ≠ E[i].2) :
    degE (E.take (i + 1)) v =
      degE (E.take i) v + (if E[i].1 = v then 1 else 0) + (if E[i].2 = v then 1 else 0) := by
  have htake : E.take (i + 1) = E.take i ++ [E[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
  rw [degE, htake, nbrs_append, List.length_append]
  change degE (E.take i) v + (nbrs [E[i]] v).length = _
  simp only [nbrs, List.filterMap_cons, List.filterMap_nil]
  by_cases h1 : E[i].1 = v
  · have h2 : E[i].2 ≠ v := by omega
    simp [h1, h2]
  · by_cases h2 : E[i].2 = v
    · simp [h1, h2]
    · simp [h1, h2]

lemma nbrs_take_succ (E : List (ℕ × ℕ)) (i : ℕ) (hi : i < E.length) (v : ℕ) :
    nbrs (E.take (i + 1)) v =
      nbrs (E.take i) v ++
        (if E[i].1 = v then [E[i].2] else if E[i].2 = v then [E[i].1] else []) := by
  have htake : E.take (i + 1) = E.take i ++ [E[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
  rw [htake, nbrs_append]
  congr 1
  simp only [nbrs, List.filterMap_cons, List.filterMap_nil]
  by_cases h1 : E[i].1 = v
  · simp [h1]
  · by_cases h2 : E[i].2 = v
    · simp [h1, h2]
    · simp [h1, h2]

lemma eval_phase1CSR {M n : ℕ} {E : List (ℕ × ℕ)} (hE : ValidEdges E) (Δ : ℕ)
    (hM : 1000 * (E.length + 1) ^ 2 + 1000 < M)
    {st : State} (hc : ConstsOk M st) (hl : LayoutOk E Δ st)
    (hin : InputMemOk n E st.mem)
    (hzero : ∀ a ≥ degBase E.length, st.mem a = 0) :
    ∃ st' t, Eval M phase1CSRStmt st st' t ∧
      t ≤ 80 * E.length + 60 ∧
      ConstsOk M st' ∧ LayoutOk E Δ st' ∧ InputMemOk n E st'.mem ∧
      CSROk E st'.mem ∧
      (∀ a ≥ markBase E.length, st'.mem a = 0) ∧
      (∀ reg, reg < 30 → st'.reg reg = st.reg reg) := by
  set m := E.length
  set V := Vof m
  have hMlin : 100 * m + 100 < M := by nlinarith
  have hpres_reg : ∀ {s1 s2 t}, Eval M phase1CSRStmt s1 s2 t →
      ∀ reg, reg < 30 → s2.reg reg = s1.reg reg :=
    fun hev reg hreg => Eval.reg_unchanged_lt hev (by decide) hreg
  -- 1. Init I = 0
  have hi0 := Eval.const (M := M) R_I 0 st
  set st1 : State := { st with reg := Function.update st.reg R_I (0 % M) }
  have hst1_reg : ∀ r < 30, st1.reg r = st.reg r :=
    fun r hr => Eval.reg_unchanged_lt hi0 (by decide) hr
  have hst1_i : st1.reg R_I = 0 := by simp [st1]
  have hst1_c : ConstsOk M st1 := by
    refine ⟨(hst1_reg _ (by decide)).trans hc.1, (hst1_reg _ (by decide)).trans hc.2.1,
      (hst1_reg _ (by decide)).trans hc.2.2.1, (hst1_reg _ (by decide)).trans hc.2.2.2.1,
      (hst1_reg _ (by decide)).trans hc.2.2.2.2.1, (hst1_reg _ (by decide)).trans hc.2.2.2.2.2.1,
      (hst1_reg _ (by decide)).trans hc.2.2.2.2.2.2.1, (hst1_reg _ (by decide)).trans hc.2.2.2.2.2.2.2.1,
      (hst1_reg _ (by decide)).trans hc.2.2.2.2.2.2.2.2⟩
  have hst1_l : LayoutOk E Δ st1 := by
    refine ⟨(hst1_reg _ (by decide)).trans hl.1, (hst1_reg _ (by decide)).trans hl.2.1,
      (hst1_reg _ (by decide)).trans hl.2.2.1, (hst1_reg _ (by decide)).trans hl.2.2.2.1,
      (hst1_reg _ (by decide)).trans hl.2.2.2.2.1, (hst1_reg _ (by decide)).trans hl.2.2.2.2.2.1,
      (hst1_reg _ (by decide)).trans hl.2.2.2.2.2.2.1, (hst1_reg _ (by decide)).trans hl.2.2.2.2.2.2.2.1,
      (hst1_reg _ (by decide)).trans hl.2.2.2.2.2.2.2.2.1, (hst1_reg _ (by decide)).trans hl.2.2.2.2.2.2.2.2.2.1,
      (hst1_reg _ (by decide)).trans hl.2.2.2.2.2.2.2.2.2.2⟩
  -- 2. Pass 1: count degrees into degBase .. degBase + V - 1
  let Inv1 (i : ℕ) (s : State) : Prop :=
    ConstsOk M s ∧ LayoutOk E Δ s ∧ InputMemOk n E s.mem ∧
    (∀ v < V, s.mem (degBase m + v) = degE (E.take i) v) ∧
    (∀ a ≥ offBase m, s.mem a = 0)
  have hp1_res := eval_whileInc (M := M) (idx := R_I) (stop := R_M) (rOne := R_ONE)
    (body := pass1Body) Inv1 (fun _ => 13) (by decide) (by decide) (by
      intro i s ⟨sc, sl, sin, sdeg, szero⟩ si sone hilt _
      have him : i < m := by rw [sl.1] at hilt; exact hilt
      have he_mem := hE.2 E[i] (List.getElem_mem him)
      set u := E[i].1
      set w := E[i].2
      have huV : u < V := by simp only [V, Vof]; omega
      have hwV : w < V := by simp only [V, Vof]; omega
      have huw : u ≠ w := by omega
      have hdeg_le_u : degE (E.take i) u ≤ i :=
        le_trans (List.length_filterMap_le ..) (List.length_take_le ..)
      have hdeg_le_w : degE (E.take i) w ≤ i :=
        le_trans (List.length_filterMap_le ..) (List.length_take_le ..)
      obtain ⟨s1, he1, hs1_u, hs1_w, hs1_mem, hs1_reg⟩ :=
        eval_loadEdge (M := M) him (by omega) sin sc.2.1 sc.2.2.1 si
      have hs1_deg : s1.reg R_DEG = degBase m := (hs1_reg R_DEG (by decide)).trans sl.2.2.2.1
      have hs1_one : s1.reg R_ONE = 1 := (hs1_reg R_ONE (by decide)).trans sc.2.1
      obtain ⟨s2, he2, hs2_mem, hs2_reg⟩ :=
        eval_incMem (M := M) (rBase := R_DEG) (rIdx := R_U) (by decide) (by decide) hs1_one
          (by rw [hs1_deg, hs1_u]; simp only [degBase]; omega)
          (by rw [hs1_deg, hs1_u, hs1_mem, sdeg u huV]; omega)
      have hs2_deg : s2.reg R_DEG = degBase m := (hs2_reg R_DEG (by decide)).trans hs1_deg
      have hs2_w : s2.reg R_W = w := (hs2_reg R_W (by decide)).trans hs1_w
      have hs2_one : s2.reg R_ONE = 1 := (hs2_reg R_ONE (by decide)).trans hs1_one
      have hne_uw : degBase m + w ≠ degBase m + u := by omega
      have hs2_mem_w : s2.mem (degBase m + w) = degE (E.take i) w := by
        rw [hs2_mem, hs1_deg, hs1_u, hs1_mem, Function.update_of_ne hne_uw, sdeg w hwV]
      obtain ⟨s3, he3, hs3_mem, hs3_reg⟩ :=
        eval_incMem (M := M) (rBase := R_DEG) (rIdx := R_W) (by decide) (by decide) hs2_one
          (by rw [hs2_deg, hs2_w]; simp only [degBase]; omega)
          (by rw [hs2_deg, hs2_w, hs2_mem_w]; omega)
      have hbody : Eval M pass1Body s s3 13 := Eval.seq he1 (Eval.seq he2 he3)
      have hs3_lt : ∀ r < 32, s3.reg r = s.reg r :=
        fun r hr => ((hs3_reg r (by omega)).trans (hs2_reg r (by omega))).trans (hs1_reg r hr)
      have hmem_s3 : s3.mem =
          Function.update (Function.update s.mem (degBase m + u) (degE (E.take i) u + 1))
            (degBase m + w) (degE (E.take i) w + 1) := by
        rw [hs3_mem, hs2_deg, hs2_w, hs2_mem_w, hs2_mem, hs1_deg, hs1_u, hs1_mem, sdeg u huV]
      refine ⟨s3, 13, hbody, le_refl _, (hs3_lt R_I (by decide)).trans si,
        hs3_lt R_M (by decide), (hs3_lt R_ONE (by decide)).trans sone, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact sc.of_reg_eq (fun r hr => by
          simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs3_lt r (by omega)])
      · exact sl.of_reg_eq (fun r hr => by
          simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs3_lt r (by omega)])
      · intro a ha
        rw [hmem_s3, Function.update_of_ne (by simp only [degBase]; omega),
            Function.update_of_ne (by simp only [degBase]; omega)]
        exact sin a ha
      · intro v hv
        rw [hmem_s3, degE_take_succ E i him v huw]
        by_cases hvw : w = v
        · subst hvw; simp [u, w, huw]
        · rw [Function.update_of_ne (by omega)]
          by_cases hvu : u = v
          · subst hvu; simp [u, w, hvw]
          · rw [Function.update_of_ne (by omega)]; simp [u, w, hvu, hvw, sdeg v hv]
      · intro a ha
        rw [hmem_s3, Function.update_of_ne (by simp only [offBase, degBase, V, Vof] at *; omega),
            Function.update_of_ne (by simp only [offBase, degBase, V, Vof] at *; omega)]
        exact szero a ha)
    (lo := 0) (hi := m) (st := st1) (Nat.zero_le _) (by omega) hst1_i hst1_l.1 hst1_c.2.1
    ⟨hst1_c, hst1_l, hin, fun v _ => by
       have hz := hzero (degBase m + v) (by omega)
       simpa [degE, nbrs] using hz,
     fun a ha => hzero a (by simp only [offBase, degBase, Vof] at *; omega)⟩
  obtain ⟨st2, t1, hev1, ht1, _, _, _, ⟨c2, l2, in2, deg2, zero2⟩⟩ := hp1_res
  have hdeg2 : ∀ v < V, st2.mem (degBase m + v) = degE E v := by
    intro v hv
    have h := deg2 v hv
    simpa only [m, List.take_length] using h
  -- 3. Init I = 0, SUM = 0
  have hpre_init := eval_sBlock (M := M) [.const R_I 0, .const R_SUM 0] (by decide) st2
  set st3 := runStraight M [.const R_I 0, .const R_SUM 0] st2
  have hst3_reg : ∀ r < 30, st3.reg r = st2.reg r :=
    fun r hr => Eval.reg_unchanged_lt hpre_init (by decide) hr
  have hst3_mem : st3.mem = st2.mem := Eval.mem_unchanged hpre_init (by decide)
  have hst3_i : st3.reg R_I = 0 := by simp [st3, runStraight]
  have hst3_sum : st3.reg R_SUM = 0 := by simp [st3, runStraight]
  have c3 : ConstsOk M st3 := by
    refine ⟨(hst3_reg _ (by decide)).trans c2.1, (hst3_reg _ (by decide)).trans c2.2.1,
      (hst3_reg _ (by decide)).trans c2.2.2.1, (hst3_reg _ (by decide)).trans c2.2.2.2.1,
      (hst3_reg _ (by decide)).trans c2.2.2.2.2.1, (hst3_reg _ (by decide)).trans c2.2.2.2.2.2.1,
      (hst3_reg _ (by decide)).trans c2.2.2.2.2.2.2.1, (hst3_reg _ (by decide)).trans c2.2.2.2.2.2.2.2.1,
      (hst3_reg _ (by decide)).trans c2.2.2.2.2.2.2.2.2⟩
  have l3 : LayoutOk E Δ st3 := by
    refine ⟨(hst3_reg _ (by decide)).trans l2.1, (hst3_reg _ (by decide)).trans l2.2.1,
      (hst3_reg _ (by decide)).trans l2.2.2.1, (hst3_reg _ (by decide)).trans l2.2.2.2.1,
      (hst3_reg _ (by decide)).trans l2.2.2.2.2.1, (hst3_reg _ (by decide)).trans l2.2.2.2.2.2.1,
      (hst3_reg _ (by decide)).trans l2.2.2.2.2.2.2.1, (hst3_reg _ (by decide)).trans l2.2.2.2.2.2.2.2.1,
      (hst3_reg _ (by decide)).trans l2.2.2.2.2.2.2.2.2.1, (hst3_reg _ (by decide)).trans l2.2.2.2.2.2.2.2.2.2.1,
      (hst3_reg _ (by decide)).trans l2.2.2.2.2.2.2.2.2.2.2⟩
  -- 4. Prefix sums: off[v] = cur[v] = offE E v
  let Inv2 (i : ℕ) (s : State) : Prop :=
    ConstsOk M s ∧ LayoutOk E Δ s ∧ InputMemOk n E s.mem ∧
    s.reg R_SUM = offE E i ∧
    (∀ v < V, s.mem (degBase m + v) = degE E v) ∧
    (∀ v < i, s.mem (offBase m + v) = offE E v ∧ s.mem (curBase m + v) = offE E v) ∧
    (∀ a ≥ adjBase m, s.mem a = 0)
  have hp2_res := eval_whileInc (M := M) (idx := R_I) (stop := R_V) (rOne := R_ONE)
    (body := prefixBody) Inv2 (fun _ => 7) (by decide) (by decide) (by
      intro i s ⟨sc, sl, sin, ssum, sdeg, soff, szero⟩ si sone hilt _
      have hiV : i < V := by rw [sl.2.1] at hilt; exact hilt
      have hbody := eval_sBlock (M := M) prefixList (by decide) s
      set s' := runStraight M prefixList s
      have hs'_reg : ∀ r < 30, s'.reg r = s.reg r :=
        fun r hr => Eval.reg_unchanged_lt hbody (by decide) hr
      have hoff_le : offE E i + degE E i ≤ 2 * m := by
        rw [← offE_succ]
        exact offE_le_two_mul hE (by simp only [V, Vof] at *; omega)
      have hadd1 : wordOp M .add (offBase m) i = offBase m + i :=
        wordOp_add_eq (by simp only [offBase, degBase, V, Vof] at *; omega)
      have hadd2 : wordOp M .add (curBase m) i = curBase m + i :=
        wordOp_add_eq (by simp only [curBase, offBase, degBase, V, Vof] at *; omega)
      have hadd3 : wordOp M .add (degBase m) i = degBase m + i :=
        wordOp_add_eq (by simp only [degBase, V, Vof] at *; omega)
      have hadd4 : wordOp M .add (offE E i) (degE E i) = offE E (i + 1) := by
        rw [wordOp_add_eq (by omega), offE_succ]
      have hne_dc : degBase m + i ≠ curBase m + i := by
        simp only [curBase, offBase, degBase, Vof]; omega
      have hne_do : degBase m + i ≠ offBase m + i := by
        simp only [offBase, degBase, Vof]; omega
      have hs'_sum : s'.reg R_SUM = offE E (i + 1) := by
        simp [s', prefixList, runStraight, si, ssum, m,
          sl.2.2.2.1, sl.2.2.2.2.1, sl.2.2.2.2.2.1, hadd1, hadd2, hadd3,
          Function.update_of_ne hne_dc, Function.update_of_ne hne_do, sdeg i hiV, hadd4]
      have hs'_mem : s'.mem =
          Function.update (Function.update s.mem (offBase m + i) (offE E i))
            (curBase m + i) (offE E i) := by
        simp [s', prefixList, runStraight, si, ssum, m,
          sl.2.2.2.2.1, sl.2.2.2.2.2.1, hadd1, hadd2]
      refine ⟨s', 7, hbody, le_refl _, Eval.reg_unchanged hbody (by decide) |>.trans si,
        hs'_reg R_V (by decide), hs'_reg R_ONE (by decide) |>.trans sone, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact sc.of_reg_eq (fun r hr => by
          simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs'_reg r (by omega)])
      · exact sl.of_reg_eq (fun r hr => by
          simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs'_reg r (by omega)])
      · intro a ha
        rw [hs'_mem, Function.update_of_ne (by simp only [curBase, offBase, degBase, Vof]; omega),
            Function.update_of_ne (by simp only [offBase, degBase, Vof]; omega)]
        exact sin a ha
      · simp [hs'_sum]
      · intro v hv
        rw [hs'_mem, Function.update_of_ne (by simp only [curBase, offBase, degBase, V, Vof] at *; omega),
            Function.update_of_ne (by simp only [offBase, degBase, V, Vof] at *; omega)]
        exact sdeg v hv
      · intro v hv
        by_cases hvi : v = i
        · subst hvi
          rw [hs'_mem]
          constructor
          · rw [Function.update_of_ne (by simp only [curBase, offBase, degBase, Vof]; omega),
                Function.update_self]
          · rw [Function.update_self]
        · have hvlt : v < i := by omega
          rw [hs'_mem]
          constructor
          · rw [Function.update_of_ne (by simp only [curBase, offBase, degBase, V, Vof] at *; omega),
                Function.update_of_ne (by omega)]
            exact (soff v hvlt).1
          · rw [Function.update_of_ne (by omega),
                Function.update_of_ne (by simp only [curBase, offBase, degBase, V, Vof] at *; omega)]
            exact (soff v hvlt).2
      · intro a ha
        rw [hs'_mem, Function.update_of_ne (by simp only [adjBase, curBase, offBase, degBase, V, Vof] at *; omega),
            Function.update_of_ne (by simp only [adjBase, curBase, offBase, degBase, V, Vof] at *; omega)]
        exact szero a ha)
    (lo := 0) (hi := V) (st := st3) (Nat.zero_le _) (by simp only [V, Vof]; omega)
    hst3_i l3.2.1 c3.2.1
    ⟨c3, l3, by rwa [hst3_mem], by simp [hst3_sum, offE],
     by rw [hst3_mem]; exact hdeg2, fun v hv => by omega,
     fun a ha => by rw [hst3_mem]; exact zero2 a (by simp only [adjBase, curBase, offBase, Vof] at *; omega)⟩
  obtain ⟨st4, t2, hev2, ht2, _, _, _, ⟨c4, l4, in4, sum4, deg4, off4, zero4⟩⟩ := hp2_res
  -- 5. Store off[V] := SUM, reset I := 0
  have hmid2 := eval_sBlock (M := M) [.calc .add R_T1 R_OFF R_V, .store R_T1 R_SUM, .const R_I 0] (by decide) st4
  set st5 := runStraight M [.calc .add R_T1 R_OFF R_V, .store R_T1 R_SUM, .const R_I 0] st4
  have hst5_reg : ∀ r < 30, st5.reg r = st4.reg r :=
    fun r hr => Eval.reg_unchanged_lt hmid2 (by decide) hr
  have hadd_ov : wordOp M .add (offBase m) V = offBase m + V :=
    wordOp_add_eq (by simp only [offBase, degBase, V, Vof]; omega)
  have hst5_mem : st5.mem = Function.update st4.mem (offBase m + V) (offE E V) := by
    have hv4 : st4.reg R_V = V := l4.2.1
    have ho4 : st4.reg R_OFF = offBase m := l4.2.2.2.2.1
    simp [st5, runStraight, hv4, ho4, sum4, hadd_ov]
  have hst5_i : st5.reg R_I = 0 := by simp [st5, runStraight]
  have c5 : ConstsOk M st5 := by
    refine ⟨(hst5_reg _ (by decide)).trans c4.1, (hst5_reg _ (by decide)).trans c4.2.1,
      (hst5_reg _ (by decide)).trans c4.2.2.1, (hst5_reg _ (by decide)).trans c4.2.2.2.1,
      (hst5_reg _ (by decide)).trans c4.2.2.2.2.1, (hst5_reg _ (by decide)).trans c4.2.2.2.2.2.1,
      (hst5_reg _ (by decide)).trans c4.2.2.2.2.2.2.1, (hst5_reg _ (by decide)).trans c4.2.2.2.2.2.2.2.1,
      (hst5_reg _ (by decide)).trans c4.2.2.2.2.2.2.2.2⟩
  have l5 : LayoutOk E Δ st5 := by
    refine ⟨(hst5_reg _ (by decide)).trans l4.1, (hst5_reg _ (by decide)).trans l4.2.1,
      (hst5_reg _ (by decide)).trans l4.2.2.1, (hst5_reg _ (by decide)).trans l4.2.2.2.1,
      (hst5_reg _ (by decide)).trans l4.2.2.2.2.1, (hst5_reg _ (by decide)).trans l4.2.2.2.2.2.1,
      (hst5_reg _ (by decide)).trans l4.2.2.2.2.2.2.1, (hst5_reg _ (by decide)).trans l4.2.2.2.2.2.2.2.1,
      (hst5_reg _ (by decide)).trans l4.2.2.2.2.2.2.2.2.1, (hst5_reg _ (by decide)).trans l4.2.2.2.2.2.2.2.2.2.1,
      (hst5_reg _ (by decide)).trans l4.2.2.2.2.2.2.2.2.2.2⟩
  -- 6. Pass 2: fill adj using cur
  let Inv3 (i : ℕ) (s : State) : Prop :=
    ConstsOk M s ∧ LayoutOk E Δ s ∧ InputMemOk n E s.mem ∧
    (∀ v < V, s.mem (degBase m + v) = degE E v) ∧
    (∀ v ≤ V, s.mem (offBase m + v) = offE E v) ∧
    (∀ v < V, s.mem (curBase m + v) = offE E v + degE (E.take i) v) ∧
    (∀ v < V, ∀ t < degE (E.take i) v,
      s.mem (adjBase m + offE E v + t) = (nbrs (E.take i) v).getD t 0) ∧
    (∀ a ≥ markBase m, s.mem a = 0)
  have hp3_res := eval_whileInc (M := M) (idx := R_I) (stop := R_M) (rOne := R_ONE)
    (body := pass2Body) Inv3 (fun _ => 17) (by decide) (by decide) (by
      intro i s ⟨sc, sl, sin, sdeg, soff, scur, sadj, szero⟩ si sone hilt _
      have him : i < m := by rw [sl.1] at hilt; exact hilt
      have he_mem := hE.2 E[i] (List.getElem_mem him)
      set u := E[i].1
      set w := E[i].2
      have huV : u < V := by simp only [V, Vof]; omega
      have hwV : w < V := by simp only [V, Vof]; omega
      have huw : u ≠ w := by omega
      have htake_le : ∀ v, degE (E.take (i + 1)) v ≤ degE E v := by
        intro v
        have hsp : E = E.take (i + 1) ++ E.drop (i + 1) := (List.take_append_drop _ _).symm
        conv_rhs => rw [degE, hsp, nbrs_append, List.length_append]
        exact Nat.le_add_right _ _
      have hdu_lt : degE (E.take i) u < degE E u := by
        have h1 := degE_take_succ E i him u huw
        have h2 := htake_le u
        have h1' : degE (E.take (i + 1)) u = degE (E.take i) u + 1 := by
          rw [h1, if_pos rfl, if_neg huw.symm]
        omega
      have hdw_lt : degE (E.take i) w < degE E w := by
        have h1 := degE_take_succ E i him w huw
        have h2 := htake_le w
        have h1' : degE (E.take (i + 1)) w = degE (E.take i) w + 1 := by
          rw [h1, if_neg huw, if_pos rfl]
        omega
      have hcu_val : offE E u + degE (E.take i) u < 2 * m := by
        have := offE_le_two_mul hE (show u + 1 ≤ 4 * m + 2 by simp only [V, Vof] at *; omega)
        rw [offE_succ] at this; omega
      have hcw_val : offE E w + degE (E.take i) w < 2 * m := by
        have := offE_le_two_mul hE (show w + 1 ≤ 4 * m + 2 by simp only [V, Vof] at *; omega)
        rw [offE_succ] at this; omega
      set posU := offE E u + degE (E.take i) u
      set posW := offE E w + degE (E.take i) w
      obtain ⟨s1, he1, hs1_u, hs1_w, hs1_mem, hs1_reg⟩ :=
        eval_loadEdge (M := M) him (by omega) sin sc.2.1 sc.2.2.1 si
      have hs1_cur : s1.reg R_CUR = curBase m := (hs1_reg R_CUR (by decide)).trans sl.2.2.2.2.2.1
      have hs1_adj : s1.reg R_ADJ = adjBase m := (hs1_reg R_ADJ (by decide)).trans sl.2.2.2.2.2.2.1
      have hs1_one : s1.reg R_ONE = 1 := (hs1_reg R_ONE (by decide)).trans sc.2.1
      obtain ⟨s2, he2, hs2_mem, hs2_reg⟩ :=
        eval_pushAdj (M := M) (rSrc := R_U) (rDst := R_W) (by decide) (by decide) hs1_one
          (by rw [hs1_cur, hs1_u]; simp only [curBase, offBase, degBase, V, Vof] at *; omega)
          (by rw [hs1_adj, hs1_cur, hs1_u, hs1_mem, scur u huV]; simp only [adjBase, curBase, offBase, degBase, V, Vof] at *; omega)
          (by rw [hs1_cur, hs1_u, hs1_mem, scur u huV]; omega)
      have hs2_cur : s2.reg R_CUR = curBase m := (hs2_reg R_CUR (by decide)).trans hs1_cur
      have hs2_adj : s2.reg R_ADJ = adjBase m := (hs2_reg R_ADJ (by decide)).trans hs1_adj
      have hs2_u : s2.reg R_U = u := (hs2_reg R_U (by decide)).trans hs1_u
      have hs2_w : s2.reg R_W = w := (hs2_reg R_W (by decide)).trans hs1_w
      have hs2_one : s2.reg R_ONE = 1 := (hs2_reg R_ONE (by decide)).trans hs1_one
      have hne_cw_cu : curBase m + w ≠ curBase m + u := by omega
      have hne_cw_au : curBase m + w ≠ adjBase m + posU := by
        simp only [adjBase, curBase, offBase, degBase, V, Vof] at *; omega
      have hs2_mem_cw : s2.mem (curBase m + w) = posW := by
        rw [hs2_mem, hs1_adj, hs1_cur, hs1_u, hs1_mem, scur u huV,
            Function.update_of_ne hne_cw_cu, Function.update_of_ne hne_cw_au, scur w hwV]
      obtain ⟨s3, he3, hs3_mem, hs3_reg⟩ :=
        eval_pushAdj (M := M) (rSrc := R_W) (rDst := R_U) (by decide) (by decide) hs2_one
          (by rw [hs2_cur, hs2_w]; simp only [curBase, offBase, degBase, V, Vof] at *; omega)
          (by rw [hs2_adj, hs2_cur, hs2_w, hs2_mem_cw]; simp only [adjBase, curBase, offBase, degBase, V, Vof] at *; omega)
          (by rw [hs2_cur, hs2_w, hs2_mem_cw]; omega)
      have hbody : Eval M pass2Body s s3 17 := Eval.seq he1 (Eval.seq he2 he3)
      have hs'_reg : ∀ r < 32, s3.reg r = s.reg r :=
        fun r hr => ((hs3_reg r (by omega)).trans (hs2_reg r (by omega))).trans (hs1_reg r hr)
      have hmem_s' : s3.mem =
          Function.update
            (Function.update
              (Function.update
                (Function.update s.mem (adjBase m + posU) w)
                (curBase m + u) (posU + 1))
              (adjBase m + posW) u)
            (curBase m + w) (posW + 1) := by
        rw [hs3_mem, hs2_adj, hs2_cur, hs2_w, hs2_u, hs2_mem_cw, hs2_mem,
            hs1_adj, hs1_cur, hs1_u, hs1_w, hs1_mem, scur u huV]
      set s' := s3
      have hbody' : Eval M pass2Body s s' 17 := hbody
      refine ⟨s', 17, hbody', le_refl _, (hs'_reg R_I (by decide)).trans si,
        hs'_reg R_M (by decide), (hs'_reg R_ONE (by decide)).trans sone, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact sc.of_reg_eq (fun r hr => by
          simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs'_reg r (by omega)])
      · exact sl.of_reg_eq (fun r hr => by
          simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs'_reg r (by omega)])
      · intro a ha
        rw [hmem_s']
        repeat rw [Function.update_of_ne (by simp only [adjBase, curBase, offBase, degBase, Vof]; omega)]
        exact sin a ha
      · intro v hv
        rw [hmem_s']
        repeat rw [Function.update_of_ne (by simp only [adjBase, curBase, offBase, degBase, V, Vof] at *; omega)]
        exact sdeg v hv
      · intro v hv
        rw [hmem_s']
        repeat rw [Function.update_of_ne (by simp only [adjBase, curBase, offBase, degBase, V, Vof] at *; omega)]
        exact soff v hv
      · intro v hv
        rw [hmem_s', degE_take_succ E i him v huw]
        by_cases hvw : w = v
        · subst hvw
          rw [Function.update_self]
          simp [u, w, huw, posW]; omega
        · rw [Function.update_of_ne (by omega),
              Function.update_of_ne (by simp only [adjBase, curBase, offBase, degBase, V, Vof] at *; omega)]
          by_cases hvu : u = v
          · subst hvu
            rw [Function.update_self]
            simp [u, w, hvw, posU]; omega
          · rw [Function.update_of_ne (by omega),
                Function.update_of_ne (by simp only [adjBase, curBase, offBase, degBase, V, Vof] at *; omega)]
            simp [u, w, hvu, hvw, scur v hv]
      · intro v hv t ht
        rw [hmem_s']
        have hne_c : ∀ x < V, adjBase m + offE E v + t ≠ curBase m + x := by
          intro x hx; simp only [adjBase, curBase, offBase, degBase, V, Vof] at *; omega
        rw [Function.update_of_ne (hne_c w hwV)]
        have hnbr_succ := nbrs_take_succ E i him v
        have hdeg_succ := degE_take_succ E i him v huw
        have hgetD_append_right : ∀ (L : List ℕ) (x : ℕ), (L ++ [x]).getD L.length 0 = x := by
          intro L x
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
          simp
        have hgetD_append_left : ∀ (L1 L2 : List ℕ) (k : ℕ), k < L1.length →
            (L1 ++ L2).getD k 0 = L1.getD k 0 := by
          intro L1 L2 k hk
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
        by_cases hvw : w = v
        · subst hvw
          have hne_uw : E[i].1 ≠ w := huw
          rw [if_neg hne_uw, if_pos rfl] at hnbr_succ hdeg_succ
          by_cases ht_last : t = degE (E.take i) w
          · subst ht_last
            have haddr : adjBase m + offE E w + degE (E.take i) w = adjBase m + posW := by
              simp [posW, Nat.add_assoc]
            rw [haddr, Function.update_self, hnbr_succ]
            exact (hgetD_append_right (nbrs (E.take i) w) u).symm
          · have ht_old : t < degE (E.take i) w := by omega
            have hne_pw : adjBase m + offE E w + t ≠ adjBase m + posW := by simp [posW]; omega
            have hne_pu : adjBase m + offE E w + t ≠ adjBase m + posU := by
              have hle : offE E (u + 1) ≤ offE E w :=
                Finset.sum_le_sum_of_subset (Finset.range_mono (by have := he_mem.1; omega))
              rw [offE_succ] at hle; simp [posU]; omega
            rw [Function.update_of_ne hne_pw, Function.update_of_ne (hne_c u huV),
                Function.update_of_ne hne_pu, sadj w hwV t ht_old, hnbr_succ,
                hgetD_append_left _ _ _ ht_old]
        · have hne_pw : adjBase m + offE E v + t ≠ adjBase m + posW := by
            have hle_tv : t < degE E v := lt_of_lt_of_le ht (htake_le v)
            rcases lt_or_gt_of_ne (Ne.symm hvw) with hlt | hgt
            · have hle := Finset.sum_le_sum_of_subset (f := degE E) (Finset.range_mono (show v + 1 ≤ w by omega))
              change offE E (v + 1) ≤ offE E w at hle; rw [offE_succ] at hle
              simp [posW]; omega
            · have hle := Finset.sum_le_sum_of_subset (f := degE E) (Finset.range_mono (show w + 1 ≤ v by omega))
              change offE E (w + 1) ≤ offE E v at hle; rw [offE_succ] at hle
              simp [posW]; omega
          rw [Function.update_of_ne hne_pw, Function.update_of_ne (hne_c u huV)]
          by_cases hvu : u = v
          · subst hvu
            have hne_wv : E[i].2 ≠ u := hvw
            rw [if_pos rfl] at hnbr_succ
            rw [if_pos rfl, if_neg hne_wv] at hdeg_succ
            by_cases ht_last : t = degE (E.take i) u
            · subst ht_last
              have haddr : adjBase m + offE E u + degE (E.take i) u = adjBase m + posU := by
                simp [posU, Nat.add_assoc]
              rw [haddr, Function.update_self, hnbr_succ]
              exact (hgetD_append_right (nbrs (E.take i) u) w).symm
            · have ht_old : t < degE (E.take i) u := by omega
              rw [Function.update_of_ne (by simp [posU]; omega), sadj u huV t ht_old, hnbr_succ,
                  hgetD_append_left _ _ _ ht_old]
          · have hne_pu : adjBase m + offE E v + t ≠ adjBase m + posU := by
              have hle_tv : t < degE E v := lt_of_lt_of_le ht (htake_le v)
              rcases lt_or_gt_of_ne (Ne.symm hvu) with hlt | hgt
              · have hle := Finset.sum_le_sum_of_subset (f := degE E) (Finset.range_mono (show v + 1 ≤ u by omega))
                change offE E (v + 1) ≤ offE E u at hle; rw [offE_succ] at hle
                simp [posU]; omega
              · have hle := Finset.sum_le_sum_of_subset (f := degE E) (Finset.range_mono (show u + 1 ≤ v by omega))
                change offE E (u + 1) ≤ offE E v at hle; rw [offE_succ] at hle
                simp [posU]; omega
            have hne_uv : E[i].1 ≠ v := hvu
            have hne_wv : E[i].2 ≠ v := hvw
            simp only [hne_uv, hne_wv, ↓reduceIte, List.append_nil] at hnbr_succ hdeg_succ
            have ht_old : t < degE (E.take i) v := by omega
            rw [Function.update_of_ne hne_pu, sadj v hv t ht_old, hnbr_succ]
      · intro a ha
        rw [hmem_s']
        repeat rw [Function.update_of_ne (by simp only [markBase, adjBase, curBase, offBase, degBase, V, Vof] at *; omega)]
        exact szero a ha)
    (lo := 0) (hi := m) (st := st5) (Nat.zero_le _) (by omega) hst5_i l5.1 c5.2.1
    ⟨c5, l5,
     fun a ha => by
       rw [hst5_mem, Function.update_of_ne (by simp only [offBase, degBase, V, Vof]; omega)]
       exact in4 a ha,
     fun v hv => by
       rw [hst5_mem, Function.update_of_ne (by simp only [offBase, degBase, V, Vof] at *; omega)]
       exact deg4 v hv,
     fun v hv => by
       rw [hst5_mem]
       by_cases hvv : v = V
       · subst hvv; simp
       · rw [Function.update_of_ne (by omega)]; exact (off4 v (by omega)).1,
     fun v hv => by
       rw [hst5_mem, Function.update_of_ne (by simp only [curBase, offBase, degBase, V, Vof] at *; omega)]
       simp [degE, nbrs, (off4 v hv).2],
     fun v _ t ht => by simp [degE, nbrs] at ht,
     fun a ha => by
       rw [hst5_mem, Function.update_of_ne (by simp only [markBase, adjBase, curBase, offBase, degBase, V, Vof] at *; omega)]
       exact zero4 a (by simp only [markBase, adjBase] at *; omega)⟩
  obtain ⟨st6, t3, hev3, ht3, _, _, _, ⟨c6, l6, in6, deg6, off6, _, adj6, zero6⟩⟩ := hp3_res
  have hall : Eval M phase1CSRStmt st st6 (1 + (t1 + (2 + (t2 + (3 + t3))))) :=
    Eval.seq hi0 (Eval.seq hev1 (Eval.seq hpre_init (Eval.seq hev2 (Eval.seq hmid2 hev3))))
  have hsum1 : ∑ _i ∈ Finset.Ico 0 m, (13 + 3) = 16 * m := by simp; ring
  have hsum2 : ∑ _i ∈ Finset.Ico 0 V, (7 + 3) = 10 * V := by simp; ring
  have hsum3 : ∑ _i ∈ Finset.Ico 0 m, (17 + 3) = 20 * m := by simp; ring
  rw [hsum1] at ht1
  rw [hsum2] at ht2
  rw [hsum3] at ht3
  refine ⟨st6, _, hall, by simp only [V, Vof] at *; omega, c6, l6, in6, ?_, zero6, hpres_reg hall⟩
  refine ⟨deg6, off6, fun v hv t ht => ?_⟩
  have h := adj6 v hv t (by simpa only [m, List.take_length] using ht)
  simpa only [m, List.take_length] using h

/-! ### Phase 2: Heavy Vertex Numbering, Padding `P = 2^s`, and Matrices `L`, `R` -/

lemma neg_one_pow_zmod_eq (M u : ℕ) (hM : 1 ≤ M) :
    ((if u % 2 < 1 then (1 : ℕ) else M - 1 : ℕ) : ZMod M) = (-1 : ZMod M) ^ u := by
  by_cases h : u % 2 = 0
  · have hlt : u % 2 < 1 := by omega
    simp only [hlt, ↓reduceIte, Nat.cast_one]
    have heven : Even u := Nat.even_iff.mpr h
    exact (Even.neg_one_pow heven).symm
  · have hodd : Odd u := Nat.odd_iff.mpr (by omega)
    have hnot : ¬ (u % 2 < 1) := by omega
    simp only [hnot, ↓reduceIte]
    rw [Odd.neg_one_pow hodd]
    apply eq_neg_of_add_eq_zero_left
    rw [show (1 : ZMod M) = ((1 : ℕ) : ZMod M) from Nat.cast_one.symm, ← Nat.cast_add,
        Nat.sub_add_cancel hM, ZMod.natCast_self]

def phase2NumBody : Stmt :=
  stmts [
    sBlock [.calc .add R_T1 R_DEG R_I, .load R_T2 R_T1],
    .ifLT R_DELTA R_T2
      (sBlock [.calc .add R_T3 R_HID R_I, .store R_T3 R_H, .calc .add R_H R_H R_ONE])
      .nop
  ]

def phase2MatBasesList : List Instr := [
  .calc .mul R_Q R_P R_P,
  .calc .add R_LBASE R_MAT R_ZERO,
  .calc .add R_RBASE R_LBASE R_Q,
  .calc .add R_CBASE R_RBASE R_Q,
  .calc .add R_WBASE R_CBASE R_Q,
  .calc .add R_T1 R_Q R_Q,
  .calc .add R_T1 R_T1 R_Q,
  .calc .add R_SBASE R_WBASE R_T1
]

def phase2FillLRWrite : Stmt :=
  stmts [
    sBlock [
      .calc .add R_T3 R_HID R_U,
      .load R_T3 R_T3,
      .calc .add R_T4 R_HID R_W,
      .load R_T4 R_T4
    ],
    sBlock [
      .calc .mul R_T5 R_T3 R_P,
      .calc .add R_T5 R_T5 R_T4,
      .calc .add R_T1 R_LBASE R_T5,
      .store R_T1 R_ONE
    ],
    sBlock [
      .calc .add R_T2 R_RBASE R_T5,
      .calc .rem R_T3 R_U R_TWO
    ],
    .ifLT R_T3 R_ONE (sStore R_T2 R_ONE) (sStore R_T2 R_M1)
  ]

def phase2FillLRBody : Stmt :=
  stmts [
    loadEdgeStmt,
    sBlock [
      .calc .add R_T1 R_DEG R_U,
      .load R_T1 R_T1,
      .calc .add R_T2 R_DEG R_W,
      .load R_T2 R_T2
    ],
    .ifLT R_DELTA R_T1 (.ifLT R_DELTA R_T2 phase2FillLRWrite .nop) .nop
  ]

def phase2HeavyStmt : Stmt :=
  stmts [
    sBlock [.const R_I 0, .const R_H 0],
    whileInc R_I R_V R_ONE phase2NumBody,
    .ifLT R_ZERO R_H
      (stmts [
        sBlock [.const R_P 1, .const R_I 0],
        .whileLT R_P R_H (sBlock [
          .calc .mul R_P R_P R_TWO,
          .calc .add R_I R_I R_ONE
        ]),
        sBlock phase2MatBasesList,
        sConst R_I 0,
        whileInc R_I R_M R_ONE phase2FillLRBody
      ])
      (sBlock [
        .const R_P 0,
        .const R_Q 0,
        .calc .add R_LBASE R_MAT R_ZERO,
        .calc .add R_RBASE R_MAT R_ZERO,
        .calc .add R_CBASE R_MAT R_ZERO,
        .calc .add R_WBASE R_MAT R_ZERO,
        .calc .add R_SBASE R_MAT R_ZERO
      ])
  ]

lemma eval_phase2FillLR {M n : ℕ} {E : List (ℕ × ℕ)} (hE : ValidEdges E) {Δ P : ℕ}
    (hh_pos : 0 < heavyCount E Δ) (hleP : heavyCount E Δ ≤ P)
    (hM : 1000 * (E.length + 1) ^ 2 + 1000 < M)
    (hMat_big : matBase E.length + 6 * (P * P) + 100 < M)
    {st : State} (hc : ConstsOk M st) (hl : LayoutOk E Δ st)
    (hr : HeavyRegsOk E.length (heavyCount E Δ) P st)
    (hin : InputMemOk n E st.mem) (hcsr : CSROk E st.mem)
    (hhid : ∀ v < Vof E.length, Δ < degE E v → st.mem (hidBase E.length + v) = heavyId E Δ v)
    (hmark : ∀ v < Vof E.length, st.mem (markBase E.length + v) = 0)
    (hmat0 : ∀ a ≥ matBase E.length, st.mem a = 0) :
    ∃ st' t, Eval M (.seq (sConst R_I 0) (whileInc R_I R_M R_ONE phase2FillLRBody)) st st' t ∧
      t ≤ 31 * E.length + 3 ∧
      ConstsOk M st' ∧ LayoutOk E Δ st' ∧ HeavyRegsOk E.length (heavyCount E Δ) P st' ∧
      InputMemOk n E st'.mem ∧ CSROk E st'.mem ∧
      HeavyMemOk M E Δ P st'.mem ∧
      (∀ v < Vof E.length, st'.mem (markBase E.length + v) = 0) ∧
      (∀ a ≥ matBase E.length + 2 * (P * P), st'.mem a = 0) := by
  set m := E.length
  set V := Vof m
  set h := heavyCount E Δ
  have hMlin : 100 * m + 100 < M := by nlinarith only [hM]
  have hi0 := Eval.const (M := M) R_I 0 st
  set st0 : State := { st with reg := Function.update st.reg R_I (0 % M) }
  have hst0_lt30 : ∀ r < 30, st0.reg r = st.reg r :=
    fun r hr => Eval.reg_unchanged_lt hi0 (by decide) hr
  have c0 : ConstsOk M st0 := hc.of_reg_eq (fun r hr => hst0_lt30 r (by omega))
  have l0 : LayoutOk E Δ st0 := hl.of_reg_eq (fun r hr => hst0_lt30 r (by omega))
  have hr0 : HeavyRegsOk m h P st0 := hr.of_reg_eq (fun r _ hr => hst0_lt30 r hr)
  let InvLR (i : ℕ) (s : State) : Prop :=
    ConstsOk M s ∧ LayoutOk E Δ s ∧ HeavyRegsOk m h P s ∧
    InputMemOk n E s.mem ∧ CSROk E s.mem ∧
    (∀ v < V, Δ < degE E v → s.mem (hidBase m + v) = heavyId E Δ v) ∧
    (∀ v < V, s.mem (markBase m + v) = 0) ∧
    (∀ u < V, ∀ v < V, Δ < degE E u → Δ < degE E v →
      s.mem (matBase m + heavyId E Δ u * P + heavyId E Δ v) =
        if (u, v) ∈ E.take i then 1 else 0) ∧
    (∀ u < V, ∀ v < V, Δ < degE E u → Δ < degE E v →
      (s.mem (matBase m + P * P + heavyId E Δ u * P + heavyId E Δ v) : ZMod M) =
        if (u, v) ∈ E.take i then (-1 : ZMod M) ^ u else 0) ∧
    (∀ p < P, ∀ q < P, (h ≤ p ∨ h ≤ q) →
      s.mem (matBase m + p * P + q) = 0 ∧ s.mem (matBase m + P * P + p * P + q) = 0) ∧
    (∀ a ≥ matBase m + 2 * (P * P), s.mem a = 0)
  have hlr_res := eval_whileInc (M := M) (idx := R_I) (stop := R_M) (rOne := R_ONE)
    (body := phase2FillLRBody) InvLR (fun _ => 28) (by decide) (by decide) (by
      intro i s ⟨sc, sl, shr, sin, scsr, shid, smark, sL, sR, sPad, sTail⟩ si sone hilt _
      have him : i < m := by rw [sl.1] at hilt; exact hilt
      have he_mem := hE.2 E[i] (List.getElem_mem him)
      set u := E[i].1
      set w := E[i].2
      have huV : u < V := by simp only [V, Vof]; omega
      have hwV : w < V := by simp only [V, Vof]; omega
      have htake_mem : ∀ a b, (a, b) ∈ E.take (i + 1) ↔ (a, b) ∈ E.take i ∨ (a, b) = (u, w) := by
        intro a b
        have htake : E.take (i + 1) = E.take i ++ [E[i]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem him]; rfl
        rw [htake, List.mem_append, List.mem_singleton]
      obtain ⟨s1, he1, hs1_u, hs1_w, hs1_mem, hs1_reg⟩ :=
        eval_loadEdge (M := M) him (by omega) sin sc.2.1 sc.2.2.1 si
      change s1.reg R_U = u at hs1_u
      change s1.reg R_W = w at hs1_w
      have hbdeg := eval_sBlock (M := M)
        [.calc .add R_T1 R_DEG R_U, .load R_T1 R_T1, .calc .add R_T2 R_DEG R_W, .load R_T2 R_T2]
        (by decide) s1
      set s2 := runStraight M
        [.calc .add R_T1 R_DEG R_U, .load R_T1 R_T1, .calc .add R_T2 R_DEG R_W, .load R_T2 R_T2] s1
      have hs2_lt34 : ∀ r < 34, s2.reg r = s1.reg r :=
        fun r hr => Eval.reg_unchanged_lt hbdeg (by decide) hr
      have hs2_lt32 : ∀ r < 32, s2.reg r = s.reg r :=
        fun r hr => (hs2_lt34 r (by omega)).trans (hs1_reg r hr)
      have hs2_mem : s2.mem = s.mem := (Eval.mem_unchanged hbdeg (by decide)).trans hs1_mem
      have ha_du : wordOp M .add (degBase m) u = degBase m + u :=
        wordOp_add_eq (by simp only [degBase, V, Vof] at *; omega)
      have ha_dw : wordOp M .add (degBase m) w = degBase m + w :=
        wordOp_add_eq (by simp only [degBase, V, Vof] at *; omega)
      have hs1_deg : s1.reg R_DEG = degBase m := (hs1_reg R_DEG (by decide)).trans sl.2.2.2.1
      have hmem_du : s.mem (degBase m + u) = degE E u := scsr.1 u huV
      have hmem_dw : s.mem (degBase m + w) = degE E w := scsr.1 w hwV
      have hs2_t1 : s2.reg R_T1 = degE E u := by
        simp [s2, runStraight, hs1_deg, hs1_u, ha_du, hs1_mem, hmem_du]
      have hs2_t2 : s2.reg R_T2 = degE E w := by
        simp [s2, runStraight, hs1_deg, hs1_w, ha_dw, hs1_mem, hmem_dw]
      have hs2_del : s2.reg R_DELTA = Δ := (hs2_lt32 R_DELTA (by decide)).trans sl.2.2.2.2.2.2.2.2.2.2
      by_cases hhu : Δ < degE E u
      · by_cases hhw : Δ < degE E w
        · have hiu_lt : heavyId E Δ u < h := heavyId_lt_heavyCount huV hhu
          have hiw_lt : heavyId E Δ w < h := heavyId_lt_heavyCount hwV hhw
          set iu := heavyId E Δ u
          set iw := heavyId E Δ w
          have hidx_lt : iu * P + iw < P * P := by
            calc iu * P + iw < iu * P + P := by omega
            _ = (iu + 1) * P := by ring
            _ ≤ P * P := Nat.mul_le_mul_right P (by omega)
          have hw1 := eval_sBlock (M := M)
            [.calc .add R_T3 R_HID R_U, .load R_T3 R_T3, .calc .add R_T4 R_HID R_W, .load R_T4 R_T4]
            (by decide) s2
          set s3 := runStraight M
            [.calc .add R_T3 R_HID R_U, .load R_T3 R_T3, .calc .add R_T4 R_HID R_W, .load R_T4 R_T4] s2
          have hs3_lt34 : ∀ r < 34, s3.reg r = s2.reg r :=
            fun r hr => Eval.reg_unchanged_lt hw1 (by decide) hr
          have hs3_mem : s3.mem = s.mem := (Eval.mem_unchanged hw1 (by decide)).trans hs2_mem
          have hs2_hid : s2.reg R_HID = hidBase m := (hs2_lt32 R_HID (by decide)).trans sl.2.2.2.2.2.2.2.2.1
          have hs2_u : s2.reg R_U = u := (hs2_lt34 R_U (by decide)).trans hs1_u
          have hs2_w : s2.reg R_W = w := (hs2_lt34 R_W (by decide)).trans hs1_w
          have ha_hu : wordOp M .add (hidBase m) u = hidBase m + u :=
            wordOp_add_eq (by simp only [hidBase, markBase, adjBase, curBase, offBase, degBase, V, Vof] at *; omega)
          have ha_hw : wordOp M .add (hidBase m) w = hidBase m + w :=
            wordOp_add_eq (by simp only [hidBase, markBase, adjBase, curBase, offBase, degBase, V, Vof] at *; omega)
          have hmem_hu : s.mem (hidBase m + u) = iu := shid u huV hhu
          have hmem_hw : s.mem (hidBase m + w) = iw := shid w hwV hhw
          have hs3_t3 : s3.reg R_T3 = iu := by
            simp [s3, runStraight, hs2_hid, hs2_u, ha_hu, hs2_mem, hmem_hu]
          have hs3_t4 : s3.reg R_T4 = iw := by
            simp [s3, runStraight, hs2_hid, hs2_w, ha_hw, hs2_mem, hmem_hw]
          have hw2 := eval_sBlock (M := M)
            [.calc .mul R_T5 R_T3 R_P, .calc .add R_T5 R_T5 R_T4,
             .calc .add R_T1 R_LBASE R_T5, .store R_T1 R_ONE] (by decide) s3
          set s4 := runStraight M
            [.calc .mul R_T5 R_T3 R_P, .calc .add R_T5 R_T5 R_T4,
             .calc .add R_T1 R_LBASE R_T5, .store R_T1 R_ONE] s3
          have hs4_lt34 : ∀ r < 34, s4.reg r = s3.reg r :=
            fun r hr => Eval.reg_unchanged_lt hw2 (by decide) hr
          have hs3_P : s3.reg R_P = P := (hs3_lt34 R_P (by decide)).trans ((hs2_lt32 R_P (by decide)).trans shr.2.1)
          have hs3_L : s3.reg R_LBASE = matBase m := (hs3_lt34 R_LBASE (by decide)).trans ((hs2_lt32 R_LBASE (by decide)).trans shr.2.2.2.1)
          have hs3_1 : s3.reg R_ONE = 1 := (hs3_lt34 R_ONE (by decide)).trans ((hs2_lt32 R_ONE (by decide)).trans sc.2.1)
          have hmul_p : wordOp M .mul iu P = iu * P := wordOp_mul_eq (by omega)
          have hadd_idx : wordOp M .add (iu * P) iw = iu * P + iw := wordOp_add_eq (by omega)
          have hadd_L : wordOp M .add (matBase m) (iu * P + iw) = matBase m + iu * P + iw := by
            rw [wordOp_add_eq (by omega)]; omega
          have hs4_t5 : s4.reg R_T5 = iu * P + iw := by
            simp [s4, runStraight, hs3_t3, hs3_t4, hs3_P, hmul_p, hadd_idx]
          have hs4_mem : s4.mem = Function.update s.mem (matBase m + iu * P + iw) 1 := by
            simp [s4, runStraight, hs3_t3, hs3_t4, hs3_P, hs3_L, hs3_1, hs3_mem, hmul_p, hadd_idx, hadd_L]
          have hw3 := eval_sBlock (M := M)
            [.calc .add R_T2 R_RBASE R_T5, .calc .rem R_T3 R_U R_TWO] (by decide) s4
          set s5 := runStraight M [.calc .add R_T2 R_RBASE R_T5, .calc .rem R_T3 R_U R_TWO] s4
          have hs5_lt34 : ∀ r < 34, s5.reg r = s4.reg r :=
            fun r hr => Eval.reg_unchanged_lt hw3 (by decide) hr
          have hs5_mem : s5.mem = s4.mem := Eval.mem_unchanged hw3 (by decide)
          have hs4_R : s4.reg R_RBASE = matBase m + P * P :=
            (hs4_lt34 R_RBASE (by decide)).trans ((hs3_lt34 R_RBASE (by decide)).trans ((hs2_lt32 R_RBASE (by decide)).trans shr.2.2.2.2.1))
          have hs4_u : s4.reg R_U = u := (hs4_lt34 R_U (by decide)).trans ((hs3_lt34 R_U (by decide)).trans hs2_u)
          have hs4_2 : s4.reg R_TWO = 2 :=
            (hs4_lt34 R_TWO (by decide)).trans ((hs3_lt34 R_TWO (by decide)).trans ((hs2_lt32 R_TWO (by decide)).trans sc.2.2.1))
          have hadd_R : wordOp M .add (matBase m + P * P) (iu * P + iw) = matBase m + P * P + iu * P + iw := by
            rw [wordOp_add_eq (by omega)]; omega
          have hs5_t2 : s5.reg R_T2 = matBase m + P * P + iu * P + iw := by
            simp [s5, runStraight, hs4_R, hs4_t5, hadd_R]
          have hs5_t3 : s5.reg R_T3 = u % 2 := by
            simp [s5, runStraight, hs4_u, hs4_2, wordOp]
          have hs5_1 : s5.reg R_ONE = 1 := (hs5_lt34 R_ONE (by decide)).trans ((hs4_lt34 R_ONE (by decide)).trans hs3_1)
          have hs5_m1 : s5.reg R_M1 = M - 1 :=
            (hs5_lt34 R_M1 (by decide)).trans ((hs4_lt34 R_M1 (by decide)).trans ((hs3_lt34 R_M1 (by decide)).trans ((hs2_lt32 R_M1 (by decide)).trans sc.2.2.2.2.2.2.2.1)))
          set signW := if u % 2 < 1 then 1 else M - 1
          have hstoreR : ∃ s6 t6, Eval M (.ifLT R_T3 R_ONE (sStore R_T2 R_ONE) (sStore R_T2 R_M1)) s5 s6 t6 ∧
              t6 ≤ 3 ∧ s6.reg = s5.reg ∧
              s6.mem = Function.update s5.mem (matBase m + P * P + iu * P + iw) signW := by
            by_cases hpar : u % 2 < 1
            · refine ⟨_, 1 + 1, Eval.ifLT_true (by rw [hs5_t3, hs5_1]; exact hpar) (Eval.store R_T2 R_ONE s5),
                by omega, rfl, by simp [hs5_t2, hs5_1, signW, hpar]⟩
            · refine ⟨_, 1 + 1 + 1, Eval.ifLT_false (by rw [hs5_t3, hs5_1]; exact hpar) (Eval.store R_T2 R_M1 s5),
                by omega, rfl, by simp [hs5_t2, hs5_m1, signW, hpar]⟩
          obtain ⟨s6, t6, hw4, ht6, hs6_reg, hs6_mem⟩ := hstoreR
          have hwrite : Eval M phase2FillLRWrite s2 s6 (4 + (4 + (2 + t6))) :=
            Eval.seq hw1 (Eval.seq hw2 (Eval.seq hw3 hw4))
          have hbody : Eval M phase2FillLRBody s s6 (5 + (4 + (1 + (1 + (4 + (4 + (2 + t6))))))) :=
            Eval.seq he1 (Eval.seq hbdeg
              (Eval.ifLT_true (by rw [hs2_del, hs2_t1]; exact hhu)
                (Eval.ifLT_true (by rw [hs2_del, hs2_t2]; exact hhw) hwrite)))
          have hs6_lt32 : ∀ r < 32, s6.reg r = s.reg r := by
            intro r hr
            rw [hs6_reg, hs5_lt34 r (by omega), hs4_lt34 r (by omega), hs3_lt34 r (by omega), hs2_lt32 r hr]
          have hmem6 : s6.mem =
              Function.update (Function.update s.mem (matBase m + iu * P + iw) 1)
                (matBase m + P * P + iu * P + iw) signW := by
            rw [hs6_mem, hs5_mem, hs4_mem]
          have hmem6_lt_mat : ∀ a < matBase m, s6.mem a = s.mem a := by
            intro a ha
            rw [hmem6, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          refine ⟨s6, _, hbody, by omega, (hs6_lt32 R_I (by decide)).trans si,
            hs6_lt32 R_M (by decide), (hs6_lt32 R_ONE (by decide)).trans sone, ?_⟩
          refine ⟨sc.of_reg_eq (fun r hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs6_lt32 r (by omega)]),
            sl.of_reg_eq (fun r hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs6_lt32 r (by omega)]),
            shr.of_reg_eq (fun r _ hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs6_lt32 r (by omega)]),
            sin.of_mem_eq_lt (fun a ha => hmem6_lt_mat a (lt_of_lt_of_le ha (degBase_le_matBase m))),
            scsr.of_mem_eq_lt hE (fun a ha => hmem6_lt_mat a (lt_of_lt_of_le ha (markBase_le_matBase m))),
            fun v hv hvh => (hmem6_lt_mat _ (by simp only [matBase, hidBase, V, Vof] at *; omega)).trans (shid v hv hvh),
            fun v hv => (hmem6_lt_mat _ (by simp only [matBase, hidBase, markBase, V, Vof] at *; omega)).trans (smark v hv),
            fun a ha b hb hha hhb => by
              have hia : heavyId E Δ a < h := heavyId_lt_heavyCount ha hha
              have hib : heavyId E Δ b < h := heavyId_lt_heavyCount hb hhb
              have hab_idx : heavyId E Δ a * P + heavyId E Δ b < P * P := by
                calc heavyId E Δ a * P + heavyId E Δ b < heavyId E Δ a * P + P := by omega
                _ = (heavyId E Δ a + 1) * P := by ring
                _ ≤ P * P := Nat.mul_le_mul_right P (by omega)
              rw [hmem6, Function.update_of_ne (by omega)]
              by_cases heq : (a, b) = (u, w)
              · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                rw [Function.update_self, if_pos ((htake_mem u w).mpr (Or.inr rfl))]
              · have haddr_ne : matBase m + heavyId E Δ a * P + heavyId E Δ b ≠ matBase m + iu * P + iw := by
                  intro h1
                  have ⟨hq, hr⟩ := rowMajor_inj (P := P) (by omega) (by omega) (by omega : heavyId E Δ a * P + heavyId E Δ b = iu * P + iw)
                  exact heq (Prod.ext (heavyId_inj hha hhu hq) (heavyId_inj hhb hhw hr))
                rw [Function.update_of_ne haddr_ne, sL a ha b hb hha hhb]
                simp [htake_mem, heq],
            fun a ha b hb hha hhb => by
              have hia : heavyId E Δ a < h := heavyId_lt_heavyCount ha hha
              have hib : heavyId E Δ b < h := heavyId_lt_heavyCount hb hhb
              rw [hmem6]
              by_cases heq : (a, b) = (u, w)
              · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                rw [Function.update_self, if_pos ((htake_mem u w).mpr (Or.inr rfl))]
                exact neg_one_pow_zmod_eq M u (by omega)
              · have haddr_ne : matBase m + P * P + heavyId E Δ a * P + heavyId E Δ b ≠
                    matBase m + P * P + iu * P + iw := by
                  intro h1
                  have ⟨hq, hr⟩ := rowMajor_inj (P := P) (by omega) (by omega) (by omega : heavyId E Δ a * P + heavyId E Δ b = iu * P + iw)
                  exact heq (Prod.ext (heavyId_inj hha hhu hq) (heavyId_inj hhb hhw hr))
                rw [Function.update_of_ne haddr_ne, Function.update_of_ne (by omega), sR a ha b hb hha hhb]
                simp [htake_mem, heq],
            fun p hp q hq hpq => by
              have hne_idx : p * P + q ≠ iu * P + iw := by
                intro h2
                have ⟨hpeq, hqeq⟩ := rowMajor_inj (P := P) hq (by omega) h2
                omega
              have hpq_lt : p * P + q < P * P := by
                calc p * P + q < p * P + P := by omega
                _ = (p + 1) * P := by ring
                _ ≤ P * P := Nat.mul_le_mul_right P (by omega)
              rw [hmem6]
              constructor
              · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact (sPad p hp q hq hpq).1
              · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact (sPad p hp q hq hpq).2,
            fun a ha => by
              rw [hmem6, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact sTail a ha⟩
        · have hbody : Eval M phase2FillLRBody s s2 (5 + (4 + (1 + (1 + 0 + 1)))) :=
            Eval.seq he1 (Eval.seq hbdeg
              (Eval.ifLT_true (by rw [hs2_del, hs2_t1]; exact hhu)
                (Eval.ifLT_false (by rw [hs2_del, hs2_t2]; exact hhw) (Eval.nop s2))))
          refine ⟨s2, _, hbody, by omega, (hs2_lt32 R_I (by decide)).trans si,
            hs2_lt32 R_M (by decide), (hs2_lt32 R_ONE (by decide)).trans sone, ?_⟩
          refine ⟨sc.of_reg_eq (fun r hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs2_lt32 r (by omega)]),
            sl.of_reg_eq (fun r hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs2_lt32 r (by omega)]),
            shr.of_reg_eq (fun r _ hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs2_lt32 r (by omega)]),
            by rwa [hs2_mem], by rwa [hs2_mem], by rw [hs2_mem]; exact shid, by rw [hs2_mem]; exact smark,
            fun a ha b hb hha hhb => by
              have hne : (a, b) ≠ (u, w) := by rintro h1; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact hhw hhb
              rw [hs2_mem, sL a ha b hb hha hhb]; simp [htake_mem, hne],
            fun a ha b hb hha hhb => by
              have hne : (a, b) ≠ (u, w) := by rintro h1; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact hhw hhb
              rw [hs2_mem, sR a ha b hb hha hhb]; simp [htake_mem, hne],
            by rw [hs2_mem]; exact sPad, by rw [hs2_mem]; exact sTail⟩
      · have hbody : Eval M phase2FillLRBody s s2 (5 + (4 + (1 + 0 + 1))) :=
          Eval.seq he1 (Eval.seq hbdeg
            (Eval.ifLT_false (by rw [hs2_del, hs2_t1]; exact hhu) (Eval.nop s2)))
        refine ⟨s2, _, hbody, by omega, (hs2_lt32 R_I (by decide)).trans si,
          hs2_lt32 R_M (by decide), (hs2_lt32 R_ONE (by decide)).trans sone, ?_⟩
        refine ⟨sc.of_reg_eq (fun r hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs2_lt32 r (by omega)]),
          sl.of_reg_eq (fun r hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs2_lt32 r (by omega)]),
          shr.of_reg_eq (fun r _ hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs2_lt32 r (by omega)]),
          by rwa [hs2_mem], by rwa [hs2_mem], by rw [hs2_mem]; exact shid, by rw [hs2_mem]; exact smark,
          fun a ha b hb hha hhb => by
            have hne : (a, b) ≠ (u, w) := by rintro h1; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact hhu hha
            rw [hs2_mem, sL a ha b hb hha hhb]; simp [htake_mem, hne],
          fun a ha b hb hha hhb => by
            have hne : (a, b) ≠ (u, w) := by rintro h1; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact hhu hha
            rw [hs2_mem, sR a ha b hb hha hhb]; simp [htake_mem, hne],
          by rw [hs2_mem]; exact sPad, by rw [hs2_mem]; exact sTail⟩)
    (lo := 0) (hi := m) (st := st0) (Nat.zero_le _) (by omega)
    (by simp [st0]) l0.1 c0.2.1
    ⟨c0, l0, hr0, hin, hcsr, hhid, hmark,
     fun u _ v _ _ _ => by rw [hmat0 _ (by omega)]; simp,
     fun u _ v _ _ _ => by rw [hmat0 _ (by omega)]; simp,
     fun p _ q _ _ => by rw [hmat0 _ (by omega), hmat0 _ (by omega)]; trivial,
     fun a ha => hmat0 a (by omega)⟩
  obtain ⟨st7, tLR, hevLR, htLR, _, _, _, ⟨c7, l7, hr7, in7, csr7, hid7, mark7, sL7, sR7, sPad7, sTail7⟩⟩ := hlr_res
  have hsumLR : ∑ _i ∈ Finset.Ico 0 m, (28 + 3) = 31 * m := by simp; ring
  rw [hsumLR] at htLR
  refine ⟨st7, 1 + tLR, Eval.seq hi0 hevLR, by omega, c7, l7, hr7, in7, csr7,
    ⟨hid7, fun _ => ⟨hleP,
      fun u hu v hv hhu hhw => by simpa only [m, List.take_length] using sL7 u hu v hv hhu hhw,
      fun u hu v hv hhu hhw => by simpa only [m, List.take_length] using sR7 u hu v hv hhu hhw,
      sPad7⟩⟩,
    mark7, sTail7⟩

lemma eval_phase2Heavy {M n : ℕ} {E : List (ℕ × ℕ)} (hE : ValidEdges E) (Δ : ℕ)
    (hM : 1000 * (E.length + 1) ^ 2 + 1000 < M)
    {st : State} (hc : ConstsOk M st) (hl : LayoutOk E Δ st)
    (hin : InputMemOk n E st.mem) (hcsr : CSROk E st.mem)
    (hzero : ∀ a ≥ markBase E.length, st.mem a = 0) :
    ∃ s P st' t, Eval M phase2HeavyStmt st st' t ∧
      (heavyCount E Δ = 0 → P = 0) ∧
      (0 < heavyCount E Δ → P = 2 ^ s ∧ heavyCount E Δ ≤ P ∧ P ≤ 2 * heavyCount E Δ ∧
        s ≤ heavyCount E Δ) ∧
      t ≤ 200 * E.length + 120 ∧
      ConstsOk M st' ∧ LayoutOk E Δ st' ∧ InputMemOk n E st'.mem ∧ CSROk E st'.mem ∧
      HeavyRegsOk E.length (heavyCount E Δ) P st' ∧
      HeavyMemOk M E Δ P st'.mem ∧
      (∀ v < Vof E.length, st'.mem (markBase E.length + v) = 0) ∧
      (∀ a ≥ matBase E.length + 2 * (P * P), st'.mem a = 0) ∧
      (∀ r < 22, st'.reg r = st.reg r) := by
  set m := E.length
  set V := Vof m
  set h := heavyCount E Δ
  have hMlin : 100 * m + 100 < M := by nlinarith only [hM]
  have hpres22 : ∀ {s1 s2 t}, Eval M phase2HeavyStmt s1 s2 t →
      ∀ r < 22, s2.reg r = s1.reg r :=
    fun hev r hr => Eval.reg_unchanged_lt hev (by decide) hr
  -- Step 1: init I = 0, H = 0
  have hinit1 := eval_sBlock (M := M) [.const R_I 0, .const R_H 0] (by decide) st
  set st1 := runStraight M [.const R_I 0, .const R_H 0] st
  have hst1_lt : ∀ r < 22, st1.reg r = st.reg r :=
    fun r hr => Eval.reg_unchanged_lt hinit1 (by decide) hr
  have hst1_mem : st1.mem = st.mem := Eval.mem_unchanged hinit1 (by decide)
  have c1 : ConstsOk M st1 := hc.of_reg_eq (fun r hr => hst1_lt r (by omega))
  have l1 : LayoutOk E Δ st1 := hl.of_reg_eq (fun r hr => hst1_lt r (by omega))
  -- Step 2: number heavy vertices
  let InvN (i : ℕ) (s : State) : Prop :=
    ConstsOk M s ∧ LayoutOk E Δ s ∧ InputMemOk n E s.mem ∧ CSROk E s.mem ∧
    s.reg R_H = heavyId E Δ i ∧
    (∀ v < i, Δ < degE E v → s.mem (hidBase m + v) = heavyId E Δ v) ∧
    (∀ v < V, s.mem (markBase m + v) = 0) ∧
    (∀ a ≥ matBase m, s.mem a = 0)
  have hnum_res := eval_whileInc (M := M) (idx := R_I) (stop := R_V) (rOne := R_ONE)
    (body := phase2NumBody) InvN (fun _ => 7) (by decide) (by decide) (by
      intro i s ⟨sc, sl, sin, scsr, sh, shid, smark, smat⟩ si sone hilt _
      have hiV : i < V := by rw [sl.2.1] at hilt; exact hilt
      have hl_list : [Instr.calc .add R_T1 R_DEG R_I, .load R_T2 R_T1] = _ := rfl
      have hb1 := eval_sBlock (M := M) [.calc .add R_T1 R_DEG R_I, .load R_T2 R_T1] (by decide) s
      set s1 := runStraight M [.calc .add R_T1 R_DEG R_I, .load R_T2 R_T1] s
      have hs1_lt : ∀ r < 34, s1.reg r = s.reg r :=
        fun r hr => Eval.reg_unchanged_lt hb1 (by decide) hr
      have hs1_mem : s1.mem = s.mem := Eval.mem_unchanged hb1 (by decide)
      have ha_deg : wordOp M .add (degBase m) i = degBase m + i :=
        wordOp_add_eq (by simp only [degBase, V, Vof] at *; omega)
      have hs1_t2 : s1.reg R_T2 = degE E i := by
        have hdeg_reg : s.reg R_DEG = degBase m := sl.2.2.2.1
        have hmem_deg : s.mem (degBase m + i) = degE E i := scsr.1 i hiV
        simp [s1, runStraight, hdeg_reg, si, ha_deg, hmem_deg]
      have hs1_del : s1.reg R_DELTA = Δ := (hs1_lt R_DELTA (by decide)).trans sl.2.2.2.2.2.2.2.2.2.2
      have hhid_le : heavyId E Δ i ≤ i := by
        unfold heavyId
        exact le_trans (Finset.card_filter_le _ _) (by simp)
      by_cases hheavy : Δ < degE E i
      · have hb2 := eval_sBlock (M := M)
            [.calc .add R_T3 R_HID R_I, .store R_T3 R_H, .calc .add R_H R_H R_ONE] (by decide) s1
        set s2 := runStraight M [.calc .add R_T3 R_HID R_I, .store R_T3 R_H, .calc .add R_H R_H R_ONE] s1
        have hs2_lt22 : ∀ r < 22, s2.reg r = s.reg r :=
          fun r hr => (Eval.reg_unchanged_lt hb2 (by decide) hr).trans (hs1_lt r (by omega))
        have ha_hid : wordOp M .add (hidBase m) i = hidBase m + i :=
          wordOp_add_eq (by simp only [hidBase, markBase, adjBase, curBase, offBase, degBase, V, Vof] at *; omega)
        have hh1 : wordOp M .add (heavyId E Δ i) 1 = heavyId E Δ i + 1 := wordOp_add_eq (by simp only [V, Vof] at *; omega)
        have hs1_hid : s1.reg R_HID = hidBase m := (hs1_lt R_HID (by decide)).trans sl.2.2.2.2.2.2.2.2.1
        have hs1_h : s1.reg R_H = heavyId E Δ i := (hs1_lt R_H (by decide)).trans sh
        have hs1_i : s1.reg R_I = i := (hs1_lt R_I (by decide)).trans si
        have hs1_1 : s1.reg R_ONE = 1 := (hs1_lt R_ONE (by decide)).trans sone
        have hs2_mem : s2.mem = Function.update s.mem (hidBase m + i) (heavyId E Δ i) := by
          simp [s2, runStraight, hs1_hid, hs1_i, hs1_h, hs1_mem, ha_hid]
        have hs2_h : s2.reg R_H = heavyId E Δ (i + 1) := by
          rw [heavyId_succ, if_pos hheavy]
          simp [s2, runStraight, hs1_h, hs1_1, hh1]
        have hev_if : Eval M phase2NumBody s s2 (2 + (1 + 3)) :=
          Eval.seq hb1 (Eval.ifLT_true (by rw [hs1_del, hs1_t2]; exact hheavy) hb2)
        refine ⟨s2, 6, hev_if, by omega,
          (Eval.reg_unchanged hb2 (by decide)).trans hs1_i,
          hs2_lt22 R_V (by decide), (hs2_lt22 R_ONE (by decide)).trans sone, ?_⟩
        refine ⟨sc.of_reg_eq (fun r hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs2_lt22 r (by omega)]),
          sl.of_reg_eq (fun r hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs2_lt22 r (by omega)]),
          fun a ha => by rw [hs2_mem, Function.update_of_ne (by simp only [hidBase, markBase, adjBase, curBase, offBase, degBase, Vof]; omega)]; exact sin a ha,
          ⟨fun v hv => by rw [hs2_mem, Function.update_of_ne (by simp only [hidBase, markBase, adjBase, curBase, offBase, degBase, V, Vof] at *; omega)]; exact scsr.1 v hv,
           fun v hv => by rw [hs2_mem, Function.update_of_ne (by simp only [hidBase, markBase, adjBase, curBase, offBase, degBase, V, Vof] at *; omega)]; exact scsr.2.1 v hv,
           fun v hv t ht => by
             have hle := offE_le_two_mul hE (show v + 1 ≤ 4 * m + 2 by simp only [V, Vof] at *; omega)
             rw [offE_succ] at hle
             rw [hs2_mem, Function.update_of_ne (by simp only [hidBase, markBase, adjBase, curBase, offBase, degBase, V, Vof] at *; omega)]
             exact scsr.2.2 v hv t ht⟩,
          by simp [Function.update_of_ne (by decide : R_H ≠ R_I), hs2_h],
          fun v hv hvh => by
            rw [hs2_mem]
            by_cases hvi : v = i
            · subst hvi; simp
            · rw [Function.update_of_ne (by omega)]; exact shid v (by omega) hvh,
          fun v hv => by rw [hs2_mem, Function.update_of_ne (by simp only [hidBase, markBase, V, Vof] at *; omega)]; exact smark v hv,
          fun a ha => by rw [hs2_mem, Function.update_of_ne (by simp only [matBase, hidBase, V, Vof] at *; omega)]; exact smat a ha⟩
      · have hev_if : Eval M phase2NumBody s s1 (2 + (1 + 0 + 1)) :=
          Eval.seq hb1 (Eval.ifLT_false (by rw [hs1_del, hs1_t2]; exact hheavy) (Eval.nop s1))
        have hs1_h : s1.reg R_H = heavyId E Δ (i + 1) := by
          rw [heavyId_succ, if_neg hheavy, add_zero]
          exact (hs1_lt R_H (by decide)).trans sh
        refine ⟨s1, 4, hev_if, by omega,
          (hs1_lt R_I (by decide)).trans si,
          hs1_lt R_V (by decide), (hs1_lt R_ONE (by decide)).trans sone, ?_⟩
        refine ⟨sc.of_reg_eq (fun r hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs1_lt r (by omega)]),
          sl.of_reg_eq (fun r hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs1_lt r (by omega)]),
          by rwa [hs1_mem], by rwa [hs1_mem],
          by simp [Function.update_of_ne (by decide : R_H ≠ R_I), hs1_h],
          fun v hv hvh => by
            rw [hs1_mem]
            have hne : v ≠ i := by rintro rfl; exact hheavy hvh
            exact shid v (by omega) hvh,
          by rw [hs1_mem]; exact smark,
          by rw [hs1_mem]; exact smat⟩)
    (lo := 0) (hi := V) (st := st1) (Nat.zero_le _) (by simp only [V, Vof]; omega)
    (by simp [st1, runStraight]) l1.2.1 c1.2.1
    ⟨c1, l1, by rwa [hst1_mem], by rwa [hst1_mem], by simp [st1, runStraight, heavyId],
     fun v hv => by omega,
     fun v _ => by rw [hst1_mem]; exact hzero (markBase m + v) (by omega),
     fun a ha => by rw [hst1_mem]; exact hzero a (by simp only [matBase, hidBase, markBase, Vof] at *; omega)⟩
  obtain ⟨st2, t1, hev1, ht1, _, _, _, ⟨c2, l2, in2, csr2, h2_eq, hid2, mark2, mat2⟩⟩ := hnum_res
  have hsum1 : ∑ _i ∈ Finset.Ico 0 V, (7 + 3) = 10 * V := by simp; ring
  rw [hsum1] at ht1
  have hh_le_V : h ≤ V := by
    unfold h heavyCount heavyId
    exact le_trans (Finset.card_filter_le _ _) (by simp [V, Vof, m])
  -- Step 3: branch on 0 < h
  by_cases hh_pos : 0 < h
  · -- Compute P = 2^s
    have hinitP := eval_sBlock (M := M) [.const R_P 1, .const R_I 0] (by decide) st2
    set st3 := runStraight M [.const R_P 1, .const R_I 0] st2
    have hst3_lt : ∀ r < 23, st3.reg r = st2.reg r :=
      fun r hr => Eval.reg_unchanged_lt hinitP (by decide) hr
    have hst3_mem : st3.mem = st2.mem := Eval.mem_unchanged hinitP (by decide)
    obtain ⟨s, st4, tP, hwP, hleP, hP2h, hsle, htP, hst4_P, _, hst4_mem, hst4_fr⟩ :=
      eval_pow2_loop (M := M) (rPow := R_P) (rLim := R_H) (rTwo := R_TWO) (rCnt := R_I) (rOne := R_ONE)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hh_pos (by simp only [V, Vof] at *; omega)
        (by simp [st3, runStraight, Nat.mod_eq_of_lt (by omega : 1 < M)])
        (by simp [st3, runStraight])
        ((hst3_lt R_H (by decide)).trans h2_eq)
        ((hst3_lt R_TWO (by decide)).trans c2.2.2.1)
        ((hst3_lt R_ONE (by decide)).trans c2.2.1)
    set P := 2 ^ s
    have hP_bound : P ≤ 8 * m + 4 := by simp only [V, Vof] at *; omega
    have hQ_bound : P * P ≤ 64 * (m + 1) ^ 2 := by nlinarith only [hP_bound]
    have hMat_big : matBase m + 6 * (P * P) + 100 < M := by
      have hm1 := mem_bound_of_M hM
      simp only [matBase, hidBase, markBase, adjBase, curBase, offBase, degBase, Vof] at *
      nlinarith only [hM, hQ_bound]
    -- Compute matrix bases
    have hmb := eval_sBlock (M := M) phase2MatBasesList (by decide) st4
    set st5 := runStraight M phase2MatBasesList st4
    have hst5_lt24 : ∀ r < 24, st5.reg r = st4.reg r :=
      fun r hr => Eval.reg_unchanged_lt hmb (by decide) hr
    have hst4_lt23 : ∀ r < 23, st4.reg r = st2.reg r :=
      fun r hr => (hst4_fr r (by dsimp only [R_P]; omega) (by dsimp only [R_I]; omega)).trans (hst3_lt r hr)
    have hst5_lt23 : ∀ r < 23, st5.reg r = st2.reg r :=
      fun r hr => (hst5_lt24 r (by omega)).trans (hst4_lt23 r hr)
    have hst5_mem : st5.mem = st2.mem :=
      (Eval.mem_unchanged hmb (by decide)).trans (hst4_mem.trans hst3_mem)
    have hst4_zero : st4.reg R_ZERO = 0 := (hst4_lt23 R_ZERO (by decide)).trans c2.1
    have hst4_mat : st4.reg R_MAT = matBase m := (hst4_lt23 R_MAT (by decide)).trans l2.2.2.2.2.2.2.2.2.2.1
    have hmq : wordOp M .mul P P = P * P := wordOp_mul_eq (by omega)
    have hml : wordOp M .add (matBase m) 0 = matBase m := wordOp_add_eq (by omega)
    have hmr : wordOp M .add (matBase m) (P * P) = matBase m + P * P := wordOp_add_eq (by omega)
    have hmc : wordOp M .add (matBase m + P * P) (P * P) = matBase m + 2 * (P * P) := by
      rw [wordOp_add_eq (by omega)]; ring
    have hmw : wordOp M .add (matBase m + 2 * (P * P)) (P * P) = matBase m + 3 * (P * P) := by
      rw [wordOp_add_eq (by omega)]; ring
    have hm2q : wordOp M .add (P * P) (P * P) = 2 * (P * P) := by
      rw [wordOp_add_eq (by omega)]; ring
    have hm3q : wordOp M .add (2 * (P * P)) (P * P) = 3 * (P * P) := by
      rw [wordOp_add_eq (by omega)]; ring
    have hms : wordOp M .add (matBase m + 3 * (P * P)) (3 * (P * P)) = matBase m + 6 * (P * P) := by
      rw [wordOp_add_eq (by omega)]; ring
    have hhr5 : HeavyRegsOk m h P st5 := by
      refine ⟨(hst5_lt23 R_H (by decide)).trans h2_eq,
        (hst5_lt24 R_P (by decide)).trans hst4_P,
        by simp [st5, phase2MatBasesList, runStraight, hst4_P, hmq],
        by simp [st5, phase2MatBasesList, runStraight, hst4_mat, hst4_zero, hml],
        by simp [st5, phase2MatBasesList, runStraight, hst4_P, hst4_mat, hst4_zero, hmq, hml, hmr],
        by simp [st5, phase2MatBasesList, runStraight, hst4_P, hst4_mat, hst4_zero, hmq, hml, hmr, hmc],
        by simp [st5, phase2MatBasesList, runStraight, hst4_P, hst4_mat, hst4_zero, hmq, hml, hmr, hmc, hmw],
        by simp [st5, phase2MatBasesList, runStraight, hst4_P, hst4_mat, hst4_zero, hmq, hml, hmr, hmc, hmw, hm2q, hm3q, hms]⟩
    have c5 : ConstsOk M st5 := c2.of_reg_eq (fun r hr => hst5_lt23 r (by omega))
    have l5 : LayoutOk E Δ st5 := l2.of_reg_eq (fun r hr => hst5_lt23 r (by omega))
    obtain ⟨st7, tLR, hevLR, htLR, c7, l7, hr7, in7, csr7, hmem7, mark7, sTail7⟩ :=
      eval_phase2FillLR hE hh_pos hleP hM hMat_big c5 l5 hhr5
        (by rwa [hst5_mem]) (by rwa [hst5_mem])
        (by rw [hst5_mem]; exact hid2) (by rw [hst5_mem]; exact mark2)
        (by rw [hst5_mem]; exact mat2)
    have hall : Eval M phase2HeavyStmt st st7 (2 + (t1 + (1 + (2 + (tP + (8 + tLR)))))) :=
      Eval.seq hinit1 (Eval.seq hev1
        (Eval.ifLT_true (by rw [c2.1, h2_eq]; exact hh_pos)
          (Eval.seq hinitP (Eval.seq hwP (Eval.seq hmb hevLR)))))
    refine ⟨s, P, st7, _, hall, fun h0 => by omega, fun _ => ⟨rfl, hleP, hP2h, hsle⟩,
      by simp only [V, Vof] at *; omega, c7, l7, in7, csr7, hr7, hmem7, mark7, sTail7, hpres22 hall⟩
  · -- h = 0: else branch
    have hh0 : h = 0 := by omega
    have hels := eval_sBlock (M := M) [
        .const R_P 0, .const R_Q 0,
        .calc .add R_LBASE R_MAT R_ZERO, .calc .add R_RBASE R_MAT R_ZERO,
        .calc .add R_CBASE R_MAT R_ZERO, .calc .add R_WBASE R_MAT R_ZERO,
        .calc .add R_SBASE R_MAT R_ZERO] (by decide) st2
    set st3 := runStraight M [
        .const R_P 0, .const R_Q 0,
        .calc .add R_LBASE R_MAT R_ZERO, .calc .add R_RBASE R_MAT R_ZERO,
        .calc .add R_CBASE R_MAT R_ZERO, .calc .add R_WBASE R_MAT R_ZERO,
        .calc .add R_SBASE R_MAT R_ZERO] st2
    have hst3_lt23 : ∀ r < 23, st3.reg r = st2.reg r :=
      fun r hr => Eval.reg_unchanged_lt hels (by decide) hr
    have hst3_mem : st3.mem = st2.mem := Eval.mem_unchanged hels (by decide)
    have hml : wordOp M .add (matBase m) 0 = matBase m :=
      wordOp_add_eq (by simp only [matBase, hidBase, markBase, adjBase, curBase, offBase, degBase, Vof]; omega)
    have hmat2 : st2.reg R_MAT = matBase m := l2.2.2.2.2.2.2.2.2.2.1
    have hr3 : HeavyRegsOk m h 0 st3 :=
      ⟨(hst3_lt23 R_H (by decide)).trans h2_eq,
       by simp [st3, runStraight], by simp [st3, runStraight],
       by simp [st3, runStraight, hmat2, c2.1, hml],
       by simp [st3, runStraight, hmat2, c2.1, hml],
       by simp [st3, runStraight, hmat2, c2.1, hml],
       by simp [st3, runStraight, hmat2, c2.1, hml],
       by simp [st3, runStraight, hmat2, c2.1, hml]⟩
    have hall : Eval M phase2HeavyStmt st st3 (2 + (t1 + (1 + 7 + 1))) :=
      Eval.seq hinit1 (Eval.seq hev1 (Eval.ifLT_false (by rw [c2.1, h2_eq]; exact hh_pos) hels))
    refine ⟨0, 0, st3, _, hall, fun _ => rfl, fun hpos => absurd hpos hh_pos,
      by simp only [V, Vof] at *; omega,
      c2.of_reg_eq (fun r hr => hst3_lt23 r (by omega)),
      l2.of_reg_eq (fun r hr => hst3_lt23 r (by omega)),
      by rwa [hst3_mem], by rwa [hst3_mem], hr3,
      ⟨by rw [hst3_mem]; exact hid2, fun hpos => absurd hpos hh_pos⟩,
      by rw [hst3_mem]; exact mark2,
      fun a ha => by rw [hst3_mem]; exact mat2 a (by simpa using ha),
      hpres22 hall⟩

/-! ### Phase 3: Light-Touching Triangles via Marker Array and Heavy Lookup -/

def addSignStmt (rA rB rC : ℕ) : Stmt :=
  stmts [
    sBlock [
      .calc .add R_LT1 rA rB,
      .calc .add R_LT1 R_LT1 rC,
      .calc .rem R_LT2 R_LT1 R_TWO
    ],
    .ifLT R_LT2 R_ONE (sAdd R_ACC R_ACC R_ONE) (sSub R_ACC R_ACC R_ONE)
  ]

def phase3MarkBody : Stmt := sBlock [
  .calc .add R_LT1 R_ADJ R_LXP,
  .load R_LT2 R_LT1,
  .calc .add R_LT3 R_MARK R_LT2,
  .store R_LT3 R_LX1
]

def phase3BranchAZBody : Stmt :=
  stmts [
    sBlock [
      .calc .add R_LT1 R_ADJ R_LYP,
      .load R_LZ R_LT1,
      .calc .add R_LT2 R_MARK R_LZ,
      .load R_LT2 R_LT2
    ],
    ifEQ R_LT2 R_LX1
      (stmts [
        sBlock [.calc .add R_LT1 R_DEG R_LZ, .load R_LDEGZ R_LT1],
        .ifLT R_DELTA R_LDEGZ
          (addSignStmt R_LX R_LY R_LZ)
          (.ifLT R_LY R_LZ (addSignStmt R_LX R_LY R_LZ) .nop)
      ])
      .nop
  ]

def phase3BranchA : Stmt :=
  .ifLT R_LX R_LY
    (stmts [
      sBlock [
        .calc .add R_LT1 R_OFF R_LY,
        .load R_LYP R_LT1,
        .calc .add R_LT1 R_LT1 R_ONE,
        .load R_LYEND R_LT1
      ],
      whileInc R_LYP R_LYEND R_ONE phase3BranchAZBody
    ])
    .nop

def phase3BranchBZCheck : Stmt :=
  stmts [
    sBlock [
      .calc .add R_LT1 R_HID R_LZ,
      .load R_LT1 R_LT1,
      .calc .mul R_LT2 R_LHIDY R_P,
      .calc .add R_LT2 R_LT2 R_LT1,
      .calc .add R_LT3 R_LBASE R_LT2,
      .load R_LT4 R_LT3
    ],
    .ifLT R_ZERO R_LT4 (addSignStmt R_LX R_LY R_LZ) .nop
  ]

def phase3BranchBZBody : Stmt :=
  stmts [
    sBlock [
      .calc .add R_LT1 R_ADJ R_LYP,
      .load R_LZ R_LT1,
      .calc .add R_LT2 R_DEG R_LZ,
      .load R_LDEGZ R_LT2
    ],
    .ifLT R_DELTA R_LDEGZ
      (.ifLT R_LY R_LZ phase3BranchBZCheck .nop)
      .nop
  ]

def phase3BranchB : Stmt :=
  stmts [
    sBlock [
      .calc .add R_LT1 R_HID R_LY,
      .load R_LHIDY R_LT1,
      .calc .add R_LT2 R_OFF R_LX,
      .load R_LYP R_LT2
    ],
    whileInc R_LYP R_LXEND R_ONE phase3BranchBZBody
  ]

def phase3YBody : Stmt :=
  stmts [
    sBlock [
      .calc .add R_LT1 R_ADJ R_LXP,
      .load R_LY R_LT1,
      .calc .add R_LT2 R_DEG R_LY,
      .load R_LDEGY R_LT2
    ],
    ifLE R_LDEGY R_DELTA phase3BranchA phase3BranchB
  ]

def phase3XBody : Stmt :=
  stmts [
    sBlock [.calc .add R_LT1 R_DEG R_LX, .load R_LDEGX R_LT1],
    ifLE R_LDEGX R_DELTA
      (stmts [
        sBlock [
          .calc .add R_LX1 R_LX R_ONE,
          .calc .add R_LT1 R_OFF R_LX,
          .load R_LXP R_LT1,
          .calc .add R_LT1 R_LT1 R_ONE,
          .load R_LXEND R_LT1
        ],
        whileInc R_LXP R_LXEND R_ONE phase3MarkBody,
        sBlock [.calc .add R_LT1 R_OFF R_LX, .load R_LXP R_LT1],
        whileInc R_LXP R_LXEND R_ONE phase3YBody
      ])
      .nop
  ]

def phase3LightStmt : Stmt :=
  stmts [sConst R_LX 0, whileInc R_LX R_V R_ONE phase3XBody]

lemma eval_addSign {M : ℕ} (hM : 2 < M) {st : State}
    (h1 : st.reg R_ONE = 1) (h2 : st.reg R_TWO = 2)
    (hsum_lt : st.reg R_LX + st.reg R_LY + st.reg R_LZ < M) :
    ∃ st' t, Eval M (addSignStmt R_LX R_LY R_LZ) st st' t ∧
      t ≤ 6 ∧ st'.mem = st.mem ∧
      (∀ r, r ≠ R_ACC → r ≠ R_LT1 → r ≠ R_LT2 → st'.reg r = st.reg r) ∧
      (st'.reg R_ACC : ZMod M) = (st.reg R_ACC : ZMod M) +
        ((((-1 : ℤ) ^ (st.reg R_LX + st.reg R_LY + st.reg R_LZ)) : ℤ) : ZMod M) := by
  set x := st.reg R_LX
  set y := st.reg R_LY
  set z := st.reg R_LZ
  have hb1 := eval_sBlock (M := M)
    [.calc .add R_LT1 R_LX R_LY, .calc .add R_LT1 R_LT1 R_LZ, .calc .rem R_LT2 R_LT1 R_TWO]
    (by decide) st
  set s1 := runStraight M
    [.calc .add R_LT1 R_LX R_LY, .calc .add R_LT1 R_LT1 R_LZ, .calc .rem R_LT2 R_LT1 R_TWO] st
  have hs1_mem : s1.mem = st.mem := Eval.mem_unchanged hb1 (by decide)
  have hs1_fr : ∀ r, r ≠ R_LT1 → r ≠ R_LT2 → s1.reg r = st.reg r := by
    intro r hr1 hr2
    simp [s1, runStraight, hr1, hr2]
  have hxy : wordOp M .add x y = x + y := wordOp_add_eq (by omega)
  have hxyz : wordOp M .add (x + y) z = x + y + z := wordOp_add_eq hsum_lt
  have hs1_t2 : s1.reg R_LT2 = (x + y + z) % 2 := by
    simp only [s1, runStraight, List.foldl_cons, List.foldl_nil, stepInstr_calc_reg]
    norm_num [R_LT1, R_LT2, R_LX, R_LY, R_LZ, R_TWO]
    rw [show st.reg R_LX = x from rfl, show st.reg R_LY = y from rfl,
        show st.reg R_LZ = z from rfl, h2, hxy, hxyz]
    simp [wordOp]
  have hs1_1 : s1.reg R_ONE = 1 := (hs1_fr R_ONE (by decide) (by decide)).trans h1
  have hs1_acc : s1.reg R_ACC = st.reg R_ACC := hs1_fr R_ACC (by decide) (by decide)
  by_cases hpar : (x + y + z) % 2 < 1
  · have heven : Even (x + y + z) := Nat.even_iff.mpr (by omega)
    have hadd := Eval.binop (M := M) .add R_ACC R_ACC R_ONE s1
    refine ⟨_, 3 + (1 + 1), Eval.seq hb1 (Eval.ifLT_true (by rw [hs1_t2, hs1_1]; exact hpar) hadd),
      by omega, hs1_mem, fun r hr1 hr2 hr3 => by simp [Function.update_of_ne hr1, hs1_fr r hr2 hr3], ?_⟩
    simp only [Function.update_self, hs1_acc, hs1_1, wordOp_add_zmod, Nat.cast_one]
    have hpow : ((((-1 : ℤ) ^ (x + y + z)) : ℤ) : ZMod M) = 1 := by
      rw [Even.neg_one_pow heven]; simp
    rw [hpow]
  · have hodd : Odd (x + y + z) := Nat.odd_iff.mpr (by omega)
    have hsub := Eval.binop (M := M) .sub R_ACC R_ACC R_ONE s1
    refine ⟨_, 3 + (1 + 1 + 1), Eval.seq hb1 (Eval.ifLT_false (by rw [hs1_t2, hs1_1]; exact hpar) hsub),
      by omega, hs1_mem, fun r hr1 hr2 hr3 => by simp [Function.update_of_ne hr1, hs1_fr r hr2 hr3], ?_⟩
    simp only [Function.update_self, hs1_acc, hs1_1, wordOp_sub_zmod (by omega : 1 ≤ M), Nat.cast_one]
    have hpow : ((((-1 : ℤ) ^ (x + y + z)) : ℤ) : ZMod M) = -1 := by
      rw [Odd.neg_one_pow hodd]; simp
    rw [hpow]; ring

lemma mem_nbrs_lt_V {E : List (ℕ × ℕ)} (hE : ValidEdges E) {u w : ℕ} (hw : w ∈ nbrs E u) :
    w < Vof E.length := by
  rw [mem_nbrs_iff (fun e he => (hE.2 e he).1)] at hw
  simp only [Vof]
  rcases hw with h | h
  · have := hE.2 (u, w) h; omega
  · have := hE.2 (w, u) h; omega

lemma eval_phase3Mark {M : ℕ} {E : List (ℕ × ℕ)} (hE : ValidEdges E) {Δ x : ℕ}
    (hxV : x < Vof E.length) (hM : 1000 * (E.length + 1) ^ 2 + 1000 < M)
    {st : State} (hc : ConstsOk M st) (hl : LayoutOk E Δ st) (hcsr : CSROk E st.mem)
    (hx : st.reg R_LX = x) (hx1 : st.reg R_LX1 = x + 1)
    (hxp : st.reg R_LXP = offE E x) (hxend : st.reg R_LXEND = offE E (x + 1))
    (hmark_le : ∀ w < Vof E.length, st.mem (markBase E.length + w) ≤ x) :
    ∃ st' t, Eval M (whileInc R_LXP R_LXEND R_ONE phase3MarkBody) st st' t ∧
      t ≤ 7 * degE E x + 2 ∧
      (∀ w < Vof E.length, st'.mem (markBase E.length + w) ≤ x + 1 ∧
        (st'.mem (markBase E.length + w) = x + 1 ↔ w ∈ nbrs E x)) ∧
      (∀ a, (a < markBase E.length ∨ hidBase E.length ≤ a) → st'.mem a = st.mem a) ∧
      (∀ r, r < 58 → r ≠ R_LXP → st'.reg r = st.reg r) := by
  set m := E.length
  set V := Vof m
  have hMlin : 100 * m + 100 < M := by nlinarith only [hM]
  have hoff_le : offE E (x + 1) ≤ 2 * m := offE_le_two_mul hE (by simp only [V, Vof] at *; omega)
  let InvM (p : ℕ) (s : State) : Prop :=
    offE E x ≤ p ∧ s.reg R_LXEND = offE E (x + 1) ∧
    ConstsOk M s ∧ LayoutOk E Δ s ∧ CSROk E s.mem ∧
    s.reg R_LX = x ∧ s.reg R_LX1 = x + 1 ∧
    (∀ w < V, s.mem (markBase m + w) ≤ x + 1 ∧
      (s.mem (markBase m + w) = x + 1 ↔ w ∈ (nbrs E x).take (p - offE E x))) ∧
    (∀ a, (a < markBase m ∨ hidBase m ≤ a) → s.mem a = st.mem a)
  have hres := eval_whileInc (M := M) (idx := R_LXP) (stop := R_LXEND) (rOne := R_ONE)
    (body := phase3MarkBody) InvM (fun _ => 4) (by decide) (by decide) (by
      intro p s ⟨hge, hsend, sc, sl, scsr, slx, slx1, smark, smem⟩ sp sone hplt _
      have hp_lt : p < offE E (x + 1) := by rwa [hsend] at hplt
      set idx := p - offE E x
      have hidx_lt : idx < degE E x := by rw [offE_succ] at hp_lt; omega
      have hp_eq : offE E x + idx = p := by omega
      have hw_eq : s.mem (adjBase m + p) = (nbrs E x)[idx] := by
        rw [← hp_eq, ← Nat.add_assoc, scsr.2.2 x hxV idx hidx_lt,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]; rfl
      set w := (nbrs E x)[idx]
      have hwV : w < V := mem_nbrs_lt_V hE (List.getElem_mem hidx_lt)
      have hbody := eval_sBlock (M := M) [
          .calc .add R_LT1 R_ADJ R_LXP, .load R_LT2 R_LT1,
          .calc .add R_LT3 R_MARK R_LT2, .store R_LT3 R_LX1] (by decide) s
      set s' := runStraight M [
          .calc .add R_LT1 R_ADJ R_LXP, .load R_LT2 R_LT1,
          .calc .add R_LT3 R_MARK R_LT2, .store R_LT3 R_LX1] s
      have hs'_lt58 : ∀ r < 58, s'.reg r = s.reg r :=
        fun r hr => Eval.reg_unchanged_lt hbody (by decide) hr
      have ha1 : wordOp M .add (adjBase m) p = adjBase m + p :=
        wordOp_add_eq (by simp only [adjBase, curBase, offBase, degBase, V, Vof] at *; omega)
      have ha2 : wordOp M .add (markBase m) w = markBase m + w :=
        wordOp_add_eq (by simp only [markBase, adjBase, curBase, offBase, degBase, V, Vof] at *; omega)
      have hadj_reg : s.reg R_ADJ = adjBase m := sl.2.2.2.2.2.2.1
      have hmark_reg : s.reg R_MARK = markBase m := sl.2.2.2.2.2.2.2.1
      have hmem' : s'.mem = Function.update s.mem (markBase m + w) (x + 1) := by
        simp [s', runStraight, hadj_reg, hmark_reg, sp, slx1, ha1, hw_eq, w, ha2]
      refine ⟨s', 4, hbody, le_refl _, (hs'_lt58 R_LXP (by decide)).trans sp,
        hs'_lt58 R_LXEND (by decide), (hs'_lt58 R_ONE (by decide)).trans sone, ?_⟩
      refine ⟨by omega, by simp [Function.update_of_ne (by decide : R_LXEND ≠ R_LXP), hs'_lt58 R_LXEND (by decide), hsend],
        sc.of_reg_eq (fun r hr => by simp [Function.update_of_ne (show r ≠ R_LXP by dsimp only [R_LXP]; omega), hs'_lt58 r (by omega)]),
        sl.of_reg_eq (fun r hr => by simp [Function.update_of_ne (show r ≠ R_LXP by dsimp only [R_LXP]; omega), hs'_lt58 r (by omega)]),
        scsr.of_mem_eq_lt hE (fun a ha => by rw [hmem', Function.update_of_ne (by dsimp only [m] at *; omega)]),
        by simp [Function.update_of_ne (by decide : R_LX ≠ R_LXP), hs'_lt58 R_LX (by decide), slx],
        by simp [Function.update_of_ne (by decide : R_LX1 ≠ R_LXP), hs'_lt58 R_LX1 (by decide), slx1],
        fun z hz => by
          have hsub : p + 1 - offE E x = idx + 1 := by omega
          have htake : (nbrs E x).take (idx + 1) = (nbrs E x).take idx ++ [w] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hidx_lt]; rfl
          rw [hmem', hsub, htake, List.mem_append, List.mem_singleton]
          by_cases hzw : z = w
          · subst hzw; simp
          · rw [Function.update_of_ne (by omega)]
            have h := smark z hz
            exact ⟨h.1, by rw [h.2]; simp [hzw, idx]⟩,
        fun a ha => by
          rw [hmem', Function.update_of_ne (by simp only [hidBase, markBase, V, Vof] at *; omega)]
          exact smem a ha⟩)
    (lo := offE E x) (hi := offE E (x + 1)) (st := st)
    (by rw [offE_succ]; omega) (by omega) hxp hxend hc.2.1
    ⟨le_refl _, hxend, hc, hl, hcsr, hx, hx1,
     fun w hw => ⟨by have := hmark_le w hw; omega, by simp; have := hmark_le w hw; omega⟩,
     fun _ _ => rfl⟩
  obtain ⟨st', t, hev, ht, _, _, _, ⟨_, _, _, _, _, _, _, hmark', hmem'⟩⟩ := hres
  have hsum : ∑ _i ∈ Finset.Ico (offE E x) (offE E (x + 1)), (4 + 3) = 7 * degE E x := by
    rw [Finset.sum_const, Nat.card_Ico, offE_succ, Nat.add_sub_cancel_left]; ring
  rw [hsum] at ht
  refine ⟨st', t, hev, by omega, fun w hw => ?_, hmem', fun r hr hne => ?_⟩
  · have h := hmark' w hw
    have hsub : offE E (x + 1) - offE E x = (nbrs E x).length := by
      rw [offE_succ, Nat.add_sub_cancel_left]; rfl
    rw [hsub, List.take_length] at h
    exact h
  · dsimp only [R_LXP] at hne
    by_cases hlt : r < 52
    · exact Eval.reg_unchanged_range hev (by decide : (whileInc R_LXP R_LXEND R_ONE phase3MarkBody).writesRegRange 0 52 = false) (Nat.zero_le _) hlt
    · exact Eval.reg_unchanged_range hev (by decide : (whileInc R_LXP R_LXEND R_ONE phase3MarkBody).writesRegRange 53 58 = false) (by omega) hr

lemma eval_phase3BranchA {M : ℕ} {E : List (ℕ × ℕ)} (hE : ValidEdges E) {Δ x y : ℕ}
    (hxV : x < Vof E.length) (hyV : y < Vof E.length)
    (hM : 1000 * (E.length + 1) ^ 2 + 1000 < M)
    {st : State} (hc : ConstsOk M st) (hl : LayoutOk E Δ st) (hcsr : CSROk E st.mem)
    (hx : st.reg R_LX = x) (hx1 : st.reg R_LX1 = x + 1) (hy : st.reg R_LY = y)
    (hmark : ∀ w < Vof E.length, st.mem (markBase E.length + w) = x + 1 ↔ w ∈ nbrs E x) :
    ∃ st' t, Eval M phase3BranchA st st' t ∧
      t ≤ 25 * degE E y + 10 ∧
      st'.mem = st.mem ∧
      (∀ r < 21, st'.reg r = st.reg r) ∧
      (∀ r, 22 ≤ r → r < 55 → st'.reg r = st.reg r) ∧
      (st'.reg R_ACC : ZMod M) = (st.reg R_ACC : ZMod M) +
        ((if x < y then
            ((nbrs E y).map (fun z =>
              if z ∈ nbrs E x ∧ (Δ < degE E z ∨ y < z) then (-1 : ℤ) ^ (x + y + z) else 0)).sum
          else 0 : ℤ) : ZMod M) := by
  set m := E.length
  set V := Vof m
  have hMlin : 100 * m + 100 < M := by nlinarith only [hM]
  by_cases hxy : x < y
  · have hb_off := eval_sBlock (M := M)
      [.calc .add R_LT1 R_OFF R_LY, .load R_LYP R_LT1,
       .calc .add R_LT1 R_LT1 R_ONE, .load R_LYEND R_LT1] (by decide) st
    set s1 := runStraight M
      [.calc .add R_LT1 R_OFF R_LY, .load R_LYP R_LT1,
       .calc .add R_LT1 R_LT1 R_ONE, .load R_LYEND R_LT1] st
    have hs1_lt55 : ∀ r < 55, s1.reg r = st.reg r :=
      fun r hr => Eval.reg_unchanged_lt hb_off (by decide) hr
    have hs1_mem : s1.mem = st.mem := Eval.mem_unchanged hb_off (by decide)
    have hoff_reg : st.reg R_OFF = offBase m := hl.2.2.2.2.1
    have ha1 : wordOp M .add (offBase m) y = offBase m + y :=
      wordOp_add_eq (by simp only [offBase, degBase, V, Vof] at *; omega)
    have ha2 : wordOp M .add (offBase m + y) 1 = offBase m + (y + 1) := by
      rw [wordOp_add_eq (by simp only [offBase, degBase, V, Vof] at *; omega)]; omega
    have hmem_oy : st.mem (offBase m + y) = offE E y := hcsr.2.1 y (Nat.le_of_lt hyV)
    have hmem_oy1 : st.mem (offBase m + (y + 1)) = offE E (y + 1) := hcsr.2.1 (y + 1) hyV
    have hs1_yp : s1.reg R_LYP = offE E y := by
      simp [s1, runStraight, hoff_reg, hy, ha1, hmem_oy]
    have hs1_yend : s1.reg R_LYEND = offE E (y + 1) := by
      simp [s1, runStraight, hoff_reg, hy, hc.2.1, ha1, ha2, hmem_oy1]
    have hoffy_le : offE E (y + 1) ≤ 2 * m := offE_le_two_mul hE (by simp only [V, Vof] at *; omega)
    let partA (k : ℕ) : ℤ :=
      (((nbrs E y).take k).map (fun z =>
        if z ∈ nbrs E x ∧ (Δ < degE E z ∨ y < z) then (-1 : ℤ) ^ (x + y + z) else 0)).sum
    let InvA (p : ℕ) (s : State) : Prop :=
      offE E y ≤ p ∧ s.reg R_LYEND = offE E (y + 1) ∧
      s.mem = st.mem ∧
      (∀ r < 21, s.reg r = st.reg r) ∧
      (∀ r, 22 ≤ r → r < 55 → s.reg r = st.reg r) ∧
      (s.reg R_ACC : ZMod M) = (st.reg R_ACC : ZMod M) + (partA (p - offE E y) : ZMod M)
    have hloop := eval_whileInc (M := M) (idx := R_LYP) (stop := R_LYEND) (rOne := R_ONE)
      (body := phase3BranchAZBody) InvA (fun _ => 21) (by decide) (by decide) (by
        intro p s ⟨hge, hsend, smem, slt21, sr22, sacc⟩ sp sone hplt _
        have hp_lt : p < offE E (y + 1) := by rwa [hsend] at hplt
        set idx := p - offE E y
        have hidx_lt : idx < degE E y := by rw [offE_succ] at hp_lt; omega
        have hp_eq : offE E y + idx = p := by omega
        set z := (nbrs E y)[idx]
        have hzV : z < V := mem_nbrs_lt_V hE (List.getElem_mem hidx_lt)
        have hmem_z : s.mem (adjBase m + p) = z := by
          rw [smem, ← hp_eq, ← Nat.add_assoc, hcsr.2.2 y hyV idx hidx_lt,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]; rfl
        have hpart_succ : partA (p + 1 - offE E y) = partA idx +
            if z ∈ nbrs E x ∧ (Δ < degE E z ∨ y < z) then (-1 : ℤ) ^ (x + y + z) else 0 := by
          have hsub : p + 1 - offE E y = idx + 1 := by omega
          have htake : (nbrs E y).take (idx + 1) = (nbrs E y).take idx ++ [z] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hidx_lt]; rfl
          dsimp only [partA]
          rw [hsub, htake, List.map_append, List.sum_append]
          simp
        -- Step 1: load z and mark[z]
        have hb1 := eval_sBlock (M := M)
          [.calc .add R_LT1 R_ADJ R_LYP, .load R_LZ R_LT1,
           .calc .add R_LT2 R_MARK R_LZ, .load R_LT2 R_LT2] (by decide) s
        set t1 := runStraight M
          [.calc .add R_LT1 R_ADJ R_LYP, .load R_LZ R_LT1,
           .calc .add R_LT2 R_MARK R_LZ, .load R_LT2 R_LT2] s
        have ht1_lt57 : ∀ r < 57, t1.reg r = s.reg r :=
          fun r hr => Eval.reg_unchanged_lt hb1 (by decide) hr
        have ht1_mem : t1.mem = st.mem := (Eval.mem_unchanged hb1 (by decide)).trans smem
        have hadj_reg : s.reg R_ADJ = adjBase m := (slt21 R_ADJ (by decide)).trans hl.2.2.2.2.2.2.1
        have hmark_reg : s.reg R_MARK = markBase m := (slt21 R_MARK (by decide)).trans hl.2.2.2.2.2.2.2.1
        have ha_adj : wordOp M .add (adjBase m) p = adjBase m + p :=
          wordOp_add_eq (by simp only [adjBase, curBase, offBase, degBase, V, Vof] at *; omega)
        have ha_mk : wordOp M .add (markBase m) z = markBase m + z :=
          wordOp_add_eq (by simp only [markBase, adjBase, curBase, offBase, degBase, V, Vof] at *; omega)
        have ht1_z : t1.reg R_LZ = z := by simp [t1, runStraight, hadj_reg, sp, ha_adj, hmem_z]
        have ht1_mk : t1.reg R_LT2 = st.mem (markBase m + z) := by
          simp [t1, runStraight, hadj_reg, hmark_reg, sp, ha_adj, hmem_z, ha_mk, smem]
        have ht1_x1 : t1.reg R_LX1 = x + 1 := (ht1_lt57 R_LX1 (by decide)).trans ((sr22 R_LX1 (by decide) (by decide)).trans hx1)
        -- Step 2: branch on mark[z] = x + 1 (ifEQ)
        by_cases hzx : z ∈ nbrs E x
        · have hmk_eq : st.mem (markBase m + z) = x + 1 := (hmark z hzV).mpr hzx
          -- Load deg[z]
          have hb2 := eval_sBlock (M := M) [.calc .add R_LT1 R_DEG R_LZ, .load R_LDEGZ R_LT1] (by decide) t1
          set t2 := runStraight M [.calc .add R_LT1 R_DEG R_LZ, .load R_LDEGZ R_LT1] t1
          have ht2_lt58 : ∀ r < 58, t2.reg r = t1.reg r :=
            fun r hr => Eval.reg_unchanged_lt hb2 (by decide) hr
          have ht2_mem : t2.mem = st.mem := (Eval.mem_unchanged hb2 (by decide)).trans ht1_mem
          have hdeg_reg : t1.reg R_DEG = degBase m := (ht1_lt57 R_DEG (by decide)).trans ((slt21 R_DEG (by decide)).trans hl.2.2.2.1)
          have ha_deg : wordOp M .add (degBase m) z = degBase m + z :=
            wordOp_add_eq (by simp only [degBase, V, Vof] at *; omega)
          have hmem_dz : st.mem (degBase m + z) = degE E z := hcsr.1 z hzV
          have ht2_dz : t2.reg R_LDEGZ = degE E z := by
            simp [t2, runStraight, hdeg_reg, ht1_z, ha_deg, ht1_mem, hmem_dz]
          have ht2_del : t2.reg R_DELTA = Δ := (ht2_lt58 R_DELTA (by decide)).trans ((ht1_lt57 R_DELTA (by decide)).trans ((slt21 R_DELTA (by decide)).trans hl.2.2.2.2.2.2.2.2.2.2))
          have ht2_x : t2.reg R_LX = x := (ht2_lt58 R_LX (by decide)).trans ((ht1_lt57 R_LX (by decide)).trans ((sr22 R_LX (by decide) (by decide)).trans hx))
          have ht2_y : t2.reg R_LY = y := (ht2_lt58 R_LY (by decide)).trans ((ht1_lt57 R_LY (by decide)).trans ((sr22 R_LY (by decide) (by decide)).trans hy))
          have ht2_z : t2.reg R_LZ = z := (ht2_lt58 R_LZ (by decide)).trans ht1_z
          have ht2_1 : t2.reg R_ONE = 1 := (ht2_lt58 R_ONE (by decide)).trans ((ht1_lt57 R_ONE (by decide)).trans sone)
          have ht2_2 : t2.reg R_TWO = 2 := (ht2_lt58 R_TWO (by decide)).trans ((ht1_lt57 R_TWO (by decide)).trans ((slt21 R_TWO (by decide)).trans hc.2.2.1))
          have ht2_acc : t2.reg R_ACC = s.reg R_ACC := (ht2_lt58 R_ACC (by decide)).trans (ht1_lt57 R_ACC (by decide))
          have hinner : ∃ t3 ti, Eval M (.ifLT R_DELTA R_LDEGZ (addSignStmt R_LX R_LY R_LZ) (.ifLT R_LY R_LZ (addSignStmt R_LX R_LY R_LZ) .nop)) t2 t3 ti ∧
              ti ≤ 10 ∧ t3.mem = st.mem ∧
              (∀ r < 57, r ≠ R_ACC → t3.reg r = t2.reg r) ∧
              (t3.reg R_ACC : ZMod M) = (s.reg R_ACC : ZMod M) +
                ((if Δ < degE E z ∨ y < z then (-1 : ℤ) ^ (x + y + z) else 0 : ℤ) : ZMod M) := by
            by_cases hdz : Δ < degE E z
            · obtain ⟨t3, ts, hadd, hts, ht3m, ht3fr, ht3acc⟩ :=
                eval_addSign (M := M) (by omega) ht2_1 ht2_2 (by rw [ht2_x, ht2_y, ht2_z]; simp only [V, Vof, m] at *; omega)
              refine ⟨t3, 1 + ts, Eval.ifLT_true (by rw [ht2_del, ht2_dz]; exact hdz) hadd,
                by omega, ht3m.trans ht2_mem,
                fun r hr hne => ht3fr r hne (by dsimp only [R_LT1]; omega) (by dsimp only [R_LT2]; omega), ?_⟩
              rw [ht3acc, ht2_acc, ht2_x, ht2_y, ht2_z, if_pos (Or.inl hdz)]
            · by_cases hyz : y < z
              · obtain ⟨t3, ts, hadd, hts, ht3m, ht3fr, ht3acc⟩ :=
                  eval_addSign (M := M) (by omega) ht2_1 ht2_2 (by rw [ht2_x, ht2_y, ht2_z]; simp only [V, Vof, m] at *; omega)
                refine ⟨t3, 1 + (1 + ts) + 1,
                  Eval.ifLT_false (by rw [ht2_del, ht2_dz]; exact hdz)
                    (Eval.ifLT_true (by rw [ht2_y, ht2_z]; exact hyz) hadd),
                  by omega, ht3m.trans ht2_mem,
                  fun r hr hne => ht3fr r hne (by dsimp only [R_LT1]; omega) (by dsimp only [R_LT2]; omega), ?_⟩
                rw [ht3acc, ht2_acc, ht2_x, ht2_y, ht2_z, if_pos (Or.inr hyz)]
              · refine ⟨t2, 1 + (1 + 0 + 1) + 1,
                  Eval.ifLT_false (by rw [ht2_del, ht2_dz]; exact hdz)
                    (Eval.ifLT_false (by rw [ht2_y, ht2_z]; exact hyz) (Eval.nop t2)),
                  by omega, ht2_mem, fun _ _ _ => rfl, ?_⟩
                rw [ht2_acc, if_neg (by tauto)]; simp
          obtain ⟨t3, ti, hi_ev, hti, ht3m, ht3fr, ht3acc⟩ := hinner
          have hthen : Eval M _ t1 t3 (2 + ti) := Eval.seq hb2 hi_ev
          have heq_ev : Eval M (ifEQ R_LT2 R_LX1 _ .nop) t1 t3 (1 + (1 + (2 + ti) + 1) + 1) :=
            Eval.ifLT_false (by rw [ht1_mk, ht1_x1, hmk_eq]; omega)
              (Eval.ifLT_false (by rw [ht1_mk, ht1_x1, hmk_eq]; omega) hthen)
          have hbody : Eval M phase3BranchAZBody s t3 (4 + (1 + (1 + (2 + ti) + 1) + 1)) :=
            Eval.seq hb1 heq_ev
          have ht3_s : ∀ r < 57, r ≠ R_ACC → t3.reg r = s.reg r := fun r hr hne =>
            ((ht3fr r hr hne).trans (ht2_lt58 r (by omega))).trans (ht1_lt57 r hr)
          refine ⟨t3, _, hbody, by omega,
            (ht3_s R_LYP (by decide) (by decide)).trans sp,
            ht3_s R_LYEND (by decide) (by decide),
            (ht3_s R_ONE (by decide) (by decide)).trans sone,
            by omega, by simp [Function.update_of_ne (by decide : R_LYEND ≠ R_LYP), ht3_s R_LYEND (by decide) (by decide), hsend],
            ht3m,
            fun r hr => by simp [Function.update_of_ne (show r ≠ R_LYP by dsimp only [R_LYP]; omega), ht3_s r (by omega) (by dsimp only [R_ACC]; omega), slt21 r hr],
            fun r hr1 hr2 => by simp [Function.update_of_ne (show r ≠ R_LYP by dsimp only [R_LYP]; omega), ht3_s r (by omega) (by dsimp only [R_ACC]; omega), sr22 r hr1 hr2], ?_⟩
          simp only [Function.update_of_ne (by decide : R_ACC ≠ R_LYP)]
          rw [ht3acc, sacc, hpart_succ]
          by_cases hc1 : Δ < degE E z ∨ y < z
          · simp only [hzx, hc1, and_self, ↓reduceIte]; push_cast; ring
          · simp only [hzx, hc1, and_false, ↓reduceIte]; push_cast; ring
        · -- z ∉ nbrs E x: mark[z] ≠ x + 1
          have hmk_ne : st.mem (markBase m + z) ≠ x + 1 := fun h => hzx ((hmark z hzV).mp h)
          have hne_ev : ∀ thn, ∃ te, Eval M (ifEQ R_LT2 R_LX1 thn .nop) t1 t1 te ∧ te ≤ 4 := by
            intro thn
            rcases lt_or_gt_of_ne hmk_ne with hlt | hgt
            · exact ⟨1 + 0, Eval.ifLT_true (by rw [ht1_mk, ht1_x1]; exact hlt) (Eval.nop t1), by omega⟩
            · exact ⟨1 + (1 + 0) + 1, Eval.ifLT_false (by rw [ht1_mk, ht1_x1]; omega)
                (Eval.ifLT_true (by rw [ht1_mk, ht1_x1]; exact hgt) (Eval.nop t1)), by omega⟩
          obtain ⟨te, hte_ev, hte⟩ := hne_ev _
          have hbody : Eval M phase3BranchAZBody s t1 (4 + te) := Eval.seq hb1 hte_ev
          refine ⟨t1, _, hbody, by omega,
            (ht1_lt57 R_LYP (by decide)).trans sp,
            ht1_lt57 R_LYEND (by decide),
            (ht1_lt57 R_ONE (by decide)).trans sone,
            by omega, by simp [Function.update_of_ne (by decide : R_LYEND ≠ R_LYP), ht1_lt57 R_LYEND (by decide), hsend],
            ht1_mem,
            fun r hr => by simp [Function.update_of_ne (show r ≠ R_LYP by dsimp only [R_LYP]; omega), ht1_lt57 r (by omega), slt21 r hr],
            fun r hr1 hr2 => by simp [Function.update_of_ne (show r ≠ R_LYP by dsimp only [R_LYP]; omega), ht1_lt57 r (by omega), sr22 r hr1 hr2], ?_⟩
          simp only [Function.update_of_ne (by decide : R_ACC ≠ R_LYP), ht1_lt57 R_ACC (by decide)]
          rw [sacc, hpart_succ, if_neg (by tauto), add_zero])
      (lo := offE E y) (hi := offE E (y + 1)) (st := s1)
      (by rw [offE_succ]; omega) (by omega) hs1_yp hs1_yend ((hs1_lt55 R_ONE (by decide)).trans hc.2.1)
      ⟨le_refl _, hs1_yend, hs1_mem, fun r hr => hs1_lt55 r (by omega),
       fun r _ hr => hs1_lt55 r hr, by simp [partA, hs1_lt55 R_ACC (by decide)]⟩
    obtain ⟨s2, tA, hevA, htA, _, _, _, ⟨_, _, hs2m, hs2lt21, hs2r22, hs2acc⟩⟩ := hloop
    have hsumA : ∑ _i ∈ Finset.Ico (offE E y) (offE E (y + 1)), (21 + 3) = 24 * degE E y := by
      rw [Finset.sum_const, Nat.card_Ico, offE_succ, Nat.add_sub_cancel_left]; ring
    rw [hsumA] at htA
    have hsubA : offE E (y + 1) - offE E y = (nbrs E y).length := by
      rw [offE_succ, Nat.add_sub_cancel_left]; rfl
    rw [hsubA] at hs2acc
    simp only [partA, List.take_length] at hs2acc
    refine ⟨s2, 1 + (4 + tA), Eval.ifLT_true (by rw [hx, hy]; exact hxy) (Eval.seq hb_off hevA),
      by omega, hs2m, hs2lt21, hs2r22, by rw [if_pos hxy]; exact hs2acc⟩
  · refine ⟨st, 1 + 0 + 1, Eval.ifLT_false (by rw [hx, hy]; exact hxy) (Eval.nop st),
      by omega, rfl, fun _ _ => rfl, fun _ _ _ => rfl, by rw [if_neg hxy]; simp⟩

lemma eval_phase3BranchB {M : ℕ} {E : List (ℕ × ℕ)} (hE : ValidEdges E) {Δ P x y : ℕ}
    (hxV : x < Vof E.length) (hyV : y < Vof E.length) (hyh : Δ < degE E y)
    (hM : 1000 * (E.length + 1) ^ 2 + 1000 < M)
    {st : State} (hb : StateBounded M st) (hc : ConstsOk M st) (hl : LayoutOk E Δ st)
    (hr : HeavyRegsOk E.length (heavyCount E Δ) P st)
    (hcsr : CSROk E st.mem) (hH : HeavyMemOk M E Δ P st.mem)
    (hx : st.reg R_LX = x) (hxend : st.reg R_LXEND = offE E (x + 1)) (hy : st.reg R_LY = y) :
    ∃ st' t, Eval M phase3BranchB st st' t ∧
      t ≤ 28 * degE E x + 10 ∧
      st'.mem = st.mem ∧
      (∀ r < 21, st'.reg r = st.reg r) ∧
      (∀ r, 22 ≤ r → r < 55 → st'.reg r = st.reg r) ∧
      (st'.reg R_ACC : ZMod M) = (st.reg R_ACC : ZMod M) +
        ((((nbrs E x).map (fun z =>
            if Δ < degE E z ∧ y < z ∧ (y, z) ∈ E then (-1 : ℤ) ^ (x + y + z) else 0)).sum : ℤ) : ZMod M) := by
  set m := E.length
  set V := Vof m
  set h := heavyCount E Δ
  have hMlin : 100 * m + 100 < M := by nlinarith only [hM]
  have hh_pos : 0 < h := lt_of_le_of_lt (Nat.zero_le _) (heavyId_lt_heavyCount hyV hyh)
  obtain ⟨hleP, hL, _, _⟩ := hH.2 hh_pos
  have hsb : matBase m + 6 * (P * P) < M := by
    have h1 := hb.1 R_SBASE
    rwa [hr.2.2.2.2.2.2.2] at h1
  have hiy_lt : heavyId E Δ y < h := heavyId_lt_heavyCount hyV hyh
  set iy := heavyId E Δ y
  -- Init: load hid[y] into R_LHIDY and off[x] into R_LYP
  have hb_init := eval_sBlock (M := M)
    [.calc .add R_LT1 R_HID R_LY, .load R_LHIDY R_LT1,
     .calc .add R_LT2 R_OFF R_LX, .load R_LYP R_LT2] (by decide) st
  set s1 := runStraight M
    [.calc .add R_LT1 R_HID R_LY, .load R_LHIDY R_LT1,
     .calc .add R_LT2 R_OFF R_LX, .load R_LYP R_LT2] st
  have hs1_lt55 : ∀ r < 55, s1.reg r = st.reg r :=
    fun r hr => Eval.reg_unchanged_lt hb_init (by decide) hr
  have hs1_mem : s1.mem = st.mem := Eval.mem_unchanged hb_init (by decide)
  have hhid_reg : st.reg R_HID = hidBase m := hl.2.2.2.2.2.2.2.2.1
  have hoff_reg : st.reg R_OFF = offBase m := hl.2.2.2.2.1
  have ha_hy : wordOp M .add (hidBase m) y = hidBase m + y :=
    wordOp_add_eq (by simp only [hidBase, markBase, adjBase, curBase, offBase, degBase, V, Vof] at *; omega)
  have ha_ox : wordOp M .add (offBase m) x = offBase m + x :=
    wordOp_add_eq (by simp only [offBase, degBase, V, Vof] at *; omega)
  have hmem_hy : st.mem (hidBase m + y) = iy := hH.1 y hyV hyh
  have hmem_ox : st.mem (offBase m + x) = offE E x := hcsr.2.1 x (Nat.le_of_lt hxV)
  have hs1_hidy : s1.reg R_LHIDY = iy := by
    simp [s1, runStraight, hhid_reg, hy, ha_hy, hmem_hy]
  have hs1_yp : s1.reg R_LYP = offE E x := by
    simp [s1, runStraight, hhid_reg, hoff_reg, hy, hx, ha_hy, ha_ox, hmem_ox]
  have hoffx_le : offE E (x + 1) ≤ 2 * m := offE_le_two_mul hE (by simp only [V, Vof] at *; omega)
  let partB (k : ℕ) : ℤ :=
    (((nbrs E x).take k).map (fun z =>
      if Δ < degE E z ∧ y < z ∧ (y, z) ∈ E then (-1 : ℤ) ^ (x + y + z) else 0)).sum
  let InvB (p : ℕ) (s : State) : Prop :=
    offE E x ≤ p ∧ s.reg R_LXEND = offE E (x + 1) ∧ s.reg R_LHIDY = iy ∧
    s.mem = st.mem ∧
    (∀ r < 21, s.reg r = st.reg r) ∧
    (∀ r, 22 ≤ r → r < 55 → s.reg r = st.reg r) ∧
    (s.reg R_ACC : ZMod M) = (st.reg R_ACC : ZMod M) + (partB (p - offE E x) : ZMod M)
  have hloop := eval_whileInc (M := M) (idx := R_LYP) (stop := R_LXEND) (rOne := R_ONE)
    (body := phase3BranchBZBody) InvB (fun _ => 24) (by decide) (by decide) (by
      intro p s ⟨hge, hsend, shidy, smem, slt21, sr22, sacc⟩ sp sone hplt _
      have hp_lt : p < offE E (x + 1) := by rwa [hsend] at hplt
      set idx := p - offE E x
      have hidx_lt : idx < degE E x := by rw [offE_succ] at hp_lt; omega
      have hp_eq : offE E x + idx = p := by omega
      set z := (nbrs E x)[idx]
      have hzV : z < V := mem_nbrs_lt_V hE (List.getElem_mem hidx_lt)
      have hmem_z : s.mem (adjBase m + p) = z := by
        rw [smem, ← hp_eq, ← Nat.add_assoc, hcsr.2.2 x hxV idx hidx_lt,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]; rfl
      have hpart_succ : partB (p + 1 - offE E x) = partB idx +
          if Δ < degE E z ∧ y < z ∧ (y, z) ∈ E then (-1 : ℤ) ^ (x + y + z) else 0 := by
        have hsub : p + 1 - offE E x = idx + 1 := by omega
        have htake : (nbrs E x).take (idx + 1) = (nbrs E x).take idx ++ [z] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hidx_lt]; rfl
        dsimp only [partB]
        rw [hsub, htake, List.map_append, List.sum_append]
        simp
      have hb1 := eval_sBlock (M := M)
        [.calc .add R_LT1 R_ADJ R_LYP, .load R_LZ R_LT1,
         .calc .add R_LT2 R_DEG R_LZ, .load R_LDEGZ R_LT2] (by decide) s
      set t1 := runStraight M
        [.calc .add R_LT1 R_ADJ R_LYP, .load R_LZ R_LT1,
         .calc .add R_LT2 R_DEG R_LZ, .load R_LDEGZ R_LT2] s
      have ht1_lt57 : ∀ r < 57, t1.reg r = s.reg r :=
        fun r hr => Eval.reg_unchanged_lt hb1 (by decide) hr
      have ht1_mem : t1.mem = st.mem := (Eval.mem_unchanged hb1 (by decide)).trans smem
      have ht1_hidy : t1.reg R_LHIDY = iy := (Eval.reg_unchanged hb1 (by decide)).trans shidy
      have hadj_reg : s.reg R_ADJ = adjBase m := (slt21 R_ADJ (by decide)).trans hl.2.2.2.2.2.2.1
      have hdeg_reg : s.reg R_DEG = degBase m := (slt21 R_DEG (by decide)).trans hl.2.2.2.1
      have ha_adj : wordOp M .add (adjBase m) p = adjBase m + p :=
        wordOp_add_eq (by simp only [adjBase, curBase, offBase, degBase, V, Vof] at *; omega)
      have ha_deg : wordOp M .add (degBase m) z = degBase m + z :=
        wordOp_add_eq (by simp only [degBase, V, Vof] at *; omega)
      have hmem_dz : st.mem (degBase m + z) = degE E z := hcsr.1 z hzV
      have ht1_z : t1.reg R_LZ = z := by simp [t1, runStraight, hadj_reg, sp, ha_adj, hmem_z]
      have ht1_dz : t1.reg R_LDEGZ = degE E z := by
        simp [t1, runStraight, hadj_reg, hdeg_reg, sp, ha_adj, hmem_z, ha_deg, smem, hmem_dz]
      have ht1_del : t1.reg R_DELTA = Δ := (ht1_lt57 R_DELTA (by decide)).trans ((slt21 R_DELTA (by decide)).trans hl.2.2.2.2.2.2.2.2.2.2)
      have ht1_y : t1.reg R_LY = y := (ht1_lt57 R_LY (by decide)).trans ((sr22 R_LY (by decide) (by decide)).trans hy)
      by_cases hzh : Δ < degE E z
      · by_cases hyz : y < z
        · have hiz_lt : heavyId E Δ z < h := heavyId_lt_heavyCount hzV hzh
          set iz := heavyId E Δ z
          have hidx_P : iy * P + iz < P * P := by
            calc iy * P + iz < iy * P + P := by omega
            _ = (iy + 1) * P := by ring
            _ ≤ P * P := Nat.mul_le_mul_right P (by omega)
          have hb2 := eval_sBlock (M := M)
            [.calc .add R_LT1 R_HID R_LZ, .load R_LT1 R_LT1,
             .calc .mul R_LT2 R_LHIDY R_P, .calc .add R_LT2 R_LT2 R_LT1,
             .calc .add R_LT3 R_LBASE R_LT2, .load R_LT4 R_LT3] (by decide) t1
          set t2 := runStraight M
            [.calc .add R_LT1 R_HID R_LZ, .load R_LT1 R_LT1,
             .calc .mul R_LT2 R_LHIDY R_P, .calc .add R_LT2 R_LT2 R_LT1,
             .calc .add R_LT3 R_LBASE R_LT2, .load R_LT4 R_LT3] t1
          have ht2_lt58 : ∀ r < 58, t2.reg r = t1.reg r :=
            fun r hr => Eval.reg_unchanged_lt hb2 (by decide) hr
          have ht2_mem : t2.mem = st.mem := (Eval.mem_unchanged hb2 (by decide)).trans ht1_mem
          have ht2_hidy : t2.reg R_LHIDY = iy := (Eval.reg_unchanged hb2 (by decide)).trans ht1_hidy
          have ht1_hid : t1.reg R_HID = hidBase m := (ht1_lt57 R_HID (by decide)).trans ((slt21 R_HID (by decide)).trans hl.2.2.2.2.2.2.2.2.1)
          have ht1_P : t1.reg R_P = P := (ht1_lt57 R_P (by decide)).trans ((sr22 R_P (by decide) (by decide)).trans hr.2.1)
          have ht1_L : t1.reg R_LBASE = matBase m := (ht1_lt57 R_LBASE (by decide)).trans ((sr22 R_LBASE (by decide) (by decide)).trans hr.2.2.2.1)
          have ha_hz : wordOp M .add (hidBase m) z = hidBase m + z :=
            wordOp_add_eq (by simp only [hidBase, markBase, adjBase, curBase, offBase, degBase, V, Vof] at *; omega)
          have hmem_hz : st.mem (hidBase m + z) = iz := hH.1 z hzV hzh
          have hmul_p : wordOp M .mul iy P = iy * P := wordOp_mul_eq (by omega)
          have hadd_p : wordOp M .add (iy * P) iz = iy * P + iz := wordOp_add_eq (by omega)
          have hadd_L : wordOp M .add (matBase m) (iy * P + iz) = matBase m + iy * P + iz := by
            rw [wordOp_add_eq (by omega)]; omega
          have hmem_L : st.mem (matBase m + iy * P + iz) = if (y, z) ∈ E then 1 else 0 :=
            hL y hyV z hzV hyh hzh
          have ht2_t4 : t2.reg R_LT4 = if (y, z) ∈ E then 1 else 0 := by
            simp [t2, runStraight, ht1_hid, ht1_z, ht1_hidy, ht1_P, ht1_L, ht1_mem,
              ha_hz, hmem_hz, hmul_p, hadd_p, hadd_L, hmem_L]
          have ht2_0 : t2.reg R_ZERO = 0 := (ht2_lt58 R_ZERO (by decide)).trans ((ht1_lt57 R_ZERO (by decide)).trans ((slt21 R_ZERO (by decide)).trans hc.1))
          have ht2_1 : t2.reg R_ONE = 1 := (ht2_lt58 R_ONE (by decide)).trans ((ht1_lt57 R_ONE (by decide)).trans sone)
          have ht2_2 : t2.reg R_TWO = 2 := (ht2_lt58 R_TWO (by decide)).trans ((ht1_lt57 R_TWO (by decide)).trans ((slt21 R_TWO (by decide)).trans hc.2.2.1))
          have ht2_x : t2.reg R_LX = x := (ht2_lt58 R_LX (by decide)).trans ((ht1_lt57 R_LX (by decide)).trans ((sr22 R_LX (by decide) (by decide)).trans hx))
          have ht2_y : t2.reg R_LY = y := (ht2_lt58 R_LY (by decide)).trans ht1_y
          have ht2_z : t2.reg R_LZ = z := (ht2_lt58 R_LZ (by decide)).trans ht1_z
          have ht2_acc : t2.reg R_ACC = s.reg R_ACC := (ht2_lt58 R_ACC (by decide)).trans (ht1_lt57 R_ACC (by decide))
          by_cases heyz : (y, z) ∈ E
          · obtain ⟨t3, ts, hadd, hts, ht3m, ht3fr, ht3acc⟩ :=
              eval_addSign (M := M) (by omega) ht2_1 ht2_2 (by rw [ht2_x, ht2_y, ht2_z]; simp only [V, Vof] at *; omega)
            have hchk : Eval M phase3BranchBZCheck t1 t3 (6 + (1 + ts)) :=
              Eval.seq hb2 (Eval.ifLT_true (by rw [ht2_0, ht2_t4, if_pos heyz]; omega) hadd)
            have hbody : Eval M phase3BranchBZBody s t3 (4 + (1 + (1 + (6 + (1 + ts))))) :=
              Eval.seq hb1 (Eval.ifLT_true (by rw [ht1_del, ht1_dz]; exact hzh)
                (Eval.ifLT_true (by rw [ht1_y, ht1_z]; exact hyz) hchk))
            have ht3_s : ∀ r < 57, r ≠ R_ACC → t3.reg r = s.reg r := fun r hr hne =>
              ((ht3fr r hne (by dsimp only [R_LT1]; omega) (by dsimp only [R_LT2]; omega)).trans
                (ht2_lt58 r (by omega))).trans (ht1_lt57 r hr)
            have ht3_hidy : t3.reg R_LHIDY = iy :=
              (ht3fr R_LHIDY (by decide) (by decide) (by decide)).trans ht2_hidy
            refine ⟨t3, _, hbody, by omega,
              (ht3_s R_LYP (by decide) (by decide)).trans sp,
              ht3_s R_LXEND (by decide) (by decide),
              (ht3_s R_ONE (by decide) (by decide)).trans sone,
              by omega,
              by simp [Function.update_of_ne (by decide : R_LXEND ≠ R_LYP), ht3_s R_LXEND (by decide) (by decide), hsend],
              by simp [Function.update_of_ne (by decide : R_LHIDY ≠ R_LYP), ht3_hidy],
              ht3m.trans ht2_mem,
              fun r hr => by simp [Function.update_of_ne (show r ≠ R_LYP by dsimp only [R_LYP]; omega), ht3_s r (by omega) (by dsimp only [R_ACC]; omega), slt21 r hr],
              fun r hr1 hr2 => by simp [Function.update_of_ne (show r ≠ R_LYP by dsimp only [R_LYP]; omega), ht3_s r (by omega) (by dsimp only [R_ACC]; omega), sr22 r hr1 hr2], ?_⟩
            simp only [Function.update_of_ne (by decide : R_ACC ≠ R_LYP)]
            rw [ht3acc, ht2_acc, ht2_x, ht2_y, ht2_z, sacc, hpart_succ, if_pos ⟨hzh, hyz, heyz⟩]
            push_cast; ring
          · have hchk : Eval M phase3BranchBZCheck t1 t2 (6 + (1 + 0 + 1)) :=
              Eval.seq hb2 (Eval.ifLT_false (by rw [ht2_0, ht2_t4, if_neg heyz]; omega) (Eval.nop t2))
            have hbody : Eval M phase3BranchBZBody s t2 (4 + (1 + (1 + (6 + (1 + 0 + 1))))) :=
              Eval.seq hb1 (Eval.ifLT_true (by rw [ht1_del, ht1_dz]; exact hzh)
                (Eval.ifLT_true (by rw [ht1_y, ht1_z]; exact hyz) hchk))
            have ht2_s : ∀ r < 57, t2.reg r = s.reg r := fun r hr =>
              (ht2_lt58 r (by omega)).trans (ht1_lt57 r hr)
            refine ⟨t2, _, hbody, by omega,
              (ht2_s R_LYP (by decide)).trans sp,
              ht2_s R_LXEND (by decide),
              (ht2_s R_ONE (by decide)).trans sone,
              by omega,
              by simp [Function.update_of_ne (by decide : R_LXEND ≠ R_LYP), ht2_s R_LXEND (by decide), hsend],
              by simp [Function.update_of_ne (by decide : R_LHIDY ≠ R_LYP), ht2_hidy],
              ht2_mem,
              fun r hr => by simp [Function.update_of_ne (show r ≠ R_LYP by dsimp only [R_LYP]; omega), ht2_s r (by omega), slt21 r hr],
              fun r hr1 hr2 => by simp [Function.update_of_ne (show r ≠ R_LYP by dsimp only [R_LYP]; omega), ht2_s r (by omega), sr22 r hr1 hr2], ?_⟩
            simp only [Function.update_of_ne (by decide : R_ACC ≠ R_LYP), ht2_acc]
            rw [sacc, hpart_succ, if_neg (by tauto), add_zero]
        · have hbody : Eval M phase3BranchBZBody s t1 (4 + (1 + (1 + 0 + 1))) :=
            Eval.seq hb1 (Eval.ifLT_true (by rw [ht1_del, ht1_dz]; exact hzh)
              (Eval.ifLT_false (by rw [ht1_y, ht1_z]; exact hyz) (Eval.nop t1)))
          refine ⟨t1, _, hbody, by omega,
            (ht1_lt57 R_LYP (by decide)).trans sp,
            ht1_lt57 R_LXEND (by decide),
            (ht1_lt57 R_ONE (by decide)).trans sone,
            by omega,
            by simp [Function.update_of_ne (by decide : R_LXEND ≠ R_LYP), ht1_lt57 R_LXEND (by decide), hsend],
            by simp [Function.update_of_ne (by decide : R_LHIDY ≠ R_LYP), ht1_hidy],
            ht1_mem,
            fun r hr => by simp [Function.update_of_ne (show r ≠ R_LYP by dsimp only [R_LYP]; omega), ht1_lt57 r (by omega), slt21 r hr],
            fun r hr1 hr2 => by simp [Function.update_of_ne (show r ≠ R_LYP by dsimp only [R_LYP]; omega), ht1_lt57 r (by omega), sr22 r hr1 hr2], ?_⟩
          simp only [Function.update_of_ne (by decide : R_ACC ≠ R_LYP), ht1_lt57 R_ACC (by decide)]
          rw [sacc, hpart_succ, if_neg (by tauto), add_zero]
      · have hbody : Eval M phase3BranchBZBody s t1 (4 + (1 + 0 + 1)) :=
          Eval.seq hb1 (Eval.ifLT_false (by rw [ht1_del, ht1_dz]; exact hzh) (Eval.nop t1))
        refine ⟨t1, _, hbody, by omega,
          (ht1_lt57 R_LYP (by decide)).trans sp,
          ht1_lt57 R_LXEND (by decide),
          (ht1_lt57 R_ONE (by decide)).trans sone,
          by omega,
          by simp [Function.update_of_ne (by decide : R_LXEND ≠ R_LYP), ht1_lt57 R_LXEND (by decide), hsend],
          by simp [Function.update_of_ne (by decide : R_LHIDY ≠ R_LYP), ht1_hidy],
          ht1_mem,
          fun r hr => by simp [Function.update_of_ne (show r ≠ R_LYP by dsimp only [R_LYP]; omega), ht1_lt57 r (by omega), slt21 r hr],
          fun r hr1 hr2 => by simp [Function.update_of_ne (show r ≠ R_LYP by dsimp only [R_LYP]; omega), ht1_lt57 r (by omega), sr22 r hr1 hr2], ?_⟩
        simp only [Function.update_of_ne (by decide : R_ACC ≠ R_LYP), ht1_lt57 R_ACC (by decide)]
        rw [sacc, hpart_succ, if_neg (by tauto), add_zero])
    (lo := offE E x) (hi := offE E (x + 1)) (st := s1)
    (by rw [offE_succ]; omega) (by omega) hs1_yp
    ((hs1_lt55 R_LXEND (by decide)).trans hxend)
    ((hs1_lt55 R_ONE (by decide)).trans hc.2.1)
    ⟨le_refl _, (hs1_lt55 R_LXEND (by decide)).trans hxend, hs1_hidy, hs1_mem,
     fun r hr => hs1_lt55 r (by omega), fun r _ hr => hs1_lt55 r hr,
     by simp [partB, hs1_lt55 R_ACC (by decide)]⟩
  obtain ⟨s2, tB, hevB, htB, _, _, _, ⟨_, _, _, hs2m, hs2lt21, hs2r22, hs2acc⟩⟩ := hloop
  have hsumB : ∑ _i ∈ Finset.Ico (offE E x) (offE E (x + 1)), (24 + 3) = 27 * degE E x := by
    rw [Finset.sum_const, Nat.card_Ico, offE_succ, Nat.add_sub_cancel_left]; ring
  rw [hsumB] at htB
  have hsubB : offE E (x + 1) - offE E x = (nbrs E x).length := by
    rw [offE_succ, Nat.add_sub_cancel_left]; rfl
  rw [hsubB] at hs2acc
  simp only [partB, List.take_length] at hs2acc
  refine ⟨s2, 4 + tB, Eval.seq hb_init hevB, by omega, hs2m, hs2lt21, hs2r22, hs2acc⟩

lemma eval_phase3YLoop {M : ℕ} {E : List (ℕ × ℕ)} (hE : ValidEdges E) {Δ P x : ℕ}
    (hxV : x < Vof E.length) (hxl : degE E x ≤ Δ)
    (hM : 1000 * (E.length + 1) ^ 2 + 1000 < M)
    {st : State} (hb : StateBounded M st) (hc : ConstsOk M st) (hl : LayoutOk E Δ st)
    (hr : HeavyRegsOk E.length (heavyCount E Δ) P st)
    (hcsr : CSROk E st.mem) (hH : HeavyMemOk M E Δ P st.mem)
    (hx : st.reg R_LX = x) (hx1 : st.reg R_LX1 = x + 1)
    (hxp : st.reg R_LXP = offE E x) (hxend : st.reg R_LXEND = offE E (x + 1))
    (hmark : ∀ w < Vof E.length, st.mem (markBase E.length + w) = x + 1 ↔ w ∈ nbrs E x) :
    ∃ st' t, Eval M (whileInc R_LXP R_LXEND R_ONE phase3YBody) st st' t ∧
      t ≤ degE E x * (28 * Δ + 25) + 2 ∧
      st'.mem = st.mem ∧ StateBounded M st' ∧
      (∀ r < 21, st'.reg r = st.reg r) ∧
      (∀ r, 22 ≤ r → r < 52 → st'.reg r = st.reg r) ∧
      (st'.reg R_ACC : ZMod M) = (st.reg R_ACC : ZMod M) +
        ((((nbrs E x).map (fun y =>
          if degE E y ≤ Δ then
            if x < y then
              ((nbrs E y).map (fun z =>
                if z ∈ nbrs E x ∧ (Δ < degE E z ∨ y < z) then (-1 : ℤ) ^ (x + y + z) else 0)).sum
            else 0
          else
            ((nbrs E x).map (fun z =>
              if Δ < degE E z ∧ y < z ∧ (y, z) ∈ E then (-1 : ℤ) ^ (x + y + z) else 0)).sum)).sum : ℤ) : ZMod M) := by
  set m := E.length
  set V := Vof m
  have hMlin : 100 * m + 100 < M := by nlinarith only [hM]
  have hM_pos : 0 < M := by omega
  have hoffx_le : offE E (x + 1) ≤ 2 * m := offE_le_two_mul hE (by simp only [V, Vof] at *; omega)
  let yTerm (y : ℕ) : ℤ :=
    if degE E y ≤ Δ then
      if x < y then
        ((nbrs E y).map (fun z =>
          if z ∈ nbrs E x ∧ (Δ < degE E z ∨ y < z) then (-1 : ℤ) ^ (x + y + z) else 0)).sum
      else 0
    else
      ((nbrs E x).map (fun z =>
        if Δ < degE E z ∧ y < z ∧ (y, z) ∈ E then (-1 : ℤ) ^ (x + y + z) else 0)).sum
  let partY (k : ℕ) : ℤ := (((nbrs E x).take k).map yTerm).sum
  let InvY (p : ℕ) (s : State) : Prop :=
    offE E x ≤ p ∧ s.reg R_LXEND = offE E (x + 1) ∧
    StateBounded M s ∧ s.mem = st.mem ∧
    (∀ r < 21, s.reg r = st.reg r) ∧
    (∀ r, 22 ≤ r → r < 52 → s.reg r = st.reg r) ∧
    (s.reg R_ACC : ZMod M) = (st.reg R_ACC : ZMod M) + (partY (p - offE E x) : ZMod M)
  have hloop := eval_whileInc (M := M) (idx := R_LXP) (stop := R_LXEND) (rOne := R_ONE)
    (body := phase3YBody) InvY (fun _ => 28 * Δ + 22) (by decide) (by decide) (by
      intro p s ⟨hge, hsend, sb, smem, slt21, sr22, sacc⟩ sp sone hplt _
      have hp_lt : p < offE E (x + 1) := by rwa [hsend] at hplt
      set idx := p - offE E x
      have hidx_lt : idx < degE E x := by rw [offE_succ] at hp_lt; omega
      have hp_eq : offE E x + idx = p := by omega
      set y := (nbrs E x)[idx]
      have hyV : y < V := mem_nbrs_lt_V hE (List.getElem_mem hidx_lt)
      have hmem_y : s.mem (adjBase m + p) = y := by
        rw [smem, ← hp_eq, ← Nat.add_assoc, hcsr.2.2 x hxV idx hidx_lt,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]; rfl
      have hpart_succ : partY (p + 1 - offE E x) = partY idx + yTerm y := by
        have hsub : p + 1 - offE E x = idx + 1 := by omega
        have htake : (nbrs E x).take (idx + 1) = (nbrs E x).take idx ++ [y] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hidx_lt]; rfl
        dsimp only [partY]
        rw [hsub, htake, List.map_append, List.sum_append]
        simp
      have hb1 := eval_sBlock (M := M)
        [.calc .add R_LT1 R_ADJ R_LXP, .load R_LY R_LT1,
         .calc .add R_LT2 R_DEG R_LY, .load R_LDEGY R_LT2] (by decide) s
      set s1 := runStraight M
        [.calc .add R_LT1 R_ADJ R_LXP, .load R_LY R_LT1,
         .calc .add R_LT2 R_DEG R_LY, .load R_LDEGY R_LT2] s
      have hs1_lt54 : ∀ r < 54, s1.reg r = s.reg r :=
        fun r hr => Eval.reg_unchanged_lt hb1 (by decide) hr
      have hs1_mem : s1.mem = st.mem := (Eval.mem_unchanged hb1 (by decide)).trans smem
      have hs1_b : StateBounded M s1 := hb1.stateBounded hM_pos sb
      have hadj_reg : s.reg R_ADJ = adjBase m := (slt21 R_ADJ (by decide)).trans hl.2.2.2.2.2.2.1
      have hdeg_reg : s.reg R_DEG = degBase m := (slt21 R_DEG (by decide)).trans hl.2.2.2.1
      have ha_adj : wordOp M .add (adjBase m) p = adjBase m + p :=
        wordOp_add_eq (by simp only [adjBase, curBase, offBase, degBase, V, Vof] at *; omega)
      have ha_deg : wordOp M .add (degBase m) y = degBase m + y :=
        wordOp_add_eq (by simp only [degBase, V, Vof] at *; omega)
      have hmem_dy : st.mem (degBase m + y) = degE E y := hcsr.1 y hyV
      have hs1_y : s1.reg R_LY = y := by simp [s1, runStraight, hadj_reg, sp, ha_adj, hmem_y]
      have hs1_dy : s1.reg R_LDEGY = degE E y := by
        simp [s1, runStraight, hadj_reg, hdeg_reg, sp, ha_adj, hmem_y, ha_deg, smem, hmem_dy]
      have hs1_c : ConstsOk M s1 := hc.of_reg_eq (fun r hr => (hs1_lt54 r (by omega)).trans (slt21 r (by omega)))
      have hs1_l : LayoutOk E Δ s1 := hl.of_reg_eq (fun r hr => (hs1_lt54 r (by omega)).trans (slt21 r hr))
      have hs1_r : HeavyRegsOk m (heavyCount E Δ) P s1 := hr.of_reg_eq (fun r hr1 hr2 => (hs1_lt54 r (by omega)).trans (sr22 r hr1 (by omega)))
      have hs1_del : s1.reg R_DELTA = Δ := hs1_l.2.2.2.2.2.2.2.2.2.2
      have hs1_x : s1.reg R_LX = x := (hs1_lt54 R_LX (by decide)).trans ((sr22 R_LX (by decide) (by decide)).trans hx)
      have hs1_x1 : s1.reg R_LX1 = x + 1 := (hs1_lt54 R_LX1 (by decide)).trans ((sr22 R_LX1 (by decide) (by decide)).trans hx1)
      have hs1_xend : s1.reg R_LXEND = offE E (x + 1) := (hs1_lt54 R_LXEND (by decide)).trans hsend
      have hs1_acc : s1.reg R_ACC = s.reg R_ACC := hs1_lt54 R_ACC (by decide)
      by_cases hyl : degE E y ≤ Δ
      · obtain ⟨s2, tA, hA, htA, hs2m, hs2lt21, hs2r22, hs2acc⟩ :=
          eval_phase3BranchA hE hxV hyV hM hs1_c hs1_l (by rwa [hs1_mem])
            hs1_x hs1_x1 hs1_y (by rw [hs1_mem]; exact hmark)
        have hbody : Eval M phase3YBody s s2 (4 + (1 + tA + 1)) :=
          Eval.seq hb1 (Eval.ifLT_false (by rw [hs1_del, hs1_dy]; omega) hA)
        have hs2_b : StateBounded M s2 := hbody.stateBounded hM_pos sb
        refine ⟨s2, _, hbody, by omega,
          (hs2r22 R_LXP (by decide) (by decide)).trans ((hs1_lt54 R_LXP (by decide)).trans sp),
          (hs2r22 R_LXEND (by decide) (by decide)).trans (hs1_lt54 R_LXEND (by decide)),
          (hs2lt21 R_ONE (by decide)).trans ((hs1_lt54 R_ONE (by decide)).trans sone),
          by omega,
          by simp [Function.update_of_ne (by decide : R_LXEND ≠ R_LXP), hs2r22 R_LXEND (by decide) (by decide), hs1_xend],
          ⟨fun r => by
            by_cases hr' : r = R_LXP
            · subst hr'; simp [show p + 1 < M by omega]
            · simp [Function.update_of_ne hr', hs2_b.1], hs2_b.2⟩,
          hs2m.trans hs1_mem,
          fun r hr => by simp [Function.update_of_ne (show r ≠ R_LXP by dsimp only [R_LXP]; omega), hs2lt21 r hr, hs1_lt54 r (by omega), slt21 r hr],
          fun r hr1 hr2 => by simp [Function.update_of_ne (show r ≠ R_LXP by dsimp only [R_LXP]; omega), hs2r22 r hr1 (by omega), hs1_lt54 r (by omega), sr22 r hr1 hr2], ?_⟩
        simp only [Function.update_of_ne (by decide : R_ACC ≠ R_LXP)]
        rw [hs2acc, hs1_acc, sacc, hpart_succ]
        simp only [yTerm, hyl, ↓reduceIte]
        push_cast; ring
      · have hyh : Δ < degE E y := by omega
        obtain ⟨s2, tB, hB, htB, hs2m, hs2lt21, hs2r22, hs2acc⟩ :=
          eval_phase3BranchB hE hxV hyV hyh hM hs1_b hs1_c hs1_l hs1_r
            (by rwa [hs1_mem]) (by rwa [hs1_mem]) hs1_x hs1_xend hs1_y
        have hbody : Eval M phase3YBody s s2 (4 + (1 + tB)) :=
          Eval.seq hb1 (Eval.ifLT_true (by rw [hs1_del, hs1_dy]; exact hyh) hB)
        have hs2_b : StateBounded M s2 := hbody.stateBounded hM_pos sb
        refine ⟨s2, _, hbody, by omega,
          (hs2r22 R_LXP (by decide) (by decide)).trans ((hs1_lt54 R_LXP (by decide)).trans sp),
          (hs2r22 R_LXEND (by decide) (by decide)).trans (hs1_lt54 R_LXEND (by decide)),
          (hs2lt21 R_ONE (by decide)).trans ((hs1_lt54 R_ONE (by decide)).trans sone),
          by omega,
          by simp [Function.update_of_ne (by decide : R_LXEND ≠ R_LXP), hs2r22 R_LXEND (by decide) (by decide), hs1_xend],
          ⟨fun r => by
            by_cases hr' : r = R_LXP
            · subst hr'; simp [show p + 1 < M by omega]
            · simp [Function.update_of_ne hr', hs2_b.1], hs2_b.2⟩,
          hs2m.trans hs1_mem,
          fun r hr => by simp [Function.update_of_ne (show r ≠ R_LXP by dsimp only [R_LXP]; omega), hs2lt21 r hr, hs1_lt54 r (by omega), slt21 r hr],
          fun r hr1 hr2 => by simp [Function.update_of_ne (show r ≠ R_LXP by dsimp only [R_LXP]; omega), hs2r22 r hr1 (by omega), hs1_lt54 r (by omega), sr22 r hr1 hr2], ?_⟩
        simp only [Function.update_of_ne (by decide : R_ACC ≠ R_LXP)]
        rw [hs2acc, hs1_acc, sacc, hpart_succ]
        simp only [yTerm, hyl, ↓reduceIte]
        push_cast; ring)
    (lo := offE E x) (hi := offE E (x + 1)) (st := st)
    (by rw [offE_succ]; omega) (by omega) hxp hxend hc.2.1
    ⟨le_refl _, hxend, hb, rfl, fun _ _ => rfl, fun _ _ _ => rfl, by simp [partY]⟩
  obtain ⟨st', tY, hevY, htY, _, _, _, ⟨_, _, sb', smem', slt21', sr22', sacc'⟩⟩ := hloop
  have hsumY : ∑ _i ∈ Finset.Ico (offE E x) (offE E (x + 1)), (28 * Δ + 22 + 3) =
      degE E x * (28 * Δ + 25) := by
    rw [Finset.sum_const, Nat.card_Ico, offE_succ, Nat.add_sub_cancel_left]; ring
  rw [hsumY] at htY
  have hsubY : offE E (x + 1) - offE E x = (nbrs E x).length := by
    rw [offE_succ, Nat.add_sub_cancel_left]; rfl
  rw [hsubY] at sacc'
  simp only [partY, List.take_length] at sacc'
  exact ⟨st', tY, hevY, by omega, smem', sb', slt21', sr22', sacc'⟩

lemma eval_phase3Light {M n : ℕ} {E : List (ℕ × ℕ)} (hE : ValidEdges E) {Δ P : ℕ}
    (hΔ_pos : 1 ≤ Δ) (hM : 1000 * (E.length + 1) ^ 2 + 1000 < M)
    {st : State} (hb : StateBounded M st) (hc : ConstsOk M st) (hl : LayoutOk E Δ st)
    (hr : HeavyRegsOk E.length (heavyCount E Δ) P st)
    (hin : InputMemOk n E st.mem) (hcsr : CSROk E st.mem) (hH : HeavyMemOk M E Δ P st.mem)
    (hmark0 : ∀ w < Vof E.length, st.mem (markBase E.length + w) = 0)
    (hTail : ∀ a ≥ matBase E.length + 2 * (P * P), st.mem a = 0) :
    ∃ st' t, Eval M phase3LightStmt st st' t ∧
      t ≤ 220 * E.length * Δ + 100 ∧
      StateBounded M st' ∧ ConstsOk M st' ∧ LayoutOk E Δ st' ∧
      HeavyRegsOk E.length (heavyCount E Δ) P st' ∧
      InputMemOk n E st'.mem ∧ CSROk E st'.mem ∧ HeavyMemOk M E Δ P st'.mem ∧
      (∀ a ≥ matBase E.length + 2 * (P * P), st'.mem a = 0) ∧
      (st'.reg R_ACC : ZMod M) = (st.reg R_ACC : ZMod M) + (sumLight E Δ : ZMod M) := by
  set m := E.length
  set V := Vof m
  set h := heavyCount E Δ
  have hMlin : 100 * m + 100 < M := by nlinarith only [hM]
  have hM_pos : 0 < M := by omega
  have hi0 := Eval.const (M := M) R_LX 0 st
  set st0 : State := { st with reg := Function.update st.reg R_LX (0 % M) }
  have hst0_lt50 : ∀ r < 50, st0.reg r = st.reg r :=
    fun r hr => Eval.reg_unchanged_lt hi0 (by decide) hr
  have hst0_b : StateBounded M st0 := hi0.stateBounded hM_pos hb
  let xTerm (x : ℕ) : ℤ :=
    if degE E x ≤ Δ then
      ((nbrs E x).map (fun y =>
        if degE E y ≤ Δ then
          if x < y then
            ((nbrs E y).map (fun z =>
              if z ∈ nbrs E x ∧ (Δ < degE E z ∨ y < z) then (-1 : ℤ) ^ (x + y + z) else 0)).sum
          else 0
        else
          ((nbrs E x).map (fun z =>
            if Δ < degE E z ∧ y < z ∧ (y, z) ∈ E then (-1 : ℤ) ^ (x + y + z) else 0)).sum)).sum
    else 0
  let InvX (x : ℕ) (s : State) : Prop :=
    StateBounded M s ∧
    (∀ r < 21, s.reg r = st.reg r) ∧
    (∀ r, 22 ≤ r → r < 30 → s.reg r = st.reg r) ∧
    (∀ a, (a < markBase m ∨ hidBase m ≤ a) → s.mem a = st.mem a) ∧
    (∀ w < V, s.mem (markBase m + w) ≤ x) ∧
    (s.reg R_ACC : ZMod M) = (st.reg R_ACC : ZMod M) + ((∑ u ∈ Finset.range x, xTerm u : ℤ) : ZMod M)
  have hloop := eval_whileInc (M := M) (idx := R_LX) (stop := R_V) (rOne := R_ONE)
    (body := phase3XBody) InvX (fun x => degE E x * (28 * Δ + 32) + 20) (by decide) (by decide) (by
      intro x s ⟨sb, slt21, sr22, smem_out, smark_le, sacc⟩ sx sone hxlt _
      have hxV : x < V := by rw [slt21 R_V (by decide), hl.2.1] at hxlt; exact hxlt
      have sc : ConstsOk M s := hc.of_reg_eq (fun r hr => slt21 r (by omega))
      have sl : LayoutOk E Δ s := hl.of_reg_eq slt21
      have shr : HeavyRegsOk m h P s := hr.of_reg_eq sr22
      have scsr : CSROk E s.mem := hcsr.of_mem_eq_lt hE (fun a ha => smem_out a (Or.inl ha))
      have sH : HeavyMemOk M E Δ P s.mem := hH.of_mem_eq_ge (fun a ha => smem_out a (Or.inr ha))
      have hb1 := eval_sBlock (M := M) [.calc .add R_LT1 R_DEG R_LX, .load R_LDEGX R_LT1] (by decide) s
      set s1 := runStraight M [.calc .add R_LT1 R_DEG R_LX, .load R_LDEGX R_LT1] s
      have hs1_lt58 : ∀ r < 58, s1.reg r = s.reg r :=
        fun r hr => Eval.reg_unchanged_lt hb1 (by decide) hr
      have hs1_mem : s1.mem = s.mem := Eval.mem_unchanged hb1 (by decide)
      have hs1_b : StateBounded M s1 := hb1.stateBounded hM_pos sb
      have ha_dx : wordOp M .add (degBase m) x = degBase m + x :=
        wordOp_add_eq (by simp only [degBase, V, Vof] at *; omega)
      have hdeg_reg : s.reg R_DEG = degBase m := sl.2.2.2.1
      have hmem_dx : s.mem (degBase m + x) = degE E x := scsr.1 x hxV
      have hs1_dx : s1.reg R_LDEGX = degE E x := by simp [s1, runStraight, hdeg_reg, sx, ha_dx, hmem_dx]
      have hs1_del : s1.reg R_DELTA = Δ := (hs1_lt58 R_DELTA (by decide)).trans sl.2.2.2.2.2.2.2.2.2.2
      by_cases hxl : degE E x ≤ Δ
      · -- Light x: mark neighbors, reset xp, run Y-loop
        have hb2 := eval_sBlock (M := M)
          [.calc .add R_LX1 R_LX R_ONE, .calc .add R_LT1 R_OFF R_LX, .load R_LXP R_LT1,
           .calc .add R_LT1 R_LT1 R_ONE, .load R_LXEND R_LT1] (by decide) s1
        set s2 := runStraight M
          [.calc .add R_LX1 R_LX R_ONE, .calc .add R_LT1 R_OFF R_LX, .load R_LXP R_LT1,
           .calc .add R_LT1 R_LT1 R_ONE, .load R_LXEND R_LT1] s1
        have hs2_lt51 : ∀ r < 51, s2.reg r = s1.reg r :=
          fun r hr => Eval.reg_unchanged_lt hb2 (by decide) hr
        have hs2_mem : s2.mem = s.mem := (Eval.mem_unchanged hb2 (by decide)).trans hs1_mem
        have hs2_b : StateBounded M s2 := hb2.stateBounded hM_pos hs1_b
        have hs1_x : s1.reg R_LX = x := (hs1_lt58 R_LX (by decide)).trans sx
        have hs1_1 : s1.reg R_ONE = 1 := (hs1_lt58 R_ONE (by decide)).trans sone
        have hs1_off : s1.reg R_OFF = offBase m := (hs1_lt58 R_OFF (by decide)).trans sl.2.2.2.2.1
        have ha_x1 : wordOp M .add x 1 = x + 1 := wordOp_add_eq (by simp only [V, Vof] at *; omega)
        have ha_ox : wordOp M .add (offBase m) x = offBase m + x :=
          wordOp_add_eq (by simp only [offBase, degBase, V, Vof] at *; omega)
        have ha_ox1 : wordOp M .add (offBase m + x) 1 = offBase m + (x + 1) := by
          rw [wordOp_add_eq (by simp only [offBase, degBase, V, Vof] at *; omega)]; omega
        have hmem_ox : s.mem (offBase m + x) = offE E x := scsr.2.1 x (Nat.le_of_lt hxV)
        have hmem_ox1 : s.mem (offBase m + (x + 1)) = offE E (x + 1) := scsr.2.1 (x + 1) hxV
        have hs2_x1 : s2.reg R_LX1 = x + 1 := by simp [s2, runStraight, hs1_x, hs1_1, ha_x1]
        have hs2_xp : s2.reg R_LXP = offE E x := by simp [s2, runStraight, hs1_off, hs1_x, ha_ox, hs1_mem, hmem_ox]
        have hs2_xend : s2.reg R_LXEND = offE E (x + 1) := by
          simp [s2, runStraight, hs1_off, hs1_x, hs1_1, ha_ox, ha_ox1, hs1_mem, hmem_ox1]
        have hs2_c : ConstsOk M s2 := sc.of_reg_eq (fun r hr => (hs2_lt51 r (by omega)).trans (hs1_lt58 r (by omega)))
        have hs2_l : LayoutOk E Δ s2 := sl.of_reg_eq (fun r hr => (hs2_lt51 r (by omega)).trans (hs1_lt58 r (by omega)))
        -- Mark loop
        obtain ⟨s3, tM, hM_ev, htM, hmark3, hmem3_out, hs3_fr⟩ :=
          eval_phase3Mark hE hxV hM hs2_c hs2_l (by rwa [hs2_mem])
            ((hs2_lt51 R_LX (by decide)).trans hs1_x) hs2_x1 hs2_xp hs2_xend
            (by rw [hs2_mem]; exact smark_le)
        have hs3_b : StateBounded M s3 := hM_ev.stateBounded hM_pos hs2_b
        -- Reset LXP = off[x]
        have hb3 := eval_sBlock (M := M) [.calc .add R_LT1 R_OFF R_LX, .load R_LXP R_LT1] (by decide) s3
        set s4 := runStraight M [.calc .add R_LT1 R_OFF R_LX, .load R_LXP R_LT1] s3
        have hs4_lt52 : ∀ r < 52, s4.reg r = s3.reg r :=
          fun r hr => Eval.reg_unchanged_lt hb3 (by decide) hr
        have hs4_mem : s4.mem = s3.mem := Eval.mem_unchanged hb3 (by decide)
        have hs4_b : StateBounded M s4 := hb3.stateBounded hM_pos hs3_b
        have hs3_off : s3.reg R_OFF = offBase m := (hs3_fr R_OFF (by decide) (by decide)).trans hs2_l.2.2.2.2.1
        have hs3_x : s3.reg R_LX = x := (hs3_fr R_LX (by decide) (by decide)).trans ((hs2_lt51 R_LX (by decide)).trans hs1_x)
        have hs3_mem_ox : s3.mem (offBase m + x) = offE E x := by
          rw [hmem3_out _ (Or.inl (by simp only [markBase, adjBase, curBase, offBase, degBase, V, Vof] at *; omega)), hs2_mem, hmem_ox]
        have hs4_xp : s4.reg R_LXP = offE E x := by simp [s4, runStraight, hs3_off, hs3_x, ha_ox, hs3_mem_ox]
        have hs4_xend : s4.reg R_LXEND = offE E (x + 1) :=
          (Eval.reg_unchanged hb3 (by decide)).trans ((hs3_fr R_LXEND (by decide) (by decide)).trans hs2_xend)
        have hs4_c : ConstsOk M s4 := hs2_c.of_reg_eq (fun r hr => (hs4_lt52 r (by omega)).trans (hs3_fr r (by omega) (by dsimp only [R_LXP]; omega)))
        have hs4_l : LayoutOk E Δ s4 := hs2_l.of_reg_eq (fun r hr => (hs4_lt52 r (by omega)).trans (hs3_fr r (by omega) (by dsimp only [R_LXP]; omega)))
        have hs4_r : HeavyRegsOk m h P s4 := shr.of_reg_eq (fun r hr1 hr2 =>
          ((hs4_lt52 r (by omega)).trans (hs3_fr r (by omega) (by dsimp only [R_LXP]; omega))).trans
            ((hs2_lt51 r (by omega)).trans (hs1_lt58 r (by omega))))
        have hs4_csr : CSROk E s4.mem := by
          rw [hs4_mem]
          exact scsr.of_mem_eq_lt hE (fun a ha => (hmem3_out a (Or.inl ha)).trans (by rw [hs2_mem]))
        have hs4_H : HeavyMemOk M E Δ P s4.mem :=
          hH.of_mem_eq_ge (fun a ha => by rw [hs4_mem, hmem3_out a (Or.inr ha), hs2_mem]; exact smem_out a (Or.inr ha))
        -- Y-loop
        obtain ⟨s5, tY, hY_ev, htY, hs5m, hs5b, hs5lt21, hs5r22, hs5acc⟩ :=
          eval_phase3YLoop hE hxV hxl hM hs4_b hs4_c hs4_l hs4_r hs4_csr hs4_H
            ((hs4_lt52 R_LX (by decide)).trans hs3_x)
            ((hs4_lt52 R_LX1 (by decide)).trans ((hs3_fr R_LX1 (by decide) (by decide)).trans hs2_x1))
            hs4_xp hs4_xend (fun w hw => by rw [hs4_mem]; exact (hmark3 w hw).2)
        have hbody : Eval M phase3XBody s s5 (2 + (1 + (5 + (tM + (2 + tY))) + 1)) :=
          Eval.seq hb1 (Eval.ifLT_false (by rw [hs1_del, hs1_dx]; omega)
            (Eval.seq hb2 (Eval.seq hM_ev (Eval.seq hb3 hY_ev))))
        have hs4_acc : s4.reg R_ACC = s.reg R_ACC :=
          ((hs4_lt52 R_ACC (by decide)).trans (hs3_fr R_ACC (by decide) (by decide))).trans
            ((hs2_lt51 R_ACC (by decide)).trans (hs1_lt58 R_ACC (by decide)))
        have hs5_lt21_st : ∀ r < 21, s5.reg r = st.reg r := fun r hr =>
          ((((hs5lt21 r hr).trans (hs4_lt52 r (by omega))).trans (hs3_fr r (by omega) (by dsimp only [R_LXP]; omega))).trans
            ((hs2_lt51 r (by omega)).trans (hs1_lt58 r (by omega)))).trans (slt21 r hr)
        have hs5_r22_st : ∀ r, 22 ≤ r → r < 30 → s5.reg r = st.reg r := fun r hr1 hr2 =>
          ((((hs5r22 r hr1 (by omega)).trans (hs4_lt52 r (by omega))).trans (hs3_fr r (by omega) (by dsimp only [R_LXP]; omega))).trans
            ((hs2_lt51 r (by omega)).trans (hs1_lt58 r (by omega)))).trans (sr22 r hr1 hr2)
        refine ⟨s5, _, hbody, by nlinarith only [htM, htY],
          (hs5r22 R_LX (by decide) (by decide)).trans ((hs4_lt52 R_LX (by decide)).trans hs3_x),
          (hs5_lt21_st R_V (by decide)).trans (slt21 R_V (by decide)).symm,
          (hs5_lt21_st R_ONE (by decide)).trans hc.2.1,
          ⟨fun r => by
            by_cases hr' : r = R_LX
            · subst hr'; simp [show x + 1 < M by simp only [V, Vof] at *; omega]
            · simp [Function.update_of_ne hr', hs5b.1], hs5b.2⟩,
          fun r hr => by simp [Function.update_of_ne (show r ≠ R_LX by dsimp only [R_LX]; omega), hs5_lt21_st r hr],
          fun r hr1 hr2 => by simp [Function.update_of_ne (show r ≠ R_LX by dsimp only [R_LX]; omega), hs5_r22_st r hr1 hr2],
          fun a ha => by rw [hs5m, hs4_mem, hmem3_out a ha, hs2_mem]; exact smem_out a ha,
          fun w hw => by rw [hs5m, hs4_mem]; exact (hmark3 w hw).1, ?_⟩
        simp only [Function.update_of_ne (by decide : R_ACC ≠ R_LX)]
        rw [hs5acc, hs4_acc, sacc, Finset.sum_range_succ]
        simp only [xTerm, hxl, ↓reduceIte]
        push_cast; ring
      · -- Heavy x: no-op
        have hbody : Eval M phase3XBody s s1 (2 + (1 + 0)) :=
          Eval.seq hb1 (Eval.ifLT_true (by rw [hs1_del, hs1_dx]; omega) (Eval.nop s1))
        refine ⟨s1, _, hbody, by omega,
          (hs1_lt58 R_LX (by decide)).trans sx,
          hs1_lt58 R_V (by decide),
          (hs1_lt58 R_ONE (by decide)).trans sone,
          ⟨fun r => by
            by_cases hr' : r = R_LX
            · subst hr'; simp [show x + 1 < M by simp only [V, Vof] at *; omega]
            · simp [Function.update_of_ne hr', hs1_b.1], hs1_b.2⟩,
          fun r hr => by simp [Function.update_of_ne (show r ≠ R_LX by dsimp only [R_LX]; omega), hs1_lt58 r (by omega), slt21 r hr],
          fun r hr1 hr2 => by simp [Function.update_of_ne (show r ≠ R_LX by dsimp only [R_LX]; omega), hs1_lt58 r (by omega), sr22 r hr1 hr2],
          fun a ha => by rw [hs1_mem]; exact smem_out a ha,
          fun w hw => by rw [hs1_mem]; have := smark_le w hw; omega, ?_⟩
        simp only [Function.update_of_ne (by decide : R_ACC ≠ R_LX), hs1_lt58 R_ACC (by decide)]
        rw [sacc, Finset.sum_range_succ]
        simp only [xTerm, hxl, ↓reduceIte, add_zero])
    (lo := 0) (hi := V) (st := st0) (Nat.zero_le _) (by simp only [V, Vof]; omega)
    (by simp [st0]) ((hst0_lt50 R_V (by decide)).trans hl.2.1) ((hst0_lt50 R_ONE (by decide)).trans hc.2.1)
    ⟨hst0_b, fun r hr => hst0_lt50 r (by omega), fun r _ hr => hst0_lt50 r (by omega),
     fun _ _ => rfl, fun w hw => by rw [hmark0 w hw], by simp [hst0_lt50 R_ACC (by decide)]⟩
  obtain ⟨st', tL, hevL, htL, _, _, _, ⟨sb', slt21', sr22', smem_out', _, sacc'⟩⟩ := hloop
  have hsumL : ∑ x ∈ Finset.Ico 0 V, (degE E x * (28 * Δ + 32) + 20 + 3) =
      2 * m * (28 * Δ + 32) + 23 * V := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Nat.Ico_zero_eq_range, Finset.card_range, smul_eq_mul]
    have hdegsum : ∑ x ∈ Finset.range V, degE E x = 2 * m := sum_degE_eq_two_mul hE
    rw [hdegsum]; ring
  rw [hsumL] at htL
  have htime : 1 + tL ≤ 220 * m * Δ + 100 := by
    simp only [V, Vof] at htL
    nlinarith only [htL, hΔ_pos]
  have hmem_ge : ∀ a ≥ hidBase m, st'.mem a = st.mem a := fun a ha => smem_out' a (Or.inr ha)
  have hH' : HeavyMemOk M E Δ P st'.mem := hH.of_mem_eq_ge hmem_ge
  refine ⟨st', 1 + tL, Eval.seq hi0 hevL, htime, sb',
    hc.of_reg_eq (fun r hr => slt21' r (by omega)),
    hl.of_reg_eq slt21',
    hr.of_reg_eq sr22',
    hin.of_mem_eq_lt (fun a ha => smem_out' a (Or.inl (lt_of_lt_of_le ha (by simp only [markBase, adjBase, curBase, offBase, degBase]; omega)))),
    hcsr.of_mem_eq_lt hE (fun a ha => smem_out' a (Or.inl ha)),
    hH',
    fun a ha => (hmem_ge a (by simp only [matBase, hidBase] at *; omega)).trans (hTail a ha),
    by simpa only [sumLight, xTerm, V, Vof, m] using sacc'⟩

/-! ### Phase 4: Iterative Explicit-Stack Strassen Matrix Multiplication -/

def inMat (base stride n a : ℕ) : Prop :=
  ∃ i < n, ∃ j < n, a = base + i * stride + j

lemma inMat_bounds {base stride n a : ℕ} (hns : n ≤ stride) (h : inMat base stride n a) :
    base ≤ a ∧ a < base + n * stride := by
  rcases h with ⟨i, hi, j, hj, rfl⟩
  have h1 : (i + 1) * stride ≤ n * stride := Nat.mul_le_mul_right stride hi
  constructor <;> nlinarith only [hns, hj, h1]

lemma inMat_quad_sub {base stride half r c a : ℕ} (hr : r < 2) (hc : c < 2)
    (h : inMat (base + r * half * stride + c * half) stride half a) :
    inMat base stride (2 * half) a := by
  rcases h with ⟨i, hi, j, hj, rfl⟩
  refine ⟨r * half + i, by nlinarith only [hr, hi], c * half + j, by nlinarith only [hc, hj], ?_⟩
  ring

lemma inMat_quad_ne {base stride half r1 c1 r2 c2 a : ℕ}
    (h2s : 2 * half ≤ stride) (hr1 : r1 < 2) (hc1 : c1 < 2) (hr2 : r2 < 2) (hc2 : c2 < 2)
    (hne : r1 ≠ r2 ∨ c1 ≠ c2)
    (h1 : inMat (base + r1 * half * stride + c1 * half) stride half a)
    (h2 : inMat (base + r2 * half * stride + c2 * half) stride half a) : False := by
  rcases h1 with ⟨i1, hi1, j1, hj1, rfl⟩
  rcases h2 with ⟨i2, hi2, j2, hj2, heq⟩
  have heq' : (r1 * half + i1) * stride + (c1 * half + j1) =
      (r2 * half + i2) * stride + (c2 * half + j2) := by
    have : base + (r1 * half + i1) * stride + (c1 * half + j1) =
        base + (r2 * half + i2) * stride + (c2 * half + j2) := by
      linarith [heq]
    omega
  have ⟨hrow, hcol⟩ := rowMajor_inj (P := stride) (by nlinarith only [hc1, hj1, h2s])
    (by nlinarith only [hc2, hj2, h2s]) heq'
  rcases hne with hr | hc
  · have : r1 = 0 ∧ r2 = 1 ∨ r1 = 1 ∧ r2 = 0 := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · have : c1 = 0 ∧ c2 = 1 ∨ c1 = 1 ∧ c2 = 0 := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

lemma matView_congr_inMat {M base stride n : ℕ} {mem1 mem2 : ℕ → ℕ}
    (heq : ∀ a, inMat base stride n a → mem1 a = mem2 a) :
    ∀ i < n, ∀ j < n, matView M mem1 base stride i j = matView M mem2 base stride i j := by
  intro i hi j hj
  simp only [matView, heq _ ⟨i, hi, j, hj, rfl⟩]

lemma matView_quad_eq {M base stride half r c i j : ℕ} {mem : ℕ → ℕ} :
    matView M mem (base + r * half * stride + c * half) stride i j =
      quadOf (matView M mem base stride) half r c i j := by
  simp only [matView, quadOf]
  congr 2
  ring

def zmodBinOp {M : ℕ} : WordOp → ZMod M → ZMod M → ZMod M
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | _, _, _ => 0

lemma wordOp_bin_zmod {M a b : ℕ} {op : WordOp} (hop : op = .add ∨ op = .sub) (hb : b ≤ M) :
    ((wordOp M op a b : ℕ) : ZMod M) = zmodBinOp op (a : ZMod M) (b : ZMod M) := by
  rcases hop with rfl | rfl
  · exact wordOp_add_zmod M a b
  · exact wordOp_sub_zmod hb

def FrameAt (mem : ℕ → ℕ) (stackBase d stage k aB aS bB bS cB cS wB : ℕ) : Prop :=
  let f := stackBase + d * 9
  mem f = stage ∧ mem (f + 1) = k ∧ mem (f + 2) = aB ∧ mem (f + 3) = aS ∧
  mem (f + 4) = bB ∧ mem (f + 5) = bS ∧ mem (f + 6) = cB ∧ mem (f + 7) = cS ∧
  mem (f + 8) = wB

lemma FrameAt.congr {mem1 mem2 : ℕ → ℕ} {stackBase d stage k aB aS bB bS cB cS wB : ℕ}
    (h : FrameAt mem1 stackBase d stage k aB aS bB bS cB cS wB)
    (heq : ∀ a, stackBase + d * 9 ≤ a → a < stackBase + (d + 1) * 9 → mem2 a = mem1 a) :
    FrameAt mem2 stackBase d stage k aB aS bB bS cB cS wB :=
  ⟨(heq _ (by omega) (by omega)).trans h.1,
   (heq _ (by omega) (by omega)).trans h.2.1,
   (heq _ (by omega) (by omega)).trans h.2.2.1,
   (heq _ (by omega) (by omega)).trans h.2.2.2.1,
   (heq _ (by omega) (by omega)).trans h.2.2.2.2.1,
   (heq _ (by omega) (by omega)).trans h.2.2.2.2.2.1,
   (heq _ (by omega) (by omega)).trans h.2.2.2.2.2.2.1,
   (heq _ (by omega) (by omega)).trans h.2.2.2.2.2.2.2.1,
   (heq _ (by omega) (by omega)).trans h.2.2.2.2.2.2.2.2⟩

/-! #### Matrix Binary Operation (`dst := x ± y` on `n × n` views) -/

def matBinOpInner (op : WordOp) : Stmt :=
  sBlock [
    .calc .add R_MV1 R_MP1 R_MJ,
    .load R_MV1 R_MV1,
    .calc .add R_MV2 R_MP2 R_MJ,
    .load R_MV2 R_MV2,
    .calc op R_MV1 R_MV1 R_MV2,
    .calc .add R_MV3 R_MP3 R_MJ,
    .store R_MV3 R_MV1
  ]

def matBinOpOuter (op : WordOp) (rDst rDstS rX rXS rY rYS rN : ℕ) : Stmt :=
  stmts [
    sBlock [
      .calc .mul R_MP1 R_MI rXS,
      .calc .add R_MP1 rX R_MP1,
      .calc .mul R_MP2 R_MI rYS,
      .calc .add R_MP2 rY R_MP2
    ],
    sBlock [
      .calc .mul R_MP3 R_MI rDstS,
      .calc .add R_MP3 rDst R_MP3,
      .const R_MJ 0
    ],
    whileInc R_MJ rN R_ONE (matBinOpInner op)
  ]

def matBinOp (op : WordOp) (rDst rDstS rX rXS rY rYS rN : ℕ) : Stmt :=
  stmts [
    sConst R_MI 0,
    whileInc R_MI rN R_ONE (matBinOpOuter op rDst rDstS rX rXS rY rYS rN)
  ]

lemma matBinOpInner_writesRegLt (op : WordOp) :
    (matBinOpInner op).writesRegLt 117 = false := by
  simp [matBinOpInner, sBlock, Stmt.writesRegLt, R_MV1, R_MV2, R_MV3]

lemma matBinOpInner_writesRegRange (op : WordOp) :
    (matBinOpInner op).writesRegRange 120 122 = false := by
  simp [matBinOpInner, sBlock, Stmt.writesRegRange, R_MV1, R_MV2, R_MV3]

lemma matBinOp_writesRegLt (op : WordOp) (rDst rDstS rX rXS rY rYS rN : ℕ) :
    (matBinOp op rDst rDstS rX rXS rY rYS rN).writesRegLt 112 = false := by
  simp [matBinOp, matBinOpOuter, matBinOpInner, stmts, sBlock, whileInc, sConst, sAdd,
    Stmt.writesRegLt, R_MI, R_MJ, R_MP1, R_MP2, R_MP3, R_MV1, R_MV2, R_MV3]

lemma matBinOp_writesRegRange (op : WordOp) (rDst rDstS rX rXS rY rYS rN : ℕ) :
    (matBinOp op rDst rDstS rX rXS rY rYS rN).writesRegRange 120 122 = false := by
  simp [matBinOp, matBinOpOuter, matBinOpInner, stmts, sBlock, whileInc, sConst, sAdd,
    Stmt.writesRegRange, R_MI, R_MJ, R_MP1, R_MP2, R_MP3, R_MV1, R_MV2, R_MV3]

lemma eval_matBinOp {M : ℕ} (op : WordOp) (hop : op = .add ∨ op = .sub)
    (rDst rDstS rX rXS rY rYS rN : ℕ)
    (hrDst : rDst < 112) (hrDstS : rDstS < 112) (hrX : rX < 112) (hrXS : rXS < 112)
    (hrY : rY < 112) (hrYS : rYS < 112) (hrN : rN < 112)
    {dstB dstS xB xS yB yS n : ℕ}
    (hns_dst : n ≤ dstS) (hn_lt : n < M)
    (hx_lt : ∀ a, inMat xB xS n a → a < M)
    (hy_lt : ∀ a, inMat yB yS n a → a < M)
    (hdst_lt : ∀ a, inMat dstB dstS n a → a < M)
    (hx_disj : ∀ a, inMat xB xS n a → ¬ inMat dstB dstS n a)
    (hy_disj : ∀ a, inMat yB yS n a → ¬ inMat dstB dstS n a)
    {st : State} (hb : StateBounded M st) (h1 : st.reg R_ONE = 1)
    (hr_dst : st.reg rDst = dstB) (hr_dstS : st.reg rDstS = dstS)
    (hr_x : st.reg rX = xB) (hr_xS : st.reg rXS = xS)
    (hr_y : st.reg rY = yB) (hr_yS : st.reg rYS = yS) (hr_n : st.reg rN = n) :
    ∃ st' t, Eval M (matBinOp op rDst rDstS rX rXS rY rYS rN) st st' t ∧
      t ≤ 25 * (n * n) + 5 ∧
      StateBounded M st' ∧
      (∀ r < 112, st'.reg r = st.reg r) ∧
      (∀ r, 120 ≤ r → r < 122 → st'.reg r = st.reg r) ∧
      (∀ a, ¬ inMat dstB dstS n a → st'.mem a = st.mem a) ∧
      (∀ i < n, ∀ j < n,
        matView M st'.mem dstB dstS i j =
          zmodBinOp op (matView M st.mem xB xS i j) (matView M st.mem yB yS i j)) := by
  have hM_pos : 0 < M := by omega
  have hi0 := Eval.const (M := M) R_MI 0 st
  set st0 : State := { st with reg := Function.update st.reg R_MI (0 % M) }
  have hst0_lt112 : ∀ r < 112, st0.reg r = st.reg r :=
    fun r hr => Eval.reg_unchanged_lt hi0 (by decide) hr
  have hst0_b : StateBounded M st0 := hi0.stateBounded hM_pos hb
  let InvI (i : ℕ) (s : State) : Prop :=
    StateBounded M s ∧
    (∀ r < 112, s.reg r = st.reg r) ∧
    (∀ a, ¬ inMat dstB dstS n a → s.mem a = st.mem a) ∧
    (∀ i' < i, ∀ j' < n,
      matView M s.mem dstB dstS i' j' =
        zmodBinOp op (matView M st.mem xB xS i' j') (matView M st.mem yB yS i' j'))
  have houter := eval_whileInc (M := M) (idx := R_MI) (stop := rN) (rOne := R_ONE)
    (body := matBinOpOuter op rDst rDstS rX rXS rY rYS rN) InvI (fun _ => 10 * n + 9)
    (by dsimp only [R_MI]; omega) (by decide) (by
      intro i s ⟨sb, slt112, smem_out, sdone⟩ si sone hilt _
      have hin : i < n := by rw [slt112 rN hrN, hr_n] at hilt; exact hilt
      have h0n : 0 < n := by omega
      have ha_x0 : xB + i * xS < M := by
        have := hx_lt (xB + i * xS + 0) ⟨i, hin, 0, h0n, rfl⟩; omega
      have ha_y0 : yB + i * yS < M := by
        have := hy_lt (yB + i * yS + 0) ⟨i, hin, 0, h0n, rfl⟩; omega
      have ha_d0 : dstB + i * dstS < M := by
        have := hdst_lt (dstB + i * dstS + 0) ⟨i, hin, 0, h0n, rfl⟩; omega
      have hb1 := eval_sBlock (M := M)
        [.calc .mul R_MP1 R_MI rXS, .calc .add R_MP1 rX R_MP1,
         .calc .mul R_MP2 R_MI rYS, .calc .add R_MP2 rY R_MP2]
        (by simp [isStraight]) s
      set s1 := runStraight M
        [.calc .mul R_MP1 R_MI rXS, .calc .add R_MP1 rX R_MP1,
         .calc .mul R_MP2 R_MI rYS, .calc .add R_MP2 rY R_MP2] s
      have hs1_lt114 : ∀ r < 114, s1.reg r = s.reg r :=
        fun r hr => Eval.reg_unchanged_lt hb1
          (by simp [sBlock, Stmt.writesRegLt, R_MP1, R_MP2]) hr
      have hs1_mem : s1.mem = s.mem :=
        Eval.mem_unchanged hb1 (by simp [sBlock, Stmt.writesMem])
      have hs_x : s.reg rX = xB := (slt112 rX hrX).trans hr_x
      have hs_xS : s.reg rXS = xS := (slt112 rXS hrXS).trans hr_xS
      have hs_y : s.reg rY = yB := (slt112 rY hrY).trans hr_y
      have hs_yS : s.reg rYS = yS := (slt112 rYS hrYS).trans hr_yS
      have hne_mp1_x : rX ≠ R_MP1 := by dsimp only [R_MP1]; omega
      have hne_mp1_y : rY ≠ R_MP1 := by dsimp only [R_MP1]; omega
      have hne_mp1_yS : rYS ≠ R_MP1 := by dsimp only [R_MP1]; omega
      have hne_mp2_y : rY ≠ R_MP2 := by dsimp only [R_MP2]; omega
      have hs1_mp1 : s1.reg R_MP1 = xB + i * xS := by
        simp [s1, runStraight, si, hs_x, hs_xS, hne_mp1_x,
          wordOp_mul_eq (by omega : i * xS < M), wordOp_add_eq ha_x0]
      have hs1_mp2 : s1.reg R_MP2 = yB + i * yS := by
        simp [s1, runStraight, si, hs_y, hs_yS, hne_mp1_y, hne_mp1_yS, hne_mp2_y,
          wordOp_mul_eq (by omega : i * yS < M), wordOp_add_eq ha_y0]
      have hb2 := eval_sBlock (M := M)
        [.calc .mul R_MP3 R_MI rDstS, .calc .add R_MP3 rDst R_MP3, .const R_MJ 0]
        (by simp [isStraight]) s1
      set s2 := runStraight M
        [.calc .mul R_MP3 R_MI rDstS, .calc .add R_MP3 rDst R_MP3, .const R_MJ 0] s1
      have hs2_lt113 : ∀ r < 113, s2.reg r = s1.reg r :=
        fun r hr => Eval.reg_unchanged_lt hb2
          (by simp [sBlock, Stmt.writesRegLt, R_MP3, R_MJ]) hr
      have hs2_mem : s2.mem = s.mem :=
        (Eval.mem_unchanged hb2 (by simp [sBlock, Stmt.writesMem])).trans hs1_mem
      have hs2_b : StateBounded M s2 := (Eval.seq hb1 hb2).stateBounded hM_pos sb
      have hs1_dst : s1.reg rDst = dstB := (hs1_lt114 rDst (by omega)).trans ((slt112 rDst hrDst).trans hr_dst)
      have hs1_dstS : s1.reg rDstS = dstS := (hs1_lt114 rDstS (by omega)).trans ((slt112 rDstS hrDstS).trans hr_dstS)
      have hs1_i : s1.reg R_MI = i := (hs1_lt114 R_MI (by decide)).trans si
      have hne_mp3_d : rDst ≠ R_MP3 := by dsimp only [R_MP3]; omega
      have hs2_mp1 : s2.reg R_MP1 = xB + i * xS := by
        simp [s2, runStraight, hs1_mp1]
      have hs2_mp2 : s2.reg R_MP2 = yB + i * yS := by
        simp [s2, runStraight, hs1_mp2]
      have hs2_mp3 : s2.reg R_MP3 = dstB + i * dstS := by
        simp [s2, runStraight, hs1_i, hs1_dst, hs1_dstS, hne_mp3_d,
          wordOp_mul_eq (by omega : i * dstS < M), wordOp_add_eq ha_d0]
      have hs2_j : s2.reg R_MJ = 0 := by simp [s2, runStraight]
      -- Inner loop over j = 0 .. n-1
      let InvJ (j : ℕ) (u : State) : Prop :=
        StateBounded M u ∧
        (∀ r < 113, u.reg r = s2.reg r) ∧
        u.reg R_MP1 = xB + i * xS ∧ u.reg R_MP2 = yB + i * yS ∧ u.reg R_MP3 = dstB + i * dstS ∧
        (∀ a, ¬ inMat dstB dstS n a → u.mem a = st.mem a) ∧
        (∀ i' < i, ∀ j' < n,
          matView M u.mem dstB dstS i' j' =
            zmodBinOp op (matView M st.mem xB xS i' j') (matView M st.mem yB yS i' j')) ∧
        (∀ j' < j,
          matView M u.mem dstB dstS i j' =
            zmodBinOp op (matView M st.mem xB xS i j') (matView M st.mem yB yS i j'))
      have hinner := eval_whileInc (M := M) (idx := R_MJ) (stop := rN) (rOne := R_ONE)
        (body := matBinOpInner op) InvJ (fun _ => 7)
        (by dsimp only [R_MJ]; omega) (by decide) (by
          intro j u ⟨ub, ult113, ump1, ump2, ump3, umem_out, urow_prev, urow_cur⟩ uj uone hjlt _
          have hjn : j < n := by
            rw [ult113 rN (by omega), hs2_lt113 rN (by omega), hs1_lt114 rN (by omega), slt112 rN hrN, hr_n] at hjlt
            exact hjlt
          have hax : xB + i * xS + j < M := hx_lt _ ⟨i, hin, j, hjn, rfl⟩
          have hay : yB + i * yS + j < M := hy_lt _ ⟨i, hin, j, hjn, rfl⟩
          have had : dstB + i * dstS + j < M := hdst_lt _ ⟨i, hin, j, hjn, rfl⟩
          have hux : u.mem (xB + i * xS + j) = st.mem (xB + i * xS + j) :=
            umem_out _ (hx_disj _ ⟨i, hin, j, hjn, rfl⟩)
          have huy : u.mem (yB + i * yS + j) = st.mem (yB + i * yS + j) :=
            umem_out _ (hy_disj _ ⟨i, hin, j, hjn, rfl⟩)
          have hjb := eval_sBlock (M := M) [
            .calc .add R_MV1 R_MP1 R_MJ, .load R_MV1 R_MV1,
            .calc .add R_MV2 R_MP2 R_MJ, .load R_MV2 R_MV2,
            .calc op R_MV1 R_MV1 R_MV2,
            .calc .add R_MV3 R_MP3 R_MJ, .store R_MV3 R_MV1] (by simp [isStraight]) u
          set u' := runStraight M [
            .calc .add R_MV1 R_MP1 R_MJ, .load R_MV1 R_MV1,
            .calc .add R_MV2 R_MP2 R_MJ, .load R_MV2 R_MV2,
            .calc op R_MV1 R_MV1 R_MV2,
            .calc .add R_MV3 R_MP3 R_MJ, .store R_MV3 R_MV1] u
          have hu'_lt117 : ∀ r < 117, u'.reg r = u.reg r :=
            fun r hr => Eval.reg_unchanged_lt hjb (matBinOpInner_writesRegLt op) hr
          have hu'_b : StateBounded M u' := hjb.stateBounded hM_pos ub
          have hu'_mem : u'.mem = Function.update u.mem (dstB + i * dstS + j)
              (wordOp M op (st.mem (xB + i * xS + j)) (st.mem (yB + i * yS + j))) := by
            simp [u', runStraight, ump1, ump2, ump3, uj,
              wordOp_add_eq hax, wordOp_add_eq hay, wordOp_add_eq had, hux, huy]
          refine ⟨u', 7, hjb, le_refl _, (hu'_lt117 R_MJ (by decide)).trans uj,
            hu'_lt117 rN (by omega), (hu'_lt117 R_ONE (by decide)).trans uone,
            ⟨fun r => by
              by_cases hr' : r = R_MJ
              · subst hr'; simp [show j + 1 < M by omega]
              · simp [Function.update_of_ne hr', hu'_b.1], hu'_b.2⟩,
            fun r hr => by simp [Function.update_of_ne (show r ≠ R_MJ by dsimp only [R_MJ]; omega), hu'_lt117 r (by omega), ult113 r hr],
            by simp [Function.update_of_ne (by decide : R_MP1 ≠ R_MJ), hu'_lt117 R_MP1 (by decide), ump1],
            by simp [Function.update_of_ne (by decide : R_MP2 ≠ R_MJ), hu'_lt117 R_MP2 (by decide), ump2],
            by simp [Function.update_of_ne (by decide : R_MP3 ≠ R_MJ), hu'_lt117 R_MP3 (by decide), ump3],
            fun a ha => by
              have hne_a : a ≠ dstB + i * dstS + j := fun h => ha ⟨i, hin, j, hjn, h⟩
              rw [hu'_mem, Function.update_of_ne hne_a]
              exact umem_out a ha,
            fun i' hi' j' hj' => by
              have hne : dstB + i' * dstS + j' ≠ dstB + i * dstS + j := by
                intro heq
                have := rowMajor_inj (P := dstS) (by omega) (by omega) (by omega : i' * dstS + j' = i * dstS + j)
                omega
              simp only [matView, hu'_mem, Function.update_of_ne hne]
              exact urow_prev i' hi' j' hj',
            fun j' hj' => by
              by_cases hjj : j' = j
              · subst hjj
                simp only [matView, hu'_mem, Function.update_self]
                exact wordOp_bin_zmod hop (le_of_lt (hb.2 _))
              · have hne : dstB + i * dstS + j' ≠ dstB + i * dstS + j := by omega
                simp only [matView, hu'_mem, Function.update_of_ne hne]
                exact urow_cur j' (by omega)⟩)
        (lo := 0) (hi := n) (st := s2) (Nat.zero_le _) hn_lt hs2_j
        ((hs2_lt113 rN (by omega)).trans ((hs1_lt114 rN (by omega)).trans ((slt112 rN hrN).trans hr_n)))
        ((hs2_lt113 R_ONE (by decide)).trans ((hs1_lt114 R_ONE (by decide)).trans sone))
        ⟨hs2_b, fun _ _ => rfl, hs2_mp1, hs2_mp2, hs2_mp3,
         fun a ha => by rw [hs2_mem]; exact smem_out a ha,
         fun i' hi' j' hj' => by simp only [matView, hs2_mem]; exact sdone i' hi' j' hj',
         fun _ hj' => absurd hj' (Nat.not_lt_zero _)⟩
      obtain ⟨s3, tJ, hevJ, htJ, _, _, _, ⟨hs3b, hs3lt113, _, _, _, hs3out, hs3prev, hs3cur⟩⟩ := hinner
      have hsumJ : ∑ _j ∈ Finset.Ico 0 n, (7 + 3) = 10 * n := by simp; ring
      rw [hsumJ] at htJ
      have hbody : Eval M (matBinOpOuter op rDst rDstS rX rXS rY rYS rN) s s3 (4 + (3 + tJ)) :=
        Eval.seq hb1 (Eval.seq hb2 hevJ)
      refine ⟨s3, _, hbody, by omega,
        (hs3lt113 R_MI (by decide)).trans ((hs2_lt113 R_MI (by decide)).trans hs1_i),
        (hs3lt113 rN (by omega)).trans ((hs2_lt113 rN (by omega)).trans (hs1_lt114 rN (by omega))),
        (hs3lt113 R_ONE (by decide)).trans ((hs2_lt113 R_ONE (by decide)).trans ((hs1_lt114 R_ONE (by decide)).trans sone)),
        ⟨fun r => by
          by_cases hr' : r = R_MI
          · subst hr'; simp [show i + 1 < M by omega]
          · simp [Function.update_of_ne hr', hs3b.1], hs3b.2⟩,
        fun r hr => by
          simp [Function.update_of_ne (show r ≠ R_MI by dsimp only [R_MI]; omega),
            hs3lt113 r (by omega), hs2_lt113 r (by omega), hs1_lt114 r (by omega), slt112 r hr],
        hs3out,
        fun i' hi' j' hj' => by
          by_cases hii : i' = i
          · subst hii; exact hs3cur j' hj'
          · exact hs3prev i' (by omega) j' hj'⟩)
    (lo := 0) (hi := n) (st := st0) (Nat.zero_le _) hn_lt
    (by simp [st0]) ((hst0_lt112 rN hrN).trans hr_n) ((hst0_lt112 R_ONE (by decide)).trans h1)
    ⟨hst0_b, hst0_lt112, fun _ _ => rfl, fun _ hi' => absurd hi' (Nat.not_lt_zero _)⟩
  obtain ⟨st', tI, hevI, htI, _, _, _, ⟨sb', slt112', smem_out', sdone'⟩⟩ := houter
  have hsumI : ∑ _i ∈ Finset.Ico 0 n, (10 * n + 9 + 3) = n * (10 * n + 12) := by
    rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul]
  rw [hsumI] at htI
  have hall : Eval M (matBinOp op rDst rDstS rX rXS rY rYS rN) st st' (1 + tI) := Eval.seq hi0 hevI
  have htime : 1 + tI ≤ 25 * (n * n) + 5 := by
    have hn_le : n ≤ n * n := Nat.le_mul_self n
    nlinarith only [htI, hn_le]
  exact ⟨st', 1 + tI, hall, htime, sb', slt112',
    fun r hr1 hr2 => Eval.reg_unchanged_range hall (matBinOp_writesRegRange op rDst rDstS rX rXS rY rYS rN) hr1 hr2,
    smem_out', sdone'⟩

/-! #### Explicit-Stack Strassen Subroutines -/

def loadFrameStmt : Stmt :=
  stmts [
    sBlock [
      .calc .sub R_FADDR R_DEPTH R_ONE,
      .calc .mul R_FADDR R_FADDR R_NINE,
      .calc .add R_FADDR R_SBASE R_FADDR,
      .load R_STAGE R_FADDR,
      .calc .add R_NFADDR R_FADDR R_ONE,
      .load R_K R_NFADDR
    ],
    sBlock [
      .calc .add R_NFADDR R_NFADDR R_ONE,
      .load R_AB R_NFADDR,
      .calc .add R_NFADDR R_NFADDR R_ONE,
      .load R_AS R_NFADDR,
      .calc .add R_NFADDR R_NFADDR R_ONE,
      .load R_BB R_NFADDR
    ],
    sBlock [
      .calc .add R_NFADDR R_NFADDR R_ONE,
      .load R_BS R_NFADDR,
      .calc .add R_NFADDR R_NFADDR R_ONE,
      .load R_CB R_NFADDR,
      .calc .add R_NFADDR R_NFADDR R_ONE,
      .load R_CS R_NFADDR
    ],
    sBlock [
      .calc .add R_NFADDR R_NFADDR R_ONE,
      .load R_WB R_NFADDR,
      .calc .add R_NFADDR R_NFADDR R_ONE
    ]
  ]

def setupQuadsStmt : Stmt :=
  stmts [
    sBlock [
      .calc .div R_HALF R_K R_TWO,
      .calc .mul R_HQ R_HALF R_HALF,
      .calc .add R_A01 R_AB R_HALF,
      .calc .mul R_A10 R_HALF R_AS,
      .calc .add R_A10 R_AB R_A10,
      .calc .add R_A11 R_A10 R_HALF
    ],
    sBlock [
      .calc .add R_B01 R_BB R_HALF,
      .calc .mul R_B10 R_HALF R_BS,
      .calc .add R_B10 R_BB R_B10,
      .calc .add R_B11 R_B10 R_HALF
    ],
    sBlock [
      .calc .add R_C01 R_CB R_HALF,
      .calc .mul R_C10 R_HALF R_CS,
      .calc .add R_C10 R_CB R_C10,
      .calc .add R_C11 R_C10 R_HALF
    ],
    sBlock [
      .calc .add R_MT1 R_WB R_ZERO,
      .calc .add R_MT2 R_MT1 R_HQ,
      .calc .add R_MM1 R_MT2 R_HQ,
      .calc .add R_MM2 R_MM1 R_HQ,
      .calc .add R_MM3 R_MM2 R_HQ
    ],
    sBlock [
      .calc .add R_MM4 R_MM3 R_HQ,
      .calc .add R_MM5 R_MM4 R_HQ,
      .calc .add R_MM6 R_MM5 R_HQ,
      .calc .add R_MM7 R_MM6 R_HQ,
      .calc .add R_MCW R_MM7 R_HQ
    ]
  ]

def pushChildFrame (nextStage rCA rCAS rCB rCBS rCC : ℕ) : Stmt :=
  stmts [
    sBlock [
      .const R_SCONST nextStage,
      .store R_FADDR R_SCONST,
      .store R_NFADDR R_ZERO,
      .calc .add R_NFADDR R_NFADDR R_ONE,
      .store R_NFADDR R_HALF
    ],
    sBlock [
      .calc .add R_NFADDR R_NFADDR R_ONE,
      .store R_NFADDR rCA,
      .calc .add R_NFADDR R_NFADDR R_ONE,
      .store R_NFADDR rCAS,
      .calc .add R_NFADDR R_NFADDR R_ONE,
      .store R_NFADDR rCB
    ],
    sBlock [
      .calc .add R_NFADDR R_NFADDR R_ONE,
      .store R_NFADDR rCBS,
      .calc .add R_NFADDR R_NFADDR R_ONE,
      .store R_NFADDR rCC,
      .calc .add R_NFADDR R_NFADDR R_ONE,
      .store R_NFADDR R_HALF
    ],
    sBlock [
      .calc .add R_NFADDR R_NFADDR R_ONE,
      .store R_NFADDR R_MCW,
      .calc .add R_DEPTH R_DEPTH R_ONE
    ]
  ]

def strassenBaseBody : Stmt :=
  sBlock [
    .load R_MV1 R_AB,
    .load R_MV2 R_BB,
    .calc .mul R_MV1 R_MV1 R_MV2,
    .store R_CB R_MV1,
    .calc .sub R_DEPTH R_DEPTH R_ONE
  ]

def strassenStage0 : Stmt := stmts [
  matBinOp .add R_MT1 R_HALF R_AB R_AS R_A11 R_AS R_HALF,
  matBinOp .add R_MT2 R_HALF R_BB R_BS R_B11 R_BS R_HALF,
  pushChildFrame 1 R_MT1 R_HALF R_MT2 R_HALF R_MM1]

def strassenStage1 : Stmt := stmts [
  matBinOp .add R_MT1 R_HALF R_A10 R_AS R_A11 R_AS R_HALF,
  pushChildFrame 2 R_MT1 R_HALF R_BB R_BS R_MM2]

def strassenStage2 : Stmt := stmts [
  matBinOp .sub R_MT2 R_HALF R_B01 R_BS R_B11 R_BS R_HALF,
  pushChildFrame 3 R_AB R_AS R_MT2 R_HALF R_MM3]

def strassenStage3 : Stmt := stmts [
  matBinOp .sub R_MT2 R_HALF R_B10 R_BS R_BB R_BS R_HALF,
  pushChildFrame 4 R_A11 R_AS R_MT2 R_HALF R_MM4]

def strassenStage4 : Stmt := stmts [
  matBinOp .add R_MT1 R_HALF R_AB R_AS R_A01 R_AS R_HALF,
  pushChildFrame 5 R_MT1 R_HALF R_B11 R_BS R_MM5]

def strassenStage5 : Stmt := stmts [
  matBinOp .sub R_MT1 R_HALF R_A10 R_AS R_AB R_AS R_HALF,
  matBinOp .add R_MT2 R_HALF R_BB R_BS R_B01 R_BS R_HALF,
  pushChildFrame 6 R_MT1 R_HALF R_MT2 R_HALF R_MM6]

def strassenStage6 : Stmt := stmts [
  matBinOp .sub R_MT1 R_HALF R_A01 R_AS R_A11 R_AS R_HALF,
  matBinOp .add R_MT2 R_HALF R_B10 R_BS R_B11 R_BS R_HALF,
  pushChildFrame 7 R_MT1 R_HALF R_MT2 R_HALF R_MM7]

def strassenStage7 : Stmt := stmts [
  matBinOp .add R_MT1 R_HALF R_MM1 R_HALF R_MM4 R_HALF R_HALF,
  matBinOp .sub R_MT2 R_HALF R_MM7 R_HALF R_MM5 R_HALF R_HALF,
  matBinOp .add R_CB  R_CS   R_MT1 R_HALF R_MT2 R_HALF R_HALF,
  matBinOp .add R_C01 R_CS   R_MM3 R_HALF R_MM5 R_HALF R_HALF,
  matBinOp .add R_C10 R_CS   R_MM2 R_HALF R_MM4 R_HALF R_HALF,
  matBinOp .sub R_MT1 R_HALF R_MM1 R_HALF R_MM2 R_HALF R_HALF,
  matBinOp .add R_MT2 R_HALF R_MM3 R_HALF R_MM6 R_HALF R_HALF,
  matBinOp .add R_C11 R_CS   R_MT1 R_HALF R_MT2 R_HALF R_HALF,
  sSub R_DEPTH R_DEPTH R_ONE]

def strassenStageStmt : ℕ → Stmt
  | 0 => strassenStage0
  | 1 => strassenStage1
  | 2 => strassenStage2
  | 3 => strassenStage3
  | 4 => strassenStage4
  | 5 => strassenStage5
  | 6 => strassenStage6
  | _ => strassenStage7

def strassenDispatch : Stmt :=
  .ifLT R_STAGE R_ONE strassenStage0
    (.ifLT R_STAGE R_TWO strassenStage1
      (stmts [sConst R_SCONST 3, .ifLT R_STAGE R_SCONST strassenStage2
        (.ifLT R_STAGE R_FOUR strassenStage3
          (stmts [sConst R_SCONST 5, .ifLT R_STAGE R_SCONST strassenStage4
            (stmts [sConst R_SCONST 6, .ifLT R_STAGE R_SCONST strassenStage5
              (stmts [sConst R_SCONST 7, .ifLT R_STAGE R_SCONST strassenStage6
                strassenStage7])])]))]))

def strassenBody : Stmt :=
  stmts [
    loadFrameStmt,
    .ifLT R_K R_TWO strassenBaseBody (stmts [setupQuadsStmt, strassenDispatch])
  ]

def phase4InitFrame : Stmt :=
  stmts [
    sBlock [
      .calc .add R_FADDR R_SBASE R_ZERO,
      .store R_FADDR R_ZERO,
      .calc .add R_FADDR R_FADDR R_ONE,
      .store R_FADDR R_P,
      .calc .add R_FADDR R_FADDR R_ONE,
      .store R_FADDR R_LBASE
    ],
    sBlock [
      .calc .add R_FADDR R_FADDR R_ONE,
      .store R_FADDR R_P,
      .calc .add R_FADDR R_FADDR R_ONE,
      .store R_FADDR R_RBASE,
      .calc .add R_FADDR R_FADDR R_ONE,
      .store R_FADDR R_P
    ],
    sBlock [
      .calc .add R_FADDR R_FADDR R_ONE,
      .store R_FADDR R_CBASE,
      .calc .add R_FADDR R_FADDR R_ONE,
      .store R_FADDR R_P,
      .calc .add R_FADDR R_FADDR R_ONE,
      .store R_FADDR R_WBASE
    ],
    sConst R_DEPTH 1
  ]

def phase4StrassenStmt : Stmt :=
  .ifLT R_ZERO R_H
    (stmts [phase4InitFrame, .whileLT R_ZERO R_DEPTH strassenBody])
    .nop

def strassenBound : ℕ → ℕ
  | 0 => 100
  | s + 1 => 7 * strassenBound s + 1400 * 4 ^ s

lemma strassenBound_le (s : ℕ) : strassenBound s + 500 * 4 ^ s ≤ 600 * 7 ^ s := by
  induction s with
  | zero => simp [strassenBound]
  | succ s ih =>
      simp only [strassenBound, pow_succ]
      nlinarith only [ih, Nat.one_le_pow s 4 (by omega)]

lemma eval_loadFrame {M stackBase d stage k aB aS bB bS cB cS wB : ℕ}
    (hM : stackBase + (d + 1) * 9 + 2 < M)
    {st : State} (hc : ConstsOk M st) (hsb : st.reg R_SBASE = stackBase)
    (hdep : st.reg R_DEPTH = d + 1)
    (hfr : FrameAt st.mem stackBase d stage k aB aS bB bS cB cS wB) :
    ∃ st', Eval M loadFrameStmt st st' 21 ∧
      st'.mem = st.mem ∧
      (∀ r < 81, st'.reg r = st.reg r) ∧
      st'.reg R_FADDR = stackBase + d * 9 ∧
      st'.reg R_STAGE = stage ∧ st'.reg R_K = k ∧
      st'.reg R_AB = aB ∧ st'.reg R_AS = aS ∧
      st'.reg R_BB = bB ∧ st'.reg R_BS = bS ∧
      st'.reg R_CB = cB ∧ st'.reg R_CS = cS ∧
      st'.reg R_WB = wB ∧
      st'.reg R_NFADDR = stackBase + (d + 1) * 9 := by
  set f := stackBase + d * 9
  obtain ⟨hf0m, hf1m, hf2m, hf3m, hf4m, hf5m, hf6m, hf7m, hf8m⟩ := hfr
  change st.mem f = stage at hf0m
  change st.mem (f + 1) = k at hf1m
  change st.mem (f + 2) = aB at hf2m
  change st.mem (f + 3) = aS at hf3m
  change st.mem (f + 4) = bB at hf4m
  change st.mem (f + 5) = bS at hf5m
  change st.mem (f + 6) = cB at hf6m
  change st.mem (f + 7) = cS at hf7m
  change st.mem (f + 8) = wB at hf8m
  have h1 := eval_sBlock (M := M) [
    .calc .sub R_FADDR R_DEPTH R_ONE, .calc .mul R_FADDR R_FADDR R_NINE,
    .calc .add R_FADDR R_SBASE R_FADDR, .load R_STAGE R_FADDR,
    .calc .add R_NFADDR R_FADDR R_ONE, .load R_K R_NFADDR] (by decide) st
  set s1 := runStraight M [
    .calc .sub R_FADDR R_DEPTH R_ONE, .calc .mul R_FADDR R_FADDR R_NINE,
    .calc .add R_FADDR R_SBASE R_FADDR, .load R_STAGE R_FADDR,
    .calc .add R_NFADDR R_FADDR R_ONE, .load R_K R_NFADDR] st
  have h2 := eval_sBlock (M := M) [
    .calc .add R_NFADDR R_NFADDR R_ONE, .load R_AB R_NFADDR,
    .calc .add R_NFADDR R_NFADDR R_ONE, .load R_AS R_NFADDR,
    .calc .add R_NFADDR R_NFADDR R_ONE, .load R_BB R_NFADDR] (by decide) s1
  set s2 := runStraight M [
    .calc .add R_NFADDR R_NFADDR R_ONE, .load R_AB R_NFADDR,
    .calc .add R_NFADDR R_NFADDR R_ONE, .load R_AS R_NFADDR,
    .calc .add R_NFADDR R_NFADDR R_ONE, .load R_BB R_NFADDR] s1
  have h3 := eval_sBlock (M := M) [
    .calc .add R_NFADDR R_NFADDR R_ONE, .load R_BS R_NFADDR,
    .calc .add R_NFADDR R_NFADDR R_ONE, .load R_CB R_NFADDR,
    .calc .add R_NFADDR R_NFADDR R_ONE, .load R_CS R_NFADDR] (by decide) s2
  set s3 := runStraight M [
    .calc .add R_NFADDR R_NFADDR R_ONE, .load R_BS R_NFADDR,
    .calc .add R_NFADDR R_NFADDR R_ONE, .load R_CB R_NFADDR,
    .calc .add R_NFADDR R_NFADDR R_ONE, .load R_CS R_NFADDR] s2
  have h4 := eval_sBlock (M := M) [
    .calc .add R_NFADDR R_NFADDR R_ONE, .load R_WB R_NFADDR,
    .calc .add R_NFADDR R_NFADDR R_ONE] (by decide) s3
  set s4 := runStraight M [
    .calc .add R_NFADDR R_NFADDR R_ONE, .load R_WB R_NFADDR,
    .calc .add R_NFADDR R_NFADDR R_ONE] s3
  have hall : Eval M loadFrameStmt st s4 21 := Eval.seq h1 (Eval.seq h2 (Eval.seq h3 h4))
  have hs1_m : s1.mem = st.mem := Eval.mem_unchanged h1 (by decide)
  have hs2_m : s2.mem = st.mem := (Eval.mem_unchanged h2 (by decide)).trans hs1_m
  have hs3_m : s3.mem = st.mem := (Eval.mem_unchanged h3 (by decide)).trans hs2_m
  have hs4_m : s4.mem = st.mem := (Eval.mem_unchanged h4 (by decide)).trans hs3_m
  have h1_one : st.reg R_ONE = 1 := hc.2.1
  have h1_nine : st.reg R_NINE = 9 := hc.2.2.2.2.1
  have hsub : wordOp M .sub (d + 1) 1 = d := by rw [wordOp_sub_eq (by omega) (by omega)]; omega
  have hmul : wordOp M .mul d 9 = d * 9 := wordOp_mul_eq (by omega)
  have hadd0 : wordOp M .add stackBase (d * 9) = f := wordOp_add_eq (by omega)
  have hf1 : wordOp M .add f 1 = f + 1 := wordOp_add_eq (by omega)
  have hf2 : wordOp M .add (f + 1) 1 = f + 2 := wordOp_add_eq (by omega)
  have hf3 : wordOp M .add (f + 2) 1 = f + 3 := wordOp_add_eq (by omega)
  have hf4 : wordOp M .add (f + 3) 1 = f + 4 := wordOp_add_eq (by omega)
  have hf5 : wordOp M .add (f + 4) 1 = f + 5 := wordOp_add_eq (by omega)
  have hf6 : wordOp M .add (f + 5) 1 = f + 6 := wordOp_add_eq (by omega)
  have hf7 : wordOp M .add (f + 6) 1 = f + 7 := wordOp_add_eq (by omega)
  have hf8 : wordOp M .add (f + 7) 1 = f + 8 := wordOp_add_eq (by omega)
  have hf9 : wordOp M .add (f + 8) 1 = stackBase + (d + 1) * 9 := by rw [wordOp_add_eq (by omega)]; omega
  have hs1_fa : s1.reg R_FADDR = f := by simp [s1, runStraight, hdep, h1_one, h1_nine, hsb, hsub, hmul, hadd0]
  have hs1_st : s1.reg R_STAGE = stage := by simp [s1, runStraight, hdep, h1_one, h1_nine, hsb, hsub, hmul, hadd0, hf0m]
  have hs1_k : s1.reg R_K = k := by simp [s1, runStraight, hdep, h1_one, h1_nine, hsb, hsub, hmul, hadd0, hf1, hf1m]
  have hs1_nf : s1.reg R_NFADDR = f + 1 := by simp [s1, runStraight, hdep, h1_one, h1_nine, hsb, hsub, hmul, hadd0, hf1]
  have hs1_one : s1.reg R_ONE = 1 := (Eval.reg_unchanged h1 (by decide)).trans h1_one
  have hs2_ab : s2.reg R_AB = aB := by simp [s2, runStraight, hs1_nf, hs1_one, hs1_m, hf2, hf2m]
  have hs2_as : s2.reg R_AS = aS := by simp [s2, runStraight, hs1_nf, hs1_one, hs1_m, hf2, hf3, hf3m]
  have hs2_bb : s2.reg R_BB = bB := by simp [s2, runStraight, hs1_nf, hs1_one, hs1_m, hf2, hf3, hf4, hf4m]
  have hs2_nf : s2.reg R_NFADDR = f + 4 := by simp [s2, runStraight, hs1_nf, hs1_one, hf2, hf3, hf4]
  have hs2_one : s2.reg R_ONE = 1 := (Eval.reg_unchanged h2 (by decide)).trans hs1_one
  have hs3_bs : s3.reg R_BS = bS := by simp [s3, runStraight, hs2_nf, hs2_one, hs2_m, hf5, hf5m]
  have hs3_cb : s3.reg R_CB = cB := by simp [s3, runStraight, hs2_nf, hs2_one, hs2_m, hf5, hf6, hf6m]
  have hs3_cs : s3.reg R_CS = cS := by simp [s3, runStraight, hs2_nf, hs2_one, hs2_m, hf5, hf6, hf7, hf7m]
  have hs3_nf : s3.reg R_NFADDR = f + 7 := by simp [s3, runStraight, hs2_nf, hs2_one, hf5, hf6, hf7]
  have hs3_one : s3.reg R_ONE = 1 := (Eval.reg_unchanged h3 (by decide)).trans hs2_one
  have hs4_wb : s4.reg R_WB = wB := by simp [s4, runStraight, hs3_nf, hs3_one, hs3_m, hf8, hf8m]
  have hs4_nf : s4.reg R_NFADDR = stackBase + (d + 1) * 9 := by simp [s4, runStraight, hs3_nf, hs3_one, hf8, hf9]
  refine ⟨s4, hall, hs4_m, fun r hr => Eval.reg_unchanged_lt hall (by decide) hr,
    (Eval.reg_unchanged_lt (bound := 84) (Eval.seq h2 (Eval.seq h3 h4)) (by decide) (by decide)).trans hs1_fa,
    (Eval.reg_unchanged_lt (bound := 84) (Eval.seq h2 (Eval.seq h3 h4)) (by decide) (by decide)).trans hs1_st,
    (Eval.reg_unchanged_lt (bound := 84) (Eval.seq h2 (Eval.seq h3 h4)) (by decide) (by decide)).trans hs1_k,
    (Eval.reg_unchanged_lt (bound := 87) (Eval.seq h3 h4) (by decide) (by decide)).trans hs2_ab,
    (Eval.reg_unchanged_lt (bound := 87) (Eval.seq h3 h4) (by decide) (by decide)).trans hs2_as,
    (Eval.reg_unchanged_lt (bound := 87) (Eval.seq h3 h4) (by decide) (by decide)).trans hs2_bb,
    (Eval.reg_unchanged_lt (bound := 90) h4 (by decide) (by decide)).trans hs3_bs,
    (Eval.reg_unchanged_lt (bound := 90) h4 (by decide) (by decide)).trans hs3_cb,
    (Eval.reg_unchanged_lt (bound := 90) h4 (by decide) (by decide)).trans hs3_cs,
    hs4_wb, hs4_nf⟩

lemma eval_setupQuads {M half aB aS bB bS cB cS wB : ℕ}
    (hhalf_pos : 0 < half)
    (ha_lt : ∀ a, inMat aB aS (2 * half) a → a < M)
    (hb_lt : ∀ a, inMat bB bS (2 * half) a → a < M)
    (hc_lt : ∀ a, inMat cB cS (2 * half) a → a < M)
    (hw_lt : wB + 12 * (half * half) < M)
    {st : State} (h0 : st.reg R_ZERO = 0) (h2 : st.reg R_TWO = 2)
    (hk : st.reg R_K = 2 * half)
    (hab : st.reg R_AB = aB) (has : st.reg R_AS = aS)
    (hbb : st.reg R_BB = bB) (hbs : st.reg R_BS = bS)
    (hcb : st.reg R_CB = cB) (hcs : st.reg R_CS = cS)
    (hwb : st.reg R_WB = wB) :
    ∃ st', Eval M setupQuadsStmt st st' 24 ∧
      st'.mem = st.mem ∧
      (∀ r < 91, st'.reg r = st.reg r) ∧
      (∀ r, 112 ≤ r → r < 122 → st'.reg r = st.reg r) ∧
      st'.reg R_HALF = half ∧ st'.reg R_HQ = half * half ∧
      st'.reg R_A01 = aB + half ∧ st'.reg R_A10 = aB + half * aS ∧ st'.reg R_A11 = aB + half * aS + half ∧
      st'.reg R_B01 = bB + half ∧ st'.reg R_B10 = bB + half * bS ∧ st'.reg R_B11 = bB + half * bS + half ∧
      st'.reg R_C01 = cB + half ∧ st'.reg R_C10 = cB + half * cS ∧ st'.reg R_C11 = cB + half * cS + half ∧
      st'.reg R_MT1 = wB ∧ st'.reg R_MT2 = wB + half * half ∧
      st'.reg R_MM1 = wB + 2 * (half * half) ∧ st'.reg R_MM2 = wB + 3 * (half * half) ∧
      st'.reg R_MM3 = wB + 4 * (half * half) ∧ st'.reg R_MM4 = wB + 5 * (half * half) ∧
      st'.reg R_MM5 = wB + 6 * (half * half) ∧ st'.reg R_MM6 = wB + 7 * (half * half) ∧
      st'.reg R_MM7 = wB + 8 * (half * half) ∧ st'.reg R_MCW = wB + 9 * (half * half) := by
  set hq := half * half
  have ha01_lt : aB + half < M := by have := ha_lt (aB + 0 * aS + half) ⟨0, by omega, half, by omega, rfl⟩; simp at this; exact this
  have ha10_lt : aB + half * aS < M := by have := ha_lt (aB + half * aS + 0) ⟨half, by omega, 0, by omega, rfl⟩; simp at this; exact this
  have ha11_lt : aB + half * aS + half < M := ha_lt _ ⟨half, by omega, half, by omega, rfl⟩
  have hb01_lt : bB + half < M := by have := hb_lt (bB + 0 * bS + half) ⟨0, by omega, half, by omega, rfl⟩; simp at this; exact this
  have hb10_lt : bB + half * bS < M := by have := hb_lt (bB + half * bS + 0) ⟨half, by omega, 0, by omega, rfl⟩; simp at this; exact this
  have hb11_lt : bB + half * bS + half < M := hb_lt _ ⟨half, by omega, half, by omega, rfl⟩
  have hc01_lt : cB + half < M := by have := hc_lt (cB + 0 * cS + half) ⟨0, by omega, half, by omega, rfl⟩; simp at this; exact this
  have hc10_lt : cB + half * cS < M := by have := hc_lt (cB + half * cS + 0) ⟨half, by omega, 0, by omega, rfl⟩; simp at this; exact this
  have hc11_lt : cB + half * cS + half < M := hc_lt _ ⟨half, by omega, half, by omega, rfl⟩
  have hdiv : wordOp M .div (2 * half) 2 = half := by simp [wordOp]
  have hhq : wordOp M .mul half half = hq := wordOp_mul_eq (by omega)
  have e1 := eval_sBlock (M := M) [
    .calc .div R_HALF R_K R_TWO, .calc .mul R_HQ R_HALF R_HALF,
    .calc .add R_A01 R_AB R_HALF, .calc .mul R_A10 R_HALF R_AS,
    .calc .add R_A10 R_AB R_A10, .calc .add R_A11 R_A10 R_HALF] (by decide) st
  set s1 := runStraight M [
    .calc .div R_HALF R_K R_TWO, .calc .mul R_HQ R_HALF R_HALF,
    .calc .add R_A01 R_AB R_HALF, .calc .mul R_A10 R_HALF R_AS,
    .calc .add R_A10 R_AB R_A10, .calc .add R_A11 R_A10 R_HALF] st
  have e2 := eval_sBlock (M := M) [
    .calc .add R_B01 R_BB R_HALF, .calc .mul R_B10 R_HALF R_BS,
    .calc .add R_B10 R_BB R_B10, .calc .add R_B11 R_B10 R_HALF] (by decide) s1
  set s2 := runStraight M [
    .calc .add R_B01 R_BB R_HALF, .calc .mul R_B10 R_HALF R_BS,
    .calc .add R_B10 R_BB R_B10, .calc .add R_B11 R_B10 R_HALF] s1
  have e3 := eval_sBlock (M := M) [
    .calc .add R_C01 R_CB R_HALF, .calc .mul R_C10 R_HALF R_CS,
    .calc .add R_C10 R_CB R_C10, .calc .add R_C11 R_C10 R_HALF] (by decide) s2
  set s3 := runStraight M [
    .calc .add R_C01 R_CB R_HALF, .calc .mul R_C10 R_HALF R_CS,
    .calc .add R_C10 R_CB R_C10, .calc .add R_C11 R_C10 R_HALF] s2
  have e4 := eval_sBlock (M := M) [
    .calc .add R_MT1 R_WB R_ZERO, .calc .add R_MT2 R_MT1 R_HQ,
    .calc .add R_MM1 R_MT2 R_HQ, .calc .add R_MM2 R_MM1 R_HQ,
    .calc .add R_MM3 R_MM2 R_HQ] (by decide) s3
  set s4 := runStraight M [
    .calc .add R_MT1 R_WB R_ZERO, .calc .add R_MT2 R_MT1 R_HQ,
    .calc .add R_MM1 R_MT2 R_HQ, .calc .add R_MM2 R_MM1 R_HQ,
    .calc .add R_MM3 R_MM2 R_HQ] s3
  have e5 := eval_sBlock (M := M) [
    .calc .add R_MM4 R_MM3 R_HQ, .calc .add R_MM5 R_MM4 R_HQ,
    .calc .add R_MM6 R_MM5 R_HQ, .calc .add R_MM7 R_MM6 R_HQ,
    .calc .add R_MCW R_MM7 R_HQ] (by decide) s4
  set s5 := runStraight M [
    .calc .add R_MM4 R_MM3 R_HQ, .calc .add R_MM5 R_MM4 R_HQ,
    .calc .add R_MM6 R_MM5 R_HQ, .calc .add R_MM7 R_MM6 R_HQ,
    .calc .add R_MCW R_MM7 R_HQ] s4
  have hall : Eval M setupQuadsStmt st s5 24 :=
    Eval.seq e1 (Eval.seq e2 (Eval.seq e3 (Eval.seq e4 e5)))
  have hs1_half : s1.reg R_HALF = half := by simp [s1, runStraight, hk, h2, hdiv]
  have hs1_hq : s1.reg R_HQ = hq := by simp [s1, runStraight, hk, h2, hdiv, hhq]
  have hs1_a01 : s1.reg R_A01 = aB + half := by simp [s1, runStraight, hk, h2, hab, hdiv, wordOp_add_eq ha01_lt]
  have hs1_a10 : s1.reg R_A10 = aB + half * aS := by
    simp [s1, runStraight, hk, h2, hab, has, hdiv, wordOp_mul_eq (by omega : half * aS < M), wordOp_add_eq ha10_lt]
  have hs1_a11 : s1.reg R_A11 = aB + half * aS + half := by
    simp [s1, runStraight, hk, h2, hab, has, hdiv, wordOp_mul_eq (by omega : half * aS < M),
      wordOp_add_eq ha10_lt, wordOp_add_eq ha11_lt]
  have hs1_lt91 : ∀ r < 91, s1.reg r = st.reg r := fun r hr => Eval.reg_unchanged_lt e1 (by decide) hr
  have hs2_lt96 : ∀ r < 96, s2.reg r = s1.reg r := fun r hr => Eval.reg_unchanged_lt e2 (by decide) hr
  have hs3_lt99 : ∀ r < 99, s3.reg r = s2.reg r := fun r hr => Eval.reg_unchanged_lt e3 (by decide) hr
  have hs4_lt102 : ∀ r < 102, s4.reg r = s3.reg r := fun r hr => Eval.reg_unchanged_lt e4 (by decide) hr
  have hs5_lt107 : ∀ r < 107, s5.reg r = s4.reg r := fun r hr => Eval.reg_unchanged_lt e5 (by decide) hr
  have hs1_bb : s1.reg R_BB = bB := (hs1_lt91 R_BB (by decide)).trans hbb
  have hs1_bs : s1.reg R_BS = bS := (hs1_lt91 R_BS (by decide)).trans hbs
  have hs2_b01 : s2.reg R_B01 = bB + half := by simp [s2, runStraight, hs1_bb, hs1_half, wordOp_add_eq hb01_lt]
  have hs2_b10 : s2.reg R_B10 = bB + half * bS := by
    simp [s2, runStraight, hs1_bb, hs1_bs, hs1_half, wordOp_mul_eq (by omega : half * bS < M), wordOp_add_eq hb10_lt]
  have hs2_b11 : s2.reg R_B11 = bB + half * bS + half := by
    simp [s2, runStraight, hs1_bb, hs1_bs, hs1_half, wordOp_mul_eq (by omega : half * bS < M),
      wordOp_add_eq hb10_lt, wordOp_add_eq hb11_lt]
  have hs2_cb : s2.reg R_CB = cB := (hs2_lt96 R_CB (by decide)).trans ((hs1_lt91 R_CB (by decide)).trans hcb)
  have hs2_cs : s2.reg R_CS = cS := (hs2_lt96 R_CS (by decide)).trans ((hs1_lt91 R_CS (by decide)).trans hcs)
  have hs2_half : s2.reg R_HALF = half := (hs2_lt96 R_HALF (by decide)).trans hs1_half
  have hs3_c01 : s3.reg R_C01 = cB + half := by simp [s3, runStraight, hs2_cb, hs2_half, wordOp_add_eq hc01_lt]
  have hs3_c10 : s3.reg R_C10 = cB + half * cS := by
    simp [s3, runStraight, hs2_cb, hs2_cs, hs2_half, wordOp_mul_eq (by omega : half * cS < M), wordOp_add_eq hc10_lt]
  have hs3_c11 : s3.reg R_C11 = cB + half * cS + half := by
    simp [s3, runStraight, hs2_cb, hs2_cs, hs2_half, wordOp_mul_eq (by omega : half * cS < M),
      wordOp_add_eq hc10_lt, wordOp_add_eq hc11_lt]
  have hs3_wb : s3.reg R_WB = wB := (hs3_lt99 R_WB (by decide)).trans ((hs2_lt96 R_WB (by decide)).trans ((hs1_lt91 R_WB (by decide)).trans hwb))
  have hs3_0 : s3.reg R_ZERO = 0 := (hs3_lt99 R_ZERO (by decide)).trans ((hs2_lt96 R_ZERO (by decide)).trans ((hs1_lt91 R_ZERO (by decide)).trans h0))
  have hs3_hq : s3.reg R_HQ = hq := (hs3_lt99 R_HQ (by decide)).trans ((hs2_lt96 R_HQ (by decide)).trans hs1_hq)
  have hw0 : wordOp M .add wB 0 = wB := wordOp_add_eq (by omega)
  have hw1 : wordOp M .add wB hq = wB + hq := wordOp_add_eq (by omega)
  have hw2 : wordOp M .add (wB + hq) hq = wB + 2 * hq := by rw [wordOp_add_eq (by omega)]; ring
  have hw3 : wordOp M .add (wB + 2 * hq) hq = wB + 3 * hq := by rw [wordOp_add_eq (by omega)]; ring
  have hw4 : wordOp M .add (wB + 3 * hq) hq = wB + 4 * hq := by rw [wordOp_add_eq (by omega)]; ring
  have hw5 : wordOp M .add (wB + 4 * hq) hq = wB + 5 * hq := by rw [wordOp_add_eq (by omega)]; ring
  have hw6 : wordOp M .add (wB + 5 * hq) hq = wB + 6 * hq := by rw [wordOp_add_eq (by omega)]; ring
  have hw7 : wordOp M .add (wB + 6 * hq) hq = wB + 7 * hq := by rw [wordOp_add_eq (by omega)]; ring
  have hw8 : wordOp M .add (wB + 7 * hq) hq = wB + 8 * hq := by rw [wordOp_add_eq (by omega)]; ring
  have hw9 : wordOp M .add (wB + 8 * hq) hq = wB + 9 * hq := by rw [wordOp_add_eq (by omega)]; ring
  have hs4_mt1 : s4.reg R_MT1 = wB := by simp [s4, runStraight, hs3_wb, hs3_0, hw0]
  have hs4_mt2 : s4.reg R_MT2 = wB + hq := by simp [s4, runStraight, hs3_wb, hs3_0, hs3_hq, hw0, hw1]
  have hs4_mm1 : s4.reg R_MM1 = wB + 2 * hq := by simp [s4, runStraight, hs3_wb, hs3_0, hs3_hq, hw0, hw1, hw2]
  have hs4_mm2 : s4.reg R_MM2 = wB + 3 * hq := by simp [s4, runStraight, hs3_wb, hs3_0, hs3_hq, hw0, hw1, hw2, hw3]
  have hs4_mm3 : s4.reg R_MM3 = wB + 4 * hq := by simp [s4, runStraight, hs3_wb, hs3_0, hs3_hq, hw0, hw1, hw2, hw3, hw4]
  have hs4_hq : s4.reg R_HQ = hq := (hs4_lt102 R_HQ (by decide)).trans hs3_hq
  have hs5_mm4 : s5.reg R_MM4 = wB + 5 * hq := by simp [s5, runStraight, hs4_mm3, hs4_hq, hw5]
  have hs5_mm5 : s5.reg R_MM5 = wB + 6 * hq := by simp [s5, runStraight, hs4_mm3, hs4_hq, hw5, hw6]
  have hs5_mm6 : s5.reg R_MM6 = wB + 7 * hq := by simp [s5, runStraight, hs4_mm3, hs4_hq, hw5, hw6, hw7]
  have hs5_mm7 : s5.reg R_MM7 = wB + 8 * hq := by simp [s5, runStraight, hs4_mm3, hs4_hq, hw5, hw6, hw7, hw8]
  have hs5_mcw : s5.reg R_MCW = wB + 9 * hq := by simp [s5, runStraight, hs4_mm3, hs4_hq, hw5, hw6, hw7, hw8, hw9]
  refine ⟨s5, hall, Eval.mem_unchanged hall (by decide),
    fun r hr => Eval.reg_unchanged_lt hall (by decide) hr,
    fun r hr1 hr2 => Eval.reg_unchanged_range hall (by decide) hr1 hr2,
    (hs5_lt107 R_HALF (by decide)).trans ((hs4_lt102 R_HALF (by decide)).trans ((hs3_lt99 R_HALF (by decide)).trans hs2_half)),
    (hs5_lt107 R_HQ (by decide)).trans hs4_hq,
    (hs5_lt107 R_A01 (by decide)).trans ((hs4_lt102 R_A01 (by decide)).trans ((hs3_lt99 R_A01 (by decide)).trans ((hs2_lt96 R_A01 (by decide)).trans hs1_a01))),
    (hs5_lt107 R_A10 (by decide)).trans ((hs4_lt102 R_A10 (by decide)).trans ((hs3_lt99 R_A10 (by decide)).trans ((hs2_lt96 R_A10 (by decide)).trans hs1_a10))),
    (hs5_lt107 R_A11 (by decide)).trans ((hs4_lt102 R_A11 (by decide)).trans ((hs3_lt99 R_A11 (by decide)).trans ((hs2_lt96 R_A11 (by decide)).trans hs1_a11))),
    (hs5_lt107 R_B01 (by decide)).trans ((hs4_lt102 R_B01 (by decide)).trans ((hs3_lt99 R_B01 (by decide)).trans hs2_b01)),
    (hs5_lt107 R_B10 (by decide)).trans ((hs4_lt102 R_B10 (by decide)).trans ((hs3_lt99 R_B10 (by decide)).trans hs2_b10)),
    (hs5_lt107 R_B11 (by decide)).trans ((hs4_lt102 R_B11 (by decide)).trans ((hs3_lt99 R_B11 (by decide)).trans hs2_b11)),
    (hs5_lt107 R_C01 (by decide)).trans ((hs4_lt102 R_C01 (by decide)).trans hs3_c01),
    (hs5_lt107 R_C10 (by decide)).trans ((hs4_lt102 R_C10 (by decide)).trans hs3_c10),
    (hs5_lt107 R_C11 (by decide)).trans ((hs4_lt102 R_C11 (by decide)).trans hs3_c11),
    (hs5_lt107 R_MT1 (by decide)).trans hs4_mt1,
    (hs5_lt107 R_MT2 (by decide)).trans hs4_mt2,
    (hs5_lt107 R_MM1 (by decide)).trans hs4_mm1,
    (hs5_lt107 R_MM2 (by decide)).trans hs4_mm2,
    (hs5_lt107 R_MM3 (by decide)).trans hs4_mm3,
    hs5_mm4, hs5_mm5, hs5_mm6, hs5_mm7, hs5_mcw⟩

lemma ne_frame_slots {stackBase d a : ℕ}
    (hnef : a ≠ stackBase + d * 9)
    (hnenf : ¬ (stackBase + (d + 1) * 9 ≤ a ∧ a < stackBase + (d + 2) * 9)) :
    a ≠ (stackBase + d * 9) + 17 ∧ a ≠ (stackBase + d * 9) + 16 ∧ a ≠ (stackBase + d * 9) + 15 ∧
    a ≠ (stackBase + d * 9) + 14 ∧ a ≠ (stackBase + d * 9) + 13 ∧ a ≠ (stackBase + d * 9) + 12 ∧
    a ≠ (stackBase + d * 9) + 11 ∧ a ≠ (stackBase + d * 9) + 10 ∧ a ≠ (stackBase + d * 9) + 9 ∧
    a ≠ stackBase + d * 9 := by
  omega

lemma pushChildFrame_writesRegLt (nextStage rCA rCAS rCB rCBS rCC : ℕ) :
    (pushChildFrame nextStage rCA rCAS rCB rCBS rCC).writesRegLt 80 = false := by
  simp [pushChildFrame, stmts, sBlock, Stmt.writesRegLt, R_SCONST, R_NFADDR, R_DEPTH]

lemma eval_pushChildFrame {M stackBase d stage k aB aS bB bS cB cS wB : ℕ}
    (nextStage rCA rCAS rCB rCBS rCC : ℕ)
    (hnext_lt : nextStage < M)
    (hrCA : rCA < 120) (hrCAS : rCAS < 120) (hrCB : rCB < 120) (hrCBS : rCBS < 120) (hrCC : rCC < 120)
    (hM : stackBase + (d + 2) * 9 + 2 < M)
    {st : State} (hb : StateBounded M st) (h0 : st.reg R_ZERO = 0) (h1 : st.reg R_ONE = 1)
    (hdep : st.reg R_DEPTH = d + 1)
    (hfa : st.reg R_FADDR = stackBase + d * 9)
    (hnfa : st.reg R_NFADDR = stackBase + (d + 1) * 9)
    (hfr : FrameAt st.mem stackBase d stage k aB aS bB bS cB cS wB) :
    ∃ st', Eval M (pushChildFrame nextStage rCA rCAS rCB rCBS rCC) st st' 20 ∧
      StateBounded M st' ∧
      st'.reg R_DEPTH = d + 2 ∧
      (∀ r < 80, st'.reg r = st.reg r) ∧
      FrameAt st'.mem stackBase d nextStage k aB aS bB bS cB cS wB ∧
      FrameAt st'.mem stackBase (d + 1) 0 (st.reg R_HALF)
        (st.reg rCA) (st.reg rCAS) (st.reg rCB) (st.reg rCBS)
        (st.reg rCC) (st.reg R_HALF) (st.reg R_MCW) ∧
      (∀ a, a ≠ stackBase + d * 9 →
        ¬ (stackBase + (d + 1) * 9 ≤ a ∧ a < stackBase + (d + 2) * 9) →
        st'.mem a = st.mem a) := by
  have hM_pos : 0 < M := by omega
  set f := stackBase + d * 9
  have hnf_eq : stackBase + (d + 1) * 9 = f + 9 := by simp only [f]; omega
  rw [hnf_eq] at hnfa
  have hnf1 : wordOp M .add (f + 9) 1 = f + 10 := wordOp_add_eq (by omega)
  have hnf2 : wordOp M .add (f + 10) 1 = f + 11 := wordOp_add_eq (by omega)
  have hnf3 : wordOp M .add (f + 11) 1 = f + 12 := wordOp_add_eq (by omega)
  have hnf4 : wordOp M .add (f + 12) 1 = f + 13 := wordOp_add_eq (by omega)
  have hnf5 : wordOp M .add (f + 13) 1 = f + 14 := wordOp_add_eq (by omega)
  have hnf6 : wordOp M .add (f + 14) 1 = f + 15 := wordOp_add_eq (by omega)
  have hnf7 : wordOp M .add (f + 15) 1 = f + 16 := wordOp_add_eq (by omega)
  have hnf8 : wordOp M .add (f + 16) 1 = f + 17 := wordOp_add_eq (by omega)
  have hd2 : wordOp M .add (d + 1) 1 = d + 2 := wordOp_add_eq (by omega)
  have hne_ca : rCA ≠ R_NFADDR := by dsimp only [R_NFADDR]; omega
  have hne_cas : rCAS ≠ R_NFADDR := by dsimp only [R_NFADDR]; omega
  have hne_cb : rCB ≠ R_NFADDR := by dsimp only [R_NFADDR]; omega
  have hne_cbs : rCBS ≠ R_NFADDR := by dsimp only [R_NFADDR]; omega
  have hne_cc : rCC ≠ R_NFADDR := by dsimp only [R_NFADDR]; omega
  have e1 := eval_sBlock (M := M) [
    .const R_SCONST nextStage, .store R_FADDR R_SCONST,
    .store R_NFADDR R_ZERO, .calc .add R_NFADDR R_NFADDR R_ONE,
    .store R_NFADDR R_HALF] (by simp [isStraight]) st
  set s1 := runStraight M [
    .const R_SCONST nextStage, .store R_FADDR R_SCONST,
    .store R_NFADDR R_ZERO, .calc .add R_NFADDR R_NFADDR R_ONE,
    .store R_NFADDR R_HALF] st
  have e2 := eval_sBlock (M := M) [
    .calc .add R_NFADDR R_NFADDR R_ONE, .store R_NFADDR rCA,
    .calc .add R_NFADDR R_NFADDR R_ONE, .store R_NFADDR rCAS,
    .calc .add R_NFADDR R_NFADDR R_ONE, .store R_NFADDR rCB] (by simp [isStraight]) s1
  set s2 := runStraight M [
    .calc .add R_NFADDR R_NFADDR R_ONE, .store R_NFADDR rCA,
    .calc .add R_NFADDR R_NFADDR R_ONE, .store R_NFADDR rCAS,
    .calc .add R_NFADDR R_NFADDR R_ONE, .store R_NFADDR rCB] s1
  have e3 := eval_sBlock (M := M) [
    .calc .add R_NFADDR R_NFADDR R_ONE, .store R_NFADDR rCBS,
    .calc .add R_NFADDR R_NFADDR R_ONE, .store R_NFADDR rCC,
    .calc .add R_NFADDR R_NFADDR R_ONE, .store R_NFADDR R_HALF] (by simp [isStraight]) s2
  set s3 := runStraight M [
    .calc .add R_NFADDR R_NFADDR R_ONE, .store R_NFADDR rCBS,
    .calc .add R_NFADDR R_NFADDR R_ONE, .store R_NFADDR rCC,
    .calc .add R_NFADDR R_NFADDR R_ONE, .store R_NFADDR R_HALF] s2
  have e4 := eval_sBlock (M := M) [
    .calc .add R_NFADDR R_NFADDR R_ONE, .store R_NFADDR R_MCW,
    .calc .add R_DEPTH R_DEPTH R_ONE] (by simp [isStraight]) s3
  set s4 := runStraight M [
    .calc .add R_NFADDR R_NFADDR R_ONE, .store R_NFADDR R_MCW,
    .calc .add R_DEPTH R_DEPTH R_ONE] s3
  have hall : Eval M (pushChildFrame nextStage rCA rCAS rCB rCBS rCC) st s4 20 :=
    Eval.seq e1 (Eval.seq e2 (Eval.seq e3 e4))
  have hs1_lt120 : ∀ r < 120, s1.reg r = st.reg r :=
    fun r hr => Eval.reg_unchanged_lt e1 (by simp [sBlock, Stmt.writesRegLt, R_SCONST, R_NFADDR]) hr
  have hs2_lt120 : ∀ r < 120, s2.reg r = s1.reg r :=
    fun r hr => Eval.reg_unchanged_lt e2 (by simp [sBlock, Stmt.writesRegLt, R_NFADDR]) hr
  have hs3_lt120 : ∀ r < 120, s3.reg r = s2.reg r :=
    fun r hr => Eval.reg_unchanged_lt e3 (by simp [sBlock, Stmt.writesRegLt, R_NFADDR]) hr
  have hs1_nf : s1.reg R_NFADDR = f + 10 := by simp [s1, runStraight, hnfa, h1, hnf1]
  have hs2_nf : s2.reg R_NFADDR = f + 13 := by simp [s2, runStraight, hs1_nf, hs1_lt120 R_ONE (by decide), h1, hnf2, hnf3, hnf4]
  have hs3_nf : s3.reg R_NFADDR = f + 16 := by simp [s3, runStraight, hs2_nf, hs2_lt120 R_ONE (by decide), hs1_lt120 R_ONE (by decide), h1, hnf5, hnf6, hnf7]
  have hs4_dep : s4.reg R_DEPTH = d + 2 := by
    simp [s4, runStraight, hs3_lt120 R_DEPTH (by decide), hs2_lt120 R_DEPTH (by decide),
      hs1_lt120 R_DEPTH (by decide), hs3_lt120 R_ONE (by decide), hs2_lt120 R_ONE (by decide),
      hs1_lt120 R_ONE (by decide), hdep, h1, hd2]
  have hmem1 : s1.mem = Function.update (Function.update (Function.update st.mem f nextStage) (f + 9) 0) (f + 10) (st.reg R_HALF) := by
    simp [s1, runStraight, hfa, hnfa, h0, h1, hnf1, Nat.mod_eq_of_lt hnext_lt]
  have hmem2 : s2.mem = Function.update (Function.update (Function.update s1.mem (f + 11) (st.reg rCA)) (f + 12) (st.reg rCAS)) (f + 13) (st.reg rCB) := by
    simp [s2, runStraight, hs1_nf, hs1_lt120 R_ONE (by decide), hs1_lt120 rCA hrCA,
      hs1_lt120 rCAS hrCAS, hs1_lt120 rCB hrCB, hne_ca, hne_cas, hne_cb, h1, hnf2, hnf3, hnf4]
  have hmem3 : s3.mem = Function.update (Function.update (Function.update s2.mem (f + 14) (st.reg rCBS)) (f + 15) (st.reg rCC)) (f + 16) (st.reg R_HALF) := by
    simp [s3, runStraight, hs2_nf, hs2_lt120 R_ONE (by decide), hs1_lt120 R_ONE (by decide),
      hs2_lt120 rCBS hrCBS, hs1_lt120 rCBS hrCBS, hs2_lt120 rCC hrCC, hs1_lt120 rCC hrCC,
      hs2_lt120 R_HALF (by decide), hs1_lt120 R_HALF (by decide), hne_cbs, hne_cc, h1, hnf5, hnf6, hnf7]
  have hmem4 : s4.mem = Function.update s3.mem (f + 17) (st.reg R_MCW) := by
    simp [s4, runStraight, hs3_nf, hs3_lt120 R_ONE (by decide), hs2_lt120 R_ONE (by decide),
      hs1_lt120 R_ONE (by decide), hs3_lt120 R_MCW (by decide), hs2_lt120 R_MCW (by decide),
      hs1_lt120 R_MCW (by decide), h1, hnf8]
  have hmem_all : ∀ a, s4.mem a =
      if a = f + 17 then st.reg R_MCW
      else if a = f + 16 then st.reg R_HALF
      else if a = f + 15 then st.reg rCC
      else if a = f + 14 then st.reg rCBS
      else if a = f + 13 then st.reg rCB
      else if a = f + 12 then st.reg rCAS
      else if a = f + 11 then st.reg rCA
      else if a = f + 10 then st.reg R_HALF
      else if a = f + 9 then 0
      else if a = f then nextStage
      else st.mem a := by
    intro a
    rw [hmem4, hmem3, hmem2, hmem1]
    simp [Function.update_apply]
  obtain ⟨_, hf1m, hf2m, hf3m, hf4m, hf5m, hf6m, hf7m, hf8m⟩ := hfr
  change st.mem (f + 1) = k at hf1m; change st.mem (f + 2) = aB at hf2m
  change st.mem (f + 3) = aS at hf3m; change st.mem (f + 4) = bB at hf4m
  change st.mem (f + 5) = bS at hf5m; change st.mem (f + 6) = cB at hf6m
  change st.mem (f + 7) = cS at hf7m; change st.mem (f + 8) = wB at hf8m
  refine ⟨s4, hall, hall.stateBounded hM_pos hb, hs4_dep,
    fun r hr => Eval.reg_unchanged_lt hall (pushChildFrame_writesRegLt nextStage rCA rCAS rCB rCBS rCC) hr,
    ?_, ?_, ?_⟩
  · dsimp only [FrameAt]
    change s4.mem f = nextStage ∧ s4.mem (f + 1) = k ∧ s4.mem (f + 2) = aB ∧ s4.mem (f + 3) = aS ∧
      s4.mem (f + 4) = bB ∧ s4.mem (f + 5) = bS ∧ s4.mem (f + 6) = cB ∧ s4.mem (f + 7) = cS ∧ s4.mem (f + 8) = wB
    refine ⟨by simp [hmem_all], by simp [hmem_all, hf1m], by simp [hmem_all, hf2m],
      by simp [hmem_all, hf3m], by simp [hmem_all, hf4m], by simp [hmem_all, hf5m],
      by simp [hmem_all, hf6m], by simp [hmem_all, hf7m], by simp [hmem_all, hf8m]⟩
  · dsimp only [FrameAt]
    rw [hnf_eq]
    refine ⟨by simp [hmem_all], by simp [hmem_all], by simp [hmem_all], by simp [hmem_all],
      by simp [hmem_all], by simp [hmem_all], by simp [hmem_all], by simp [hmem_all], by simp [hmem_all]⟩
  · intro a hnef hnenf
    rw [hmem_all]
    have hne : a ≠ f + 17 ∧ a ≠ f + 16 ∧ a ≠ f + 15 ∧ a ≠ f + 14 ∧ a ≠ f + 13 ∧
        a ≠ f + 12 ∧ a ≠ f + 11 ∧ a ≠ f + 10 ∧ a ≠ f + 9 ∧ a ≠ f :=
      ne_frame_slots hnef hnenf
    simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
      hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2,
      ↓reduceIte]

lemma inMat_slot_bounds {wB hq half k a : ℕ} (hhq : hq = half * half)
    (h : inMat (wB + k * hq) half half a) :
    wB + k * hq ≤ a ∧ a < wB + (k + 1) * hq := by
  have ⟨h1, h2⟩ := inMat_bounds (le_refl half) h
  rw [← hhq] at h2
  exact ⟨h1, by nlinarith only [h2]⟩

lemma inMat_slot_disj {wB hq half k1 k2 a : ℕ} (hhq : hq = half * half) (hne : k1 ≠ k2)
    (h1 : inMat (wB + k1 * hq) half half a) (h2 : inMat (wB + k2 * hq) half half a) : False := by
  have ⟨a1, b1⟩ := inMat_slot_bounds hhq h1
  have ⟨a2, b2⟩ := inMat_slot_bounds hhq h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (k1 + 1) * hq ≤ k2 * hq := Nat.mul_le_mul_right hq hlt
    omega
  · have : (k2 + 1) * hq ≤ k1 * hq := Nat.mul_le_mul_right hq hgt
    omega

lemma inMat_slot_in_ws {wB hq half k a : ℕ} (hhq : hq = half * half) (hk : k < 12)
    (h : inMat (wB + k * hq) half half a) : wB ≤ a ∧ a < wB + 12 * hq := by
  have ⟨a1, b1⟩ := inMat_slot_bounds hhq h
  have : (k + 1) * hq ≤ 12 * hq := Nat.mul_le_mul_right hq hk
  omega

def StrassenRegs (stackBase d half aB aS bB bS cB cS wB : ℕ) (s : State) : Prop :=
  let hq := half * half
  s.reg R_DEPTH = d + 1 ∧ s.reg R_FADDR = stackBase + d * 9 ∧
  s.reg R_NFADDR = stackBase + (d + 1) * 9 ∧
  s.reg R_AB = aB ∧ s.reg R_AS = aS ∧
  s.reg R_BB = bB ∧ s.reg R_BS = bS ∧
  s.reg R_CB = cB ∧ s.reg R_CS = cS ∧ s.reg R_WB = wB ∧
  s.reg R_HALF = half ∧ s.reg R_HQ = hq ∧
  s.reg R_A01 = aB + half ∧ s.reg R_A10 = aB + half * aS ∧ s.reg R_A11 = aB + half * aS + half ∧
  s.reg R_B01 = bB + half ∧ s.reg R_B10 = bB + half * bS ∧ s.reg R_B11 = bB + half * bS + half ∧
  s.reg R_C01 = cB + half ∧ s.reg R_C10 = cB + half * cS ∧ s.reg R_C11 = cB + half * cS + half ∧
  s.reg R_MT1 = wB ∧ s.reg R_MT2 = wB + hq ∧
  s.reg R_MM1 = wB + 2 * hq ∧ s.reg R_MM2 = wB + 3 * hq ∧
  s.reg R_MM3 = wB + 4 * hq ∧ s.reg R_MM4 = wB + 5 * hq ∧
  s.reg R_MM5 = wB + 6 * hq ∧ s.reg R_MM6 = wB + 7 * hq ∧
  s.reg R_MM7 = wB + 8 * hq ∧ s.reg R_MCW = wB + 9 * hq

lemma StrassenRegs.of_reg_eq {stackBase d half aB aS bB bS cB cS wB : ℕ} {s s' : State}
    (h : StrassenRegs stackBase d half aB aS bB bS cB cS wB s)
    (hlt : ∀ r < 112, s'.reg r = s.reg r) (hnf : s'.reg R_NFADDR = s.reg R_NFADDR) :
    StrassenRegs stackBase d half aB aS bB bS cB cS wB s' := by
  refine ⟨(hlt _ (by decide)).trans h.1, (hlt _ (by decide)).trans h.2.1,
    hnf.trans h.2.2.1, (hlt _ (by decide)).trans h.2.2.2.1,
    (hlt _ (by decide)).trans h.2.2.2.2.1, (hlt _ (by decide)).trans h.2.2.2.2.2.1,
    (hlt _ (by decide)).trans h.2.2.2.2.2.2.1, (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.1,
    (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.1, (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.1,
    (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.1, (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.1,
    (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.1, (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (hlt _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

lemma eval_strassenDispatch {M stage : ℕ} (hstage : stage < 8) (hM : 8 < M)
    {st : State} (hb : StateBounded M st)
    (h1 : st.reg R_ONE = 1) (h2 : st.reg R_TWO = 2) (h4 : st.reg R_FOUR = 4)
    (hst : st.reg R_STAGE = stage)
    {P : State → ℕ → Prop}
    (hrun : ∀ s : State, StateBounded M s → s.mem = st.mem →
      (∀ r ≠ R_SCONST, s.reg r = st.reg r) →
      ∃ st' t2, Eval M (strassenStageStmt stage) s st' t2 ∧ P st' t2) :
    ∃ st' t t2, Eval M strassenDispatch st st' t ∧ t ≤ 25 + t2 ∧ P st' t2 := by
  have hM_pos : 0 < M := by omega
  match stage with
  | 0 =>
      obtain ⟨st', t2, hev, hp⟩ := hrun st hb rfl (fun _ _ => rfl)
      exact ⟨st', 1 + t2, t2, Eval.ifLT_true (by rw [hst, h1]; omega) hev, by omega, hp⟩
  | 1 =>
      obtain ⟨st', t2, hev, hp⟩ := hrun st hb rfl (fun _ _ => rfl)
      exact ⟨st', 1 + (1 + t2) + 1, t2,
        Eval.ifLT_false (by rw [hst, h1]; omega) (Eval.ifLT_true (by rw [hst, h2]; omega) hev),
        by omega, hp⟩
  | 2 =>
      have hc3 := Eval.const (M := M) R_SCONST 3 st
      set s3 : State := { st with reg := Function.update st.reg R_SCONST (3 % M) }
      have hs3_ne : ∀ r ≠ R_SCONST, s3.reg r = st.reg r := fun r hr => by simp [s3, Function.update_of_ne hr]
      obtain ⟨st', t2, hev, hp⟩ := hrun s3 (hc3.stateBounded hM_pos hb) rfl hs3_ne
      exact ⟨st', _, t2,
        Eval.ifLT_false (by rw [hst, h1]; omega)
          (Eval.ifLT_false (by rw [hst, h2]; omega)
            (Eval.seq hc3 (Eval.ifLT_true (by simp [s3, hs3_ne R_STAGE (by decide), hst, Nat.mod_eq_of_lt (by omega : 3 < M)]) hev))),
        by omega, hp⟩
  | 3 =>
      have hc3 := Eval.const (M := M) R_SCONST 3 st
      set s3 : State := { st with reg := Function.update st.reg R_SCONST (3 % M) }
      have hs3_ne : ∀ r ≠ R_SCONST, s3.reg r = st.reg r := fun r hr => by simp [s3, Function.update_of_ne hr]
      obtain ⟨st', t2, hev, hp⟩ := hrun s3 (hc3.stateBounded hM_pos hb) rfl hs3_ne
      exact ⟨st', _, t2,
        Eval.ifLT_false (by rw [hst, h1]; omega)
          (Eval.ifLT_false (by rw [hst, h2]; omega)
            (Eval.seq hc3
              (Eval.ifLT_false (by simp [s3, hs3_ne R_STAGE (by decide), hst, Nat.mod_eq_of_lt (by omega : 3 < M)])
                (Eval.ifLT_true (by rw [hs3_ne R_STAGE (by decide), hs3_ne R_FOUR (by decide), hst, h4]; omega) hev)))),
        by omega, hp⟩
  | 4 =>
      have hc3 := Eval.const (M := M) R_SCONST 3 st
      set s3 : State := { st with reg := Function.update st.reg R_SCONST (3 % M) }
      have hs3_ne : ∀ r ≠ R_SCONST, s3.reg r = st.reg r := fun r hr => by simp [s3, Function.update_of_ne hr]
      have hc5 := Eval.const (M := M) R_SCONST 5 s3
      set s5 : State := { s3 with reg := Function.update s3.reg R_SCONST (5 % M) }
      have hs5_ne : ∀ r ≠ R_SCONST, s5.reg r = st.reg r := fun r hr => by simp [s5, Function.update_of_ne hr, hs3_ne r hr]
      obtain ⟨st', t2, hev, hp⟩ := hrun s5 (hc5.stateBounded hM_pos (hc3.stateBounded hM_pos hb)) rfl hs5_ne
      exact ⟨st', _, t2,
        Eval.ifLT_false (by rw [hst, h1]; omega)
          (Eval.ifLT_false (by rw [hst, h2]; omega)
            (Eval.seq hc3
              (Eval.ifLT_false (by rw [hs3_ne R_STAGE (by decide), hst]; simp [s3, Nat.mod_eq_of_lt (by omega : 3 < M)])
                (Eval.ifLT_false (by rw [hs3_ne R_STAGE (by decide), hs3_ne R_FOUR (by decide), hst, h4]; omega)
                  (Eval.seq hc5 (Eval.ifLT_true (by rw [hs5_ne R_STAGE (by decide), hst]; simp [s5, Nat.mod_eq_of_lt (by omega : 5 < M)]) hev)))))),
        by omega, hp⟩
  | 5 =>
      have hc3 := Eval.const (M := M) R_SCONST 3 st
      set s3 : State := { st with reg := Function.update st.reg R_SCONST (3 % M) }
      have hs3_ne : ∀ r ≠ R_SCONST, s3.reg r = st.reg r := fun r hr => by simp [s3, Function.update_of_ne hr]
      have hc5 := Eval.const (M := M) R_SCONST 5 s3
      set s5 : State := { s3 with reg := Function.update s3.reg R_SCONST (5 % M) }
      have hs5_ne : ∀ r ≠ R_SCONST, s5.reg r = st.reg r := fun r hr => by simp [s5, Function.update_of_ne hr, hs3_ne r hr]
      have hc6 := Eval.const (M := M) R_SCONST 6 s5
      set s6 : State := { s5 with reg := Function.update s5.reg R_SCONST (6 % M) }
      have hs6_ne : ∀ r ≠ R_SCONST, s6.reg r = st.reg r := fun r hr => by simp [s6, Function.update_of_ne hr, hs5_ne r hr]
      obtain ⟨st', t2, hev, hp⟩ := hrun s6 (hc6.stateBounded hM_pos (hc5.stateBounded hM_pos (hc3.stateBounded hM_pos hb))) rfl hs6_ne
      exact ⟨st', _, t2,
        Eval.ifLT_false (by rw [hst, h1]; omega)
          (Eval.ifLT_false (by rw [hst, h2]; omega)
            (Eval.seq hc3
              (Eval.ifLT_false (by rw [hs3_ne R_STAGE (by decide), hst]; simp [s3, Nat.mod_eq_of_lt (by omega : 3 < M)])
                (Eval.ifLT_false (by rw [hs3_ne R_STAGE (by decide), hs3_ne R_FOUR (by decide), hst, h4]; omega)
                  (Eval.seq hc5
                    (Eval.ifLT_false (by rw [hs5_ne R_STAGE (by decide), hst]; simp [s5, Nat.mod_eq_of_lt (by omega : 5 < M)])
                      (Eval.seq hc6 (Eval.ifLT_true (by rw [hs6_ne R_STAGE (by decide), hst]; simp [s6, Nat.mod_eq_of_lt (by omega : 6 < M)]) hev)))))))),
        by omega, hp⟩
  | 6 =>
      have hc3 := Eval.const (M := M) R_SCONST 3 st
      set s3 : State := { st with reg := Function.update st.reg R_SCONST (3 % M) }
      have hs3_ne : ∀ r ≠ R_SCONST, s3.reg r = st.reg r := fun r hr => by simp [s3, Function.update_of_ne hr]
      have hc5 := Eval.const (M := M) R_SCONST 5 s3
      set s5 : State := { s3 with reg := Function.update s3.reg R_SCONST (5 % M) }
      have hs5_ne : ∀ r ≠ R_SCONST, s5.reg r = st.reg r := fun r hr => by simp [s5, Function.update_of_ne hr, hs3_ne r hr]
      have hc6 := Eval.const (M := M) R_SCONST 6 s5
      set s6 : State := { s5 with reg := Function.update s5.reg R_SCONST (6 % M) }
      have hs6_ne : ∀ r ≠ R_SCONST, s6.reg r = st.reg r := fun r hr => by simp [s6, Function.update_of_ne hr, hs5_ne r hr]
      have hc7 := Eval.const (M := M) R_SCONST 7 s6
      set s7 : State := { s6 with reg := Function.update s6.reg R_SCONST (7 % M) }
      have hs7_ne : ∀ r ≠ R_SCONST, s7.reg r = st.reg r := fun r hr => by simp [s7, Function.update_of_ne hr, hs6_ne r hr]
      obtain ⟨st', t2, hev, hp⟩ := hrun s7 (hc7.stateBounded hM_pos (hc6.stateBounded hM_pos (hc5.stateBounded hM_pos (hc3.stateBounded hM_pos hb)))) rfl hs7_ne
      exact ⟨st', _, t2,
        Eval.ifLT_false (by rw [hst, h1]; omega)
          (Eval.ifLT_false (by rw [hst, h2]; omega)
            (Eval.seq hc3
              (Eval.ifLT_false (by rw [hs3_ne R_STAGE (by decide), hst]; simp [s3, Nat.mod_eq_of_lt (by omega : 3 < M)])
                (Eval.ifLT_false (by rw [hs3_ne R_STAGE (by decide), hs3_ne R_FOUR (by decide), hst, h4]; omega)
                  (Eval.seq hc5
                    (Eval.ifLT_false (by rw [hs5_ne R_STAGE (by decide), hst]; simp [s5, Nat.mod_eq_of_lt (by omega : 5 < M)])
                      (Eval.seq hc6
                        (Eval.ifLT_false (by rw [hs6_ne R_STAGE (by decide), hst]; simp [s6, Nat.mod_eq_of_lt (by omega : 6 < M)])
                          (Eval.seq hc7 (Eval.ifLT_true (by rw [hs7_ne R_STAGE (by decide), hst]; simp [s7, Nat.mod_eq_of_lt (by omega : 7 < M)]) hev)))))))))),
        by omega, hp⟩
  | 7 =>
      have hc3 := Eval.const (M := M) R_SCONST 3 st
      set s3 : State := { st with reg := Function.update st.reg R_SCONST (3 % M) }
      have hs3_ne : ∀ r ≠ R_SCONST, s3.reg r = st.reg r := fun r hr => by simp [s3, Function.update_of_ne hr]
      have hc5 := Eval.const (M := M) R_SCONST 5 s3
      set s5 : State := { s3 with reg := Function.update s3.reg R_SCONST (5 % M) }
      have hs5_ne : ∀ r ≠ R_SCONST, s5.reg r = st.reg r := fun r hr => by simp [s5, Function.update_of_ne hr, hs3_ne r hr]
      have hc6 := Eval.const (M := M) R_SCONST 6 s5
      set s6 : State := { s5 with reg := Function.update s5.reg R_SCONST (6 % M) }
      have hs6_ne : ∀ r ≠ R_SCONST, s6.reg r = st.reg r := fun r hr => by simp [s6, Function.update_of_ne hr, hs5_ne r hr]
      have hc7 := Eval.const (M := M) R_SCONST 7 s6
      set s7 : State := { s6 with reg := Function.update s6.reg R_SCONST (7 % M) }
      have hs7_ne : ∀ r ≠ R_SCONST, s7.reg r = st.reg r := fun r hr => by simp [s7, Function.update_of_ne hr, hs6_ne r hr]
      obtain ⟨st', t2, hev, hp⟩ := hrun s7 (hc7.stateBounded hM_pos (hc6.stateBounded hM_pos (hc5.stateBounded hM_pos (hc3.stateBounded hM_pos hb)))) rfl hs7_ne
      exact ⟨st', _, t2,
        Eval.ifLT_false (by rw [hst, h1]; omega)
          (Eval.ifLT_false (by rw [hst, h2]; omega)
            (Eval.seq hc3
              (Eval.ifLT_false (by rw [hs3_ne R_STAGE (by decide), hst]; simp [s3, Nat.mod_eq_of_lt (by omega : 3 < M)])
                (Eval.ifLT_false (by rw [hs3_ne R_STAGE (by decide), hs3_ne R_FOUR (by decide), hst, h4]; omega)
                  (Eval.seq hc5
                    (Eval.ifLT_false (by rw [hs5_ne R_STAGE (by decide), hst]; simp [s5, Nat.mod_eq_of_lt (by omega : 5 < M)])
                      (Eval.seq hc6
                        (Eval.ifLT_false (by rw [hs6_ne R_STAGE (by decide), hst]; simp [s6, Nat.mod_eq_of_lt (by omega : 6 < M)])
                          (Eval.seq hc7 (Eval.ifLT_false (by rw [hs7_ne R_STAGE (by decide), hst]; simp [s7, Nat.mod_eq_of_lt (by omega : 7 < M)]) hev)))))))))),
        by omega, hp⟩
  | _ + 8 => omega

lemma eval_strassenRecStep {M stackBase d stage half aB aS bB bS cB cS wB : ℕ}
    (hstage : stage < 8) (hhalf_pos : 0 < half)
    (ha_lt : ∀ a, inMat aB aS (2 * half) a → a < stackBase)
    (hb_lt : ∀ a, inMat bB bS (2 * half) a → a < stackBase)
    (hc_lt : ∀ a, inMat cB cS (2 * half) a → a < stackBase)
    (hw_le : wB + 12 * (half * half) ≤ stackBase)
    (hM : stackBase + (d + 1) * 9 + 10 < M)
    {st : State} (hb : StateBounded M st) (hc : ConstsOk M st)
    (hsb : st.reg R_SBASE = stackBase) (hdep : st.reg R_DEPTH = d + 1)
    (hfr : FrameAt st.mem stackBase d stage (2 * half) aB aS bB bS cB cS wB)
    {Q : State → ℕ → Prop}
    (hrun : ∀ s : State, StateBounded M s → s.mem = st.mem →
      ConstsOk M s → (∀ r < 80, s.reg r = st.reg r) →
      StrassenRegs stackBase d half aB aS bB bS cB cS wB s →
      ∃ st' t2, Eval M (strassenStageStmt stage) s st' t2 ∧ Q st' t2) :
    ∃ st' t t2, WhileSteps M R_ZERO R_DEPTH strassenBody st st' t ∧ t ≤ 75 + t2 ∧ Q st' t2 := by
  have hM_pos : 0 < M := by omega
  obtain ⟨s1, he1, hs1_m, hs1_lt81, hs1_fa, hs1_st, hs1_k, hs1_ab, hs1_as, hs1_bb, hs1_bs,
      hs1_cb, hs1_cs, hs1_wb, hs1_nf⟩ :=
    eval_loadFrame (M := M) (by omega) hc hsb hdep hfr
  have hs1_b : StateBounded M s1 := he1.stateBounded hM_pos hb
  have hs1_c : ConstsOk M s1 := hc.of_reg_eq (fun r hr => hs1_lt81 r (by omega))
  obtain ⟨s2, he2, hs2_m, hs2_lt91, hs2_r112, hs2_half, hs2_hq, hs2_a01, hs2_a10, hs2_a11,
      hs2_b01, hs2_b10, hs2_b11, hs2_c01, hs2_c10, hs2_c11, hs2_mt1, hs2_mt2,
      hs2_mm1, hs2_mm2, hs2_mm3, hs2_mm4, hs2_mm5, hs2_mm6, hs2_mm7, hs2_mcw⟩ :=
    eval_setupQuads (M := M) hhalf_pos
      (fun a ha => lt_trans (ha_lt a ha) (by omega))
      (fun a ha => lt_trans (hb_lt a ha) (by omega))
      (fun a ha => lt_trans (hc_lt a ha) (by omega))
      (by omega) hs1_c.1 hs1_c.2.2.1 hs1_k hs1_ab hs1_as hs1_bb hs1_bs hs1_cb hs1_cs hs1_wb
  have hs2_b : StateBounded M s2 := he2.stateBounded hM_pos hs1_b
  have hs2_c : ConstsOk M s2 := hs1_c.of_reg_eq (fun r hr => hs2_lt91 r (by omega))
  have hs2_sr : StrassenRegs stackBase d half aB aS bB bS cB cS wB s2 :=
    ⟨(hs2_lt91 R_DEPTH (by decide)).trans ((hs1_lt81 R_DEPTH (by decide)).trans hdep),
     (hs2_lt91 R_FADDR (by decide)).trans hs1_fa,
     (hs2_r112 R_NFADDR (by decide) (by decide)).trans hs1_nf,
     (hs2_lt91 R_AB (by decide)).trans hs1_ab, (hs2_lt91 R_AS (by decide)).trans hs1_as,
     (hs2_lt91 R_BB (by decide)).trans hs1_bb, (hs2_lt91 R_BS (by decide)).trans hs1_bs,
     (hs2_lt91 R_CB (by decide)).trans hs1_cb, (hs2_lt91 R_CS (by decide)).trans hs1_cs,
     (hs2_lt91 R_WB (by decide)).trans hs1_wb,
     hs2_half, hs2_hq, hs2_a01, hs2_a10, hs2_a11, hs2_b01, hs2_b10, hs2_b11,
     hs2_c01, hs2_c10, hs2_c11, hs2_mt1, hs2_mt2,
     hs2_mm1, hs2_mm2, hs2_mm3, hs2_mm4, hs2_mm5, hs2_mm6, hs2_mm7, hs2_mcw⟩
  obtain ⟨st', td, t2, hed, htd, hq⟩ :=
    eval_strassenDispatch (M := M) hstage (by omega) hs2_b hs2_c.2.1 hs2_c.2.2.1 hs2_c.2.2.2.1
      ((hs2_lt91 R_STAGE (by decide)).trans hs1_st) (fun s sb sm sne =>
        hrun s sb (sm.trans (hs2_m.trans hs1_m))
          (hs2_c.of_reg_eq (fun r hr => sne r (by dsimp only [R_SCONST]; omega)))
          (fun r hr => ((sne r (by dsimp only [R_SCONST]; omega)).trans (hs2_lt91 r (by omega))).trans (hs1_lt81 r (by omega)))
          (hs2_sr.of_reg_eq (fun r hr => sne r (by dsimp only [R_SCONST]; omega)) (sne R_NFADDR (by decide))))
  have hbody : Eval M strassenBody st st' (21 + (1 + (24 + td) + 1)) :=
    Eval.seq he1 (Eval.ifLT_false (by rw [hs1_k, hs1_c.2.2.1]; omega) (Eval.seq he2 hed))
  exact ⟨st', (21 + (1 + (24 + td) + 1)) + 2, t2,
    WhileSteps.single (by rw [hc.1, hdep]; omega) hbody, by omega, hq⟩

lemma eval_twoOp_push {M stackBase d stage half aB aS bB bS cB cS wB : ℕ}
    (op1 op2 : WordOp) (hop1 : op1 = .add ∨ op1 = .sub) (hop2 : op2 = .add ∨ op2 = .sub)
    (nextStage rA1 rA2 rB1 rB2 rM : ℕ)
    (hnext : nextStage < 8)
    (hrA1 : rA1 < 112) (hrA2 : rA2 < 112) (hrB1 : rB1 < 112) (hrB2 : rB2 < 112) (hrM : rM < 112)
    {a1 a2 b1 b2 mBase : ℕ}
    (ha1_sub : ∀ a, inMat a1 aS half a → inMat aB aS (2 * half) a)
    (ha2_sub : ∀ a, inMat a2 aS half a → inMat aB aS (2 * half) a)
    (hb1_sub : ∀ a, inMat b1 bS half a → inMat bB bS (2 * half) a)
    (hb2_sub : ∀ a, inMat b2 bS half a → inMat bB bS (2 * half) a)
    (ha_lt : ∀ a, inMat aB aS (2 * half) a → a < stackBase)
    (hb_lt : ∀ a, inMat bB bS (2 * half) a → a < stackBase)
    (ha_ws : ∀ a, inMat aB aS (2 * half) a → ¬ (wB ≤ a ∧ a < wB + 12 * (half * half)))
    (hb_ws : ∀ a, inMat bB bS (2 * half) a → ¬ (wB ≤ a ∧ a < wB + 12 * (half * half)))
    (hw_le : wB + 12 * (half * half) ≤ stackBase)
    (hM : stackBase + (d + 2) * 9 + 10 < M)
    {s : State} (hb : StateBounded M s) (hc : ConstsOk M s)
    (hsr : StrassenRegs stackBase d half aB aS bB bS cB cS wB s)
    (hfr : FrameAt s.mem stackBase d stage (2 * half) aB aS bB bS cB cS wB)
    (hra1 : s.reg rA1 = a1) (hra2 : s.reg rA2 = a2)
    (hrb1 : s.reg rB1 = b1) (hrb2 : s.reg rB2 = b2) (hrm : s.reg rM = mBase) :
    ∃ st' t, Eval M (stmts [
        matBinOp op1 R_MT1 R_HALF rA1 R_AS rA2 R_AS R_HALF,
        matBinOp op2 R_MT2 R_HALF rB1 R_BS rB2 R_BS R_HALF,
        pushChildFrame nextStage R_MT1 R_HALF R_MT2 R_HALF rM]) s st' t ∧
      t ≤ 50 * (half * half) + 30 ∧
      StateBounded M st' ∧ st'.reg R_DEPTH = d + 2 ∧
      (∀ r < 80, st'.reg r = s.reg r) ∧
      FrameAt st'.mem stackBase d nextStage (2 * half) aB aS bB bS cB cS wB ∧
      FrameAt st'.mem stackBase (d + 1) 0 half wB half (wB + half * half) half mBase half (wB + 9 * (half * half)) ∧
      (∀ i < half, ∀ j < half,
        matView M st'.mem wB half i j = zmodBinOp op1 (matView M s.mem a1 aS i j) (matView M s.mem a2 aS i j)) ∧
      (∀ i < half, ∀ j < half,
        matView M st'.mem (wB + half * half) half i j = zmodBinOp op2 (matView M s.mem b1 bS i j) (matView M s.mem b2 bS i j)) ∧
      (∀ a, a ≠ stackBase + d * 9 →
        ¬ (wB ≤ a ∧ a < wB + 2 * (half * half)) →
        ¬ (stackBase + (d + 1) * 9 ≤ a ∧ a < stackBase + (d + 2) * 9) →
        st'.mem a = s.mem a) := by
  set hq := half * half
  have hhalf_ltM : half < M := by
    have : half ≤ hq := Nat.le_mul_self half
    omega
  have hT1_lt : ∀ a, inMat wB half half a → a < M := fun a ha => by
    have := inMat_slot_in_ws (wB := wB) (hq := hq) (k := 0) rfl (by omega) (by simpa using ha)
    omega
  have hT2_lt : ∀ a, inMat (wB + hq) half half a → a < M := fun a ha => by
    have := inMat_slot_in_ws (wB := wB) (hq := hq) (k := 1) rfl (by omega) (by simpa using ha)
    omega
  -- Op 1: T1 := a1 op1 a2
  obtain ⟨s1, t1, he1, ht1, hs1_b, hs1_lt112, hs1_r120, hs1_out, hs1_v⟩ :=
    eval_matBinOp op1 hop1 R_MT1 R_HALF rA1 R_AS rA2 R_AS R_HALF
      (by decide) (by decide) hrA1 (by decide) hrA2 (by decide) (by decide)
      (le_refl half) hhalf_ltM
      (fun a ha => lt_trans (ha_lt a (ha1_sub a ha)) (by omega))
      (fun a ha => lt_trans (ha_lt a (ha2_sub a ha)) (by omega))
      hT1_lt
      (fun a ha hT => ha_ws a (ha1_sub a ha) (inMat_slot_in_ws (k := 0) rfl (by omega) (by simpa using hT)))
      (fun a ha hT => ha_ws a (ha2_sub a ha) (inMat_slot_in_ws (k := 0) rfl (by omega) (by simpa using hT)))
      hb hc.2.1 hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsr.2.2.2.2.2.2.2.2.2.2.1
      hra1 hsr.2.2.2.2.1 hra2 hsr.2.2.2.2.1 hsr.2.2.2.2.2.2.2.2.2.2.1
  have hs1_sr := hsr.of_reg_eq hs1_lt112 (hs1_r120 R_NFADDR (by decide) (by decide))
  have hs1_c := hc.of_reg_eq (fun r hr => hs1_lt112 r (by omega))
  -- Op 2: T2 := b1 op2 b2
  obtain ⟨s2, t2, he2, ht2, hs2_b, hs2_lt112, hs2_r120, hs2_out, hs2_v⟩ :=
    eval_matBinOp op2 hop2 R_MT2 R_HALF rB1 R_BS rB2 R_BS R_HALF
      (by decide) (by decide) hrB1 (by decide) hrB2 (by decide) (by decide)
      (le_refl half) hhalf_ltM
      (fun a ha => lt_trans (hb_lt a (hb1_sub a ha)) (by omega))
      (fun a ha => lt_trans (hb_lt a (hb2_sub a ha)) (by omega))
      hT2_lt
      (fun a ha hT => hb_ws a (hb1_sub a ha) (inMat_slot_in_ws (k := 1) rfl (by omega) (by simpa using hT)))
      (fun a ha hT => hb_ws a (hb2_sub a ha) (inMat_slot_in_ws (k := 1) rfl (by omega) (by simpa using hT)))
      hs1_b hs1_c.2.1 hs1_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs1_sr.2.2.2.2.2.2.2.2.2.2.1
      ((hs1_lt112 rB1 hrB1).trans hrb1) hs1_sr.2.2.2.2.2.2.1 ((hs1_lt112 rB2 hrB2).trans hrb2)
      hs1_sr.2.2.2.2.2.2.1 hs1_sr.2.2.2.2.2.2.2.2.2.2.1
  have hs2_sr := hs1_sr.of_reg_eq hs2_lt112 (hs2_r120 R_NFADDR (by decide) (by decide))
  have hs2_c := hs1_c.of_reg_eq (fun r hr => hs2_lt112 r (by omega))
  have hs2_fr : FrameAt s2.mem stackBase d stage (2 * half) aB aS bB bS cB cS wB :=
    hfr.congr (fun a ha1 ha2 => by
      rw [hs2_out a (fun hT => by have := inMat_slot_in_ws (k := 1) rfl (by omega) (by simpa using hT); omega),
          hs1_out a (fun hT => by have := inMat_slot_in_ws (k := 0) rfl (by omega) (by simpa using hT); omega)])
  -- Push child frame
  obtain ⟨s3, he3, hs3_b, hs3_dep, hs3_lt80, hs3_frp, hs3_frc, hs3_out⟩ :=
    eval_pushChildFrame nextStage R_MT1 R_HALF R_MT2 R_HALF rM (by omega)
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
      hs2_b hs2_c.1 hs2_c.2.1 hs2_sr.1 hs2_sr.2.1 hs2_sr.2.2.1 hs2_fr
  rw [hs2_sr.2.2.2.2.2.2.2.2.2.2.1, hs2_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hs2_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hs2_lt112 rM hrM).trans ((hs1_lt112 rM hrM).trans hrm),
      hs2_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hs3_frc
  refine ⟨s3, t1 + (t2 + 20), Eval.seq he1 (Eval.seq he2 he3), by omega, hs3_b, hs3_dep,
    fun r hr => ((hs3_lt80 r hr).trans (hs2_lt112 r (by omega))).trans (hs1_lt112 r (by omega)),
    hs3_frp, hs3_frc, ?_, ?_, ?_⟩
  · intro i hi j hj
    have hT1_in : inMat wB half half (wB + i * half + j) := ⟨i, hi, j, hj, rfl⟩
    have hT1_ws := inMat_slot_in_ws (k := 0) rfl (by omega) (by simpa using hT1_in)
    have hne_s3 : s3.mem (wB + i * half + j) = s2.mem (wB + i * half + j) :=
      hs3_out _ (by omega) (by omega)
    have hne_s2 : s2.mem (wB + i * half + j) = s1.mem (wB + i * half + j) :=
      hs2_out _ (fun hT2 => inMat_slot_disj (k1 := 0) (k2 := 1) rfl (by omega) (by simpa using hT1_in) (by simpa using hT2))
    simp only [matView, hne_s3, hne_s2]
    exact hs1_v i hi j hj
  · intro i hi j hj
    have hT2_in : inMat (wB + hq) half half (wB + hq + i * half + j) := ⟨i, hi, j, hj, rfl⟩
    have hT2_ws := inMat_slot_in_ws (k := 1) rfl (by omega) (by simpa using hT2_in)
    have hne_s3 : s3.mem (wB + hq + i * half + j) = s2.mem (wB + hq + i * half + j) :=
      hs3_out _ (by omega) (by omega)
    have hb1_eq : matView M s1.mem b1 bS i j = matView M s.mem b1 bS i j :=
      matView_congr_inMat (fun a ha => hs1_out a (fun hT1 => hb_ws a (hb1_sub a ha) (inMat_slot_in_ws (k := 0) rfl (by omega) (by simpa using hT1)))) i hi j hj
    have hb2_eq : matView M s1.mem b2 bS i j = matView M s.mem b2 bS i j :=
      matView_congr_inMat (fun a ha => hs1_out a (fun hT1 => hb_ws a (hb2_sub a ha) (inMat_slot_in_ws (k := 0) rfl (by omega) (by simpa using hT1)))) i hi j hj
    rw [← hb1_eq, ← hb2_eq]
    have h2v := hs2_v i hi j hj
    simpa only [matView, hne_s3] using h2v
  · intro a hnef hnews hnenf
    rw [hs3_out a hnef hnenf,
        hs2_out a (fun hT2 => hnews (by have := inMat_slot_bounds (k := 1) rfl (by simpa using hT2); omega)),
        hs1_out a (fun hT1 => hnews (by have := inMat_slot_bounds (k := 0) rfl (by simpa using hT1); omega))]

lemma eval_oneOpL_push {M stackBase d stage half aB aS bB bS cB cS wB : ℕ}
    (op1 : WordOp) (hop1 : op1 = .add ∨ op1 = .sub)
    (nextStage rA1 rA2 rB rM : ℕ)
    (hnext : nextStage < 8)
    (hrA1 : rA1 < 112) (hrA2 : rA2 < 112) (hrB : rB < 112) (hrM : rM < 112)
    {a1 a2 b1 mBase : ℕ}
    (ha1_sub : ∀ a, inMat a1 aS half a → inMat aB aS (2 * half) a)
    (ha2_sub : ∀ a, inMat a2 aS half a → inMat aB aS (2 * half) a)
    (ha_lt : ∀ a, inMat aB aS (2 * half) a → a < stackBase)
    (ha_ws : ∀ a, inMat aB aS (2 * half) a → ¬ (wB ≤ a ∧ a < wB + 12 * (half * half)))
    (hw_le : wB + 12 * (half * half) ≤ stackBase)
    (hM : stackBase + (d + 2) * 9 + 10 < M)
    {s : State} (hb : StateBounded M s) (hc : ConstsOk M s)
    (hsr : StrassenRegs stackBase d half aB aS bB bS cB cS wB s)
    (hfr : FrameAt s.mem stackBase d stage (2 * half) aB aS bB bS cB cS wB)
    (hra1 : s.reg rA1 = a1) (hra2 : s.reg rA2 = a2) (hrb : s.reg rB = b1) (hrm : s.reg rM = mBase) :
    ∃ st' t, Eval M (stmts [
        matBinOp op1 R_MT1 R_HALF rA1 R_AS rA2 R_AS R_HALF,
        pushChildFrame nextStage R_MT1 R_HALF rB R_BS rM]) s st' t ∧
      t ≤ 25 * (half * half) + 25 ∧
      StateBounded M st' ∧ st'.reg R_DEPTH = d + 2 ∧
      (∀ r < 80, st'.reg r = s.reg r) ∧
      FrameAt st'.mem stackBase d nextStage (2 * half) aB aS bB bS cB cS wB ∧
      FrameAt st'.mem stackBase (d + 1) 0 half wB half b1 bS mBase half (wB + 9 * (half * half)) ∧
      (∀ i < half, ∀ j < half,
        matView M st'.mem wB half i j = zmodBinOp op1 (matView M s.mem a1 aS i j) (matView M s.mem a2 aS i j)) ∧
      (∀ a, a ≠ stackBase + d * 9 →
        ¬ (wB ≤ a ∧ a < wB + half * half) →
        ¬ (stackBase + (d + 1) * 9 ≤ a ∧ a < stackBase + (d + 2) * 9) →
        st'.mem a = s.mem a) := by
  set hq := half * half
  have hhalf_ltM : half < M := by have : half ≤ hq := Nat.le_mul_self half; omega
  have hT1_lt : ∀ a, inMat wB half half a → a < M := fun a ha => by
    have := inMat_slot_in_ws (wB := wB) (hq := hq) (k := 0) rfl (by omega) (by simpa using ha); omega
  obtain ⟨s1, t1, he1, ht1, hs1_b, hs1_lt112, hs1_r120, hs1_out, hs1_v⟩ :=
    eval_matBinOp op1 hop1 R_MT1 R_HALF rA1 R_AS rA2 R_AS R_HALF
      (by decide) (by decide) hrA1 (by decide) hrA2 (by decide) (by decide)
      (le_refl half) hhalf_ltM
      (fun a ha => lt_trans (ha_lt a (ha1_sub a ha)) (by omega))
      (fun a ha => lt_trans (ha_lt a (ha2_sub a ha)) (by omega))
      hT1_lt
      (fun a ha hT => ha_ws a (ha1_sub a ha) (inMat_slot_in_ws (k := 0) rfl (by omega) (by simpa using hT)))
      (fun a ha hT => ha_ws a (ha2_sub a ha) (inMat_slot_in_ws (k := 0) rfl (by omega) (by simpa using hT)))
      hb hc.2.1 hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsr.2.2.2.2.2.2.2.2.2.2.1
      hra1 hsr.2.2.2.2.1 hra2 hsr.2.2.2.2.1 hsr.2.2.2.2.2.2.2.2.2.2.1
  have hs1_sr := hsr.of_reg_eq hs1_lt112 (hs1_r120 R_NFADDR (by decide) (by decide))
  have hs1_c := hc.of_reg_eq (fun r hr => hs1_lt112 r (by omega))
  have hs1_fr : FrameAt s1.mem stackBase d stage (2 * half) aB aS bB bS cB cS wB :=
    hfr.congr (fun a ha1 ha2 => hs1_out a (fun hT => by have := inMat_slot_in_ws (k := 0) rfl (by omega) (by simpa using hT); omega))
  obtain ⟨s2, he2, hs2_b, hs2_dep, hs2_lt80, hs2_frp, hs2_frc, hs2_out⟩ :=
    eval_pushChildFrame nextStage R_MT1 R_HALF rB R_BS rM (by omega)
      (by decide) (by decide) (by omega) (by decide) (by omega) (by omega)
      hs1_b hs1_c.1 hs1_c.2.1 hs1_sr.1 hs1_sr.2.1 hs1_sr.2.2.1 hs1_fr
  rw [hs1_sr.2.2.2.2.2.2.2.2.2.2.1, hs1_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hs1_lt112 rB hrB).trans hrb, hs1_sr.2.2.2.2.2.2.1, (hs1_lt112 rM hrM).trans hrm,
      hs1_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hs2_frc
  refine ⟨s2, t1 + 20, Eval.seq he1 he2, by omega, hs2_b, hs2_dep,
    fun r hr => (hs2_lt80 r hr).trans (hs1_lt112 r (by omega)),
    hs2_frp, hs2_frc, ?_, ?_⟩
  · intro i hi j hj
    have hT1_in : inMat wB half half (wB + i * half + j) := ⟨i, hi, j, hj, rfl⟩
    have hT1_ws := inMat_slot_in_ws (k := 0) rfl (by omega) (by simpa only [Nat.zero_mul, Nat.add_zero] using hT1_in)
    have hne_s2 : s2.mem (wB + i * half + j) = s1.mem (wB + i * half + j) := hs2_out _ (by omega) (by omega)
    simpa only [matView, hne_s2] using hs1_v i hi j hj
  · intro a hnef hnews hnenf
    rw [hs2_out a hnef hnenf,
        hs1_out a (fun hT1 => hnews (by have := inMat_slot_bounds (k := 0) rfl (by simpa using hT1); omega))]

lemma eval_oneOpR_push {M stackBase d stage half aB aS bB bS cB cS wB : ℕ}
    (op2 : WordOp) (hop2 : op2 = .add ∨ op2 = .sub)
    (nextStage rA rB1 rB2 rM : ℕ)
    (hnext : nextStage < 8)
    (hrA : rA < 112) (hrB1 : rB1 < 112) (hrB2 : rB2 < 112) (hrM : rM < 112)
    {a1 b1 b2 mBase : ℕ}
    (hb1_sub : ∀ a, inMat b1 bS half a → inMat bB bS (2 * half) a)
    (hb2_sub : ∀ a, inMat b2 bS half a → inMat bB bS (2 * half) a)
    (hb_lt : ∀ a, inMat bB bS (2 * half) a → a < stackBase)
    (hb_ws : ∀ a, inMat bB bS (2 * half) a → ¬ (wB ≤ a ∧ a < wB + 12 * (half * half)))
    (hw_le : wB + 12 * (half * half) ≤ stackBase)
    (hM : stackBase + (d + 2) * 9 + 10 < M)
    {s : State} (hb : StateBounded M s) (hc : ConstsOk M s)
    (hsr : StrassenRegs stackBase d half aB aS bB bS cB cS wB s)
    (hfr : FrameAt s.mem stackBase d stage (2 * half) aB aS bB bS cB cS wB)
    (hra : s.reg rA = a1) (hrb1 : s.reg rB1 = b1) (hrb2 : s.reg rB2 = b2) (hrm : s.reg rM = mBase) :
    ∃ st' t, Eval M (stmts [
        matBinOp op2 R_MT2 R_HALF rB1 R_BS rB2 R_BS R_HALF,
        pushChildFrame nextStage rA R_AS R_MT2 R_HALF rM]) s st' t ∧
      t ≤ 25 * (half * half) + 25 ∧
      StateBounded M st' ∧ st'.reg R_DEPTH = d + 2 ∧
      (∀ r < 80, st'.reg r = s.reg r) ∧
      FrameAt st'.mem stackBase d nextStage (2 * half) aB aS bB bS cB cS wB ∧
      FrameAt st'.mem stackBase (d + 1) 0 half a1 aS (wB + half * half) half mBase half (wB + 9 * (half * half)) ∧
      (∀ i < half, ∀ j < half,
        matView M st'.mem (wB + half * half) half i j = zmodBinOp op2 (matView M s.mem b1 bS i j) (matView M s.mem b2 bS i j)) ∧
      (∀ a, a ≠ stackBase + d * 9 →
        ¬ (wB + half * half ≤ a ∧ a < wB + 2 * (half * half)) →
        ¬ (stackBase + (d + 1) * 9 ≤ a ∧ a < stackBase + (d + 2) * 9) →
        st'.mem a = s.mem a) := by
  set hq := half * half
  have hhalf_ltM : half < M := by have : half ≤ hq := Nat.le_mul_self half; omega
  have hT2_lt : ∀ a, inMat (wB + hq) half half a → a < M := fun a ha => by
    have := inMat_slot_in_ws (wB := wB) (hq := hq) (k := 1) rfl (by omega) (by simpa using ha); omega
  obtain ⟨s1, t1, he1, ht1, hs1_b, hs1_lt112, hs1_r120, hs1_out, hs1_v⟩ :=
    eval_matBinOp op2 hop2 R_MT2 R_HALF rB1 R_BS rB2 R_BS R_HALF
      (by decide) (by decide) hrB1 (by decide) hrB2 (by decide) (by decide)
      (le_refl half) hhalf_ltM
      (fun a ha => lt_trans (hb_lt a (hb1_sub a ha)) (by omega))
      (fun a ha => lt_trans (hb_lt a (hb2_sub a ha)) (by omega))
      hT2_lt
      (fun a ha hT => hb_ws a (hb1_sub a ha) (inMat_slot_in_ws (k := 1) rfl (by omega) (by simpa using hT)))
      (fun a ha hT => hb_ws a (hb2_sub a ha) (inMat_slot_in_ws (k := 1) rfl (by omega) (by simpa using hT)))
      hb hc.2.1 hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsr.2.2.2.2.2.2.2.2.2.2.1
      hrb1 hsr.2.2.2.2.2.2.1 hrb2 hsr.2.2.2.2.2.2.1 hsr.2.2.2.2.2.2.2.2.2.2.1
  have hs1_sr := hsr.of_reg_eq hs1_lt112 (hs1_r120 R_NFADDR (by decide) (by decide))
  have hs1_c := hc.of_reg_eq (fun r hr => hs1_lt112 r (by omega))
  have hs1_fr : FrameAt s1.mem stackBase d stage (2 * half) aB aS bB bS cB cS wB :=
    hfr.congr (fun a ha1 ha2 => hs1_out a (fun hT => by have := inMat_slot_in_ws (k := 1) rfl (by omega) (by simpa using hT); omega))
  obtain ⟨s2, he2, hs2_b, hs2_dep, hs2_lt80, hs2_frp, hs2_frc, hs2_out⟩ :=
    eval_pushChildFrame nextStage rA R_AS R_MT2 R_HALF rM (by omega)
      (by omega) (by decide) (by decide) (by decide) (by omega) (by omega)
      hs1_b hs1_c.1 hs1_c.2.1 hs1_sr.1 hs1_sr.2.1 hs1_sr.2.2.1 hs1_fr
  rw [hs1_sr.2.2.2.2.2.2.2.2.2.2.1, (hs1_lt112 rA hrA).trans hra, hs1_sr.2.2.2.2.1,
      hs1_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hs1_lt112 rM hrM).trans hrm,
      hs1_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hs2_frc
  refine ⟨s2, t1 + 20, Eval.seq he1 he2, by omega, hs2_b, hs2_dep,
    fun r hr => (hs2_lt80 r hr).trans (hs1_lt112 r (by omega)),
    hs2_frp, hs2_frc, ?_, ?_⟩
  · intro i hi j hj
    have hT2_in : inMat (wB + hq) half half (wB + hq + i * half + j) := ⟨i, hi, j, hj, rfl⟩
    have hT2_ws := inMat_slot_in_ws (k := 1) rfl (by omega) (by simpa only [Nat.one_mul] using hT2_in)
    have hne_s2 : s2.mem (wB + hq + i * half + j) = s1.mem (wB + hq + i * half + j) := hs2_out _ (by omega) (by omega)
    simpa only [matView, hne_s2] using hs1_v i hi j hj
  · intro a hnef hnews hnenf
    rw [hs2_out a hnef hnenf,
        hs1_out a (fun hT2 => hnews (by have := inMat_slot_bounds (k := 1) rfl (by simpa using hT2); omega))]

lemma eval_strassenStage7 {M stackBase d half aB aS bB bS cB cS wB : ℕ}
    (h2c : 2 * half ≤ cS)
    (hc_lt : ∀ a, inMat cB cS (2 * half) a → a < stackBase)
    (hc_ws : ∀ a, inMat cB cS (2 * half) a → ¬ (wB ≤ a ∧ a < wB + 12 * (half * half)))
    (hw_le : wB + 12 * (half * half) ≤ stackBase)
    (hM : stackBase + (d + 1) * 9 + 10 < M)
    {s : State} (hb : StateBounded M s) (hc : ConstsOk M s)
    (hsr : StrassenRegs stackBase d half aB aS bB bS cB cS wB s)
    (M1 M2 M3 M4 M5 M6 M7 : ℕ → ℕ → ZMod M)
    (hM1 : ∀ i < half, ∀ j < half, matView M s.mem (wB + 2 * (half * half)) half i j = M1 i j)
    (hM2 : ∀ i < half, ∀ j < half, matView M s.mem (wB + 3 * (half * half)) half i j = M2 i j)
    (hM3 : ∀ i < half, ∀ j < half, matView M s.mem (wB + 4 * (half * half)) half i j = M3 i j)
    (hM4 : ∀ i < half, ∀ j < half, matView M s.mem (wB + 5 * (half * half)) half i j = M4 i j)
    (hM5 : ∀ i < half, ∀ j < half, matView M s.mem (wB + 6 * (half * half)) half i j = M5 i j)
    (hM6 : ∀ i < half, ∀ j < half, matView M s.mem (wB + 7 * (half * half)) half i j = M6 i j)
    (hM7 : ∀ i < half, ∀ j < half, matView M s.mem (wB + 8 * (half * half)) half i j = M7 i j) :
    ∃ st' t, Eval M strassenStage7 s st' t ∧
      t ≤ 200 * (half * half) + 45 ∧
      StateBounded M st' ∧ st'.reg R_DEPTH = d ∧
      (∀ r < 80, st'.reg r = s.reg r) ∧
      (∀ a, ¬ inMat cB cS (2 * half) a → ¬ (wB ≤ a ∧ a < wB + 2 * (half * half)) → st'.mem a = s.mem a) ∧
      (∀ i < half, ∀ j < half,
        matView M st'.mem cB cS i j = (M1 i j + M4 i j) + (M7 i j - M5 i j) ∧
        matView M st'.mem cB cS i (half + j) = M3 i j + M5 i j ∧
        matView M st'.mem cB cS (half + i) j = M2 i j + M4 i j ∧
        matView M st'.mem cB cS (half + i) (half + j) = (M1 i j - M2 i j) + (M3 i j + M6 i j)) := by
  set hq := half * half
  have hM_pos : 0 < M := by omega
  have hhalf_ltM : half < M := by have : half ≤ hq := Nat.le_mul_self half; omega
  have hslot_lt : ∀ k < 12, ∀ a, inMat (wB + k * hq) half half a → a < M := fun k hk a ha => by
    have := inMat_slot_in_ws (k := k) rfl hk ha; omega
  have hC00_sub : ∀ a, inMat cB cS half a → inMat cB cS (2 * half) a := fun a ha =>
    inMat_quad_sub (r := 0) (c := 0) (by omega) (by omega) (by simpa using ha)
  have hC01_sub : ∀ a, inMat (cB + half) cS half a → inMat cB cS (2 * half) a := fun a ha =>
    inMat_quad_sub (r := 0) (c := 1) (by omega) (by omega) (by simpa using ha)
  have hC10_sub : ∀ a, inMat (cB + half * cS) cS half a → inMat cB cS (2 * half) a := fun a ha =>
    inMat_quad_sub (r := 1) (c := 0) (by omega) (by omega) (by simpa using ha)
  have hC11_sub : ∀ a, inMat (cB + half * cS + half) cS half a → inMat cB cS (2 * half) a := fun a ha =>
    inMat_quad_sub (r := 1) (c := 1) (by omega) (by omega) (by simpa using ha)
  -- Step 1: T1 := M1 + M4
  obtain ⟨s1, t1, he1, ht1, hs1_b, hs1_lt, hs1_r, hs1_out, hs1_v⟩ :=
    eval_matBinOp .add (Or.inl rfl) R_MT1 R_HALF R_MM1 R_HALF R_MM4 R_HALF R_HALF
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (le_refl half) hhalf_ltM
      (hslot_lt 2 (by omega)) (hslot_lt 5 (by omega)) (fun a ha => hslot_lt 0 (by omega) a (by simpa using ha))
      (fun a h1 h2 => inMat_slot_disj (k1 := 2) (k2 := 0) rfl (by omega) h1 (by simpa using h2))
      (fun a h1 h2 => inMat_slot_disj (k1 := 5) (k2 := 0) rfl (by omega) h1 (by simpa using h2))
      hb hc.2.1 hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsr.2.2.2.2.2.2.2.2.2.2.1
      hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsr.2.2.2.2.2.2.2.2.2.2.1
      hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsr.2.2.2.2.2.2.2.2.2.2.1
      hsr.2.2.2.2.2.2.2.2.2.2.1
  have hs1_sr := hsr.of_reg_eq hs1_lt (hs1_r R_NFADDR (by decide) (by decide))
  have hs1_c := hc.of_reg_eq (fun r hr => hs1_lt r (by omega))
  have hs1_Mk : ∀ k, 2 ≤ k → k < 9 → ∀ a, inMat (wB + k * hq) half half a → s1.mem a = s.mem a :=
    fun k hk1 _ a ha => hs1_out a (fun h0 => inMat_slot_disj (k1 := k) (k2 := 0) rfl (by omega) ha (by simpa using h0))
  -- Step 2: T2 := M7 - M5
  obtain ⟨s2, t2, he2, ht2, hs2_b, hs2_lt, hs2_r, hs2_out, hs2_v⟩ :=
    eval_matBinOp .sub (Or.inr rfl) R_MT2 R_HALF R_MM7 R_HALF R_MM5 R_HALF R_HALF
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (le_refl half) hhalf_ltM
      (hslot_lt 8 (by omega)) (hslot_lt 6 (by omega)) (fun a ha => hslot_lt 1 (by omega) a (by simpa using ha))
      (fun a h1 h2 => inMat_slot_disj (k1 := 8) (k2 := 1) rfl (by omega) h1 (by simpa using h2))
      (fun a h1 h2 => inMat_slot_disj (k1 := 6) (k2 := 1) rfl (by omega) h1 (by simpa using h2))
      hs1_b hs1_c.2.1 hs1_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs1_sr.2.2.2.2.2.2.2.2.2.2.1
      hs1_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs1_sr.2.2.2.2.2.2.2.2.2.2.1
      hs1_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs1_sr.2.2.2.2.2.2.2.2.2.2.1
      hs1_sr.2.2.2.2.2.2.2.2.2.2.1
  have hs2_sr := hs1_sr.of_reg_eq hs2_lt (hs2_r R_NFADDR (by decide) (by decide))
  have hs2_c := hs1_c.of_reg_eq (fun r hr => hs2_lt r (by omega))
  have hs2_Mk : ∀ k, 2 ≤ k → k < 9 → ∀ a, inMat (wB + k * hq) half half a → s2.mem a = s.mem a :=
    fun k hk1 hk2 a ha => (hs2_out a (fun h1 => inMat_slot_disj (k1 := k) (k2 := 1) rfl (by omega) ha (by simpa using h1))).trans (hs1_Mk k hk1 hk2 a ha)
  -- Step 3: C00 := T1 + T2
  obtain ⟨s3, t3, he3, ht3, hs3_b, hs3_lt, hs3_r, hs3_out, hs3_v⟩ :=
    eval_matBinOp .add (Or.inl rfl) R_CB R_CS R_MT1 R_HALF R_MT2 R_HALF R_HALF
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) hhalf_ltM
      (fun a ha => hslot_lt 0 (by omega) a (by simpa using ha))
      (fun a ha => hslot_lt 1 (by omega) a (by simpa using ha))
      (fun a ha => lt_trans (hc_lt a (hC00_sub a ha)) (by omega))
      (fun a h1 h2 => hc_ws a (hC00_sub a h2) (inMat_slot_in_ws (k := 0) rfl (by omega) (by simpa using h1)))
      (fun a h1 h2 => hc_ws a (hC00_sub a h2) (inMat_slot_in_ws (k := 1) rfl (by omega) (by simpa using h1)))
      hs2_b hs2_c.2.1 hs2_sr.2.2.2.2.2.2.2.1 hs2_sr.2.2.2.2.2.2.2.2.1
      hs2_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs2_sr.2.2.2.2.2.2.2.2.2.2.1
      hs2_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs2_sr.2.2.2.2.2.2.2.2.2.2.1
      hs2_sr.2.2.2.2.2.2.2.2.2.2.1
  have hs3_sr := hs2_sr.of_reg_eq hs3_lt (hs3_r R_NFADDR (by decide) (by decide))
  have hs3_c := hs2_c.of_reg_eq (fun r hr => hs3_lt r (by omega))
  have hs3_Mk : ∀ k, 2 ≤ k → k < 9 → ∀ a, inMat (wB + k * hq) half half a → s3.mem a = s.mem a :=
    fun k hk1 hk2 a ha => (hs3_out a (fun hC => hc_ws a (hC00_sub a hC) (inMat_slot_in_ws (k := k) rfl (by omega) ha))).trans (hs2_Mk k hk1 hk2 a ha)
  -- Step 4: C01 := M3 + M5
  obtain ⟨s4, t4, he4, ht4, hs4_b, hs4_lt, hs4_r, hs4_out, hs4_v⟩ :=
    eval_matBinOp .add (Or.inl rfl) R_C01 R_CS R_MM3 R_HALF R_MM5 R_HALF R_HALF
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) hhalf_ltM
      (hslot_lt 4 (by omega)) (hslot_lt 6 (by omega))
      (fun a ha => lt_trans (hc_lt a (hC01_sub a ha)) (by omega))
      (fun a h1 h2 => hc_ws a (hC01_sub a h2) (inMat_slot_in_ws (k := 4) rfl (by omega) h1))
      (fun a h1 h2 => hc_ws a (hC01_sub a h2) (inMat_slot_in_ws (k := 6) rfl (by omega) h1))
      hs3_b hs3_c.2.1 hs3_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs3_sr.2.2.2.2.2.2.2.2.1
      hs3_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs3_sr.2.2.2.2.2.2.2.2.2.2.1
      hs3_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs3_sr.2.2.2.2.2.2.2.2.2.2.1
      hs3_sr.2.2.2.2.2.2.2.2.2.2.1
  have hs4_sr := hs3_sr.of_reg_eq hs4_lt (hs4_r R_NFADDR (by decide) (by decide))
  have hs4_c := hs3_c.of_reg_eq (fun r hr => hs4_lt r (by omega))
  have hs4_Mk : ∀ k, 2 ≤ k → k < 9 → ∀ a, inMat (wB + k * hq) half half a → s4.mem a = s.mem a :=
    fun k hk1 hk2 a ha => (hs4_out a (fun hC => hc_ws a (hC01_sub a hC) (inMat_slot_in_ws (k := k) rfl (by omega) ha))).trans (hs3_Mk k hk1 hk2 a ha)
  -- Step 5: C10 := M2 + M4
  obtain ⟨s5, t5, he5, ht5, hs5_b, hs5_lt, hs5_r, hs5_out, hs5_v⟩ :=
    eval_matBinOp .add (Or.inl rfl) R_C10 R_CS R_MM2 R_HALF R_MM4 R_HALF R_HALF
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) hhalf_ltM
      (hslot_lt 3 (by omega)) (hslot_lt 5 (by omega))
      (fun a ha => lt_trans (hc_lt a (hC10_sub a ha)) (by omega))
      (fun a h1 h2 => hc_ws a (hC10_sub a h2) (inMat_slot_in_ws (k := 3) rfl (by omega) h1))
      (fun a h1 h2 => hc_ws a (hC10_sub a h2) (inMat_slot_in_ws (k := 5) rfl (by omega) h1))
      hs4_b hs4_c.2.1 hs4_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs4_sr.2.2.2.2.2.2.2.2.1
      hs4_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs4_sr.2.2.2.2.2.2.2.2.2.2.1
      hs4_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs4_sr.2.2.2.2.2.2.2.2.2.2.1
      hs4_sr.2.2.2.2.2.2.2.2.2.2.1
  have hs5_sr := hs4_sr.of_reg_eq hs5_lt (hs5_r R_NFADDR (by decide) (by decide))
  have hs5_c := hs4_c.of_reg_eq (fun r hr => hs5_lt r (by omega))
  have hs5_Mk : ∀ k, 2 ≤ k → k < 9 → ∀ a, inMat (wB + k * hq) half half a → s5.mem a = s.mem a :=
    fun k hk1 hk2 a ha => (hs5_out a (fun hC => hc_ws a (hC10_sub a hC) (inMat_slot_in_ws (k := k) rfl (by omega) ha))).trans (hs4_Mk k hk1 hk2 a ha)
  -- Step 6: T1 := M1 - M2
  obtain ⟨s6, t6, he6, ht6, hs6_b, hs6_lt, hs6_r, hs6_out, hs6_v⟩ :=
    eval_matBinOp .sub (Or.inr rfl) R_MT1 R_HALF R_MM1 R_HALF R_MM2 R_HALF R_HALF
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (le_refl half) hhalf_ltM
      (hslot_lt 2 (by omega)) (hslot_lt 3 (by omega)) (fun a ha => hslot_lt 0 (by omega) a (by simpa using ha))
      (fun a h1 h2 => inMat_slot_disj (k1 := 2) (k2 := 0) rfl (by omega) h1 (by simpa using h2))
      (fun a h1 h2 => inMat_slot_disj (k1 := 3) (k2 := 0) rfl (by omega) h1 (by simpa using h2))
      hs5_b hs5_c.2.1 hs5_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs5_sr.2.2.2.2.2.2.2.2.2.2.1
      hs5_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs5_sr.2.2.2.2.2.2.2.2.2.2.1
      hs5_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs5_sr.2.2.2.2.2.2.2.2.2.2.1
      hs5_sr.2.2.2.2.2.2.2.2.2.2.1
  have hs6_sr := hs5_sr.of_reg_eq hs6_lt (hs6_r R_NFADDR (by decide) (by decide))
  have hs6_c := hs5_c.of_reg_eq (fun r hr => hs6_lt r (by omega))
  have hs6_Mk : ∀ k, 2 ≤ k → k < 9 → ∀ a, inMat (wB + k * hq) half half a → s6.mem a = s.mem a :=
    fun k hk1 hk2 a ha => (hs6_out a (fun h0 => inMat_slot_disj (k1 := k) (k2 := 0) rfl (by omega) ha (by simpa using h0))).trans (hs5_Mk k hk1 hk2 a ha)
  -- Step 7: T2 := M3 + M6
  obtain ⟨s7, t7, he7, ht7, hs7_b, hs7_lt, hs7_r, hs7_out, hs7_v⟩ :=
    eval_matBinOp .add (Or.inl rfl) R_MT2 R_HALF R_MM3 R_HALF R_MM6 R_HALF R_HALF
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (le_refl half) hhalf_ltM
      (hslot_lt 4 (by omega)) (hslot_lt 7 (by omega)) (fun a ha => hslot_lt 1 (by omega) a (by simpa using ha))
      (fun a h1 h2 => inMat_slot_disj (k1 := 4) (k2 := 1) rfl (by omega) h1 (by simpa using h2))
      (fun a h1 h2 => inMat_slot_disj (k1 := 7) (k2 := 1) rfl (by omega) h1 (by simpa using h2))
      hs6_b hs6_c.2.1 hs6_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs6_sr.2.2.2.2.2.2.2.2.2.2.1
      hs6_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs6_sr.2.2.2.2.2.2.2.2.2.2.1
      hs6_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs6_sr.2.2.2.2.2.2.2.2.2.2.1
      hs6_sr.2.2.2.2.2.2.2.2.2.2.1
  have hs7_sr := hs6_sr.of_reg_eq hs7_lt (hs7_r R_NFADDR (by decide) (by decide))
  have hs7_c := hs6_c.of_reg_eq (fun r hr => hs7_lt r (by omega))
  -- Step 8: C11 := T1 + T2
  obtain ⟨s8, t8, he8, ht8, hs8_b, hs8_lt, hs8_r, hs8_out, hs8_v⟩ :=
    eval_matBinOp .add (Or.inl rfl) R_C11 R_CS R_MT1 R_HALF R_MT2 R_HALF R_HALF
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) hhalf_ltM
      (fun a ha => hslot_lt 0 (by omega) a (by simpa using ha))
      (fun a ha => hslot_lt 1 (by omega) a (by simpa using ha))
      (fun a ha => lt_trans (hc_lt a (hC11_sub a ha)) (by omega))
      (fun a h1 h2 => hc_ws a (hC11_sub a h2) (inMat_slot_in_ws (k := 0) rfl (by omega) (by simpa using h1)))
      (fun a h1 h2 => hc_ws a (hC11_sub a h2) (inMat_slot_in_ws (k := 1) rfl (by omega) (by simpa using h1)))
      hs7_b hs7_c.2.1 hs7_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs7_sr.2.2.2.2.2.2.2.2.1
      hs7_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs7_sr.2.2.2.2.2.2.2.2.2.2.1
      hs7_sr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs7_sr.2.2.2.2.2.2.2.2.2.2.1
      hs7_sr.2.2.2.2.2.2.2.2.2.2.1
  have hs8_sr := hs7_sr.of_reg_eq hs8_lt (hs8_r R_NFADDR (by decide) (by decide))
  have hs8_c := hs7_c.of_reg_eq (fun r hr => hs8_lt r (by omega))
  -- Step 9: R_DEPTH := R_DEPTH - R_ONE
  have he9 := Eval.binop (M := M) .sub R_DEPTH R_DEPTH R_ONE s8
  set s9 : State := { s8 with reg := Function.update s8.reg R_DEPTH (wordOp M .sub (s8.reg R_DEPTH) (s8.reg R_ONE)) }
  have hall : Eval M strassenStage7 s s9 (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + 1)))))))) :=
    Eval.seq he1 (Eval.seq he2 (Eval.seq he3 (Eval.seq he4 (Eval.seq he5 (Eval.seq he6 (Eval.seq he7 (Eval.seq he8 he9)))))))
  have hs9_dep : s9.reg R_DEPTH = d := by
    simp [s9, hs8_sr.1, hs8_c.2.1, wordOp_sub_eq (by omega : 1 ≤ d + 1) (by omega : d + 1 < M)]
  have hs9_lt80 : ∀ r < 80, s9.reg r = s.reg r := fun r hr => by
    simp only [s9, Function.update_of_ne (show r ≠ R_DEPTH by dsimp only [R_DEPTH]; omega)]
    exact (((((((hs8_lt r (by omega)).trans (hs7_lt r (by omega))).trans (hs6_lt r (by omega))).trans
      (hs5_lt r (by omega))).trans (hs4_lt r (by omega))).trans (hs3_lt r (by omega))).trans
      (hs2_lt r (by omega))).trans (hs1_lt r (by omega))
  refine ⟨s9, _, hall, by omega, he9.stateBounded hM_pos hs8_b, hs9_dep, hs9_lt80, ?_, ?_⟩
  · intro a hnc hnws
    change s8.mem a = s.mem a
    rw [hs8_out a (fun h => hnc (hC11_sub a h)),
        hs7_out a (fun h => hnws (by have := inMat_slot_bounds (k := 1) rfl (by simpa using h); omega)),
        hs6_out a (fun h => hnws (by have := inMat_slot_bounds (k := 0) rfl (by simpa using h); omega)),
        hs5_out a (fun h => hnc (hC10_sub a h)),
        hs4_out a (fun h => hnc (hC01_sub a h)),
        hs3_out a (fun h => hnc (hC00_sub a h)),
        hs2_out a (fun h => hnws (by have := inMat_slot_bounds (k := 1) rfl (by simpa using h); omega)),
        hs1_out a (fun h => hnws (by have := inMat_slot_bounds (k := 0) rfl (by simpa using h); omega))]
  · intro i hi j hj
    have hC00_mem : s8.mem (cB + i * cS + j) = s3.mem (cB + i * cS + j) := by
      have hin00 : inMat cB cS half (cB + i * cS + j) := ⟨i, hi, j, hj, rfl⟩
      have hinC := hC00_sub _ hin00
      rw [hs8_out _ (fun h => inMat_quad_ne h2c (r1 := 0) (c1 := 0) (r2 := 1) (c2 := 1) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (by simpa using hin00) (by simpa using h)),
          hs7_out _ (fun h => hc_ws _ hinC (inMat_slot_in_ws (k := 1) rfl (by omega) (by simpa using h))),
          hs6_out _ (fun h => hc_ws _ hinC (inMat_slot_in_ws (k := 0) rfl (by omega) (by simpa using h))),
          hs5_out _ (fun h => inMat_quad_ne h2c (r1 := 0) (c1 := 0) (r2 := 1) (c2 := 0) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (by simpa using hin00) (by simpa using h)),
          hs4_out _ (fun h => inMat_quad_ne h2c (r1 := 0) (c1 := 0) (r2 := 0) (c2 := 1) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) (by simpa using hin00) (by simpa using h))]
    have hC01_mem : s8.mem (cB + i * cS + (half + j)) = s4.mem ((cB + half) + i * cS + j) := by
      have heq_a : cB + i * cS + (half + j) = (cB + half) + i * cS + j := by ring
      rw [heq_a]
      have hin01 : inMat (cB + half) cS half ((cB + half) + i * cS + j) := ⟨i, hi, j, hj, rfl⟩
      have hinC := hC01_sub _ hin01
      rw [hs8_out _ (fun h => inMat_quad_ne h2c (r1 := 0) (c1 := 1) (r2 := 1) (c2 := 1) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (by simpa using hin01) (by simpa using h)),
          hs7_out _ (fun h => hc_ws _ hinC (inMat_slot_in_ws (k := 1) rfl (by omega) (by simpa using h))),
          hs6_out _ (fun h => hc_ws _ hinC (inMat_slot_in_ws (k := 0) rfl (by omega) (by simpa using h))),
          hs5_out _ (fun h => inMat_quad_ne h2c (r1 := 0) (c1 := 1) (r2 := 1) (c2 := 0) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (by simpa using hin01) (by simpa using h))]
    have hC10_mem : s8.mem (cB + (half + i) * cS + j) = s5.mem ((cB + half * cS) + i * cS + j) := by
      have heq_a : cB + (half + i) * cS + j = (cB + half * cS) + i * cS + j := by ring
      rw [heq_a]
      have hin10 : inMat (cB + half * cS) cS half ((cB + half * cS) + i * cS + j) := ⟨i, hi, j, hj, rfl⟩
      have hinC := hC10_sub _ hin10
      rw [hs8_out _ (fun h => inMat_quad_ne h2c (r1 := 1) (c1 := 0) (r2 := 1) (c2 := 1) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) (by simpa using hin10) (by simpa using h)),
          hs7_out _ (fun h => hc_ws _ hinC (inMat_slot_in_ws (k := 1) rfl (by omega) (by simpa using h))),
          hs6_out _ (fun h => hc_ws _ hinC (inMat_slot_in_ws (k := 0) rfl (by omega) (by simpa using h)))]
    have hC11_addr : cB + (half + i) * cS + (half + j) = (cB + half * cS + half) + i * cS + j := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · change matView M s8.mem cB cS i j = _
      have h3 := hs3_v i hi j hj
      have hT1_s2 : matView M s2.mem wB half i j = M1 i j + M4 i j := by
        have hkeep := matView_congr_inMat (M := M) (fun a ha => hs2_out a (fun h1 => inMat_slot_disj (k1 := 0) (k2 := 1) rfl (by omega) (by simpa using ha) (by simpa using h1))) i hi j hj
        rw [hkeep, hs1_v i hi j hj]; simp [zmodBinOp, hM1 i hi j hj, hM4 i hi j hj]
      have hT2_s2 : matView M s2.mem (wB + hq) half i j = M7 i j - M5 i j := by
        rw [hs2_v i hi j hj,
            matView_congr_inMat (hs1_Mk 8 (by omega) (by omega)) i hi j hj,
            matView_congr_inMat (hs1_Mk 6 (by omega) (by omega)) i hi j hj]
        simp [zmodBinOp, hM7 i hi j hj, hM5 i hi j hj]
      rw [hT1_s2, hT2_s2] at h3
      simpa only [matView, hC00_mem, zmodBinOp] using h3
    · change matView M s8.mem cB cS i (half + j) = _
      have h4 := hs4_v i hi j hj
      rw [matView_congr_inMat (hs3_Mk 4 (by omega) (by omega)) i hi j hj,
          matView_congr_inMat (hs3_Mk 6 (by omega) (by omega)) i hi j hj,
          hM3 i hi j hj, hM5 i hi j hj] at h4
      simpa only [matView, hC01_mem, zmodBinOp] using h4
    · change matView M s8.mem cB cS (half + i) j = _
      have h5 := hs5_v i hi j hj
      rw [matView_congr_inMat (hs4_Mk 3 (by omega) (by omega)) i hi j hj,
          matView_congr_inMat (hs4_Mk 5 (by omega) (by omega)) i hi j hj,
          hM2 i hi j hj, hM4 i hi j hj] at h5
      simpa only [matView, hC10_mem, zmodBinOp] using h5
    · change matView M s8.mem cB cS (half + i) (half + j) = _
      have h8 := hs8_v i hi j hj
      have hT1_s7 : matView M s7.mem wB half i j = M1 i j - M2 i j := by
        have hkeep := matView_congr_inMat (M := M) (fun a ha => hs7_out a (fun h1 => inMat_slot_disj (k1 := 0) (k2 := 1) rfl (by omega) (by simpa using ha) (by simpa using h1))) i hi j hj
        rw [hkeep, hs6_v i hi j hj,
            matView_congr_inMat (hs5_Mk 2 (by omega) (by omega)) i hi j hj,
            matView_congr_inMat (hs5_Mk 3 (by omega) (by omega)) i hi j hj]
        simp [zmodBinOp, hM1 i hi j hj, hM2 i hi j hj]
      have hT2_s7 : matView M s7.mem (wB + hq) half i j = M3 i j + M6 i j := by
        rw [hs7_v i hi j hj,
            matView_congr_inMat (hs6_Mk 4 (by omega) (by omega)) i hi j hj,
            matView_congr_inMat (hs6_Mk 7 (by omega) (by omega)) i hi j hj]
        simp [zmodBinOp, hM3 i hi j hj, hM6 i hi j hj]
      rw [hT1_s7, hT2_s7] at h8
      simpa only [matView, hC11_addr, zmodBinOp] using h8

lemma matMul_congr {M n : ℕ} {A1 A2 B1 B2 : ℕ → ℕ → ZMod M}
    (hA : ∀ i < n, ∀ j < n, A1 i j = A2 i j)
    (hB : ∀ i < n, ∀ j < n, B1 i j = B2 i j) :
    ∀ i < n, ∀ j < n, matMul n A1 B1 i j = matMul n A2 B2 i j := by
  intro i hi j hj
  unfold matMul
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [hA i hi k hk, hB k hk j hj]

set_option maxHeartbeats 600000 in
lemma eval_strassen_frame {M stackBase : ℕ} (s : ℕ) :
    ∀ (d aB aS bB bS cB cS wB : ℕ) (st : State),
    2 ^ s ≤ aS → 2 ^ s ≤ bS → 2 ^ s ≤ cS →
    (∀ a, inMat aB aS (2 ^ s) a → a < stackBase) →
    (∀ a, inMat bB bS (2 ^ s) a → a < stackBase) →
    (∀ a, inMat cB cS (2 ^ s) a → a < stackBase) →
    (∀ a, inMat aB aS (2 ^ s) a → ¬ inMat cB cS (2 ^ s) a) →
    (∀ a, inMat bB bS (2 ^ s) a → ¬ inMat cB cS (2 ^ s) a) →
    (∀ a, inMat aB aS (2 ^ s) a → ¬ (wB ≤ a ∧ a < wB + 3 * (2 ^ s * 2 ^ s))) →
    (∀ a, inMat bB bS (2 ^ s) a → ¬ (wB ≤ a ∧ a < wB + 3 * (2 ^ s * 2 ^ s))) →
    (∀ a, inMat cB cS (2 ^ s) a → ¬ (wB ≤ a ∧ a < wB + 3 * (2 ^ s * 2 ^ s))) →
    wB + 3 * (2 ^ s * 2 ^ s) ≤ stackBase →
    stackBase + (d + s + 1) * 9 + 10 < M →
    StateBounded M st →
    ConstsOk M st →
    st.reg R_SBASE = stackBase →
    st.reg R_DEPTH = d + 1 →
    FrameAt st.mem stackBase d 0 (2 ^ s) aB aS bB bS cB cS wB →
    ∃ st' t, WhileSteps M R_ZERO R_DEPTH strassenBody st st' t ∧
      t ≤ strassenBound s ∧
      StateBounded M st' ∧
      st'.reg R_DEPTH = d ∧
      (∀ r < 80, st'.reg r = st.reg r) ∧
      (∀ a, ¬ inMat cB cS (2 ^ s) a →
            ¬ (wB ≤ a ∧ a < wB + 3 * (2 ^ s * 2 ^ s)) →
            ¬ (stackBase + d * 9 ≤ a ∧ a < stackBase + (d + s + 1) * 9) →
            st'.mem a = st.mem a) ∧
      (∀ i < 2 ^ s, ∀ j < 2 ^ s,
        matView M st'.mem cB cS i j =
          matMul (2 ^ s) (matView M st.mem aB aS) (matView M st.mem bB bS) i j) := by
  induction s with
  | zero =>
      intro d aB aS bB bS cB cS wB st haS hbS hcS ha_lt hb_lt hc_lt _ _ _ _ _ hw_le hM hb hc hsb hdep hfr
      have hM_pos : 0 < M := by omega
      obtain ⟨s1, he1, hs1_m, hs1_lt81, _, _, hs1_k, hs1_ab, _, hs1_bb, _, hs1_cb, _, _, _⟩ :=
        eval_loadFrame (M := M) (by omega) hc hsb hdep hfr
      have hs1_c : ConstsOk M s1 := hc.of_reg_eq (fun r hr => hs1_lt81 r (by omega))
      have hs1_dep : s1.reg R_DEPTH = d + 1 := (hs1_lt81 R_DEPTH (by decide)).trans hdep
      have he2 := eval_sBlock (M := M) [
        .load R_MV1 R_AB, .load R_MV2 R_BB, .calc .mul R_MV1 R_MV1 R_MV2,
        .store R_CB R_MV1, .calc .sub R_DEPTH R_DEPTH R_ONE] (by decide) s1
      set s2 := runStraight M [
        .load R_MV1 R_AB, .load R_MV2 R_BB, .calc .mul R_MV1 R_MV1 R_MV2,
        .store R_CB R_MV1, .calc .sub R_DEPTH R_DEPTH R_ONE] s1
      have hbody : Eval M strassenBody st s2 (21 + (1 + 5)) :=
        Eval.seq he1 (Eval.ifLT_true (by rw [hs1_k, hs1_c.2.2.1]; decide) he2)
      have hs2_lt80 : ∀ r < 80, s2.reg r = st.reg r := fun r hr =>
        (Eval.reg_unchanged_lt he2 (by decide) hr).trans (hs1_lt81 r (by omega))
      have hs2_dep : s2.reg R_DEPTH = d := by
        simp [s2, runStraight, hs1_dep, hs1_c.2.1, wordOp_sub_eq (by omega : 1 ≤ d + 1) (by omega : d + 1 < M)]
      have hs2_mem : s2.mem = Function.update st.mem cB (wordOp M .mul (st.mem aB) (st.mem bB)) := by
        simp [s2, runStraight, hs1_ab, hs1_bb, hs1_cb, hs1_m]
      refine ⟨s2, 27 + 2, WhileSteps.single (by rw [hc.1, hdep]; omega) hbody,
        by simp [strassenBound], hbody.stateBounded hM_pos hb, hs2_dep, hs2_lt80, ?_, ?_⟩
      · intro a hnc _ _
        have hne : a ≠ cB := fun h => hnc ⟨0, by decide, 0, by decide, by simp [h]⟩
        rw [hs2_mem, Function.update_of_ne hne]
      · intro i hi j hj
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0 hj0
        simp [matView, matMul, hs2_mem, wordOp_mul_zmod]
  | succ s ih =>
      intro d aB aS bB bS cB cS wB st haS hbS hcS ha_lt hb_lt hc_lt ha_c hb_c ha_ws hb_ws hc_ws
        hw_le hM hb hc hsb hdep hfr
      set half := 2 ^ s
      set hq := half * half
      have h2s : 2 ^ (s + 1) = 2 * half := pow_succ' 2 s
      have hhalf_pos : 0 < half := Nat.one_le_two_pow
      have hhq_pos : 1 ≤ hq := Nat.mul_pos hhalf_pos hhalf_pos
      have h4s : hq = 4 ^ s := by
        change 2 ^ s * 2 ^ s = (2 * 2) ^ s
        rw [Nat.mul_pow]
      have h3k2 : 3 * (2 ^ (s + 1) * 2 ^ (s + 1)) = 12 * hq := by rw [h2s]; ring
      rw [h2s] at haS hbS hcS ha_lt hb_lt hc_lt ha_c hb_c hfr
      rw [h3k2, h2s] at ha_ws hb_ws hc_ws
      rw [h3k2] at hw_le
      set A := matView M st.mem aB aS
      set B := matView M st.mem bB bS
      set A00 := quadOf A half 0 0; set A01 := quadOf A half 0 1
      set A10 := quadOf A half 1 0; set A11 := quadOf A half 1 1
      set B00 := quadOf B half 0 0; set B01 := quadOf B half 0 1
      set B10 := quadOf B half 1 0; set B11 := quadOf B half 1 1
      set M1 := matMul half (fun r c => A00 r c + A11 r c) (fun r c => B00 r c + B11 r c)
      set M2 := matMul half (fun r c => A10 r c + A11 r c) B00
      set M3 := matMul half A00 (fun r c => B01 r c - B11 r c)
      set M4 := matMul half A11 (fun r c => B10 r c - B00 r c)
      set M5 := matMul half (fun r c => A00 r c + A01 r c) B11
      set M6 := matMul half (fun r c => A10 r c - A00 r c) (fun r c => B00 r c + B01 r c)
      set M7 := matMul half (fun r c => A01 r c - A11 r c) (fun r c => B10 r c + B11 r c)
      have hA_sub : ∀ r c, r < 2 → c < 2 → ∀ a, inMat (aB + r * half * aS + c * half) aS half a → inMat aB aS (2 * half) a :=
        fun r c hr hc' a ha => inMat_quad_sub hr hc' ha
      have hB_sub : ∀ r c, r < 2 → c < 2 → ∀ a, inMat (bB + r * half * bS + c * half) bS half a → inMat bB bS (2 * half) a :=
        fun r c hr hc' a ha => inMat_quad_sub hr hc' ha
      let SInv (stg : ℕ) (u : State) : Prop :=
        StateBounded M u ∧ ConstsOk M u ∧ u.reg R_SBASE = stackBase ∧ u.reg R_DEPTH = d + 1 ∧
        (∀ r < 80, u.reg r = st.reg r) ∧
        FrameAt u.mem stackBase d stg (2 * half) aB aS bB bS cB cS wB ∧
        (∀ a, ¬ (wB ≤ a ∧ a < wB + 12 * hq) →
              ¬ (stackBase + d * 9 ≤ a ∧ a < stackBase + (d + (s + 1) + 1) * 9) →
              u.mem a = st.mem a)
      have hSInv_A : ∀ stg u, SInv stg u → ∀ a, inMat aB aS (2 * half) a → u.mem a = st.mem a :=
        fun _ _ hI a ha => hI.2.2.2.2.2.2 a (ha_ws a ha) (by have := ha_lt a ha; omega)
      have hSInv_B : ∀ stg u, SInv stg u → ∀ a, inMat bB bS (2 * half) a → u.mem a = st.mem a :=
        fun _ _ hI a ha => hI.2.2.2.2.2.2 a (hb_ws a ha) (by have := hb_lt a ha; omega)
      -- Helper to run child `ih` after pushing frame for `M_{stg+1}` at slot `stg + 2`
      have hrun_child : ∀ (stg : ℕ) (hstg : stg < 7) (u : State) (cA cAS cB' cBS : ℕ)
          (hcAS : half ≤ cAS) (hcBS : half ≤ cBS)
          (hcA_lt : ∀ a, inMat cA cAS half a → a < stackBase)
          (hcB_lt : ∀ a, inMat cB' cBS half a → a < stackBase)
          (hcA_ws : ∀ a, inMat cA cAS half a → ¬ (wB + 2 * hq ≤ a ∧ a < wB + 12 * hq))
          (hcB_ws : ∀ a, inMat cB' cBS half a → ¬ (wB + 2 * hq ≤ a ∧ a < wB + 12 * hq))
          (hub : StateBounded M u) (huc : ConstsOk M u) (husb : u.reg R_SBASE = stackBase)
          (hudep : u.reg R_DEPTH = d + 2) (hult80 : ∀ r < 80, u.reg r = st.reg r)
          (hufrp : FrameAt u.mem stackBase d (stg + 1) (2 * half) aB aS bB bS cB cS wB)
          (hufrc : FrameAt u.mem stackBase (d + 1) 0 half cA cAS cB' cBS (wB + (stg + 2) * hq) half (wB + 9 * hq))
          (huout : ∀ a, ¬ (wB ≤ a ∧ a < wB + 12 * hq) →
                        ¬ (stackBase + d * 9 ≤ a ∧ a < stackBase + (d + (s + 1) + 1) * 9) →
                        u.mem a = st.mem a),
          ∃ v t, WhileSteps M R_ZERO R_DEPTH strassenBody u v t ∧
            t ≤ strassenBound s ∧
            SInv (stg + 1) v ∧
            (∀ k, 2 ≤ k → k < stg + 2 → ∀ a, inMat (wB + k * hq) half half a → v.mem a = u.mem a) ∧
            (∀ i < half, ∀ j < half,
              matView M v.mem (wB + (stg + 2) * hq) half i j =
                matMul half (matView M u.mem cA cAS) (matView M u.mem cB' cBS) i j) := by
        intro stg hstg u cA cAS cB' cBS hcAS hcBS hcA_lt hcB_lt hcA_ws hcB_ws
          hub huc husb hudep hult80 hufrp hufrc huout
        set mSlot := wB + (stg + 2) * hq
        have hmSlot_bounds : ∀ a, inMat mSlot half half a → wB + (stg + 2) * hq ≤ a ∧ a < wB + (stg + 3) * hq :=
          fun a ha => inMat_slot_bounds (k := stg + 2) rfl ha
        have hmSlot_2_12 : ∀ a, inMat mSlot half half a → wB + 2 * hq ≤ a ∧ a < wB + 9 * hq := by
          intro a ha
          have ⟨h1, h2⟩ := hmSlot_bounds a ha
          have hle1 : 2 * hq ≤ (stg + 2) * hq := Nat.mul_le_mul_right hq (by omega)
          have hle2 : (stg + 3) * hq ≤ 9 * hq := Nat.mul_le_mul_right hq (by omega)
          omega
        obtain ⟨v, t, hwv, htv, hvb, hvdep, hvlt80, hvout, hvmat⟩ :=
          ih (d + 1) cA cAS cB' cBS mSlot half (wB + 9 * hq) u
            hcAS hcBS (le_refl half) hcA_lt hcB_lt
            (fun a ha => by have := hmSlot_2_12 a ha; omega)
            (fun a ha hC => hcA_ws a ha (by have := hmSlot_2_12 a hC; omega))
            (fun a ha hC => hcB_ws a ha (by have := hmSlot_2_12 a hC; omega))
            (fun a ha hW => hcA_ws a ha (by omega))
            (fun a ha hW => hcB_ws a ha (by omega))
            (fun a hC hW => by have := hmSlot_2_12 a hC; omega)
            (by change wB + 9 * hq + 3 * hq ≤ stackBase; omega)
            (by omega) hub huc husb hudep hufrc
        have hvc : ConstsOk M v := huc.of_reg_eq (fun r hr => hvlt80 r (by omega))
        have hvsb : v.reg R_SBASE = stackBase := (hvlt80 R_SBASE (by decide)).trans husb
        have hv_frp : FrameAt v.mem stackBase d (stg + 1) (2 * half) aB aS bB bS cB cS wB :=
          hufrp.congr (fun a ha1 ha2 => hvout a
            (fun hC => by have := hmSlot_2_12 a hC; omega) (by omega) (by omega))
        refine ⟨v, t, hwv, htv,
          ⟨hvb, hvc, hvsb, hvdep, fun r hr => (hvlt80 r hr).trans (hult80 r hr), hv_frp,
           fun a hnws hnstk => by
             rw [hvout a (fun hC => hnws (by have := hmSlot_2_12 a hC; omega)) (by omega) (by omega)]
             exact huout a hnws hnstk⟩,
          fun k hk1 hk2 a ha => hvout a
            (fun hC => inMat_slot_disj (k1 := k) (k2 := stg + 2) rfl (by omega) ha hC)
            (by have ⟨_, hb2⟩ := inMat_slot_bounds (hq := hq) (k := k) rfl ha
                have hle9 : (k + 1) * hq ≤ 9 * hq := Nat.mul_le_mul_right hq (by omega)
                intro hW
                have h1 : wB + 9 * hq ≤ a := hW.1
                omega)
            (by have := inMat_slot_in_ws (k := k) rfl (by omega) ha; omega),
          hvmat⟩
      -- Helper for 2-op stages (0, 5, 6)
      have hstep2 : ∀ (stg : ℕ) (hstg : stg < 7) (u : State) (hIu : SInv stg u)
          (op1 op2 : WordOp) (hop1 : op1 = .add ∨ op1 = .sub) (hop2 : op2 = .add ∨ op2 = .sub)
          (rA1 rA2 rB1 rB2 rM : ℕ) (ra1 ca1 ra2 ca2 rb1 cb1 rb2 cb2 : ℕ)
          (hra1 : ra1 < 2) (hca1 : ca1 < 2) (hra2 : ra2 < 2) (hca2 : ca2 < 2)
          (hrb1 : rb1 < 2) (hcb1 : cb1 < 2) (hrb2 : rb2 < 2) (hcb2 : cb2 < 2)
          (hrA1 : rA1 < 112) (hrA2 : rA2 < 112) (hrB1 : rB1 < 112) (hrB2 : rB2 < 112) (hrM : rM < 112)
          (hstmt : strassenStageStmt stg = stmts [
            matBinOp op1 R_MT1 R_HALF rA1 R_AS rA2 R_AS R_HALF,
            matBinOp op2 R_MT2 R_HALF rB1 R_BS rB2 R_BS R_HALF,
            pushChildFrame (stg + 1) R_MT1 R_HALF R_MT2 R_HALF rM])
          (hreg : ∀ sr : State, StrassenRegs stackBase d half aB aS bB bS cB cS wB sr →
            sr.reg rA1 = aB + ra1 * half * aS + ca1 * half ∧
            sr.reg rA2 = aB + ra2 * half * aS + ca2 * half ∧
            sr.reg rB1 = bB + rb1 * half * bS + cb1 * half ∧
            sr.reg rB2 = bB + rb2 * half * bS + cb2 * half ∧
            sr.reg rM = wB + (stg + 2) * hq),
          ∃ v t, WhileSteps M R_ZERO R_DEPTH strassenBody u v t ∧
            t ≤ strassenBound s + 50 * hq + 105 ∧
            SInv (stg + 1) v ∧
            (∀ k, 2 ≤ k → k < stg + 2 → ∀ a, inMat (wB + k * hq) half half a → v.mem a = u.mem a) ∧
            (∀ i < half, ∀ j < half,
              matView M v.mem (wB + (stg + 2) * hq) half i j =
                matMul half
                  (fun i' j' => zmodBinOp op1 (quadOf A half ra1 ca1 i' j') (quadOf A half ra2 ca2 i' j'))
                  (fun i' j' => zmodBinOp op2 (quadOf B half rb1 cb1 i' j') (quadOf B half rb2 cb2 i' j')) i j) := by
        intro stg hstg u hIu op1 op2 hop1 hop2 rA1 rA2 rB1 rB2 rM ra1 ca1 ra2 ca2 rb1 cb1 rb2 cb2
          hra1 hca1 hra2 hca2 hrb1 hcb1 hrb2 hcb2 hrA1 hrA2 hrB1 hrB2 hrM hstmt hreg
        obtain ⟨u1, tu1, tp, hwu1, htu1, htp, hu1_b, hu1_dep, hu1_lt80, hu1_frp, hu1_frc, hu1_T1, hu1_T2, hu1_out⟩ :=
          eval_strassenRecStep (by omega) hhalf_pos ha_lt hb_lt hc_lt hw_le (by omega)
            hIu.1 hIu.2.1 hIu.2.2.1 hIu.2.2.2.1 hIu.2.2.2.2.2.1
            (Q := fun u1 tp => tp ≤ 50 * hq + 30 ∧ StateBounded M u1 ∧ u1.reg R_DEPTH = d + 2 ∧
              (∀ r < 80, u1.reg r = u.reg r) ∧
              FrameAt u1.mem stackBase d (stg + 1) (2 * half) aB aS bB bS cB cS wB ∧
              FrameAt u1.mem stackBase (d + 1) 0 half wB half (wB + hq) half (wB + (stg + 2) * hq) half (wB + 9 * hq) ∧
              (∀ i < half, ∀ j < half,
                matView M u1.mem wB half i j = zmodBinOp op1 (matView M u.mem (aB + ra1 * half * aS + ca1 * half) aS i j)
                  (matView M u.mem (aB + ra2 * half * aS + ca2 * half) aS i j)) ∧
              (∀ i < half, ∀ j < half,
                matView M u1.mem (wB + hq) half i j = zmodBinOp op2 (matView M u.mem (bB + rb1 * half * bS + cb1 * half) bS i j)
                  (matView M u.mem (bB + rb2 * half * bS + cb2 * half) bS i j)) ∧
              (∀ a, a ≠ stackBase + d * 9 → ¬ (wB ≤ a ∧ a < wB + 2 * hq) →
                ¬ (stackBase + (d + 1) * 9 ≤ a ∧ a < stackBase + (d + 2) * 9) → u1.mem a = u.mem a))
            (fun sr srb srm src srlt srsr => by
              rw [hstmt]
              have ⟨eA1, eA2, eB1, eB2, eM⟩ := hreg sr srsr
              obtain ⟨u1, tp, he, htp, h1b, h1dep, h1lt, h1frp, h1frc, h1T1, h1T2, h1out⟩ :=
                eval_twoOp_push op1 op2 hop1 hop2 (stg + 1) rA1 rA2 rB1 rB2 rM (by omega)
                  hrA1 hrA2 hrB1 hrB2 hrM
                  (hA_sub ra1 ca1 hra1 hca1) (hA_sub ra2 ca2 hra2 hca2)
                  (hB_sub rb1 cb1 hrb1 hcb1) (hB_sub rb2 cb2 hrb2 hcb2)
                  ha_lt hb_lt ha_ws hb_ws hw_le (by omega)
                  srb src srsr (by rw [srm]; exact hIu.2.2.2.2.2.1) eA1 eA2 eB1 eB2 eM
              exact ⟨u1, tp, he, htp, h1b, h1dep, fun r hr => (h1lt r hr).trans (srlt r hr),
                h1frp, h1frc, by rw [srm] at h1T1; exact h1T1, by rw [srm] at h1T2; exact h1T2,
                by rw [srm] at h1out; exact h1out⟩)
        have hu1_c : ConstsOk M u1 := hIu.2.1.of_reg_eq (fun r hr => hu1_lt80 r (by omega))
        have hu1_sb : u1.reg R_SBASE = stackBase := (hu1_lt80 R_SBASE (by decide)).trans hIu.2.2.1
        have hu1_out_st : ∀ a, ¬ (wB ≤ a ∧ a < wB + 12 * hq) →
            ¬ (stackBase + d * 9 ≤ a ∧ a < stackBase + (d + (s + 1) + 1) * 9) → u1.mem a = st.mem a :=
          fun a hnws hnstk => (hu1_out a (by omega) (by omega) (by omega)).trans (hIu.2.2.2.2.2.2 a hnws hnstk)
        obtain ⟨v, tv, hwv, htv, hIv, hv_prev, hv_mat⟩ :=
          hrun_child stg hstg u1 wB half (wB + hq) half (le_refl half) (le_refl half)
            (fun a ha => by have := inMat_slot_in_ws (k := 0) rfl (by omega) (by simpa only [Nat.zero_mul, Nat.add_zero] using ha); omega)
            (fun a ha => by have := inMat_slot_in_ws (k := 1) rfl (by omega) (by simpa only [Nat.one_mul] using ha); omega)
            (fun a ha => by have := inMat_slot_bounds (k := 0) rfl (by simpa only [Nat.zero_mul, Nat.add_zero] using ha); omega)
            (fun a ha => by have := inMat_slot_bounds (k := 1) rfl (by simpa only [Nat.one_mul] using ha); omega)
            hu1_b hu1_c hu1_sb hu1_dep (fun r hr => (hu1_lt80 r hr).trans (hIu.2.2.2.2.1 r hr))
            hu1_frp hu1_frc hu1_out_st
        refine ⟨v, tu1 + tv, hwu1.trans hwv, by omega, hIv, ?_, ?_⟩
        · intro k hk1 hk2 a ha
          have ⟨ha1, ha2⟩ := inMat_slot_bounds (hq := hq) (k := k) rfl ha
          have hle1 : 2 * hq ≤ k * hq := Nat.mul_le_mul_right hq hk1
          have hlt2 : (k + 1) * hq ≤ 12 * hq := Nat.mul_le_mul_right hq (by omega)
          exact (hv_prev k hk1 hk2 a ha).trans (hu1_out a (by omega) (by omega) (by omega))
        · intro i hi j hj
          rw [hv_mat i hi j hj]
          apply matMul_congr _ _ i hi j hj
          · intro i' hi' j' hj'
            rw [hu1_T1 i' hi' j' hj',
                matView_congr_inMat (fun a ha => hSInv_A stg u hIu a (hA_sub ra1 ca1 hra1 hca1 a ha)) i' hi' j' hj',
                matView_congr_inMat (fun a ha => hSInv_A stg u hIu a (hA_sub ra2 ca2 hra2 hca2 a ha)) i' hi' j' hj',
                matView_quad_eq, matView_quad_eq]
          · intro i' hi' j' hj'
            rw [hu1_T2 i' hi' j' hj',
                matView_congr_inMat (fun a ha => hSInv_B stg u hIu a (hB_sub rb1 cb1 hrb1 hcb1 a ha)) i' hi' j' hj',
                matView_congr_inMat (fun a ha => hSInv_B stg u hIu a (hB_sub rb2 cb2 hrb2 hcb2 a ha)) i' hi' j' hj',
                matView_quad_eq, matView_quad_eq]
      -- Helper for 1-op-left stages (1, 4)
      have hstep1L : ∀ (stg : ℕ) (hstg : stg < 7) (u : State) (hIu : SInv stg u)
          (op1 : WordOp) (hop1 : op1 = .add ∨ op1 = .sub)
          (rA1 rA2 rB rM : ℕ) (ra1 ca1 ra2 ca2 rb cb : ℕ)
          (hra1 : ra1 < 2) (hca1 : ca1 < 2) (hra2 : ra2 < 2) (hca2 : ca2 < 2)
          (hrb : rb < 2) (hcb : cb < 2)
          (hrA1 : rA1 < 112) (hrA2 : rA2 < 112) (hrB : rB < 112) (hrM : rM < 112)
          (hstmt : strassenStageStmt stg = stmts [
            matBinOp op1 R_MT1 R_HALF rA1 R_AS rA2 R_AS R_HALF,
            pushChildFrame (stg + 1) R_MT1 R_HALF rB R_BS rM])
          (hreg : ∀ sr : State, StrassenRegs stackBase d half aB aS bB bS cB cS wB sr →
            sr.reg rA1 = aB + ra1 * half * aS + ca1 * half ∧
            sr.reg rA2 = aB + ra2 * half * aS + ca2 * half ∧
            sr.reg rB = bB + rb * half * bS + cb * half ∧
            sr.reg rM = wB + (stg + 2) * hq),
          ∃ v t, WhileSteps M R_ZERO R_DEPTH strassenBody u v t ∧
            t ≤ strassenBound s + 25 * hq + 100 ∧
            SInv (stg + 1) v ∧
            (∀ k, 2 ≤ k → k < stg + 2 → ∀ a, inMat (wB + k * hq) half half a → v.mem a = u.mem a) ∧
            (∀ i < half, ∀ j < half,
              matView M v.mem (wB + (stg + 2) * hq) half i j =
                matMul half
                  (fun i' j' => zmodBinOp op1 (quadOf A half ra1 ca1 i' j') (quadOf A half ra2 ca2 i' j'))
                  (quadOf B half rb cb) i j) := by
        intro stg hstg u hIu op1 hop1 rA1 rA2 rB rM ra1 ca1 ra2 ca2 rb cb
          hra1 hca1 hra2 hca2 hrb hcb hrA1 hrA2 hrB hrM hstmt hreg
        obtain ⟨u1, tu1, tp, hwu1, htu1, htp, hu1_b, hu1_dep, hu1_lt80, hu1_frp, hu1_frc, hu1_T1, hu1_out⟩ :=
          eval_strassenRecStep (by omega) hhalf_pos ha_lt hb_lt hc_lt hw_le (by omega)
            hIu.1 hIu.2.1 hIu.2.2.1 hIu.2.2.2.1 hIu.2.2.2.2.2.1
            (Q := fun u1 tp => tp ≤ 25 * hq + 25 ∧ StateBounded M u1 ∧ u1.reg R_DEPTH = d + 2 ∧
              (∀ r < 80, u1.reg r = u.reg r) ∧
              FrameAt u1.mem stackBase d (stg + 1) (2 * half) aB aS bB bS cB cS wB ∧
              FrameAt u1.mem stackBase (d + 1) 0 half wB half (bB + rb * half * bS + cb * half) bS (wB + (stg + 2) * hq) half (wB + 9 * hq) ∧
              (∀ i < half, ∀ j < half,
                matView M u1.mem wB half i j = zmodBinOp op1 (matView M u.mem (aB + ra1 * half * aS + ca1 * half) aS i j)
                  (matView M u.mem (aB + ra2 * half * aS + ca2 * half) aS i j)) ∧
              (∀ a, a ≠ stackBase + d * 9 → ¬ (wB ≤ a ∧ a < wB + hq) →
                ¬ (stackBase + (d + 1) * 9 ≤ a ∧ a < stackBase + (d + 2) * 9) → u1.mem a = u.mem a))
            (fun sr srb srm src srlt srsr => by
              rw [hstmt]
              have ⟨eA1, eA2, eB, eM⟩ := hreg sr srsr
              obtain ⟨u1, tp, he, htp, h1b, h1dep, h1lt, h1frp, h1frc, h1T1, h1out⟩ :=
                eval_oneOpL_push op1 hop1 (stg + 1) rA1 rA2 rB rM (by omega)
                  hrA1 hrA2 hrB hrM (hA_sub ra1 ca1 hra1 hca1) (hA_sub ra2 ca2 hra2 hca2)
                  ha_lt ha_ws hw_le (by omega)
                  srb src srsr (by rw [srm]; exact hIu.2.2.2.2.2.1) eA1 eA2 eB eM
              exact ⟨u1, tp, he, htp, h1b, h1dep, fun r hr => (h1lt r hr).trans (srlt r hr),
                h1frp, h1frc, by rw [srm] at h1T1; exact h1T1, by rw [srm] at h1out; exact h1out⟩)
        have hu1_c : ConstsOk M u1 := hIu.2.1.of_reg_eq (fun r hr => hu1_lt80 r (by omega))
        have hu1_sb : u1.reg R_SBASE = stackBase := (hu1_lt80 R_SBASE (by decide)).trans hIu.2.2.1
        have hu1_out_st : ∀ a, ¬ (wB ≤ a ∧ a < wB + 12 * hq) →
            ¬ (stackBase + d * 9 ≤ a ∧ a < stackBase + (d + (s + 1) + 1) * 9) → u1.mem a = st.mem a :=
          fun a hnws hnstk => (hu1_out a (by omega) (by omega) (by omega)).trans (hIu.2.2.2.2.2.2 a hnws hnstk)
        obtain ⟨v, tv, hwv, htv, hIv, hv_prev, hv_mat⟩ :=
          hrun_child stg hstg u1 wB half (bB + rb * half * bS + cb * half) bS (le_refl half) (by omega)
            (fun a ha => by have := inMat_slot_in_ws (k := 0) rfl (by omega) (by simpa only [Nat.zero_mul, Nat.add_zero] using ha); omega)
            (fun a ha => hb_lt a (hB_sub rb cb hrb hcb a ha))
            (fun a ha => by have := inMat_slot_bounds (k := 0) rfl (by simpa only [Nat.zero_mul, Nat.add_zero] using ha); omega)
            (fun a ha hW => hb_ws a (hB_sub rb cb hrb hcb a ha) (by omega))
            hu1_b hu1_c hu1_sb hu1_dep (fun r hr => (hu1_lt80 r hr).trans (hIu.2.2.2.2.1 r hr))
            hu1_frp hu1_frc hu1_out_st
        refine ⟨v, tu1 + tv, hwu1.trans hwv, by omega, hIv, ?_, ?_⟩
        · intro k hk1 hk2 a ha
          have ⟨ha1, ha2⟩ := inMat_slot_bounds (hq := hq) (k := k) rfl ha
          have hle1 : 2 * hq ≤ k * hq := Nat.mul_le_mul_right hq hk1
          have hlt2 : (k + 1) * hq ≤ 12 * hq := Nat.mul_le_mul_right hq (by omega)
          exact (hv_prev k hk1 hk2 a ha).trans (hu1_out a (by omega) (by omega) (by omega))
        · intro i hi j hj
          rw [hv_mat i hi j hj]
          apply matMul_congr _ _ i hi j hj
          · intro i' hi' j' hj'
            rw [hu1_T1 i' hi' j' hj',
                matView_congr_inMat (fun a ha => hSInv_A stg u hIu a (hA_sub ra1 ca1 hra1 hca1 a ha)) i' hi' j' hj',
                matView_congr_inMat (fun a ha => hSInv_A stg u hIu a (hA_sub ra2 ca2 hra2 hca2 a ha)) i' hi' j' hj',
                matView_quad_eq, matView_quad_eq]
          · intro i' hi' j' hj'
            rw [matView_congr_inMat (fun a ha => hu1_out_st a (hb_ws a (hB_sub rb cb hrb hcb a ha)) (by have := hb_lt a (hB_sub rb cb hrb hcb a ha); omega)) i' hi' j' hj',
                matView_quad_eq]
      -- Helper for 1-op-right stages (2, 3)
      have hstep1R : ∀ (stg : ℕ) (hstg : stg < 7) (u : State) (hIu : SInv stg u)
          (op2 : WordOp) (hop2 : op2 = .add ∨ op2 = .sub)
          (rA rB1 rB2 rM : ℕ) (ra ca rb1 cb1 rb2 cb2 : ℕ)
          (hra : ra < 2) (hca : ca < 2) (hrb1 : rb1 < 2) (hcb1 : cb1 < 2) (hrb2 : rb2 < 2) (hcb2 : cb2 < 2)
          (hrA : rA < 112) (hrB1 : rB1 < 112) (hrB2 : rB2 < 112) (hrM : rM < 112)
          (hstmt : strassenStageStmt stg = stmts [
            matBinOp op2 R_MT2 R_HALF rB1 R_BS rB2 R_BS R_HALF,
            pushChildFrame (stg + 1) rA R_AS R_MT2 R_HALF rM])
          (hreg : ∀ sr : State, StrassenRegs stackBase d half aB aS bB bS cB cS wB sr →
            sr.reg rA = aB + ra * half * aS + ca * half ∧
            sr.reg rB1 = bB + rb1 * half * bS + cb1 * half ∧
            sr.reg rB2 = bB + rb2 * half * bS + cb2 * half ∧
            sr.reg rM = wB + (stg + 2) * hq),
          ∃ v t, WhileSteps M R_ZERO R_DEPTH strassenBody u v t ∧
            t ≤ strassenBound s + 25 * hq + 100 ∧
            SInv (stg + 1) v ∧
            (∀ k, 2 ≤ k → k < stg + 2 → ∀ a, inMat (wB + k * hq) half half a → v.mem a = u.mem a) ∧
            (∀ i < half, ∀ j < half,
              matView M v.mem (wB + (stg + 2) * hq) half i j =
                matMul half
                  (quadOf A half ra ca)
                  (fun i' j' => zmodBinOp op2 (quadOf B half rb1 cb1 i' j') (quadOf B half rb2 cb2 i' j')) i j) := by
        intro stg hstg u hIu op2 hop2 rA rB1 rB2 rM ra ca rb1 cb1 rb2 cb2
          hra hca hrb1 hcb1 hrb2 hcb2 hrA hrB1 hrB2 hrM hstmt hreg
        obtain ⟨u1, tu1, tp, hwu1, htu1, htp, hu1_b, hu1_dep, hu1_lt80, hu1_frp, hu1_frc, hu1_T2, hu1_out⟩ :=
          eval_strassenRecStep (by omega) hhalf_pos ha_lt hb_lt hc_lt hw_le (by omega)
            hIu.1 hIu.2.1 hIu.2.2.1 hIu.2.2.2.1 hIu.2.2.2.2.2.1
            (Q := fun u1 tp => tp ≤ 25 * hq + 25 ∧ StateBounded M u1 ∧ u1.reg R_DEPTH = d + 2 ∧
              (∀ r < 80, u1.reg r = u.reg r) ∧
              FrameAt u1.mem stackBase d (stg + 1) (2 * half) aB aS bB bS cB cS wB ∧
              FrameAt u1.mem stackBase (d + 1) 0 half (aB + ra * half * aS + ca * half) aS (wB + hq) half (wB + (stg + 2) * hq) half (wB + 9 * hq) ∧
              (∀ i < half, ∀ j < half,
                matView M u1.mem (wB + hq) half i j = zmodBinOp op2 (matView M u.mem (bB + rb1 * half * bS + cb1 * half) bS i j)
                  (matView M u.mem (bB + rb2 * half * bS + cb2 * half) bS i j)) ∧
              (∀ a, a ≠ stackBase + d * 9 → ¬ (wB + hq ≤ a ∧ a < wB + 2 * hq) →
                ¬ (stackBase + (d + 1) * 9 ≤ a ∧ a < stackBase + (d + 2) * 9) → u1.mem a = u.mem a))
            (fun sr srb srm src srlt srsr => by
              rw [hstmt]
              have ⟨eA, eB1, eB2, eM⟩ := hreg sr srsr
              obtain ⟨u1, tp, he, htp, h1b, h1dep, h1lt, h1frp, h1frc, h1T2, h1out⟩ :=
                eval_oneOpR_push op2 hop2 (stg + 1) rA rB1 rB2 rM (by omega)
                  hrA hrB1 hrB2 hrM (hB_sub rb1 cb1 hrb1 hcb1) (hB_sub rb2 cb2 hrb2 hcb2)
                  hb_lt hb_ws hw_le (by omega)
                  srb src srsr (by rw [srm]; exact hIu.2.2.2.2.2.1) eA eB1 eB2 eM
              exact ⟨u1, tp, he, htp, h1b, h1dep, fun r hr => (h1lt r hr).trans (srlt r hr),
                h1frp, h1frc, by rw [srm] at h1T2; exact h1T2, by rw [srm] at h1out; exact h1out⟩)
        have hu1_c : ConstsOk M u1 := hIu.2.1.of_reg_eq (fun r hr => hu1_lt80 r (by omega))
        have hu1_sb : u1.reg R_SBASE = stackBase := (hu1_lt80 R_SBASE (by decide)).trans hIu.2.2.1
        have hu1_out_st : ∀ a, ¬ (wB ≤ a ∧ a < wB + 12 * hq) →
            ¬ (stackBase + d * 9 ≤ a ∧ a < stackBase + (d + (s + 1) + 1) * 9) → u1.mem a = st.mem a :=
          fun a hnws hnstk => (hu1_out a (by omega) (by omega) (by omega)).trans (hIu.2.2.2.2.2.2 a hnws hnstk)
        obtain ⟨v, tv, hwv, htv, hIv, hv_prev, hv_mat⟩ :=
          hrun_child stg hstg u1 (aB + ra * half * aS + ca * half) aS (wB + hq) half (by omega) (le_refl half)
            (fun a ha => ha_lt a (hA_sub ra ca hra hca a ha))
            (fun a ha => by have := inMat_slot_in_ws (k := 1) rfl (by omega) (by simpa only [Nat.one_mul] using ha); omega)
            (fun a ha hW => ha_ws a (hA_sub ra ca hra hca a ha) (by omega))
            (fun a ha => by have := inMat_slot_bounds (k := 1) rfl (by simpa only [Nat.one_mul] using ha); omega)
            hu1_b hu1_c hu1_sb hu1_dep (fun r hr => (hu1_lt80 r hr).trans (hIu.2.2.2.2.1 r hr))
            hu1_frp hu1_frc hu1_out_st
        refine ⟨v, tu1 + tv, hwu1.trans hwv, by omega, hIv, ?_, ?_⟩
        · intro k hk1 hk2 a ha
          have ⟨ha1, ha2⟩ := inMat_slot_bounds (hq := hq) (k := k) rfl ha
          have hle1 : 2 * hq ≤ k * hq := Nat.mul_le_mul_right hq hk1
          have hlt2 : (k + 1) * hq ≤ 12 * hq := Nat.mul_le_mul_right hq (by omega)
          exact (hv_prev k hk1 hk2 a ha).trans (hu1_out a (by omega) (by omega) (by omega))
        · intro i hi j hj
          rw [hv_mat i hi j hj]
          apply matMul_congr _ _ i hi j hj
          · intro i' hi' j' hj'
            rw [matView_congr_inMat (fun a ha => hu1_out_st a (ha_ws a (hA_sub ra ca hra hca a ha)) (by have := ha_lt a (hA_sub ra ca hra hca a ha); omega)) i' hi' j' hj',
                matView_quad_eq]
          · intro i' hi' j' hj'
            rw [hu1_T2 i' hi' j' hj',
                matView_congr_inMat (fun a ha => hSInv_B stg u hIu a (hB_sub rb1 cb1 hrb1 hcb1 a ha)) i' hi' j' hj',
                matView_congr_inMat (fun a ha => hSInv_B stg u hIu a (hB_sub rb2 cb2 hrb2 hcb2 a ha)) i' hi' j' hj',
                matView_quad_eq, matView_quad_eq]
      -- Execute Stages 0..6
      have hI0 : SInv 0 st := ⟨hb, hc, hsb, hdep, fun _ _ => rfl, hfr, fun _ _ _ => rfl⟩
      obtain ⟨v1, t1, hw1, ht1, hI1, _, hv1_M1⟩ :=
        hstep2 0 (by omega) st hI0 .add .add (Or.inl rfl) (Or.inl rfl)
          R_AB R_A11 R_BB R_B11 R_MM1 0 0 1 1 0 0 1 1
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide) (by decide) rfl
          (fun sr h => ⟨by simp [h.2.2.2.1], by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
            by simp [h.2.2.2.2.2.1], by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
            by simpa using h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
      obtain ⟨v2, t2, hw2, ht2, hI2, hv2_prev, hv2_M2⟩ :=
        hstep1L 1 (by omega) v1 hI1 .add (Or.inl rfl)
          R_A10 R_A11 R_BB R_MM2 1 0 1 1 0 0
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide) rfl
          (fun sr h => ⟨by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.1], by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
            by simp [h.2.2.2.2.2.1], by simpa using h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
      obtain ⟨v3, t3, hw3, ht3, hI3, hv3_prev, hv3_M3⟩ :=
        hstep1R 2 (by omega) v2 hI2 .sub (Or.inr rfl)
          R_AB R_B01 R_B11 R_MM3 0 0 0 1 1 1
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide) rfl
          (fun sr h => ⟨by simp [h.2.2.2.1], by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
            by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
            by simpa using h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
      obtain ⟨v4, t4, hw4, ht4, hI4, hv4_prev, hv4_M4⟩ :=
        hstep1R 3 (by omega) v3 hI3 .sub (Or.inr rfl)
          R_A11 R_B10 R_BB R_MM4 1 1 1 0 0 0
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide) rfl
          (fun sr h => ⟨by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
            by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1], by simp [h.2.2.2.2.2.1],
            by simpa using h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
      obtain ⟨v5, t5, hw5, ht5, hI5, hv5_prev, hv5_M5⟩ :=
        hstep1L 4 (by omega) v4 hI4 .add (Or.inl rfl)
          R_AB R_A01 R_B11 R_MM5 0 0 0 1 1 1
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide) rfl
          (fun sr h => ⟨by simp [h.2.2.2.1], by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.1],
            by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
            by simpa using h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
      obtain ⟨v6, t6, hw6, ht6, hI6, hv6_prev, hv6_M6⟩ :=
        hstep2 5 (by omega) v5 hI5 .sub .add (Or.inr rfl) (Or.inl rfl)
          R_A10 R_AB R_BB R_B01 R_MM6 1 0 0 0 0 0 0 1
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide) (by decide) rfl
          (fun sr h => ⟨by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.1], by simp [h.2.2.2.1],
            by simp [h.2.2.2.2.2.1], by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
            by simpa using h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
      obtain ⟨v7, t7, hw7, ht7, hI7, hv7_prev, hv7_M7⟩ :=
        hstep2 6 (by omega) v6 hI6 .sub .add (Or.inr rfl) (Or.inl rfl)
          R_A01 R_A11 R_B10 R_B11 R_MM7 0 1 1 1 1 0 1 1
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide) (by decide) rfl
          (fun sr h => ⟨by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.1], by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
            by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1], by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
            by simpa using h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
      -- Collect M1..M7 in v7.mem
      have hM1_v7 : ∀ i < half, ∀ j < half, matView M v7.mem (wB + 2 * hq) half i j = M1 i j := fun i hi j hj => by
        rw [matView_congr_inMat (hv7_prev 2 (by omega) (by omega)) i hi j hj,
            matView_congr_inMat (hv6_prev 2 (by omega) (by omega)) i hi j hj,
            matView_congr_inMat (hv5_prev 2 (by omega) (by omega)) i hi j hj,
            matView_congr_inMat (hv4_prev 2 (by omega) (by omega)) i hi j hj,
            matView_congr_inMat (hv3_prev 2 (by omega) (by omega)) i hi j hj,
            matView_congr_inMat (hv2_prev 2 (by omega) (by omega)) i hi j hj]
        simpa [zmodBinOp] using hv1_M1 i hi j hj
      have hM2_v7 : ∀ i < half, ∀ j < half, matView M v7.mem (wB + 3 * hq) half i j = M2 i j := fun i hi j hj => by
        rw [matView_congr_inMat (hv7_prev 3 (by omega) (by omega)) i hi j hj,
            matView_congr_inMat (hv6_prev 3 (by omega) (by omega)) i hi j hj,
            matView_congr_inMat (hv5_prev 3 (by omega) (by omega)) i hi j hj,
            matView_congr_inMat (hv4_prev 3 (by omega) (by omega)) i hi j hj,
            matView_congr_inMat (hv3_prev 3 (by omega) (by omega)) i hi j hj]
        simpa [zmodBinOp] using hv2_M2 i hi j hj
      have hM3_v7 : ∀ i < half, ∀ j < half, matView M v7.mem (wB + 4 * hq) half i j = M3 i j := fun i hi j hj => by
        rw [matView_congr_inMat (hv7_prev 4 (by omega) (by omega)) i hi j hj,
            matView_congr_inMat (hv6_prev 4 (by omega) (by omega)) i hi j hj,
            matView_congr_inMat (hv5_prev 4 (by omega) (by omega)) i hi j hj,
            matView_congr_inMat (hv4_prev 4 (by omega) (by omega)) i hi j hj]
        simpa [zmodBinOp] using hv3_M3 i hi j hj
      have hM4_v7 : ∀ i < half, ∀ j < half, matView M v7.mem (wB + 5 * hq) half i j = M4 i j := fun i hi j hj => by
        rw [matView_congr_inMat (hv7_prev 5 (by omega) (by omega)) i hi j hj,
            matView_congr_inMat (hv6_prev 5 (by omega) (by omega)) i hi j hj,
            matView_congr_inMat (hv5_prev 5 (by omega) (by omega)) i hi j hj]
        simpa [zmodBinOp] using hv4_M4 i hi j hj
      have hM5_v7 : ∀ i < half, ∀ j < half, matView M v7.mem (wB + 6 * hq) half i j = M5 i j := fun i hi j hj => by
        rw [matView_congr_inMat (hv7_prev 6 (by omega) (by omega)) i hi j hj,
            matView_congr_inMat (hv6_prev 6 (by omega) (by omega)) i hi j hj]
        simpa [zmodBinOp] using hv5_M5 i hi j hj
      have hM6_v7 : ∀ i < half, ∀ j < half, matView M v7.mem (wB + 7 * hq) half i j = M6 i j := fun i hi j hj => by
        rw [matView_congr_inMat (hv7_prev 7 (by omega) (by omega)) i hi j hj]
        simpa [zmodBinOp] using hv6_M6 i hi j hj
      have hM7_v7 : ∀ i < half, ∀ j < half, matView M v7.mem (wB + 8 * hq) half i j = M7 i j := fun i hi j hj => by
        simpa [zmodBinOp] using hv7_M7 i hi j hj
      -- Stage 7: combine M1..M7 into C and pop depth
      obtain ⟨v8, t8, t8s, hw8, ht8, ht8s, hv8_b, hv8_dep, hv8_lt80, hv8_out, hv8_quads⟩ :=
        eval_strassenRecStep (stage := 7) (by omega) hhalf_pos ha_lt hb_lt hc_lt hw_le (by omega)
          hI7.1 hI7.2.1 hI7.2.2.1 hI7.2.2.2.1 hI7.2.2.2.2.2.1
          (Q := fun v8 t8s => t8s ≤ 200 * hq + 45 ∧ StateBounded M v8 ∧ v8.reg R_DEPTH = d ∧
            (∀ r < 80, v8.reg r = v7.reg r) ∧
            (∀ a, ¬ inMat cB cS (2 * half) a → ¬ (wB ≤ a ∧ a < wB + 2 * hq) → v8.mem a = v7.mem a) ∧
            (∀ i < half, ∀ j < half,
              matView M v8.mem cB cS i j = (M1 i j + M4 i j) + (M7 i j - M5 i j) ∧
              matView M v8.mem cB cS i (half + j) = M3 i j + M5 i j ∧
              matView M v8.mem cB cS (half + i) j = M2 i j + M4 i j ∧
              matView M v8.mem cB cS (half + i) (half + j) = (M1 i j - M2 i j) + (M3 i j + M6 i j)))
          (fun sr srb srm src srlt srsr => by
            obtain ⟨v8, t8s, he8, ht8s, h8b, h8dep, h8lt, h8out, h8q⟩ :=
              eval_strassenStage7 hcS hc_lt hc_ws hw_le (by omega) srb src srsr
                M1 M2 M3 M4 M5 M6 M7
                (by rw [srm]; exact hM1_v7) (by rw [srm]; exact hM2_v7) (by rw [srm]; exact hM3_v7)
                (by rw [srm]; exact hM4_v7) (by rw [srm]; exact hM5_v7) (by rw [srm]; exact hM6_v7)
                (by rw [srm]; exact hM7_v7)
            exact ⟨v8, t8s, he8, ht8s, h8b, h8dep, fun r hr => (h8lt r hr).trans (srlt r hr),
              by rw [srm] at h8out; exact h8out, h8q⟩)
      have hwall : WhileSteps M R_ZERO R_DEPTH strassenBody st v8
          (t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8) :=
        ((((((hw1.trans hw2).trans hw3).trans hw4).trans hw5).trans hw6).trans hw7).trans hw8
      have htall : t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 ≤ strassenBound (s + 1) := by
        simp only [strassenBound, ← h4s]
        omega
      refine ⟨v8, _, hwall, htall, hv8_b, hv8_dep,
        fun r hr => (hv8_lt80 r hr).trans (hI7.2.2.2.2.1 r hr),
        fun a hnc hnws hnstk => by
          rw [h2s] at hnc
          rw [h3k2] at hnws
          rw [hv8_out a hnc (by omega), hI7.2.2.2.2.2.2 a hnws hnstk], ?_⟩
      intro i hi j hj
      rw [h2s] at hi hj ⊢
      by_cases hi1 : i < half
      · by_cases hj1 : j < half
        · rw [(hv8_quads i hi1 j hj1).1]
          exact (strassen_quad00 half A B i j).symm
        · set j' := j - half
          have hj' : j' < half := by omega
          have hjeq : j = half + j' := by omega
          rw [hjeq, (hv8_quads i hi1 j' hj').2.1]
          exact (strassen_quad01 half A B i j').symm
      · set i' := i - half
        have hi' : i' < half := by omega
        have hieq : i = half + i' := by omega
        by_cases hj1 : j < half
        · rw [hieq, (hv8_quads i' hi' j hj1).2.2.1]
          exact (strassen_quad10 half A B i' j).symm
        · set j' := j - half
          have hj' : j' < half := by omega
          have hjeq : j = half + j' := by omega
          rw [hieq, hjeq, (hv8_quads i' hi' j' hj').2.2.2]
          exact (strassen_quad11 half A B i' j').symm

lemma eval_phase4InitFrame {M m h P : ℕ}
    (hM : matBase m + 6 * (P * P) + 20 < M)
    {st : State} (hb : StateBounded M st) (hc : ConstsOk M st) (hr : HeavyRegsOk m h P st) :
    let sBase := matBase m + 6 * (P * P)
    ∃ st', Eval M phase4InitFrame st st' 19 ∧
      StateBounded M st' ∧
      st'.reg R_DEPTH = 1 ∧
      (∀ r < 80, st'.reg r = st.reg r) ∧
      (∀ a < sBase, st'.mem a = st.mem a) ∧
      FrameAt st'.mem sBase 0 0 P (matBase m) P (matBase m + P * P) P (matBase m + 2 * (P * P)) P (matBase m + 3 * (P * P)) := by
  have hM_pos : 0 < M := by omega
  have h1_ltM : 1 < M := by omega
  set sBase := matBase m + 6 * (P * P)
  have hp1 := eval_sBlock (M := M) [
    .calc .add R_FADDR R_SBASE R_ZERO, .store R_FADDR R_ZERO,
    .calc .add R_FADDR R_FADDR R_ONE, .store R_FADDR R_P,
    .calc .add R_FADDR R_FADDR R_ONE, .store R_FADDR R_LBASE] (by decide) st
  set u1 := runStraight M [
    .calc .add R_FADDR R_SBASE R_ZERO, .store R_FADDR R_ZERO,
    .calc .add R_FADDR R_FADDR R_ONE, .store R_FADDR R_P,
    .calc .add R_FADDR R_FADDR R_ONE, .store R_FADDR R_LBASE] st
  have hp2 := eval_sBlock (M := M) [
    .calc .add R_FADDR R_FADDR R_ONE, .store R_FADDR R_P,
    .calc .add R_FADDR R_FADDR R_ONE, .store R_FADDR R_RBASE,
    .calc .add R_FADDR R_FADDR R_ONE, .store R_FADDR R_P] (by decide) u1
  set u2 := runStraight M [
    .calc .add R_FADDR R_FADDR R_ONE, .store R_FADDR R_P,
    .calc .add R_FADDR R_FADDR R_ONE, .store R_FADDR R_RBASE,
    .calc .add R_FADDR R_FADDR R_ONE, .store R_FADDR R_P] u1
  have hp3 := eval_sBlock (M := M) [
    .calc .add R_FADDR R_FADDR R_ONE, .store R_FADDR R_CBASE,
    .calc .add R_FADDR R_FADDR R_ONE, .store R_FADDR R_P,
    .calc .add R_FADDR R_FADDR R_ONE, .store R_FADDR R_WBASE] (by decide) u2
  set u3 := runStraight M [
    .calc .add R_FADDR R_FADDR R_ONE, .store R_FADDR R_CBASE,
    .calc .add R_FADDR R_FADDR R_ONE, .store R_FADDR R_P,
    .calc .add R_FADDR R_FADDR R_ONE, .store R_FADDR R_WBASE] u2
  have hp4 := Eval.const (M := M) R_DEPTH 1 u3
  set u4 : State := { u3 with reg := Function.update u3.reg R_DEPTH (1 % M) }
  have hinit : Eval M phase4InitFrame st u4 19 := Eval.seq hp1 (Eval.seq hp2 (Eval.seq hp3 hp4))
  have hu1_lt81 : ∀ r < 81, u1.reg r = st.reg r := fun r hr => Eval.reg_unchanged_lt hp1 (by decide) hr
  have hu2_lt81 : ∀ r < 81, u2.reg r = u1.reg r := fun r hr => Eval.reg_unchanged_lt hp2 (by decide) hr
  have hs0 : wordOp M .add sBase 0 = sBase := wordOp_add_eq (by omega)
  have hs1 : wordOp M .add sBase 1 = sBase + 1 := wordOp_add_eq (by omega)
  have hs2 : wordOp M .add (sBase + 1) 1 = sBase + 2 := wordOp_add_eq (by omega)
  have hs3 : wordOp M .add (sBase + 2) 1 = sBase + 3 := wordOp_add_eq (by omega)
  have hs4 : wordOp M .add (sBase + 3) 1 = sBase + 4 := wordOp_add_eq (by omega)
  have hs5 : wordOp M .add (sBase + 4) 1 = sBase + 5 := wordOp_add_eq (by omega)
  have hs6 : wordOp M .add (sBase + 5) 1 = sBase + 6 := wordOp_add_eq (by omega)
  have hs7 : wordOp M .add (sBase + 6) 1 = sBase + 7 := wordOp_add_eq (by omega)
  have hs8 : wordOp M .add (sBase + 7) 1 = sBase + 8 := wordOp_add_eq (by omega)
  have h0 := hc.1; have h1 := hc.2.1
  have hP_r := hr.2.1; have hL_r := hr.2.2.2.1; have hR_r := hr.2.2.2.2.1
  have hC_r := hr.2.2.2.2.2.1; have hW_r := hr.2.2.2.2.2.2.1; have hS_r : st.reg R_SBASE = sBase := hr.2.2.2.2.2.2.2
  have hu1_fa : u1.reg R_FADDR = sBase + 2 := by simp [u1, runStraight, hS_r, h0, h1, hs0, hs1, hs2]
  have hu2_fa : u2.reg R_FADDR = sBase + 5 := by simp [u2, runStraight, hu1_fa, hu1_lt81 R_ONE (by decide), h1, hs3, hs4, hs5]
  have hm1 : u1.mem = Function.update (Function.update (Function.update st.mem sBase 0) (sBase + 1) P) (sBase + 2) (matBase m) := by
    simp [u1, runStraight, hS_r, h0, h1, hP_r, hL_r, hs0, hs1, hs2]
  have hm2 : u2.mem = Function.update (Function.update (Function.update u1.mem (sBase + 3) P) (sBase + 4) (matBase m + P * P)) (sBase + 5) P := by
    simp [u2, runStraight, hu1_fa, hu1_lt81 R_ONE (by decide), hu1_lt81 R_P (by decide), hu1_lt81 R_RBASE (by decide), h1, hP_r, hR_r, hs3, hs4, hs5]
  have hm3 : u3.mem = Function.update (Function.update (Function.update u2.mem (sBase + 6) (matBase m + 2 * (P * P))) (sBase + 7) P) (sBase + 8) (matBase m + 3 * (P * P)) := by
    simp [u3, runStraight, hu2_fa, hu2_lt81 R_ONE (by decide), hu1_lt81 R_ONE (by decide),
      hu2_lt81 R_CBASE (by decide), hu1_lt81 R_CBASE (by decide), hu2_lt81 R_P (by decide), hu1_lt81 R_P (by decide),
      hu2_lt81 R_WBASE (by decide), hu1_lt81 R_WBASE (by decide), h1, hC_r, hP_r, hW_r, hs6, hs7, hs8]
  have hm_all : ∀ a, u4.mem a =
      if a = sBase + 8 then matBase m + 3 * (P * P)
      else if a = sBase + 7 then P
      else if a = sBase + 6 then matBase m + 2 * (P * P)
      else if a = sBase + 5 then P
      else if a = sBase + 4 then matBase m + P * P
      else if a = sBase + 3 then P
      else if a = sBase + 2 then matBase m
      else if a = sBase + 1 then P
      else if a = sBase then 0
      else st.mem a := by
    intro a; change u3.mem a = _; rw [hm3, hm2, hm1]; simp [Function.update_apply]
  refine ⟨u4, hinit, hinit.stateBounded hM_pos hb,
    by change Function.update u3.reg R_DEPTH (1 % M) R_DEPTH = 1
       rw [Function.update_self, Nat.mod_eq_of_lt h1_ltM],
    fun r hr => Eval.reg_unchanged_lt hinit (by decide) hr, ?_, ?_⟩
  · intro a ha
    rw [hm_all]
    simp only [Nat.ne_of_lt (lt_of_lt_of_le ha (Nat.le_add_right sBase _)), Nat.ne_of_lt ha, ↓reduceIte]
  · dsimp only [FrameAt]
    simp only [Nat.zero_mul, Nat.add_zero]
    refine ⟨by simp [hm_all], by simp [hm_all], by simp [hm_all], by simp [hm_all],
      by simp [hm_all], by simp [hm_all], by simp [hm_all], by simp [hm_all], by simp [hm_all]⟩

lemma eval_phase4Strassen {M n : ℕ} {E : List (ℕ × ℕ)} (hE : ValidEdges E) {Δ s P : ℕ}
    (hP_pos : 0 < heavyCount E Δ → P = 2 ^ s ∧ heavyCount E Δ ≤ P ∧ P ≤ 2 * heavyCount E Δ ∧
      s ≤ heavyCount E Δ)
    (hM : 1000 * (E.length + 1) ^ 2 + 1000 < M)
    {st : State} (hb : StateBounded M st) (hc : ConstsOk M st) (hl : LayoutOk E Δ st)
    (hr : HeavyRegsOk E.length (heavyCount E Δ) P st)
    (hin : InputMemOk n E st.mem) (hcsr : CSROk E st.mem) (hH : HeavyMemOk M E Δ P st.mem) :
    ∃ st' t, Eval M phase4StrassenStmt st st' t ∧
      t ≤ (if 0 < heavyCount E Δ then 600 * 7 ^ s + 30 else 2) ∧
      StateBounded M st' ∧ ConstsOk M st' ∧ LayoutOk E Δ st' ∧
      HeavyRegsOk E.length (heavyCount E Δ) P st' ∧
      InputMemOk n E st'.mem ∧ CSROk E st'.mem ∧ HeavyMemOk M E Δ P st'.mem ∧
      st'.reg R_ACC = st.reg R_ACC ∧
      (0 < heavyCount E Δ → ∀ i < P, ∀ j < P,
        matView M st'.mem (matBase E.length + 2 * (P * P)) P i j =
          matMul P (matView M st'.mem (matBase E.length) P)
                   (matView M st'.mem (matBase E.length + P * P) P) i j) := by
  set m := E.length
  set h := heavyCount E Δ
  have hM_pos : 0 < M := by omega
  by_cases hh_pos : 0 < h
  · obtain ⟨hP_eq, hleP, hP2h, hsle⟩ := hP_pos hh_pos
    have hh_leV : h ≤ Vof m := by
      unfold h heavyCount heavyId Vof
      exact le_trans (Finset.card_filter_le _ _) (by simp [m])
    have hP_le : P ≤ 8 * m + 4 := by simp only [Vof] at hh_leV; omega
    have hQ_le : P * P ≤ 64 * (m + 1) ^ 2 := by nlinarith only [hP_le]
    set sBase := matBase m + 6 * (P * P)
    have hM_big : sBase + (s + 1) * 9 + 20 < M := by
      simp only [sBase, matBase, hidBase, markBase, adjBase, curBase, offBase, degBase, Vof] at hh_leV ⊢
      nlinarith only [hM, hQ_le, hsle, hh_leV]
    obtain ⟨u4, hinit, hu4_b, hu4_dep, hu4_lt80, hu4_lt_sBase, hu4_fr⟩ :=
      eval_phase4InitFrame (M := M) (by omega) hb hc hr
    have hu4_fr' : FrameAt u4.mem sBase 0 0 (2 ^ s) (matBase m) P (matBase m + P * P) P
        (matBase m + 2 * (P * P)) P (matBase m + 3 * (P * P)) := by
      rw [← hP_eq]; exact hu4_fr
    -- Run Strassen loop via eval_strassen_frame
    obtain ⟨st', tS, hwS, htS, hsb', hdep', hlt80', hout', hmat'⟩ :=
      eval_strassen_frame (M := M) (stackBase := sBase) s 0
        (matBase m) P (matBase m + P * P) P (matBase m + 2 * (P * P)) P (matBase m + 3 * (P * P)) u4
        (by omega) (by omega) (by omega)
        (fun a ha => by rw [← hP_eq] at ha; have := inMat_bounds (le_refl P) ha; omega)
        (fun a ha => by rw [← hP_eq] at ha; have := inMat_bounds (le_refl P) ha; omega)
        (fun a ha => by rw [← hP_eq] at ha; have := inMat_bounds (le_refl P) ha; omega)
        (fun a ha hC => by rw [← hP_eq] at ha hC; have := inMat_bounds (le_refl P) ha; have := inMat_bounds (le_refl P) hC; omega)
        (fun a ha hC => by rw [← hP_eq] at ha hC; have := inMat_bounds (le_refl P) ha; have := inMat_bounds (le_refl P) hC; omega)
        (fun a ha hW => by rw [← hP_eq] at ha hW; have := inMat_bounds (le_refl P) ha; omega)
        (fun a ha hW => by rw [← hP_eq] at ha hW; have := inMat_bounds (le_refl P) ha; omega)
        (fun a ha hW => by rw [← hP_eq] at ha hW; have := inMat_bounds (le_refl P) ha; omega)
        (by rw [← hP_eq]; omega) (by omega)
        hu4_b
        (hc.of_reg_eq (fun r hr => hu4_lt80 r (by omega)))
        ((hu4_lt80 R_SBASE (by decide)).trans hr.2.2.2.2.2.2.2)
        hu4_dep hu4_fr'
    have hlt80_st : ∀ r < 80, st'.reg r = st.reg r := fun r hr => (hlt80' r hr).trans (hu4_lt80 r hr)
    have hwhile : Eval M (.whileLT R_ZERO R_DEPTH strassenBody) u4 st' (tS + 2) :=
      hwS.finish (by rw [hlt80_st R_ZERO (by decide), hc.1, hdep']; omega)
    have hall : Eval M phase4StrassenStmt st st' (1 + (19 + (tS + 2))) :=
      Eval.ifLT_true (by rw [hc.1, hr.1]; exact hh_pos) (Eval.seq hinit hwhile)
    have hmem_lt2Q : ∀ a < matBase m + 2 * (P * P), st'.mem a = st.mem a := fun a ha => by
      have h1 := hout' a
        (fun hC => by rw [← hP_eq] at hC; have := inMat_bounds (le_refl P) hC; omega)
        (by rw [← hP_eq]; omega) (by omega)
      exact h1.trans (hu4_lt_sBase a (by omega))
    have ht_le : 1 + (19 + (tS + 2)) ≤ 600 * 7 ^ s + 30 := by
      have hsb_le := strassenBound_le s
      omega
    refine ⟨st', _, hall, by rw [if_pos hh_pos]; exact ht_le, hsb',
      hc.of_reg_eq (fun r hr => hlt80_st r (by omega)),
      hl.of_reg_eq (fun r hr => hlt80_st r (by omega)),
      hr.of_reg_eq (fun r _ hr => hlt80_st r (by omega)),
      hin.of_mem_eq_lt (fun a ha => hmem_lt2Q a (lt_of_lt_of_le ha (le_trans (degBase_le_matBase m) (by omega)))),
      hcsr.of_mem_eq_lt hE (fun a ha => hmem_lt2Q a (lt_of_lt_of_le ha (le_trans (markBase_le_matBase m) (by omega)))),
      hH.of_mem_eq_lt hmem_lt2Q,
      hlt80_st R_ACC (by decide),
      fun _ i hi j hj => by
        rw [← hP_eq] at hmat'
        rw [hmat' i hi j hj]
        apply matMul_congr _ _ i hi j hj
        · intro i' hi' j' hj'
          apply matView_congr_inMat _ i' hi' j' hj'
          intro a ha
          have ⟨_, ha2⟩ := inMat_bounds (le_refl P) ha
          exact (hu4_lt_sBase a (by omega)).trans (hmem_lt2Q a (by omega)).symm
        · intro i' hi' j' hj'
          apply matView_congr_inMat _ i' hi' j' hj'
          intro a ha
          have ⟨_, ha2⟩ := inMat_bounds (le_refl P) ha
          exact (hu4_lt_sBase a (by omega)).trans (hmem_lt2Q a (by omega)).symm⟩
  · refine ⟨st, 2, Eval.ifLT_false (by rw [hc.1, hr.1]; exact hh_pos) (Eval.nop st),
      by rw [if_neg hh_pos], hb, hc, hl, hr, hin, hcsr, hH, rfl, fun h => absurd h hh_pos⟩

/-! ### Phase 5: Sum Heavy-Heavy-Heavy Triangles from `C = L * R` -/

def phase5AddEdge : Stmt :=
  stmts [
    sBlock [
      .calc .add R_T3 R_HID R_U,
      .load R_T3 R_T3,
      .calc .add R_T4 R_HID R_W,
      .load R_T4 R_T4
    ],
    sBlock [
      .calc .mul R_T5 R_T3 R_P,
      .calc .add R_T5 R_T5 R_T4,
      .calc .add R_T1 R_CBASE R_T5,
      .load R_T1 R_T1
    ],
    sBlock [
      .calc .add R_T2 R_U R_W,
      .calc .rem R_T2 R_T2 R_TWO
    ],
    .ifLT R_T2 R_ONE (sAdd R_ACC R_ACC R_T1) (sSub R_ACC R_ACC R_T1)
  ]

def phase5Body : Stmt :=
  stmts [
    loadEdgeStmt,
    sBlock [
      .calc .add R_T1 R_DEG R_U,
      .load R_T1 R_T1,
      .calc .add R_T2 R_DEG R_W,
      .load R_T2 R_T2
    ],
    .ifLT R_DELTA R_T1 (.ifLT R_DELTA R_T2 phase5AddEdge .nop) .nop
  ]

def phase5HeavySumStmt : Stmt :=
  .ifLT R_ZERO R_H
    (stmts [sConst R_I 0, whileInc R_I R_M R_ONE phase5Body])
    .nop

lemma matMul_LR_eq_sum {M : ℕ} {E : List (ℕ × ℕ)} (hE : ValidEdges E) {Δ P : ℕ}
    {mem : ℕ → ℕ} (hH : HeavyMemOk M E Δ P mem) (hh_pos : 0 < heavyCount E Δ)
    {u w : ℕ} (hu : u < Vof E.length) (hw : w < Vof E.length)
    (hhu : Δ < degE E u) (hhw : Δ < degE E w) :
    matMul P (matView M mem (matBase E.length) P)
             (matView M mem (matBase E.length + P * P) P)
             (heavyId E Δ u) (heavyId E Δ w) =
      ((∑ b ∈ Finset.range (Vof E.length),
          if Δ < degE E b ∧ (u, b) ∈ E ∧ (b, w) ∈ E then (-1 : ℤ) ^ b else 0 : ℤ) : ZMod M) := by
  obtain ⟨_, hpos⟩ := hH
  obtain ⟨hleP, hL, hR, hPad⟩ := hpos hh_pos
  set m := E.length
  set V := Vof m
  set h := heavyCount E Δ
  have hiu_lt : heavyId E Δ u < h := heavyId_lt_heavyCount hu hhu
  have hiw_lt : heavyId E Δ w < h := heavyId_lt_heavyCount hw hhw
  unfold matMul
  have hsplit : ∑ k ∈ Finset.range P,
        matView M mem (matBase m) P (heavyId E Δ u) k *
        matView M mem (matBase m + P * P) P k (heavyId E Δ w) =
      ∑ k ∈ Finset.range h,
        matView M mem (matBase m) P (heavyId E Δ u) k *
        matView M mem (matBase m + P * P) P k (heavyId E Δ w) := by
    symm
    apply Finset.sum_subset (Finset.range_mono hleP)
    intro k hk hkn
    simp only [Finset.mem_range] at hk hkn
    have hzero := (hPad (heavyId E Δ u) (by omega) k hk (Or.inr (by omega))).1
    simp [matView, hzero]
  rw [hsplit]
  push_cast
  have hflt :
      ∑ b ∈ Finset.range V,
          (if Δ < degE E b ∧ (u, b) ∈ E ∧ (b, w) ∈ E then (-1 : ZMod M) ^ b else 0) =
      ∑ b ∈ (Finset.range V).filter (fun b => Δ < degE E b),
          if (u, b) ∈ E ∧ (b, w) ∈ E then (-1 : ZMod M) ^ b else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h1 : Δ < degE E b <;> simp [h1]
  rw [hflt]
  symm
  refine Finset.sum_bij (fun b _ => heavyId E Δ b) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    exact Finset.mem_range.mpr (heavyId_lt_heavyCount hb.1 hb.2)
  · intro b1 hb1 b2 hb2 heq
    simp only [Finset.mem_filter, Finset.mem_range] at hb1 hb2
    exact heavyId_inj hb1.2 hb2.2 heq
  · intro k hk
    simp only [Finset.mem_range] at hk
    have hex : ∃ b < V, Δ < degE E b ∧ heavyId E Δ b = k := by
      suffices ∀ n, k < heavyId E Δ n → ∃ b < n, Δ < degE E b ∧ heavyId E Δ b = k from
        this V hk
      intro n
      induction n with
      | zero => simp [heavyId]
      | succ n ih =>
          intro hkn
          rw [heavyId_succ] at hkn
          by_cases hn : Δ < degE E n
          · simp only [hn, ↓reduceIte] at hkn
            by_cases heq : k = heavyId E Δ n
            · exact ⟨n, Nat.lt_succ_self n, hn, heq.symm⟩
            · obtain ⟨b, hbn, hbh, hbk⟩ := ih (by omega)
              exact ⟨b, Nat.lt_succ_of_lt hbn, hbh, hbk⟩
          · simp only [hn, ↓reduceIte, add_zero] at hkn
            obtain ⟨b, hbn, hbh, hbk⟩ := ih hkn
            exact ⟨b, Nat.lt_succ_of_lt hbn, hbh, hbk⟩
    obtain ⟨b, hbV, hbh, hbk⟩ := hex
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbV, hbh⟩, hbk⟩
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    have hLb : mem (matBase m + heavyId E Δ u * P + heavyId E Δ b) = if (u, b) ∈ E then 1 else 0 :=
      hL u hu b hb.1 hhu hb.2
    have hRb : (mem (matBase m + P * P + heavyId E Δ b * P + heavyId E Δ w) : ZMod M) =
        if (b, w) ∈ E then (-1 : ZMod M) ^ b else 0 :=
      hR b hb.1 w hw hb.2 hhw
    simp only [matView, hLb, hRb]
    by_cases h1 : (u, b) ∈ E <;> by_cases h2 : (b, w) ∈ E <;> simp [h1, h2]

lemma eval_phase5HeavySum {M n : ℕ} {E : List (ℕ × ℕ)} (hE : ValidEdges E) {Δ P : ℕ}
    (hM : 1000 * (E.length + 1) ^ 2 + 1000 < M)
    {st : State} (hb : StateBounded M st)
    (hc : ConstsOk M st) (hl : LayoutOk E Δ st)
    (hr : HeavyRegsOk E.length (heavyCount E Δ) P st)
    (hin : InputMemOk n E st.mem) (hcsr : CSROk E st.mem)
    (hH : HeavyMemOk M E Δ P st.mem)
    (hC : 0 < heavyCount E Δ → ∀ i < P, ∀ j < P,
      matView M st.mem (matBase E.length + 2 * (P * P)) P i j =
        matMul P (matView M st.mem (matBase E.length) P)
                 (matView M st.mem (matBase E.length + P * P) P) i j) :
    ∃ st' t, Eval M phase5HeavySumStmt st st' t ∧
      t ≤ 40 * E.length + 20 ∧
      ConstsOk M st' ∧
      (st'.reg R_ACC : ZMod M) = (st.reg R_ACC : ZMod M) + (sumHHH E Δ : ZMod M) ∧
      StateBounded M st' := by
  set m := E.length
  set V := Vof m
  set h := heavyCount E Δ
  have hMlin : 100 * m + 100 < M := by nlinarith only [hM]
  by_cases hh_pos : 0 < h
  · obtain ⟨hleP, _, _, _⟩ := hH.2 hh_pos
    have hM_pos : 0 < M := by omega
    have hsb : matBase m + 6 * (P * P) < M := by
      have h1 := hb.1 R_SBASE
      rwa [hr.2.2.2.2.2.2.2] at h1
    have hP_pos : 0 < P := by omega
    have hP_lt : P ≤ P * P := Nat.le_mul_self P
    have hi0 := Eval.const (M := M) R_I 0 st
    set st1 : State := { st with reg := Function.update st.reg R_I (0 % M) }
    have hst1_lt : ∀ r < 30, st1.reg r = st.reg r :=
      fun r hr => Eval.reg_unchanged_lt hi0 (by decide) hr
    have hst1_b : StateBounded M st1 := hi0.stateBounded hM_pos hb
    have hacc_init : (st1.reg R_ACC : ZMod M) = (st.reg R_ACC : ZMod M) := by
      rw [hst1_lt R_ACC (by decide)]
    -- Partial sum over E.take i
    let partHHH (i : ℕ) : ℤ :=
      ((E.take i).map (fun e =>
        if Δ < degE E e.1 ∧ Δ < degE E e.2 then
          (-1 : ℤ) ^ (e.1 + e.2) *
            ∑ b ∈ Finset.range V,
              if Δ < degE E b ∧ (e.1, b) ∈ E ∧ (b, e.2) ∈ E then (-1 : ℤ) ^ b else 0
        else 0)).sum
    have hpart_succ : ∀ i (hi : i < m),
        partHHH (i + 1) = partHHH i +
          if Δ < degE E E[i].1 ∧ Δ < degE E E[i].2 then
            (-1 : ℤ) ^ (E[i].1 + E[i].2) *
              ∑ b ∈ Finset.range V,
                if Δ < degE E b ∧ (E[i].1, b) ∈ E ∧ (b, E[i].2) ∈ E then (-1 : ℤ) ^ b else 0
          else 0 := by
      intro i hi
      have htake : E.take (i + 1) = E.take i ++ [E[i]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
      dsimp only [partHHH]
      rw [htake, List.map_append, List.sum_append]
      simp
    have hpart_end : partHHH m = sumHHH E Δ := by
      simp only [partHHH, m, List.take_length, sumHHH, V, Vof]
      exact (List.sum_toFinset _ hE.1).symm
    let Inv5 (i : ℕ) (s : State) : Prop :=
      StateBounded M s ∧ ConstsOk M s ∧ LayoutOk E Δ s ∧ HeavyRegsOk m h P s ∧
      s.mem = st.mem ∧
      (s.reg R_ACC : ZMod M) = (st.reg R_ACC : ZMod M) + (partHHH i : ZMod M)
    have hp5_res := eval_whileInc (M := M) (idx := R_I) (stop := R_M) (rOne := R_ONE)
      (body := phase5Body) Inv5 (fun _ => 28) (by decide) (by decide) (by
        intro i s ⟨sb, sc, sl, shr, smem, sacc⟩ si sone hilt _
        have him : i < m := by rw [sl.1] at hilt; exact hilt
        have he_mem := hE.2 E[i] (List.getElem_mem him)
        set u := E[i].1
        set w := E[i].2
        have huV : u < V := by simp only [V, Vof]; omega
        have hwV : w < V := by simp only [V, Vof]; omega
        obtain ⟨s1, he1, hs1_u, hs1_w, hs1_mem, hs1_reg⟩ :=
          eval_loadEdge (M := M) him (by omega) (by rwa [smem]) sc.2.1 sc.2.2.1 si
        change s1.reg R_U = u at hs1_u
        change s1.reg R_W = w at hs1_w
        have hbdeg := eval_sBlock (M := M)
          [.calc .add R_T1 R_DEG R_U, .load R_T1 R_T1, .calc .add R_T2 R_DEG R_W, .load R_T2 R_T2]
          (by decide) s1
        set s2 := runStraight M
          [.calc .add R_T1 R_DEG R_U, .load R_T1 R_T1, .calc .add R_T2 R_DEG R_W, .load R_T2 R_T2] s1
        have hs2_lt34 : ∀ r < 34, s2.reg r = s1.reg r :=
          fun r hr => Eval.reg_unchanged_lt hbdeg (by decide) hr
        have hs2_lt32 : ∀ r < 32, s2.reg r = s.reg r :=
          fun r hr => (hs2_lt34 r (by omega)).trans (hs1_reg r hr)
        have hs2_mem : s2.mem = st.mem :=
          ((Eval.mem_unchanged hbdeg (by decide)).trans hs1_mem).trans smem
        have ha_du : wordOp M .add (degBase m) u = degBase m + u :=
          wordOp_add_eq (by simp only [degBase, V, Vof] at *; omega)
        have ha_dw : wordOp M .add (degBase m) w = degBase m + w :=
          wordOp_add_eq (by simp only [degBase, V, Vof] at *; omega)
        have hs1_deg : s1.reg R_DEG = degBase m := (hs1_reg R_DEG (by decide)).trans sl.2.2.2.1
        have hmem_du : st.mem (degBase m + u) = degE E u := hcsr.1 u huV
        have hmem_dw : st.mem (degBase m + w) = degE E w := hcsr.1 w hwV
        have hs2_t1 : s2.reg R_T1 = degE E u := by
          simp [s2, runStraight, hs1_deg, hs1_u, ha_du, hs1_mem, smem, hmem_du]
        have hs2_t2 : s2.reg R_T2 = degE E w := by
          simp [s2, runStraight, hs1_deg, hs1_w, ha_dw, hs1_mem, smem, hmem_dw]
        have hs2_del : s2.reg R_DELTA = Δ := (hs2_lt32 R_DELTA (by decide)).trans sl.2.2.2.2.2.2.2.2.2.2
        by_cases hhu : Δ < degE E u
        · by_cases hhw : Δ < degE E w
          · have hiu_lt : heavyId E Δ u < h := heavyId_lt_heavyCount huV hhu
            have hiw_lt : heavyId E Δ w < h := heavyId_lt_heavyCount hwV hhw
            set iu := heavyId E Δ u
            set iw := heavyId E Δ w
            have hidx_lt : iu * P + iw < P * P := by
              calc iu * P + iw < iu * P + P := by omega
              _ = (iu + 1) * P := by ring
              _ ≤ P * P := Nat.mul_le_mul_right P (by omega)
            have hw1 := eval_sBlock (M := M)
              [.calc .add R_T3 R_HID R_U, .load R_T3 R_T3, .calc .add R_T4 R_HID R_W, .load R_T4 R_T4]
              (by decide) s2
            set s3 := runStraight M
              [.calc .add R_T3 R_HID R_U, .load R_T3 R_T3, .calc .add R_T4 R_HID R_W, .load R_T4 R_T4] s2
            have hs3_lt34 : ∀ r < 34, s3.reg r = s2.reg r :=
              fun r hr => Eval.reg_unchanged_lt hw1 (by decide) hr
            have hs3_mem : s3.mem = st.mem := (Eval.mem_unchanged hw1 (by decide)).trans hs2_mem
            have hs2_hid : s2.reg R_HID = hidBase m := (hs2_lt32 R_HID (by decide)).trans sl.2.2.2.2.2.2.2.2.1
            have hs2_u : s2.reg R_U = u := (hs2_lt34 R_U (by decide)).trans hs1_u
            have hs2_w : s2.reg R_W = w := (hs2_lt34 R_W (by decide)).trans hs1_w
            have ha_hu : wordOp M .add (hidBase m) u = hidBase m + u :=
              wordOp_add_eq (by simp only [hidBase, markBase, adjBase, curBase, offBase, degBase, V, Vof] at *; omega)
            have ha_hw : wordOp M .add (hidBase m) w = hidBase m + w :=
              wordOp_add_eq (by simp only [hidBase, markBase, adjBase, curBase, offBase, degBase, V, Vof] at *; omega)
            have hmem_hu : st.mem (hidBase m + u) = iu := hH.1 u huV hhu
            have hmem_hw : st.mem (hidBase m + w) = iw := hH.1 w hwV hhw
            have hs3_t3 : s3.reg R_T3 = iu := by
              simp [s3, runStraight, hs2_hid, hs2_u, ha_hu, hs2_mem, hmem_hu]
            have hs3_t4 : s3.reg R_T4 = iw := by
              simp [s3, runStraight, hs2_hid, hs2_w, ha_hw, hs2_mem, hmem_hw]
            have hw2 := eval_sBlock (M := M)
              [.calc .mul R_T5 R_T3 R_P, .calc .add R_T5 R_T5 R_T4,
               .calc .add R_T1 R_CBASE R_T5, .load R_T1 R_T1] (by decide) s3
            set s4 := runStraight M
              [.calc .mul R_T5 R_T3 R_P, .calc .add R_T5 R_T5 R_T4,
               .calc .add R_T1 R_CBASE R_T5, .load R_T1 R_T1] s3
            have hs4_lt34 : ∀ r < 34, s4.reg r = s3.reg r :=
              fun r hr => Eval.reg_unchanged_lt hw2 (by decide) hr
            have hs4_mem : s4.mem = st.mem := (Eval.mem_unchanged hw2 (by decide)).trans hs3_mem
            have hs3_P : s3.reg R_P = P := (hs3_lt34 R_P (by decide)).trans ((hs2_lt32 R_P (by decide)).trans shr.2.1)
            have hs3_C : s3.reg R_CBASE = matBase m + 2 * (P * P) :=
              (hs3_lt34 R_CBASE (by decide)).trans ((hs2_lt32 R_CBASE (by decide)).trans shr.2.2.2.2.2.1)
            have hmul_p : wordOp M .mul iu P = iu * P := wordOp_mul_eq (by omega)
            have hadd_idx : wordOp M .add (iu * P) iw = iu * P + iw := wordOp_add_eq (by omega)
            have hadd_C : wordOp M .add (matBase m + 2 * (P * P)) (iu * P + iw) =
                matBase m + 2 * (P * P) + iu * P + iw := by
              rw [wordOp_add_eq (by omega)]; omega
            set cVal := st.mem (matBase m + 2 * (P * P) + iu * P + iw)
            have hs4_t1 : s4.reg R_T1 = cVal := by
              simp [s4, runStraight, hs3_t3, hs3_t4, hs3_P, hs3_C, hs3_mem, hmul_p, hadd_idx, hadd_C, cVal]
            have hw3 := eval_sBlock (M := M)
              [.calc .add R_T2 R_U R_W, .calc .rem R_T2 R_T2 R_TWO] (by decide) s4
            set s5 := runStraight M [.calc .add R_T2 R_U R_W, .calc .rem R_T2 R_T2 R_TWO] s4
            have hs5_lt34 : ∀ r < 34, s5.reg r = s4.reg r :=
              fun r hr => Eval.reg_unchanged_lt hw3 (by decide) hr
            have hs5_mem : s5.mem = st.mem := (Eval.mem_unchanged hw3 (by decide)).trans hs4_mem
            have hs5_t1 : s5.reg R_T1 = cVal := (Eval.reg_unchanged hw3 (by decide)).trans hs4_t1
            have hs4_u : s4.reg R_U = u := (hs4_lt34 R_U (by decide)).trans ((hs3_lt34 R_U (by decide)).trans hs2_u)
            have hs4_w : s4.reg R_W = w := (hs4_lt34 R_W (by decide)).trans ((hs3_lt34 R_W (by decide)).trans hs2_w)
            have hs4_2 : s4.reg R_TWO = 2 :=
              (hs4_lt34 R_TWO (by decide)).trans ((hs3_lt34 R_TWO (by decide)).trans ((hs2_lt32 R_TWO (by decide)).trans sc.2.2.1))
            have hadd_uw : wordOp M .add u w = u + w := wordOp_add_eq (by simp only [V, Vof] at *; omega)
            have hs5_t2 : s5.reg R_T2 = (u + w) % 2 := by
              simp [s5, runStraight, hs4_u, hs4_w, hs4_2, wordOp,
                Nat.mod_eq_of_lt (by simp only [V, Vof] at *; omega : u + w < M)]
            have hs5_1 : s5.reg R_ONE = 1 :=
              (hs5_lt34 R_ONE (by decide)).trans ((hs4_lt34 R_ONE (by decide)).trans ((hs3_lt34 R_ONE (by decide)).trans ((hs2_lt32 R_ONE (by decide)).trans sc.2.1)))
            have hs5_acc : s5.reg R_ACC = s.reg R_ACC :=
              (hs5_lt34 R_ACC (by decide)).trans ((hs4_lt34 R_ACC (by decide)).trans ((hs3_lt34 R_ACC (by decide)).trans (hs2_lt32 R_ACC (by decide))))
            have hcVal_lt : cVal ≤ M := le_of_lt (hb.2 _)
            have hcVal_eq : (cVal : ZMod M) =
                ((∑ b ∈ Finset.range V,
                    if Δ < degE E b ∧ (u, b) ∈ E ∧ (b, w) ∈ E then (-1 : ℤ) ^ b else 0 : ℤ) : ZMod M) := by
              have h1 := hC hh_pos iu (by omega) iw (by omega)
              have h2 := matMul_LR_eq_sum hE hH hh_pos huV hwV hhu hhw
              simpa [matView, cVal, iu, iw, m, V] using h1.trans h2
            have hupd : ∃ s6 t6, Eval M (.ifLT R_T2 R_ONE (sAdd R_ACC R_ACC R_T1) (sSub R_ACC R_ACC R_T1)) s5 s6 t6 ∧
                t6 ≤ 3 ∧ s6.mem = st.mem ∧
                (∀ r, r ≠ R_ACC → s6.reg r = s5.reg r) ∧
                (s6.reg R_ACC : ZMod M) = (s.reg R_ACC : ZMod M) + (-1 : ZMod M) ^ (u + w) * (cVal : ZMod M) := by
              by_cases hpar : (u + w) % 2 < 1
              · have heven : Even (u + w) := Nat.even_iff.mpr (by omega)
                have hadd := Eval.binop (M := M) .add R_ACC R_ACC R_T1 s5
                refine ⟨_, 1 + 1, Eval.ifLT_true (by rw [hs5_t2, hs5_1]; exact hpar) hadd,
                  by omega, hs5_mem, fun r hr => by simp [Function.update_of_ne hr], ?_⟩
                simp [hs5_acc, hs5_t1, wordOp_add_zmod, Even.neg_one_pow heven]
              · have hodd : Odd (u + w) := Nat.odd_iff.mpr (by omega)
                have hsub := Eval.binop (M := M) .sub R_ACC R_ACC R_T1 s5
                refine ⟨_, 1 + 1 + 1, Eval.ifLT_false (by rw [hs5_t2, hs5_1]; exact hpar) hsub,
                  by omega, hs5_mem, fun r hr => by simp [Function.update_of_ne hr], ?_⟩
                simp [hs5_acc, hs5_t1, wordOp_sub_zmod hcVal_lt, Odd.neg_one_pow hodd, sub_eq_add_neg]
            obtain ⟨s6, t6, hw4, ht6, hs6_mem, hs6_fr, hs6_acc⟩ := hupd
            have haddE : Eval M phase5AddEdge s2 s6 (4 + (4 + (2 + t6))) :=
              Eval.seq hw1 (Eval.seq hw2 (Eval.seq hw3 hw4))
            have hbody : Eval M phase5Body s s6 (5 + (4 + (1 + (1 + (4 + (4 + (2 + t6))))))) :=
              Eval.seq he1 (Eval.seq hbdeg
                (Eval.ifLT_true (by rw [hs2_del, hs2_t1]; exact hhu)
                  (Eval.ifLT_true (by rw [hs2_del, hs2_t2]; exact hhw) haddE)))
            have hs6_lt32_ne : ∀ r < 32, r ≠ R_ACC → s6.reg r = s.reg r := by
              intro r hr hne
              rw [hs6_fr r hne, hs5_lt34 r (by omega), hs4_lt34 r (by omega), hs3_lt34 r (by omega), hs2_lt32 r hr]
            refine ⟨s6, _, hbody, by omega,
              (hs6_lt32_ne R_I (by decide) (by decide)).trans si,
              hs6_lt32_ne R_M (by decide) (by decide),
              (hs6_lt32_ne R_ONE (by decide) (by decide)).trans sone, ?_⟩
            have hsb6 : StateBounded M s6 := hbody.stateBounded hM_pos sb
            refine ⟨⟨fun r => by
                by_cases hr : r = R_I
                · subst hr; simp [show i + 1 < M by omega]
                · simp [Function.update_of_ne hr, hsb6.1], hsb6.2⟩,
              sc.of_reg_eq (fun r hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs6_lt32_ne r (by omega) (by dsimp only [R_ACC]; omega)]),
              sl.of_reg_eq (fun r hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs6_lt32_ne r (by omega) (by dsimp only [R_ACC]; omega)]),
              shr.of_reg_eq (fun r hr1 hr2 => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs6_lt32_ne r (by omega) (by dsimp only [R_ACC]; omega)]),
              hs6_mem, ?_⟩
            simp only [Function.update_of_ne (by decide : R_ACC ≠ R_I)]
            rw [hs6_acc, sacc, hcVal_eq, hpart_succ i him, if_pos ⟨hhu, hhw⟩]
            push_cast
            ring
          · have hbody : Eval M phase5Body s s2 (5 + (4 + (1 + (1 + 0 + 1)))) :=
              Eval.seq he1 (Eval.seq hbdeg
                (Eval.ifLT_true (by rw [hs2_del, hs2_t1]; exact hhu)
                  (Eval.ifLT_false (by rw [hs2_del, hs2_t2]; exact hhw) (Eval.nop s2))))
            have hsb2 : StateBounded M s2 := hbody.stateBounded hM_pos sb
            refine ⟨s2, _, hbody, by omega, (hs2_lt32 R_I (by decide)).trans si,
              hs2_lt32 R_M (by decide), (hs2_lt32 R_ONE (by decide)).trans sone, ?_⟩
            refine ⟨⟨fun r => by
                by_cases hr : r = R_I
                · subst hr; simp [show i + 1 < M by omega]
                · simp [Function.update_of_ne hr, hsb2.1], hsb2.2⟩,
              sc.of_reg_eq (fun r hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs2_lt32 r (by omega)]),
              sl.of_reg_eq (fun r hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs2_lt32 r (by omega)]),
              shr.of_reg_eq (fun r _ hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs2_lt32 r (by omega)]),
              hs2_mem, ?_⟩
            simp only [Function.update_of_ne (by decide : R_ACC ≠ R_I), hs2_lt32 R_ACC (by decide)]
            rw [sacc, hpart_succ i him, if_neg (by tauto), add_zero]
        · have hbody : Eval M phase5Body s s2 (5 + (4 + (1 + 0 + 1))) :=
            Eval.seq he1 (Eval.seq hbdeg
              (Eval.ifLT_false (by rw [hs2_del, hs2_t1]; exact hhu) (Eval.nop s2)))
          have hsb2 : StateBounded M s2 := hbody.stateBounded hM_pos sb
          refine ⟨s2, _, hbody, by omega, (hs2_lt32 R_I (by decide)).trans si,
            hs2_lt32 R_M (by decide), (hs2_lt32 R_ONE (by decide)).trans sone, ?_⟩
          refine ⟨⟨fun r => by
              by_cases hr : r = R_I
              · subst hr; simp [show i + 1 < M by omega]
              · simp [Function.update_of_ne hr, hsb2.1], hsb2.2⟩,
            sc.of_reg_eq (fun r hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs2_lt32 r (by omega)]),
            sl.of_reg_eq (fun r hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs2_lt32 r (by omega)]),
            shr.of_reg_eq (fun r _ hr => by simp [Function.update_of_ne (show r ≠ R_I by dsimp only [R_I]; omega), hs2_lt32 r (by omega)]),
            hs2_mem, ?_⟩
          simp only [Function.update_of_ne (by decide : R_ACC ≠ R_I), hs2_lt32 R_ACC (by decide)]
          rw [sacc, hpart_succ i him, if_neg (by tauto), add_zero])
      (lo := 0) (hi := m) (st := st1) (Nat.zero_le _) (by omega)
      (by simp [st1]) ((hst1_lt R_M (by decide)).trans hl.1) ((hst1_lt R_ONE (by decide)).trans hc.2.1)
      ⟨hst1_b, hc.of_reg_eq (fun r hr => hst1_lt r (by omega)),
       hl.of_reg_eq (fun r hr => hst1_lt r (by omega)),
       ⟨(hst1_lt _ (by decide)).trans hr.1, (hst1_lt _ (by decide)).trans hr.2.1,
        (hst1_lt _ (by decide)).trans hr.2.2.1, (hst1_lt _ (by decide)).trans hr.2.2.2.1,
        (hst1_lt _ (by decide)).trans hr.2.2.2.2.1, (hst1_lt _ (by decide)).trans hr.2.2.2.2.2.1,
        (hst1_lt _ (by decide)).trans hr.2.2.2.2.2.2.1, (hst1_lt _ (by decide)).trans hr.2.2.2.2.2.2.2⟩,
       rfl, by simp [partHHH, hacc_init]⟩
    obtain ⟨st2, t5, hev5, ht5, _, _, _, ⟨sb2, c2, _, _, _, sacc2⟩⟩ := hp5_res
    have hsum5 : ∑ _i ∈ Finset.Ico 0 m, (28 + 3) = 31 * m := by simp; ring
    rw [hsum5] at ht5
    rw [hpart_end] at sacc2
    refine ⟨st2, 1 + (1 + t5),
      Eval.ifLT_true (by rw [hc.1, hr.1]; exact hh_pos) (Eval.seq hi0 hev5),
      by omega, c2, sacc2, sb2⟩
  · -- h = 0: sumHHH = 0!
    have hzero_sum : sumHHH E Δ = 0 := by
      unfold sumHHH
      apply Finset.sum_eq_zero
      intro e he
      have heV := hE.2 e (List.mem_toFinset.mp he)
      have hnot : ¬ (Δ < degE E e.1) := by
        intro h1
        have hlt := heavyId_lt_heavyCount (show e.1 < 4 * E.length + 2 by omega) h1
        omega
      simp [hnot]
    refine ⟨st, 2, Eval.ifLT_false (by rw [hc.1, hr.1]; exact hh_pos) (Eval.nop st),
      by omega, hc, by simp [hzero_sum], hb⟩

/-! ### Phase 6: Final Modular Sign Check -> `reg 0 = (targetSum E).toNat` -/

def phase6FinalizeStmt : Stmt :=
  .ifLT R_HALFM R_ACC (sConst R_OUT 0) (sAdd R_OUT R_ACC R_ZERO)

lemma eval_phase6Finalize {M : ℕ} {E : List (ℕ × ℕ)} {T : ℤ}
    (hT_abs : |T| ≤ (E.length : ℤ) ^ 2)
    (hM : 1000 * (E.length + 1) ^ 2 + 1000 < M)
    {st : State} (hb : StateBounded M st) (hc : ConstsOk M st)
    (hacc : (st.reg R_ACC : ZMod M) = (T : ZMod M)) :
    ∃ st' t, Eval M phase6FinalizeStmt st st' t ∧
      t ≤ 3 ∧ st'.reg R_OUT = T.toNat := by
  have hM_pos : 0 < M := by nlinarith only [hM]
  letI : NeZero M := ⟨Nat.ne_of_gt hM_pos⟩
  have hacc_lt : st.reg R_ACC < M := hb.1 R_ACC
  have h2m2 : 2 * E.length ^ 2 + 2 < M := by nlinarith only [hM]
  by_cases hT_nonneg : 0 ≤ T
  · lift T to ℕ using hT_nonneg
    have hT_le : T ≤ E.length ^ 2 := by exact_mod_cast (abs_of_nonneg (Int.natCast_nonneg T) ▸ hT_abs)
    have hT_ltM : T < M := by omega
    have heq : st.reg R_ACC = T := by
      have h1 : ((st.reg R_ACC : ℕ) : ZMod M).val = ((T : ℕ) : ZMod M).val := by
        simpa using congrArg ZMod.val hacc
      rw [ZMod.val_natCast_of_lt hacc_lt, ZMod.val_natCast_of_lt hT_ltM] at h1
      exact h1
    have hnot_gt : ¬ ((M - 1) / 2 < st.reg R_ACC) := by omega
    have hadd := Eval.binop (M := M) .add R_OUT R_ACC R_ZERO st
    refine ⟨_, 1 + 1 + 1, Eval.ifLT_false (by rw [hc.2.2.2.2.2.2.2.2]; exact hnot_gt) hadd,
      by omega, ?_⟩
    simp [hc.1, heq, wordOp_add_eq (by omega : T + 0 < M)]
  · have hT_neg : T < 0 := by omega
    set k : ℕ := (-T).toNat
    have hTk : T = -(k : ℤ) := by omega
    have hk_pos : 1 ≤ k := by omega
    have hk_le : k ≤ E.length ^ 2 := by
      have habs : |T| = (k : ℤ) := by rw [hTk, abs_neg, abs_of_nonneg (Int.natCast_nonneg k)]
      exact_mod_cast (habs ▸ hT_abs)
    have hMk_lt : M - k < M := by omega
    have hMk_zmod : ((M - k : ℕ) : ZMod M) = (T : ZMod M) := by
      rw [hTk, Int.cast_neg, Int.cast_natCast]
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
    have heq : st.reg R_ACC = M - k := by
      have h1 : ((st.reg R_ACC : ℕ) : ZMod M).val = ((M - k : ℕ) : ZMod M).val := by
        rw [hacc, ← hMk_zmod]
      rw [ZMod.val_natCast_of_lt hacc_lt, ZMod.val_natCast_of_lt hMk_lt] at h1
      exact h1
    have hgt : (M - 1) / 2 < st.reg R_ACC := by omega
    have hconst := Eval.const (M := M) R_OUT 0 st
    refine ⟨_, 1 + 1, Eval.ifLT_true (by rw [hc.2.2.2.2.2.2.2.2]; exact hgt) hconst,
      by omega, ?_⟩
    have htoNat : T.toNat = 0 := Int.toNat_of_nonpos (le_of_lt hT_neg)
    simp [htoNat]

/-! ## Section 5: Main Program, Exponent Ledger, Modulus Bound, and `OMA.solution` -/

def mainStmt : Stmt :=
  stmts [
    phase0InitStmt,
    .ifLT R_ZERO R_M
      (stmts [
        phase0LayoutStmt,
        phase0DeltaStmt,
        phase1CSRStmt,
        phase2HeavyStmt,
        phase3LightStmt,
        phase4StrassenStmt,
        phase5HeavySumStmt,
        phase6FinalizeStmt
      ])
      (sConst R_OUT 0)
  ]

def mainProg : List Instr := compile 0 mainStmt ++ [.halt]

lemma modulus_large_enough (B n m : ℕ) (hm : m ^ 100 ≤ B * (n + 2) ^ 201) :
    let M := 2 ^ ((2 * B + 30) * ((n + 2).log2 + 1))
    1000 * (m + 1) ^ 2 + 1000 < M ∧ n < M := by
  intro M
  set L := (n + 2).log2 + 1
  have hn_lt : n + 2 < 2 ^ L := (Nat.log2_lt (by omega : n + 2 ≠ 0)).mp (Nat.lt_succ_self _)
  have hL_ge2 : 2 ≤ L := by
    have hlog : 1 ≤ (n + 2).log2 := by
      rw [Nat.le_log2 (by omega)]
      omega
    omega
  have hm_le : m ≤ (B + 1) * (n + 2) ^ 3 := by
    rw [← Nat.pow_le_pow_iff_left (show 100 ≠ 0 by omega)]
    calc m ^ 100 ≤ B * (n + 2) ^ 201 := hm
      _ ≤ (B + 1) * (n + 2) ^ 201 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (B + 1) ^ 100 * (n + 2) ^ 201 :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) (B + 1))
      _ ≤ (B + 1) ^ 100 * (n + 2) ^ 300 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      _ = ((B + 1) * (n + 2) ^ 3) ^ 100 := by rw [mul_pow, ← pow_mul]
  have hm1_sq : (m + 1) ^ 2 ≤ (B + 2) ^ 2 * (n + 2) ^ 6 := by
    have h1 : m + 1 ≤ (B + 2) * (n + 2) ^ 3 := by
      have hpos : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 (n + 2) (by omega)
      nlinarith only [hm_le, hpos]
    calc (m + 1) ^ 2 ≤ ((B + 2) * (n + 2) ^ 3) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (B + 2) ^ 2 * (n + 2) ^ 6 := by rw [mul_pow, ← pow_mul]
  have hB2 : (B + 2) ^ 2 < 4 ^ (B + 2) := by
    have hlt : B + 2 < 2 ^ (B + 2) := Nat.lt_two_pow_self
    calc (B + 2) ^ 2 < (2 ^ (B + 2)) ^ 2 := Nat.pow_lt_pow_left hlt (by omega)
      _ = (2 ^ 2) ^ (B + 2) := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 4 ^ (B + 2) := by norm_num
  have h2000 : 2000 * (B + 2) ^ 2 < 4 ^ (2 * B + 24) := by
    calc 2000 * (B + 2) ^ 2 < 4 ^ 6 * 4 ^ (B + 2) := by
          have : 2000 < 4 ^ 6 := by decide
          nlinarith only [this, hB2]
      _ = 4 ^ (B + 8) := by rw [← pow_add]; congr 1; omega
      _ ≤ 4 ^ (2 * B + 24) := Nat.pow_le_pow_right (by omega) (by omega)
  have hM_ge : 4 ^ (2 * B + 24) * (n + 2) ^ 6 ≤ M := by
    have hpow6 : (n + 2) ^ 6 ≤ 2 ^ (6 * L) := by
      calc (n + 2) ^ 6 ≤ (2 ^ L) ^ 6 := Nat.pow_le_pow_left (le_of_lt hn_lt) 6
        _ = 2 ^ (6 * L) := by rw [← pow_mul, mul_comm]
    have hexp : 2 * (2 * B + 24) + 6 * L ≤ (2 * B + 30) * L := by
      nlinarith only [hL_ge2]
    calc 4 ^ (2 * B + 24) * (n + 2) ^ 6
        = (2 ^ 2) ^ (2 * B + 24) * (n + 2) ^ 6 := by norm_num
      _ = 2 ^ (2 * (2 * B + 24)) * (n + 2) ^ 6 := by rw [← pow_mul]
      _ ≤ 2 ^ (2 * (2 * B + 24)) * 2 ^ (6 * L) := Nat.mul_le_mul_left _ hpow6
      _ = 2 ^ (2 * (2 * B + 24) + 6 * L) := by rw [← pow_add]
      _ ≤ 2 ^ ((2 * B + 30) * L) := Nat.pow_le_pow_right (by omega) hexp
  have h1000 : 1000 * (m + 1) ^ 2 + 1000 < 4 ^ (2 * B + 24) * (n + 2) ^ 6 := by
    have hn6 : 1 ≤ (n + 2) ^ 6 := Nat.one_le_pow 6 (n + 2) (by omega)
    have hB_pos : 1 ≤ (B + 2) ^ 2 := by nlinarith
    have h1 : 1000 * (m + 1) ^ 2 + 1000 ≤ 2000 * (B + 2) ^ 2 * (n + 2) ^ 6 := by
      nlinarith only [hm1_sq, hn6, hB_pos]
    have h2 : 2000 * (B + 2) ^ 2 * (n + 2) ^ 6 < 4 ^ (2 * B + 24) * (n + 2) ^ 6 :=
      Nat.mul_lt_mul_of_pos_right h2000 (by omega)
    omega
  refine ⟨by omega, ?_⟩
  have h1 : n < (n + 2) ^ 6 := by
    have : n + 2 ≤ (n + 2) ^ 6 := Nat.le_self_pow (by omega) (n + 2)
    omega
  have h4p : 1 ≤ 4 ^ (2 * B + 24) := Nat.one_le_pow _ 4 (by omega)
  nlinarith only [h1, h4p, hM_ge]

lemma light_exponent_bound {B n m r : ℕ}
    (hr2 : 2 ^ r ≤ 2 * m) (hm : m ^ 100 ≤ B * (n + 2) ^ 201) :
    (m * 2 ^ ((12 * r) / 25)) ^ 100 ≤ 2 ^ 48 * (B + 1) ^ 2 * (n + 2) ^ 299 := by
  set k := (12 * r) / 25
  have hk25 : 25 * k ≤ 12 * r := Nat.mul_div_le (12 * r) 25
  have hΔ25 : (2 ^ k) ^ 25 ≤ 2 ^ 12 * m ^ 12 := by
    calc (2 ^ k) ^ 25 = 2 ^ (25 * k) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (12 * r) := Nat.pow_le_pow_right (by omega) hk25
      _ = (2 ^ r) ^ 12 := by rw [← pow_mul, mul_comm]
      _ ≤ (2 * m) ^ 12 := Nat.pow_le_pow_left hr2 12
      _ = 2 ^ 12 * m ^ 12 := by rw [mul_pow]
  have hΔ100 : (2 ^ k) ^ 100 ≤ 2 ^ 48 * m ^ 48 := by
    calc (2 ^ k) ^ 100 = ((2 ^ k) ^ 25) ^ 4 := by rw [← pow_mul (2 ^ k) 25 4]
      _ ≤ (2 ^ 12 * m ^ 12) ^ 4 := Nat.pow_le_pow_left hΔ25 4
      _ = 2 ^ 48 * m ^ 48 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have hm148 : m ^ 148 ≤ (B + 1) ^ 2 * (n + 2) ^ 299 := by
    rw [← Nat.pow_le_pow_iff_left (show 100 ≠ 0 by omega)]
    calc (m ^ 148) ^ 100 = (m ^ 100) ^ 148 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (B * (n + 2) ^ 201) ^ 148 := Nat.pow_le_pow_left hm 148
      _ = B ^ 148 * (n + 2) ^ 29748 := by rw [mul_pow, ← pow_mul]
      _ ≤ (B + 1) ^ 148 * (n + 2) ^ 29748 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 148)
      _ ≤ (B + 1) ^ 200 * (n + 2) ^ 29748 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ (B + 1) ^ 200 * (n + 2) ^ 29900 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      _ = ((B + 1) ^ 2 * (n + 2) ^ 299) ^ 100 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  calc (m * 2 ^ k) ^ 100 = m ^ 100 * (2 ^ k) ^ 100 := by rw [mul_pow]
    _ ≤ m ^ 100 * (2 ^ 48 * m ^ 48) := Nat.mul_le_mul_left _ hΔ100
    _ = 2 ^ 48 * m ^ 148 := by rw [← mul_assoc, mul_comm (m ^ 100), mul_assoc, ← pow_add]
    _ ≤ 2 ^ 48 * ((B + 1) ^ 2 * (n + 2) ^ 299) := Nat.mul_le_mul_left _ hm148
    _ = 2 ^ 48 * (B + 1) ^ 2 * (n + 2) ^ 299 := by rw [← mul_assoc]

lemma heavy_exponent_bound {B n m r h s : ℕ}
    (hm_pos : 0 < m) (hr1 : m ≤ 2 ^ r)
    (hP2h : 2 ^ s ≤ 2 * h) (hhΔ : h * 2 ^ ((12 * r) / 25) ≤ 2 * m)
    (hm : m ^ 100 ≤ B * (n + 2) ^ 201) :
    (7 ^ s) ^ 100 ≤ 2 ^ 839 * (B + 1) ^ 2 * (n + 2) ^ 299 := by
  set k := (12 * r) / 25
  set Δ := 2 ^ k
  have hk_rem : 12 * r ≤ 25 * k + 24 := by
    have hdiv := Nat.div_add_mod (12 * r) 25
    have hmod : (12 * r) % 25 < 25 := Nat.mod_lt _ (by omega)
    omega
  have hm12 : m ^ 12 ≤ 2 ^ 24 * Δ ^ 25 := by
    calc m ^ 12 ≤ (2 ^ r) ^ 12 := Nat.pow_le_pow_left hr1 12
      _ = 2 ^ (12 * r) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (25 * k + 24) := Nat.pow_le_pow_right (by omega) hk_rem
      _ = 2 ^ 24 * (2 ^ k) ^ 25 := by rw [pow_add, mul_comm 25 k, pow_mul, mul_comm]
  have h2sΔ : 2 ^ s * Δ ≤ 4 * m := by nlinarith only [hP2h, hhΔ]
  have h25s_mul : 2 ^ (25 * s) * m ^ 12 ≤ (2 ^ 74 * m ^ 13) * m ^ 12 := by
    have h25 : 2 ^ (25 * s) * Δ ^ 25 ≤ 2 ^ 50 * m ^ 25 := by
      calc 2 ^ (25 * s) * Δ ^ 25 = (2 ^ s * Δ) ^ 25 := by rw [mul_pow, ← pow_mul 2 s 25, mul_comm 25 s]
        _ ≤ (4 * m) ^ 25 := Nat.pow_le_pow_left h2sΔ 25
        _ = (2 ^ 2) ^ 25 * m ^ 25 := by rw [mul_pow]; norm_num
        _ = 2 ^ 50 * m ^ 25 := by rw [← pow_mul]
    calc 2 ^ (25 * s) * m ^ 12 ≤ 2 ^ (25 * s) * (2 ^ 24 * Δ ^ 25) := Nat.mul_le_mul_left _ hm12
      _ = 2 ^ 24 * (2 ^ (25 * s) * Δ ^ 25) := by rw [← mul_assoc, mul_comm (2 ^ (25 * s)), mul_assoc]
      _ ≤ 2 ^ 24 * (2 ^ 50 * m ^ 25) := Nat.mul_le_mul_left _ h25
      _ = (2 ^ 74 * m ^ 13) * m ^ 12 := by
          rw [← mul_assoc, ← pow_add, show 24 + 50 = 74 from rfl,
              show m ^ 25 = m ^ 13 * m ^ 12 from pow_add m 13 12, mul_assoc]
  have h25s : 2 ^ (25 * s) ≤ 2 ^ 74 * m ^ 13 :=
    Nat.le_of_mul_le_mul_right h25s_mul (Nat.pow_pos hm_pos)
  have h76 : 7 ^ 6 ≤ 2 ^ 17 := by decide
  have h7_150 : (7 ^ s) ^ 150 ≤ 2 ^ 1258 * m ^ 221 := by
    calc (7 ^ s) ^ 150 = (7 ^ 6) ^ (25 * s) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ (2 ^ 17) ^ (25 * s) := Nat.pow_le_pow_left h76 (25 * s)
      _ = (2 ^ (25 * s)) ^ 17 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (2 ^ 74 * m ^ 13) ^ 17 := Nat.pow_le_pow_left h25s 17
      _ = 2 ^ 1258 * m ^ 221 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [← Nat.pow_le_pow_iff_left (show 150 ≠ 0 by omega)]
  calc ((7 ^ s) ^ 100) ^ 150 = ((7 ^ s) ^ 150) ^ 100 := by rw [← pow_mul (7 ^ s) 100 150, ← pow_mul (7 ^ s) 150 100, mul_comm 100 150]
    _ ≤ (2 ^ 1258 * m ^ 221) ^ 100 := Nat.pow_le_pow_left h7_150 100
    _ = 2 ^ 125800 * (m ^ 100) ^ 221 := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 221 100]
    _ ≤ 2 ^ 125800 * (B * (n + 2) ^ 201) ^ 221 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 221)
    _ = 2 ^ 125800 * B ^ 221 * (n + 2) ^ 44421 := by rw [mul_pow, ← pow_mul, ← mul_assoc]
    _ ≤ 2 ^ 125850 * B ^ 221 * (n + 2) ^ 44421 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
    _ ≤ 2 ^ 125850 * (B + 1) ^ 221 * (n + 2) ^ 44421 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 221))
    _ ≤ 2 ^ 125850 * (B + 1) ^ 300 * (n + 2) ^ 44421 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    _ ≤ 2 ^ 125850 * (B + 1) ^ 300 * (n + 2) ^ 44850 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    _ = (2 ^ 839 * (B + 1) ^ 2 * (n + 2) ^ 299) ^ 150 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]

lemma add_pow100_le (a b : ℕ) : (a + b) ^ 100 ≤ 2 ^ 100 * (a ^ 100 + b ^ 100) := by
  rcases le_total a b with h | h
  · calc (a + b) ^ 100 ≤ (2 * b) ^ 100 := Nat.pow_le_pow_left (by omega) 100
      _ = 2 ^ 100 * b ^ 100 := by rw [mul_pow]
      _ ≤ 2 ^ 100 * (a ^ 100 + b ^ 100) := Nat.mul_le_mul_left _ (by omega)
  · calc (a + b) ^ 100 ≤ (2 * a) ^ 100 := Nat.pow_le_pow_left (by omega) 100
      _ = 2 ^ 100 * a ^ 100 := by rw [mul_pow]
      _ ≤ 2 ^ 100 * (a ^ 100 + b ^ 100) := Nat.mul_le_mul_left _ (by omega)

lemma start_stateBounded {M n : ℕ} {E : List (ℕ × ℕ)} (hE : ValidEdges E)
    (hM : 1000 * (E.length + 1) ^ 2 + 1000 < M) (hn : n < M) :
    StateBounded M ⟨fun _ => 0, fun a => (inputData n E).getD a 0⟩ := by
  have hM_pos : 0 < M := by omega
  have hMlin : 100 * E.length + 100 < M := by nlinarith only [hM]
  refine ⟨fun _ => hM_pos, fun a => ?_⟩
  dsimp only
  by_cases ha0 : a = 0
  · subst ha0; simp [inputData, hn]
  · by_cases ha1 : a = 1
    · subst ha1; rw [inputData_getD_one]; omega
    · by_cases ha_in : a < 2 * E.length + 2
      · set i := (a - 2) / 2
        have hi : i < E.length := by omega
        have he := hE.2 E[i] (List.getElem_mem hi)
        have hpair := inputData_getD_edge n E i hi
        by_cases hpar : a % 2 = 0
        · have ha_eq : a = 2 + 2 * i := by omega
          rw [ha_eq, hpair.1]; omega
        · have ha_eq : a = 2 + 2 * i + 1 := by omega
          rw [ha_eq, hpair.2]; omega
      · rw [inputData_getD_ge n E (by omega)]; exact hM_pos

lemma eval_mainStmt_aux {B n M : ℕ} {E : List (ℕ × ℕ)} (hE : ValidEdges E)
    (hm_bound : E.length ^ 100 ≤ B * (n + 2) ^ 201)
    (hM : 1000 * (E.length + 1) ^ 2 + 1000 < M) (hnM : n < M) :
    let K := 2000 ^ 100 * (2 ^ 48 + 2 ^ 839 + 1) * (B + 1) ^ 2
    let st0 : State := ⟨fun _ => 0, fun a => (inputData n E).getD a 0⟩
    ∃ st' t, Eval M mainStmt st0 st' t ∧
      (t + 1) ^ 100 ≤ K * (n + 2) ^ 299 ∧
      st'.reg R_OUT = (targetSum E).toNat := by
  intro K st0
  have hM_pos : 0 < M := by omega
  have hsb0 : StateBounded M st0 := start_stateBounded hE hM hnM
  have hin0 : InputMemOk n E st0.mem := fun _ _ => rfl
  obtain ⟨st1, he1, hc1, hm1, hmem1⟩ := eval_phase0Init (M := M) hM st0 hin0
  have hsb1 : StateBounded M st1 := he1.stateBounded hM_pos hsb0
  by_cases hm_pos : 0 < E.length
  · -- Phase 0 layout
    obtain ⟨st2, he2, hc2, h2m, h2v, h2_2m, h2deg, h2off, h2cur, h2adj, h2mk, h2hid, h2mat, h2acc, hmem2⟩ :=
      eval_phase0Layout (M := M) hM hc1 hm1
    have hsb2 : StateBounded M st2 := he2.stateBounded hM_pos hsb1
    -- Phase 0 delta
    obtain ⟨r, st3, tD, he3, hr1, hr2, _, h3del, htD, hmem3, h3fr⟩ :=
      eval_phase0Delta (M := M) hm_pos hM hc2 h2m
    set Δ := 2 ^ ((12 * r) / 25)
    have hΔ_pos : 1 ≤ Δ := Nat.one_le_two_pow
    have hsb3 : StateBounded M st3 := he3.stateBounded hM_pos hsb2
    have hc3 : ConstsOk M st3 := hc2.of_reg_eq (fun reg hreg => h3fr reg (by omega) (by dsimp only [R_DELTA]; omega))
    have hl3 : LayoutOk E Δ st3 :=
      ⟨(h3fr _ (by decide) (by decide)).trans h2m,
       (h3fr _ (by decide) (by decide)).trans h2v,
       (h3fr _ (by decide) (by decide)).trans h2_2m,
       (h3fr _ (by decide) (by decide)).trans h2deg,
       (h3fr _ (by decide) (by decide)).trans h2off,
       (h3fr _ (by decide) (by decide)).trans h2cur,
       (h3fr _ (by decide) (by decide)).trans h2adj,
       (h3fr _ (by decide) (by decide)).trans h2mk,
       (h3fr _ (by decide) (by decide)).trans h2hid,
       (h3fr _ (by decide) (by decide)).trans h2mat,
       h3del⟩
    have h3acc : st3.reg R_ACC = 0 := (h3fr R_ACC (by decide) (by decide)).trans h2acc
    have hmem3_0 : st3.mem = st0.mem := hmem3.trans (hmem2.trans hmem1)
    -- Phase 1 CSR
    obtain ⟨st4, t1, he4, ht1, hc4, hl4, hin4, hcsr4, hmk4, h4fr⟩ :=
      eval_phase1CSR hE Δ hM hc3 hl3 (by rwa [hmem3_0])
        (fun a ha => by rw [hmem3_0]; exact inputData_getD_ge n E (by simp only [degBase] at ha; exact ha))
    have hsb4 : StateBounded M st4 := he4.stateBounded hM_pos hsb3
    have h4acc : st4.reg R_ACC = 0 := (h4fr R_ACC (by decide)).trans h3acc
    -- Phase 2 Heavy
    obtain ⟨s, P, st5, t2, he5, _, hP_pos, ht2, hc5, hl5, hin5, hcsr5, hr5, hH5, hmk5, htail5, h5fr⟩ :=
      eval_phase2Heavy hE Δ hM hc4 hl4 hin4 hcsr4 hmk4
    have hsb5 : StateBounded M st5 := he5.stateBounded hM_pos hsb4
    have h5acc : st5.reg R_ACC = 0 := (h5fr R_ACC (by decide)).trans h4acc
    -- Phase 3 Light
    obtain ⟨st6, t3, he6, ht3, hsb6, hc6, hl6, hr6, hin6, hcsr6, hH6, _, h6acc⟩ :=
      eval_phase3Light hE hΔ_pos hM hsb5 hc5 hl5 hr5 hin5 hcsr5 hH5 hmk5 htail5
    -- Phase 4 Strassen
    obtain ⟨st7, t4, he7, ht4, hsb7, hc7, hl7, hr7, hin7, hcsr7, hH7, h7acc_eq, hC7⟩ :=
      eval_phase4Strassen hE hP_pos hM hsb6 hc6 hl6 hr6 hin6 hcsr6 hH6
    -- Phase 5 Heavy Sum
    obtain ⟨st8, t5, he8, ht5, hc8, h8acc, hsb8⟩ :=
      eval_phase5HeavySum hE hM hsb7 hc7 hl7 hr7 hin7 hcsr7 hH7 hC7
    have h8acc_eq : (st8.reg R_ACC : ZMod M) = (targetSum E : ZMod M) := by
      rw [h8acc, h7acc_eq, h6acc, h5acc, Nat.cast_zero, zero_add, ← Int.cast_add, triangle_partition hE Δ]
    -- Phase 6 Finalize
    obtain ⟨st9, t6, he9, ht6, h9out⟩ :=
      eval_phase6Finalize (targetSum_abs_le E) hM hsb8 hc8 h8acc_eq
    have he_body : Eval M (stmts [phase0LayoutStmt, phase0DeltaStmt, phase1CSRStmt, phase2HeavyStmt,
        phase3LightStmt, phase4StrassenStmt, phase5HeavySumStmt, phase6FinalizeStmt]) st1 st9
        (12 + (tD + (t1 + (t2 + (t3 + (t4 + (t5 + t6))))))) :=
      Eval.seq he2 (Eval.seq he3 (Eval.seq he4 (Eval.seq he5 (Eval.seq he6 (Eval.seq he7 (Eval.seq he8 he9))))))
    have he_all : Eval M mainStmt st0 st9 (10 + (1 + (12 + (tD + (t1 + (t2 + (t3 + (t4 + (t5 + t6))))))))) :=
      Eval.seq he1 (Eval.ifLT_true (by rw [hc1.1, hm1]; exact hm_pos) he_body)
    set tTot := 10 + (1 + (12 + (tD + (t1 + (t2 + (t3 + (t4 + (t5 + t6))))))))
    set X := E.length * Δ
    set Y := if 0 < heavyCount E Δ then 7 ^ s else 0
    have ht_lin : tTot + 1 ≤ 1000 * (X + Y) := by
      have hmΔ : E.length ≤ E.length * Δ := Nat.le_mul_of_pos_right _ hΔ_pos
      have hm1_le : 1 ≤ E.length * Δ := by nlinarith only [hm_pos, hΔ_pos]
      dsimp only [tTot, X]
      by_cases hh : 0 < heavyCount E Δ
      · rw [if_pos hh] at ht4
        have hY : Y = 7 ^ s := if_pos hh
        nlinarith only [htD, ht1, ht2, ht3, ht4, ht5, ht6, hmΔ, hm1_le, hY]
      · rw [if_neg hh] at ht4
        have hY : Y = 0 := if_neg hh
        nlinarith only [htD, ht1, ht2, ht3, ht4, ht5, ht6, hmΔ, hm1_le, hY]
    have hX100 : X ^ 100 ≤ 2 ^ 48 * (B + 1) ^ 2 * (n + 2) ^ 299 :=
      light_exponent_bound hr2 hm_bound
    have hY100 : Y ^ 100 ≤ 2 ^ 839 * (B + 1) ^ 2 * (n + 2) ^ 299 := by
      by_cases hh : 0 < heavyCount E Δ
      · simp only [Y, hh, ↓reduceIte]
        obtain ⟨hP_eq, _, hP2h, _⟩ := hP_pos hh
        rw [hP_eq] at hP2h
        have hhΔ : heavyCount E Δ * Δ ≤ 2 * E.length :=
          le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) (heavyCount_mul_le hE Δ)
        exact heavy_exponent_bound hm_pos hr1 hP2h hhΔ hm_bound
      · simp only [Y, hh, ↓reduceIte, zero_pow (by omega : 100 ≠ 0)]
        exact Nat.zero_le _
    have ht100 : (tTot + 1) ^ 100 ≤ K * (n + 2) ^ 299 := by
      have h2000_eq : 1000 ^ 100 * 2 ^ 100 = 2000 ^ 100 := by
        rw [← mul_pow, show 1000 * 2 = 2000 from rfl]
      calc (tTot + 1) ^ 100
          ≤ (1000 * (X + Y)) ^ 100 := Nat.pow_le_pow_left ht_lin 100
        _ = 1000 ^ 100 * (X + Y) ^ 100 := by rw [mul_pow]
        _ ≤ 1000 ^ 100 * (2 ^ 100 * (X ^ 100 + Y ^ 100)) := Nat.mul_le_mul_left _ (add_pow100_le X Y)
        _ = 2000 ^ 100 * (X ^ 100 + Y ^ 100) := by rw [← mul_assoc, h2000_eq]
        _ ≤ 2000 ^ 100 * (2 ^ 48 * (B + 1) ^ 2 * (n + 2) ^ 299 + 2 ^ 839 * (B + 1) ^ 2 * (n + 2) ^ 299) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add hX100 hY100)
        _ = 2000 ^ 100 * ((2 ^ 48 + 2 ^ 839) * ((B + 1) ^ 2 * (n + 2) ^ 299)) := by
            rw [mul_assoc (2 ^ 48), mul_assoc (2 ^ 839), ← add_mul]
        _ ≤ 2000 ^ 100 * ((2 ^ 48 + 2 ^ 839 + 1) * ((B + 1) ^ 2 * (n + 2) ^ 299)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ 1))
        _ = K * (n + 2) ^ 299 := by dsimp only [K]; simp only [mul_assoc]
    exact ⟨st9, tTot, he_all, ht100, h9out⟩
  · -- Empty edge list: E = []
    have hE_nil : E = [] := List.eq_nil_of_length_eq_zero (by omega)
    have he2 := Eval.const (M := M) R_OUT 0 st1
    set st2 : State := { st1 with reg := Function.update st1.reg R_OUT (0 % M) }
    have he_all : Eval M mainStmt st0 st2 (10 + (1 + 1 + 1)) :=
      Eval.seq he1 (Eval.ifLT_false (by rw [hc1.1, hm1]; omega) he2)
    have ht100 : (13 + 1) ^ 100 ≤ K * (n + 2) ^ 299 := by
      have h1 : 14 ^ 100 ≤ 2000 ^ 100 := Nat.pow_le_pow_left (by omega) 100
      have h2 : 1 ≤ (2 ^ 48 + 2 ^ 839 + 1) * (B + 1) ^ 2 * (n + 2) ^ 299 :=
        Nat.mul_pos (Nat.mul_pos (Nat.add_pos_right _ Nat.one_pos) (Nat.pow_pos (Nat.succ_pos _)))
          (Nat.pow_pos (by omega))
      calc (13 + 1) ^ 100 = 14 ^ 100 * 1 := (Nat.mul_one _).symm
        _ ≤ 2000 ^ 100 * ((2 ^ 48 + 2 ^ 839 + 1) * (B + 1) ^ 2 * (n + 2) ^ 299) :=
            Nat.mul_le_mul h1 h2
        _ = K * (n + 2) ^ 299 := by dsimp only [K]; simp only [mul_assoc]
    refine ⟨st2, 13, he_all, ht100, ?_⟩
    simp [st2, hE_nil, targetSum]

lemma eval_mainStmt {B n : ℕ} {E : List (ℕ × ℕ)} (hE : ValidEdges E)
    (hm_bound : E.length ^ 100 ≤ B * (n + 2) ^ 201) :
    let M := 2 ^ ((2 * B + 30) * ((n + 2).log2 + 1))
    let K := 2000 ^ 100 * (2 ^ 48 + 2 ^ 839 + 1) * (B + 1) ^ 2
    let st0 : State := ⟨fun _ => 0, fun a => (inputData n E).getD a 0⟩
    ∃ st' t, Eval M mainStmt st0 st' t ∧
      (t + 1) ^ 100 ≤ K * (n + 2) ^ 299 ∧
      st'.reg R_OUT = (targetSum E).toNat := by
  have ⟨hM, hnM⟩ := modulus_large_enough B n E.length hm_bound
  exact eval_mainStmt_aux hE hm_bound hM hnM

end OMA.P_mo_104415_R1_H1

theorem OMA.solution : OMA.R_mo_104415_R1.H1 := by
  intro B
  refine ⟨OMA.P_mo_104415_R1_H1.mainProg, 2 * B + 30,
    2000 ^ 100 * (2 ^ 48 + 2 ^ 839 + 1) * (B + 1) ^ 2, ?_⟩
  intro n E ⟨hnodup, hbounds, hm_bound⟩
  obtain ⟨st', t, hev, ht100, hout⟩ :=
    OMA.P_mo_104415_R1_H1.eval_mainStmt (B := B) (n := n) (E := E) ⟨hnodup, hbounds⟩ hm_bound
  refine ⟨t + 1, ht100, ?_⟩
  have hrun := OMA.P_mo_104415_R1_H1.eval_program_halt hev
  change (OMA.S_mo_104415.step OMA.P_mo_104415_R1_H1.mainProg
      (2 ^ ((2 * B + 30) * ((n + 2).log2 + 1))))^[t + 1]
      ⟨0, fun _ => 0, fun a => (OMA.P_mo_104415_R1_H1.inputData n E).getD a 0, false⟩ =
      ⟨OMA.P_mo_104415_R1_H1.mainStmt.len, st'.reg, st'.mem, true⟩ at hrun
  rw [show n :: E.length :: E.flatMap (fun e => [e.1, e.2]) = OMA.P_mo_104415_R1_H1.inputData n E from rfl]
  rw [hrun]
  exact ⟨rfl, hout⟩
