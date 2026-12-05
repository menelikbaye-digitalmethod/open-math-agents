import OMAReductions.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R1_H3_R1
import Mathlib.Computability.Primrec.List

/-!
# Computable signed implication folding for `Language.orderedExpField` sentences

We prove `OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R1_H3_R1.H2`:
there is a computable (in fact primitive recursive) function `q46 : List ℕ × ℕ × Bool → Option ℕ`
that validates Mathlib Gödel codes of sentences in `Language.orderedExpField` via a Polish-notation
parser on `BoundedFormula.listEncode` and folds a premise list into a signed implication.
-/

-- Step TarskiExponentialFunctionProblem.isDecidable_completeTheory_realExp_of_realSchanuelConjecture.R1.H3.R1.H2
-- Credit: adapted from @ovolee37 (TarskiExponentialFunctionProblem.isDecidable_completeTheory_realExp_of_realSchanuelConjecture.R1.H3)

namespace OMA.TarskiH3R1H2

open FirstOrder FirstOrder.Language Encodable

abbrev L : Language := Language.orderedExpField

abbrev q50 : L.Functions 2 := Sum.inl Ring.addFunc
abbrev q51 : L.Functions 2 := Sum.inl Ring.mulFunc
abbrev q52 : L.Functions 1 := Sum.inl Ring.negFunc
abbrev q49 : L.Functions 0 := Sum.inl Ring.zeroFunc
abbrev q53 : L.Functions 0 := Sum.inl Ring.oneFunc
abbrev q54 : L.Functions 1 := Sum.inr (Sum.inl expFunc.exp)
abbrev rLe : L.Relations 2 := Sum.inr (Sum.inr leSymb)

/- ## Section 1: Concrete AST and exact bridge with `BoundedFormula.listEncode` -/

inductive OTerm : Type
  | fvar (v : ℕ) : OTerm
  | bvar (k : ℕ) : OTerm
  | zero : OTerm
  | one : OTerm
  | neg (t : OTerm) : OTerm
  | exp (t : OTerm) : OTerm
  | add (t₁ t₂ : OTerm) : OTerm
  | mul (t₁ t₂ : OTerm) : OTerm
  deriving DecidableEq

inductive OForm : Type
  | bot : OForm
  | eq (t₁ t₂ : OTerm) : OForm
  | le (t₁ t₂ : OTerm) : OForm
  | imp (φ ψ : OForm) : OForm
  | all (k : ℕ) (φ : OForm) : OForm
  deriving DecidableEq

def OTerm.isBounded (k : ℕ) : OTerm → Bool
  | .fvar _ => false
  | .bvar i => decide (i < k)
  | .zero => true
  | .one => true
  | .neg t => t.isBounded k
  | .exp t => t.isBounded k
  | .add t₁ t₂ => t₁.isBounded k && t₂.isBounded k
  | .mul t₁ t₂ => t₁.isBounded k && t₂.isBounded k

def OForm.isBounded (k : ℕ) : OForm → Bool
  | .bot => true
  | .eq t₁ t₂ => t₁.isBounded k && t₂.isBounded k
  | .le t₁ t₂ => t₁.isBounded k && t₂.isBounded k
  | .imp φ ψ => φ.isBounded k && ψ.isBounded k
  | .all m φ => decide (m = k) && φ.isBounded (k + 1)

def q40 {k : ℕ} : L.Term (Empty ⊕ Fin k) → OTerm
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr i) => .bvar i.val
  | .func f ts =>
    match f with
    | Sum.inl ringFunc.add => .add (q40 (ts 0)) (q40 (ts 1))
    | Sum.inl ringFunc.mul => .mul (q40 (ts 0)) (q40 (ts 1))
    | Sum.inl ringFunc.neg => .neg (q40 (ts 0))
    | Sum.inl ringFunc.zero => .zero
    | Sum.inl ringFunc.one => .one
    | Sum.inr (Sum.inl expFunc.exp) => .exp (q40 (ts 0))
    | Sum.inr (Sum.inr r) => Empty.elim r

def q47 : ∀ {k : ℕ}, L.BoundedFormula Empty k → OForm
  | _, .falsum => .bot
  | _, .equal t₁ t₂ => .eq (q40 t₁) (q40 t₂)
  | _, .rel r ts =>
    match r with
    | Sum.inl r => Empty.elim r
    | Sum.inr (Sum.inl r) => Empty.elim r
    | Sum.inr (Sum.inr r) =>
      match r with
      | orderRel.le => .le (q40 (ts 0)) (q40 (ts 1))
  | _, .imp φ ψ => .imp (q47 φ) (q47 ψ)
  | k, .all φ => .all k (q47 φ)

lemma q10 {k : ℕ} (t : L.Term (Empty ⊕ Fin k)) :
    (q40 t).isBounded k = true := by
  induction t with
  | var v =>
    rcases v with e | i
    · exact Empty.elim e
    · simp [q40, OTerm.isBounded, i.isLt]
  | func f ts ih =>
    rcases f with f | (f | f)
    · cases f <;> simp [q40, OTerm.isBounded, ih]
    · cases f; simp [q40, OTerm.isBounded, ih]
    · exact Empty.elim f

lemma q15 {k : ℕ} (φ : L.BoundedFormula Empty k) :
    (q47 φ).isBounded k = true := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp [q47, OForm.isBounded, q10]
  | rel r ts =>
    rcases r with r | (r | r)
    · exact Empty.elim r
    · exact Empty.elim r
    · cases r; simp [q47, OForm.isBounded, q10]
  | imp φ ψ ih₁ ih₂ => simp [q47, OForm.isBounded, ih₁, ih₂]
  | all φ ih => simp [q47, OForm.isBounded, ih]

def q48 {k : ℕ} : (t : OTerm) → t.isBounded k = true → L.Term (Empty ⊕ Fin k)
  | .fvar _, h => by simp [OTerm.isBounded] at h
  | .bvar i, h => .var (Sum.inr ⟨i, by simpa [OTerm.isBounded] using h⟩)
  | .zero, _ => .func q49 Fin.elim0
  | .one, _ => .func q53 Fin.elim0
  | .neg t, h => .func q52 ![q48 t h]
  | .exp t, h => .func q54 ![q48 t h]
  | .add t₁ t₂, h =>
    .func q50 ![q48 t₁ (Bool.and_eq_true _ _ |>.mp h).1,
                 q48 t₂ (Bool.and_eq_true _ _ |>.mp h).2]
  | .mul t₁ t₂, h =>
    .func q51 ![q48 t₁ (Bool.and_eq_true _ _ |>.mp h).1,
                 q48 t₂ (Bool.and_eq_true _ _ |>.mp h).2]

def q55 : ∀ {k : ℕ} (φ : OForm), φ.isBounded k = true → L.BoundedFormula Empty k
  | _, .bot, _ => .falsum
  | _, .eq t₁ t₂, h =>
    .equal (q48 t₁ (Bool.and_eq_true _ _ |>.mp h).1)
           (q48 t₂ (Bool.and_eq_true _ _ |>.mp h).2)
  | _, .le t₁ t₂, h =>
    .rel rLe ![q48 t₁ (Bool.and_eq_true _ _ |>.mp h).1,
               q48 t₂ (Bool.and_eq_true _ _ |>.mp h).2]
  | _, .imp φ ψ, h =>
    .imp (q55 φ (Bool.and_eq_true _ _ |>.mp h).1)
         (q55 ψ (Bool.and_eq_true _ _ |>.mp h).2)
  | _, .all _ φ, h =>
    .all (q55 φ (Bool.and_eq_true _ _ |>.mp h).2)

lemma q25 {k : ℕ} (t : OTerm) (h : t.isBounded k = true) :
    q40 (q48 t h) = t := by
  induction t with
  | fvar _ => simp [OTerm.isBounded] at h
  | bvar _ | zero | one => rfl
  | neg t ih => simp only [q48, q40, q52, Ring.negFunc]; exact congrArg OTerm.neg (ih h)
  | exp t ih => simp only [q48, q40, q54]; exact congrArg OTerm.exp (ih h)
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [q48, q40, q50, Ring.addFunc]
    exact congrArg₂ OTerm.add (ih₁ _) (ih₂ _)
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [q48, q40, q51, Ring.mulFunc]
    exact congrArg₂ OTerm.mul (ih₁ _) (ih₂ _)

lemma q38 {k : ℕ} (φ : OForm) (h : φ.isBounded k = true) :
    q47 (q55 φ h) = φ := by
  induction φ generalizing k with
  | bot => rfl
  | eq t₁ t₂ =>
    simp only [q55, q47]
    exact congrArg₂ OForm.eq (q25 _ _) (q25 _ _)
  | le t₁ t₂ =>
    simp only [q55, q47, rLe]
    exact congrArg₂ OForm.le (q25 _ _) (q25 _ _)
  | imp φ ψ ih₁ ih₂ =>
    simp only [q55, q47]
    exact congrArg₂ OForm.imp (ih₁ _) (ih₂ _)
  | all m φ ih =>
    simp only [OForm.isBounded, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, hφ⟩
    simp only [q55, q47]
    exact congrArg (OForm.all m) (ih hφ)

def q41 : OTerm → List ℕ
  | .fvar _ => []
  | .bvar i => [2 * (2 * i + 1)]
  | .zero => [13]
  | .one => [17]
  | .neg t => 9 :: q41 t
  | .exp t => 3 :: q41 t
  | .add t₁ t₂ => 1 :: (q41 t₁ ++ q41 t₂)
  | .mul t₁ t₂ => 5 :: (q41 t₁ ++ q41 t₂)

def q42 (k : ℕ) : OForm → List ℕ
  | .bot => [4 * k + 11]
  | .eq t₁ t₂ =>
    [2 * Nat.pair k (encode (q41 t₁)), 2 * Nat.pair k (encode (q41 t₂))]
  | .le t₁ t₂ =>
    [13, 4 * k + 3, 2 * Nat.pair k (encode (q41 t₁)), 2 * Nat.pair k (encode (q41 t₂))]
  | .imp φ ψ => 3 :: (q42 k φ ++ q42 k ψ)
  | .all _ φ => 7 :: q42 (k + 1) φ

lemma q26 {β : Type*} [Encodable β] (l : List β) :
    encode l = encode (l.map encode) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Encodable.encode_list_cons, ih]

lemma q11 {k : ℕ} (t : L.Term (Empty ⊕ Fin k)) :
    t.listEncode.map encode = q41 (q40 t) := by
  induction t with
  | var v =>
    rcases v with e | i
    · exact Empty.elim e
    · simp only [Term.listEncode, q40, q41, List.map_cons, List.map_nil,
        encode_inl, encode_inr]
      rfl
  | func f ts ih =>
    rcases f with f | (f | f)
    · cases f
      · simp only [Term.listEncode, q40, q41, List.map_cons, List.finRange_succ,
          List.finRange_zero, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.map_append, Fin.succ_zero_eq_one]
        exact congrArg₂ List.cons rfl (congrArg₂ List.append (ih 0) (ih 1))
      · simp only [Term.listEncode, q40, q41, List.map_cons, List.finRange_succ,
          List.finRange_zero, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.map_append, Fin.succ_zero_eq_one]
        exact congrArg₂ List.cons rfl (congrArg₂ List.append (ih 0) (ih 1))
      · simp only [Term.listEncode, q40, q41, List.map_cons, List.finRange_succ,
          List.finRange_zero, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact congrArg₂ List.cons rfl (ih 0)
      · simp only [Term.listEncode, q40, q41, List.map_cons, List.finRange_zero,
          List.flatMap_nil, List.map_nil]
        rfl
      · simp only [Term.listEncode, q40, q41, List.map_cons, List.finRange_zero,
          List.flatMap_nil, List.map_nil]
        rfl
    · cases f
      simp only [Term.listEncode, q40, q41, List.map_cons, List.finRange_succ,
        List.finRange_zero, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact congrArg₂ List.cons rfl (ih 0)
    · exact Empty.elim f

lemma q33 {k : ℕ} (t : L.Term (Empty ⊕ Fin k)) :
    encode t = encode (q41 (q40 t)) := by
  change encode t.listEncode = _
  rw [q26, q11]

lemma q16 {k : ℕ} (φ : L.BoundedFormula Empty k) :
    φ.listEncode.map encode = q42 k (q47 φ) := by
  induction φ with
  | @falsum k =>
    simp only [BoundedFormula.listEncode, q47, q42, List.map_cons, List.map_nil]
    congr 1
    simp only [encode_inr, encode_nat]
    omega
  | @equal k t₁ t₂ =>
    simp only [BoundedFormula.listEncode, q47, q42, List.map_cons, List.map_nil]
    simp only [encode_inl, encode_sigma_val, encode_nat, q33]
  | @rel k l r ts =>
    rcases r with r | (r | r)
    · exact Empty.elim r
    · exact Empty.elim r
    · cases r
      simp only [BoundedFormula.listEncode, q47, q42, List.cons_append, List.nil_append,
        List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, Fin.succ_zero_eq_one]
      refine congrArg₂ List.cons rfl (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)))
      · simp only [encode_inr, encode_nat]; omega
      · simp only [encode_inl, encode_sigma_val, encode_nat, q33]
      · simp only [encode_inl, encode_sigma_val, encode_nat, q33]
  | imp φ ψ ih₁ ih₂ =>
    simp only [BoundedFormula.listEncode, q47, q42, List.cons_append, List.map_cons,
      List.map_append, ih₁, ih₂]
    rfl
  | all φ ih =>
    simp only [BoundedFormula.listEncode, q47, q42, List.map_cons, ih]
    rfl

lemma q12 (φ : L.Sentence) :
    encode φ = encode (q42 0 (q47 φ)) := by
  change encode φ.listEncode = _
  rw [q26, q16]

lemma q17 (φ : OForm) (h : φ.isBounded 0 = true) :
    encode (q55 φ h : L.Sentence) = encode (q42 0 φ) := by
  rw [q12, q38 φ h]

/- ## Section 2: Polish-notation validators for terms and sentences -/

def q43 (k acc x : ℕ) : ℕ :=
  if decide (acc ≤ 1) then 0
  else if (x == 1) || (x == 5) then acc + 1
  else if (x == 3) || (x == 9) then acc
  else if (x == 13) || (x == 17) || ((x % 4 == 2) && decide (x / 4 < k)) then acc - 1
  else 0

def q27 (k : ℕ) (l : List ℕ) : Bool :=
  l.foldl (q43 k) 2 == 1

lemma q5 (k : ℕ) (l : List ℕ) :
    l.foldl (q43 k) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x rest ih => simp [List.foldl_cons, q43, ih]

lemma q0 (k : ℕ) (t : OTerm) (ht : t.isBounded k = true) :
    ∀ m : ℕ, (q41 t).foldl (q43 k) (m + 2) = m + 1 := by
  induction t with
  | fvar _ => simp [OTerm.isBounded] at ht
  | bvar i =>
    intro m
    simp only [OTerm.isBounded, decide_eq_true_eq] at ht
    simp only [q41, List.foldl_cons, List.foldl_nil, q43]
    have hmod : (2 * (2 * i + 1)) % 4 = 2 := by omega
    have hdiv : (2 * (2 * i + 1)) / 4 = i := by omega
    have hne1 : 2 * (2 * i + 1) ≠ 1 := by omega
    have hne5 : 2 * (2 * i + 1) ≠ 5 := by omega
    have hne3 : 2 * (2 * i + 1) ≠ 3 := by omega
    have hne9 : 2 * (2 * i + 1) ≠ 9 := by omega
    simp [hne1, hne5, hne3, hne9, hmod, hdiv, ht]
  | zero =>
    intro m
    simp [q41, q43]
  | one =>
    intro m
    simp [q41, q43]
  | neg t ih =>
    intro m
    simp only [q41, List.foldl_cons]
    have hstep : q43 k (m + 2) 9 = m + 2 := by simp [q43]
    rw [hstep]
    exact ih ht m
  | exp t ih =>
    intro m
    simp only [q41, List.foldl_cons]
    have hstep : q43 k (m + 2) 3 = m + 2 := by simp [q43]
    rw [hstep]
    exact ih ht m
  | add t₁ t₂ ih₁ ih₂ =>
    intro m
    simp only [OTerm.isBounded, Bool.and_eq_true] at ht
    simp only [q41, List.foldl_cons, List.foldl_append]
    have hstep : q43 k (m + 2) 1 = m + 3 := by simp [q43]
    rw [hstep, ih₁ ht.1 (m + 1), ih₂ ht.2 m]
  | mul t₁ t₂ ih₁ ih₂ =>
    intro m
    simp only [OTerm.isBounded, Bool.and_eq_true] at ht
    simp only [q41, List.foldl_cons, List.foldl_append]
    have hstep : q43 k (m + 2) 5 = m + 3 := by simp [q43]
    rw [hstep, ih₁ ht.1 (m + 1), ih₂ ht.2 m]

lemma q4 (k : ℕ) (l : List ℕ) :
    ∀ n : ℕ, l.foldl (q43 k) (n + 1) = 1 →
      ∃ ts : List OTerm, ts.length = n ∧ (∀ t ∈ ts, t.isBounded k = true) ∧
        l = ts.flatMap q41 := by
  induction l with
  | nil =>
    intro n h
    simp only [List.foldl_nil] at h
    have hn : n = 0 := by omega
    subst hn
    exact ⟨[], rfl, by simp, rfl⟩
  | cons x rest ih =>
    intro n h
    simp only [List.foldl_cons] at h
    cases n with
    | zero =>
      have hstep : q43 k 1 x = 0 := by simp [q43]
      rw [hstep, q5] at h
      omega
    | succ m =>
      have hstep : q43 k (m + 1 + 1) x =
          if ((x == 1) || (x == 5)) = true then m + 2 + 1
          else if ((x == 3) || (x == 9)) = true then m + 1 + 1
          else if (((x == 13) || (x == 17)) || ((x % 4 == 2) && decide (x / 4 < k))) = true then m + 1
          else 0 := by
        unfold q43
        have hgt : ¬ (m + 1 + 1 ≤ 1) := by omega
        simp [hgt]
      rw [hstep] at h
      by_cases h15 : ((x == 1) || (x == 5)) = true
      · simp only [h15, ↓reduceIte] at h
        obtain ⟨ts, hlen, hbd, hrest⟩ := ih (m + 2) h
        rcases ts with _ | ⟨t₁, _ | ⟨t₂, ts'⟩⟩
        · simp at hlen
        · simp at hlen
        · simp only [Bool.or_eq_true, beq_iff_eq] at h15
          rcases h15 with rfl | rfl
          · refine ⟨.add t₁ t₂ :: ts', by simpa using hlen, ?_, ?_⟩
            · intro t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · simp [OTerm.isBounded, hbd t₁ (by simp), hbd t₂ (by simp)]
              · exact hbd t (by simp [ht'])
            · simp [hrest, q41, List.append_assoc]
          · refine ⟨.mul t₁ t₂ :: ts', by simpa using hlen, ?_, ?_⟩
            · intro t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · simp [OTerm.isBounded, hbd t₁ (by simp), hbd t₂ (by simp)]
              · exact hbd t (by simp [ht'])
            · simp [hrest, q41, List.append_assoc]
      · simp only [h15, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h39 : ((x == 3) || (x == 9)) = true
        · simp only [h39, ↓reduceIte] at h
          obtain ⟨ts, hlen, hbd, hrest⟩ := ih (m + 1) h
          rcases ts with _ | ⟨t₁, ts'⟩
          · simp at hlen
          · simp only [Bool.or_eq_true, beq_iff_eq] at h39
            rcases h39 with rfl | rfl
            · refine ⟨.exp t₁ :: ts', by simpa using hlen, ?_, ?_⟩
              · intro t ht
                rcases List.mem_cons.mp ht with rfl | ht'
                · exact hbd t₁ (by simp)
                · exact hbd t (by simp [ht'])
              · simp [hrest, q41]
            · refine ⟨.neg t₁ :: ts', by simpa using hlen, ?_, ?_⟩
              · intro t ht
                rcases List.mem_cons.mp ht with rfl | ht'
                · exact hbd t₁ (by simp)
                · exact hbd t (by simp [ht'])
              · simp [hrest, q41]
        · simp only [h39, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hleaf : (((x == 13) || (x == 17)) || ((x % 4 == 2) && decide (x / 4 < k))) = true
          · simp only [hleaf, ↓reduceIte] at h
            obtain ⟨ts, hlen, hbd, hrest⟩ := ih m h
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hleaf
            rcases hleaf with (rfl | rfl) | ⟨hmod, hlt⟩
            · refine ⟨.zero :: ts, by simpa using hlen, ?_, by simp [hrest, q41]⟩
              intro t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · rfl
              · exact hbd t ht'
            · refine ⟨.one :: ts, by simpa using hlen, ?_, by simp [hrest, q41]⟩
              intro t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · rfl
              · exact hbd t ht'
            · refine ⟨.bvar (x / 4) :: ts, by simpa using hlen, ?_, ?_⟩
              · intro t ht
                rcases List.mem_cons.mp ht with rfl | ht'
                · simp [OTerm.isBounded, hlt]
                · exact hbd t ht'
              · simp only [List.flatMap_cons, q41, List.cons_append, List.nil_append]
                rw [← hrest]
                congr 1
                omega
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte] at h
            rw [q5] at h
            omega

lemma q6 (k : ℕ) (l : List ℕ) :
    q27 k l = true ↔ ∃ t : OTerm, t.isBounded k = true ∧ q41 t = l := by
  constructor
  · intro h
    unfold q27 at h
    rw [beq_iff_eq] at h
    obtain ⟨ts, hlen, hbd, hl⟩ := q4 k l 1 h
    rcases ts with _ | ⟨t, _ | _⟩
    · simp at hlen
    · refine ⟨t, hbd t (by simp), ?_⟩
      simpa using hl.symm
    · simp at hlen
  · rintro ⟨t, hbd, rfl⟩
    unfold q27
    rw [beq_iff_eq]
    exact q0 k t hbd 0

def q28 (k e : ℕ) : Bool :=
  (e % 2 == 0) &&
  ((e / 2).unpair.1 == k) &&
  match Encodable.decode (α := List ℕ) (e / 2).unpair.2 with
  | none => false
  | some l => (encode l == (e / 2).unpair.2) && q27 k l

lemma q7 (k e : ℕ) :
    q28 k e = true ↔
      ∃ t : OTerm, t.isBounded k = true ∧ e = 2 * Nat.pair k (encode (q41 t)) := by
  constructor
  · intro h
    unfold q28 at h
    rw [Denumerable.decode_eq_ofNat] at h
    simp only [Bool.and_eq_true, beq_iff_eq, Denumerable.encode_ofNat, true_and] at h
    rcases h with ⟨⟨heven, hfst⟩, hval⟩
    obtain ⟨t, ht, htl⟩ := (q6 k _).mp hval
    refine ⟨t, ht, ?_⟩
    have hp : Nat.pair k (encode (q41 t)) = e / 2 := by
      rw [← hfst, htl, Denumerable.encode_ofNat, Nat.pair_unpair]
    omega
  · rintro ⟨t, ht, rfl⟩
    unfold q28
    simp only [Nat.mul_mod_right, beq_self_eq_true, Nat.mul_div_right _ (by decide : 0 < 2),
      Nat.unpair_pair, encodek, Bool.and_true, Bool.true_and]
    exact (q6 k (q41 t)).mpr ⟨t, ht, rfl⟩

def q44 (st : Bool × List ℕ × List ℕ) : Bool × List ℕ × List ℕ :=
  let ok := st.1
  let stk := st.2.1
  let rem := st.2.2
  if !ok then (false, [], [])
  else if stk.length == 0 then
    if rem.length == 0 then (true, [], []) else (false, [], [])
  else if rem.length == 0 then (false, [], [])
  else
    let k := stk.getD 0 0
    let stk' := stk.tail
    let x := rem.getD 0 0
    let r1 := rem.tail
    if x == 3 then (true, k :: k :: stk', r1)
    else if x == 7 then (true, (k + 1) :: stk', r1)
    else if x == 4 * k + 11 then (true, stk', r1)
    else if x == 13 then
      if decide (4 ≤ rem.length) && (rem.getD 1 0 == 4 * k + 3) &&
          q28 k (rem.getD 2 0) && q28 k (rem.getD 3 0) then
        (true, stk', r1.tail.tail.tail)
      else (false, [], [])
    else if x % 2 == 0 then
      if decide (2 ≤ rem.length) && q28 k x && q28 k (rem.getD 1 0) then
        (true, stk', r1.tail)
      else (false, [], [])
    else (false, [], [])

def q29 (l : List ℕ) : Bool :=
  let res := q44^[l.length + 1] (true, [0], l)
  res.1 && (res.2.1.length == 0) && (res.2.2.length == 0)

lemma q34 : ∀ n, q44^[n] (false, [], []) = (false, [], [])
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    have : q44 (false, [], []) = (false, [], []) := rfl
    rw [this]
    exact q34 n

lemma q36 : ∀ n, q44^[n] (true, [], []) = (true, [], [])
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    have : q44 (true, [], []) = (true, [], []) := rfl
    rw [this]
    exact q36 n

lemma q14 (φ : OForm) :
    ∀ (k : ℕ) (_ : φ.isBounded k = true) (stk rem : List ℕ),
      ∃ m ≤ (q42 k φ).length,
        q44^[m] (true, k :: stk, q42 k φ ++ rem) = (true, stk, rem) := by
  induction φ with
  | bot =>
    intro k _ stk rem
    refine ⟨1, by simp [q42], ?_⟩
    simp only [Function.iterate_one, q42, List.cons_append, List.nil_append, q44]
    have h1 : 4 * k + 11 ≠ 3 := by omega
    have h2 : 4 * k + 11 ≠ 7 := by omega
    simp [h1, h2]
  | eq t₁ t₂ =>
    intro k hbd stk rem
    simp only [OForm.isBounded, Bool.and_eq_true] at hbd
    have hv1 : q28 k (2 * Nat.pair k (encode (q41 t₁))) = true :=
      (q7 _ _).mpr ⟨t₁, hbd.1, rfl⟩
    have hv2 : q28 k (2 * Nat.pair k (encode (q41 t₂))) = true :=
      (q7 _ _).mpr ⟨t₂, hbd.2, rfl⟩
    refine ⟨1, by simp [q42], ?_⟩
    simp only [Function.iterate_one, q42, List.cons_append, List.nil_append, q44]
    have h1 : 2 * Nat.pair k (encode (q41 t₁)) ≠ 3 := by omega
    have h2 : 2 * Nat.pair k (encode (q41 t₁)) ≠ 7 := by omega
    have h3 : 2 * Nat.pair k (encode (q41 t₁)) ≠ 4 * k + 11 := by omega
    have h4 : 2 * Nat.pair k (encode (q41 t₁)) ≠ 13 := by omega
    have h5 : (2 * Nat.pair k (encode (q41 t₁))) % 2 = 0 := by omega
    simp [h1, h2, h3, h4, h5, hv1, hv2]
  | le t₁ t₂ =>
    intro k hbd stk rem
    simp only [OForm.isBounded, Bool.and_eq_true] at hbd
    have hv1 : q28 k (2 * Nat.pair k (encode (q41 t₁))) = true :=
      (q7 _ _).mpr ⟨t₁, hbd.1, rfl⟩
    have hv2 : q28 k (2 * Nat.pair k (encode (q41 t₂))) = true :=
      (q7 _ _).mpr ⟨t₂, hbd.2, rfl⟩
    refine ⟨1, by simp [q42], ?_⟩
    simp only [Function.iterate_one, q42, List.cons_append, List.nil_append, q44]
    have h3 : 4 * k ≠ 2 := by omega
    simp [h3, hv1, hv2]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro k hbd stk rem
    simp only [OForm.isBounded, Bool.and_eq_true] at hbd
    obtain ⟨m₁, hm₁, hst₁⟩ := ih₁ k hbd.1 (k :: stk) (q42 k φ₂ ++ rem)
    obtain ⟨m₂, hm₂, hst₂⟩ := ih₂ k hbd.2 stk rem
    refine ⟨1 + m₁ + m₂, ?_, ?_⟩
    · simp only [q42, List.length_cons, List.length_append]
      omega
    · rw [show 1 + m₁ + m₂ = m₂ + (m₁ + 1) by omega,
        Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
      have h0 : q44 (true, k :: stk, q42 k (.imp φ₁ φ₂) ++ rem) =
          (true, k :: k :: stk, q42 k φ₁ ++ (q42 k φ₂ ++ rem)) := by
        simp [q42, q44, List.append_assoc]
      rw [h0, hst₁, hst₂]
  | all m φ₁ ih =>
    intro k hbd stk rem
    simp only [OForm.isBounded, Bool.and_eq_true, decide_eq_true_eq] at hbd
    obtain ⟨rfl, hbd₁⟩ := hbd
    obtain ⟨m₁, hm₁, hst₁⟩ := ih (m + 1) hbd₁ stk rem
    refine ⟨1 + m₁, ?_, ?_⟩
    · simp only [q42, List.length_cons]
      omega
    · rw [show 1 + m₁ = m₁ + 1 by omega, Function.iterate_add_apply, Function.iterate_one]
      have h0 : q44 (true, m :: stk, q42 m (.all m φ₁) ++ rem) =
          (true, (m + 1) :: stk, q42 (m + 1) φ₁ ++ rem) := by
        simp [q42, q44]
      rw [h0, hst₁]

lemma q35 :
    ∀ (N : ℕ) (stk rem : List ℕ),
      q44^[N] (true, stk, rem) = (true, [], []) →
        ∃ φs : List OForm, φs.length = stk.length ∧
          (∀ p ∈ stk.zip φs, p.2.isBounded p.1 = true) ∧
          rem = (stk.zip φs).flatMap (fun p => q42 p.1 p.2) := by
  intro N
  induction N with
  | zero =>
    intro stk rem h
    simp only [Function.iterate_zero, id_eq, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl, rfl⟩
    exact ⟨[], rfl, by simp, rfl⟩
  | succ N ih =>
    intro stk rem h
    rw [Function.iterate_succ_apply] at h
    cases stk with
    | nil =>
      cases rem with
      | nil => exact ⟨[], rfl, by simp, rfl⟩
      | cons x r1 =>
        have h0 : q44 (true, [], x :: r1) = (false, [], []) := by simp [q44]
        rw [h0, q34] at h
        simp at h
    | cons k stk' =>
      cases rem with
      | nil =>
        have h0 : q44 (true, k :: stk', []) = (false, [], []) := by simp [q44]
        rw [h0, q34] at h
        simp at h
      | cons x r1 =>
        have hstep : q44 (true, k :: stk', x :: r1) =
            if (x == 3) = true then (true, k :: k :: stk', r1)
            else if (x == 7) = true then (true, (k + 1) :: stk', r1)
            else if (x == 4 * k + 11) = true then (true, stk', r1)
            else if (x == 13) = true then
              if (decide (4 ≤ (x :: r1).length) && ((x :: r1).getD 1 0 == 4 * k + 3) &&
                  q28 k ((x :: r1).getD 2 0) && q28 k ((x :: r1).getD 3 0)) = true then
                (true, stk', r1.tail.tail.tail)
              else (false, [], [])
            else if (x % 2 == 0) = true then
              if (decide (2 ≤ (x :: r1).length) && q28 k x && q28 k ((x :: r1).getD 1 0)) = true then
                (true, stk', r1.tail)
              else (false, [], [])
            else (false, [], []) := by
          unfold q44
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons,
            Nat.add_one_ne_zero, beq_iff_eq, List.getD_cons_zero, List.tail_cons]
        rw [hstep] at h
        simp only [beq_iff_eq] at h
        by_cases hx3 : x = 3
        · subst hx3
          simp only [↓reduceIte] at h
          obtain ⟨φs, hlen, hbd, hrem⟩ := ih (k :: k :: stk') r1 h
          rcases φs with _ | ⟨φ₁, _ | ⟨φ₂, φs'⟩⟩
          · simp at hlen
          · simp at hlen
          · refine ⟨.imp φ₁ φ₂ :: φs', by simpa using hlen, ?_, ?_⟩
            · intro p hp
              simp only [List.zip_cons_cons, List.mem_cons] at hp
              rcases hp with rfl | hp'
              · simp [OForm.isBounded, hbd (k, φ₁) (by simp), hbd (k, φ₂) (by simp)]
              · exact hbd p (by simp [hp'])
            · simp [hrem, q42, List.append_assoc]
        · simp only [hx3, ↓reduceIte] at h
          by_cases hx7 : x = 7
          · subst hx7
            simp only [↓reduceIte] at h
            obtain ⟨φs, hlen, hbd, hrem⟩ := ih ((k + 1) :: stk') r1 h
            rcases φs with _ | ⟨φ₁, φs'⟩
            · simp at hlen
            · refine ⟨.all k φ₁ :: φs', by simpa using hlen, ?_, ?_⟩
              · intro p hp
                simp only [List.zip_cons_cons, List.mem_cons] at hp
                rcases hp with rfl | hp'
                · simp [OForm.isBounded, hbd (k + 1, φ₁) (by simp)]
                · exact hbd p (by simp [hp'])
              · simp [hrem, q42]
          · simp only [hx7, ↓reduceIte] at h
            by_cases hxbot : x = 4 * k + 11
            · subst hxbot
              simp only [↓reduceIte] at h
              obtain ⟨φs', hlen, hbd, hrem⟩ := ih stk' r1 h
              refine ⟨.bot :: φs', by simpa using hlen, ?_, by simp [hrem, q42]⟩
              intro p hp
              simp only [List.zip_cons_cons, List.mem_cons] at hp
              rcases hp with rfl | hp'
              · rfl
              · exact hbd p hp'
            · simp only [hxbot, ↓reduceIte] at h
              by_cases hx13 : x = 13
              · subst hx13
                simp only [↓reduceIte] at h
                split_ifs at h with hcond
                · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                  obtain ⟨⟨⟨hlen4, hc⟩, ht1⟩, ht2⟩ := hcond
                  rcases r1 with _ | ⟨c, _ | ⟨e₁, _ | ⟨e₂, r4⟩⟩⟩
                  · simp at hlen4
                  · simp at hlen4
                  · simp at hlen4
                  · simp only [List.getD_cons_succ, List.getD_cons_zero] at hc ht1 ht2
                    simp only [List.tail_cons] at h
                    subst hc
                    obtain ⟨t₁, ht1b, rfl⟩ := (q7 k e₁).mp ht1
                    obtain ⟨t₂, ht2b, rfl⟩ := (q7 k e₂).mp ht2
                    obtain ⟨φs', hlen, hbd, hrem⟩ := ih stk' r4 h
                    refine ⟨.le t₁ t₂ :: φs', by simpa using hlen, ?_, by simp [hrem, q42]⟩
                    intro p hp
                    simp only [List.zip_cons_cons, List.mem_cons] at hp
                    rcases hp with rfl | hp'
                    · simp [OForm.isBounded, ht1b, ht2b]
                    · exact hbd p hp'
                · rw [q34] at h; simp at h
              · simp only [hx13, ↓reduceIte] at h
                by_cases hxeven : x % 2 = 0
                · simp only [hxeven, ↓reduceIte] at h
                  split_ifs at h with hcond
                  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                    obtain ⟨⟨hlen2, ht1⟩, ht2⟩ := hcond
                    rcases r1 with _ | ⟨e₂, r2⟩
                    · simp at hlen2
                    · simp only [List.getD_cons_succ, List.getD_cons_zero] at ht2
                      simp only [List.tail_cons] at h
                      obtain ⟨t₁, ht1b, rfl⟩ := (q7 k x).mp ht1
                      obtain ⟨t₂, ht2b, rfl⟩ := (q7 k e₂).mp ht2
                      obtain ⟨φs', hlen, hbd, hrem⟩ := ih stk' r2 h
                      refine ⟨.eq t₁ t₂ :: φs', by simpa using hlen, ?_, by simp [hrem, q42]⟩
                      intro p hp
                      simp only [List.zip_cons_cons, List.mem_cons] at hp
                      rcases hp with rfl | hp'
                      · simp [OForm.isBounded, ht1b, ht2b]
                      · exact hbd p hp'
                  · rw [q34] at h; simp at h
                · simp only [hxeven, ↓reduceIte] at h
                  rw [q34] at h; simp at h

lemma q8 (l : List ℕ) :
    q29 l = true ↔ ∃ φ : OForm, φ.isBounded 0 = true ∧ q42 0 φ = l := by
  constructor
  · intro h
    unfold q29 at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.length_eq_zero_iff] at h
    have hst : q44^[l.length + 1] (true, [0], l) = (true, [], []) :=
      Prod.ext h.1.1 (Prod.ext h.1.2 h.2)
    obtain ⟨φs, hlen, hbd, hl⟩ := q35 (l.length + 1) [0] l hst
    rcases φs with _ | ⟨φ, _ | _⟩
    · simp at hlen
    · refine ⟨φ, hbd (0, φ) (by simp), ?_⟩
      simpa using hl.symm
    · simp at hlen
  · rintro ⟨φ, hbd, rfl⟩
    unfold q29
    obtain ⟨m, hm, hstep⟩ := q14 φ 0 hbd [] []
    have hfull : q44^[(q42 0 φ).length + 1] (true, [0], q42 0 φ) = (true, [], []) := by
      have hsplit : (q42 0 φ).length + 1 = ((q42 0 φ).length + 1 - m) + m := by omega
      rw [hsplit, Function.iterate_add_apply]
      simpa [List.append_nil] using (by rw [show q42 0 φ = q42 0 φ ++ [] by simp, hstep, q36])
    simp [hfull]

/- ## Section 3: Sentence decoding and implication folding -/

def q39 (n : ℕ) : Option (List ℕ) :=
  match Encodable.decode (α := List ℕ) n with
  | none => none
  | some l => if (encode l == n) && q29 l then some l else none

lemma q30 (n : ℕ) (l : List ℕ) :
    q39 n = some l ↔ ∃ φ : L.Sentence, encode φ = n ∧ q42 0 (q47 φ) = l := by
  constructor
  · intro h
    unfold q39 at h
    rw [Denumerable.decode_eq_ofNat] at h
    simp only [Denumerable.encode_ofNat, beq_self_eq_true, Bool.true_and] at h
    split_ifs at h with hv
    · simp only [Option.some.injEq] at h
      subst h
      obtain ⟨φo, hbd, hfl⟩ := (q8 _).mp hv
      refine ⟨q55 φo hbd, ?_, ?_⟩
      · rw [q17 φo hbd, hfl, Denumerable.encode_ofNat]
      · rw [q38 φo hbd, hfl]
  · rintro ⟨φ, rfl, rfl⟩
    unfold q39
    rw [q12 φ, encodek]
    have hv : q29 (q42 0 (q47 φ)) = true :=
      (q8 _).mpr ⟨q47 φ, q15 φ, rfl⟩
    simp [hv]

def q45 (acc : Option (List ℕ)) (c : ℕ) : Option (List ℕ) :=
  match acc with
  | none => none
  | some χl =>
    match q39 c with
    | none => none
    | some ψl => some (3 :: (ψl ++ χl))

def q46 (p : List ℕ × ℕ × Bool) : Option ℕ :=
  match q39 p.2.1 with
  | none => none
  | some φl =>
    let init : Option (List ℕ) := some (if p.2.2 then φl else 3 :: (φl ++ [11]))
    (p.1.reverse.foldl q45 init).map encode

lemma q13 (a : List ℕ) (χ : L.Sentence) (l : List ℕ) :
    a.reverse.foldl q45 (some (q42 0 (q47 χ))) = some l ↔
      ∃ Γ : List L.Sentence, Γ.map encode = a ∧
        q42 0 (q47 (Γ.foldr (fun ψ ξ => ψ.imp ξ) χ)) = l := by
  rw [List.foldl_reverse]
  change a.foldr (fun x acc => q45 acc x) (some (q42 0 (q47 χ))) = some l ↔ _
  induction a generalizing l with
  | nil =>
    simp only [List.foldr_nil, Option.some.injEq]
    constructor
    · intro h
      exact ⟨[], rfl, h⟩
    · rintro ⟨Γ, hΓ, hl⟩
      cases Γ with
      | nil => simpa using hl
      | cons _ _ => simp at hΓ
  | cons c a' ih =>
    simp only [List.foldr_cons]
    constructor
    · intro h
      cases htail : a'.foldr (fun x acc => q45 acc x) (some (q42 0 (q47 χ))) with
      | none => rw [htail] at h; simp [q45] at h
      | some χl =>
        rw [htail] at h
        simp only [q45] at h
        cases hc : q39 c with
        | none => simp [hc] at h
        | some ψl =>
          simp only [hc, Option.some.injEq] at h
          obtain ⟨ψ, hψenc, hψl⟩ := (q30 c ψl).mp hc
          obtain ⟨Γ', hΓ', hχl⟩ := (ih χl).mp htail
          refine ⟨ψ :: Γ', by simp [hψenc, hΓ'], ?_⟩
          simp only [List.foldr_cons, q47, q42, hψl, hχl, h]
    · rintro ⟨Γ, hΓ, hl⟩
      cases Γ with
      | nil => simp at hΓ
      | cons ψ Γ' =>
        simp only [List.map_cons, List.cons.injEq] at hΓ
        rcases hΓ with ⟨rfl, rfl⟩
        have htail := (ih (q42 0 (q47 (Γ'.foldr (fun ψ ξ => ψ.imp ξ) χ)))).mpr
          ⟨Γ', rfl, rfl⟩
        have hc := (q30 (encode ψ) (q42 0 (q47 ψ))).mpr ⟨ψ, rfl, rfl⟩
        rw [htail]
        simp only [q45, hc, Option.some.injEq]
        simpa [q47, q42] using hl

lemma q37 (a : List ℕ) (n : ℕ) (b : Bool) (m : ℕ) :
    q46 (a, n, b) = some m ↔
      ∃ (Γ : List L.Sentence) (φ : L.Sentence),
        Γ.map encode = a ∧ encode φ = n ∧
        encode (Γ.foldr (fun ψ χ => ψ.imp χ) (if b then φ else φ.not)) = m := by
  constructor
  · intro h
    unfold q46 at h
    cases hn : q39 n with
    | none => simp [hn] at h
    | some φl =>
      simp only [hn, Option.map_eq_some_iff] at h
      obtain ⟨l, hl, rfl⟩ := h
      obtain ⟨φ, hφenc, hφl⟩ := (q30 n φl).mp hn
      have hinit : (if b then φl else 3 :: (φl ++ [11])) =
          q42 0 (q47 (if b then φ else φ.not)) := by
        cases b
        · simp [Formula.not, BoundedFormula.not, q47, q42, hφl]
        · simp [hφl]
      rw [hinit] at hl
      obtain ⟨Γ, hΓ, hres⟩ := (q13 a (if b then φ else φ.not) l).mp hl
      refine ⟨Γ, φ, hΓ, hφenc, ?_⟩
      rw [q12, hres]
  · rintro ⟨Γ, φ, rfl, rfl, rfl⟩
    unfold q46
    have hn : q39 (encode φ) = some (q42 0 (q47 φ)) :=
      (q30 _ _).mpr ⟨φ, rfl, rfl⟩
    simp only [hn]
    have hinit : (if b then q42 0 (q47 φ) else 3 :: (q42 0 (q47 φ) ++ [11])) =
        q42 0 (q47 (if b then φ else φ.not)) := by
      cases b
      · simp [Formula.not, BoundedFormula.not, q47, q42]
      · rfl
    rw [hinit]
    have hfold := (q13 (Γ.map encode) (if b then φ else φ.not)
      (q42 0 (q47 (Γ.foldr (fun ψ χ => ψ.imp χ) (if b then φ else φ.not))))).mpr
      ⟨Γ, rfl, rfl⟩
    rw [hfold]
    simp [q12]

/- ## Section 4: `Primrec` and `Computable` proofs -/

lemma q18 {α β : Type*} [Primcodable α] [Primcodable β]
    {c : α → Bool} {f g : α → β} (hc : Primrec c) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => if c a = true then f a else g a :=
  (Primrec.cond hc hf hg).of_eq fun a => by cases h : c a <;> simp [h]

lemma q19 : Primrec Bool.not := Primrec.dom_bool Bool.not
lemma q20 : Primrec₂ Bool.and := Primrec.dom_bool₂ Bool.and
lemma q31 : Primrec₂ Bool.or := Primrec.dom_bool₂ Bool.or

lemma q32 {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {x : α → β} {f : α → β → β}
    (hn : Primrec n) (hx : Primrec x) (hf : Primrec₂ f) :
    Primrec fun a => (f a)^[n a] (x a) := by
  have h1 : Primrec fun a => (n a).rec (motive := fun _ => β) (x a) (fun _ ih => f a ih) :=
    Primrec.nat_rec' hn hx (hf.comp Primrec.fst (Primrec.snd.comp Primrec.snd)).to₂
  refine h1.of_eq fun a => ?_
  generalize n a = k
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ← ih]

lemma q21 : Primrec fun p : ℕ × (ℕ × ℕ) => q43 p.1 p.2.1 p.2.2 := by
  have hk : Primrec fun p : ℕ × (ℕ × ℕ) => p.1 := Primrec.fst
  have ha : Primrec fun p : ℕ × (ℕ × ℕ) => p.2.1 := Primrec.fst.comp Primrec.snd
  have hx : Primrec fun p : ℕ × (ℕ × ℕ) => p.2.2 := Primrec.snd.comp Primrec.snd
  have hle1 : Primrec fun p : ℕ × (ℕ × ℕ) => decide (p.2.1 ≤ 1) :=
    (PrimrecRel.decide Primrec.nat_le).comp ha (Primrec.const 1)
  have h15 : Primrec fun p : ℕ × (ℕ × ℕ) => (p.2.2 == 1) || (p.2.2 == 5) :=
    q31.comp (Primrec.beq.comp hx (Primrec.const 1)) (Primrec.beq.comp hx (Primrec.const 5))
  have h39 : Primrec fun p : ℕ × (ℕ × ℕ) => (p.2.2 == 3) || (p.2.2 == 9) :=
    q31.comp (Primrec.beq.comp hx (Primrec.const 3)) (Primrec.beq.comp hx (Primrec.const 9))
  have hmod : Primrec fun p : ℕ × (ℕ × ℕ) => p.2.2 % 4 == 2 :=
    Primrec.beq.comp (Primrec.nat_mod.comp hx (Primrec.const 4)) (Primrec.const 2)
  have hdiv : Primrec fun p : ℕ × (ℕ × ℕ) => decide (p.2.2 / 4 < p.1) :=
    (PrimrecRel.decide Primrec.nat_lt).comp (Primrec.nat_div.comp hx (Primrec.const 4)) hk
  have hleaf : Primrec fun p : ℕ × (ℕ × ℕ) =>
      ((p.2.2 == 13) || (p.2.2 == 17)) || ((p.2.2 % 4 == 2) && decide (p.2.2 / 4 < p.1)) :=
    q31.comp
      (q31.comp (Primrec.beq.comp hx (Primrec.const 13)) (Primrec.beq.comp hx (Primrec.const 17)))
      (q20.comp hmod hdiv)
  exact q18 hle1 (Primrec.const 0)
    (q18 h15 (Primrec.nat_add.comp ha (Primrec.const 1))
      (q18 h39 ha
        (q18 hleaf (Primrec.nat_sub.comp ha (Primrec.const 1)) (Primrec.const 0))))

lemma q1 : Primrec₂ q27 := by
  have hfold : Primrec fun p : ℕ × List ℕ => p.2.foldl (q43 p.1) 2 :=
    Primrec.list_foldl Primrec.snd (Primrec.const 2)
      (q21.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  exact (Primrec.beq.comp hfold (Primrec.const 1)).to₂

lemma q2 : Primrec₂ q28 := by
  have hk : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have he : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have hdiv2 : Primrec fun p : ℕ × ℕ => p.2 / 2 := Primrec.nat_div.comp he (Primrec.const 2)
  have hu1 : Primrec fun p : ℕ × ℕ => (p.2 / 2).unpair.1 := Primrec.fst.comp (Primrec.unpair.comp hdiv2)
  have hu2 : Primrec fun p : ℕ × ℕ => (p.2 / 2).unpair.2 := Primrec.snd.comp (Primrec.unpair.comp hdiv2)
  have hdec : Primrec fun p : ℕ × ℕ => Encodable.decode (α := List ℕ) (p.2 / 2).unpair.2 :=
    Primrec.decode.comp hu2
  have hopt : Primrec fun p : ℕ × ℕ =>
      match Encodable.decode (α := List ℕ) (p.2 / 2).unpair.2 with
      | none => false
      | some l => (encode l == (p.2 / 2).unpair.2) && q27 p.1 l := by
    refine (Primrec.option_casesOn hdec (Primrec.const false)
      (q20.comp
        (Primrec.beq.comp (Primrec.encode.comp Primrec.snd) (hu2.comp Primrec.fst))
        (q1.comp (hk.comp Primrec.fst) Primrec.snd)).to₂).of_eq fun p => ?_
    cases Encodable.decode (α := List ℕ) (p.2 / 2).unpair.2 <;> rfl
  exact (q20.comp
    (q20.comp
      (Primrec.beq.comp (Primrec.nat_mod.comp he (Primrec.const 2)) (Primrec.const 0))
      (Primrec.beq.comp hu1 hk))
    hopt).to₂

lemma q22 : Primrec q44 := by
  let S := Bool × List ℕ × List ℕ
  have hok : Primrec fun st : S => st.1 := Primrec.fst
  have hstk : Primrec fun st : S => st.2.1 := Primrec.fst.comp Primrec.snd
  have hrem : Primrec fun st : S => st.2.2 := Primrec.snd.comp Primrec.snd
  have hstkLen : Primrec fun st : S => st.2.1.length := Primrec.list_length.comp hstk
  have hremLen : Primrec fun st : S => st.2.2.length := Primrec.list_length.comp hrem
  have hk : Primrec fun st : S => st.2.1.getD 0 0 :=
    (Primrec.list_getD 0).comp hstk (Primrec.const 0)
  have hstk' : Primrec fun st : S => st.2.1.tail := Primrec.list_tail.comp hstk
  have hx : Primrec fun st : S => st.2.2.getD 0 0 :=
    (Primrec.list_getD 0).comp hrem (Primrec.const 0)
  have hr1 : Primrec fun st : S => st.2.2.tail := Primrec.list_tail.comp hrem
  have hr2 : Primrec fun st : S => st.2.2.tail.tail := Primrec.list_tail.comp hr1
  have hr4 : Primrec fun st : S => st.2.2.tail.tail.tail.tail :=
    Primrec.list_tail.comp (Primrec.list_tail.comp hr2)
  have hget1 : Primrec fun st : S => st.2.2.getD 1 0 :=
    (Primrec.list_getD 0).comp hrem (Primrec.const 1)
  have hget2 : Primrec fun st : S => st.2.2.getD 2 0 :=
    (Primrec.list_getD 0).comp hrem (Primrec.const 2)
  have hget3 : Primrec fun st : S => st.2.2.getD 3 0 :=
    (Primrec.list_getD 0).comp hrem (Primrec.const 3)
  have hfail : Primrec fun _ : S => (false, ([] : List ℕ), ([] : List ℕ)) :=
    Primrec.const (false, [], [])
  have hdone : Primrec fun _ : S => (true, ([] : List ℕ), ([] : List ℕ)) :=
    Primrec.const (true, [], [])
  have h4k : Primrec fun st : S => 4 * st.2.1.getD 0 0 :=
    Primrec.nat_mul.comp (Primrec.const 4) hk
  have h4k11 : Primrec fun st : S => 4 * st.2.1.getD 0 0 + 11 :=
    Primrec.nat_add.comp h4k (Primrec.const 11)
  have h4k3 : Primrec fun st : S => 4 * st.2.1.getD 0 0 + 3 :=
    Primrec.nat_add.comp h4k (Primrec.const 3)
  have h_imp : Primrec fun st : S => (true, st.2.1.getD 0 0 :: st.2.1.getD 0 0 :: st.2.1.tail, st.2.2.tail) :=
    (Primrec.const true).pair ((Primrec.list_cons.comp hk (Primrec.list_cons.comp hk hstk')).pair hr1)
  have h_all : Primrec fun st : S => (true, (st.2.1.getD 0 0 + 1) :: st.2.1.tail, st.2.2.tail) :=
    (Primrec.const true).pair
      ((Primrec.list_cons.comp (Primrec.nat_add.comp hk (Primrec.const 1)) hstk').pair hr1)
  have h_bot : Primrec fun st : S => (true, st.2.1.tail, st.2.2.tail) :=
    (Primrec.const true).pair (hstk'.pair hr1)
  have h_le_cond : Primrec fun st : S =>
      decide (4 ≤ st.2.2.length) && (st.2.2.getD 1 0 == 4 * st.2.1.getD 0 0 + 3) &&
        q28 (st.2.1.getD 0 0) (st.2.2.getD 2 0) &&
        q28 (st.2.1.getD 0 0) (st.2.2.getD 3 0) :=
    q20.comp
      (q20.comp
        (q20.comp
          ((PrimrecRel.decide Primrec.nat_le).comp (Primrec.const 4) hremLen)
          (Primrec.beq.comp hget1 h4k3))
        (q2.comp hk hget2))
      (q2.comp hk hget3)
  have h_le : Primrec fun st : S => (true, st.2.1.tail, st.2.2.tail.tail.tail.tail) :=
    (Primrec.const true).pair (hstk'.pair hr4)
  have h_eq_cond : Primrec fun st : S =>
      decide (2 ≤ st.2.2.length) &&
        q28 (st.2.1.getD 0 0) (st.2.2.getD 0 0) &&
        q28 (st.2.1.getD 0 0) (st.2.2.getD 1 0) :=
    q20.comp
      (q20.comp
        ((PrimrecRel.decide Primrec.nat_le).comp (Primrec.const 2) hremLen)
        (q2.comp hk hx))
      (q2.comp hk hget1)
  have h_eq : Primrec fun st : S => (true, st.2.1.tail, st.2.2.tail.tail) :=
    (Primrec.const true).pair (hstk'.pair hr2)
  exact q18 (q19.comp hok) hfail <|
    q18 (Primrec.beq.comp hstkLen (Primrec.const 0))
      (q18 (Primrec.beq.comp hremLen (Primrec.const 0)) hdone hfail) <|
    q18 (Primrec.beq.comp hremLen (Primrec.const 0)) hfail <|
    q18 (Primrec.beq.comp hx (Primrec.const 3)) h_imp <|
    q18 (Primrec.beq.comp hx (Primrec.const 7)) h_all <|
    q18 (Primrec.beq.comp hx h4k11) h_bot <|
    q18 (Primrec.beq.comp hx (Primrec.const 13))
      (q18 h_le_cond h_le hfail) <|
    q18 (Primrec.beq.comp (Primrec.nat_mod.comp hx (Primrec.const 2)) (Primrec.const 0))
      (q18 h_eq_cond h_eq hfail) hfail

lemma q3 : Primrec q29 := by
  have hiter : Primrec fun l : List ℕ => q44^[l.length + 1] (true, [0], l) :=
    q32
      (Primrec.nat_add.comp Primrec.list_length (Primrec.const 1))
      ((Primrec.const true).pair ((Primrec.const [0]).pair Primrec.id))
      (q22.comp Primrec.snd).to₂
  exact q20.comp
    (q20.comp
      (Primrec.fst.comp hiter)
      (Primrec.beq.comp (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp hiter)))
        (Primrec.const 0)))
    (Primrec.beq.comp (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp hiter)))
      (Primrec.const 0))

lemma q9 : Primrec q39 := by
  have hbody : Primrec fun p : ℕ × List ℕ =>
      if ((encode p.2 == p.1) && q29 p.2) = true then some p.2 else none :=
    q18
      (q20.comp
        (Primrec.beq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst)
        (q3.comp Primrec.snd))
      (Primrec.option_some.comp Primrec.snd)
      (Primrec.const none)
  refine (Primrec.option_casesOn Primrec.decode (Primrec.const none) hbody.to₂).of_eq fun n => ?_
  unfold q39
  cases Encodable.decode (α := List ℕ) n <;> rfl

lemma q23 : Primrec₂ q45 := by
  have hinner : Primrec fun p : (Option (List ℕ) × ℕ) × List ℕ =>
      match q39 p.1.2 with
      | none => none
      | some ψl => some (3 :: (ψl ++ p.2)) := by
    refine (Primrec.option_casesOn
      (q9.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.const none)
      (Primrec.option_some.comp
        (Primrec.list_cons.comp (Primrec.const 3)
          (Primrec.list_append.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))).to₂).of_eq fun p => ?_
    cases q39 p.1.2 <;> rfl
  refine (Primrec.option_casesOn Primrec.fst (Primrec.const none) hinner.to₂).to₂.of_eq fun acc c => ?_
  unfold q45
  cases acc <;> rfl

lemma q24 : Primrec q46 := by
  let P := List ℕ × ℕ × Bool
  have ha : Primrec fun p : P => p.1 := Primrec.fst
  have hn : Primrec fun p : P => p.2.1 := Primrec.fst.comp Primrec.snd
  have hb : Primrec fun p : P => p.2.2 := Primrec.snd.comp Primrec.snd
  have hinner : Primrec fun q : P × List ℕ =>
      let init : Option (List ℕ) := some (if q.1.2.2 then q.2 else 3 :: (q.2 ++ [11]))
      (q.1.1.reverse.foldl q45 init).map encode := by
    have hinit : Primrec fun q : P × List ℕ =>
        (some (if q.1.2.2 = true then q.2 else 3 :: (q.2 ++ [11])) : Option (List ℕ)) :=
      Primrec.option_some.comp <|
        q18 (hb.comp Primrec.fst) Primrec.snd
          (Primrec.list_cons.comp (Primrec.const 3)
            (Primrec.list_append.comp Primrec.snd (Primrec.const [11])))
    have hfold : Primrec fun q : P × List ℕ =>
        q.1.1.reverse.foldl q45 (some (if q.1.2.2 = true then q.2 else 3 :: (q.2 ++ [11]))) :=
      Primrec.list_foldl
        (Primrec.list_reverse.comp (ha.comp Primrec.fst))
        hinit
        (q23.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    exact (Primrec.option_map hfold (Primrec.encode.comp Primrec.snd).to₂).of_eq fun q => by
      cases q.1.2.2 <;> rfl
  refine (Primrec.option_casesOn (q9.comp hn) (Primrec.const none) hinner.to₂).of_eq fun p => ?_
  unfold q46
  cases q39 p.2.1 <;> rfl

end OMA.TarskiH3R1H2

open OMA.TarskiH3R1H2 in
theorem OMA.solution :
    OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R1_H3_R1.H2 :=
  ⟨q46, q24.to_comp, q37⟩
