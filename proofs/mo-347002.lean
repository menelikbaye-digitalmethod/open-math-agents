import OMAStatements.S_mo_347002
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

namespace OMA_mo_347002

open Finset OMA.S_mo_347002

/-! ### Part 1: Vector space and algebra laws for `CayleyDickson n` -/

private noncomputable local instance cdAddCommGroup : (n : ℕ) → AddCommGroup (CayleyDickson n)
  | 0 => inferInstanceAs (AddCommGroup ℝ)
  | n + 1 =>
    letI := cdAddCommGroup n
    Prod.instAddCommGroup

private noncomputable local instance cdModule : (n : ℕ) → Module ℝ (CayleyDickson n)
  | 0 => inferInstanceAs (Module ℝ ℝ)
  | n + 1 =>
    letI := cdAddCommGroup n
    letI := cdModule n
    Prod.instModule

private lemma cdZero_eq (n : ℕ) : cdZero n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext ih ih

private lemma cdAdd_eq (n : ℕ) (x y : CayleyDickson n) : cdAdd n x y = x + y := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext (ih x.1 y.1) (ih x.2 y.2)

private lemma cdNeg_eq (n : ℕ) (x : CayleyDickson n) : cdNeg n x = -x := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext (ih x.1) (ih x.2)

private lemma cdConj_add (n : ℕ) (x y : CayleyDickson n) :
    cdConjugate n (x + y) = cdConjugate n x + cdConjugate n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Prod.ext (ih x.1 y.1)
    change cdNeg n (x.2 + y.2) = cdNeg n x.2 + cdNeg n y.2
    rw [cdNeg_eq, cdNeg_eq, cdNeg_eq, neg_add]

private lemma cdConj_smul (n : ℕ) (r : ℝ) (x : CayleyDickson n) :
    cdConjugate n (r • x) = r • cdConjugate n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Prod.ext (ih x.1)
    change cdNeg n (r • x.2) = r • cdNeg n x.2
    rw [cdNeg_eq, cdNeg_eq, smul_neg]

private lemma cdConj_zero (n : ℕ) : cdConjugate n 0 = 0 := by
  have h := cdConj_smul n 0 0
  simpa using h

private lemma cdConj_one (n : ℕ) : cdConjugate n (cdOne n) = cdOne n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Prod.ext ih
    change cdNeg n (cdZero n) = cdZero n
    rw [cdNeg_eq, cdZero_eq, neg_zero]

private lemma cdMul_bilinear (n : ℕ) :
    (∀ x₁ x₂ y : CayleyDickson n, cdMul n (x₁ + x₂) y = cdMul n x₁ y + cdMul n x₂ y) ∧
    (∀ x y₁ y₂ : CayleyDickson n, cdMul n x (y₁ + y₂) = cdMul n x y₁ + cdMul n x y₂) ∧
    (∀ (r : ℝ) (x y : CayleyDickson n), cdMul n (r • x) y = r • cdMul n x y) ∧
    (∀ (r : ℝ) (x y : CayleyDickson n), cdMul n x (r • y) = r • cdMul n x y) := by
  induction n with
  | zero =>
    refine ⟨fun x₁ x₂ y => add_mul x₁ x₂ y, fun x y₁ y₂ => mul_add x y₁ y₂,
      fun r x y => mul_assoc r x y, fun r x y => by show x * (r * y) = r * (x * y); ring⟩
  | succ n ih =>
    rcases ih with ⟨hal, har, hsl, hsr⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x₁ x₂ y
      apply Prod.ext
      · change cdAdd n (cdMul n (x₁.1 + x₂.1) y.1)
            (cdNeg n (cdMul n (cdConjugate n y.2) (x₁.2 + x₂.2))) =
          cdAdd n (cdMul n x₁.1 y.1) (cdNeg n (cdMul n (cdConjugate n y.2) x₁.2)) +
          cdAdd n (cdMul n x₂.1 y.1) (cdNeg n (cdMul n (cdConjugate n y.2) x₂.2))
        simp only [cdAdd_eq, cdNeg_eq, hal, har, neg_add]
        abel
      · change cdAdd n (cdMul n y.2 (x₁.1 + x₂.1))
            (cdMul n (x₁.2 + x₂.2) (cdConjugate n y.1)) =
          cdAdd n (cdMul n y.2 x₁.1) (cdMul n x₁.2 (cdConjugate n y.1)) +
          cdAdd n (cdMul n y.2 x₂.1) (cdMul n x₂.2 (cdConjugate n y.1))
        simp only [cdAdd_eq, hal, har]
        abel
    · intro x y₁ y₂
      apply Prod.ext
      · change cdAdd n (cdMul n x.1 (y₁.1 + y₂.1))
            (cdNeg n (cdMul n (cdConjugate n (y₁.2 + y₂.2)) x.2)) =
          cdAdd n (cdMul n x.1 y₁.1) (cdNeg n (cdMul n (cdConjugate n y₁.2) x.2)) +
          cdAdd n (cdMul n x.1 y₂.1) (cdNeg n (cdMul n (cdConjugate n y₂.2) x.2))
        simp only [cdAdd_eq, cdNeg_eq, cdConj_add, hal, har, neg_add]
        abel
      · change cdAdd n (cdMul n (y₁.2 + y₂.2) x.1)
            (cdMul n x.2 (cdConjugate n (y₁.1 + y₂.1))) =
          cdAdd n (cdMul n y₁.2 x.1) (cdMul n x.2 (cdConjugate n y₁.1)) +
          cdAdd n (cdMul n y₂.2 x.1) (cdMul n x.2 (cdConjugate n y₂.1))
        simp only [cdAdd_eq, cdConj_add, hal, har]
        abel
    · intro r x y
      apply Prod.ext
      · change cdAdd n (cdMul n (r • x.1) y.1)
            (cdNeg n (cdMul n (cdConjugate n y.2) (r • x.2))) =
          r • cdAdd n (cdMul n x.1 y.1) (cdNeg n (cdMul n (cdConjugate n y.2) x.2))
        simp only [cdAdd_eq, cdNeg_eq, hsl, hsr, smul_add, smul_neg]
      · change cdAdd n (cdMul n y.2 (r • x.1)) (cdMul n (r • x.2) (cdConjugate n y.1)) =
          r • cdAdd n (cdMul n y.2 x.1) (cdMul n x.2 (cdConjugate n y.1))
        simp only [cdAdd_eq, hsl, hsr, smul_add]
    · intro r x y
      apply Prod.ext
      · change cdAdd n (cdMul n x.1 (r • y.1))
            (cdNeg n (cdMul n (cdConjugate n (r • y.2)) x.2)) =
          r • cdAdd n (cdMul n x.1 y.1) (cdNeg n (cdMul n (cdConjugate n y.2) x.2))
        simp only [cdAdd_eq, cdNeg_eq, cdConj_smul, hsl, hsr, smul_add, smul_neg]
      · change cdAdd n (cdMul n (r • y.2) x.1) (cdMul n x.2 (cdConjugate n (r • y.1))) =
          r • cdAdd n (cdMul n y.2 x.1) (cdMul n x.2 (cdConjugate n y.1))
        simp only [cdAdd_eq, cdConj_smul, hsl, hsr, smul_add]

private lemma cdMul_add_left (n : ℕ) (x₁ x₂ y : CayleyDickson n) :
    cdMul n (x₁ + x₂) y = cdMul n x₁ y + cdMul n x₂ y :=
  (cdMul_bilinear n).1 x₁ x₂ y

private lemma cdMul_add_right (n : ℕ) (x y₁ y₂ : CayleyDickson n) :
    cdMul n x (y₁ + y₂) = cdMul n x y₁ + cdMul n x y₂ :=
  (cdMul_bilinear n).2.1 x y₁ y₂

private lemma cdMul_smul_left (n : ℕ) (r : ℝ) (x y : CayleyDickson n) :
    cdMul n (r • x) y = r • cdMul n x y :=
  (cdMul_bilinear n).2.2.1 r x y

private lemma cdMul_smul_right (n : ℕ) (r : ℝ) (x y : CayleyDickson n) :
    cdMul n x (r • y) = r • cdMul n x y :=
  (cdMul_bilinear n).2.2.2 r x y

private lemma cdMul_zero_left (n : ℕ) (y : CayleyDickson n) : cdMul n 0 y = 0 := by
  have h := cdMul_smul_left n 0 0 y
  simpa using h

private lemma cdMul_zero_right (n : ℕ) (x : CayleyDickson n) : cdMul n x 0 = 0 := by
  have h := cdMul_smul_right n 0 x 0
  simpa using h

private lemma cdMul_neg_left (n : ℕ) (x y : CayleyDickson n) :
    cdMul n (-x) y = -cdMul n x y := by
  have h := cdMul_smul_left n (-1) x y
  simpa using h

private lemma cdMul_neg_right (n : ℕ) (x y : CayleyDickson n) :
    cdMul n x (-y) = -cdMul n x y := by
  have h := cdMul_smul_right n (-1) x y
  simpa using h

private lemma cdMul_one_both (n : ℕ) :
    (∀ x : CayleyDickson n, cdMul n (cdOne n) x = x) ∧
    (∀ x : CayleyDickson n, cdMul n x (cdOne n) = x) := by
  induction n with
  | zero => exact ⟨one_mul, mul_one⟩
  | succ n ih =>
    rcases ih with ⟨hl, hr⟩
    constructor
    · intro x
      apply Prod.ext
      · change cdAdd n (cdMul n (cdOne n) x.1) (cdNeg n (cdMul n (cdConjugate n x.2) (cdZero n))) = x.1
        rw [cdAdd_eq, cdNeg_eq, cdZero_eq, hl, cdMul_zero_right, neg_zero, add_zero]
      · change cdAdd n (cdMul n x.2 (cdOne n)) (cdMul n (cdZero n) (cdConjugate n x.1)) = x.2
        rw [cdAdd_eq, cdZero_eq, hr, cdMul_zero_left, add_zero]
    · intro x
      apply Prod.ext
      · change cdAdd n (cdMul n x.1 (cdOne n)) (cdNeg n (cdMul n (cdConjugate n (cdZero n)) x.2)) = x.1
        rw [cdAdd_eq, cdNeg_eq, cdZero_eq, hr, cdConj_zero, cdMul_zero_left, neg_zero, add_zero]
      · change cdAdd n (cdMul n (cdZero n) x.1) (cdMul n x.2 (cdConjugate n (cdOne n))) = x.2
        rw [cdAdd_eq, cdZero_eq, cdMul_zero_left, zero_add, cdConj_one, hr]

private lemma cdMul_one_left (n : ℕ) (x : CayleyDickson n) : cdMul n (cdOne n) x = x :=
  (cdMul_one_both n).1 x

/-! ### Part 2: Formal differences `TermDiff` encoding negation in `(+, *, 0, 1)` -/

private abbrev TermDiff := Term × Term

private noncomputable def evalDiff (n : ℕ) (a : ℕ → CayleyDickson n) (d : TermDiff) :
    CayleyDickson n :=
  evaluate n a d.1 - evaluate n a d.2

private def zeroDiff : TermDiff := (.zero, .zero)
private def oneDiff : TermDiff := (.one, .zero)
private def varDiff (i : ℕ) : TermDiff := (.variable i, .zero)
private def addDiff (p q : TermDiff) : TermDiff := (.add p.1 q.1, .add p.2 q.2)
private def negDiff (p : TermDiff) : TermDiff := (p.2, p.1)
private def subDiff (p q : TermDiff) : TermDiff := addDiff p (negDiff q)
private def mulDiff (p q : TermDiff) : TermDiff :=
  (.add (.mul p.1 q.1) (.mul p.2 q.2), .add (.mul p.1 q.2) (.mul p.2 q.1))

private def listSumDiff : List TermDiff → TermDiff
  | [] => zeroDiff
  | d :: ds => addDiff d (listSumDiff ds)

private def listProdDiff : List TermDiff → TermDiff
  | [] => oneDiff
  | d :: ds => mulDiff d (listProdDiff ds)

private noncomputable def listCdMul (n : ℕ) : List (CayleyDickson n) → CayleyDickson n
  | [] => cdOne n
  | x :: xs => cdMul n x (listCdMul n xs)

private lemma evalDiff_zero (n : ℕ) (a : ℕ → CayleyDickson n) :
    evalDiff n a zeroDiff = 0 := by
  simp [evalDiff, zeroDiff, evaluate, cdZero_eq]

private lemma evalDiff_one (n : ℕ) (a : ℕ → CayleyDickson n) :
    evalDiff n a oneDiff = cdOne n := by
  simp [evalDiff, oneDiff, evaluate, cdZero_eq]

private lemma evalDiff_var (n : ℕ) (a : ℕ → CayleyDickson n) (i : ℕ) :
    evalDiff n a (varDiff i) = a i := by
  simp [evalDiff, varDiff, evaluate, cdZero_eq]

private lemma evalDiff_add (n : ℕ) (a : ℕ → CayleyDickson n) (p q : TermDiff) :
    evalDiff n a (addDiff p q) = evalDiff n a p + evalDiff n a q := by
  simp only [evalDiff, addDiff, evaluate, cdAdd_eq]
  abel

private lemma evalDiff_neg (n : ℕ) (a : ℕ → CayleyDickson n) (p : TermDiff) :
    evalDiff n a (negDiff p) = -evalDiff n a p := by
  simp only [evalDiff, negDiff]
  abel

private lemma evalDiff_sub (n : ℕ) (a : ℕ → CayleyDickson n) (p q : TermDiff) :
    evalDiff n a (subDiff p q) = evalDiff n a p - evalDiff n a q := by
  rw [subDiff, evalDiff_add, evalDiff_neg, sub_eq_add_neg]

private lemma evalDiff_mul (n : ℕ) (a : ℕ → CayleyDickson n) (p q : TermDiff) :
    evalDiff n a (mulDiff p q) = cdMul n (evalDiff n a p) (evalDiff n a q) := by
  simp only [evalDiff, mulDiff, evaluate, cdAdd_eq, sub_eq_add_neg,
    cdMul_add_left, cdMul_add_right, cdMul_neg_left, cdMul_neg_right]
  abel

private lemma evalDiff_listSum (n : ℕ) (a : ℕ → CayleyDickson n) (L : List TermDiff) :
    evalDiff n a (listSumDiff L) = (L.map (evalDiff n a)).sum := by
  induction L with
  | nil => exact evalDiff_zero n a
  | cons d ds ih =>
    simp only [listSumDiff, List.map_cons, List.sum_cons, evalDiff_add, ih]

private lemma evalDiff_listProd (n : ℕ) (a : ℕ → CayleyDickson n) (L : List TermDiff) :
    evalDiff n a (listProdDiff L) = listCdMul n (L.map (evalDiff n a)) := by
  induction L with
  | nil => exact evalDiff_one n a
  | cons d ds ih =>
    simp only [listProdDiff, List.map_cons, listCdMul, evalDiff_mul, ih]

private lemma evalDiff_eq_zero_iff (n : ℕ) (a : ℕ → CayleyDickson n) (d : TermDiff) :
    evalDiff n a d = 0 ↔ evaluate n a d.1 = evaluate n a d.2 :=
  sub_eq_zero

/-! ### Part 3: Separating 17-variable alternating identity -/

private def T_diff (w t : TermDiff) : TermDiff :=
  subDiff t (mulDiff w (mulDiff t w))

private def P0_diff (t : TermDiff) : TermDiff :=
  T_diff (varDiff 18) (T_diff (varDiff 17) t)

private def P_diff (k : Fin 17) (t : TermDiff) : TermDiff :=
  P0_diff (mulDiff t (varDiff (19 + k.val)))

private def permTerm (σ : Equiv.Perm (Fin 17)) : TermDiff :=
  listProdDiff ((List.finRange 17).map fun k => P_diff k (varDiff (σ k).val))

private noncomputable def signedPermTerm (σ : Equiv.Perm (Fin 17)) : TermDiff :=
  if Equiv.Perm.sign σ = 1 then permTerm σ else negDiff (permTerm σ)

private noncomputable def sepDiff : TermDiff :=
  listSumDiff ((Finset.univ : Finset (Equiv.Perm (Fin 17))).toList.map signedPermTerm)

private noncomputable def T_eval (n : ℕ) (w x : CayleyDickson n) : CayleyDickson n :=
  x - cdMul n w (cdMul n x w)

private noncomputable def P0_eval (n : ℕ) (u v x : CayleyDickson n) : CayleyDickson n :=
  T_eval n v (T_eval n u x)

private noncomputable def P_eval (n : ℕ) (u v y x : CayleyDickson n) : CayleyDickson n :=
  P0_eval n u v (cdMul n x y)

private lemma T_eval_add (n : ℕ) (w x₁ x₂ : CayleyDickson n) :
    T_eval n w (x₁ + x₂) = T_eval n w x₁ + T_eval n w x₂ := by
  simp only [T_eval, cdMul_add_left, cdMul_add_right]
  abel

private lemma T_eval_smul (n : ℕ) (w : CayleyDickson n) (r : ℝ) (x : CayleyDickson n) :
    T_eval n w (r • x) = r • T_eval n w x := by
  simp only [T_eval, cdMul_smul_left, cdMul_smul_right, smul_sub]

private lemma P_eval_add (n : ℕ) (u v y x₁ x₂ : CayleyDickson n) :
    P_eval n u v y (x₁ + x₂) = P_eval n u v y x₁ + P_eval n u v y x₂ := by
  simp only [P_eval, P0_eval, cdMul_add_left, T_eval_add]

private lemma P_eval_smul (n : ℕ) (u v y : CayleyDickson n) (r : ℝ) (x : CayleyDickson n) :
    P_eval n u v y (r • x) = r • P_eval n u v y x := by
  simp only [P_eval, P0_eval, cdMul_smul_left, T_eval_smul]

private lemma evalDiff_P_diff (n : ℕ) (a : ℕ → CayleyDickson n) (k : Fin 17) (t : TermDiff) :
    evalDiff n a (P_diff k t) = P_eval n (a 17) (a 18) (a (19 + k.val)) (evalDiff n a t) := by
  simp only [P_diff, P0_diff, T_diff, P_eval, P0_eval, T_eval,
    evalDiff_sub, evalDiff_mul, evalDiff_var]

private lemma evalDiff_sepDiff (n : ℕ) (a : ℕ → CayleyDickson n) :
    evalDiff n a sepDiff =
      ∑ σ : Equiv.Perm (Fin 17),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          listCdMul n ((List.finRange 17).map fun k =>
            P_eval n (a 17) (a 18) (a (19 + k.val)) (a (σ k).val)) := by
  unfold sepDiff
  rw [evalDiff_listSum, List.map_map]
  have htoList : (List.map (evalDiff n a ∘ signedPermTerm) (Finset.univ : Finset (Equiv.Perm (Fin 17))).toList).sum =
      ∑ σ : Equiv.Perm (Fin 17), (evalDiff n a ∘ signedPermTerm) σ := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [htoList]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Function.comp_apply, signedPermTerm]
  split_ifs with h
  · rw [permTerm, evalDiff_listProd, List.map_map]
    simp only [h, Units.val_one, Int.cast_one, one_smul]
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply, evalDiff_P_diff, evalDiff_var]
  · rw [evalDiff_neg, permTerm, evalDiff_listProd, List.map_map]
    have hneg : Equiv.Perm.sign σ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h2
      · exact absurd h1 h
      · exact h2
    simp only [hneg, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]
    congr 2
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply, evalDiff_P_diff, evalDiff_var]

/-! ### Part 4: `IsIdentity 4 sepDiff.1 sepDiff.2` via linear dependence in dim 16 -/

private lemma exists_lin_dep_fin :
    ∀ (d : ℕ) (v : Fin (d + 1) → Fin d → ℝ),
      ∃ c : Fin (d + 1) → ℝ, (∃ j : Fin (d + 1), c j ≠ 0) ∧
        ∀ m : Fin d, ∑ i : Fin (d + 1), c i * v i m = 0 := by
  intro d
  induction d with
  | zero =>
    intro v
    exact ⟨fun _ => 1, ⟨0, one_ne_zero⟩, fun m => Fin.elim0 m⟩
  | succ d ih =>
    intro v
    by_cases hall : ∀ i : Fin (d + 2), v i (Fin.last d) = 0
    · let v' : Fin (d + 1) → Fin d → ℝ := fun i m => v i.castSucc m.castSucc
      obtain ⟨c', ⟨j', hj'⟩, hsum'⟩ := ih v'
      refine ⟨fun i => if h : i.val < d + 1 then c' ⟨i.val, h⟩ else 0, ?_, ?_⟩
      · refine ⟨j'.castSucc, ?_⟩
        simpa [Fin.val_castSucc, j'.isLt] using hj'
      · intro m
        rw [Fin.sum_univ_castSucc]
        have hlast : ¬((Fin.last (d + 1)).val < d + 1) := by simp
        simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, hlast, zero_mul, add_zero]
        refine Fin.lastCases ?_ ?_ m
        · apply Finset.sum_eq_zero
          intro i _
          rw [hall, mul_zero]
        · intro m'
          exact hsum' m'
    · push Not at hall
      obtain ⟨k, hk⟩ := hall
      let v' : Fin (d + 1) → Fin d → ℝ := fun i m =>
        v (k.succAbove i) m.castSucc -
          (v (k.succAbove i) (Fin.last d) / v k (Fin.last d)) * v k m.castSucc
      obtain ⟨c', ⟨j', hj'⟩, hsum'⟩ := ih v'
      let c : Fin (d + 2) → ℝ := fun i =>
        match finSuccEquiv' k i with
        | none => -(∑ r : Fin (d + 1), c' r * (v (k.succAbove r) (Fin.last d) / v k (Fin.last d)))
        | some r => c' r
      have hck : c k = -(∑ r : Fin (d + 1), c' r * (v (k.succAbove r) (Fin.last d) / v k (Fin.last d))) := by
        simp [c]
      have hcs : ∀ r : Fin (d + 1), c (k.succAbove r) = c' r := fun r => by
        simp [c]
      refine ⟨c, ⟨k.succAbove j', by rw [hcs]; exact hj'⟩, ?_⟩
      intro m
      rw [← Equiv.sum_comp (finSuccEquiv' k).symm]
      rw [Fintype.sum_option]
      simp only [finSuccEquiv'_symm_none, finSuccEquiv'_symm_some, hck, hcs]
      refine Fin.lastCases ?_ ?_ m
      · rw [neg_mul, Finset.sum_mul, neg_add_eq_zero]
        apply Finset.sum_congr rfl
        intro r _
        field_simp [hk]
      · intro m'
        have h := hsum' m'
        simp only [v', mul_sub, Finset.sum_sub_distrib] at h
        rw [neg_mul, Finset.sum_mul]
        have h2 : ∑ r : Fin (d + 1), c' r * (v (k.succAbove r) (Fin.last d) / v k (Fin.last d)) *
              v k m'.castSucc =
            ∑ r : Fin (d + 1), c' r * ((v (k.succAbove r) (Fin.last d) / v k (Fin.last d)) *
              v k m'.castSucc) :=
          Finset.sum_congr rfl (fun r _ => by ring)
        rw [h2]
        linarith

private noncomputable def toVec : (n : ℕ) → CayleyDickson n → (Fin (2 ^ n) → ℝ)
  | 0, x => fun _ => x
  | n + 1, x => fun i =>
      if h : i.val < 2 ^ n then
        toVec n x.1 ⟨i.val, h⟩
      else
        toVec n x.2 ⟨i.val - 2 ^ n, by
          have hi : i.val < 2 ^ (n + 1) := i.isLt
          have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
          omega⟩

private lemma toVec_injective (n : ℕ) : Function.Injective (toVec n) := by
  induction n with
  | zero =>
    intro x y h
    exact congrFun h 0
  | succ n ih =>
    intro x y h
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    apply Prod.ext
    · apply ih
      funext i
      have hi : i.val < 2 ^ (n + 1) := by have := i.isLt; omega
      have h1 := congrFun h ⟨i.val, hi⟩
      simpa [toVec, i.isLt] using h1
    · apply ih
      funext i
      have hi : i.val + 2 ^ n < 2 ^ (n + 1) := by have := i.isLt; omega
      have h2 := congrFun h ⟨i.val + 2 ^ n, hi⟩
      have hnot : ¬(i.val + 2 ^ n < 2 ^ n) := by omega
      simp only [toVec, hnot, ↓reduceDIte] at h2
      have hsub : (⟨i.val + 2 ^ n - 2 ^ n, by omega⟩ : Fin (2 ^ n)) = i := by
        ext
        exact Nat.add_sub_cancel i.val (2 ^ n)
      simpa [hsub] using h2

private lemma toVec_zero (n : ℕ) (i : Fin (2 ^ n)) : toVec n 0 i = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [toVec]
    split_ifs with h
    · exact ih _
    · exact ih _

private lemma toVec_add (n : ℕ) (x y : CayleyDickson n) (i : Fin (2 ^ n)) :
    toVec n (x + y) i = toVec n x i + toVec n y i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [toVec]
    split_ifs with h
    · exact ih x.1 y.1 _
    · exact ih x.2 y.2 _

private lemma toVec_smul (n : ℕ) (r : ℝ) (x : CayleyDickson n) (i : Fin (2 ^ n)) :
    toVec n (r • x) i = r * toVec n x i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [toVec]
    split_ifs with h
    · exact ih x.1 _
    · exact ih x.2 _

private lemma toVec_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → CayleyDickson n) (m : Fin (2 ^ n)) :
    toVec n (∑ i ∈ s, f i) m = ∑ i ∈ s, toVec n (f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using toVec_zero n m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, toVec_add, ih]

private lemma exists_lin_dep_cd4 (v : Fin 17 → CayleyDickson 4) :
    ∃ c : Fin 17 → ℝ, (∃ j : Fin 17, c j ≠ 0) ∧ ∑ i : Fin 17, c i • v i = 0 := by
  obtain ⟨c, hc, hsum⟩ := exists_lin_dep_fin 16 (fun i => toVec 4 (v i))
  refine ⟨c, hc, toVec_injective 4 ?_⟩
  funext m
  rw [toVec_sum, toVec_zero]
  have hsmul : ∀ i : Fin 17, toVec 4 (c i • v i) m = c i * toVec 4 (v i) m :=
    fun i => toVec_smul 4 (c i) (v i) m
  simp_rw [hsmul]
  exact hsum m

private lemma listCdMul_linear_slot {α : Type*} [DecidableEq α] (n : ℕ) :
    ∀ (l : List α), l.Nodup → ∀ (k₀ : α) (f₁ f₂ f : α → CayleyDickson n),
      (∀ k ≠ k₀, f₁ k = f k ∧ f₂ k = f k) →
      k₀ ∈ l →
      listCdMul n (l.map fun k => if k = k₀ then f₁ k₀ + f₂ k₀ else f k) =
        listCdMul n (l.map f₁) + listCdMul n (l.map f₂) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ _ _ hmem; simp at hmem
  | cons a as ih =>
    intro hnd k₀ f₁ f₂ f heq hmem
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha_not, has_nd⟩
    by_cases hak : a = k₀
    · subst hak
      have hmap1 : as.map (fun k => if k = a then f₁ a + f₂ a else f k) = as.map f₁ := by
        apply List.map_congr_left
        intro k hk
        have hne : k ≠ a := fun h => ha_not (h ▸ hk)
        simp [hne, (heq k hne).1]
      have hmap2 : as.map f₂ = as.map f₁ := by
        apply List.map_congr_left
        intro k hk
        have hne : k ≠ a := fun h => ha_not (h ▸ hk)
        rw [(heq k hne).1, (heq k hne).2]
      simp only [List.map_cons, ↓reduceIte, listCdMul, hmap1, hmap2, cdMul_add_left]
    · have hmem' : k₀ ∈ as := by
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact absurd rfl hak
        · exact hm
      simp only [List.map_cons, hak, ↓reduceIte, listCdMul]
      rw [ih has_nd k₀ f₁ f₂ f heq hmem']
      rw [(heq a hak).1, (heq a hak).2, cdMul_add_right]

private lemma listCdMul_smul_slot {α : Type*} [DecidableEq α] (n : ℕ) :
    ∀ (l : List α), l.Nodup → ∀ (k₀ : α) (r : ℝ) (f : α → CayleyDickson n),
      k₀ ∈ l →
      listCdMul n (l.map fun k => if k = k₀ then r • f k₀ else f k) =
        r • listCdMul n (l.map f) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ hmem; simp at hmem
  | cons a as ih =>
    intro hnd k₀ r f hmem
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha_not, has_nd⟩
    by_cases hak : a = k₀
    · subst hak
      have hmap : as.map (fun k => if k = a then r • f a else f k) = as.map f := by
        apply List.map_congr_left
        intro k hk
        have hne : k ≠ a := fun h => ha_not (h ▸ hk)
        simp [hne]
      simp only [List.map_cons, ↓reduceIte, listCdMul, hmap, cdMul_smul_left]
    · have hmem' : k₀ ∈ as := by
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact absurd rfl hak
        · exact hm
      simp only [List.map_cons, hak, ↓reduceIte, listCdMul]
      rw [ih has_nd k₀ r f hmem', cdMul_smul_right]

private noncomputable def altForm (L : Fin 17 → CayleyDickson 4 → CayleyDickson 4)
    (w : Fin 17 → CayleyDickson 4) : CayleyDickson 4 :=
  ∑ σ : Equiv.Perm (Fin 17),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) •
      listCdMul 4 ((List.finRange 17).map fun k => L k (w (σ k)))

private lemma altForm_eq_zero_of_eq (L : Fin 17 → CayleyDickson 4 → CayleyDickson 4)
    (w : Fin 17 → CayleyDickson 4) {i j : Fin 17} (hij : i ≠ j) (hw : w i = w j) :
    altForm L w = 0 := by
  have hneg : altForm L w = -altForm L w := by
    unfold altForm
    rw [← Finset.sum_neg_distrib]
    rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i j))]
    apply Finset.sum_congr rfl
    intro σ _
    have hval : ∀ k : Fin 17, w ((Equiv.swap i j * σ) k) = w (σ k) := by
      intro k
      change w (Equiv.swap i j (σ k)) = w (σ k)
      by_cases h1 : σ k = i
      · rw [h1, Equiv.swap_apply_left, hw]
      · by_cases h2 : σ k = j
        · rw [h2, Equiv.swap_apply_right, hw]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hsign : ((Equiv.Perm.sign (Equiv.swap i j * σ) : ℤ) : ℝ) =
        -((Equiv.Perm.sign σ : ℤ) : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap hij]
      push_cast
      ring
    change ((Equiv.Perm.sign (Equiv.swap i j * σ) : ℤ) : ℝ) •
        listCdMul 4 ((List.finRange 17).map fun k => L k (w ((Equiv.swap i j * σ) k))) = _
    simp only [hsign, hval, neg_smul]
  have h2 : (2 : ℝ) • altForm L w = 0 := by
    rw [two_smul]
    conv_rhs => rw [← add_neg_cancel (altForm L w)]
    rw [← hneg]
  have h1 := congrArg (fun z => ((2 : ℝ)⁻¹) • z) h2
  simp only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul, smul_zero] at h1
  exact h1

private lemma altForm_update_add (L : Fin 17 → CayleyDickson 4 → CayleyDickson 4)
    (hLadd : ∀ k x y, L k (x + y) = L k x + L k y)
    (w : Fin 17 → CayleyDickson 4) (j : Fin 17) (u v : CayleyDickson 4) :
    altForm L (Function.update w j (u + v)) =
      altForm L (Function.update w j u) + altForm L (Function.update w j v) := by
  unfold altForm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← smul_add]
  congr 1
  let k₀ : Fin 17 := σ.symm j
  have hk₀ : σ k₀ = j := σ.apply_symm_apply j
  have hrew : ((List.finRange 17).map fun k => L k (Function.update w j (u + v) (σ k))) =
      ((List.finRange 17).map fun k =>
        if k = k₀ then L k₀ u + L k₀ v else L k (w (σ k))) := by
    apply List.map_congr_left
    intro k _
    by_cases hkk : k = k₀
    · subst hkk
      simp [hk₀, hLadd]
    · have hne : σ k ≠ j := fun h => hkk (σ.injective (h.trans hk₀.symm))
      simp [hkk, Function.update_of_ne hne]
  rw [hrew]
  have hlin := listCdMul_linear_slot 4 (List.finRange 17) (List.nodup_finRange 17) k₀
    (fun k => L k (Function.update w j u (σ k)))
    (fun k => L k (Function.update w j v (σ k)))
    (fun k => L k (w (σ k)))
    (fun k hkk => by
      have hne : σ k ≠ j := fun h => hkk (σ.injective (h.trans hk₀.symm))
      simp [Function.update_of_ne hne])
    (List.mem_finRange k₀)
  simpa [hk₀] using hlin

private lemma altForm_update_smul (L : Fin 17 → CayleyDickson 4 → CayleyDickson 4)
    (hLsmul : ∀ k (r : ℝ) x, L k (r • x) = r • L k x)
    (w : Fin 17 → CayleyDickson 4) (j : Fin 17) (r : ℝ) (u : CayleyDickson 4) :
    altForm L (Function.update w j (r • u)) = r • altForm L (Function.update w j u) := by
  unfold altForm
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [smul_comm]
  congr 1
  let k₀ : Fin 17 := σ.symm j
  have hk₀ : σ k₀ = j := σ.apply_symm_apply j
  have hrew : ((List.finRange 17).map fun k => L k (Function.update w j (r • u) (σ k))) =
      ((List.finRange 17).map fun k =>
        if k = k₀ then r • L k₀ (Function.update w j u (σ k₀))
        else L k (Function.update w j u (σ k))) := by
    apply List.map_congr_left
    intro k _
    by_cases hkk : k = k₀
    · subst hkk
      simp [hk₀, hLsmul]
    · have hne : σ k ≠ j := fun h => hkk (σ.injective (h.trans hk₀.symm))
      simp [hkk, Function.update_of_ne hne]
  rw [hrew]
  exact listCdMul_smul_slot 4 (List.finRange 17) (List.nodup_finRange 17) k₀ r
    (fun k => L k (Function.update w j u (σ k))) (List.mem_finRange k₀)

private lemma altForm_update_sum {ι : Type*} (s : Finset ι)
    (L : Fin 17 → CayleyDickson 4 → CayleyDickson 4)
    (hLadd : ∀ k x y, L k (x + y) = L k x + L k y)
    (hLsmul : ∀ k (r : ℝ) x, L k (r • x) = r • L k x)
    (w : Fin 17 → CayleyDickson 4) (j : Fin 17) (f : ι → CayleyDickson 4) :
    altForm L (Function.update w j (∑ i ∈ s, f i)) =
      ∑ i ∈ s, altForm L (Function.update w j (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 : (0 : CayleyDickson 4) = (0 : ℝ) • (0 : CayleyDickson 4) := (zero_smul ℝ _).symm
    conv_lhs => rw [h0]
    rw [altForm_update_smul L hLsmul, zero_smul]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, altForm_update_add L hLadd, ih]

private lemma sepDiff_isIdentity_4 : IsIdentity 4 sepDiff.1 sepDiff.2 := by
  intro a
  rw [← evalDiff_eq_zero_iff 4 a sepDiff, evalDiff_sepDiff]
  let L : Fin 17 → CayleyDickson 4 → CayleyDickson 4 :=
    fun k x => P_eval 4 (a 17) (a 18) (a (19 + k.val)) x
  let v : Fin 17 → CayleyDickson 4 := fun i => a i.val
  change altForm L v = 0
  have hLadd : ∀ k x y, L k (x + y) = L k x + L k y := fun k x y => P_eval_add 4 _ _ _ x y
  have hLsmul : ∀ k (r : ℝ) x, L k (r • x) = r • L k x := fun k r x => P_eval_smul 4 _ _ _ r x
  obtain ⟨c, ⟨j, hj⟩, hsum⟩ := exists_lin_dep_cd4 v
  have hvj : v j = ∑ i ∈ Finset.univ.erase j, (-(c i / c j)) • v i := by
    have hsplit : c j • v j + ∑ i ∈ Finset.univ.erase j, c i • v i = 0 :=
      (Finset.add_sum_erase Finset.univ (fun i => c i • v i) (Finset.mem_univ j)).trans hsum
    have heq : c j • v j = -(∑ i ∈ Finset.univ.erase j, c i • v i) := eq_neg_of_add_eq_zero_left hsplit
    have hmul := congrArg (fun z => (c j)⁻¹ • z) heq
    rw [smul_smul, inv_mul_cancel₀ hj, one_smul, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at hmul
    rw [hmul]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, ← neg_smul]
    congr 1
    field_simp [hj]
  have hupd : Function.update v j (v j) = v := Function.update_eq_self j v
  rw [← hupd, hvj, altForm_update_sum _ L hLadd hLsmul]
  apply Finset.sum_eq_zero
  intro i hi
  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
  rw [altForm_update_smul L hLsmul]
  have hzero : altForm L (Function.update v j (v i)) = 0 := by
    apply altForm_eq_zero_of_eq L _ hij
    simp [Function.update_of_ne hij]
  rw [hzero, smul_zero]

/-! ### Part 5: `¬ IsIdentity 5 sepDiff.1 sepDiff.2` via explicit orthonormal basis -/

private noncomputable def realPart : (n : ℕ) → CayleyDickson n → ℝ
  | 0, x => x
  | n + 1, x => realPart n x.1

private noncomputable def cdDot : (n : ℕ) → CayleyDickson n → CayleyDickson n → ℝ
  | 0, x, y => x * y
  | n + 1, x, y => cdDot n x.1 y.1 + cdDot n x.2 y.2

private lemma realPart_zero (n : ℕ) : realPart n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private lemma realPart_one (n : ℕ) : realPart n (cdOne n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private lemma realPart_smul (n : ℕ) (r : ℝ) (x : CayleyDickson n) :
    realPart n (r • x) = r * realPart n x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih x.1

private lemma realPart_add (n : ℕ) (x y : CayleyDickson n) :
    realPart n (x + y) = realPart n x + realPart n y := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih x.1 y.1

private lemma realPart_neg (n : ℕ) (x : CayleyDickson n) :
    realPart n (-x) = -realPart n x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih x.1

private lemma cdDot_comm (n : ℕ) (x y : CayleyDickson n) : cdDot n x y = cdDot n y x := by
  induction n with
  | zero => exact mul_comm x y
  | succ n ih => simp only [cdDot, ih x.1 y.1, ih x.2 y.2]

private lemma cdDot_neg_left (n : ℕ) (x y : CayleyDickson n) :
    cdDot n (-x) y = -cdDot n x y := by
  induction n with
  | zero => exact neg_mul x y
  | succ n ih =>
    change cdDot n (-x.1) y.1 + cdDot n (-x.2) y.2 = -(cdDot n x.1 y.1 + cdDot n x.2 y.2)
    rw [ih, ih]
    ring

private lemma cdDot_neg_right (n : ℕ) (x y : CayleyDickson n) :
    cdDot n x (-y) = -cdDot n x y := by
  rw [cdDot_comm, cdDot_neg_left, cdDot_comm]

private lemma cdDot_conj_conj (n : ℕ) (x y : CayleyDickson n) :
    cdDot n (cdConjugate n x) (cdConjugate n y) = cdDot n x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cdDot n (cdConjugate n x.1) (cdConjugate n y.1) +
        cdDot n (cdNeg n x.2) (cdNeg n y.2) = cdDot n x.1 y.1 + cdDot n x.2 y.2
    rw [ih, cdNeg_eq, cdNeg_eq, cdDot_neg_left, cdDot_neg_right, neg_neg]

private lemma realPart_cdMul (n : ℕ) (x y : CayleyDickson n) :
    realPart n (cdMul n x y) = cdDot n x (cdConjugate n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change realPart n (cdAdd n (cdMul n x.1 y.1) (cdNeg n (cdMul n (cdConjugate n y.2) x.2))) =
      cdDot n x.1 (cdConjugate n y.1) + cdDot n x.2 (cdNeg n y.2)
    rw [cdAdd_eq, cdNeg_eq, cdNeg_eq, realPart_add, realPart_neg, ih, ih,
      cdDot_conj_conj, cdDot_comm n y.2 x.2, cdDot_neg_right]

private noncomputable def e1 : (n : ℕ) → CayleyDickson (n + 1)
  | 0 => (0, 1)
  | n + 1 => (e1 n, cdZero (n + 1))

private noncomputable def e2 : (n : ℕ) → CayleyDickson (n + 2)
  | 0 => ((0, 0), (1, 0))
  | n + 1 => (e2 n, cdZero (n + 2))

private noncomputable def embedC : (n : ℕ) → CayleyDickson 1 → CayleyDickson (n + 1)
  | 0, z => z
  | n + 1, z => (embedC n z, cdZero (n + 1))

private noncomputable def projC : (n : ℕ) → CayleyDickson (n + 1) → CayleyDickson 1
  | 0, z => z
  | n + 1, z => projC n z.1

private lemma projC_fst (n : ℕ) (x : CayleyDickson (n + 1)) :
    (projC n x).1 = realPart (n + 1) x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih x.1

private lemma cdConj_e1 (n : ℕ) : cdConjugate (n + 1) (e1 n) = -e1 n := by
  induction n with
  | zero =>
    apply Prod.ext <;> simp [e1, cdConjugate, cdNeg]
  | succ n ih =>
    apply Prod.ext ih
    change cdNeg (n + 1) (cdZero (n + 1)) = -(cdZero (n + 1))
    rw [cdNeg_eq]

private lemma mul_e1_mul_e1 (n : ℕ) (x : CayleyDickson (n + 1)) :
    cdMul (n + 1) (cdMul (n + 1) x (e1 n)) (e1 n) = -x := by
  induction n with
  | zero =>
    rcases x with ⟨a, b⟩
    apply Prod.ext <;> simp [cdMul, cdAdd, cdNeg, cdConjugate, e1]
  | succ n ih =>
    have hstep : ∀ y : CayleyDickson (n + 2),
        cdMul (n + 2) y (e1 (n + 1)) = (cdMul (n + 1) y.1 (e1 n), -cdMul (n + 1) y.2 (e1 n)) := by
      intro y
      apply Prod.ext
      · change cdAdd (n + 1) (cdMul (n + 1) y.1 (e1 n))
            (cdNeg (n + 1) (cdMul (n + 1) (cdConjugate (n + 1) (cdZero (n + 1))) y.2)) = _
        rw [cdAdd_eq, cdNeg_eq, cdZero_eq, cdConj_zero, cdMul_zero_left, neg_zero, add_zero]
      · change cdAdd (n + 1) (cdMul (n + 1) (cdZero (n + 1)) y.1)
            (cdMul (n + 1) y.2 (cdConjugate (n + 1) (e1 n))) = _
        rw [cdAdd_eq, cdZero_eq, cdMul_zero_left, zero_add, cdConj_e1, cdMul_neg_right]
    rw [hstep x, hstep]
    apply Prod.ext
    · exact ih x.1
    · change -cdMul (n + 1) (-cdMul (n + 1) x.2 (e1 n)) (e1 n) = -x.2
      rw [cdMul_neg_left, neg_neg, ih x.2]

private lemma T_e1_eq (n : ℕ) (x : CayleyDickson (n + 1)) :
    T_eval (n + 1) (e1 n) x = (2 : ℝ) • embedC n (projC n x) := by
  induction n with
  | zero =>
    rcases x with ⟨a, b⟩
    apply Prod.ext <;> (simp [T_eval, cdMul, cdAdd, cdNeg, cdConjugate, e1, embedC, projC]; ring)
  | succ n ih =>
    have hmulR : cdMul (n + 2) x (e1 (n + 1)) =
        (cdMul (n + 1) x.1 (e1 n), -cdMul (n + 1) x.2 (e1 n)) := by
      apply Prod.ext
      · change cdAdd (n + 1) (cdMul (n + 1) x.1 (e1 n))
            (cdNeg (n + 1) (cdMul (n + 1) (cdConjugate (n + 1) (cdZero (n + 1))) x.2)) = _
        rw [cdAdd_eq, cdNeg_eq, cdZero_eq, cdConj_zero, cdMul_zero_left, neg_zero, add_zero]
      · change cdAdd (n + 1) (cdMul (n + 1) (cdZero (n + 1)) x.1)
            (cdMul (n + 1) x.2 (cdConjugate (n + 1) (e1 n))) = _
        rw [cdAdd_eq, cdZero_eq, cdMul_zero_left, zero_add, cdConj_e1, cdMul_neg_right]
    have hmulL : ∀ y : CayleyDickson (n + 2),
        cdMul (n + 2) (e1 (n + 1)) y = (cdMul (n + 1) (e1 n) y.1, cdMul (n + 1) y.2 (e1 n)) := by
      intro y
      apply Prod.ext
      · change cdAdd (n + 1) (cdMul (n + 1) (e1 n) y.1)
            (cdNeg (n + 1) (cdMul (n + 1) (cdConjugate (n + 1) y.2) (cdZero (n + 1)))) = _
        rw [cdAdd_eq, cdNeg_eq, cdZero_eq, cdMul_zero_right, neg_zero, add_zero]
      · change cdAdd (n + 1) (cdMul (n + 1) y.2 (e1 n))
            (cdMul (n + 1) (cdZero (n + 1)) (cdConjugate (n + 1) y.1)) = _
        rw [cdAdd_eq, cdZero_eq, cdMul_zero_left, add_zero]
    unfold T_eval
    rw [hmulR, hmulL]
    apply Prod.ext
    · exact ih x.1
    · change x.2 - cdMul (n + 1) (-cdMul (n + 1) x.2 (e1 n)) (e1 n) = (2 : ℝ) • cdZero (n + 1)
      rw [cdMul_neg_left, mul_e1_mul_e1, neg_neg, sub_self, cdZero_eq, smul_zero]

private lemma T_e2_embedC (n : ℕ) (z : CayleyDickson 1) :
    T_eval (n + 2) (e2 n) (embedC (n + 1) z) = (2 * z.1) • cdOne (n + 2) := by
  induction n with
  | zero =>
    rcases z with ⟨a, b⟩
    apply Prod.ext
    · apply Prod.ext
      · simp [T_eval, cdMul, cdAdd, cdNeg, cdConjugate, cdOne, cdZero, e2, embedC]; ring
      · simp [T_eval, cdMul, cdAdd, cdNeg, cdConjugate, cdOne, cdZero, e2, embedC]
    · apply Prod.ext <;>
        simp [T_eval, cdMul, cdAdd, cdNeg, cdConjugate, cdOne, cdZero, e2, embedC]
  | succ n ih =>
    have hmul0 : ∀ a b : CayleyDickson (n + 2),
        cdMul (n + 3) (a, cdZero (n + 2)) (b, cdZero (n + 2)) = (cdMul (n + 2) a b, cdZero (n + 2)) := by
      intro a b
      apply Prod.ext
      · change cdAdd (n + 2) (cdMul (n + 2) a b)
            (cdNeg (n + 2) (cdMul (n + 2) (cdConjugate (n + 2) (cdZero (n + 2))) (cdZero (n + 2)))) = _
        rw [cdAdd_eq, cdNeg_eq, cdZero_eq, cdMul_zero_right, neg_zero, add_zero]
      · change cdAdd (n + 2) (cdMul (n + 2) (cdZero (n + 2)) a)
            (cdMul (n + 2) (cdZero (n + 2)) (cdConjugate (n + 2) b)) = cdZero (n + 2)
        rw [cdAdd_eq, cdZero_eq, cdMul_zero_left, cdMul_zero_left, add_zero]
    unfold T_eval
    change (embedC (n + 1) z, cdZero (n + 2)) -
        cdMul (n + 3) (e2 n, cdZero (n + 2))
          (cdMul (n + 3) (embedC (n + 1) z, cdZero (n + 2)) (e2 n, cdZero (n + 2))) = _
    rw [hmul0, hmul0]
    apply Prod.ext
    · exact ih
    · change cdZero (n + 2) - cdZero (n + 2) = (2 * z.1) • cdZero (n + 2)
      rw [cdZero_eq, sub_self, smul_zero]

private lemma P0_eval_eq (n : ℕ) (x : CayleyDickson (n + 2)) :
    P0_eval (n + 2) (e1 (n + 1)) (e2 n) x = (4 * realPart (n + 2) x) • cdOne (n + 2) := by
  unfold P0_eval
  rw [T_e1_eq (n + 1) x, T_eval_smul, T_e2_embedC n (projC (n + 1) x), smul_smul, projC_fst]
  congr 1
  ring

private noncomputable def basis : (n : ℕ) → Fin (2 ^ n) → CayleyDickson n
  | 0, _ => 1
  | n + 1, k =>
      if h : k.val < 2 ^ n then
        (basis n ⟨k.val, h⟩, cdZero n)
      else
        (cdZero n, basis n ⟨k.val - 2 ^ n, by
          have hk : k.val < 2 ^ (n + 1) := k.isLt
          have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
          omega⟩)

private lemma cdDot_zero_left (n : ℕ) (y : CayleyDickson n) : cdDot n 0 y = 0 := by
  induction n with
  | zero => exact zero_mul y
  | succ n ih =>
    change cdDot n 0 y.1 + cdDot n 0 y.2 = 0
    rw [ih, ih, add_zero]

private lemma cdDot_zero_right (n : ℕ) (x : CayleyDickson n) : cdDot n x 0 = 0 := by
  rw [cdDot_comm, cdDot_zero_left]

private lemma cdDot_basis (n : ℕ) (i j : Fin (2 ^ n)) :
    cdDot n (basis n i) (basis n j) = if i = j then 1 else 0 := by
  induction n with
  | zero =>
    have hij : i = j := by ext; omega
    simp [hij, basis, cdDot]
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    by_cases hi : i.val < 2 ^ n
    · by_cases hj : j.val < 2 ^ n
      · simp only [basis, hi, hj, ↓reduceDIte, cdDot, cdZero_eq, cdDot_zero_left, add_zero, ih]
        have hiff : (⟨i.val, hi⟩ : Fin (2 ^ n)) = ⟨j.val, hj⟩ ↔ i = j := by
          simp [Fin.ext_iff]
        simp only [hiff]
      · simp only [basis, hi, hj, ↓reduceDIte, cdDot, cdZero_eq, cdDot_zero_left,
          cdDot_zero_right, add_zero]
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [hne]
    · by_cases hj : j.val < 2 ^ n
      · simp only [basis, hi, hj, ↓reduceDIte, cdDot, cdZero_eq, cdDot_zero_left,
          cdDot_zero_right, add_zero]
        have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
        simp [hne]
      · simp only [basis, hi, hj, ↓reduceDIte, cdDot, cdZero_eq, cdDot_zero_left, zero_add, ih]
        have hiff : (⟨i.val - 2 ^ n, by have := i.isLt; omega⟩ : Fin (2 ^ n)) =
            ⟨j.val - 2 ^ n, by have := j.isLt; omega⟩ ↔ i = j := by
          simp only [Fin.ext_iff]
          omega
        simp only [hiff]

private lemma cdConj_basis (n : ℕ) (k : Fin (2 ^ n)) :
    cdConjugate n (basis n k) = if k.val = 0 then basis n k else -basis n k := by
  induction n with
  | zero =>
    have hk : k.val = 0 := by omega
    simp [basis, cdConjugate]
  | succ n ih =>
    by_cases h : k.val < 2 ^ n
    · by_cases hk : k.val = 0
      · have h0 : 0 < 2 ^ n := by omega
        simp only [basis, hk, h0, ↓reduceDIte, ↓reduceIte]
        apply Prod.ext
        · change cdConjugate n (basis n ⟨0, h0⟩) = basis n ⟨0, h0⟩
          simpa using ih ⟨0, h0⟩
        · change cdNeg n (cdZero n) = cdZero n
          rw [cdNeg_eq, cdZero_eq, neg_zero]
      · simp only [basis, h, hk, ↓reduceDIte, ↓reduceIte]
        apply Prod.ext
        · change cdConjugate n (basis n ⟨k.val, h⟩) = -basis n ⟨k.val, h⟩
          simpa [hk] using ih ⟨k.val, h⟩
        · change cdNeg n (cdZero n) = -cdZero n
          rw [cdNeg_eq]
    · have hk : k.val ≠ 0 := by
        have hpos : 0 < 2 ^ n := by positivity
        omega
      simp only [basis, h, hk, ↓reduceDIte, ↓reduceIte]
      apply Prod.ext
      · change cdConjugate n (cdZero n) = -cdZero n
        rw [cdZero_eq, cdConj_zero, neg_zero]
      · change cdNeg n (basis n _) = -basis n _
        rw [cdNeg_eq]

private lemma realPart_basis_mul_basis (n : ℕ) (i j : Fin (2 ^ n)) :
    realPart n (cdMul n (basis n i) (basis n j)) =
      if i = j then (if j.val = 0 then 1 else -1) else 0 := by
  rw [realPart_cdMul, cdConj_basis]
  split_ifs with hj hij hij
  · rw [cdDot_basis, if_pos hij]
  · rw [cdDot_basis, if_neg hij]
  · rw [cdDot_neg_right, cdDot_basis, if_pos hij]
  · rw [cdDot_neg_right, cdDot_basis, if_neg hij, neg_zero]

private lemma listCdMul_zero_of_mem (n : ℕ) :
    ∀ L : List (CayleyDickson n), (0 : CayleyDickson n) ∈ L → listCdMul n L = 0 := by
  intro L
  induction L with
  | nil => intro h; simp at h
  | cons x xs ih =>
    intro h
    rcases List.mem_cons.mp h with rfl | hmem
    · exact cdMul_zero_left n _
    · rw [listCdMul, ih hmem, cdMul_zero_right]

private lemma listCdMul_smul_one (n : ℕ) :
    ∀ L : List ℝ, listCdMul n (L.map fun r => r • cdOne n) = L.prod • cdOne n := by
  intro L
  induction L with
  | nil => simp [listCdMul]
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons, listCdMul, ih, cdMul_smul_left, cdMul_smul_right,
      cdMul_one_left, smul_smul, mul_comm]

private lemma list_prod_ne_zero : ∀ L : List ℝ, (∀ r ∈ L, r ≠ 0) → L.prod ≠ 0
  | [], _ => one_ne_zero
  | r :: rs, h => by
    rw [List.prod_cons]
    exact mul_ne_zero (h r (List.mem_cons_self ..))
      (list_prod_ne_zero rs fun x hx => h x (List.mem_cons_of_mem r hx))

private lemma sepDiff_not_isIdentity_5 : ¬ IsIdentity 5 sepDiff.1 sepDiff.2 := by
  intro hid
  let emb : Fin 17 → Fin (2 ^ 5) := fun k => ⟨k.val, by omega⟩
  let a₀ : ℕ → CayleyDickson 5 := fun m =>
    if h1 : m < 17 then basis 5 ⟨m, by omega⟩
    else if m = 17 then e1 4
    else if m = 18 then e2 3
    else if h2 : 19 ≤ m ∧ m < 36 then basis 5 ⟨m - 19, by omega⟩
    else 0
  have ha_x : ∀ k : Fin 17, a₀ k.val = basis 5 (emb k) := fun k => by
    simp [a₀, emb, k.isLt]
  have ha_17 : a₀ 17 = e1 4 := by simp [a₀]
  have ha_18 : a₀ 18 = e2 3 := by simp [a₀]
  have ha_y : ∀ k : Fin 17, a₀ (19 + k.val) = basis 5 (emb k) := fun k => by
    have h1 : ¬(19 + k.val < 17) := by omega
    have h2 : 19 + k.val ≠ 17 := by omega
    have h3 : 19 + k.val ≠ 18 := by omega
    have h4 : 19 ≤ 19 + k.val ∧ 19 + k.val < 36 := by omega
    simp [a₀, emb, h1, h2, h3, h4]
  have hzero : evalDiff 5 a₀ sepDiff = 0 := (evalDiff_eq_zero_iff 5 a₀ sepDiff).mpr (hid a₀)
  rw [evalDiff_sepDiff] at hzero
  have hP : ∀ (σ : Equiv.Perm (Fin 17)) (k : Fin 17),
      P_eval 5 (a₀ 17) (a₀ 18) (a₀ (19 + k.val)) (a₀ (σ k).val) =
        (if σ k = k then (if k.val = 0 then (4 : ℝ) else -4) else 0) • cdOne 5 := by
    intro σ k
    rw [ha_17, ha_18, ha_y, ha_x]
    unfold P_eval
    rw [P0_eval_eq 3, realPart_basis_mul_basis]
    have hemb : emb (σ k) = emb k ↔ σ k = k := by simp [emb, Fin.ext_iff]
    have hval : (emb k).val = k.val := rfl
    simp only [hemb, hval]
    split_ifs <;> congr 1 <;> norm_num
  have hne1 : ∀ σ : Equiv.Perm (Fin 17), σ ≠ 1 →
      ((Equiv.Perm.sign σ : ℤ) : ℝ) •
        listCdMul 5 ((List.finRange 17).map fun k =>
          P_eval 5 (a₀ 17) (a₀ 18) (a₀ (19 + k.val)) (a₀ (σ k).val)) = 0 := by
    intro σ hσ
    have hex : ∃ k : Fin 17, σ k ≠ k := by
      by_contra hall
      push Not at hall
      exact hσ (Equiv.ext hall)
    obtain ⟨k, hk⟩ := hex
    have hmem : (0 : CayleyDickson 5) ∈
        ((List.finRange 17).map fun j =>
          P_eval 5 (a₀ 17) (a₀ 18) (a₀ (19 + j.val)) (a₀ (σ j).val)) := by
      rw [List.mem_map]
      refine ⟨k, List.mem_finRange k, ?_⟩
      rw [hP σ k, if_neg hk, zero_smul]
    rw [listCdMul_zero_of_mem 5 _ hmem, smul_zero]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 17)) (fun σ _ hσ => hne1 σ hσ) (by simp)] at hzero
  simp only [map_one, Units.val_one, Int.cast_one, one_smul] at hzero
  have hmap1 :
      ((List.finRange 17).map fun k =>
        P_eval 5 (a₀ 17) (a₀ 18) (a₀ (19 + k.val)) (a₀ ((1 : Equiv.Perm (Fin 17)) k).val)) =
      ((List.finRange 17).map fun k =>
        (if k.val = 0 then (4 : ℝ) else -4) • cdOne 5) := by
    apply List.map_congr_left
    intro k _
    simpa using hP 1 k
  have hcomp :
      ((List.finRange 17).map fun k : Fin 17 =>
        (if k.val = 0 then (4 : ℝ) else -4) • cdOne 5) =
      ((List.finRange 17).map fun k : Fin 17 =>
        if k.val = 0 then (4 : ℝ) else -4).map (fun r : ℝ => r • cdOne 5) := by
    rw [List.map_map]
    rfl
  rw [hmap1, hcomp, listCdMul_smul_one] at hzero
  have hrp := congrArg (realPart 5) hzero
  rw [realPart_smul, realPart_one, mul_one, realPart_zero] at hrp
  have hprod_ne : ((List.finRange 17).map fun k : Fin 17 =>
      if k.val = 0 then (4 : ℝ) else -4).prod ≠ 0 := by
    apply list_prod_ne_zero
    intro r hr
    rw [List.mem_map] at hr
    rcases hr with ⟨k, _, rfl⟩
    split_ifs <;> norm_num
  exact hprod_ne hrp

theorem main_disproof :
    ¬ (∀ n : ℕ, 4 ≤ n → ∀ left right : Term,
      IsIdentity n left right ↔ IsIdentity 4 left right) := by
  intro h
  exact sepDiff_not_isIdentity_5 ((h 5 (by omega) sepDiff.1 sepDiff.2).mpr sepDiff_isIdentity_4)

end OMA_mo_347002

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347002.main) := OMA_mo_347002.main_disproof
