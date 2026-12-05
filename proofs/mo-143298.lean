import OMAStatements.S_mo_143298

open Matrix
open scoped BigOperators ComplexOrder

namespace LocalRecordMarginals

open OMA.S_mo_143298

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

private def liftLeft {X Y : Type} [DecidableEq Y] (P : Matrix X X ℂ) :
    Matrix (X × Y) (X × Y) ℂ :=
  fun i j ↦ if i.2 = j.2 then P i.1 j.1 else 0

private def liftRight {X Y : Type} [DecidableEq X] (Q : Matrix Y Y ℂ) :
    Matrix (X × Y) (X × Y) ℂ :=
  fun i j ↦ if i.1 = j.1 then Q i.2 j.2 else 0

omit [Fintype A] [Fintype B] [Fintype C] in
private lemma ab_injective : Function.Injective (flattenAB (A := A) (B := B) (C := C)) := by
  intro u v h
  funext a b c
  exact congrArg (fun M : Matrix (A × B) C ℂ ↦ M (a, b) c) h

omit [Fintype A] [Fintype B] [Fintype C] in
private lemma ac_injective : Function.Injective (flattenAC (A := A) (B := B) (C := C)) := by
  intro u v h
  funext a b c
  exact congrArg (fun M : Matrix (A × C) B ℂ ↦ M (a, c) b) h

omit [Fintype C] in
private lemma ab_left [DecidableEq B] (P : Matrix A A ℂ) (u : Tensor A B C) :
    flattenAB (actA P u) = liftLeft P * flattenAB u := by
  ext i c
  simp [Matrix.mul_apply, Fintype.sum_prod_type, flattenAB, actA, liftLeft, ite_mul]

omit [Fintype C] in
private lemma ab_right [DecidableEq A] (Q : Matrix B B ℂ) (u : Tensor A B C) :
    flattenAB (actB Q u) = liftRight Q * flattenAB u := by
  ext i c
  simp [Matrix.mul_apply, Fintype.sum_prod_type_right, flattenAB, actB, liftRight, ite_mul]

omit [Fintype B] in
private lemma ac_left [DecidableEq C] (P : Matrix A A ℂ) (u : Tensor A B C) :
    flattenAC (actA P u) = liftLeft P * flattenAC u := by
  ext i b
  simp [Matrix.mul_apply, Fintype.sum_prod_type, flattenAC, actA, liftLeft, ite_mul]

omit [Fintype B] in
private lemma ac_right [DecidableEq A] (R : Matrix C C ℂ) (u : Tensor A B C) :
    flattenAC (actC R u) = liftRight R * flattenAC u := by
  ext i b
  simp [Matrix.mul_apply, Fintype.sum_prod_type_right, flattenAC, actC, liftRight, ite_mul]

private lemma gram_mul {X Y : Type} [Fintype X] [Fintype Y]
    (D : Matrix X X ℂ) (U : Matrix X Y ℂ) :
    (D * U) * (D * U)ᴴ = D * (U * Uᴴ) * Dᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma zero_of_same_gram {X Y : Type} [Fintype X] [Fintype Y]
    (D : Matrix X X ℂ) {U V : Matrix X Y ℂ} (h : U * Uᴴ = V * Vᴴ) :
    D * U = 0 ↔ D * V = 0 := by
  calc
    _ ↔ ((D * U) * (D * U)ᴴ).trace = 0 :=
      Matrix.trace_mul_conjTranspose_self_eq_zero_iff.symm
    _ ↔ ((D * V) * (D * V)ᴴ).trace = 0 := by rw [gram_mul, gram_mul, h]
    _ ↔ _ := Matrix.trace_mul_conjTranspose_self_eq_zero_iff

private lemma operators_agree_of_same_gram {X Y : Type} [Fintype X] [Fintype Y]
    (P Q : Matrix X X ℂ) {U V : Matrix X Y ℂ} (h : U * Uᴴ = V * Vᴴ) :
    P * U = Q * U ↔ P * V = Q * V := by
  calc
    _ ↔ (P - Q) * U = 0 := by rw [Matrix.sub_mul, sub_eq_zero]
    _ ↔ (P - Q) * V = 0 := zero_of_same_gram (P - Q) h
    _ ↔ _ := by rw [Matrix.sub_mul, sub_eq_zero]

private lemma ab_transfer [DecidableEq A] [DecidableEq B] {u v : Tensor A B C}
    (h : reducedAB u = reducedAB v) (P : Matrix A A ℂ) (Q : Matrix B B ℂ) :
    actA P u = actB Q u ↔ actA P v = actB Q v := by
  calc
    _ ↔ flattenAB (actA P u) = flattenAB (actB Q u) := ab_injective.eq_iff.symm
    _ ↔ flattenAB (actA P v) = flattenAB (actB Q v) := by
      rw [ab_left, ab_right, ab_left, ab_right]
      exact operators_agree_of_same_gram (liftLeft P) (liftRight Q) h
    _ ↔ _ := ab_injective.eq_iff

private lemma ac_transfer [DecidableEq A] [DecidableEq C] {u v : Tensor A B C}
    (h : reducedAC u = reducedAC v) (P : Matrix A A ℂ) (R : Matrix C C ℂ) :
    actA P u = actC R u ↔ actA P v = actC R v := by
  calc
    _ ↔ flattenAC (actA P u) = flattenAC (actC R u) := ac_injective.eq_iff.symm
    _ ↔ flattenAC (actA P v) = flattenAC (actC R v) := by
      rw [ac_left, ac_right, ac_left, ac_right]
      exact operators_agree_of_same_gram (liftLeft P) (liftRight R) h
    _ ↔ _ := ac_injective.eq_iff

private lemma agreement_transfer [DecidableEq A] [DecidableEq B] [DecidableEq C] {u v : Tensor A B C}
    (hab : reducedAB u = reducedAB v) (hac : reducedAC u = reducedAC v)
    (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (R : Matrix C C ℂ) :
    Agrees u P Q R ↔ Agrees v P Q R :=
  and_congr (ab_transfer hab P Q) (ac_transfer hac P R)

private lemma postselection_transfer [DecidableEq B] [DecidableEq C] {u v : Tensor A B C}
    (hab : reducedAB u = reducedAB v) (hac : reducedAC u = reducedAC v) (P : Matrix A A ℂ) :
    reducedAB (actA P u) = reducedAB (actA P v) ∧
    reducedAC (actA P u) = reducedAC (actA P v) ∧ branchWeight u P = branchWeight v P := by
  have h₁ : reducedAB (actA P u) = reducedAB (actA P v) := by
    unfold reducedAB at hab ⊢
    rw [ab_left, ab_left, gram_mul, gram_mul, hab]
  have h₂ : reducedAC (actA P u) = reducedAC (actA P v) := by
    unfold reducedAC at hac ⊢
    rw [ac_left, ac_left, gram_mul, gram_mul, hac]
  exact ⟨h₁, h₂, congrArg (fun M : Matrix (A × B) (A × B) ℂ ↦ M.trace.re) h₁⟩

omit [Fintype A] [Fintype B] [Fintype C] in
private lemma ab_zero : flattenAB (0 : Tensor A B C) = 0 := rfl

private lemma nonzero_transfer [DecidableEq B] {u v : Tensor A B C}
    (hab : reducedAB u = reducedAB v) (P : Matrix A A ℂ) :
    actA P u ≠ 0 ↔ actA P v ≠ 0 := by
  apply not_congr
  calc
    _ ↔ flattenAB (actA P u) = flattenAB (0 : Tensor A B C) := ab_injective.eq_iff.symm
    _ ↔ flattenAB (actA P v) = flattenAB (0 : Tensor A B C) := by
      rw [ab_left, ab_left, ab_zero]
      exact zero_of_same_gram (liftLeft P) hab
    _ ↔ _ := ab_injective.eq_iff

private lemma records_transfer [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {u v : Tensor A B C} (hab : reducedAB u = reducedAB v) (hac : reducedAC u = reducedAC v)
    (K : Type) [Fintype K] (P : K → Matrix A A ℂ) (Q : K → Matrix B B ℂ) (R : K → Matrix C C ℂ) :
    LocalRecords u P Q R ↔ LocalRecords v P Q R := by
  simp only [LocalRecords, agreement_transfer hab hac, nonzero_transfer hab]

private lemma zero_of_unit_gram {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (D : Matrix X X ℂ) (M : Matrix X Y ℂ)
    (h : IsUnit (M * Mᴴ)) (hD : D * M = 0) : D = 0 := by
  have h0 : D * (M * Mᴴ) = 0 := by rw [← Matrix.mul_assoc, hD, Matrix.zero_mul]
  obtain ⟨W, hW⟩ := h
  rw [← hW] at h0
  have hzero := congrArg (fun a : Matrix X X ℂ ↦ a * (↑(W⁻¹) : Matrix X X ℂ)) h0
  simpa [Matrix.mul_assoc] using hzero

private lemma lift_scalar [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (h : liftLeft P = liftRight Q) :
    ∃ a : ℂ, P = Matrix.scalar A a ∧ Q = Matrix.scalar B a := by
  let a₀ : A := Classical.choice inferInstance
  let b₀ : B := Classical.choice inferInstance
  let a : ℂ := Q b₀ b₀
  have hP : P = Matrix.scalar A a := by
    ext i j
    have he := congrArg (fun M : Matrix (A × B) (A × B) ℂ ↦ M (i, b₀) (j, b₀)) h
    simpa [liftLeft, liftRight, Matrix.scalar_apply, Matrix.diagonal_apply, a] using he
  have hQ : Q = Matrix.scalar B a := by
    ext i j
    have he := congrArg (fun M : Matrix (A × B) (A × B) ℂ ↦ M (a₀, i) (a₀, j)) h
    simpa [liftLeft, liftRight, hP, Matrix.scalar_apply, Matrix.diagonal_apply] using he.symm
  exact ⟨a, hP, hQ⟩

private lemma unit_gram_obstruction [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    (u : Tensor A B C) (hu : IsUnit (reducedAB u))
    (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (h : actA P u = actB Q u) (hP : P * P = P) :
    (P = 0 ∧ Q = 0) ∨ (P = 1 ∧ Q = 1) := by
  have he := congrArg flattenAB h
  rw [ab_left, ab_right] at he
  have hzero : (liftLeft P - liftRight Q) * flattenAB u = 0 := by
    rw [Matrix.sub_mul, he, sub_self]
  have hl := zero_of_unit_gram (liftLeft P - liftRight Q) (flattenAB u) hu hzero
  obtain ⟨a, hPa, hQa⟩ := lift_scalar P Q (sub_eq_zero.mp hl)
  have hs : Matrix.scalar A (a * a) = Matrix.scalar A a := by
    rw [map_mul, ← hPa]
    exact hP
  let a₀ : A := Classical.choice inferInstance
  have ha : a * a = a := by
    simpa [Matrix.scalar_apply] using congrArg (fun M : Matrix A A ℂ ↦ M a₀ a₀) hs
  have hprod : a * (a - 1) = 0 := by rw [mul_sub, ha, mul_one, sub_self]
  rcases mul_eq_zero.mp hprod with (ha0 | ha1)
  · left
    simp [hPa, hQa, ha0]
  · right
    simp [hPa, hQa, sub_eq_zero.mp ha1]

end LocalRecordMarginals

open LocalRecordMarginals in
theorem OMA.solution : type_of% @OMA.S_mo_143298.main := by
  constructor
  · intro A B C _ _ _ _ _ _ u v hab hac
    exact ⟨agreement_transfer hab hac, postselection_transfer hab hac, records_transfer hab hac⟩
  · intro A B C _ _ _ _ _ _ _ u hu P Q h hP
    exact unit_gram_obstruction u hu P Q h hP
