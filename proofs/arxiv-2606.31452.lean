import OMAStatements.S_arxiv_2606_31452

open MvPolynomial OMA.S_arxiv_2606_31452
namespace OMA.ConicPair

@[local simp] lemma vecThree {α : Type*} (a b c : α) : ![a,b,c] (2 : Fin 3) = c := rfl
@[local simp] lemma pdTwo (i : Coordinates) : pderiv i (2 : PlanePolynomial) = 0 :=
  (pderiv i).map_natCast 2
@[local simp] lemma pdThree (i : Coordinates) : pderiv i (3 : PlanePolynomial) = 0 :=
  (pderiv i).map_natCast 3
@[local simp] lemma dif02 : (0 : Fin 3) ≠ 2 := by decide
@[local simp] lemma dif20 : (2 : Fin 3) ≠ 0 := by decide
@[local simp] lemma dif12 : (1 : Fin 3) ≠ 2 := by decide
@[local simp] lemma dif21 : (2 : Fin 3) ≠ 1 := by decide

set_option maxHeartbeats 2000000 in
lemma smoothTwo : SmoothAndTransverse arrangementTwo := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro v i hv _
    by_contra! h
    apply hv
    ext k
    have a := h 0
    have b := h 1
    have c := h 2
    clear h
    fin_cases i <;> fin_cases k <;>
      norm_num [arrangementTwo, pderiv_mul, pderiv_pow, pderiv_X, Pi.single_apply] at * <;> grind
  · intro x y i j h hij
    fin_cases i <;> fin_cases j <;>
      norm_num [arrangementTwo] at * <;> grind
  · intro p i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      norm_num [Incident, affEval, arrangementTwo, pderiv_mul, pderiv_pow, pderiv_X,
        Pi.single_apply] at * <;> grind

set_option maxHeartbeats 2000000 in
lemma smoothOne : SmoothAndTransverse arrangementOne := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro v i hv _
    by_contra! h
    apply hv
    ext k
    have a := h 0
    have b := h 1
    have c := h 2
    clear h
    fin_cases i <;> fin_cases k <;>
      norm_num [arrangementOne, pderiv_mul, pderiv_pow, pderiv_X, Pi.single_apply] at * <;> grind
  · intro x y i j h hij
    fin_cases i <;> fin_cases j <;>
      norm_num [arrangementOne] at * <;> grind
  · intro p i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      norm_num [Incident, affEval, arrangementOne, pderiv_mul, pderiv_pow, pderiv_X,
        Pi.single_apply] at * <;> grind

-- Two triple points, followed by two double points for each pair of conics.
def marks (k : Fin 8) (i : Fin 3) : Prop :=
  k < 2 ∨ k < 4 ∧ i ≠ 2 ∨ 4 ≤ k ∧ k < 6 ∧ i ≠ 1 ∨ 6 ≤ k ∧ i ≠ 0

lemma marks_pair (k : Fin 8) : ∃ i j, i ≠ j ∧ marks k i ∧ marks k j := by
  fin_cases k <;> first
    | exact ⟨0,1,by decide,by unfold marks; decide,by unfold marks; decide⟩
    | exact ⟨0,2,by decide,by unfold marks; decide,by unfold marks; decide⟩
    | exact ⟨1,2,by decide,by unfold marks; decide,by unfold marks; decide⟩

lemma chart {A : Arrangement} (f : Fin 8 → AffinePoint)
    (hm : ∀ k i, Incident A (f k) i ↔ marks k i) (hi : Function.Injective f)
    (hc : ∀ p : SingularPoint A, ∃ k, p.val = f k) :
    ∃ e : Fin 8 ≃ SingularPoint A, ∀ k i, Incident A (e k).val i ↔ marks k i := by
  let g (k : Fin 8) : SingularPoint A := ⟨f k, by
    obtain ⟨i,j,hij,ha,hb⟩ := marks_pair k
    exact ⟨i,j,hij,(hm k i).2 ha,(hm k j).2 hb⟩⟩
  refine ⟨Equiv.ofBijective g ⟨fun _ _ h => hi (congrArg Subtype.val h), ?_⟩, hm⟩
  intro p
  obtain ⟨k,hk⟩ := hc p
  exact ⟨k, Subtype.ext hk.symm⟩

lemma pair_eq (p : AffinePoint) (x y : ℂ) :
    p = ![x,y] ↔ p 0 = x ∧ p 1 = y := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨hx,hy⟩; ext i; fin_cases i <;> assumption

noncomputable def ptsOne (a b : ℂ) : Fin 8 → AffinePoint :=
  ![![1,1], ![-1,1], ![1,-1], ![-1,-1], ![a,-(1/2)], ![-a,-(1/2)], ![b,0], ![-b,0]]

set_option maxHeartbeats 1600000 in
lemma incidOne (a b : ℂ) (ha : a ^ 2 = 5/2) (hb : b ^ 2 = 2) (k : Fin 8) (i : Fin 3) :
    Incident arrangementOne (ptsOne a b k) i ↔ marks k i := by
  fin_cases k <;> fin_cases i <;>
    norm_num [Incident, affEval, ptsOne, marks, arrangementOne, Matrix.cons_val] <;> grind

set_option maxHeartbeats 2000000 in
lemma injOne (a b : ℂ) (ha : a ^ 2 = 5/2) (hb : b ^ 2 = 2) : Function.Injective (ptsOne a b) := by
  intro k l he
  have hx := congrFun he 0
  have hy := congrFun he 1
  clear he
  fin_cases k <;> fin_cases l <;>
    first | rfl | (norm_num [ptsOne, Matrix.cons_val] at hx <;> norm_num [ptsOne, Matrix.cons_val] at hy <;> grind)

lemma coverOne01 (a b : ℂ) (p : AffinePoint)
    (hu : Incident arrangementOne p 0) (hv : Incident arrangementOne p 1) :
    ∃ k, p = ptsOne a b k := by
  suffices h : p = ptsOne a b 0 ∨ p = ptsOne a b 1 ∨ p = ptsOne a b 2 ∨ p = ptsOne a b 3 by
    rcases h with h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  norm_num [Incident, affEval, arrangementOne, Matrix.cons_val] at hu hv
  simp only [ptsOne, Matrix.cons_val, pair_eq]
  have hx : p 0 = 1 ∨ p 0 = -1 := by grind
  have hy : p 1 = 1 ∨ p 1 = -1 := by grind
  grind

lemma coverOne02 (a b : ℂ) (ha : a ^ 2 = 5/2) (p : AffinePoint)
    (hu : Incident arrangementOne p 0) (hv : Incident arrangementOne p 2) :
    ∃ k, p = ptsOne a b k := by
  suffices h : p = ptsOne a b 0 ∨ p = ptsOne a b 1 ∨ p = ptsOne a b 4 ∨ p = ptsOne a b 5 by
    rcases h with h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
  norm_num [Incident, affEval, arrangementOne, Matrix.cons_val] at hu hv
  simp only [ptsOne, Matrix.cons_val, pair_eq]
  have hy : p 1 = 1 ∨ p 1 = -(1/2) := by grind
  rcases hy with hy|hy
  · have hx : p 0 = 1 ∨ p 0 = -1 := by grind
    grind
  · have hx : p 0 = a ∨ p 0 = -a := by grind
    grind

lemma coverOne12 (a b : ℂ) (hb : b ^ 2 = 2) (p : AffinePoint)
    (hu : Incident arrangementOne p 1) (hv : Incident arrangementOne p 2) :
    ∃ k, p = ptsOne a b k := by
  suffices h : p = ptsOne a b 0 ∨ p = ptsOne a b 1 ∨ p = ptsOne a b 6 ∨ p = ptsOne a b 7 by
    rcases h with h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨6,h⟩
    · exact ⟨7,h⟩
  norm_num [Incident, affEval, arrangementOne, Matrix.cons_val] at hu hv
  simp only [ptsOne, Matrix.cons_val, pair_eq]
  have hy : p 1 = 1 ∨ p 1 = 0 := by grind
  rcases hy with hy|hy
  · have hx : p 0 = 1 ∨ p 0 = -1 := by grind
    grind
  · have hx : p 0 = b ∨ p 0 = -b := by grind
    grind

lemma chartOne : ∃ e : Fin 8 ≃ SingularPoint arrangementOne,
    ∀ k i, Incident arrangementOne (e k).val i ↔ marks k i := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (5/2 : ℂ) (by decide : 0 < 2)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) (by decide : 0 < 2)
  apply chart (A := arrangementOne) (ptsOne a b) (incidOne a b ha hb) (injOne a b ha hb)
  rintro ⟨p,i,j,hij,hi,hj⟩
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact coverOne01 a b p hi hj
  · exact coverOne02 a b ha p hi hj
  · exact coverOne01 a b p hj hi
  · exact False.elim (hij rfl)
  · exact coverOne12 a b hb p hi hj
  · exact coverOne02 a b ha p hj hi
  · exact coverOne12 a b hb p hj hi
  · exact False.elim (hij rfl)

noncomputable def ptsTwo (a b : ℂ) : Fin 8 → AffinePoint :=
  ![![1,-1], ![-1,1], ![1,1], ![-1,-1], ![-2+a,1+a], ![-2-a,1-a], ![-2+b,2+b], ![-2-b,2-b]]

set_option maxHeartbeats 1600000 in
lemma incidTwo (a b : ℂ) (ha : a ^ 2 = -1) (hb : b ^ 2 = -3) (k : Fin 8) (i : Fin 3) :
    Incident arrangementTwo (ptsTwo a b k) i ↔ marks k i := by
  fin_cases k <;> fin_cases i <;>
    norm_num [Incident, affEval, ptsTwo, marks, arrangementTwo, Matrix.cons_val] <;> grind

set_option maxHeartbeats 2000000 in
lemma injTwo (a b : ℂ) (ha : a ^ 2 = -1) (hb : b ^ 2 = -3) : Function.Injective (ptsTwo a b) := by
  intro k l he
  have hx := congrFun he 0
  have hy := congrFun he 1
  clear he
  fin_cases k <;> fin_cases l <;>
    first | rfl | (norm_num [ptsTwo, Matrix.cons_val] at hx <;> norm_num [ptsTwo, Matrix.cons_val] at hy <;> grind)

lemma coverTwo01 (a b : ℂ) (p : AffinePoint)
    (hu : Incident arrangementTwo p 0) (hv : Incident arrangementTwo p 1) :
    ∃ k, p = ptsTwo a b k := by
  suffices h : p = ptsTwo a b 0 ∨ p = ptsTwo a b 1 ∨ p = ptsTwo a b 2 ∨ p = ptsTwo a b 3 by
    rcases h with h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  norm_num [Incident, affEval, arrangementTwo, Matrix.cons_val] at hu hv
  simp only [ptsTwo, Matrix.cons_val, pair_eq]
  have hx : p 0 = 1 ∨ p 0 = -1 := by grind
  have hy : p 1 = 1 ∨ p 1 = -1 := by grind
  grind

lemma coverTwo02 (a b : ℂ) (ha : a ^ 2 = -1) (p : AffinePoint)
    (hu : Incident arrangementTwo p 0) (hv : Incident arrangementTwo p 2) :
    ∃ k, p = ptsTwo a b k := by
  suffices h : p = ptsTwo a b 0 ∨ p = ptsTwo a b 1 ∨ p = ptsTwo a b 4 ∨ p = ptsTwo a b 5 by
    rcases h with h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
  norm_num [Incident, affEval, arrangementTwo, Matrix.cons_val] at hu hv
  simp only [ptsTwo, Matrix.cons_val, pair_eq]
  have hf : (p 0 - 1) * (p 0 + 1) * (p 0 + 2 - a) * (p 0 + 2 + a) = 0 := by grind
  rcases mul_eq_zero.mp hf with hf|hf
  · rcases mul_eq_zero.mp hf with hf|hf
    · rcases mul_eq_zero.mp hf with hf|hf <;> grind
    · grind
  · grind

lemma coverTwo12 (a b : ℂ) (hb : b ^ 2 = -3) (p : AffinePoint)
    (hu : Incident arrangementTwo p 1) (hv : Incident arrangementTwo p 2) :
    ∃ k, p = ptsTwo a b k := by
  suffices h : p = ptsTwo a b 0 ∨ p = ptsTwo a b 1 ∨ p = ptsTwo a b 6 ∨ p = ptsTwo a b 7 by
    rcases h with h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨6,h⟩
    · exact ⟨7,h⟩
  norm_num [Incident, affEval, arrangementTwo, Matrix.cons_val] at hu hv
  simp only [ptsTwo, Matrix.cons_val, pair_eq]
  have hf : (p 0 - 1) * (p 0 + 1) * (p 0 + 2 - b) * (p 0 + 2 + b) = 0 := by grind
  rcases mul_eq_zero.mp hf with hf|hf
  · rcases mul_eq_zero.mp hf with hf|hf
    · rcases mul_eq_zero.mp hf with hf|hf <;> grind
    · grind
  · grind

lemma chartTwo : ∃ e : Fin 8 ≃ SingularPoint arrangementTwo,
    ∀ k i, Incident arrangementTwo (e k).val i ↔ marks k i := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (by decide : 0 < 2)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (by decide : 0 < 2)
  apply chart (A := arrangementTwo) (ptsTwo a b) (incidTwo a b ha hb) (injTwo a b ha hb)
  rintro ⟨p,i,j,hij,hi,hj⟩
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact coverTwo01 a b p hi hj
  · exact coverTwo02 a b ha p hi hj
  · exact coverTwo01 a b p hj hi
  · exact False.elim (hij rfl)
  · exact coverTwo12 a b hb p hi hj
  · exact coverTwo02 a b ha p hj hi
  · exact coverTwo12 a b hb p hj hi
  · exact False.elim (hij rfl)

noncomputable def powers (x y z : ℕ) : Coordinates →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![x,y,z]

noncomputable def term (x y z : ℕ) (r : ℂ) : PlanePolynomial :=
  monomial (powers x y z) r

noncomputable def entry (x y z : ℕ) (p : PlanePolynomial) : ℂ :=
  coeff (powers x y z) p

lemma term_eq (x y z : ℕ) (r : ℂ) :
    term x y z r = C r * (X 0 ^ x * X 1 ^ y * X 2 ^ z) := by
  rw [term, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  rfl

lemma entry_shift (x y z a b c : ℕ) (p : PlanePolynomial) (r : ℂ) :
    entry x y z (p * term a b c r) =
      if a ≤ x ∧ b ≤ y ∧ c ≤ z then entry (x-a) (y-b) (z-c) p * r else 0 := by
  classical
  have hle : powers a b c ≤ powers x y z ↔ a ≤ x ∧ b ≤ y ∧ c ≤ z := by
    change (∀ i : Fin 3, ![a,b,c] i ≤ ![x,y,z] i) ↔ _
    simp [Fin.forall_fin_succ]
  have hsub : powers x y z - powers a b c = powers (x-a) (y-b) (z-c) := by
    ext i
    fin_cases i <;> rfl
  simp only [entry, term, coeff_mul_monomial', hle, hsub]

lemma entry_zero (x y z) : entry x y z 0 = 0 := coeff_zero _

lemma entry_add (x y z) (p q : PlanePolynomial) :
    entry x y z (p+q) = entry x y z p + entry x y z q := coeff_add _ _ _

abbrev Cubics := Coordinates → homogeneousSubmodule Coordinates ℂ 3

lemma cubic_zero (g : Cubics)
    (h : ∀ (i : Coordinates) (x y z : ℕ), x + y + z = 3 → entry x y z (g i) = 0) :
    g = 0 := by
  funext i
  apply Subtype.ext
  apply MvPolynomial.ext
  intro d
  rw [show ((0 : Cubics) i : PlanePolynomial) = 0 from rfl, coeff_zero]
  have hd : powers (d 0) (d 1) (d 2) = d := by
    ext k
    fin_cases k <;> rfl
  have hdeg : d.degree = d 0 + d 1 + d 2 := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  by_cases hh : d 0 + d 1 + d 2 = 3
  · simpa only [entry, hd] using h i _ _ _ hh
  · exact IsHomogeneous.coeff_eq_zero (g i).property (hdeg ▸ hh)

set_option maxHeartbeats 2000000 in
lemma all_cubic_entries (g : Cubics) (h :
    entry 0 0 3 (g 0) = 0 ∧ entry 0 1 2 (g 0) = 0 ∧ entry 0 2 1 (g 0) = 0 ∧
    entry 0 3 0 (g 0) = 0 ∧ entry 1 0 2 (g 0) = 0 ∧ entry 1 1 1 (g 0) = 0 ∧
    entry 1 2 0 (g 0) = 0 ∧ entry 2 0 1 (g 0) = 0 ∧ entry 2 1 0 (g 0) = 0 ∧
    entry 3 0 0 (g 0) = 0 ∧ entry 0 0 3 (g 1) = 0 ∧ entry 0 1 2 (g 1) = 0 ∧
    entry 0 2 1 (g 1) = 0 ∧ entry 0 3 0 (g 1) = 0 ∧ entry 1 0 2 (g 1) = 0 ∧
    entry 1 1 1 (g 1) = 0 ∧ entry 1 2 0 (g 1) = 0 ∧ entry 2 0 1 (g 1) = 0 ∧
    entry 2 1 0 (g 1) = 0 ∧ entry 3 0 0 (g 1) = 0 ∧ entry 0 0 3 (g 2) = 0 ∧
    entry 0 1 2 (g 2) = 0 ∧ entry 0 2 1 (g 2) = 0 ∧ entry 0 3 0 (g 2) = 0 ∧
    entry 1 0 2 (g 2) = 0 ∧ entry 1 1 1 (g 2) = 0 ∧ entry 1 2 0 (g 2) = 0 ∧
    entry 2 0 1 (g 2) = 0 ∧ entry 2 1 0 (g 2) = 0 ∧ entry 3 0 0 (g 2) = 0) : g = 0 := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29⟩ := h
  apply cubic_zero
  intro i x y z hdeg
  have casesDeg : (x = 0 ∧ y = 0 ∧ z = 3) ∨
      (x = 0 ∧ y = 1 ∧ z = 2) ∨
      (x = 0 ∧ y = 2 ∧ z = 1) ∨
      (x = 0 ∧ y = 3 ∧ z = 0) ∨
      (x = 1 ∧ y = 0 ∧ z = 2) ∨
      (x = 1 ∧ y = 1 ∧ z = 1) ∨
      (x = 1 ∧ y = 2 ∧ z = 0) ∨
      (x = 2 ∧ y = 0 ∧ z = 1) ∨
      (x = 2 ∧ y = 1 ∧ z = 0) ∨
      (x = 3 ∧ y = 0 ∧ z = 0) := by
    have hx : x ≤ 3 := by omega
    have hy : y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;>
      simp_all only [Nat.reduceAdd, Nat.reduceEqDiff, true_and, false_and, and_false, false_or, or_false] <;> omega
  rcases casesDeg with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · fin_cases i
    · exact v0
    · exact v10
    · exact v20
  · fin_cases i
    · exact v1
    · exact v11
    · exact v21
  · fin_cases i
    · exact v2
    · exact v12
    · exact v22
  · fin_cases i
    · exact v3
    · exact v13
    · exact v23
  · fin_cases i
    · exact v4
    · exact v14
    · exact v24
  · fin_cases i
    · exact v5
    · exact v15
    · exact v25
  · fin_cases i
    · exact v6
    · exact v16
    · exact v26
  · fin_cases i
    · exact v7
    · exact v17
    · exact v27
  · fin_cases i
    · exact v8
    · exact v18
    · exact v28
  · fin_cases i
    · exact v9
    · exact v19
    · exact v29

lemma gradOne0 : pderiv 0 (∏ j : Fin 3, arrangementOne j) =
      term 1 0 4 (32) +
      term 1 1 3 (-10) +
      term 1 2 2 (-26) +
      term 1 3 1 (6) +
      term 1 4 0 (4) +
      term 3 0 2 (-28) +
      term 3 1 1 (4) +
      term 3 2 0 (12) +
      term 5 0 0 (6) := by
  norm_num [Fin.prod_univ_three, arrangementOne, term_eq, pderiv_mul, pderiv_pow,
    Pi.single_apply, pderiv_X, _root_.map_ofNat]
  ring

lemma gradOne1 : pderiv 1 (∏ j : Fin 3, arrangementOne j) =
      term 0 0 5 (6) +
      term 0 1 4 (28) +
      term 0 2 3 (-21) +
      term 0 3 2 (-16) +
      term 0 4 1 (10) +
      term 2 0 3 (-5) +
      term 2 1 2 (-26) +
      term 2 2 1 (9) +
      term 2 3 0 (8) +
      term 4 0 1 (1) +
      term 4 1 0 (6) := by
  norm_num [Fin.prod_univ_three, arrangementOne, term_eq, pderiv_mul, pderiv_pow,
    Pi.single_apply, pderiv_X, _root_.map_ofNat]
  ring

lemma gradOne2 : pderiv 2 (∏ j : Fin 3, arrangementOne j) =
      term 0 0 5 (-72) +
      term 0 1 4 (30) +
      term 0 2 3 (56) +
      term 0 3 2 (-21) +
      term 0 4 1 (-8) +
      term 0 5 0 (2) +
      term 2 0 3 (64) +
      term 2 1 2 (-15) +
      term 2 2 1 (-26) +
      term 2 3 0 (3) +
      term 4 0 1 (-14) +
      term 4 1 0 (1) := by
  norm_num [Fin.prod_univ_three, arrangementOne, term_eq, pderiv_mul, pderiv_pow,
    Pi.single_apply, pderiv_X, _root_.map_ofNat]
  ring

-- Equate degree-eight coefficients. Setting the x³ coefficient of the third
-- cubic to zero adds the thirtieth independent equation.
set_option maxHeartbeats 5000000 in
lemma vanishOne (g : Cubics) (hg : g ∈ (relationMap arrangementOne 3).ker)
    (hf : entry 3 0 0 (g 2) = 0) : g = 0 := by
  have hh : ∑ i, (g i : PlanePolynomial) * pderiv i (∏ j, arrangementOne j) = 0 := hg
  have row (x y z : ℕ) := congrArg (entry x y z) hh
  simp only [Fin.sum_univ_three, gradOne0, gradOne1, gradOne2, mul_add,
    entry_add, entry_shift, entry_zero] at row
  have r0 := row 0 0 8
  have r1 := row 0 1 7
  have r2 := row 0 2 6
  have r3 := row 0 3 5
  have r4 := row 0 4 4
  have r5 := row 0 5 3
  have r6 := row 0 6 2
  have r7 := row 0 7 1
  have r9 := row 1 0 7
  have r10 := row 1 1 6
  have r12 := row 1 3 4
  have r15 := row 1 6 1
  have r16 := row 1 7 0
  have r17 := row 2 0 6
  have r21 := row 2 4 2
  have r23 := row 2 6 0
  have r24 := row 3 0 5
  have r25 := row 3 1 4
  have r26 := row 3 2 3
  have r29 := row 3 5 0
  have r31 := row 4 1 3
  have r34 := row 4 4 0
  have r36 := row 5 1 2
  have r38 := row 5 3 0
  have r39 := row 6 0 2
  have r40 := row 6 1 1
  have r42 := row 7 0 1
  have r43 := row 7 1 0
  have r44 := row 8 0 0
  clear row hh hg
  simp only [Nat.reduceLeDiff, Nat.reduceSub, and_true, and_false,
    ↓reduceIte, zero_add, add_zero] at r0 r1 r2 r3 r4 r5 r6 r7 r9 r10 r12 r15 r16 r17 r21 r23 r24 r25 r26 r29 r31 r34 r36 r38 r39 r40 r42 r43 r44
  apply all_cubic_entries
  grind (splits := 40) only

lemma gradTwo0 : pderiv 0 (∏ j : Fin 3, arrangementTwo j) =
      term 0 0 5 (12) +
      term 0 2 3 (-14) +
      term 0 4 1 (4) +
      term 1 0 4 (22) +
      term 1 1 3 (-20) +
      term 1 2 2 (-20) +
      term 1 3 1 (12) +
      term 1 4 0 (4) +
      term 2 0 3 (-30) +
      term 2 2 1 (18) +
      term 3 0 2 (-24) +
      term 3 1 1 (8) +
      term 3 2 0 (12) +
      term 4 0 1 (10) +
      term 5 0 0 (6) := by
  norm_num [Fin.prod_univ_three, arrangementTwo, term_eq, pderiv_mul, pderiv_pow,
    Pi.single_apply, pderiv_X, _root_.map_ofNat]
  ring

lemma gradTwo1 : pderiv 1 (∏ j : Fin 3, arrangementTwo j) =
      term 0 0 5 (12) +
      term 0 1 4 (14) +
      term 0 2 3 (-42) +
      term 0 3 2 (-8) +
      term 0 4 1 (20) +
      term 1 1 3 (-28) +
      term 1 3 1 (16) +
      term 2 0 3 (-10) +
      term 2 1 2 (-20) +
      term 2 2 1 (18) +
      term 2 3 0 (8) +
      term 3 1 1 (12) +
      term 4 0 1 (2) +
      term 4 1 0 (6) := by
  norm_num [Fin.prod_univ_three, arrangementTwo, term_eq, pderiv_mul, pderiv_pow,
    Pi.single_apply, pderiv_X, _root_.map_ofNat]
  ring

lemma gradTwo2 : pderiv 2 (∏ j : Fin 3, arrangementTwo j) =
      term 0 0 5 (-36) +
      term 0 1 4 (60) +
      term 0 2 3 (28) +
      term 0 3 2 (-42) +
      term 0 4 1 (-4) +
      term 0 5 0 (4) +
      term 1 0 4 (60) +
      term 1 2 2 (-42) +
      term 1 4 0 (4) +
      term 2 0 3 (44) +
      term 2 1 2 (-30) +
      term 2 2 1 (-20) +
      term 2 3 0 (6) +
      term 3 0 2 (-30) +
      term 3 2 0 (6) +
      term 4 0 1 (-12) +
      term 4 1 0 (2) +
      term 5 0 0 (2) := by
  norm_num [Fin.prod_univ_three, arrangementTwo, term_eq, pderiv_mul, pderiv_pow,
    Pi.single_apply, pderiv_X, _root_.map_ofNat]
  ring

-- For the second sextic, thirty coefficient equations already have full rank.
set_option maxHeartbeats 5000000 in
lemma vanishTwo (g : Cubics) (hg : g ∈ (relationMap arrangementTwo 3).ker) :
    g = 0 := by
  have hh : ∑ i, (g i : PlanePolynomial) * pderiv i (∏ j, arrangementTwo j) = 0 := hg
  have row (x y z : ℕ) := congrArg (entry x y z) hh
  simp only [Fin.sum_univ_three, gradTwo0, gradTwo1, gradTwo2, mul_add,
    entry_add, entry_shift, entry_zero] at row
  have r0 := row 0 0 8
  have r1 := row 0 1 7
  have r2 := row 0 2 6
  have r3 := row 0 3 5
  have r4 := row 0 4 4
  have r5 := row 0 5 3
  have r6 := row 0 6 2
  have r7 := row 0 7 1
  have r8 := row 0 8 0
  have r9 := row 1 0 7
  have r10 := row 1 1 6
  have r15 := row 1 6 1
  have r16 := row 1 7 0
  have r17 := row 2 0 6
  have r21 := row 2 4 2
  have r22 := row 2 5 1
  have r23 := row 2 6 0
  have r24 := row 3 0 5
  have r25 := row 3 1 4
  have r28 := row 3 4 1
  have r29 := row 3 5 0
  have r30 := row 4 0 4
  have r34 := row 4 4 0
  have r35 := row 5 0 3
  have r38 := row 5 3 0
  have r39 := row 6 0 2
  have r41 := row 6 2 0
  have r42 := row 7 0 1
  have r43 := row 7 1 0
  have r44 := row 8 0 0
  clear row hh hg
  simp only [Nat.reduceLeDiff, Nat.reduceSub, and_true, and_false,
    ↓reduceIte, zero_add, add_zero] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r15 r16 r17 r21 r22 r23 r24 r25 r28 r29 r30 r34 r35 r38 r39 r41 r42 r43 r44
  apply all_cubic_entries
  grind (splits := 40) only

noncomputable def cubicTerm (a b c : ℕ) (r : ℂ) (h : a+b+c = 3) :
    homogeneousSubmodule Coordinates ℂ 3 :=
  ⟨term a b c r, isHomogeneous_monomial r (by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    exact h)⟩

-- An integral cubic syzygy for the first sextic.
noncomputable def generator : Cubics :=
  ![cubicTerm 0 0 3 (-36) (by decide) +
      cubicTerm 0 1 2 (24) (by decide) +
      cubicTerm 0 2 1 (36) (by decide) +
      cubicTerm 0 3 0 (-12) (by decide) +
      cubicTerm 2 0 1 (13) (by decide) +
      cubicTerm 2 1 0 (-7) (by decide),
    cubicTerm 1 0 2 (-12) (by decide) +
      cubicTerm 1 1 1 (13) (by decide) +
      cubicTerm 1 2 0 (11) (by decide) +
      cubicTerm 3 0 0 (6) (by decide),
    cubicTerm 1 0 2 (-17) (by decide) +
      cubicTerm 1 1 1 (5) (by decide) +
      cubicTerm 1 2 0 (24) (by decide) +
      cubicTerm 3 0 0 (6) (by decide)]

lemma generator_rel : generator ∈ (relationMap arrangementOne 3).ker := by
  change ∑ i, (generator i : PlanePolynomial) * pderiv i (∏ j, arrangementOne j) = 0
  norm_num [Fin.sum_univ_three, gradOne0, gradOne1, gradOne2, generator, cubicTerm,
    term_eq, _root_.map_ofNat]
  ring

lemma entry_term (x y z a b c : ℕ) (r : ℂ) :
    entry x y z (term a b c r) = if a = x ∧ b = y ∧ c = z then r else 0 := by
  classical
  have he : powers a b c = powers x y z ↔ a = x ∧ b = y ∧ c = z := by
    constructor
    · intro h; exact ⟨DFunLike.congr_fun h 0, DFunLike.congr_fun h 1, DFunLike.congr_fun h 2⟩
    · rintro ⟨rfl,rfl,rfl⟩; rfl
  simp only [entry, term, coeff_monomial, he]

lemma generator_entry : entry 3 0 0 (generator 2) = 6 := by
  norm_num [generator, cubicTerm, entry_add, entry_term]

lemma rankOne : Module.finrank ℂ (relationMap arrangementOne 3).ker = 1 := by
  let w : (relationMap arrangementOne 3).ker := ⟨generator,generator_rel⟩
  have hw : w ≠ 0 := by
    intro h
    have hh := congrArg (fun v : (relationMap arrangementOne 3).ker =>
      entry 3 0 0 (v.val 2)) h
    change entry 3 0 0 (generator 2) = entry 3 0 0 0 at hh
    rw [generator_entry, entry_zero] at hh
    norm_num at hh
  apply (finrank_eq_one_iff_of_nonzero' w hw).2
  intro v
  let c := entry 3 0 0 (v.val 2) / 6
  refine ⟨c, ?_⟩
  apply Subtype.ext
  apply eq_of_sub_eq_zero
  apply vanishOne
  · exact Submodule.sub_mem _ (Submodule.smul_mem _ c generator_rel) v.property
  · change entry 3 0 0 (c • (generator 2 : PlanePolynomial) - (v.val 2 : PlanePolynomial)) = 0
    simp only [entry, coeff_sub, coeff_smul, smul_eq_mul]
    change c * entry 3 0 0 (generator 2) - entry 3 0 0 (v.val 2) = 0
    rw [generator_entry]
    dsimp [c]
    ring

lemma rankTwo : Module.finrank ℂ (relationMap arrangementTwo 3).ker = 0 := by
  have hk : (relationMap arrangementTwo 3).ker = ⊥ := by
    apply le_antisymm _ bot_le
    intro g hg
    exact vanishTwo g hg
  rw [hk]
  exact finrank_bot ℂ _
end OMA.ConicPair

open OMA.ConicPair

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_31452.main := by
  obtain ⟨e, he⟩ := chartOne
  obtain ⟨f, hf⟩ := chartTwo
  refine ⟨smoothOne, smoothTwo, ⟨Equiv.refl _, e.symm.trans f, ?_⟩, rankOne, rankTwo⟩
  intro p i
  simpa only [Equiv.apply_symm_apply, Equiv.trans_apply, Equiv.refl_apply] using
    (he (e.symm p) i).trans (hf (e.symm p) i).symm
