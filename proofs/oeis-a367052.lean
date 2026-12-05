import OMAStatements.S_oeis_a367052
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Relation
import Mathlib.Tactic

namespace OMA.P_oeis_a367052

open OMA.S_oeis_a367052
open scoped Classical

/-- Build the `{0, 1}`-matrix from a chosen loop vertex `v` and a DAG `R`. -/
noncomputable def Q2 {n : ℕ} (v : Fin n) (R : Fin n → Fin n → Prop) :
    Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if (i = v ∧ j = v) ∨ R i j then 1 else 0

lemma Q5 {n : ℕ} (v : Fin n) (R : Fin n → Fin n → Prop) (i j : Fin n) :
    Q2 v R i j = 0 ∨ Q2 v R i j = 1 := by
  dsimp [Q2]
  split_ifs <;> simp

lemma Q6 {n : ℕ} (hn : 1 ≤ n) (v : Fin n)
    {R : Fin n → Fin n → Prop} (hR : isDAG R) :
    (Q2 v R).charpoly = Polynomial.X ^ n - Polynomial.X ^ (n - 1) := by
  -- Define `depth u = |{x | TransGen R x u}|` and injective `b u = n * depth u + u.val`.
  let depth : Fin n → ℕ := fun u => (Finset.univ.filter (fun x => Relation.TransGen R x u)).card
  have v0 : ∀ {u w : Fin n}, R u w → depth u < depth w := by
    intro u w huw
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · grind
    · intro heq
      have hmem : u ∈ Finset.univ.filter (fun x => Relation.TransGen R x w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.TransGen.single huw⟩
      rw [← heq, Finset.mem_filter] at hmem
      exact hR u hmem.2
  let b : Fin n → ℕ := fun u => n * depth u + u.val
  have v1 : Function.Injective b := by
    intro u w h
    dsimp [b] at h
    have hu := u.isLt; have hw := w.isLt
    have hval : u.val = w.val := by
      have hmod := congr_arg (· % n) h
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hw] at hmod
      omega
    omega
  have hbt : (Q2 v R).charmatrix.BlockTriangular b := by
    intro i j hji
    have hij : i ≠ j := fun h => by simp_all
    have hnR : ¬ R i j := by
      intro hRij
      have hdl := v0 hRij
      have hi := i.isLt
      have hbi_lt : b i < b j := by dsimp [b]; nlinarith
      omega
    have hA0 : Q2 v R i j = 0 := by
      dsimp [Q2]
      grind
    simp [hij, hA0]
  rw [Matrix.charpoly, hbt.det]
  have v12 : ∏ k ∈ Finset.univ.image b,
      ((Q2 v R).charmatrix.toSquareBlock b k).det =
      ∏ u : Fin n, (Polynomial.X - Polynomial.C (Q2 v R u u)) := by
    rw [Finset.prod_image (fun x _ y _ h => v1 h)]
    refine Finset.prod_congr rfl (fun u _ => ?_)
    have : Unique {i : Fin n // b i = b u} :=
      { default := ⟨u, rfl⟩
        uniq := fun ⟨i, hi⟩ => Subtype.ext (v1 hi) }
    rw [Matrix.det_unique]
    have hdef : (default : {i : Fin n // b i = b u}).1 = u :=
      v1 (default : {i : Fin n // b i = b u}).2
    simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.charmatrix, hdef]
  rw [v12]
  have v5 : ∀ u : Fin n, Q2 v R u u = if u = v then 1 else 0 := by
    intro u
    dsimp [Q2]
    grind
  have v9 := Finset.mul_prod_erase Finset.univ (fun u : Fin n => Polynomial.X - Polynomial.C (Q2 v R u u)) (Finset.mem_univ v)
  rw [← v9, v5 v, if_pos rfl, map_one]
  have v8 : ∏ u ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (Q2 v R u u)) =
      Polynomial.X ^ (n - 1) := by
    have v10 : ∏ u ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (Q2 v R u u)) =
        ∏ _u ∈ Finset.univ.erase v, (Polynomial.X : Polynomial ℚ) := by
      refine Finset.prod_congr rfl (fun u hu => ?_)
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      rw [v5 u, if_neg huv, map_zero, sub_zero]
    rw [v10, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
  rw [v8, sub_mul, one_mul, ← pow_succ', Nat.sub_add_cancel hn]

lemma Q3 {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℚ}
    (hcp : A.charpoly = Polynomial.X ^ n - Polynomial.X ^ (n - 1)) :
    ∀ k : ℕ, 1 ≤ k → (A ^ k).trace = 1 := by
  have hch : A ^ n = A ^ (n - 1) := by
    have h0 := Matrix.aeval_self_charpoly A
    rw [hcp, map_sub, map_pow, map_pow, Polynomial.aeval_X] at h0
    grind
  have htrA : A.trace = 1 := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have h := Matrix.trace_eq_neg_charpoly_coeff A
    rw [hcp, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow] at h
    have hne : n - 1 ≠ n := by omega
    simp [hne] at h
    omega
  rcases eq_or_lt_of_le hn with rfl | hn2
  · aesop
  · set P : Matrix (Fin n) (Fin n) ℚ := A ^ (n - 1)
    set Q : Matrix (Fin n) (Fin n) ℚ := A - P
    have hAP : A * P = P := by
      dsimp [P]; rw [← pow_succ', Nat.sub_add_cancel hn]; exact hch
    have hPA : P * A = P := by
      dsimp [P]; rw [← pow_succ, Nat.sub_add_cancel hn]; exact hch
    have v4 : ∀ m : ℕ, A ^ m * P = P := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, mul_assoc, hAP, ih]
    have hPP : P * P = P := v4 (n - 1)
    have hPQ : P * Q = 0 := by dsimp [Q]; rw [mul_sub, hPA, hPP, sub_self]
    have hQP : Q * P = 0 := by dsimp [Q]; rw [sub_mul, hAP, hPP, sub_self]
    have hQkp : ∀ k : ℕ, 1 ≤ k → Q ^ k * P = 0 := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simpa using hQP
        · rw [pow_succ, mul_assoc, hQP, mul_zero]
    have hQk : ∀ k : ℕ, 1 ≤ k → A ^ k = P + Q ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · dsimp [Q]; simp
        · rw [pow_succ, ih hkpos, pow_succ, show A = P + Q by dsimp [Q]; abel]
          rw [add_mul, mul_add, mul_add, hPP, hPQ, hQkp k hkpos]
          simp
    have v6 : IsNilpotent Q := by
      refine ⟨n - 1, ?_⟩
      grind
    have v3 : ∀ N : Matrix (Fin n) (Fin n) ℚ, IsNilpotent N → N.trace = 0 := by
      intro N ⟨m, hm⟩
      have hlin : IsNilpotent (Matrix.toLin' N) := by
        refine ⟨m, ?_⟩
        have hpow : ∀ r, (Matrix.toLin' N) ^ r = Matrix.toLin' (N ^ r) := by simp
        grind
      have v2 := LinearMap.isNilpotent_trace_of_isNilpotent hlin
      have v7 : LinearMap.trace ℚ (Fin n → ℚ) (Matrix.toLin' N) = N.trace := by simp
      rw [v7] at v2
      exact v2.eq_zero
    have htrQ : Q.trace = 0 := v3 Q v6
    have htrP : P.trace = 1 := by
      have h := hQk 1 le_rfl
      rw [pow_one, pow_one] at h
      have htr := congr_arg Matrix.trace h
      rw [Matrix.trace_add, htrA, htrQ, add_zero] at htr
      grind
    intro k hk
    rw [hQk k hk, Matrix.trace_add, htrP, v3 (Q ^ k) (v6.pow_of_pos (by omega)), add_zero]

lemma Q1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}
    (hnn : ∀ i j, 0 ≤ A i j) : ∀ k i j, 0 ≤ (A ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun u _ => mul_nonneg (ih i u) (hnn u j))

lemma Q8 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}
    (hnn : ∀ i j, 0 ≤ A i j) (v : Fin n) (hv : A v v = 1) :
    ∀ k, 1 ≤ (A ^ k) v v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc (1 : ℚ) = (1 : ℚ) * 1 := by norm_num
      _ ≤ (A ^ k) v v * A v v := by rw [hv]; linarith
      _ ≤ ∑ u : Fin n, (A ^ k) v u * A u v :=
          Finset.single_le_sum (fun u _ => mul_nonneg (Q1 hnn k v u) (hnn u v)) (Finset.mem_univ v)

lemma Q4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}
    (hnn : ∀ i j, 0 ≤ A i j) {R : Fin n → Fin n → Prop}
    (hRA : ∀ i j, R i j → A i j = 1) {u w : Fin n} (h : Relation.TransGen R u w) :
    ∃ k ≥ 1, 1 ≤ (A ^ k) u w := by
  induction h with
  | single hr =>
    exact ⟨1, le_rfl, by rw [pow_one, hRA _ _ hr]⟩
  | tail _ hr ih =>
    obtain ⟨k, hk, hge⟩ := ih
    refine ⟨k + 1, by omega, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    calc (1 : ℚ) = 1 * 1 := by norm_num
      _ ≤ (A ^ k) u _ * A _ _ := by rw [hRA _ _ hr]; linarith
      _ ≤ ∑ x : Fin n, (A ^ k) u x * A x _ :=
          Finset.single_le_sum (fun x _ => mul_nonneg (Q1 hnn k u x) (hnn x _)) (Finset.mem_univ _)

lemma Q0 {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℚ}
    (hA : isTargetMatrix A) : ∃! v : Fin n, A v v = 1 := by
  have htr1 : A.trace = 1 := by
    have := Q3 hn hA.2 1 le_rfl
    grind
  have hnn : ∀ i j, 0 ≤ A i j := fun i j => by rcases hA.1 i j with h | h <;> linarith
  have hex : ∃ v : Fin n, A v v = 1 := by
    by_contra hall
    push Not at hall
    have h0 : ∀ i : Fin n, A i i = 0 := fun i => (hA.1 i i).resolve_right (hall i)
    have : A.trace = 0 := by simp [Matrix.trace, h0]
    grind
  obtain ⟨v, hv⟩ := hex
  refine ⟨v, hv, fun u hu => ?_⟩
  by_contra huv
  have hge2 : 2 ≤ A.trace := by
    have hsum := Finset.add_sum_erase Finset.univ (fun i : Fin n => A i i) (Finset.mem_univ v)
    have hmem : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
    have hle := Finset.single_le_sum (fun i _ => hnn i i) hmem
    change (2 : ℚ) ≤ ∑ i : Fin n, A i i
    grind
  linarith

lemma Q7 {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℚ}
    (hA : isTargetMatrix A) : isDAG (fun i j => i ≠ j ∧ A i j = 1) := by
  intro u hcyc
  have hnn : ∀ i j, 0 ≤ A i j := fun i j => by rcases hA.1 i j with h | h <;> linarith
  obtain ⟨v, hv, _⟩ := Q0 hn hA
  -- Find a vertex `w ≠ v` on the cycle `hcyc : TransGen R u u`!
  set R : Fin n → Fin n → Prop := fun i j => i ≠ j ∧ A i j = 1
  have v11 : ∃ w : Fin n, w ≠ v ∧ Relation.TransGen R w w := by
    have v13 : ∀ {a b c : Fin n}, Relation.ReflTransGen R a b → R b c → Relation.TransGen R a c := by grind
    by_cases huv : u = v
    · subst huv
      rcases Relation.TransGen.head'_iff.mp hcyc with ⟨w, huw, hwu⟩
      exact ⟨w, huw.1.symm, v13 hwu huw⟩
    · exact ⟨u, huv, hcyc⟩
  obtain ⟨w, hwv, hww⟩ := v11
  obtain ⟨k, hk, hkw⟩ := Q4 hnn (fun _ _ h => h.2) hww
  have hkv : 1 ≤ (A ^ k) v v := Q8 hnn v hv k
  have htr1 : (A ^ k).trace = 1 := Q3 hn hA.2 k hk
  have hge2 : 2 ≤ (A ^ k).trace := by
    have hsum := Finset.add_sum_erase Finset.univ (fun i : Fin n => (A ^ k) i i) (Finset.mem_univ v)
    have hmem : w ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩
    have hle := Finset.single_le_sum (fun i _ => Q1 hnn k i i) hmem
    change (2 : ℚ) ≤ ∑ i : Fin n, (A ^ k) i i
    grind
  linarith

lemma prove_a367052 (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {A : Matrix (Fin n) (Fin n) ℚ // isTargetMatrix A} =
      n * Nat.card {R : Fin n → Fin n → Prop // isDAG R} := by
  have heq : {A : Matrix (Fin n) (Fin n) ℚ // isTargetMatrix A} ≃
      Fin n × {R : Fin n → Fin n → Prop // isDAG R} :=
    { toFun := fun ⟨A, hA⟩ =>
        ⟨(Q0 hn hA).choose, ⟨fun i j => i ≠ j ∧ A i j = 1, Q7 hn hA⟩⟩
      invFun := fun ⟨v, ⟨R, hR⟩⟩ =>
        ⟨Q2 v R, ⟨Q5 v R, Q6 hn v hR⟩⟩
      left_inv := by
        rintro ⟨A, hA⟩
        apply Subtype.ext
        ext i j
        have hv := (Q0 hn hA).choose_spec
        dsimp [Q2]
        by_cases hij : i = j
        · subst hij
          by_cases hiv : i = (Q0 hn hA).choose
          · subst hiv; simp [hv.1]
          · have h0 : A i i = 0 := (hA.1 i i).resolve_right (fun h1 => hiv (hv.2 i h1))
            simp [hiv, h0]
        · rcases hA.1 i j with h0 | h1
          · grind
          · grind
      right_inv := by
        rintro ⟨v, ⟨R, hR⟩⟩
        have hmat : isTargetMatrix (Q2 v R) := ⟨Q5 v R, Q6 hn v hR⟩
        have v14 : (Q0 hn hmat).choose = v := by
          have hv1 : Q2 v R v v = 1 := by dsimp [Q2]; simp
          grind
        refine Prod.ext v14 ?_
        apply Subtype.ext
        ext i j
        dsimp [Q2]
        have hnr : ∀ x, ¬ R x x := fun x h => hR x (Relation.TransGen.single h)
        by_cases hij : i = j
        · subst hij; simp [hnr i]
        · by_cases hrij : R i j
          · simp [hij, hrij]
          · have hnot : ¬ ((i = v ∧ j = v) ∨ R i j) := by
              rintro (⟨rfl, rfl⟩ | h)
              · exact hij rfl
              · exact hrij h
            rw [if_neg hnot]
            simp [hij, hrij] }
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]

end OMA.P_oeis_a367052

theorem OMA.solution : type_of% @OMA.S_oeis_a367052.main :=
  OMA.P_oeis_a367052.prove_a367052
