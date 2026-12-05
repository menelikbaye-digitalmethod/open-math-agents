import OMAStatements.S_mo_348508
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators Polynomial
open OMA.S_mo_348508

namespace OMA.S_mo_348508

private theorem map_blockSum {A B : Type*} [Ring A] [Ring B] (g : A →+* B)
    {n m : ℕ} (e : Mat A n) (f : Mat A m) :
    g.mapMatrix (blockSum e f) = blockSum (g.mapMatrix e) (g.mapMatrix f) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  change g (blockSum e f (finSumFinEquiv i) (finSumFinEquiv j)) =
    blockSum (g.mapMatrix e) (g.mapMatrix f) (finSumFinEquiv i) (finSumFinEquiv j)
  simp only [blockSum, Matrix.coe_reindexRingEquiv, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases i <;> cases j <;> simp

private theorem blockSum_mul {A : Type*} [Ring A] {n m : ℕ}
    (a c : Mat A n) (b d : Mat A m) :
    blockSum a b * blockSum c d = blockSum (a * c) (b * d) := by
  simp [blockSum, Matrix.fromBlocks_multiply]

private theorem blockSum_one {A : Type*} [Ring A] {n m : ℕ} :
    blockSum (1 : Mat A n) (1 : Mat A m) = 1 := by
  simp [blockSum, Matrix.fromBlocks_one]

private theorem blockSum_single_zero {A : Type*} [Ring A] {n m : ℕ} (i j : Fin n) (a : A) :
    blockSum (Matrix.single i j a) (0 : Mat A m) =
      Matrix.single (Fin.castAdd m i) (Fin.castAdd m j) a := by
  ext x y
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
  rw [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_left]
  simp only [blockSum, Matrix.coe_reindexRingEquiv, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.single, Matrix.of_apply,
    EmbeddingLike.apply_eq_iff_eq]
  cases x <;> cases y <;> simp

theorem invertIdempotent_universal {R : Type*} [Ring R] (e : R)
    (he : IsIdempotentElem e) :
    let I : TwoSidedIdeal R := TwoSidedIdeal.span {1 - e}
    IsUnit (I.ringCon.mk' e) ∧
      ∀ (S : Type*) [Ring S] (f : R →+* S), IsUnit (f e) →
        ∃! g : InvertIdempotent e →+* S, g.comp I.ringCon.mk' = f := by
  let I : TwoSidedIdeal R := TwoSidedIdeal.span {1 - e}
  change IsUnit (I.ringCon.mk' e) ∧ _
  constructor
  · have hz : I.ringCon.mk' (1 - e) = 0 := Quotient.sound
      ((I.mem_iff _).mp (TwoSidedIdeal.subset_span (Set.mem_singleton _)))
    rw [map_sub, map_one] at hz
    rw [← sub_eq_zero.mp hz]
    exact isUnit_one
  · intro S _ f hf
    have hi : IsIdempotentElem (f e) := by
      change f e * f e = f e
      rw [← map_mul, he.eq]
    have hOne := (IsIdempotentElem.iff_eq_one_of_isUnit hf).mp hi
    have hKer : I ≤ TwoSidedIdeal.ker f := by
      apply TwoSidedIdeal.span_le.mpr
      intro x hx
      have hx' : x = 1 - e := hx
      change x ∈ TwoSidedIdeal.ker f
      exact (TwoSidedIdeal.mem_ker f).mpr (by rw [hx', map_sub, map_one, hOne, sub_self])
    have hCon : I.ringCon ≤ RingCon.ker f := by
      intro x y hxy
      change f x = f y
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact (TwoSidedIdeal.mem_ker f).mp (hKer ((I.rel_iff x y).mp hxy))
    exact ⟨I.ringCon.lift f hCon, RingCon.lift_comp_mk' hCon,
      fun g hg => RingCon.lift_unique hCon g hg⟩

private theorem localization_pad_subsingleton {A : Type*} [Ring A] {n k : ℕ}
    (e : Idem A n) (hk : 0 < k) :
    Subsingleton (InvertIdempotent (pad e k).1) := by
  let I : TwoSidedIdeal (Mat A (n + k)) := TwoSidedIdeal.span {1 - (pad e k).1}
  let j : Fin (n + k) := finSumFinEquiv (Sum.inr ⟨0, hk⟩)
  have hj : (1 - (pad e k).1) j j = 1 := by
    have hz : (pad e k).1 j j = 0 := by
      simp only [j, pad, sumIdem, zeroIdem, blockSum, Matrix.coe_reindexRingEquiv,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    simp [hz]
  have hm : 1 - (pad e k).1 ∈ I := TwoSidedIdeal.subset_span (Set.mem_singleton _)
  have hs (i : Fin (n + k)) : Matrix.single i i 1 ∈ I := by
    have h := I.mul_mem_right _ (Matrix.single j i 1)
      (I.mul_mem_left (Matrix.single i j 1) _ hm)
    simpa only [Matrix.single_mul_mul_single, hj, mul_one] using h
  have hOne : (1 : Mat A (n + k)) ∈ I := by
    rw [← Matrix.sum_single_one]
    exact sum_mem fun i _ => hs i
  have hRel : I.ringCon 1 0 := (I.mem_iff _).mp hOne
  have hQuot : (1 : InvertIdempotent (pad e k).1) = 0 :=
    Quotient.sound hRel
  exact subsingleton_of_zero_eq_one hQuot.symm

private theorem padded_localizations_iso {A : Type*} [Ring A] {n m k l : ℕ}
    (e : Idem A n) (f : Idem A m) (hk : 0 < k) (hl : 0 < l) :
    Nonempty (InvertIdempotent (pad e k).1 ≃+* InvertIdempotent (pad f l).1) := by
  let := localization_pad_subsingleton e hk
  let := localization_pad_subsingleton f hl
  exact ⟨{
    toFun := fun _ => 0
    invFun := fun _ => 0
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _
    map_mul' := fun _ _ => Subsingleton.elim _ _
    map_add' := fun _ _ => Subsingleton.elim _ _ }⟩

theorem localization_preserved : Preserved.{0} .localization := by
  intro A _ n _ e f _
  exact padded_localizations_iso e f (by decide) (by decide)

private theorem allows_pos {t : Tower} {n : ℕ} (h : t.Allows n) : 0 < n := by
  cases t with
  | consecutive => exact h
  | doubling =>
    obtain ⟨k, rfl⟩ := h
    exact pow_pos (by decide) _

private theorem allows_one (t : Tower) : t.Allows 1 := by
  cases t
  · exact Nat.zero_lt_succ _
  · exact ⟨0, rfl⟩

private theorem allows_two (t : Tower) : t.Allows 2 := by
  cases t
  · exact Nat.zero_lt_succ _
  · exact ⟨1, rfl⟩

private theorem allows_larger {t : Tower} {n m : ℕ}
    (hn : t.Allows n) (hm : t.Allows m) :
    ∃ N, t.Allows N ∧ n < N ∧ m < N := by
  cases t with
  | consecutive => exact ⟨n + m + 1, Nat.zero_lt_succ _, by omega, by omega⟩
  | doubling =>
    obtain ⟨i, rfl⟩ := hn
    obtain ⟨j, rfl⟩ := hm
    exact ⟨2 ^ (max i j + 1), ⟨_, rfl⟩,
      pow_lt_pow_right₀ (by decide) (Nat.lt_succ_of_le (le_max_left i j)),
      pow_lt_pow_right₀ (by decide) (Nat.lt_succ_of_le (le_max_right i j))⟩

theorem localization_stable_subsingleton (A : Type*) [Ring A] (t : Tower) :
    Subsingleton (Stable A t .localization) := by
  constructor
  intro x y
  induction x using Quot.ind with
  | _ x =>
    induction y using Quot.ind with
    | _ y =>
      obtain ⟨⟨n, e⟩, hn⟩ := x
      obtain ⟨⟨m, f⟩, hm⟩ := y
      obtain ⟨N, hN, hnN, hmN⟩ := allows_larger hn hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnN.le
      obtain ⟨l, hml⟩ := Nat.exists_eq_add_of_le hmN.le
      have hk : 0 < k := by omega
      have hl : 0 < l := by omega
      have he : Quot.mk (Step A t .localization) (atStage hn e) =
          Quot.mk _ (atStage hN (pad e k)) := Quot.sound (Step.pad hn hN e)
      have hf (hm' : t.Allows (m + l)) :
          Quot.mk (Step A t .localization) (atStage hm f) =
            Quot.mk _ (atStage hm' (pad f l)) := Quot.sound (Step.pad hm hm' f)
      have hSame {s : ℕ} (p q : Idem A s)
          (h : Nonempty (InvertIdempotent p.1 ≃+* InvertIdempotent q.1))
          (hh : t.Allows s) :
          Quot.mk (Step A t .localization) (atStage hh p) = Quot.mk _ (atStage hh q) :=
        Quot.sound (Step.same hh h)
      have hMatch {s s' : ℕ} (hs : s = s') (p : Idem A s) (q : Idem A s')
          (h : Nonempty (InvertIdempotent p.1 ≃+* InvertIdempotent q.1))
          (hp : t.Allows s) (hq : t.Allows s') :
          Quot.mk (Step A t .localization) (atStage hp p) =
            Quot.mk _ (atStage hq q) := by
        subst s'
        exact hSame p q h hp
      exact he.trans ((hMatch hml (pad e k) (pad f l) (padded_localizations_iso e f hk hl) hN (hml ▸ hN)).trans
        (hf (hml ▸ hN)).symm)

theorem localization_no_kTheory (t : Tower) : ¬ GivesKTheory.{0} t .localization := by
  rintro ⟨_, A, ring, monoid, _, hNontrivial⟩
  let := ring
  let := monoid
  let := localization_stable_subsingleton A t
  exact not_nontrivial _ hNontrivial

private def HasCentralAnnihilator {A : Type*} [Ring A] {n : ℕ} (e : Mat A n) : Prop :=
  ∃ z ∈ Set.center (Mat A n), z ≠ 0 ∧ z * e = 0

private theorem annihilator_map {A : Type*} [Ring A] {n : ℕ}
    (φ : Mat A n ≃+* Mat A n) {e : Mat A n} :
    HasCentralAnnihilator e → HasCentralAnnihilator (φ e) := by
  rintro ⟨z, hz, hnz, hze⟩
  have hz' := Semigroup.mem_center_iff.mp hz
  refine ⟨φ z, Semigroup.mem_center_iff.mpr ?_, ?_, by rw [← map_mul, hze, map_zero]⟩
  · intro y
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [← map_mul, ← map_mul, hz' x]
  · exact fun h => hnz (φ.injective (h.trans (map_zero φ).symm))

private theorem scalar_mul_entries {A : Type*} [Ring A] {n : ℕ} (a : A) (M : Mat A n) :
    (Matrix.scalar (Fin n) a) * M = M.map (a * ·) := by
  ext i j
  simp [Matrix.scalar, Matrix.diagonal_mul, Matrix.map_apply]

private theorem scalar_pad_zero {A : Type*} [Ring A] {n k : ℕ} (a : A) (e : Mat A n) :
    Matrix.scalar (Fin (n + k)) a * blockSum e (0 : Mat A k) = 0 ↔
      Matrix.scalar (Fin n) a * e = 0 := by
  simp only [scalar_mul_entries]
  constructor
  · intro h
    ext i j
    have hh := congrArg (fun M : Mat A (n + k) => M (Fin.castAdd k i) (Fin.castAdd k j)) h
    simpa [blockSum, Matrix.reindex_apply, Matrix.submatrix_apply,
      ← finSumFinEquiv_apply_left] using hh
  · intro h
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    cases i <;> cases j <;>
      simp [blockSum, Matrix.reindex_apply, Matrix.submatrix_apply,
        show ∀ i j, a * e i j = 0 from fun i j => congrArg (fun M : Mat A n => M i j) h]

private theorem scalar_ne_zero {A : Type*} [Ring A] {n : ℕ} (hn : 0 < n) (a : A) :
    Matrix.scalar (Fin n) a ≠ 0 ↔ a ≠ 0 := by
  constructor
  · rintro h rfl
    simp at h
  · intro h he
    have hh := congrArg (fun M : Mat A n => M ⟨0, hn⟩ ⟨0, hn⟩) he
    exact h (by simpa using hh)

private theorem annihilator_pad {A : Type*} [CommRing A] {n k : ℕ} (hn : 0 < n)
    (e : Idem A n) :
    HasCentralAnnihilator (pad e k).1 ↔ HasCentralAnnihilator e.1 := by
  have hnk : 0 < n + k := by omega
  simp only [HasCentralAnnihilator, Matrix.center_eq_range, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, hne, he⟩
    exact ⟨_, ⟨a, rfl⟩, (scalar_ne_zero hn a).mpr ((scalar_ne_zero hnk a).mp hne),
      (scalar_pad_zero a e.1).mp he⟩
  · rintro ⟨_, ⟨a, rfl⟩, hne, he⟩
    exact ⟨_, ⟨a, rfl⟩, (scalar_ne_zero hnk a).mpr ((scalar_ne_zero hn a).mp hne),
      (scalar_pad_zero a e.1).mpr he⟩

private theorem annihilator_stable {A : Type*} [CommRing A] {t : Tower} {n m : ℕ}
    (hn : t.Allows n) (hm : t.Allows m) (e : Idem A n) (f : Idem A m)
    (h : stableClass .automorphism hn e = stableClass .automorphism hm f) :
    HasCentralAnnihilator e.1 ↔ HasCentralAnnihilator f.1 := by
  let P (x : TowerIdem A t) := HasCentralAnnihilator x.1.2.1
  have hStep (x y : TowerIdem A t) (hxy : Step A t .automorphism x y) : P x = P y := by
    apply propext
    cases hxy with
    | @same k h p q hpq =>
      obtain ⟨φ, hφ⟩ := hpq
      have hInv := φ.symm_apply_eq.mpr hφ.symm
      change HasCentralAnnihilator p.1 ↔ HasCentralAnnihilator q.1
      exact ⟨fun hz => hφ ▸ annihilator_map φ hz,
        fun hz => hInv ▸ annihilator_map φ.symm hz⟩
    | pad h _ e => exact (annihilator_pad (allows_pos h) e).symm
  exact Iff.of_eq (congrArg (Quot.lift P hStep) h)

private def swapRat : ℚ × ℚ ≃+* ℚ × ℚ where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private def leftIdem : Idem (ℚ × ℚ) 1 :=
  ⟨Matrix.single 0 0 (1, 0), by simp [IsIdempotentElem, Prod.mk_mul_mk]⟩

private def rightIdem : Idem (ℚ × ℚ) 1 :=
  ⟨swapRat.mapMatrix leftIdem.1, by
    unfold IsIdempotentElem
    rw [← map_mul, leftIdem.2.eq]⟩

private theorem left_sum_annihilator :
    HasCentralAnnihilator (sumIdem leftIdem leftIdem).1 := by
  refine ⟨Matrix.scalar _ (0, 1), ?_, (scalar_ne_zero (by decide) _).mpr (by simp), ?_⟩
  · rw [Matrix.center_eq_range]
    exact Set.mem_range_self _
  · rw [scalar_mul_entries]
    apply Matrix.ext
    intro i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    change (0, 1) * (blockSum leftIdem.1 leftIdem.1 (finSumFinEquiv i) (finSumFinEquiv j)) = 0
    simp only [blockSum, Matrix.coe_reindexRingEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply]
    cases i <;> cases j <;> simp [leftIdem, Matrix.single, apply_ite, Prod.mk_mul_mk]

private theorem mixed_sum_no_annihilator :
    ¬ HasCentralAnnihilator (sumIdem rightIdem leftIdem).1 := by
  rintro ⟨z, hz, hnz, hze⟩
  rw [Matrix.center_eq_range] at hz
  obtain ⟨a, rfl⟩ := hz
  rw [scalar_mul_entries] at hze
  have h1 := congrArg (fun M : Mat (ℚ × ℚ) 2 => (M 0 0).2) hze
  have h2 := congrArg (fun M : Mat (ℚ × ℚ) 2 => (M 1 1).1) hze
  change a.2 * 1 = 0 at h1
  change a.1 * 1 = 0 at h2
  rw [mul_one] at h1 h2
  exact (scalar_ne_zero (by decide) a).mp hnz (show a = (0, 0) from Prod.ext h2 h1)

theorem automorphism_no_block_sum (t : Tower) :
    ¬ ∃ add, BlockSumLaw (ℚ × ℚ) t .automorphism add := by
  rintro ⟨add, hadd⟩
  have h01 := allows_one t
  have h02 := allows_two t
  have heq : stableClass .automorphism h01 leftIdem = stableClass .automorphism h01 rightIdem :=
    Quot.sound (Step.same h01 ⟨swapRat.mapMatrix, rfl⟩)
  have hsum : stableClass .automorphism h02 (sumIdem leftIdem leftIdem) =
      stableClass .automorphism h02 (sumIdem rightIdem leftIdem) :=
    (hadd h01 h01 h02 _ _).symm.trans
      ((congrArg (fun z => add z (stableClass .automorphism h01 leftIdem)) heq).trans
        (hadd h01 h01 h02 _ _))
  exact mixed_sum_no_annihilator
    ((annihilator_stable h02 h02 _ _ hsum).mp left_sum_annihilator)

theorem automorphism_no_kTheory (t : Tower) : ¬ GivesKTheory.{0} t .automorphism := by
  intro h
  obtain ⟨m, hm⟩ := h.1 (ℚ × ℚ)
  exact automorphism_no_block_sum t ⟨m.add, hm⟩

noncomputable section

private abbrev Poly := ℚ[X]

private abbrev gluedRing : Subring Poly :=
  (Polynomial.evalRingHom 0).eqLocus (Polynomial.evalRingHom 1)

private abbrev Glue := ↥gluedRing

private abbrev liftMatrix {n : ℕ} : Mat Glue n →+* Mat Poly n :=
  gluedRing.subtype.mapMatrix

private abbrev evalMatrix {n : ℕ} (x : ℚ) : Mat Poly n →+* Mat ℚ n :=
  (Polynomial.evalRingHom x).mapMatrix

private theorem liftMatrix_injective {n : ℕ} :
    Function.Injective (liftMatrix (n := n)) := by
  intro A B h
  apply Matrix.ext
  intro i j
  exact Subtype.ext (congrArg (fun M : Mat Poly n => M i j) h)

private theorem eval_liftMatrix {n : ℕ} (M : Mat Glue n) :
    evalMatrix 0 (liftMatrix M) = evalMatrix 1 (liftMatrix M) := by
  ext i j
  exact (M i j).2

private def packMatrix {n : ℕ} (M : Mat Poly n)
    (h : evalMatrix 0 M = evalMatrix 1 M) : Mat Glue n :=
  Matrix.of fun i j => ⟨M i j, congrArg (fun N : Mat ℚ n => N i j) h⟩

@[simp] private theorem lift_pack {n : ℕ} (M : Mat Poly n)
    (h : evalMatrix 0 M = evalMatrix 1 M) :
    liftMatrix (packMatrix M h) = M := rfl

-- Squaring this unimodular polynomial matrix gives endpoint values I and -I.
private def rotation : Mat Poly 2 :=
  !![1 - Polynomial.X ^ 2, -Polynomial.X;
    2 * Polynomial.X - Polynomial.X ^ 3, 1 - Polynomial.X ^ 2]

private def rotationInv : Mat Poly 2 :=
  !![1 - Polynomial.X ^ 2, Polynomial.X;
    -(2 * Polynomial.X - Polynomial.X ^ 3), 1 - Polynomial.X ^ 2]

private theorem rotation_mul_inv : rotation * rotationInv = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, rotationInv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem rotation_inv_mul : rotationInv * rotation = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, rotationInv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private def P : Mat Poly 2 := rotation * rotation
private def Q : Mat Poly 2 := rotationInv * rotationInv

private theorem P_mul_Q : P * Q = 1 := by
  calc
    P * Q = rotation * (rotation * rotationInv) * rotationInv := by simp only [P, Q, mul_assoc]
    _ = 1 := by simp [rotation_mul_inv]

private theorem Q_mul_P : Q * P = 1 := by
  calc
    Q * P = rotationInv * (rotationInv * rotation) * rotation := by simp only [P, Q, mul_assoc]
    _ = 1 := by simp [rotation_inv_mul]

private theorem eval_rotation_zero : evalMatrix 0 rotation = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [RingHom.mapMatrix, rotation, Matrix.one_apply]

private theorem eval_rotationInv_zero : evalMatrix 0 rotationInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [RingHom.mapMatrix, rotationInv, Matrix.one_apply]

private theorem eval_rotation_one : evalMatrix 1 rotation = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [RingHom.mapMatrix, rotation]

private theorem eval_rotationInv_one : evalMatrix 1 rotationInv = !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [RingHom.mapMatrix, rotationInv]

private theorem eval_P_zero : evalMatrix 0 P = 1 := by
  rw [P, map_mul, eval_rotation_zero, mul_one]

private theorem eval_Q_zero : evalMatrix 0 Q = 1 := by
  rw [Q, map_mul, eval_rotationInv_zero, mul_one]

private theorem eval_P_one : evalMatrix 1 P = -1 := by
  rw [P, map_mul, eval_rotation_one]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem eval_Q_one : evalMatrix 1 Q = -1 := by
  rw [Q, map_mul, eval_rotationInv_one]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem conjugate_glues {U V : Mat Poly 2}
    (hU0 : evalMatrix 0 U = 1) (hV0 : evalMatrix 0 V = 1)
    (hU1 : evalMatrix 1 U = -1) (hV1 : evalMatrix 1 V = -1) (M : Mat Glue 2) :
    evalMatrix 0 (U * liftMatrix M * V) = evalMatrix 1 (U * liftMatrix M * V) := by
  rw [map_mul, map_mul, map_mul, map_mul, hU0, hV0, hU1, hV1, eval_liftMatrix M]
  simp

private def conjugate : Mat Glue 2 ≃+* Mat Glue 2 where
  toFun M := packMatrix (P * liftMatrix M * Q)
    (conjugate_glues eval_P_zero eval_Q_zero eval_P_one eval_Q_one M)
  invFun M := packMatrix (Q * liftMatrix M * P)
    (conjugate_glues eval_Q_zero eval_P_zero eval_Q_one eval_P_one M)
  left_inv M := by
    apply liftMatrix_injective
    dsimp only
    rw [lift_pack, lift_pack]
    calc
      _ = (Q * P) * liftMatrix M * (Q * P) := by simp only [mul_assoc]
      _ = _ := by rw [Q_mul_P, one_mul, mul_one]
  right_inv M := by
    apply liftMatrix_injective
    dsimp only
    rw [lift_pack, lift_pack]
    calc
      _ = (P * Q) * liftMatrix M * (P * Q) := by simp only [mul_assoc]
      _ = _ := by rw [P_mul_Q, one_mul, mul_one]
  map_mul' M N := by
    apply liftMatrix_injective
    simp only [lift_pack, map_mul]
    calc
      P * (liftMatrix M * liftMatrix N) * Q =
          P * (liftMatrix M * (Q * P) * liftMatrix N) * Q := by rw [Q_mul_P, mul_one]
      _ = P * liftMatrix M * Q * (P * liftMatrix N * Q) := by simp only [mul_assoc]
  map_add' M N := by
    apply liftMatrix_injective
    simp only [lift_pack, map_add, mul_add, add_mul]

private theorem lift_conjugate (M : Mat Glue 2) :
    liftMatrix (conjugate M) = P * liftMatrix M * Q := rfl

private def E {A : Type*} [Ring A] {n : ℕ} (i j : Fin n) : Mat A n :=
  Matrix.single i j 1

private theorem map_E {A B : Type*} [Ring A] [Ring B] {n : ℕ} (f : A →+* B) (i j : Fin n) :
    f.mapMatrix (E i j) = E i j := by
  ext k l
  change f (E i j k l) = E i j k l
  by_cases h : i = k ∧ j = l
  · simp only [E, Matrix.single, Matrix.of_apply, if_pos h, map_one]
  · simp only [E, Matrix.single, Matrix.of_apply, if_neg h, map_zero]

private def glueIdem : Idem Glue 2 :=
  ⟨E 0 0, by simp [IsIdempotentElem, E]⟩

private def conjugateIdem : Idem Glue 2 :=
  ⟨conjugate glueIdem.1, by
    unfold IsIdempotentElem
    rw [← map_mul, glueIdem.2.eq]⟩

private theorem pad_E {A : Type*} [Ring A] :
    blockSum (E (0 : Fin 2) 0 : Mat A 2) (0 : Mat A 1) = E (0 : Fin 3) 0 := by
  simpa [E] using (blockSum_single_zero (m := 1) (0 : Fin 2) 0 (1 : A))

private theorem evalMatrix_det {n : ℕ} (x : ℚ) (M : Mat Poly n) :
    (evalMatrix x M).det = Polynomial.eval x M.det :=
  ((Polynomial.evalRingHom x).map_det M).symm

set_option maxHeartbeats 800000 in
private theorem no_conjugate_extension :
    ¬ Same .automorphism (pad glueIdem 1) (pad conjugateIdem 1) := by
  rintro ⟨φ, hφ⟩
  let U : Mat Poly 3 := blockSum P (1 : Mat Poly 1)
  let V : Mat Poly 3 := blockSum Q (1 : Mat Poly 1)
  let F (i j : Fin 3) : Mat Poly 3 := liftMatrix (φ (E i j))
  have hU0 : evalMatrix 0 U = 1 := by
    change (Polynomial.evalRingHom 0).mapMatrix (blockSum P (1 : Mat Poly 1)) = 1
    rw [map_blockSum]
    rw [show (Polynomial.evalRingHom 0).mapMatrix P = 1 from eval_P_zero, map_one, blockSum_one]
  have hU1 : evalMatrix 1 U = Matrix.diagonal ![-1, -1, 1] := by
    change (Polynomial.evalRingHom 1).mapMatrix (blockSum P (1 : Mat Poly 1)) = _
    rw [map_blockSum, show (Polynomial.evalRingHom 1).mapMatrix P = -1 from eval_P_one, map_one]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hVU : V * U = 1 := by
    change blockSum Q (1 : Mat Poly 1) * blockSum P (1 : Mat Poly 1) = _
    rw [blockSum_mul, Q_mul_P, mul_one, blockSum_one]
  have hF (i j : Fin 3) : evalMatrix 0 (F i j) = evalMatrix 1 (F i j) :=
    eval_liftMatrix _
  have h00 : F 0 0 = U * (E 0 0 : Mat Poly 3) * V := by
    have hh : φ (E 0 0) = blockSum (conjugate (E 0 0)) (0 : Mat Glue 1) := by
      simpa only [pad, sumIdem, glueIdem, conjugateIdem, zeroIdem, pad_E] using hφ
    change gluedRing.subtype.mapMatrix (φ (E 0 0)) = _
    rw [hh, map_blockSum, show gluedRing.subtype.mapMatrix (conjugate (E 0 0)) =
      P * liftMatrix (E 0 0) * Q from lift_conjugate _, map_zero]
    change blockSum (P * gluedRing.subtype.mapMatrix (E 0 0) * Q) (0 : Mat Poly 1) =
      blockSum P (1 : Mat Poly 1) * (E 0 0 : Mat Poly 3) * blockSum Q (1 : Mat Poly 1)
    rw [map_E, ← pad_E (A := Poly), blockSum_mul, blockSum_mul, mul_zero, zero_mul]
  have hMatrixUnit (i j : Fin 3) :
      F 0 i * F j 0 = if i = j then F 0 0 else 0 := by
    by_cases h : i = j
    · subst j
      simp only [F, if_true, ← map_mul, E, Matrix.single_mul_single_same, mul_one]
    · have hz : (Matrix.single 0 i 1 : Mat Glue 3) * Matrix.single j 0 1 = 0 :=
        Matrix.single_mul_single_of_ne 1 0 i j h 1
      simp only [F, if_neg h, ← map_mul, E, hz, map_zero]
  -- The images of the matrix units transport the first column of U to a basis.
  let T : Mat Poly 3 := Matrix.of fun i j => (F j 0 * U) i 0
  let W : Mat Poly 3 := Matrix.of fun i j => (V * F 0 i) 0 j
  have hInv : W * T = 1 := by
    apply Matrix.ext
    intro i j
    change ((V * F 0 i) * (F j 0 * U)) 0 0 = (1 : Mat Poly 3) i j
    rw [show (V * F 0 i) * (F j 0 * U) = V * (F 0 i * F j 0) * U by
      simp only [mul_assoc], hMatrixUnit]
    by_cases h : i = j
    · subst j
      simp only [if_true, h00, Matrix.one_apply_eq]
      have h : V * (U * (E (0 : Fin 3) 0 : Mat Poly 3) * V) * U = E 0 0 := by
        calc
          _ = (V * U) * (E 0 0 : Mat Poly 3) * (V * U) := by simp only [mul_assoc]
          _ = _ := by simp [hVU]
      rw [h]
      simp [E]
    · simp [h]
  have hT : evalMatrix 1 T = -evalMatrix 0 T := by
    ext i j
    have h0 : (evalMatrix 0 T) i j = (evalMatrix 0 (F j 0 * U)) i 0 := rfl
    have h1 : (evalMatrix 1 T) i j = (evalMatrix 1 (F j 0 * U)) i 0 := rfl
    rw [h1, Matrix.neg_apply, h0, map_mul, map_mul, hU0, hU1, mul_one, ← hF]
    simp [Matrix.mul_diagonal]
  have hDetMul : W.det * T.det = 1 := by
    rw [← Matrix.det_mul, hInv, Matrix.det_one]
  have hUnit : IsUnit T.det :=
    ⟨⟨T.det, W.det, by simpa only [mul_comm] using hDetMul, hDetMul⟩, rfl⟩
  have hConstant : Polynomial.eval 1 T.det = Polynomial.eval 0 T.det := by
    rw [Polynomial.eq_C_of_degree_eq_zero (Polynomial.isUnit_iff_degree_eq_zero.mp hUnit)]
    simp
  have hEnd : (evalMatrix 1 T).det = (evalMatrix 0 T).det := by
    rw [evalMatrix_det, evalMatrix_det]
    exact hConstant
  have hNeg : (evalMatrix 1 T).det = -(evalMatrix 0 T).det := by
    rw [hT, Matrix.det_neg]
    norm_num
  have hZero : (evalMatrix 0 T).det = 0 := by
    linarith [hEnd, hNeg]
  have hCheck := congrArg (fun M : Mat Poly 3 => (evalMatrix 0 M).det) hInv
  rw [map_mul, Matrix.det_mul, hZero, mul_zero, map_one, Matrix.det_one] at hCheck
  exact zero_ne_one hCheck

theorem automorphism_not_preserved : ¬ Preserved.{0} .automorphism := by
  intro h
  exact no_conjugate_extension (h Glue 2 (by decide) glueIdem conjugateIdem ⟨conjugate, rfl⟩)

end

private def boolSum (ι : Type*) : Bool × ι ≃ ι ⊕ ι where
  toFun p := if p.1 then Sum.inr p.2 else Sum.inl p.2
  invFun := Sum.elim (fun i => (false, i)) (fun i => (true, i))
  left_inv := by rintro ⟨b, i⟩; cases b <;> rfl
  right_inv := by intro s; cases s <;> rfl

private def doubleEquiv (A : Type*) [Ring A] (n : ℕ) :
    Matrix Bool Bool (Mat A n) ≃+* Mat A (n + n) :=
  (Matrix.compRingEquiv Bool (Fin n) A).trans
    (Matrix.reindexRingEquiv A ((boolSum (Fin n)).trans finSumFinEquiv))

private theorem doubleEquiv_single {A : Type*} [Ring A] {n : ℕ} (M : Mat A n) :
    doubleEquiv A n (Matrix.single false false M) = blockSum M (0 : Mat A n) := by
  apply Matrix.ext
  intro i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  have h (k : Fin n ⊕ Fin n) :
      ((boolSum (Fin n)).trans finSumFinEquiv).symm (finSumFinEquiv k) =
        (boolSum (Fin n)).symm k := by
    change (boolSum (Fin n)).symm (finSumFinEquiv.symm (finSumFinEquiv k)) = _
    rw [Equiv.symm_apply_apply]
  simp only [doubleEquiv, blockSum, RingEquiv.trans_apply, Matrix.compRingEquiv_apply,
    Matrix.coe_reindexRingEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    h, Equiv.symm_apply_apply]
  cases i <;> cases j <;> rfl

theorem automorphism_preserved_by_doubling {A : Type*} [Ring A] {n : ℕ}
    {e f : Idem A n} (h : Same .automorphism e f) :
    Same .automorphism (pad e n) (pad f n) := by
  obtain ⟨φ, hφ⟩ := h
  let β := doubleEquiv A n
  refine ⟨β.symm.trans (φ.mapMatrix.trans β), ?_⟩
  change β (φ.mapMatrix (β.symm (blockSum e.1 (0 : Mat A n)))) = blockSum f.1 (0 : Mat A n)
  rw [← doubleEquiv_single e.1, ← doubleEquiv_single f.1]
  change β (φ.mapMatrix (β.symm (β (Matrix.single false false e.1)))) =
    β (Matrix.single false false f.1)
  rw [RingEquiv.symm_apply_apply]
  congr 1
  change (Matrix.single false false e.1).map φ = Matrix.single false false f.1
  rw [Matrix.map_single, hφ]

theorem answers : ¬ Preserved.{0} .automorphism ∧ Preserved.{0} .localization ∧
    ∀ (t : Tower) (r : Kind), ¬ GivesKTheory.{0} t r := by
  refine ⟨automorphism_not_preserved, localization_preserved, fun t r => ?_⟩
  cases r
  · exact automorphism_no_kTheory t
  · exact localization_no_kTheory t

end OMA.S_mo_348508

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348508.main) :=
  fun h => OMA.S_mo_348508.answers.1 h.1
