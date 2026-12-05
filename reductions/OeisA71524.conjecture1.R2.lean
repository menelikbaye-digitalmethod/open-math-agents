import FormalConjectures.OEIS.«71524»
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormDet

/-! Fixed dyadic precision for the two boundary rows in Sun's determinant.
The parity decomposition is due to @Medrov. The integer seed and the two
one-sided congruence criteria are from the Astra project. -/
namespace OMA.R_OeisA71524_conjecture1_R2

open Matrix
open scoped Matrix

-- Credit: @Medrov, parity decomposition of the original sequence.
private theorem blocks (m : ℕ) :
    |OeisA71524.a (2*m)| = Matrix.det (fun (i j : Fin m) => if ((2*i.val+1)^2 + (2*j.val+2)^2).Prime then (1:ℤ) else 0) ^ 2 ∧
    |OeisA71524.a (2*m+1)| = Matrix.det (fun (i j : Fin m) => if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then (1:ℤ) else 0) ^ 2 := by
  let entry (i j : ℕ) : ℤ := if (i^2 + j^2).Prime then 1 else 0
  have entry_comm (i j : ℕ) : entry i j = entry j i := by simp [entry, add_comm]
  have entry_zero_of_even {i j : ℕ} (h : Even (i^2+j^2)) (hlt : 2 < i^2+j^2) :
      entry i j = 0 := by
    apply if_neg
    intro hp
    have := hp.even_iff.mp h
    omega
  have even_even (i j : ℕ) : entry (2*i+2) (2*j+2) = 0 := by
    refine entry_zero_of_even ?_ ?_
    · exact ⟨2*i^2+4*i+2*j^2+4*j+4, by ring⟩
    · have h : 2 ≤ (2*i+2) := by omega
      have hsq := Nat.pow_le_pow_left h 2
      omega
  have odd_odd (i j : ℕ) : entry (2*i+3) (2*j+1) = 0 := by
    refine entry_zero_of_even ?_ ?_
    · exact ⟨2*i^2+6*i+2*j^2+2*j+5, by ring⟩
    · have h : 3 ≤ (2*i+3) := by omega
      have hsq := Nat.pow_le_pow_left h 2
      omega
  let interleave (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2*m) := {
    toFun
      | .inl i => ⟨2*i.val, by omega⟩
      | .inr i => ⟨2*i.val+1, by omega⟩
    invFun i := if i.val % 2 = 0 then .inl ⟨i.val/2, by omega⟩ else .inr ⟨i.val/2, by omega⟩
    left_inv s := by cases s with
      | inl i => simp
      | inr i => simp; apply Fin.ext; dsimp; omega
    right_inv i := by
      by_cases h : i.val % 2 = 0
      · simp only [if_pos h]; apply Fin.ext; dsimp; omega
      · simp only [if_neg h]; apply Fin.ext; dsimp; omega }
  let cross (m shift : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun i j =>
    entry (2*i.val + (2*shift+1)) (2*j.val+2)
  let raw (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => entry (i.val+1) (j.val+1)
  let surround (m : ℕ) : Fin m ⊕ (Fin 1 ⊕ Fin m) ≃ Option (Fin m ⊕ Fin m) := {
    toFun
      | .inl i => some (.inl i)
      | .inr (.inl _) => none
      | .inr (.inr j) => some (.inr j)
    invFun
      | none => .inr (.inl 0)
      | some (.inl i) => .inl i
      | some (.inr j) => .inr (.inr j)
    left_inv := by
      rintro (i | (j | k))
      · rfl
      · rw [Subsingleton.elim j 0]
      · rfl
    right_inv := by rintro (_ | (i | j)) <;> rfl }
  let around {m : ℕ} (e : Fin m ⊕ Fin m ≃ Fin (2*m)) :=
    ((surround m).trans e.optionCongr).trans (finSuccEquiv (2*m)).symm
  constructor
  ·
    let e := interleave m
    let f := (Equiv.sumComm (Fin m) (Fin m)).trans e
    let b := cross m 0
    let d : Matrix (Fin m) (Fin m) ℤ := fun i j => entry (2*i.val+1) (2*j.val+1)
    have hm : (raw (2*m)).submatrix e f = fromBlocks b d 0 b.transpose := by
      ext i j
      cases i with
      | inl i => cases j with
        | inl j => rfl
        | inr j => rfl
      | inr i => cases j with
        | inl j => exact even_even i.val j.val
        | inr j => exact entry_comm _ _
    change |(raw _).det| = b.det ^ 2
    rw [← abs_det_submatrix_equiv_equiv e f, hm, det_fromBlocks_zero₂₁, det_transpose,
      ← sq, abs_of_nonneg (sq_nonneg _)]
  ·
    let e := around ((Equiv.sumComm (Fin m) (Fin m)).trans (interleave m))
    let f := around (interleave m)
    let b := cross m 1
    let v : Matrix (Fin m) (Fin 1) ℤ := fun i _ => entry (2*i.val+2) 1
    let c : Matrix (Fin 1 ⊕ Fin m) (Fin m) ℤ := fun i j =>
      match i with
      | .inl _ => entry 1 (2*j.val+2)
      | .inr _ => 0
    have hm : (raw (2*m+1)).submatrix e f =
        fromBlocks b 0 c (fromBlocks 1 0 v b.transpose) := by
      ext i j
      rcases i with i | (i | i) <;> rcases j with j | (j | j)
      · rfl
      · exact odd_odd i.val 0
      · exact odd_odd i.val (j.val+1)
      · rfl
      · have : i = j := Subsingleton.elim _ _
        subst j
        change entry 1 1 = (1 : Matrix (Fin 1) (Fin 1) ℤ) i i
        simp [entry, Nat.prime_two]
      · exact (entry_comm _ _).trans (odd_odd j.val 0)
      · exact even_even i.val j.val
      · rfl
      · exact entry_comm _ _
    change |(raw _).det| = b.det ^ 2
    rw [← abs_det_submatrix_equiv_equiv e f, hm, det_fromBlocks_zero₁₂,
      det_fromBlocks_zero₁₂, det_one, one_mul, det_transpose, ← sq,
      abs_of_nonneg (sq_nonneg _)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
/-- The signed initial determinant, checked entrywise and by Bird's determinant algorithm. -/
private theorem seed : Matrix.det (fun i j : Fin 14 =>
    if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then (1 : ℤ) else 0) = 42 := by
  let A : Matrix (Fin 14) (Fin 14) ℤ :=
    !![1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1;
     1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0;
     0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0;
     0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0;
     1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1;
     1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1;
     1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0;
     0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0;
     0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0;
     0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1;
     1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0;
     0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0]
  have entries : ∀ i j : Fin 14,
      (if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then (1 : ℤ) else 0) = A i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  have eq : (fun i j : Fin 14 => if ((2*i.val+3)^2+(2*j.val+2)^2).Prime then (1 : ℤ) else 0) = A :=
    Matrix.ext entries
  rw [eq]
  dsimp only [A]
  eval_det

/-- The adjugate identity at the last column, with no regularity assumptions. -/
private theorem border_identity {K : Type*} [CommRing K] {m : ℕ}
    (A : Matrix (Fin (m+1)) (Fin (m+1)) K) (i : Fin (m+1)) (v : Fin (m+1) → K)
    (zero : ∀ j, j ≠ i → (A *ᵥ v) j = 0) :
    A.det * v (Fin.last m) = (-1 : K)^(i.val+m) *
      (A.submatrix i.succAbove (Fin.last m).succAbove).det * (A *ᵥ v) i := by
  have image : A *ᵥ v = Pi.single i ((A *ᵥ v) i) := by
    funext j
    by_cases eq : j = i
    · subst j
      rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne eq, zero j eq]
  have h := congrArg (fun y => (A.adjugate *ᵥ y) (Fin.last m)) image
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply,
    smul_eq_mul, mulVec_single] at h
  change A.det * v (Fin.last m) = A.adjugate (Fin.last m) i * (A *ᵥ v) i at h
  rwa [adjugate_fin_succ_eq_det_submatrix, Fin.val_last] at h

private theorem factorial_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1) : A.det.natAbs ≤ m.factorial := by
  have small (i j) : AbsoluteValue.abs (A i j) ≤ (1 : ℤ) := by
    rcases binary i j with e | e <;> simp [e]
  have bound := Matrix.det_le (A := A) (abv := AbsoluteValue.abs) small
  have hz : (A.det.natAbs : ℤ) ≤ (m.factorial : ℤ) := by
    simpa [Int.natCast_natAbs] using bound
  exact_mod_cast hz

private theorem not_dvd_of_small {k : ℕ} {x : ℤ} (nz : x ≠ 0) (small : x.natAbs < 2^k) :
    ¬ (2 : ℤ)^k ∣ x := by
  intro h
  have dv : 2^k ∣ x.natAbs := by
    rw [← Int.natCast_dvd, Nat.cast_pow, Nat.cast_ofNat]
    exact h
  exact (not_le_of_gt small) (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dv)

private theorem product_survives {k : ℕ} {x y : ℤ} (hx : ¬ (2 : ℤ)^k ∣ x)
    (hy : ¬ (2 : ℤ)^k ∣ y) : ((x*y : ℤ) : ZMod (2^(k+k))) ≠ 0 := by
  have dvd (e : ℕ) (z : ℤ) : (2 : ℤ)^e ∣ z ↔ z = 0 ∨ e ≤ padicValInt 2 z := by
    simpa only [Nat.cast_ofNat] using padicValInt_dvd_iff (p := 2) e z
  rw [dvd] at hx hy
  have xn : x ≠ 0 := fun h => hx (Or.inl h)
  have yn : y ≠ 0 := fun h => hy (Or.inl h)
  have vx : padicValInt 2 x < k := lt_of_not_ge (fun le => hx (Or.inr le))
  have vy : padicValInt 2 y < k := lt_of_not_ge (fun le => hy (Or.inr le))
  rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_ofNat, dvd,
    padicValInt.mul xn yn]
  exact not_or.mpr ⟨mul_ne_zero xn yn, by omega⟩

/-- A witness need only distinguish one boundary at half the precision of the
common equations. Its last coordinate may be even. -/
private theorem integer_border {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)
    (i : Fin (m+1)) (v : Fin (m+1) → ℤ) (k : ℕ)
    (minor : ¬ (2 : ℤ)^k ∣ (A.submatrix i.succAbove (Fin.last m).succAbove).det)
    (common : ∀ j, j ≠ i → (2 : ℤ)^(k+k) ∣ (A *ᵥ v) j)
    (edge : ¬ (2 : ℤ)^k ∣ (A *ᵥ v) i) : A.det ≠ 0 := by
  let q := 2^(k+k)
  let F := A.map (Int.cast : ℤ → ZMod q)
  let w (j : Fin (m+1)) : ZMod q := v j
  have eval (j) : (F *ᵥ w) j = ((A *ᵥ v) j : ZMod q) := by
    simp only [F, w, mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  have zero (j) (different : j ≠ i) : (F *ᵥ w) j = 0 := by
    rw [eval, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using common j different
  let D := (A.submatrix i.succAbove (Fin.last m).succAbove).det
  have castMinor : (F.submatrix i.succAbove (Fin.last m).succAbove).det = (D : ZMod q) :=
    (Int.cast_det _).symm
  have nz : ((D * (A *ᵥ v) i : ℤ) : ZMod q) ≠ 0 := product_survives minor edge
  have eq := border_identity F i w zero
  intro h
  have hz : F.det = 0 := by rw [← Int.cast_det, h, Int.cast_zero]
  rw [hz, zero_mul, castMinor, eval, mul_assoc, ← Int.cast_mul] at eq
  apply nz
  rcases Nat.even_or_odd (i.val+m) with par | par <;>
    simpa only [par.neg_one_pow, one_mul, neg_one_mul, neg_eq_zero] using eq.symm

/-- The matching integral column of the adjugate yields an exact witness for each
nonsingular square whose determinant is small enough at the chosen precision. -/
private theorem adjugate_witness {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (i : Fin m) (k : ℕ) (detect : ¬ (2 : ℤ)^k ∣ A.det) :
    ∃ v : Fin m → ℤ, (∀ j, j ≠ i → (A *ᵥ v) j = 0) ∧ ¬ (2 : ℤ)^k ∣ (A *ᵥ v) i := by
  let v := A.adjugate.col i
  have eval (j) : (A *ᵥ v) j = if j=i then A.det else 0 := by
    change (A*A.adjugate) j i = _
    rw [mul_adjugate]
    by_cases e : j=i <;> simp [e]
  exact ⟨v, fun j ne => by rw [eval, if_neg ne], by rwa [eval, if_pos rfl]⟩

/-- An integer combination distinguishes the last odd row at factorial precision. -/
def H1 : Prop := ∀ m : ℕ, 14 ≤ m →
  let K := Nat.log 2 ((m+1).factorial) + 1
  ∃ v : Fin (m+1) → ℤ,
    let S (r : ℕ) := ∑ j : Fin (m+1), (if (r^2+(2*j.val+2)^2).Prime then (1 : ℤ) else 0) * v j
    (∀ i : Fin m, (2 : ℤ)^(K+K) ∣ S (2*i.val+3)) ∧ ¬ (2 : ℤ)^K ∣ S (2*m+3)

/-- An integer combination distinguishes the first odd row at factorial precision. -/
def H2 : Prop := ∀ m : ℕ, 14 ≤ m →
  let K := Nat.log 2 ((m+1).factorial) + 1
  ∃ v : Fin (m+1) → ℤ,
    let S (r : ℕ) := ∑ j : Fin (m+1), (if (r^2+(2*j.val+2)^2).Prime then (1 : ℤ) else 0) * v j
    (∀ i : Fin m, (2 : ℤ)^(K+K) ∣ S (2*i.val+3)) ∧ ¬ (2 : ℤ)^K ∣ S 1

theorem main : H1 → H2 → type_of% @OeisA71524.conjecture1 := by
  intro lower upper
  let e (r c : ℕ) : ℤ := if (r^2+c^2).Prime then 1 else 0
  let B (m s : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun i j => e (2*i.val+s) (2*j.val+2)
  have bounded (m s) : (B m s).det.natAbs ≤ m.factorial := by
    apply factorial_bound
    intro i j
    dsimp only [B, e]
    split <;> simp
  have branches (m : ℕ) (hm : 14 ≤ m) (previous : (B m 3).det ≠ 0) :
      (B (m+1) 1).det ≠ 0 ∧ (B (m+1) 3).det ≠ 0 := by
    let K := Nat.log 2 ((m+1).factorial) + 1
    have small : m.factorial < 2^K :=
      (Nat.factorial_le (Nat.le_succ m)).trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
    have old := not_dvd_of_small previous ((bounded m 3).trans_lt small)
    constructor
    · obtain ⟨v, common, edge⟩ := upper m hm
      apply integer_border (B (m+1) 1) 0 v K ?_ ?_ edge
      · have eq : (B (m+1) 1).submatrix (0 : Fin (m+1)).succAbove (Fin.last m).succAbove = B m 3 := by
          ext i j
          simp only [submatrix_apply, Fin.zero_succAbove, Fin.succAbove_last]
          change e (2*(i.val+1)+1) (2*j.val+2) = e (2*i.val+3) (2*j.val+2)
          rw [show 2*(i.val+1)+1=2*i.val+3 by omega]
        rwa [eq]
      · intro j
        refine Fin.cases (fun h => (h rfl).elim) (fun i _ => ?_) j
        simpa only [mulVec, dotProduct, B, e, Fin.val_succ, show 2*(i.val+1)+1=2*i.val+3 by omega]
          using common i
    · obtain ⟨v, common, edge⟩ := lower m hm
      apply integer_border (B (m+1) 3) (Fin.last m) v K ?_ ?_ edge
      · rw [Fin.succAbove_last]
        exact old
      · intro j
        exact Fin.lastCases (fun h => (h rfl).elim) (fun i _ => common i) j
  have odd (m : ℕ) (hm : 14 ≤ m) : (B m 3).det ≠ 0 := by
    induction m, hm using Nat.le_induction with
    | base => rw [show (B 14 3).det = 42 from seed]; decide
    | succ m hm ih => exact (branches m hm ih).2
  have even (m : ℕ) (hm : 14 ≤ m) : (B (m+1) 1).det ≠ 0 := (branches m hm (odd m hm)).1
  intro n hn
  let m := n/2
  obtain ⟨he, ho⟩ := blocks m
  change |OeisA71524.a (2*m)| = (B m 1).det^2 at he
  change |OeisA71524.a (2*m+1)| = (B m 3).det^2 at ho
  intro z
  rcases Nat.mod_two_eq_zero_or_one n with parity | parity
  · have regular := even (m-1) (by dsimp [m]; omega)
    rw [show m-1+1 = m by dsimp [m]; omega] at regular
    rw [show 2*m = n by dsimp [m]; omega, z, abs_zero] at he
    exact pow_ne_zero 2 regular he.symm
  · rw [show 2*m+1 = n by dsimp [m]; omega, z, abs_zero] at ho
    exact pow_ne_zero 2 (odd m (by dsimp [m]; omega)) ho.symm

/-- The same two children follow from the original assertion by taking actual
adjugate columns. Their magnitudes are bounded by the same factorial precision. -/
theorem necessary : (type_of% @OeisA71524.conjecture1) → H1 ∧ H2 := by
  intro root
  let e (r c : ℕ) : ℤ := if (r^2+c^2).Prime then 1 else 0
  let B (m s : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun i j => e (2*i.val+s) (2*j.val+2)
  let K (m : ℕ) := Nat.log 2 ((m+1).factorial) + 1
  have bounded (m s : ℕ) : (B (m+1) s).det.natAbs < 2^(K m) := by
    apply lt_of_le_of_lt (factorial_bound _ ?_) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
    intro i j
    dsimp only [B, e]
    split <;> simp
  have regular (m : ℕ) (hm : 14 ≤ m) : (B (m+1) 1).det ≠ 0 ∧ (B (m+1) 3).det ≠ 0 := by
    obtain ⟨he, ho⟩ := blocks (m+1)
    change |OeisA71524.a (2*(m+1))| = (B (m+1) 1).det^2 at he
    change |OeisA71524.a (2*(m+1)+1)| = (B (m+1) 3).det^2 at ho
    constructor
    · intro hz
      exact root (2*(m+1)) (by omega) (abs_eq_zero.mp (by simpa [hz] using he))
    · intro hz
      exact root (2*(m+1)+1) (by omega) (abs_eq_zero.mp (by simpa [hz] using ho))
  constructor
  · intro m hm
    obtain ⟨v, common, edge⟩ := adjugate_witness (B (m+1) 3) (Fin.last m) (K m)
      (not_dvd_of_small (regular m hm).2 (bounded m 3))
    refine ⟨v, fun i => ?_, edge⟩
    change (2 : ℤ)^(K m+K m) ∣ (B (m+1) 3 *ᵥ v) i.castSucc
    rw [common i.castSucc (Fin.castSucc_ne_last i)]
    exact dvd_zero _
  · intro m hm
    obtain ⟨v, common, edge⟩ := adjugate_witness (B (m+1) 1) 0 (K m)
      (not_dvd_of_small (regular m hm).1 (bounded m 1))
    refine ⟨v, fun i => ?_, edge⟩
    have h := common i.succ (Fin.succ_ne_zero i)
    have norm : 2*(i.val+1)+1 = 2*i.val+3 := by omega
    have z : (∑ j : Fin (m+1), e (2*i.val+3) (2*j.val+2) * v j) = 0 := by
      simpa only [mulVec, dotProduct, B, Fin.val_succ, norm] using h
    change (2 : ℤ)^(K m+K m) ∣ ∑ j : Fin (m+1), e (2*i.val+3) (2*j.val+2) * v j
    rw [z]
    exact dvd_zero _

end OMA.R_OeisA71524_conjecture1_R2
