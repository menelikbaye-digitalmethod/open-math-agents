import OMAStatements.S_mo_500583

open OMA.S_mo_500583

namespace FelixClassSums

open Matrix Polynomial

open scoped Matrix

variable {K : Type*} [Field K]

private theorem mem_conjugates {A X P : M K} (hp : P.det ≠ 0) (heq : X * P = P * A) :
    X ∈ conjugates A := by
  have hu : IsUnit P := P.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hp)
  obtain ⟨g,rfl⟩ := hu
  refine ⟨g, ?_⟩
  rw [← heq, mul_assoc, Units.mul_inv, mul_one]

theorem invariants {A X : M K} (h : X ∈ conjugates A) :
    X.trace = A.trace ∧ X.det = A.det := by
  obtain ⟨P,rfl⟩ := h
  exact ⟨Matrix.trace_units_conj P A, Matrix.det_units_conj P A⟩

theorem charpolys (D : K) (hD : ¬ IsSquare D) :
    Irreducible (nonsplit D).charpoly ∧
      (splitMat K).charpoly = (X-1) * (X+1) := by
  have hn : (nonsplit D).charpoly = X^2-C D := by
    simp [Matrix.charpoly_fin_two, nonsplit, Matrix.trace, Fin.sum_univ_two,
      Matrix.det_fin_two, sub_eq_add_neg]
  rw [hn]
  constructor
  · apply (X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two).2
    intro b hb
    apply hD
    exact ⟨b, by rw [← pow_two]; exact hb.symm⟩
  · simp [Matrix.charpoly_fin_two, splitMat, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]
    ring

def candidate (D b : K) : M K :=
  !![D/2, b; (D - (D/2)^2)/b, -(D/2)]

theorem candidate_mem (D b : K) (h2 : (2:K) ≠ 0) (hb : b ≠ 0) :
    candidate D b ∈ fiber D (splitMat K) := by
  let t := D/2
  constructor
  · apply mem_conjugates (P := !![0,b;1,-t])
    · simpa [Matrix.det_fin_two] using hb
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [candidate,nonsplit,t,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring
  · apply mem_conjugates (P := !![-b,-b;t,t-2])
    · simp [Matrix.det_fin_two]
      intro h
      apply mul_ne_zero h2 hb
      linear_combination h
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [candidate,splitMat,t,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring

end FelixClassSums



namespace FelixClassSums

open Matrix Polynomial
open scoped Matrix
variable {K : Type*} [Field K]

theorem scalar_fiber_empty (D : K) (hD : ¬ IsSquare D) : fiber D (0 : M K) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro X ⟨hx,hy⟩
  have h := (invariants hx).2
  have h' := (invariants hy).2
  simp [nonsplit, splitMat, Matrix.det_fin_two] at h h'
  apply hD
  refine ⟨1, ?_⟩
  linear_combination h - h'

theorem fiber_shape (D : K) (hD : ¬IsSquare D) (h2 : (2:K) ≠ 0)
    {X : M K} (hx : X ∈ fiber D (splitMat K)) :
    X 0 1 ≠ 0 ∧ X = candidate D (X 0 1) := by
  obtain ⟨ht,hdet⟩ := invariants hx.1
  obtain ⟨-,hy⟩ := invariants hx.2
  simp [Matrix.trace, Fin.sum_univ_two, nonsplit] at ht
  simp [Matrix.det_fin_two, nonsplit] at hdet
  simp [Matrix.det_fin_two, splitMat] at hy
  have ht' : X 1 1 = -X 0 0 := by linear_combination ht
  rw [ht'] at hdet hy
  have ha : X 0 0 = D / 2 := by
    field_simp
    linear_combination hy - hdet
  have product : X 0 1 * X 1 0 = D - (D/2)^2 := by rw [ha] at hdet; linear_combination -hdet
  have hn : X 0 1 ≠ 0 := by
    intro hz
    apply hD
    refine ⟨X 0 0, ?_⟩
    rw [hz] at hdet
    linear_combination hdet
  refine ⟨hn, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [candidate, ha, ht']
  exact (eq_div_iff hn).mpr (by simpa [mul_comm] using product)

noncomputable def fiberEquiv (D : K) (hD : ¬IsSquare D) (h2 : (2:K) ≠ 0) :
    ↥(fiber D (splitMat K)) ≃ Kˣ where
  toFun X := Units.mk0 (X.val 0 1) (fiber_shape D hD h2 X.property).1
  invFun b := ⟨candidate D b.val, candidate_mem D b.val h2 b.ne_zero⟩
  left_inv X := Subtype.ext (fiber_shape D hD h2 X.property).2.symm
  right_inv b := Units.ext (by rfl)

theorem exact_counts (K : Type*) [Field K] [Fintype K] (D : K) (hD : ¬IsSquare D)
    (h2 : (2:K) ≠ 0) : (fiber D (0 : M K)).ncard = 0 ∧
    (fiber D (splitMat K)).ncard = Fintype.card K - 1 := by
  classical
  constructor
  · rw [scalar_fiber_empty D hD, Set.ncard_empty]
  · change Nat.card (fiber D (splitMat K)) = _
    rw [Nat.card_congr (fiberEquiv D hD h2), Nat.card_eq_fintype_card, Fintype.card_units]

end FelixClassSums


namespace FelixClassSums
open Matrix Polynomial
open scoped Matrix

theorem unbounded (B : ℕ) : ∃ (p : ℕ) (hp : p.Prime), p > B ∧
    letI : Fact p.Prime := ⟨hp⟩
    ∃ D : ZMod p, ¬IsSquare D ∧ (fiber D (0 : M (ZMod p))).ncard = 0 ∧
      (fiber D (splitMat (ZMod p))).ncard > B := by
  obtain ⟨p, hn, hp⟩ := Nat.exists_infinite_primes (B + 3)
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, by omega, ?_⟩
  obtain ⟨D,hD⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ¬ ((2:ℕ) : ZMod p) = 0
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  obtain ⟨hz,hy⟩ := exact_counts (ZMod p) D hD h2
  refine ⟨D, hD, hz, ?_⟩
  rw [hy, ZMod.card]
  omega

end FelixClassSums

theorem OMA.solution : type_of% @OMA.S_mo_500583.main := by
  refine ⟨?_, FelixClassSums.unbounded⟩
  intro K _ _ D hD h2
  obtain ⟨hx,hy⟩ := FelixClassSums.charpolys D hD
  refine ⟨hx, hy, ?_, ?_, ?_, FelixClassSums.exact_counts K D hD h2⟩
  · intro he
    apply h2
    linear_combination he
  · simp [nonsplit,splitMat,Matrix.trace,Fin.sum_univ_two]
  · simp [splitMat,Matrix.trace,Fin.sum_univ_two]
