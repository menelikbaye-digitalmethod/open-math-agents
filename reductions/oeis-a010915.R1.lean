import OMAStatements.S_oeis_a010915

namespace OMA.R_oeis_a010915_R1
open OMA.S_oeis_a010915

/-- Arbitrarily far along the sequence there are arbitrarily long even blocks. -/
def H1 : Prop := ∀ N d : ℕ, ∃ s ≥ N, ∀ j < d, Even (a (s+j))

/-- Odd terms continue to occur. -/
def H2 : Prop := ∀ N : ℕ, ∃ t ≥ N, Odd (a t)

lemma transition (runs : H1) (odds : H2) (N d : ℕ) :
    ∃ t, N+d ≤ t ∧ Odd (a t) ∧ ∀ k, t-d ≤ k → k < t → Even (a k) := by
  classical
  obtain ⟨s,hs,block⟩ := runs N d
  have ex := odds s
  let t := Nat.find ex
  obtain ⟨hst,ho⟩ := Nat.find_spec ex
  change s ≤ t at hst
  change Odd (a t) at ho
  have long : s+d ≤ t := by
    by_contra! short
    have h := block (t-s) (by omega)
    rw [show s+(t-s)=t by omega] at h
    exact (Nat.not_even_iff_odd.mpr ho) h
  refine ⟨t,by omega,ho,?_⟩
  intro k hk hkt
  by_contra h
  exact (Nat.find_min ex hkt) ⟨by omega,Nat.not_even_iff_odd.mp h⟩

/- Reverse the order of the sample rows. Modulo two the sampled shifts form an
upper triangular matrix with unit diagonal. Its integer determinant therefore
remains nonzero over the rationals, regardless of recurrence denominators. -/
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a010915.main := by
  classical
  rintro runs odds ⟨d,c,N,_,rec⟩
  obtain ⟨t,ht,odd,even⟩ := transition runs odds N d
  let A : Matrix (Fin (d+1)) (Fin (d+1)) ℤ := Matrix.of fun i j => (a (t-i.val+j.val) : ℤ)
  let B := (Int.castRingHom (ZMod 2)).mapMatrix A
  let Q := (Int.castRingHom ℚ).mapMatrix A
  have tri : B.IsUpperTriangular := by
    intro i j hij
    change ((a (t-i.val+j.val) : ℤ) : ZMod 2) = 0
    push_cast
    apply Even.natCast_zmod_two
    apply even <;> have h := i.isLt <;> change j.val < i.val at hij <;> omega
  have diag (i : Fin (d+1)) : B i i = 1 := by
    change ((a (t-i.val+i.val) : ℤ) : ZMod 2) = 1
    rw [Nat.sub_add_cancel (by have h := i.isLt; omega)]
    simpa using odd.natCast_zmod_two
  have detB : B.det = 1 := by rw [Matrix.det_of_isUpperTriangular tri]; simp [diag]
  have detA : A.det ≠ 0 := by
    intro h
    have e := (Int.castRingHom (ZMod 2)).map_det A
    rw [h,map_zero] at e
    exact zero_ne_one (e.trans detB)
  have detQ : Q.det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix A).det ≠ 0
    rw [← RingHom.map_det]
    change (A.det : ℚ) ≠ 0
    exact_mod_cast detA
  let coeff : Fin (d+1) → ℚ := Fin.lastCases (-1) c
  have dep : ∑ j, coeff j • Q.col j = 0 := by
    ext i
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,Fin.sum_univ_castSucc]
    have entry (u v : Fin (d+1)) : Q u v = (a (t-u.val+v.val) : ℚ) := by
      change ((a (t-u.val+v.val) : ℤ) : ℚ) = _
      norm_cast
    simpa [coeff,Matrix.col,entry,sub_eq_add_neg] using
      (sub_eq_zero.mpr (rec (t-i.val) (by have h := i.isLt; omega)).symm)
  have impossible := Fintype.linearIndependent_iff.mp
    (Matrix.linearIndependent_cols_of_det_ne_zero detQ) coeff dep (Fin.last d)
  norm_num [coeff] at impossible

end OMA.R_oeis_a010915_R1
