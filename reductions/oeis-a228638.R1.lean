import OMAStatements.S_oeis_a228638
import Mathlib

namespace OMA.R_oeis_a228638_R1

open Matrix

/-- The symmetric system uses one coordinate and one equation per reflection orbit. -/
def H1 : Prop := ∀ n : ℕ, 3 < n →
    ∀ u : {j : Fin n // j ≤ j.rev} → ℤ,
    let w (j : Fin n) := if h : j ≤ j.rev then u ⟨j,h⟩
      else u ⟨j.rev, by simpa using (le_of_not_ge h)⟩
    (∀ i : {j : Fin n // j ≤ j.rev},
      (∑ j : Fin n, if (Int.natAbs ((i.1.val : ℤ)-j.val)).Prime then w j else 0) = 0) →
    u = 0

/-- The alternating system omits the middle row and coordinate when n is odd. -/
def H2 : Prop := ∀ n : ℕ, 3 < n →
    ∀ u : {j : Fin n // j < j.rev} → ℤ,
    let w (j : Fin n) := if h : j < j.rev then u ⟨j,h⟩
      else if h' : j.rev < j then -u ⟨j.rev, by simpa using h'⟩ else 0
    (∀ i : {j : Fin n // j < j.rev},
      (∑ j : Fin n, if (Int.natAbs ((i.1.val : ℤ)-j.val)).Prime then w j else 0) = 0) →
    u = 0

lemma reflect_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (centro : ∀ i j, M i.rev j.rev = M i j) (v : Fin n → ℤ) (i : Fin n) :
    (M *ᵥ (fun j => v j.rev)) i = (M *ᵥ v) i.rev := by
  change (∑ j, M i j * v j.rev) = ∑ j, M i.rev j * v j
  calc
    _ = ∑ j, M i.rev j.rev * v j.rev := Finset.sum_congr rfl fun j _ => by rw [centro]
    _ = _ := Equiv.sum_comp Fin.revPerm (fun j => M i.rev j * v j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228638.main := by
  intro hs ha n hn singular
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of (fun i j : Fin n =>
    if (Int.natAbs ((i.val : ℤ)-j.val)).Prime then 1 else 0)
  obtain ⟨v, hv, null⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (show M.det = 0 from singular)
  let r : Fin n → ℤ := fun j => v j.rev
  have centro (i j : Fin n) : M i.rev j.rev = M i j := by
    have dist : (i.rev.val : ℤ)-j.rev.val = -((i.val : ℤ)-j.val) := by
      rw [Fin.val_rev, Fin.val_rev]
      omega
    simp only [M, Matrix.of_apply, dist, Int.natAbs_neg]
  have reflected : M *ᵥ r = 0 := by
    funext i
    exact (reflect_mul centro v i).trans (congrFun null i.rev)
  have row (w : Fin n → ℤ) (h : M *ᵥ w = 0) (i : Fin n) :
      (∑ j : Fin n, if (Int.natAbs ((i.val : ℤ)-j.val)).Prime then w j else 0) = 0 := by
    simpa [M, Matrix.mulVec, dotProduct, ite_mul] using congrFun h i
  have sym := row (v+r) (by rw [Matrix.mulVec_add, null, reflected, add_zero])
  have anti := row (v-r) (by rw [Matrix.mulVec_sub, null, reflected, sub_zero])
  let u : {j : Fin n // j ≤ j.rev} → ℤ := fun j => v j.1 + v j.1.rev
  have us : u=0 := by
    apply hs n hn u
    intro i
    convert sym i.1 using 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases le : j ≤ j.rev <;> simp [le, u, r, add_comm]
  let t : {j : Fin n // j < j.rev} → ℤ := fun j => v j.1 - v j.1.rev
  have ts : t=0 := by
    apply ha n hn t
    intro i
    convert anti i.1 using 1
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy j j.rev with lt|eq|gt
    · simp [lt, t, r]
    · have he : j.rev=j := eq.symm
      simp [he, r]
    · simp [gt, gt.not_gt, t, r]
  apply hv
  funext j
  rcases lt_trichotomy j j.rev with h|h|h
  · have a := congrFun us ⟨j,h.le⟩
    have b := congrFun ts ⟨j,h⟩
    change v j + v j.rev = 0 at a
    change v j - v j.rev = 0 at b
    change v j = 0
    omega
  · have a := congrFun us ⟨j,h.le⟩
    change v j + v j.rev = 0 at a
    rw [← h] at a
    change v j = 0
    omega
  · have a := congrFun us ⟨j.rev, by simpa using h.le⟩
    have b := congrFun ts ⟨j.rev, by simpa using h⟩
    change v j.rev + v j.rev.rev = 0 at a
    change v j.rev - v j.rev.rev = 0 at b
    simp only [Fin.rev_rev] at a b
    change v j = 0
    omega

end OMA.R_oeis_a228638_R1
