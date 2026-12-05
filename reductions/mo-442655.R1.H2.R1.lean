import OMAReductions.R_mo_442655_R1

/-!
# Reduction of `mo-442655.R1.H2` by Parity for `n ≥ 2`

Discharges the `n = 1` base case directly in `main` (where any unitary `U` and antiunitary
`x ↦ V *ᵥ star x` on `ℂ¹` satisfy `‖U x - V *ᵥ star x‖ = 2 * ‖x‖` for a suitable nonzero vector
`x`), and splits the remaining `n ≥ 2` cases of `OMA.R_mo_442655_R1.H2` into:
- `H1`: the `Real.sqrt 2` lower bound for even `n ≥ 2`;
- `H2`: the `2` lower bound for odd `n ≥ 3`.
-/

namespace OMA.R_mo_442655_R1_H2_R1

open Matrix OMA.S_mo_442655

private lemma euclid_const_fin1 (c : ℂ) : euclid (fun _ : Fin 1 => c) = ‖c‖ := by
  simp [euclid, EuclideanSpace.norm_eq]

private lemma unitary_fin1_mul_star (U : Matrix.unitaryGroup (Fin 1) ℂ) :
    (U : Mat 1) 0 0 * star ((U : Mat 1) 0 0) = 1 := by
  have hm : (U : Mat 1) * star (U : Mat 1) = 1 := (Unitary.mem_iff.mp U.2).2
  have h : ((U : Mat 1) * star (U : Mat 1)) 0 0 = (1 : Mat 1) 0 0 := congrFun (congrFun hm 0) 0
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using h

private lemma unitary_fin1_norm (U : Matrix.unitaryGroup (Fin 1) ℂ) :
    ‖(U : Mat 1) 0 0‖ = 1 := by
  have h : (‖(U : Mat 1) 0 0‖ ^ 2 : ℂ) = 1 := by
    rw [← Complex.mul_conj']
    exact unitary_fin1_mul_star U
  have hsq : ‖(U : Mat 1) 0 0‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg ((U : Mat 1) 0 0)]

private lemma one_case : ∀ m ∈ radii 1, 2 ≤ m := by
  rintro m ⟨_, U, V, hUV⟩
  let u : ℂ := (U : Mat 1) 0 0
  let v : ℂ := (V : Mat 1) 0 0
  have hu : u * star u = 1 := unitary_fin1_mul_star U
  have hv : v * star v = 1 := unitary_fin1_mul_star V
  have hun : ‖u‖ = 1 := unitary_fin1_norm U
  let a : ℂ := -(v * star u)
  have ha : a * star a = 1 := by
    dsimp [a]
    calc
      (-(v * star u)) * star (-(v * star u))
        = (v * star v) * (u * star u) := by simp [mul_comm, mul_left_comm]
      _ = 1 := by rw [hv, hu, mul_one]
  let z : ℂ := if a = -1 then Complex.I else 1 + a
  have hz0 : z ≠ 0 := by
    by_cases h : a = -1
    · simp [z, h]
    · simp only [z, h, ↓reduceIte]
      intro h0
      apply h
      exact eq_neg_of_add_eq_zero_right h0
  have haz : a * star z = z := by
    by_cases h : a = -1
    · simp [z, h]
    · simp only [z, h, ↓reduceIte, star_add, star_one]
      calc
        a * (1 + star a) = a + a * star a := by ring
        _ = a + 1 := by rw [ha]
        _ = 1 + a := by ring
  have huvz : v * star z = -(u * z) := by
    have h1 : u * z = -(v * star z) := by
      calc
        u * z = u * (a * star z) := by rw [haz]
        _ = -(v * (u * star u) * star z) := by dsimp [a]; ring
        _ = -(v * star z) := by rw [hu, mul_one]
    rw [h1, neg_neg]
  let x : Fin 1 → ℂ := fun _ => z
  have hdiff : (U : Mat 1) *ᵥ x - (V : Mat 1) *ᵥ star x = fun _ => 2 * (u * z) := by
    ext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.star_apply, x]
    change u * z - v * star z = 2 * (u * z)
    rw [huvz]
    ring
  have hx := hUV x
  rw [hdiff, euclid_const_fin1, euclid_const_fin1] at hx
  have hnorm : ‖2 * (u * z)‖ = 2 * ‖z‖ := by
    rw [norm_mul, norm_mul, hun, one_mul]
    norm_num
  rw [hnorm] at hx
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  exact le_of_mul_le_mul_right hx hzpos

/-- Lower bound `√2` for all even dimensions `n ≥ 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → ∀ m ∈ radii n, Real.sqrt 2 ≤ m

/-- Lower bound `2` for all odd dimensions `n ≥ 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → ∀ m ∈ radii n, 2 ≤ m

theorem main : H1 → H2 → OMA.R_mo_442655_R1.H2 := by
  intro h1 h2 n hn m hm
  by_cases hn1 : n = 1
  · subst hn1
    simpa using one_case m hm
  · by_cases he : Even n
    · simp only [he, ↓reduceIte]
      exact h1 n (by omega) he m hm
    · have hodd : Odd n := Nat.not_even_iff_odd.mp he
      have hn2 : n ≠ 2 := by
        rintro rfl
        simp at he
      simp only [he, ↓reduceIte]
      exact h2 n (by omega) hodd m hm

end OMA.R_mo_442655_R1_H2_R1
