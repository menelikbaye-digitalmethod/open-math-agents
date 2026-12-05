import OMAStatements.S_mo_361349

namespace OMA.P_mo_361349
open OMA.S_mo_361349 MonoidAlgebra

/-- Lookup table: conjugacy-class index of the matrix `!![a,b;c,d]` at position `27a+9b+3c+d`. -/
def tbl : List (Fin 7) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 2, 3, 0, 0, 0, 6, 4, 5, 0,
  0, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 0, 0, 6, 2, 0, 0, 0, 5, 0, 4, 0, 0, 0, 0, 6, 0, 0, 1, 0,
  0, 4, 0, 0, 2, 0, 0, 2, 0, 6, 0, 3, 0, 0, 0, 0, 4, 5, 0, 0, 0, 6, 0]

/-- The conjugacy class of an element of `SL₂(𝔽₃)` (seven classes). -/
def cls (g : G) : Fin 7 :=
  tbl.getD (27 * (g.1 0 0).val + 9 * (g.1 0 1).val + 3 * (g.1 1 0).val + (g.1 1 1).val) 0

/-- Class representatives. -/
def rep : Fin 7 → G := ![⟨!![1,0;0,1], by decide⟩, ⟨!![2,0;0,2], by decide⟩,
  ⟨!![0,1;2,1], by decide⟩, ⟨!![0,1;2,2], by decide⟩, ⟨!![0,2;1,1], by decide⟩,
  ⟨!![0,2;1,2], by decide⟩, ⟨!![0,1;2,0], by decide⟩]



/-- Structure constants: `M k i j` counts `y` with `cls y = i` and `cls (y⁻¹ * rep k) = j`. -/
def M : Fin 7 → Fin 7 → Fin 7 → ℕ := ![![![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 4, 0, 0], ![0, 0, 0, 0, 0, 4, 0], ![0, 0, 4, 0, 0, 0, 0], ![0, 0, 0, 4, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 6]],
  ![![0, 1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 4, 0, 0, 0], ![0, 0, 4, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 4, 0], ![0, 0, 0, 0, 4, 0, 0], ![0, 0, 0, 0, 0, 0, 6]],
  ![![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0, 3], ![0, 0, 0, 3, 1, 0, 0], ![0, 0, 0, 1, 3, 0, 0], ![0, 1, 0, 0, 0, 0, 3], ![0, 0, 3, 0, 0, 3, 0]],
  ![![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 3, 0], ![1, 0, 0, 0, 0, 0, 3], ![0, 1, 0, 0, 0, 0, 3], ![0, 0, 3, 0, 0, 1, 0], ![0, 0, 0, 3, 3, 0, 0]],
  ![![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 3, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0, 3], ![1, 0, 0, 0, 0, 0, 3], ![0, 0, 1, 0, 0, 3, 0], ![0, 0, 0, 3, 3, 0, 0]],
  ![![0, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 3], ![0, 0, 0, 1, 3, 0, 0], ![0, 0, 0, 3, 1, 0, 0], ![1, 0, 0, 0, 0, 0, 3], ![0, 0, 3, 0, 0, 3, 0]],
  ![![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 2, 2, 0, 0], ![0, 0, 2, 0, 0, 2, 0], ![0, 0, 2, 0, 0, 2, 0], ![0, 0, 0, 2, 2, 0, 0], ![1, 1, 0, 0, 0, 0, 4]]]

set_option maxRecDepth 100000 in
theorem F1 : ∀ g : G, ∃ h : G, h * rep (cls g) * h⁻¹ = g := by decide

set_option maxRecDepth 100000 in
theorem F2 : ∀ g : G, cls g = 0 ↔ g = 1 := by decide

set_option maxRecDepth 100000 in
theorem F3 : ∀ k : Fin 7, cls (rep k) = k := by decide

set_option maxRecDepth 100000 in
theorem hM : ∀ k i j : Fin 7,
    ((Finset.univ : Finset G).filter (fun y => cls y = i ∧ cls (y⁻¹ * rep k) = j)).card = M k i j := by
  decide

theorem sum_cls {K : Type*} [CommRing K] (F : Fin 7 → Fin 7 → K) (g : G) :
    ∑ y : G, F (cls y) (cls (y⁻¹ * g)) =
      ∑ i, ∑ j, (((Finset.univ : Finset G).filter
        (fun y => cls y = i ∧ cls (y⁻¹ * g) = j)).card : K) * F i j := by
  rw [← Finset.sum_fiberwise Finset.univ (fun y : G => (cls y, cls (y⁻¹ * g)))
    (fun y => F (cls y) (cls (y⁻¹ * g)))]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr
  · ext y; simp [Prod.ext_iff]
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [hy.1, hy.2]

end OMA.P_mo_361349

open OMA.P_mo_361349 OMA.S_mo_361349 MonoidAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_361349.main := by
  intro K _ _ e he hee
  have h2 : (2 : K) = 0 := by
    have := CharP.cast_eq_zero K 2
    exact_mod_cast this
  have hconj : ∀ g h : G, e.coeff (h * g * h⁻¹) = e.coeff g := by
    intro g h
    have := congrArg (fun x => x.coeff (h * g)) (he h)
    simp only [coeff_single_mul_apply, coeff_mul_single_apply, one_mul, mul_one] at this
    rw [← this, ← mul_assoc, inv_mul_cancel, one_mul]
  obtain ⟨f, hf⟩ : ∃ f : Fin 7 → K, f = fun i => e.coeff (rep i) := ⟨_, rfl⟩
  have hcls : ∀ g, e.coeff g = f (cls g) := by
    intro g
    obtain ⟨h, hh⟩ := F1 g
    rw [hf]
    conv_lhs => rw [← hh]
    exact hconj _ _
  have E : ∀ k : Fin 7, f k = ∑ i, ∑ j, (M k i j : K) * (f i * f j) := by
    intro k
    have h1 := congrArg (fun x => x.coeff (rep k)) hee
    simp only [coeff_mul_apply_left] at h1
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at h1
    simp only [hcls, F3] at h1
    have hs := sum_cls (fun i j => f i * f j) (rep k)
    simp only [hM] at hs
    rw [← h1, hs]
  have E0 := E 0
  have E1 := E 1
  have E2 := E 2
  have E3 := E 3
  have E4 := E 4
  have E5 := E 5
  have E6 := E 6
  simp only [Fin.sum_univ_seven, M, Matrix.cons_val, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_mul, one_mul, add_zero, zero_add] at E0 E1 E2 E3 E4 E5 E6
  have R1 : f 1 = 0 := by
    linear_combination E1 + (f 0 * f 1 + 4 * f 2 * f 3 + 4 * f 4 * f 5 + 3 * f 6 ^ 2) * h2
  have R6 : f 6 = 0 := by
    linear_combination E6 + (f 0 * f 6 + f 1 * f 6 + 2 * f 2 * f 3 + 2 * f 2 * f 4 + 2 * f 3 * f 5 +
      2 * f 4 * f 5 + 2 * f 6 ^ 2) * h2
  have R0 : f 0 = f 0 ^ 2 + f 1 ^ 2 := by
    linear_combination E0 + (4 * f 2 * f 4 + 4 * f 3 * f 5 + 3 * f 6 ^ 2) * h2
  have R2 : f 2 = f 3 ^ 2 + f 4 ^ 2 := by
    linear_combination E2 + (f 0 * f 2 + f 1 * f 5 + 3 * f 2 * f 6 + f 3 ^ 2 + f 3 * f 4 + f 4 ^ 2 +
      3 * f 5 * f 6) * h2
  have R5 : f 5 = f 3 ^ 2 + f 4 ^ 2 := by
    linear_combination E5 + (f 0 * f 5 + f 1 * f 2 + 3 * f 2 * f 6 + 3 * f 3 * f 4 + 3 * f 5 * f 6) * h2
  have R3 : f 3 = f 2 ^ 2 + f 5 ^ 2 := by
    linear_combination E3 + (f 0 * f 3 + f 1 * f 4 + 3 * f 2 * f 5 + 3 * f 3 * f 6 + 3 * f 4 * f 6) * h2
  have R4 : f 4 = f 2 ^ 2 + f 5 ^ 2 := by
    linear_combination E4 + (f 0 * f 4 + f 1 * f 3 + f 2 ^ 2 + f 2 * f 5 + 3 * f 3 * f 6 + 3 * f 4 * f 6 +
      f 5 ^ 2) * h2
  have hd : f 2 = f 5 := by linear_combination R2 - R5
  have z3 : f 3 = 0 := by linear_combination R3 + f 2 ^ 2 * h2 - (f 2 + f 5) * hd
  have z4 : f 4 = 0 := by linear_combination R4 + f 2 ^ 2 * h2 - (f 2 + f 5) * hd
  have z2 : f 2 = 0 := by rw [R2, z3, z4]; ring
  have z5 : f 5 = 0 := by rw [R5, z3, z4]; ring
  have hz : ∀ i : Fin 7, i ≠ 0 → f i = 0 := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact R1
    · exact z2
    · exact z3
    · exact z4
    · exact z5
    · exact R6
  have h0 : f 0 * (f 0 - 1) = 0 := by linear_combination -R0 - f 1 * R1
  have key : ∀ g, e.coeff g = if g = 1 then f 0 else 0 := by
    intro g
    rw [hcls]
    split_ifs with hg
    · rw [(F2 g).2 hg]
    · exact hz _ (fun h => hg ((F2 g).1 h))
  rcases mul_eq_zero.1 h0 with h | h
  · left
    ext g
    rw [key]
    simp [h]
  · right
    have h1 : f 0 = 1 := by linear_combination h
    ext g
    rw [key]
    by_cases hg : g = 1
    · subst hg; simp [h1, MonoidAlgebra.one_def]
    · simp [hg, MonoidAlgebra.one_def]
