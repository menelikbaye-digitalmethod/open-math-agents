import OMAStatements.S_mo_361643
import Mathlib

-- Counterexample in the plane (the answer on MathOverflow): rotate the 5 × 5 square by the
-- angle of the 3-4-5 triangle, R (x, y) = ((4x - 3y)/5, (3x + 4y)/5). The rotated square is
-- the lattice polytope with vertices (0,0), (4,3), (-3,4), (1,7). Cutting the square into the
-- lattice rectangles [0,1] × [0,5] and [1,5] × [0,5] and rotating gives a tiling by two
-- quasi-lattice polytopes, but the rotated thin rectangle has the vertex R (1,0) = (4/5, 3/5),
-- and no lattice point of it reaches the level 1 of x - y (in rotated coordinates), so it is
-- not the convex hull of lattice points.

namespace OMA.P361643

open OMA.S_mo_361643

noncomputable def R (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![(4 * v 0 - 3 * v 1) / 5, (3 * v 0 + 4 * v 1) / 5]

noncomputable def Ri (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![(4 * v 0 + 3 * v 1) / 5, (-3 * v 0 + 4 * v 1) / 5]

theorem R_Ri (v : Fin 2 → ℝ) : R (Ri v) = v := by
  funext i
  fin_cases i <;> simp [R, Ri] <;> ring

theorem Ri_R (v : Fin 2 → ℝ) : Ri (R v) = v := by
  funext i
  fin_cases i <;> simp [R, Ri] <;> ring

theorem R_lin : IsLinearMap ℝ R := by
  constructor
  · intro x y
    funext i
    fin_cases i <;> simp [R] <;> ring
  · intro c x
    funext i
    fin_cases i <;> simp [R] <;> ring

theorem R_rigid : IsRigidMotion R := by
  intro x y
  simp [R, Fin.sum_univ_two]
  ring

theorem image_R (S : Set (Fin 2 → ℝ)) : R '' S = {v | Ri v ∈ S} := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa [Ri_R] using hu
  · intro h
    exact ⟨Ri v, h, R_Ri v⟩

theorem Ri0_cont : Continuous fun v : Fin 2 → ℝ => Ri v 0 := by
  show Continuous fun v : Fin 2 → ℝ => (4 * v 0 + 3 * v 1) / 5
  fun_prop

theorem Ri1_cont : Continuous fun v : Fin 2 → ℝ => Ri v 1 := by
  show Continuous fun v : Fin 2 → ℝ => (-3 * v 0 + 4 * v 1) / 5
  fun_prop

def box (a b c d : ℝ) : Set (Fin 2 → ℝ) := {x | a ≤ x 0 ∧ x 0 ≤ b ∧ c ≤ x 1 ∧ x 1 ≤ d}

def corners (a b c d : ℝ) : Set (Fin 2 → ℝ) := {![a, c], ![b, c], ![a, d], ![b, d]}

theorem box_convex (a b c d : ℝ) : Convex ℝ (box a b c d) := by
  intro x hx y hy s t hs ht hst
  simp only [box, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  obtain ⟨h1, h2, h3, h4⟩ := hx
  obtain ⟨h5, h6, h7, h8⟩ := hy
  have e : ∀ r : ℝ, r = s * r + t * r := fun r => by rw [← add_mul, hst, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h5 ht, e a]
  · linarith [mul_le_mul_of_nonneg_left h2 hs, mul_le_mul_of_nonneg_left h6 ht, e b]
  · linarith [mul_le_mul_of_nonneg_left h3 hs, mul_le_mul_of_nonneg_left h7 ht, e c]
  · linarith [mul_le_mul_of_nonneg_left h4 hs, mul_le_mul_of_nonneg_left h8 ht, e d]

theorem hull_box (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    convexHull ℝ (corners a b c d) = box a b c d := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (box_convex a b c d)
    intro x hx
    simp only [corners, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [box] <;> constructor <;> linarith
  · intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    have hK := convex_convexHull ℝ (corners a b c d)
    have mem : ∀ y ∈ corners a b c d, y ∈ convexHull ℝ (corners a b c d) :=
      fun y hy => subset_convexHull ℝ _ hy
    set θ := (x 1 - c) / (d - c) with hθ
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by linarith)]; linarith
    have hp : ![a, x 1] ∈ convexHull ℝ (corners a b c d) := by
      have := hK (mem ![a, c] (by simp [corners])) (mem ![a, d] (by simp [corners]))
        (sub_nonneg.2 hθ1) hθ0 (by ring)
      convert this using 1
      funext i
      fin_cases i
      · simp
        ring
      · simp
        have := div_mul_cancel₀ (x 1 - c) (sub_pos.2 hcd).ne'
        rw [← hθ] at this
        linarith
    have hq : ![b, x 1] ∈ convexHull ℝ (corners a b c d) := by
      have := hK (mem ![b, c] (by simp [corners])) (mem ![b, d] (by simp [corners]))
        (sub_nonneg.2 hθ1) hθ0 (by ring)
      convert this using 1
      funext i
      fin_cases i
      · simp
        ring
      · simp
        have := div_mul_cancel₀ (x 1 - c) (sub_pos.2 hcd).ne'
        rw [← hθ] at this
        linarith
    set μ := (x 0 - a) / (b - a) with hμ
    have hμ0 : 0 ≤ μ := div_nonneg (by linarith) (by linarith)
    have hμ1 : μ ≤ 1 := by rw [hμ, div_le_one (by linarith)]; linarith
    have := hK hp hq (sub_nonneg.2 hμ1) hμ0 (by ring)
    convert this using 1
    funext i
    fin_cases i
    · simp
      have := div_mul_cancel₀ (x 0 - a) (sub_pos.2 hab).ne'
      rw [← hμ] at this
      linarith
    · simp
      ring

theorem toReal_vec (a c : ℤ) : toReal ![a, c] = ![(a : ℝ), (c : ℝ)] := by
  funext i
  fin_cases i <;> simp [toReal]

def rect (a b c d : ℤ) : Finset (Fin 2 → ℤ) := {![a, c], ![b, c], ![a, d], ![b, d]}

theorem rect_image (a b c d : ℤ) :
    toReal '' (rect a b c d : Set (Fin 2 → ℤ)) = corners a b c d := by
  simp only [rect, corners, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, toReal_vec]

def T : Bool → Set (Fin 2 → ℝ)
  | true => R '' convexHull ℝ (toReal '' (rect 0 1 0 5 : Set (Fin 2 → ℤ)))
  | false => R '' convexHull ℝ (toReal '' (rect 1 5 0 5 : Set (Fin 2 → ℤ)))

theorem T_true : T true = {v | Ri v ∈ box 0 1 0 5} := by
  rw [T, rect_image, image_R]
  have := hull_box ((0 : ℤ) : ℝ) ((1 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((5 : ℤ) : ℝ) (by norm_num)
    (by norm_num)
  rw [this]
  norm_num

theorem T_false : T false = {v | Ri v ∈ box 1 5 0 5} := by
  rw [T, rect_image, image_R]
  have := hull_box ((1 : ℤ) : ℝ) ((5 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((5 : ℤ) : ℝ) (by norm_num)
    (by norm_num)
  rw [this]
  norm_num

def bigsq : Finset (Fin 2 → ℤ) := {![0, 0], ![4, 3], ![-3, 4], ![1, 7]}

theorem P_eq : convexHull ℝ (toReal '' (bigsq : Set (Fin 2 → ℤ))) = {v | Ri v ∈ box 0 5 0 5} := by
  rw [← hull_box 0 5 0 5 (by norm_num) (by norm_num), ← image_R, R_lin.image_convexHull]
  congr 1
  simp only [bigsq, corners, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, toReal_vec]
  have e : ∀ (p q : ℝ) (u v : ℝ), p = u → q = v → ![p, q] = ![u, v] := by
    intro p q u v h1 h2
    rw [h1, h2]
  have r1 : R ![0, 0] = ![((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)] := by
    funext i; fin_cases i <;> simp [R]
  have r2 : R ![5, 0] = ![((4 : ℤ) : ℝ), ((3 : ℤ) : ℝ)] := by
    funext i; fin_cases i <;> simp [R] <;> norm_num
  have r3 : R ![0, 5] = ![((-3 : ℤ) : ℝ), ((4 : ℤ) : ℝ)] := by
    funext i; fin_cases i <;> simp [R] <;> norm_num
  have r4 : R ![5, 5] = ![((1 : ℤ) : ℝ), ((7 : ℤ) : ℝ)] := by
    funext i; fin_cases i <;> simp [R] <;> norm_num
  rw [r1, r2, r3, r4]

theorem interior_ne (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    (interior {v | Ri v ∈ box a b c d}).Nonempty := by
  let O : Set (Fin 2 → ℝ) := {v | a < Ri v 0} ∩ {v | Ri v 0 < b} ∩ {v | c < Ri v 1} ∩
    {v | Ri v 1 < d}
  have hO : IsOpen O :=
    (((isOpen_lt continuous_const Ri0_cont).inter (isOpen_lt Ri0_cont continuous_const)).inter
      (isOpen_lt continuous_const Ri1_cont)).inter (isOpen_lt Ri1_cont continuous_const)
  have hsub : O ⊆ {v | Ri v ∈ box a b c d} := by
    rintro v ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3, le_of_lt h4⟩
  refine ⟨R ![(a + b) / 2, (c + d) / 2], interior_maximal hsub hO ?_⟩
  simp only [O, Set.mem_inter_iff, Set.mem_ofPred_eq, Ri_R]
  simp
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> linarith

theorem disj : Disjoint (interior (T true)) (interior (T false)) := by
  rw [Set.disjoint_left]
  intro v h1 h2
  let U := interior (T true) ∩ interior (T false)
  have hU : IsOpen U := isOpen_interior.inter isOpen_interior
  have key : ∀ u ∈ U, Ri u 0 = 1 := by
    rintro u ⟨hu1, hu2⟩
    have a1 := interior_subset hu1
    have a2 := interior_subset hu2
    rw [T_true] at a1
    rw [T_false] at a2
    exact le_antisymm a1.2.1 a2.1
  let w : Fin 2 → ℝ := ![4 / 5, 3 / 5]
  have hφ : Continuous fun t : ℝ => v + t • w := by fun_prop
  have hmem : (fun t : ℝ => v + t • w) ⁻¹' U ∈ nhds (0 : ℝ) := by
    apply hφ.continuousAt.preimage_mem_nhds
    simpa using hU.mem_nhds ⟨h1, h2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have e1 := key _ (hball ht)
  have e0 := key v ⟨h1, h2⟩
  have : Ri (v + (ε / 2) • w) 0 = Ri v 0 + ε / 2 := by
    simp [Ri, w]
    ring
  rw [this, e0] at e1
  linarith

theorem not_lattice : ¬ IsLatticePolytope (T true) := by
  rintro ⟨s, hs⟩
  have hc : R ![1, 0] ∈ T true := by
    rw [T_true]
    simp only [Set.mem_ofPred_eq, Ri_R, box]
    norm_num
  let h : (Fin 2 → ℝ) → ℝ := fun v => Ri v 0 - Ri v 1
  have hlin : IsLinearMap ℝ h := by
    constructor
    · intro x y
      simp only [h, Ri]
      simp
      ring
    · intro c x
      simp only [h, Ri]
      simp
      ring
  have hpts : toReal '' (s : Set (Fin 2 → ℤ)) ⊆ {v | h v < 1} := by
    rintro p ⟨z, hz, rfl⟩
    have hp : toReal z ∈ T true := by
      rw [hs]
      exact subset_convexHull ℝ _ ⟨z, hz, rfl⟩
    rw [T_true] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    simp only [Set.mem_ofPred_eq, h]
    simp only [Ri, toReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at *
    by_contra hcon
    push Not at hcon
    have i1 : (4 * z 0 + 3 * z 1 : ℤ) ≤ 5 := by
      have : (4 * (z 0 : ℝ) + 3 * (z 1 : ℝ)) ≤ 5 := by linarith
      exact_mod_cast this
    have i2 : (3 * z 0 : ℤ) ≤ 4 * z 1 := by
      have : 3 * (z 0 : ℝ) ≤ 4 * (z 1 : ℝ) := by linarith
      exact_mod_cast this
    have i3 : (5 : ℤ) ≤ 7 * z 0 - z 1 := by
      have : (5 : ℝ) ≤ 7 * (z 0 : ℝ) - (z 1 : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hsub := convexHull_min hpts (convex_halfSpace_lt hlin 1)
  rw [hs] at hc
  have := hsub hc
  simp only [Set.mem_ofPred_eq, h, Ri_R] at this
  norm_num at this

end OMA.P361643

open OMA.P361643 OMA.S_mo_361643 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361643.main) := by
  intro hmain
  have hq : ∀ i, IsQuasiLatticePolytope (T i) := by
    intro i
    cases i
    · exact ⟨_, R, ⟨rect 1 5 0 5, rfl⟩, R_rigid, rfl⟩
    · exact ⟨_, R, ⟨rect 0 1 0 5, rfl⟩, R_rigid, rfl⟩
  have hint : ∀ i, (interior (T i)).Nonempty := by
    intro i
    cases i
    · rw [T_false]; exact interior_ne 1 5 0 5 (by norm_num) (by norm_num)
    · rw [T_true]; exact interior_ne 0 1 0 5 (by norm_num) (by norm_num)
  have hunion : (⋃ i, T i) = convexHull ℝ (toReal '' (bigsq : Set (Fin 2 → ℤ))) := by
    rw [P_eq]
    ext v
    simp only [Set.mem_iUnion, Bool.exists_bool, T_true, T_false, Set.mem_ofPred_eq, box]
    constructor
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3, h4⟩
      rcases le_total (Ri v 0) 1 with h | h
      · exact Or.inr ⟨h1, h, h3, h4⟩
      · exact Or.inl ⟨h, h2, h3, h4⟩
  have hdisj : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)) := by
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · exact disj.symm
    · exact disj
    · exact absurd rfl hij
  exact not_lattice (hmain 2 _ Bool T ⟨bigsq, rfl⟩ hq hint hunion hdisj true)
