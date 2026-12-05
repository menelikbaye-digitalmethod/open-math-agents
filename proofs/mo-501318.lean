import OMAStatements.S_mo_501318

namespace OMA.P_mo_501318

open OMA.S_mo_501318

/-! ## Generic coordinate identities -/

section gen

variable {J : Type} [Fintype J]

def OpF (D : J → J → ℝ) (u : J → ℝ) : J → ℝ := fun p => ∑ x, D x p * u x

def BilF (G : J → J → J → ℝ) (u v : J → ℝ) : J → ℝ :=
  fun p => ∑ x, ∑ y, G x y p * (u x * v y)

def ipF (W : J → ℝ) (u v : J → ℝ) : ℝ := ∑ p, W p * (u p * v p)

theorem sum3 (f : J → J → J → ℝ) :
    ∑ x, ∑ y, ∑ z, f x y z = ∑ z, ∑ y, ∑ x, f x y z :=
  Finset.sum_comm.trans ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm)

theorem derivF (G : J → J → J → ℝ) (D : J → J → ℝ)
    (h : ∀ x y p, ∑ q, G x y q * D q p = ∑ q, (D x q * G q y p + D y q * G x q p))
    (u v : J → ℝ) (p : J) :
    BilF G (OpF D u) v p + BilF G u (OpF D v) p = OpF D (BilF G u v) p := by
  have hA : BilF G (OpF D u) v p = ∑ x, ∑ y, ∑ q, D x q * G q y p * (u x * v y) := by
    simp only [BilF, OpF, Finset.sum_mul, Finset.mul_sum]
    rw [sum3]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun q _ => by ring
  have hB : BilF G u (OpF D v) p = ∑ x, ∑ y, ∑ q, D y q * G x q p * (u x * v y) := by
    simp only [BilF, OpF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun q _ => by ring
  have hC : OpF D (BilF G u v) p = ∑ x, ∑ y, ∑ q, G x y q * D q p * (u x * v y) := by
    simp only [BilF, OpF, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hA, hB, hC, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_mul, h x y p, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by ring

theorem skewF (W : J → ℝ) (D : J → J → ℝ)
    (h : ∀ x p, W p * D x p = -(W x * D p x)) (u v : J → ℝ) :
    ipF W (OpF D u) v = -ipF W u (OpF D v) := by
  simp only [ipF, OpF, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => by
    linear_combination (u x * v p) * h x p

theorem altF (G : J → J → J → ℝ) (h : ∀ x y p, G x y p = -G y x p) (u : J → ℝ) (p : J) :
    BilF G u u p = 0 := by
  have e : BilF G u u p = -BilF G u u p := by
    simp only [BilF, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [h y x p]; ring
  linarith

end gen

/-! ## The structure constants of `su(3)` -/

/-- Structure constants of the bracket in the basis `e_a = -i λ_a` (`a < 7`),
`e_7 = -i diag(1,1,-2)`: `[e_a, e_b] = ∑ k, cz a b k • e_k`. -/
def cz : Fin 8 → Fin 8 → Fin 8 → ℤ :=
  ![![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0], ![0, -2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, -2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 2, 0, 0, 0, 0, 0, 0], ![-2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -3, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 3, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -3, 0]],
    ![![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 3, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 3, 0, 0, 0], ![0, 0, 0, -3, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 3, 0], ![0, 0, 0, 0, 0, -3, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]]

/-- Structure constants of the symmetric invariant product (three times the traceless part of
`i (x y + y x)`) in the same basis. -/
def sz : Fin 8 → Fin 8 → Fin 8 → ℤ :=
  ![![![0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 3, 0, 0], ![0, 0, 0, 0, 0, 0, 3, 0], ![0, 0, 0, 3, 0, 0, 0, 0], ![0, 0, 0, 0, 3, 0, 0, 0], ![6, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -3, 0], ![0, 0, 0, 0, 0, 3, 0, 0], ![0, 0, 0, 0, 3, 0, 0, 0], ![0, 0, 0, -3, 0, 0, 0, 0], ![0, 6, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 3, 0, 0, 0, 0], ![0, 0, 0, 0, 3, 0, 0, 0], ![0, 0, 0, 0, 0, -3, 0, 0], ![0, 0, 0, 0, 0, 0, -3, 0], ![0, 0, 6, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 3, 0, 0], ![0, 0, 0, 0, 0, 0, -3, 0], ![0, 0, 0, 3, 0, 0, 0, 0], ![0, 0, 3, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0], ![0, -3, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -3, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 3, 0], ![0, 0, 0, 0, 0, 3, 0, 0], ![0, 0, 0, 0, 3, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 3, 0, 0, 0, 0, -1], ![0, 3, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -3, 0, 0, 0]],
    ![![0, 0, 0, 3, 0, 0, 0, 0], ![0, 0, 0, 0, 3, 0, 0, 0], ![0, 0, 0, 0, 0, -3, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0], ![0, 3, 0, 0, 0, 0, 0, 0], ![0, 0, -3, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -3, 0, 0]],
    ![![0, 0, 0, 0, 3, 0, 0, 0], ![0, 0, 0, -3, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -3, 0], ![0, -3, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -3, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, -3, 0]],
    ![![6, 0, 0, 0, 0, 0, 0, 0], ![0, 6, 0, 0, 0, 0, 0, 0], ![0, 0, 6, 0, 0, 0, 0, 0], ![0, 0, 0, -3, 0, 0, 0, 0], ![0, 0, 0, 0, -3, 0, 0, 0], ![0, 0, 0, 0, 0, -3, 0, 0], ![0, 0, 0, 0, 0, 0, -3, 0], ![0, 0, 0, 0, 0, 0, 0, -6]]]

/-- Squared lengths of the basis vectors for the invariant inner product. -/
def wz : Fin 8 → ℤ := ![1, 1, 1, 1, 1, 1, 1, 3]

set_option maxRecDepth 100000 in
theorem cz_jac : ∀ e a b k : Fin 8,
    ∑ m, cz a b m * cz e m k = ∑ m, (cz e a m * cz m b k + cz e b m * cz a m k) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem sz_der : ∀ e a b k : Fin 8,
    ∑ m, sz a b m * cz e m k = ∑ m, (cz e a m * sz m b k + cz e b m * sz a m k) := by
  decide +kernel

theorem cz_skw : ∀ e a k : Fin 8, wz k * cz e a k = -(wz a * cz e k a) := by
  decide +kernel

theorem cz_anti : ∀ a b k : Fin 8, cz a b k = -cz b a k := by
  decide +kernel

theorem sz_symm : ∀ a b k : Fin 8, sz a b k = sz b a k := by
  decide +kernel

theorem wz_pos : ∀ a : Fin 8, 0 < wz a := by
  decide +kernel

def c (a b k : Fin 8) : ℝ := (cz a b k : ℝ)
def s (a b k : Fin 8) : ℝ := (sz a b k : ℝ)
def w (a : Fin 8) : ℝ := (wz a : ℝ)

theorem jac (e a b k : Fin 8) :
    ∑ m, c a b m * c e m k = ∑ m, (c e a m * c m b k + c e b m * c a m k) := by
  have := cz_jac e a b k
  simp only [c]
  exact_mod_cast this

theorem der (e a b k : Fin 8) :
    ∑ m, s a b m * c e m k = ∑ m, (c e a m * s m b k + c e b m * s a m k) := by
  have := sz_der e a b k
  simp only [c, s]
  exact_mod_cast this

theorem skw (e a k : Fin 8) : w k * c e a k = -(w a * c e k a) := by
  have := cz_skw e a k
  simp only [c, w]
  exact_mod_cast this

theorem c_anti (a b k : Fin 8) : c a b k = -c b a k := by
  have := cz_anti a b k
  simp only [c]
  exact_mod_cast this

theorem s_symm (a b k : Fin 8) : s a b k = s b a k := by
  have := sz_symm a b k
  simp only [s]
  exact_mod_cast this

theorem w_pos (a : Fin 8) : 0 < w a := by
  have := wz_pos a
  simp only [w]
  exact_mod_cast this

/-- The commutant of the adjoint representation of `su(3)` is the scalars. -/
theorem lemA (N : Fin 8 → Fin 8 → ℝ)
    (h : ∀ e k j : Fin 8, ∑ a, c e a k * N a j = ∑ m, c e j m * N k m) :
    ∀ k j : Fin 8, N k j = if k = j then N 0 0 else 0 := by
  have f_0_2 : N 0 2 = 0 := by
    have e := h 0 0 1
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_0_1 : N 0 1 = 0 := by
    have e := h 0 0 2
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_0_6 : N 0 6 = 0 := by
    have e := h 0 0 3
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_0_5 : N 0 5 = 0 := by
    have e := h 0 0 4
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_0_4 : N 0 4 = 0 := by
    have e := h 0 0 5
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_0_3 : N 0 3 = 0 := by
    have e := h 0 0 6
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_2_0 : N 2 0 = 0 := by
    have e := h 0 1 0
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_2_7 : N 2 7 = 0 := by
    have e := h 0 1 7
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_1_0 : N 1 0 = 0 := by
    have e := h 0 2 0
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_1_7 : N 1 7 = 0 := by
    have e := h 0 2 7
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_6_0 : N 6 0 = 0 := by
    have e := h 0 3 0
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_6_7 : N 6 7 = 0 := by
    have e := h 0 3 7
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_5_0 : N 5 0 = 0 := by
    have e := h 0 4 0
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_5_7 : N 5 7 = 0 := by
    have e := h 0 4 7
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_4_0 : N 4 0 = 0 := by
    have e := h 0 5 0
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_4_7 : N 4 7 = 0 := by
    have e := h 0 5 7
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_3_0 : N 3 0 = 0 := by
    have e := h 0 6 0
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_3_7 : N 3 7 = 0 := by
    have e := h 0 6 7
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_7_2 : N 7 2 = 0 := by
    have e := h 0 7 1
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_7_1 : N 7 1 = 0 := by
    have e := h 0 7 2
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_7_6 : N 7 6 = 0 := by
    have e := h 0 7 3
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_7_5 : N 7 5 = 0 := by
    have e := h 0 7 4
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_7_4 : N 7 4 = 0 := by
    have e := h 0 7 5
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_7_3 : N 7 3 = 0 := by
    have e := h 0 7 6
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_2_1 : N 2 1 = 0 := by
    have e := h 1 0 1
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_2_2 : N 2 2 = N 0 0 := by
    have e := h 1 0 2
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_2_3 : N 2 3 = 0 := by
    have e := h 1 0 3
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_2_4 : N 2 4 = 0 := by
    have e := h 1 0 4
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_2_5 : N 2 5 = 0 := by
    have e := h 1 0 5
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_2_6 : N 2 6 = 0 := by
    have e := h 1 0 6
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_1_2 : N 1 2 = 0 := by
    have e := h 1 1 0
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_1_5 : N 1 5 = 0 := by
    have e := h 1 1 3
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_1_6 : N 1 6 = 0 := by
    have e := h 1 1 4
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_1_3 : N 1 3 = 0 := by
    have e := h 1 1 5
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_1_4 : N 1 4 = 0 := by
    have e := h 1 1 6
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_0_7 : N 0 7 = 0 := by
    have e := h 1 2 7
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_3_2 : N 3 2 = 0 := by
    have e := h 1 3 0
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_5_1 : N 5 1 = 0 := by
    have e := h 1 3 1
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_5_2 : N 5 2 = 0 := by
    have e := h 1 3 2
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_4_2 : N 4 2 = 0 := by
    have e := h 1 4 0
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_6_1 : N 6 1 = 0 := by
    have e := h 1 4 1
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_6_2 : N 6 2 = 0 := by
    have e := h 1 4 2
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_3_1 : N 3 1 = 0 := by
    have e := h 1 5 1
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_4_1 : N 4 1 = 0 := by
    have e := h 1 6 1
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_7_0 : N 7 0 = 0 := by
    have e := h 1 7 2
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_1_1 : N 1 1 = N 0 0 := by
    have e := h 2 0 1
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_6_3 : N 6 3 = 0 := by
    have e := h 3 0 3
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_6_4 : N 6 4 = 0 := by
    have e := h 3 0 4
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_6_5 : N 6 5 = 0 := by
    have e := h 3 0 5
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_6_6 : N 6 6 = N 0 0 := by
    have e := h 3 0 6
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_5_3 : N 5 3 = 0 := by
    have e := h 3 1 3
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_5_4 : N 5 4 = 0 := by
    have e := h 3 1 4
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_5_5 : N 5 5 = N 0 0 := by
    have e := h 3 1 5
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_5_6 : N 5 6 = 0 := by
    have e := h 3 1 6
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_4_3 : N 4 3 = 0 := by
    have e := h 3 2 3
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_4_4 : N 4 4 = N 0 0 := by
    have e := h 3 2 4
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_4_5 : N 4 5 = 0 := by
    have e := h 3 2 5
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_4_6 : N 4 6 = 0 := by
    have e := h 3 2 6
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_3_6 : N 3 6 = 0 := by
    have e := h 3 3 0
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_3_5 : N 3 5 = 0 := by
    have e := h 3 3 1
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_3_4 : N 3 4 = 0 := by
    have e := h 3 3 2
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_7_7 : N 7 7 = N 0 0 := by
    have e := h 3 4 7
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  have f_3_3 : N 3 3 = N 0 0 := by
    have e := h 4 2 3
    simp [Fin.sum_univ_eight, c, cz] at e
    linarith
  intro k j
  fin_cases k <;> fin_cases j <;> simp <;> assumption

/-! ## The space `su(3) ⊗ su(3)` with its invariant inner product -/

abbrev J8 : Type := Fin 8 × Fin 8

def W8 (p : J8) : ℝ := w p.1 * w p.2

theorem W8_pos (p : J8) : 0 < W8 p := mul_pos (w_pos _) (w_pos _)

def VV : Type := J8 → ℝ

abbrev vAcg : AddCommGroup VV := inferInstanceAs (AddCommGroup (J8 → ℝ))

abbrev vMod : @Module ℝ VV _ (@AddCommGroup.toAddCommMonoid VV vAcg) :=
  inferInstanceAs (Module ℝ (J8 → ℝ))

abbrev core : @InnerProductSpace.Core ℝ VV _ vAcg vMod :=
  letI := vAcg
  letI := vMod
  { inner := fun u v => ipF W8 u v
    conj_inner_symm := fun u v => by
      simp only [conj_trivial]
      exact Finset.sum_congr rfl fun p _ => by ring
    re_inner_nonneg := fun u => by
      show (0 : ℝ) ≤ ∑ p, W8 p * (u p * u p)
      exact Finset.sum_nonneg fun p _ => mul_nonneg (W8_pos p).le (mul_self_nonneg _)
    add_left := fun u v z => by
      show ∑ p, W8 p * ((u p + v p) * z p) = ∑ p, W8 p * (u p * z p) + ∑ p, W8 p * (v p * z p)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    smul_left := fun u v r => by
      simp only [conj_trivial]
      show ∑ p, W8 p * ((r * u p) * v p) = r * ∑ p, W8 p * (u p * v p)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    definite := fun u h => by
      funext p
      have h' : ∑ p, W8 p * (u p * u p) = 0 := h
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun p _ => mul_nonneg (W8_pos p).le (mul_self_nonneg (u p)))).1 h' p (Finset.mem_univ p)
      exact mul_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (W8_pos p).ne') }

noncomputable instance instN : NormedAddCommGroup VV :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ VV _ vAcg vMod core

noncomputable instance instI : InnerProductSpace ℝ VV :=
  @InnerProductSpace.ofCore ℝ VV _ vAcg vMod (@InnerProductSpace.Core.toCore ℝ VV _ vAcg vMod core)

theorem inner_eq (u v : VV) : inner ℝ u v = ipF W8 u v := rfl

theorem vext {u v : VV} (h : ∀ p, u p = v p) : u = v := funext h

theorem add_ap (u v : VV) (p : J8) : (u + v) p = u p + v p := rfl

theorem smul_ap (r : ℝ) (u : VV) (p : J8) : (r • u) p = r * u p := rfl

theorem zero_ap (p : J8) : (0 : VV) p = 0 := rfl

noncomputable def ev (p : J8) : VV →ₗ[ℝ] ℝ where
  toFun u := u p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sum_ap {α : Type} (t : Finset α) (f : α → VV) (p : J8) :
    (∑ a ∈ t, f a) p = ∑ a ∈ t, f a p := map_sum (ev p) f t

noncomputable def toPi : VV →ₗ[ℝ] (J8 → ℝ) where
  toFun u := u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFin : FiniteDimensional ℝ VV :=
  FiniteDimensional.of_injective toPi (fun _ _ h => h)

def OpW (D : J8 → J8 → ℝ) (u : VV) : VV := OpF D u

theorem OpW_ap (D : J8 → J8 → ℝ) (u : VV) (p : J8) : OpW D u p = ∑ x, D x p * u x := rfl

def BilW (G : J8 → J8 → J8 → ℝ) (u v : VV) : VV := BilF G u v

theorem BilW_ap (G : J8 → J8 → J8 → ℝ) (u v : VV) (p : J8) :
    BilW G u v p = ∑ x, ∑ y, G x y p * (u x * v y) := rfl

noncomputable def OpV (D : J8 → J8 → ℝ) : Module.End ℝ VV where
  toFun u := OpW D u
  map_add' u v := by
    apply vext; intro p
    rw [add_ap]
    simp only [OpW_ap, add_ap, mul_add, Finset.sum_add_distrib]
  map_smul' r u := by
    apply vext; intro p
    rw [RingHom.id_apply, smul_ap]
    simp only [OpW_ap, smul_ap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

theorem OpV_ap (D : J8 → J8 → ℝ) (u : VV) : OpV D u = OpW D u := rfl

noncomputable def BilV (G : J8 → J8 → J8 → ℝ) : VV →ₗ[ℝ] VV →ₗ[ℝ] VV :=
  LinearMap.mk₂ ℝ (fun u v => BilW G u v)
    (fun u u' v => by
      apply vext; intro p
      rw [add_ap]
      simp only [BilW_ap, add_ap, add_mul, mul_add, Finset.sum_add_distrib])
    (fun r u v => by
      apply vext; intro p
      rw [smul_ap]
      simp only [BilW_ap, smul_ap, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring)
    (fun u v v' => by
      apply vext; intro p
      rw [add_ap]
      simp only [BilW_ap, add_ap, mul_add, Finset.sum_add_distrib])
    (fun r u v => by
      apply vext; intro p
      rw [smul_ap]
      simp only [BilW_ap, smul_ap, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring)

theorem BilV_ap (G : J8 → J8 → J8 → ℝ) (u v : VV) : BilV G u v = BilW G u v := rfl

/-! ## Generators and the two products -/

def DL (e : Fin 8) (x p : J8) : ℝ := if x.2 = p.2 then c e x.1 p.1 else 0

def DR (e : Fin 8) (x p : J8) : ℝ := if x.1 = p.1 then c e x.2 p.2 else 0

def G1 (x y p : J8) : ℝ := c x.1 y.1 p.1 * s x.2 y.2 p.2

def G2 (x y p : J8) : ℝ := s x.1 y.1 p.1 * c x.2 y.2 p.2

theorem derivL (Pt Qt : Fin 8 → Fin 8 → Fin 8 → ℝ) (C : Fin 8 → Fin 8 → ℝ)
    (h : ∀ a b k, ∑ m, Pt a b m * C m k = ∑ m, (C a m * Pt m b k + C b m * Pt a m k))
    (x y p : J8) :
    ∑ q : J8, (Pt x.1 y.1 q.1 * Qt x.2 y.2 q.2) * (if q.2 = p.2 then C q.1 p.1 else 0) =
      ∑ q : J8, ((if x.2 = q.2 then C x.1 q.1 else 0) * (Pt q.1 y.1 p.1 * Qt q.2 y.2 p.2) +
        (if y.2 = q.2 then C y.1 q.1 else 0) * (Pt x.1 q.1 p.1 * Qt x.2 q.2 p.2)) := by
  have h' := congrArg (fun t => t * Qt x.2 y.2 p.2) (h x.1 y.1 p.1)
  simp only [Finset.sum_mul] at h'
  simp only [Fintype.sum_prod_type, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun q _ => by ring).trans
    (h'.trans (Finset.sum_congr rfl fun q _ => by ring))

theorem derivR (Pt Qt : Fin 8 → Fin 8 → Fin 8 → ℝ) (C : Fin 8 → Fin 8 → ℝ)
    (h : ∀ a b k, ∑ m, Qt a b m * C m k = ∑ m, (C a m * Qt m b k + C b m * Qt a m k))
    (x y p : J8) :
    ∑ q : J8, (Pt x.1 y.1 q.1 * Qt x.2 y.2 q.2) * (if q.1 = p.1 then C q.2 p.2 else 0) =
      ∑ q : J8, ((if x.1 = q.1 then C x.2 q.2 else 0) * (Pt q.1 y.1 p.1 * Qt q.2 y.2 p.2) +
        (if y.1 = q.1 then C y.2 q.2 else 0) * (Pt x.1 q.1 p.1 * Qt x.2 q.2 p.2)) := by
  have h' := congrArg (fun t => Pt x.1 y.1 p.1 * t) (h x.2 y.2 p.2)
  simp only [Finset.mul_sum] at h'
  simp only [Fintype.sum_prod_type_right, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun q _ => by ring).trans
    (h'.trans (Finset.sum_congr rfl fun q _ => by ring))

theorem G1_L (e : Fin 8) (u v : VV) :
    BilV G1 (OpV (DL e) u) v + BilV G1 u (OpV (DL e) v) = OpV (DL e) (BilV G1 u v) := by
  apply vext; intro p
  rw [add_ap]
  exact derivF G1 (DL e) (fun x y p => derivL c s (c e) (jac e) x y p) u v p

theorem G2_L (e : Fin 8) (u v : VV) :
    BilV G2 (OpV (DL e) u) v + BilV G2 u (OpV (DL e) v) = OpV (DL e) (BilV G2 u v) := by
  apply vext; intro p
  rw [add_ap]
  exact derivF G2 (DL e) (fun x y p => derivL s c (c e) (der e) x y p) u v p

theorem G1_R (e : Fin 8) (u v : VV) :
    BilV G1 (OpV (DR e) u) v + BilV G1 u (OpV (DR e) v) = OpV (DR e) (BilV G1 u v) := by
  apply vext; intro p
  rw [add_ap]
  exact derivF G1 (DR e) (fun x y p => derivR c s (c e) (der e) x y p) u v p

theorem G2_R (e : Fin 8) (u v : VV) :
    BilV G2 (OpV (DR e) u) v + BilV G2 u (OpV (DR e) v) = OpV (DR e) (BilV G2 u v) := by
  apply vext; intro p
  rw [add_ap]
  exact derivF G2 (DR e) (fun x y p => derivR s c (c e) (jac e) x y p) u v p

theorem skL (e : Fin 8) (u v : VV) :
    inner ℝ (OpV (DL e) u) v = -inner ℝ u (OpV (DL e) v) := by
  refine skewF W8 (DL e) ?_ u v
  rintro ⟨x1, x2⟩ ⟨p1, p2⟩
  simp only [W8, DL]
  by_cases hh : x2 = p2
  · subst hh
    rw [if_pos rfl, if_pos rfl]
    linear_combination w x2 * skw e x1 p1
  · rw [if_neg hh, if_neg (Ne.symm hh)]
    ring

theorem skR (e : Fin 8) (u v : VV) :
    inner ℝ (OpV (DR e) u) v = -inner ℝ u (OpV (DR e) v) := by
  refine skewF W8 (DR e) ?_ u v
  rintro ⟨x1, x2⟩ ⟨p1, p2⟩
  simp only [W8, DR]
  by_cases hh : x1 = p1
  · subst hh
    rw [if_pos rfl, if_pos rfl]
    linear_combination w x1 * skw e x2 p2
  · rw [if_neg hh, if_neg (Ne.symm hh)]
    ring

theorem G1_anti (x y p : J8) : G1 x y p = -G1 y x p := by
  simp only [G1]
  rw [c_anti x.1 y.1, s_symm x.2 y.2]
  ring

theorem G2_anti (x y p : J8) : G2 x y p = -G2 y x p := by
  simp only [G2]
  rw [c_anti x.2 y.2, s_symm x.1 y.1]
  ring

/-! ## The Lie algebra -/

theorem der_add (B : VV →ₗ[ℝ] VV →ₗ[ℝ] VV) {X Y : Module.End ℝ VV}
    (hX : ∀ u v, B (X u) v + B u (X v) = X (B u v))
    (hY : ∀ u v, B (Y u) v + B u (Y v) = Y (B u v)) (u v : VV) :
    B ((X + Y) u) v + B u ((X + Y) v) = (X + Y) (B u v) := by
  simp only [LinearMap.add_apply, map_add]
  rw [← hX u v, ← hY u v]
  abel

theorem der_smul (B : VV →ₗ[ℝ] VV →ₗ[ℝ] VV) (r : ℝ) {X : Module.End ℝ VV}
    (hX : ∀ u v, B (X u) v + B u (X v) = X (B u v)) (u v : VV) :
    B ((r • X) u) v + B u ((r • X) v) = (r • X) (B u v) := by
  simp only [LinearMap.smul_apply, map_smul]
  rw [← hX u v, smul_add]

theorem der_comm (B : VV →ₗ[ℝ] VV →ₗ[ℝ] VV) {X Y : Module.End ℝ VV}
    (hX : ∀ u v, B (X u) v + B u (X v) = X (B u v))
    (hY : ∀ u v, B (Y u) v + B u (Y v) = Y (B u v)) (u v : VV) :
    B ((X * Y - Y * X) u) v + B u ((X * Y - Y * X) v) = (X * Y - Y * X) (B u v) := by
  have hX' : ∀ a b, B (X a) b = X (B a b) - B a (X b) := fun a b => eq_sub_of_add_eq (hX a b)
  have hY' : ∀ a b, B (Y a) b = Y (B a b) - B a (Y b) := fun a b => eq_sub_of_add_eq (hY a b)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub, hX', hY']
  abel

noncomputable def gsub : Submodule ℝ (Module.End ℝ VV) where
  carrier := {X | (∀ u v : VV, inner ℝ (X u) v = -inner ℝ u (X v)) ∧
    (∀ u v : VV, BilV G1 (X u) v + BilV G1 u (X v) = X (BilV G1 u v)) ∧
    (∀ u v : VV, BilV G2 (X u) v + BilV G2 u (X v) = X (BilV G2 u v))}
  add_mem' := by
    rintro X Y ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨fun u v => ?_, der_add _ a2 b2, der_add _ a3 b3⟩
    simp only [LinearMap.add_apply, inner_add_left, inner_add_right, a1, b1]
    ring
  zero_mem' := ⟨fun u v => by simp, fun u v => by simp, fun u v => by simp⟩
  smul_mem' := by
    rintro r X ⟨a1, a2, a3⟩
    refine ⟨fun u v => ?_, der_smul _ r a2, der_smul _ r a3⟩
    simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, a1, conj_trivial]
    ring

theorem memL (e : Fin 8) : OpV (DL e) ∈ gsub := ⟨skL e, G1_L e, G2_L e⟩

theorem memR (e : Fin 8) : OpV (DR e) ∈ gsub := ⟨skR e, G1_R e, G2_R e⟩

theorem g_lie : IsLieSubalgebra VV gsub := by
  rintro X ⟨a1, a2, a3⟩ Y ⟨b1, b2, b3⟩
  refine ⟨fun u v => ?_, der_comm _ a2 b2, der_comm _ a3 b3⟩
  simp only [LinearMap.sub_apply, Module.End.mul_apply, inner_sub_left, inner_sub_right, a1, b1]
  ring

theorem g_skew : IsSkew VV gsub := fun _ hX => hX.1

/-! ## Real type -/

noncomputable def δ (q : J8) : VV := fun p => if p = q then 1 else 0

theorem expand (u : VV) : u = ∑ q, u q • δ q := by
  apply vext; intro p
  rw [sum_ap, Finset.sum_eq_single p]
  · simp [smul_ap, δ]
  · intro q _ hq
    simp [smul_ap, δ, Ne.symm hq]
  · simp

theorem T_ap (T : Module.End ℝ VV) (u : VV) (p : J8) : T u p = ∑ q, u q * T (δ q) p := by
  conv_lhs => rw [expand u]
  rw [map_sum, sum_ap]
  simp only [map_smul, smul_ap]

theorem OpV_δ (D : J8 → J8 → ℝ) (q x : J8) : OpV D (δ q) x = D q x := by
  simp [OpV_ap, OpW_ap, δ]

theorem comm_entry (T : Module.End ℝ VV) (D : J8 → J8 → ℝ) (h : OpV D * T = T * OpV D)
    (p q : J8) : ∑ x, D x p * T (δ q) x = ∑ x, D q x * T (δ x) p :=
  calc ∑ x, D x p * T (δ q) x = (OpV D * T) (δ q) p := rfl
    _ = (T * OpV D) (δ q) p := by rw [h]
    _ = T (OpV D (δ q)) p := rfl
    _ = ∑ x, (OpV D (δ q)) x * T (δ x) p := T_ap T _ p
    _ = ∑ x, D q x * T (δ x) p := by simp only [OpV_δ]

theorem realtype_core (T : Module.End ℝ VV) (hL : ∀ e, OpV (DL e) * T = T * OpV (DL e))
    (hR : ∀ e, OpV (DR e) * T = T * OpV (DR e)) : ∃ c0 : ℝ, T = c0 • 1 := by
  have h1 : ∀ l l' k j : Fin 8,
      T (δ (j, l')) (k, l) = if k = j then T (δ (0, l')) (0, l) else 0 := by
    intro l l'
    apply lemA (fun a j => T (δ (j, l')) (a, l))
    intro e k j
    have := comm_entry T (DL e) (hL e) (k, l) (j, l')
    simpa only [DL, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] using this
  have h2 : ∀ l l' : Fin 8,
      T (δ (0, l')) (0, l) = if l = l' then T (δ (0, 0)) (0, 0) else 0 := by
    apply lemA (fun a j => T (δ (0, j)) (0, a))
    intro e k j
    have := comm_entry T (DR e) (hR e) (0, k) (0, j)
    simpa only [DR, Fintype.sum_prod_type_right, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] using this
  obtain ⟨c0, h3⟩ : ∃ c0 : ℝ, ∀ k l j l' : Fin 8,
      T (δ (j, l')) (k, l) = if k = j then (if l = l' then c0 else 0) else 0 :=
    ⟨_, fun k l j l' => by rw [h1 l l' k j, h2 l l']⟩
  refine ⟨c0, ?_⟩
  apply LinearMap.ext; intro u
  apply vext; rintro ⟨k, l⟩
  rw [T_ap, Fintype.sum_prod_type]
  simp only [h3, LinearMap.smul_apply, Module.End.one_apply, smul_ap, mul_ite, mul_zero]
  rw [Finset.sum_eq_single k (fun x _ hx => by simp [Ne.symm hx])
    (fun h => absurd (Finset.mem_univ k) h)]
  simp only [↓reduceIte]
  rw [Finset.sum_eq_single l (fun x _ hx => by simp [Ne.symm hx])
    (fun h => absurd (Finset.mem_univ l) h)]
  simp only [↓reduceIte]
  ring

theorem g_real : IsRealType VV gsub := fun T hT =>
  realtype_core T (fun e => hT _ (memL e)) (fun e => hT _ (memR e))

/-! ## Irreducibility -/

theorem g_irr : IsIrreducible VV gsub := by
  refine ⟨⟨δ (0, 0), 0, fun h => ?_⟩, ?_⟩
  · have h1 : δ (0, 0) (0, 0) = (0 : VV) (0, 0) := congrArg (fun u : VV => u (0, 0)) h
    rw [zero_ap, show δ (0, 0) (0, 0) = 1 from if_pos rfl] at h1
    exact one_ne_zero h1
  intro U hU
  have hperp : ∀ X ∈ gsub, ∀ u ∈ Uᗮ, X u ∈ Uᗮ := by
    intro X hX u hu
    rw [Submodule.mem_orthogonal] at hu ⊢
    intro z hz
    have e1 := g_skew X hX z u
    have e2 := hu (X z) (hU X hX z hz)
    linarith
  have hcomm : ∀ X ∈ gsub, X * (U.starProjection : VV →ₗ[ℝ] VV) =
      (U.starProjection : VV →ₗ[ℝ] VV) * X := by
    intro X hX
    apply LinearMap.ext; intro v
    show X (U.starProjection v) = U.starProjection (X v)
    symm
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact hU X hX _ (Submodule.starProjection_apply_mem U v)
    · rw [← map_sub]
      exact hperp X hX _ (Submodule.sub_starProjection_mem_orthogonal v)
  obtain ⟨c0, hc⟩ := g_real _ hcomm
  have hP : ∀ v : VV, U.starProjection v = c0 • v := fun v => by
    have := congrArg (fun S : Module.End ℝ VV => S v) hc
    simpa using this
  by_cases h0 : c0 = 0
  · left
    rw [Submodule.eq_bot_iff]
    intro u hu
    have := hP u
    rw [Submodule.starProjection_eq_self_iff.2 hu, h0, zero_smul] at this
    exact this
  · right
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro u hu
    have := hP u
    rw [(Submodule.starProjection_apply_eq_zero_iff U).2 hu] at this
    exact (smul_eq_zero.1 this.symm).resolve_left h0

/-! ## Multiplicity -/

theorem BilV_δ (G : J8 → J8 → J8 → ℝ) (x y p : J8) : BilV G (δ x) (δ y) p = G x y p := by
  simp [BilV_ap, BilW_ap, δ]

theorem v1 : G1 (0, 0) (1, 0) (2, 7) = 4 := by
  simp [G1, c, s, cz, sz]
  norm_num

theorem v2 : G2 (0, 0) (1, 0) (2, 7) = 0 := by
  simp [G2, c, s, cz, sz]

theorem v3 : G2 (0, 0) (0, 1) (7, 2) = 4 := by
  simp [G2, c, s, cz, sz]
  norm_num

theorem v4 : G1 (0, 0) (0, 1) (7, 2) = 0 := by
  simp [G1, c, s, cz, sz]

theorem mult_gen (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (g : Submodule ℝ (Module.End ℝ V))
    (B1 B2 : V →ₗ[ℝ] V →ₗ[ℝ] V) (m1 : B1 ∈ equivariantAlt V g) (m2 : B2 ∈ equivariantAlt V g)
    (x y y' : V) (f f' : V →ₗ[ℝ] ℝ) (h11 : f (B1 x y) ≠ 0) (h21 : f (B2 x y) = 0)
    (h12 : f' (B1 x y') = 0) (h22 : f' (B2 x y') ≠ 0) :
    1 < S_mo_501318.multiplicity V g := by
  unfold S_mo_501318.multiplicity
  have li : LinearIndependent ℝ ![(⟨B1, m1⟩ : ↥(equivariantAlt V g)), ⟨B2, m2⟩] := by
    rw [Fintype.linearIndependent_iffₛ]
    intro a b hab
    have k : a 0 • B1 + a 1 • B2 = b 0 • B1 + b 1 • B2 := by
      have := congrArg Subtype.val hab
      simpa [Fin.sum_univ_two] using this
    have e1 := congrArg (fun B : V →ₗ[ℝ] V →ₗ[ℝ] V => f (B x y)) k
    have e2 := congrArg (fun B : V →ₗ[ℝ] V →ₗ[ℝ] V => f' (B x y')) k
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul, h21,
      h12, mul_zero, add_zero, zero_add] at e1 e2
    exact Fin.forall_fin_two.2 ⟨mul_right_cancel₀ h11 e1, mul_right_cancel₀ h22 e2⟩
  have h2 : 2 ≤ Module.finrank ℝ ↥(equivariantAlt V g) := by
    simpa using li.fintype_card_le_finrank
  omega

theorem g_mult : 1 < S_mo_501318.multiplicity VV gsub := by
  refine mult_gen VV gsub (BilV G1) (BilV G2)
    ⟨fun u => vext fun p => altF G1 G1_anti u p, fun X hX u v => hX.2.1 u v⟩
    ⟨fun u => vext fun p => altF G2 G2_anti u p, fun X hX u v => hX.2.2 u v⟩
    (δ (0, 0)) (δ (1, 0)) (δ (0, 1)) (ev (2, 7)) (ev (7, 2)) ?_ ?_ ?_ ?_
  · show BilV G1 (δ (0, 0)) (δ (1, 0)) (2, 7) ≠ 0
    rw [BilV_δ, v1]
    norm_num
  · show BilV G2 (δ (0, 0)) (δ (1, 0)) (2, 7) = 0
    rw [BilV_δ, v2]
  · show BilV G1 (δ (0, 0)) (δ (0, 1)) (7, 2) = 0
    rw [BilV_δ, v4]
  · show BilV G2 (δ (0, 0)) (δ (0, 1)) (7, 2) ≠ 0
    rw [BilV_δ, v3]
    norm_num

end OMA.P_mo_501318

theorem OMA.solution : type_of% @OMA.S_mo_501318.main :=
  ⟨OMA.P_mo_501318.VV, OMA.P_mo_501318.instN, OMA.P_mo_501318.instI, OMA.P_mo_501318.instFin,
    OMA.P_mo_501318.gsub, OMA.P_mo_501318.g_lie, OMA.P_mo_501318.g_skew, OMA.P_mo_501318.g_irr,
    OMA.P_mo_501318.g_real, OMA.P_mo_501318.g_mult⟩
