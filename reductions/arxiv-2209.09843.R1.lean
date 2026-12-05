import OMAStatements.S_arxiv_2209_09843

namespace OMA.R_arxiv_2209_09843_R1
open OMA.S_arxiv_2209_09843 Polynomial

/-- Bound real conjugates of the coefficients. -/
def H1 : Prop := ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ j, 0 ≤ P.coeff j) →
    (∀ j, 0 ≤ Q.coeff j) → ZeroOne (P*Q) → ∀ i, ∀ z : ℂ,
    z ∈ ((minpoly ℤ (P.coeff i : ℂ)).map (algebraMap ℤ ℂ)).roots →
    z.im = 0 → ‖z‖ ≤ 1

/-- Bound nonreal conjugates of the coefficients. -/
def H2 : Prop := ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ j, 0 ≤ P.coeff j) →
    (∀ j, 0 ≤ Q.coeff j) → ZeroOne (P*Q) → ∀ i, ∀ z : ℂ,
    z ∈ ((minpoly ℤ (P.coeff i : ℂ)).map (algebraMap ℤ ℂ)).roots →
    z.im ≠ 0 → ‖z‖ ≤ 1

lemma coeff_bound {P Q : ℝ[X]} (hq : Q.Monic) (p : ∀ j, 0 ≤ P.coeff j)
    (q : ∀ j, 0 ≤ Q.coeff j) (binary : ZeroOne (P*Q)) (i : ℕ) : P.coeff i ≤ 1 := by
  let n := i+Q.natDegree
  have oneTerm : P.coeff i * Q.coeff Q.natDegree ≤ (P*Q).coeff n := by
    rw [coeff_mul]
    exact Finset.single_le_sum (f := fun t : ℕ × ℕ => P.coeff t.1 * Q.coeff t.2)
      (fun t _ => mul_nonneg (p _) (q _)) (show (i,Q.natDegree) ∈ Finset.HasAntidiagonal.antidiagonal n by exact Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
  rw [hq.coeff_natDegree, mul_one] at oneTerm
  rcases binary n with h | h <;> linarith

lemma coeff_integral {P Q : ℝ[X]} (hp : P.Monic) (hq : Q.Monic)
    (binary : ZeroOne (P*Q)) (i : ℕ) : IsIntegral ℤ (P.coeff i) := by
  have liftable : P*Q ∈ lifts (algebraMap ℤ ℝ) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro j
    rcases binary j with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  obtain ⟨f,hf⟩ := (mem_lifts _).mp liftable
  have monic : f.Monic := monic_of_injective (FaithfulSMul.algebraMap_injective ℤ ℝ)
    (hf.symm ▸ hp.mul hq)
  exact isIntegral_coeff_of_dvd f P monic hp (hf.symm ▸ dvd_mul_right P Q) i

lemma norm_prod_le_one (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.prod_cons, norm_mul]
    simpa using mul_le_mul (hs z (by simp)) (ih (fun w hw => hs w (by simp [hw])))
      (norm_nonneg _) zero_le_one

/-- A fractional real algebraic integer has a conjugate outside the closed unit disk. -/
lemma expanding_conjugate (x : ℝ) (hx : IsIntegral ℤ x) (pos : 0 < x) (small : x < 1) :
    ∃ z ∈ ((minpoly ℤ (x : ℂ)).map (algebraMap ℤ ℂ)).roots, 1 < ‖z‖ := by
  classical
  have hi : IsIntegral ℤ (x : ℂ) := hx.map (IsScalarTower.toAlgHom ℤ ℝ ℂ)
  let f := minpoly ℤ (x : ℂ)
  let g := f.map (algebraMap ℤ ℂ)
  have monic : g.Monic := (minpoly.monic hi).map _
  have nonzero : f.coeff 0 ≠ 0 := by
    intro zero
    have hq : IsIntegral ℚ (x : ℂ) := hi.tower_top
    apply minpoly.coeff_zero_ne_zero hq (by exact_mod_cast pos.ne')
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, coeff_map]
    change (algebraMap ℤ ℚ) (f.coeff 0) = 0
    rw [zero,map_zero]
  have lower : (1 : ℝ) ≤ ‖g.coeff 0‖ := by
    simp only [g,coeff_map,eq_intCast,Complex.norm_intCast,← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |f.coeff 0| by have := abs_pos.mpr nonzero; omega)
  have member : (x : ℂ) ∈ g.roots := by
    apply (mem_roots monic.ne_zero).mpr
    change (f.map (algebraMap ℤ ℂ)).eval (x : ℂ) = 0
    rw [eval_map_algebraMap]
    exact minpoly.aeval ..
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem member
  by_contra! bounded
  have rest : ‖s.prod‖ ≤ 1 := norm_prod_le_one s fun z hz => bounded z (by change z ∈ g.roots; rw [hs]; simp [hz])
  rw [(IsAlgClosed.splits g).coeff_zero_eq_prod_roots_of_monic monic, hs,
      Multiset.prod_cons, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos] at lower
  nlinarith [mul_le_mul_of_nonneg_left rest pos.le]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2209_09843.main := by
  intro realBounds complexBounds P Q hp hq p q binary
  have factor : ∀ A B : ℝ[X], A.Monic → B.Monic → (∀ j, 0 ≤ A.coeff j) →
      (∀ j, 0 ≤ B.coeff j) → ZeroOne (A*B) → ZeroOne A := by
    intro A B ha hb a b product i
    by_contra! bad
    obtain ⟨z,hz,big⟩ := expanding_conjugate _ (coeff_integral ha hb product i)
      (lt_of_le_of_ne (a i) bad.1.symm) (lt_of_le_of_ne (coeff_bound hb a b product i) bad.2)
    by_cases h : z.im = 0
    · exact big.not_ge (realBounds A B ha hb a b product i z hz h)
    · exact big.not_ge (complexBounds A B ha hb a b product i z hz h)
  exact ⟨factor P Q hp hq p q binary, factor Q P hq hp q p (mul_comm P Q ▸ binary)⟩

end OMA.R_arxiv_2209_09843_R1
