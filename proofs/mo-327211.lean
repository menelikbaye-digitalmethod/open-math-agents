import OMAStatements.S_mo_327211

namespace OMA.P_mo_327211

open MvPolynomial
noncomputable section

abbrev P := MvPolynomial (Fin 4) ℤ

def e (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d

def m (a b c d : ℕ) : P := monomial (e a b c d) 1

theorem m_eq (a b c d : ℕ) :
    m a b c d = X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d := by
  simp only [m, X_pow_eq_monomial, monomial_mul, mul_one, e]

theorem e_deg (a b c d : ℕ) : (e a b c d).degree = a + b + c + d := by
  simp only [e, map_add, Finsupp.degree_single]

def leftExp : Fin 3 → Fin 4 →₀ ℕ := ![e 0 0 3 0, e 0 0 3 0, e 0 0 1 2]
def rightExp : Fin 3 → Fin 4 →₀ ℕ := ![e 0 1 2 0, e 3 0 0 0, e 1 2 0 0]
def generator (i : Fin 3) : P := monomial (leftExp i) 1 - monomial (rightExp i) 1

def target : P := m 2 2 1 1 - m 2 1 2 1

/-- Sum the coefficients on the two monomials in the component of the first term. -/
def componentSum (f : P) : ℤ := coeff (e 2 2 1 1) f + coeff (e 1 0 2 3) f

theorem componentSum_gen (p : P) (i : Fin 3) : componentSum (p * generator i) = 0 := by
  fin_cases i
  · change componentSum (p * (m 0 0 3 0 - m 0 1 2 0)) = 0
    simp only [componentSum, m, mul_sub, coeff_sub, coeff_mul_monomial', mul_one,
      if_neg (show ¬ e 0 0 3 0 ≤ e 2 2 1 1 by intro h; have hi := h (2 : Fin 4); norm_num [e, Finsupp.single_apply, Fin.ext_iff] at hi),
      if_neg (show ¬ e 0 1 2 0 ≤ e 2 2 1 1 by intro h; have hi := h (2 : Fin 4); norm_num [e, Finsupp.single_apply, Fin.ext_iff] at hi),
      if_neg (show ¬ e 0 0 3 0 ≤ e 1 0 2 3 by intro h; have hi := h (2 : Fin 4); norm_num [e, Finsupp.single_apply, Fin.ext_iff] at hi),
      if_neg (show ¬ e 0 1 2 0 ≤ e 1 0 2 3 by intro h; have hi := h (1 : Fin 4); norm_num [e, Finsupp.single_apply, Fin.ext_iff] at hi), sub_zero, add_zero, Int.reduceSub, Int.reduceAdd]
  · change componentSum (p * (m 0 0 3 0 - m 3 0 0 0)) = 0
    simp only [componentSum, m, mul_sub, coeff_sub, coeff_mul_monomial', mul_one,
      if_neg (show ¬ e 0 0 3 0 ≤ e 2 2 1 1 by intro h; have hi := h (2 : Fin 4); norm_num [e, Finsupp.single_apply, Fin.ext_iff] at hi),
      if_neg (show ¬ e 3 0 0 0 ≤ e 2 2 1 1 by intro h; have hi := h (0 : Fin 4); norm_num [e, Finsupp.single_apply, Fin.ext_iff] at hi),
      if_neg (show ¬ e 0 0 3 0 ≤ e 1 0 2 3 by intro h; have hi := h (2 : Fin 4); norm_num [e, Finsupp.single_apply, Fin.ext_iff] at hi),
      if_neg (show ¬ e 3 0 0 0 ≤ e 1 0 2 3 by intro h; have hi := h (0 : Fin 4); norm_num [e, Finsupp.single_apply, Fin.ext_iff] at hi), sub_zero, add_zero, Int.reduceSub, Int.reduceAdd]
  · change componentSum (p * (m 0 0 1 2 - m 1 2 0 0)) = 0
    simp only [componentSum, m, mul_sub, coeff_sub, coeff_mul_monomial', mul_one,
      if_neg (show ¬ e 0 0 1 2 ≤ e 2 2 1 1 by intro h; have hi := h (3 : Fin 4); norm_num [e, Finsupp.single_apply, Fin.ext_iff] at hi),
      if_pos (show e 1 2 0 0 ≤ e 2 2 1 1 by intro j; fin_cases j <;> norm_num [e, Finsupp.single_apply, Fin.ext_iff]),
      if_pos (show e 0 0 1 2 ≤ e 1 0 2 3 by intro j; fin_cases j <;> norm_num [e, Finsupp.single_apply, Fin.ext_iff]),
      if_neg (show ¬ e 1 2 0 0 ≤ e 1 0 2 3 by intro h; have hi := h (1 : Fin 4); norm_num [e, Finsupp.single_apply, Fin.ext_iff] at hi),
      show e 2 2 1 1 - e 1 2 0 0 = e 1 0 1 1 by
        ext j
        fin_cases j <;> norm_num [e, Finsupp.single_apply, Fin.ext_iff, Finsupp.tsub_apply],
      show e 1 0 2 3 - e 0 0 1 2 = e 1 0 1 1 by
        ext j
        fin_cases j <;> norm_num [e, Finsupp.single_apply, Fin.ext_iff, Finsupp.tsub_apply],
      zero_sub, sub_zero, neg_add_cancel]

theorem componentSum_target : componentSum target = 1 := by
  simp only [componentSum, target, m, coeff_sub, coeff_monomial, if_true,
    if_neg (show e 2 1 2 1 ≠ e 2 2 1 1 by intro h; have hi := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h; norm_num [e, Finsupp.single_apply, Fin.ext_iff] at hi),
    if_neg (show e 2 2 1 1 ≠ e 1 0 2 3 by intro h; have hi := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h; norm_num [e, Finsupp.single_apply, Fin.ext_iff] at hi),
    if_neg (show e 2 1 2 1 ≠ e 1 0 2 3 by intro h; have hi := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h; norm_num [e, Finsupp.single_apply, Fin.ext_iff] at hi), sub_zero, add_zero, Int.reduceSub, Int.reduceAdd]

theorem target_not_mem : target ∉ Ideal.span (Set.range generator) := by
  let K : Ideal P :=
    { carrier := {f | ∀ p : P, componentSum (p * f) = 0}
      zero_mem' := by intro p; simp [componentSum]
      add_mem' := by
        intro f g hf hg p
        change (∀ p : P, componentSum (p * f) = 0) at hf
        change (∀ p : P, componentSum (p * g) = 0) at hg
        rw [mul_add]
        have h (u v : P) : componentSum (u + v) = componentSum u + componentSum v := by
          simp only [componentSum, coeff_add]
          ring
        rw [h, hf, hg, add_zero]
      smul_mem' := by
        intro r f hf p
        change (∀ p : P, componentSum (p * f) = 0) at hf
        change componentSum (p * (r * f)) = 0
        rw [← mul_assoc]
        exact hf (p * r) }
  have leK : Ideal.span (Set.range generator) ≤ K := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩ p
    exact componentSum_gen p i
  intro h
  have hK := leK h
  change (∀ p : P, componentSum (p * target) = 0) at hK
  have h1 := hK 1
  rw [one_mul, componentSum_target] at h1
  exact one_ne_zero h1

theorem x_mul_target_mem (i : Fin 4) : X i * target ∈ Ideal.span (Set.range generator) := by
  let I : Ideal P := Ideal.span (Set.range generator)
  have h0 : generator 0 ∈ I := Ideal.subset_span ⟨_, rfl⟩
  have h1 : generator 1 ∈ I := Ideal.subset_span ⟨_, rfl⟩
  have h2 : generator 2 ∈ I := Ideal.subset_span ⟨_, rfl⟩
  have form0 : generator 0 = m 0 0 3 0 - m 0 1 2 0 := rfl
  have form1 : generator 1 = m 0 0 3 0 - m 3 0 0 0 := rfl
  have form2 : generator 2 = m 0 0 1 2 - m 1 2 0 0 := rfl
  fin_cases i
  · change X 0 * target ∈ I
    rw [show X 0 * target =
        -(m 0 2 1 1 * generator 1) - m 0 1 2 1 * generator 0 +
          m 0 1 2 1 * generator 1 by simp only [target, form0, form1, m_eq]; ring]
    exact I.add_mem (I.sub_mem (I.neg_mem (I.mul_mem_left _ h1)) (I.mul_mem_left _ h0))
      (I.mul_mem_left _ h1)
  · change X 1 * target ∈ I
    rw [show X 1 * target =
        -(m 1 1 1 1 * generator 2) - m 1 0 0 3 * generator 0 +
          m 1 0 2 1 * generator 2 by simp only [target, form0, form2, m_eq]; ring]
    exact I.add_mem (I.sub_mem (I.neg_mem (I.mul_mem_left _ h2)) (I.mul_mem_left _ h0))
      (I.mul_mem_left _ h2)
  · change X 2 * target ∈ I
    rw [show X 2 * target = -(m 2 1 0 1 * generator 0) by simp only [target, form0, m_eq]; ring]
    exact I.neg_mem (I.mul_mem_left _ h0)
  · change X 3 * target ∈ I
    rw [show X 3 * target =
        m 2 2 0 0 * generator 2 - m 0 4 0 0 * generator 1 - m 0 3 1 0 * generator 0 +
          m 0 3 1 0 * generator 1 - m 2 1 1 0 * generator 2 by
        simp only [target, form0, form1, form2, m_eq]
        ring]
    exact I.sub_mem
      (I.add_mem (I.sub_mem (I.sub_mem (I.mul_mem_left _ h2) (I.mul_mem_left _ h1))
        (I.mul_mem_left _ h0)) (I.mul_mem_left _ h1))
      (I.mul_mem_left _ h2)

/-- The same witness belongs to the saturation by the product of all four variables. -/
theorem product_mul_target_mem :
    (∏ i : Fin 4, (X i : P)) * target ∈ Ideal.span (Set.range generator) := by
  rw [Fin.prod_univ_succ, mul_comm (X (0 : Fin 4)), mul_assoc]
  exact Ideal.mul_mem_left _ _ (x_mul_target_mem 0)

theorem saturated_target :
    ∀ s ∈ Ideal.span (Set.range (X : Fin 4 → P)), s * target ∈ Ideal.span (Set.range generator) := by
  let I : Ideal P := Ideal.span (Set.range generator)
  let K : Ideal P :=
    { carrier := {s | s * target ∈ I}
      zero_mem' := by change (0 : P) * target ∈ I; simp
      add_mem' := by
        intro s t hs ht
        change (s + t) * target ∈ I
        rw [add_mul]
        exact I.add_mem hs ht
      smul_mem' := by
        intro r s hs
        change (r * s) * target ∈ I
        rw [mul_assoc]
        exact I.mul_mem_left r hs }
  have h : Ideal.span (Set.range (X : Fin 4 → P)) ≤ K := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact x_mul_target_mem i
  exact fun _ hs => h hs

theorem counterexample : ¬ (type_of% @OMA.S_mo_327211.main) := by
  intro h
  apply target_not_mem
  refine h 4 3 leftExp rightExp (fun _ => 3) ?_ 6 ?_ target ?_ ?_
  · intro i
    fin_cases i <;> simp [leftExp, rightExp, e_deg]
  · norm_num [Fin.sum_univ_succ]
  · have ha : (m 2 2 1 1).IsHomogeneous 6 := isHomogeneous_monomial _ (by simp [e_deg])
    have hb : (m 2 1 2 1).IsHomogeneous 6 := isHomogeneous_monomial _ (by simp [e_deg])
    exact ha.sub hb
  · refine ⟨1, ?_⟩
    change ∀ s ∈ (Ideal.span (Set.range (X : Fin 4 → P))) ^ 1,
      s * target ∈ Ideal.span (Set.range generator)
    simpa only [pow_one] using saturated_target

end

end OMA.P_mo_327211

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327211.main) :=
  OMA.P_mo_327211.counterexample
