import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R2_H2_R1
import Mathlib

open Polynomial

namespace BZ

def W (m : ℕ) (P : ℝ[X][X]) : Prop := ∀ i, P.coeff i ≠ 0 → (P.coeff i).natDegree + i ≤ m

theorem W_mono {a b : ℕ} (h : a ≤ b) {P : ℝ[X][X]} (hP : W a P) : W b P :=
  fun i hi => (hP i hi).trans h

theorem W_zero (m : ℕ) : W m 0 := fun i hi => absurd (by simp) hi

theorem W_add {m : ℕ} {P Q : ℝ[X][X]} (hP : W m P) (hQ : W m Q) : W m (P + Q) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases h1 : P.coeff i = 0
  · rw [h1, zero_add] at hi ⊢; exact hQ i hi
  by_cases h2 : Q.coeff i = 0
  · rw [h2, add_zero] at hi ⊢; exact hP i hi
  have h3 := natDegree_add_le (P.coeff i) (Q.coeff i)
  have h4 := hP i h1
  have h5 := hQ i h2
  omega

theorem W_sum {ι : Type} (s : Finset ι) (f : ι → ℝ[X][X]) (m : ℕ) (h : ∀ x ∈ s, W m (f x)) :
    W m (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using W_zero m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact W_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem W_mul {a b : ℕ} {P Q : ℝ[X][X]} (hP : W a P) (hQ : W b Q) : W (a + b) (P * Q) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hij' : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  have h1 := hP i (left_ne_zero_of_mul hne)
  have h2 := hQ j (right_ne_zero_of_mul hne)
  have hb : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal k,
      (P.coeff x.1 * Q.coeff x.2).natDegree ≤ a + b - k := by
    rintro ⟨i', j'⟩ hx
    have hx' : i' + j' = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    simp only
    by_cases hz : P.coeff i' * Q.coeff j' = 0
    · rw [hz]; simp
    have h1' := hP i' (left_ne_zero_of_mul hz)
    have h2' := hQ j' (right_ne_zero_of_mul hz)
    have h3 := natDegree_mul_le (p := P.coeff i') (q := Q.coeff j')
    omega
  have hs := natDegree_sum_le_of_forall_le (Finset.HasAntidiagonal.antidiagonal k)
    (fun x => P.coeff x.1 * Q.coeff x.2) hb
  omega

theorem W_CC (c : ℝ) : W 0 (C (C c)) := by
  intro i hi
  rw [coeff_C] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simp
  · exact absurd rfl hi

theorem W_CX : W 1 (C X : ℝ[X][X]) := by
  intro i hi
  rw [coeff_C] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simp
  · exact absurd rfl hi

theorem W_X : W 1 (X : ℝ[X][X]) := by
  intro i hi
  rw [coeff_X] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simp
  · exact absurd rfl hi

theorem W_pow {a : ℕ} {P : ℝ[X][X]} (hP : W a P) (k : ℕ) : W (a * k) (P ^ k) := by
  induction k with
  | zero => simpa using W_CC 1
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact W_mul ih hP

theorem W_natDegree {m : ℕ} {P : ℝ[X][X]} (hP : W m P) : P.natDegree ≤ m := by
  by_cases h : P = 0
  · subst h; simp
  · have := hP P.natDegree (by simpa using h)
    omega

theorem det_natDegree_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ[X]) (r c : Fin N → ℕ)
    (h : ∀ i j, M i j = 0 ∨ (M i j).natDegree + r i ≤ c j) :
    M.det.natDegree ≤ ∑ j, c j - ∑ i, r i := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  by_cases hz : ∃ i, M (σ i) i = 0
  · obtain ⟨i, hi⟩ := hz
    have : ∏ i, M (σ i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [this]; simp
  · have hz' : ∀ i, M (σ i) i ≠ 0 := fun i hi => hz ⟨i, hi⟩
    have h1 : (∏ i, M (σ i) i).natDegree ≤ ∑ i, (M (σ i) i).natDegree := natDegree_prod_le _ _
    have h2 : ∑ i, (M (σ i) i).natDegree + ∑ i, r (σ i) ≤ ∑ i, c i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => (h (σ i) i).resolve_left (hz' i))
    have h3 : ∑ i, r (σ i) = ∑ i, r i := Equiv.sum_comp σ r
    have h4 : (Equiv.Perm.sign σ • ∏ i, M (σ i) i).natDegree ≤ (∏ i, M (σ i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
    omega

theorem res_natDegree_le (P Q : ℝ[X][X]) (m n : ℕ) (hP : W m P) (hQ : W n Q) :
    (resultant P Q).natDegree ≤ m * n := by
  have hm := W_natDegree hP
  have hn := W_natDegree hQ
  have key := det_natDegree_le (sylvester P Q P.natDegree Q.natDegree) (fun i => (i : ℕ))
    (fun j => j.addCases (fun j₁ : Fin P.natDegree => n + (j₁ : ℕ))
      (fun j₁ : Fin Q.natDegree => m + (j₁ : ℕ))) (by
    intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs with hmem
      · by_cases h0 : Q.coeff (i - j₁) = 0
        · left; exact h0
        · right
          have := hQ _ h0
          have := hmem.1
          omega
      · left; rfl
    | right j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs with hmem
      · by_cases h0 : P.coeff (i - j₁) = 0
        · left; exact h0
        · right
          have := hP _ h0
          have := hmem.1
          omega
      · left; rfl)
  have hres : resultant P Q = (sylvester P Q P.natDegree Q.natDegree).det := rfl
  rw [hres]
  refine key.trans ?_
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hn
  generalize P.natDegree = dP at *
  generalize Q.natDegree = dQ at *
  subst hu hv
  have : dP * (dQ + v) + dQ * (dP + u) ≤ dQ * dP + (dP + u) * (dQ + v) := by nlinarith [Nat.zero_le (u * v)]
  omega

noncomputable def gv (l : ℝ) : Fin 2 → ℝ[X][X] := ![C X + C (C (-l)) * X, X]

noncomputable def phi (l : ℝ) : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ[X][X] := MvPolynomial.aeval (gv l)

noncomputable def psi (l : ℝ) : ℝ[X][X] →+* MvPolynomial (Fin 2) ℝ :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0 + MvPolynomial.C l * MvPolynomial.X 1))
    (MvPolynomial.X 1)

noncomputable def ev (t b : ℝ) : ℝ[X][X] →+* ℝ := Polynomial.eval₂RingHom (Polynomial.evalRingHom t) b

theorem phi_C (l r : ℝ) : phi l (MvPolynomial.C r) = C (C r) := by
  simp [phi]

theorem phi_X0 (l : ℝ) : phi l (MvPolynomial.X 0) = C X + C (C (-l)) * X := by
  simp [phi, gv]

theorem phi_X1 (l : ℝ) : phi l (MvPolynomial.X 1) = X := by
  simp [phi, gv]

theorem psi_phi (l : ℝ) (F : MvPolynomial (Fin 2) ℝ) : psi l (phi l F) = F := by
  have h : (psi l).comp (phi l : MvPolynomial (Fin 2) ℝ →+* ℝ[X][X]) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, RingHom.coe_coe, phi_C, RingHom.id_apply]
      simp [psi]
    · intro i
      fin_cases i
      · simp only [RingHom.comp_apply, RingHom.coe_coe, RingHom.id_apply]
        show psi l (phi l (MvPolynomial.X 0)) = MvPolynomial.X 0
        rw [phi_X0]
        simp [psi]
      · simp only [RingHom.comp_apply, RingHom.coe_coe, RingHom.id_apply]
        show psi l (phi l (MvPolynomial.X 1)) = MvPolynomial.X 1
        rw [phi_X1]
        simp [psi]
  exact congrArg (fun f => f F) h

theorem phi_psi (l : ℝ) (P : ℝ[X][X]) : phi l (psi l P) = P := by
  have h : (phi l : MvPolynomial (Fin 2) ℝ →+* ℝ[X][X]).comp (psi l) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro a
      have h2 : ((phi l : MvPolynomial (Fin 2) ℝ →+* ℝ[X][X]).comp (psi l)).comp C = (RingHom.id _).comp C := by
        apply Polynomial.ringHom_ext
        · intro r
          simp only [RingHom.comp_apply, RingHom.coe_coe, RingHom.id_apply]
          simp [psi]
        · simp only [RingHom.comp_apply, RingHom.coe_coe, RingHom.id_apply]
          simp [psi, phi_X0, phi_X1]
          ring
      exact congrArg (fun f => f a) h2
    · simp only [RingHom.comp_apply, RingHom.coe_coe, RingHom.id_apply]
      simp [psi, phi_X1]
  exact congrArg (fun f => f P) h

theorem ev_phi (l : ℝ) (x : Fin 2 → ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    ev (x 0 + l * x 1) (x 1) (phi l F) = MvPolynomial.eval x F := by
  have h : (ev (x 0 + l * x 1) (x 1)).comp (phi l : MvPolynomial (Fin 2) ℝ →+* ℝ[X][X]) =
      MvPolynomial.eval x := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, RingHom.coe_coe, phi_C]
      simp [ev]
    · intro i
      fin_cases i
      · simp only [RingHom.comp_apply, RingHom.coe_coe]
        show ev (x 0 + l * x 1) (x 1) (phi l (MvPolynomial.X 0)) = MvPolynomial.eval x (MvPolynomial.X 0)
        rw [phi_X0]
        simp [ev]
      · simp only [RingHom.comp_apply, RingHom.coe_coe]
        show ev (x 0 + l * x 1) (x 1) (phi l (MvPolynomial.X 1)) = MvPolynomial.eval x (MvPolynomial.X 1)
        rw [phi_X1]
        simp [ev]
  exact congrArg (fun f => f F) h

theorem W_gv0 (l : ℝ) : W 1 (C X + C (C (-l)) * X) :=
  W_add W_CX (W_mul (W_CC _) W_X)

theorem W_phi (l : ℝ) (F : MvPolynomial (Fin 2) ℝ) : W F.totalDegree (phi l F) := by
  conv => rhs; rw [← MvPolynomial.support_sum_monomial_coeff F]
  rw [map_sum]
  apply W_sum
  intro d hd
  have hdeg := MvPolynomial.le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hdeg
  have hmon : phi l (MvPolynomial.monomial d (MvPolynomial.coeff d F)) =
      C (C (MvPolynomial.coeff d F)) * ((C X + C (C (-l)) * X) ^ d 0 * X ^ d 1) := by
    rw [phi, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    simp [gv]
  rw [hmon]
  have := W_mul (W_CC (MvPolynomial.coeff d F)) (W_mul (W_pow (W_gv0 l) (d 0)) (W_pow W_X (d 1)))
  exact W_mono (by omega) this

theorem exists_dir (U : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ l : ℝ, ∀ p ∈ U, ∀ q ∈ U, p 0 + l * p 1 = q 0 + l * q 1 → p = q := by
  classical
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset
    ((U ×ˢ U).image (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)))
  refine ⟨l, fun p hp q hq heq => ?_⟩
  by_contra hne
  have h1 : p 1 ≠ q 1 := by
    intro h1
    apply hne
    have h0 : p 0 = q 0 := by rw [h1] at heq; linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1
  apply hl
  rw [Finset.mem_image]
  refine ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
  have h2 : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
  simp only
  rw [div_eq_iff h2]
  linarith

theorem ev_C (t b : ℝ) (r : ℝ[X]) : ev t b (C r) = r.eval t := by
  simp [ev]

theorem bezout (F G : MvPolynomial (Fin 2) ℝ) (hF : Irreducible F) (hG : G ≠ 0)
    (U : Finset (EuclideanSpace ℝ (Fin 2)))
    (hU : ∀ p ∈ U, MvPolynomial.eval (fun j => p j) F = 0 ∧ MvPolynomial.eval (fun j => p j) G = 0)
    (hcard : F.totalDegree * G.totalDegree < U.card) : F ∣ G := by
  classical
  obtain ⟨l, hl⟩ := exists_dir U
  have hn : G.totalDegree ≠ 0 := by
    intro hn
    rw [hn, Nat.mul_zero] at hcard
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hn
    have h0 := (hU p hp).2
    rw [hc, MvPolynomial.eval_C] at h0
    rw [h0, map_zero] at hc
    exact hG hc
  set P := phi l F with hPdef
  set Q := phi l G with hQdef
  have WP : W F.totalDegree P := W_phi l F
  have WQ : W G.totalDegree Q := W_phi l G
  let T : Finset ℝ := U.image (fun p => p 0 + l * p 1)
  have hT : T.card = U.card := Finset.card_image_of_injOn (fun p hp q hq h => hl p hp q hq h)
  have hPev : ∀ p ∈ U, ev (p 0 + l * p 1) (p 1) P = 0 := by
    intro p hp
    rw [hPdef, ev_phi l (fun j => p j) F]
    exact (hU p hp).1
  have hQev : ∀ p ∈ U, ev (p 0 + l * p 1) (p 1) Q = 0 := by
    intro p hp
    rw [hQdef, ev_phi l (fun j => p j) G]
    exact (hU p hp).2
  have hle : F.totalDegree ≤ F.totalDegree * G.totalDegree :=
    Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)
  let e : MvPolynomial (Fin 2) ℝ ≃+* ℝ[X][X] :=
    RingEquiv.ofRingHom (phi l : MvPolynomial (Fin 2) ℝ →+* ℝ[X][X]) (psi l)
      (RingHom.ext (fun x => phi_psi l x)) (RingHom.ext (fun x => psi_phi l x))
  have hPirr : Irreducible P := (MulEquiv.irreducible_iff e).mpr hF
  have hP0 : P ≠ 0 := hPirr.ne_zero
  by_cases hdP : P.natDegree = 0
  · exfalso
    have hPC : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdP
    have hr0 : P.coeff 0 ≠ 0 := by
      intro h; rw [h, map_zero] at hPC; exact hP0 hPC
    have hrdeg : (P.coeff 0).natDegree ≤ F.totalDegree := by
      have := WP 0 hr0; omega
    apply hr0
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T
    · intro t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      have := hPev p hp
      rw [hPC, ev_C] at this
      exact this
    · omega
  · obtain ⟨p', q', -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (m := P.natDegree)
      (n := Q.natDegree) P Q le_rfl le_rfl (Or.inl hdP)
    have hR0 : resultant P Q P.natDegree Q.natDegree = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T
      · intro t ht
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
        have h1 := congrArg (ev (p 0 + l * p 1) (p 1)) hpq
        rw [map_add, map_mul, map_mul, hPev p hp, hQev p hp, ev_C] at h1
        simpa using h1.symm
      · have := res_natDegree_le P Q _ _ WP WQ
        have h2 : resultant P Q = resultant P Q P.natDegree Q.natDegree := rfl
        rw [h2] at this
        omega
    have hinj : Function.Injective (algebraMap ℝ[X] (FractionRing ℝ[X])) :=
      IsFractionRing.injective _ _
    have hres : resultant (P.map (algebraMap ℝ[X] (FractionRing ℝ[X])))
        (Q.map (algebraMap ℝ[X] (FractionRing ℝ[X]))) = 0 := by
      show resultant (P.map (algebraMap ℝ[X] (FractionRing ℝ[X])))
        (Q.map (algebraMap ℝ[X] (FractionRing ℝ[X])))
        (P.map (algebraMap ℝ[X] (FractionRing ℝ[X]))).natDegree
        (Q.map (algebraMap ℝ[X] (FractionRing ℝ[X]))).natDegree = 0
      rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
        resultant_map_map, hR0, map_zero]
    have hnc := (resultant_eq_zero_iff.mp hres).2
    have hprim : P.IsPrimitive := hPirr.isPrimitive hdP
    have hirrK : Irreducible (P.map (algebraMap ℝ[X] (FractionRing ℝ[X]))) :=
      (hprim.irreducible_iff_irreducible_map_fraction_map).mp hPirr
    have hdvdK := hirrK.dvd_iff_not_isCoprime.mpr hnc
    obtain ⟨S, hS⟩ := hprim.dvd_of_fraction_map_dvd_fraction_map hdvdK
    refine ⟨psi l S, ?_⟩
    have := congrArg (psi l) hS
    rw [map_mul, hPdef, hQdef, psi_phi, psi_phi] at this
    exact this

end BZ

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R2_H2_R1.H2 := by
  intro F G hF hG U hU hcard
  exact BZ.bezout F G hF hG U hU hcard
