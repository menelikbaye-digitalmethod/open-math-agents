import OMAStatements.S_mo_454486
import Mathlib

open MvPolynomial

private theorem tdeg_le {R : Type*} [CommSemiring R] {n : ℕ} (p : MvPolynomial (Fin n) R) (B : ℕ)
    (h : ∀ m ∈ p.support, m.degree ≤ B) : p.totalDegree ≤ B :=
  Finset.sup_le h

private theorem tdeg_pderiv_le {R : Type*} [CommSemiring R] {n : ℕ} (i : Fin n)
    (q : MvPolynomial (Fin n) R) : (pderiv i q).totalDegree ≤ q.totalDegree := by
  apply tdeg_le
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have h1 : m + Finsupp.single i 1 ∈ q.support := by
    rw [mem_support_iff]; intro h; rw [h, zero_mul] at hm; exact hm rfl
  have := le_totalDegree h1
  change (m + Finsupp.single i 1).degree ≤ _ at this
  rw [map_add, Finsupp.degree_single] at this
  omega

private theorem pderiv_eq_zero_of_dvd {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (i : Fin n)
    (p : MvPolynomial (Fin n) R) (hp : p ≠ 0) (h : p ∣ pderiv i p) : pderiv i p = 0 := by
  by_contra hne
  obtain ⟨k, hk⟩ := h
  have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hne hk
  have h1 : degreeOf i p ≤ degreeOf i (pderiv i p) := by
    rw [hk, degreeOf_mul_eq hp hk0]; omega
  have key : ∀ m ∈ (pderiv i p).support, m i < degreeOf i p := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have h1 : m + Finsupp.single i 1 ∈ p.support := by
      rw [mem_support_iff]; intro h; rw [h, zero_mul] at hm; exact hm rfl
    have := monomial_le_degreeOf i h1
    simp at this; omega
  obtain ⟨m, hm0⟩ := exists_coeff_ne_zero hne
  have hm : m ∈ (pderiv i p).support := mem_support_iff.2 hm0
  have h2 : degreeOf i (pderiv i p) < degreeOf i p := by
    rw [degreeOf_lt_iff (by have := key m hm; omega)]
    exact key
  omega

private theorem eq_C_of_pderiv {n : ℕ} (p : MvPolynomial (Fin n) ℚ)
    (h : ∀ i, pderiv i p = 0) : p = C (coeff 0 p) := by
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hcon; push Not at hcon
      exact hm (Finsupp.ext fun i => (hcon i).symm)
    have hm' : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := by
      ext j; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs with hij <;> [subst hij; skip] <;> omega
    have := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
    rw [h i, coeff_zero, ← hm'] at this
    have hne : ((m - Finsupp.single i 1 : Fin n →₀ ℕ) i : ℚ) + 1 ≠ 0 := by positivity
    exact (mul_eq_zero.1 this.symm).resolve_right hne

private theorem claim {n : ℕ} (A : MvPolynomial (Fin n) ℚ) (G : MvPolynomial (Fin n) ℚ) :
    Squarefree G → (∀ p, Prime p → p ∣ G → p ∣ A) → G ∣ A := by
  refine UniqueFactorizationMonoid.induction_on_prime G ?_ ?_ ?_
  · intro h; exact absurd h not_squarefree_zero
  · intro x hx _ _; exact hx.dvd
  · intro a p _ hp ih hsq hpr
    have hpa : ¬ p ∣ a := by
      rintro ⟨k, rfl⟩
      exact hp.not_unit (hsq p ⟨k, by ring⟩)
    obtain ⟨k, hk⟩ := ih hsq.of_mul_right (fun q hq hqa => hpr q hq (dvd_mul_of_dvd_right hqa p))
    have : p ∣ a * k := hk ▸ hpr p hp (dvd_mul_right p a)
    obtain ⟨k', rfl⟩ := (hp.dvd_or_dvd this).resolve_left hpa
    exact ⟨k', by rw [hk]; ring⟩

private theorem lemA {n : ℕ} (F A : MvPolynomial (Fin n) ℚ) (Q : Fin n → MvPolynomial (Fin n) ℚ)
    (hF : Squarefree F) (hA : ∀ i, A * pderiv i F = Q i * F) : F ∣ A := by
  by_contra hFA
  obtain ⟨p, hp, hpF, hpA⟩ : ∃ p, Prime p ∧ p ∣ F ∧ ¬ p ∣ A := by
    by_contra hcon; push Not at hcon; exact hFA (claim A F hF hcon)
  obtain ⟨h, rfl⟩ := hpF
  have hph : ¬ p ∣ h := by rintro ⟨k, rfl⟩; exact hp.not_unit (hF p ⟨k, by ring⟩)
  have hder : ∀ i, pderiv i p = 0 := by
    intro i
    apply pderiv_eq_zero_of_dvd i p hp.ne_zero
    have h1 : p ∣ A * pderiv i (p * h) := by
      rw [hA i]; exact dvd_mul_of_dvd_right (dvd_mul_right p h) _
    have h2 : p ∣ pderiv i (p * h) := (hp.dvd_or_dvd h1).resolve_left hpA
    rw [pderiv_mul] at h2
    have h3 : p ∣ pderiv i p * h := by
      have := dvd_sub h2 (dvd_mul_right p (pderiv i h))
      simpa using this
    exact (hp.dvd_or_dvd h3).resolve_right hph
  have hC := eq_C_of_pderiv p hder
  apply hp.not_unit
  rw [hC]
  have : coeff 0 p ≠ 0 := by intro h0; rw [h0, C_0] at hC; exact hp.ne_zero hC
  exact (isUnit_iff_ne_zero.2 this).map C

private theorem lemD {K : Type*} [Field K] {n : ℕ} (G : MvPolynomial (Fin n) K) (hG : G ≠ 0)
    (hns : ¬ Squarefree G) :
    ∃ (A : MvPolynomial (Fin n) K) (Q : Fin n → MvPolynomial (Fin n) K), A ≠ 0 ∧
      A.totalDegree < G.totalDegree ∧ (∀ i, (Q i).totalDegree ≤ G.totalDegree) ∧
      ∀ i, A * pderiv i G = Q i * G := by
  unfold Squarefree at hns; push Not at hns
  obtain ⟨d, ⟨h, hh⟩, hd⟩ := hns
  have hd0 : d ≠ 0 := by rintro rfl; simp at hh; exact hG hh
  have hh0 : h ≠ 0 := by rintro rfl; simp at hh; exact hG hh
  have e1 : G.totalDegree = d.totalDegree + d.totalDegree + h.totalDegree := by
    rw [hh, totalDegree_mul_of_isDomain (mul_ne_zero hd0 hd0) hh0,
      totalDegree_mul_of_isDomain hd0 hd0]
  refine ⟨d * h, fun i => pderiv i (d * h) + h * pderiv i d, mul_ne_zero hd0 hh0, ?_, ?_, ?_⟩
  · have hdeg : 1 ≤ d.totalDegree := by
      by_contra h0; push Not at h0
      have h00 : d.totalDegree = 0 := by omega
      rw [totalDegree_eq_zero_iff_eq_C] at h00
      apply hd; rw [h00]
      have : coeff 0 d ≠ 0 := by intro h0; rw [h0, C_0] at h00; exact hd0 h00
      exact (isUnit_iff_ne_zero.2 this).map C
    rw [totalDegree_mul_of_isDomain hd0 hh0]; omega
  · intro i
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (tdeg_pderiv_le i _).trans ?_
      refine (totalDegree_mul _ _).trans ?_; omega
    · refine (totalDegree_mul _ _).trans ?_
      have := tdeg_pderiv_le i d; omega
  · intro i
    rw [hh]; simp only [pderiv_mul]; ring

private theorem coeff_sumS {R : Type*} [CommSemiring R] {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (w : S → R) (m : Fin n →₀ ℕ) :
    coeff m (∑ a : S, w a • monomial a.1 (1:R)) = if h : m ∈ S then w ⟨m, h⟩ else 0 := by
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨m, h⟩]
    · simp
    · intro a ha; rw [if_neg]; intro h'; exact ha (Subtype.ext h')
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]; intro h'; exact h (h' ▸ a.2)

private theorem sumS_eq {R : Type*} [CommSemiring R] {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (p : MvPolynomial (Fin n) R) (hS : p.support ⊆ S) :
    ∑ a : S, coeff a.1 p • monomial a.1 (1:R) = p := by
  ext m
  rw [coeff_sumS]
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 fun hm => h (hS hm)).symm

private theorem key_mulVec {K : Type*} [CommRing K] {n : ℕ} (F : MvPolynomial (Fin n) ℤ)
    (SA SQ SR : Finset (Fin n →₀ ℕ)) (M : Matrix (Fin n × SR) (SA ⊕ (Fin n × SQ)) ℤ)
    (hM : ∀ r c, M r c = Sum.elim (fun a : SA => coeff r.2.1 (monomial a.1 1 * pderiv r.1 F))
      (fun jb : Fin n × SQ => if jb.1 = r.1 then -coeff r.2.1 (monomial jb.2.1 1 * F) else 0) c)
    (v : SA ⊕ (Fin n × SQ) → K) (r : Fin n × SR) :
    (Matrix.mulVec (M.map (Int.castRingHom K)) v) r = coeff r.2.1
      ((∑ a : SA, v (Sum.inl a) • monomial a.1 (1:K)) * pderiv r.1 (map (Int.castRingHom K) F)
        - (∑ b : SQ, v (Sum.inr (r.1, b)) • monomial b.1 (1:K)) * map (Int.castRingHom K) F) := by
  have e1 : ∀ (m c : Fin n →₀ ℕ) (G : MvPolynomial (Fin n) ℤ),
      coeff m (monomial c (1:K) * map (Int.castRingHom K) G)
        = Int.castRingHom K (coeff m (monomial c 1 * G)) := by
    intro m c G
    rw [← coeff_map, map_mul, map_monomial, RingHom.map_one]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hM, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Fintype.sum_prod_type]
  rw [sub_eq_add_neg, coeff_add, coeff_neg, Finset.sum_mul, Finset.sum_mul, coeff_sum, coeff_sum,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_mul_assoc, coeff_smul, smul_eq_mul, pderiv_map, e1, mul_comm]
  · rw [Finset.sum_eq_single r.1]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [if_pos rfl, smul_mul_assoc, coeff_smul, smul_eq_mul, e1, map_neg]; ring
    · intro j _ hj
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg hj, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem OMA.solution : type_of% @OMA.S_mo_454486.main := by
  intro n F hsq
  set D := F.totalDegree with hD
  have hfA : Set.Finite {c : Fin n →₀ ℕ | c.degree < D} :=
    (Finsupp.finite_of_degree_le D).subset fun c (hc : c.degree < D) => show c.degree ≤ D from le_of_lt hc
  obtain ⟨SA, hSA⟩ : ∃ S : Finset (Fin n →₀ ℕ), ∀ c, c ∈ S ↔ c.degree < D :=
    ⟨hfA.toFinset, fun c => hfA.mem_toFinset⟩
  obtain ⟨SQ, hSQ⟩ : ∃ S : Finset (Fin n →₀ ℕ), ∀ c, c ∈ S ↔ c.degree ≤ D :=
    ⟨(Finsupp.finite_of_degree_le D).toFinset, fun c => (Finsupp.finite_of_degree_le D).mem_toFinset⟩
  obtain ⟨SR, hSR⟩ : ∃ S : Finset (Fin n →₀ ℕ), ∀ c, c ∈ S ↔ c.degree ≤ 2 * D :=
    ⟨(Finsupp.finite_of_degree_le (2 * D)).toFinset,
      fun c => (Finsupp.finite_of_degree_le (2 * D)).mem_toFinset⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n × SR) (SA ⊕ (Fin n × SQ)) ℤ, ∀ r c, M r c =
      Sum.elim (fun a : SA => coeff r.2.1 (monomial a.1 1 * pderiv r.1 F))
        (fun jb : Fin n × SQ => if jb.1 = r.1 then -coeff r.2.1 (monomial jb.2.1 1 * F) else 0) c :=
    ⟨fun r c => _, fun _ _ => rfl⟩
  have hdegl : ∀ (K : Type) [CommRing K], (map (Int.castRingHom K) F).totalDegree ≤ D :=
    fun K _ => Finset.sup_mono (support_map_subset _ _)
  have hdegQ : (map (Int.castRingHom ℚ) F).totalDegree = D := by
    unfold totalDegree
    rw [support_map_of_injective _ (fun a b h => by simpa using h), hD]
    rfl
  have hFQ0 : map (Int.castRingHom ℚ) F ≠ 0 := hsq.ne_zero
  have hinj : ∀ v : SA ⊕ (Fin n × SQ) → ℚ, Matrix.mulVec (M.map (Int.castRingHom ℚ)) v = 0 → v = 0 := by
    intro v hv
    set PA := ∑ a : SA, v (Sum.inl a) • monomial a.1 (1:ℚ) with hPA
    set PQ := fun j => ∑ b : SQ, v (Sum.inr (j, b)) • monomial b.1 (1:ℚ) with hPQ
    have hPAs : ∀ m ∈ PA.support, m.degree < D := by
      intro m hm
      rw [mem_support_iff, hPA, coeff_sumS] at hm
      split_ifs at hm with h
      · exact (hSA m).1 h
      · exact absurd rfl hm
    have hPQs : ∀ j, ∀ m ∈ (PQ j).support, m.degree ≤ D := by
      intro j m hm
      rw [mem_support_iff, hPQ, coeff_sumS] at hm
      split_ifs at hm with h
      · exact (hSQ m).1 h
      · exact absurd rfl hm
    have hrel : ∀ i, PA * pderiv i (map (Int.castRingHom ℚ) F) = PQ i * map (Int.castRingHom ℚ) F := by
      intro i
      rw [← sub_eq_zero]
      ext m
      rw [coeff_zero]
      by_cases hm : m ∈ SR
      · have := congrFun hv (i, ⟨m, hm⟩)
        rw [key_mulVec F SA SQ SR M hM] at this
        exact this
      · apply coeff_eq_zero_of_totalDegree_lt
        have hm' : 2 * D < m.degree := by rw [hSR] at hm; omega
        refine lt_of_le_of_lt ?_ hm'
        refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · refine (totalDegree_mul _ _).trans ?_
          have h1 := tdeg_le PA D fun m hm => le_of_lt (hPAs m hm)
          have h2 := tdeg_pderiv_le i (map (Int.castRingHom ℚ) F)
          omega
        · refine (totalDegree_mul _ _).trans ?_
          have h1 := tdeg_le (PQ i) D (hPQs i)
          omega
    have hPA0 : PA = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := lemA _ PA PQ hsq hrel
      have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hne hk
      have h1 : D ≤ PA.totalDegree := by
        rw [hk, totalDegree_mul_of_isDomain hFQ0 hk0, hdegQ]; omega
      have h2 : PA.totalDegree < D := by
        obtain ⟨m, hm⟩ := exists_coeff_ne_zero hne
        have hD0 : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (hPAs m (mem_support_iff.2 hm))
        exact (Finset.sup_lt_iff hD0).2 hPAs
      omega
    have hPQ0 : ∀ j, PQ j = 0 := by
      intro j
      have := hrel j
      rw [hPA0, zero_mul] at this
      exact (mul_eq_zero.1 this.symm).resolve_right hFQ0
    funext c
    rcases c with a | ⟨j, b⟩
    · have := congrArg (coeff a.1) hPA0
      rw [hPA, coeff_sumS, dif_pos a.2] at this
      simpa using this
    · have := congrArg (coeff b.1) (hPQ0 j)
      rw [hPQ, coeff_sumS, dif_pos b.2] at this
      simpa using this
  have hN : (M.transpose * M).det ≠ 0 := by
    intro h0
    have hdet : ((M.map (Int.castRingHom ℚ)).transpose * M.map (Int.castRingHom ℚ)).det = 0 := by
      rw [← Matrix.transpose_map, ← Matrix.map_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
        h0, map_zero]
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    apply hv0
    apply hinj
    have e : (Matrix.mulVec (M.map (Int.castRingHom ℚ)) v) ⬝ᵥ (Matrix.mulVec (M.map (Int.castRingHom ℚ)) v)
        = v ⬝ᵥ (Matrix.mulVec ((M.map (Int.castRingHom ℚ)).transpose * M.map (Int.castRingHom ℚ)) v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v (M.map (Int.castRingHom ℚ)).transpose,
        Matrix.vecMul_transpose]
    rw [hv, dotProduct_zero] at e
    exact dotProduct_self_eq_zero.1 e
  have hF0 : F ≠ 0 := by rintro rfl; exact hFQ0 (map_zero _)
  obtain ⟨m0, hm0⟩ := exists_coeff_ne_zero hF0
  refine ⟨(M.transpose * M).det.natAbs + (coeff m0 F).natAbs, fun ℓ hℓ hL => ?_⟩
  have := Fact.mk hℓ
  have cast_ne : ∀ z : ℤ, z ≠ 0 → z.natAbs < ℓ → (z : ZMod ℓ) ≠ 0 := by
    intro z hz hlt h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have h2 := Int.natAbs_dvd_natAbs.2 h
    simp only [Int.natAbs_natCast] at h2
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hz) h2
    omega
  have hFl0 : map (Int.castRingHom (ZMod ℓ)) F ≠ 0 := by
    intro h
    apply cast_ne _ hm0 (by omega)
    have := congrArg (coeff m0) h
    rw [coeff_map, coeff_zero] at this
    simpa using this
  by_contra hns
  obtain ⟨A, Q, hA0, hAdeg, hQdeg, hAQ⟩ := lemD _ hFl0 hns
  have hdl := hdegl (ZMod ℓ)
  have hAs : A.support ⊆ SA := by
    intro m hm
    have := le_totalDegree hm
    exact (hSA m).2 (lt_of_le_of_lt this (lt_of_lt_of_le hAdeg hdl))
  have hQs : ∀ j, (Q j).support ⊆ SQ := by
    intro j m hm
    have := le_totalDegree hm
    exact (hSQ m).2 (le_trans this (le_trans (hQdeg j) hdl))
  set v : SA ⊕ (Fin n × SQ) → ZMod ℓ :=
    Sum.elim (fun a => coeff a.1 A) (fun jb => coeff jb.2.1 (Q jb.1)) with hvdef
  have hv : Matrix.mulVec (M.map (Int.castRingHom (ZMod ℓ))) v = 0 := by
    funext r
    rw [key_mulVec F SA SQ SR M hM]
    simp only [hvdef, Sum.elim_inl, Sum.elim_inr]
    rw [sumS_eq _ _ hAs, sumS_eq _ _ (hQs r.1), hAQ, sub_self, coeff_zero]
    rfl
  have hv0 : v ≠ 0 := by
    obtain ⟨m, hm⟩ := exists_coeff_ne_zero hA0
    intro h
    apply hm
    have := congrFun h (Sum.inl ⟨m, hAs (mem_support_iff.2 hm)⟩)
    simpa [hvdef] using this
  have hdet : ((M.map (Int.castRingHom (ZMod ℓ))).transpose * M.map (Int.castRingHom (ZMod ℓ))).det
      = 0 := Matrix.exists_mulVec_eq_zero_iff.1
        ⟨v, hv0, by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]⟩
  apply cast_ne _ hN (by omega)
  rw [← hdet, ← Matrix.transpose_map, ← Matrix.map_mul, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det]
  rfl
