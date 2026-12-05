import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3_H3_R1_H2_R1_H1_R1
import Mathlib
open MvPolynomial

namespace E101A

abbrev R1 := MvPolynomial (Fin 1) ℝ

lemma totalDegree_det_le {n : ℕ} (M : Matrix (Fin n) (Fin n) R1) (D : ℕ)
    (h : ∀ i j, (M i j).totalDegree ≤ D) : M.det.totalDegree ≤ n * D := by
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun σ _ => ?_
  have h1 : (∏ i, M (σ i) i).totalDegree ≤ n * D := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i : Fin n, (M (σ i) i).totalDegree ≤ ∑ i : Fin n, D :=
          Finset.sum_le_sum fun i _ => h _ _
      _ = n * D := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · simpa using h1
  · simpa using h1

lemma sylvester_entry (f g : Polynomial R1) (m n D : ℕ) (hf : ∀ i, (f.coeff i).totalDegree ≤ D)
    (hg : ∀ i, (g.coeff i).totalDegree ≤ D) (i j : Fin (m + n)) :
    (Polynomial.sylvester f g m n i j).totalDegree ≤ D := by
  rw [Polynomial.sylvester, Matrix.of_apply]
  induction j using Fin.addCases with
  | left j => rw [Fin.addCases_left]; split_ifs <;> simp [hg]
  | right j => rw [Fin.addCases_right]; split_ifs <;> simp [hf]

lemma coeff_deg (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) (hFd : F.totalDegree ≤ d) (i : ℕ) :
    ((finSuccEquiv ℝ 1 F).coeff i).totalDegree ≤ d := by
  by_cases h : (finSuccEquiv ℝ 1 F).coeff i = 0
  · simp [h]
  · have := totalDegree_coeff_finSuccEquiv_add_le F i h
    omega

lemma root_count (r : R1) (hr : r ≠ 0) (T : Finset ℝ)
    (hT : ∀ t ∈ T, eval (fun _ => t) r = 0) : T.card ≤ r.totalDegree := by
  by_contra hlt
  rw [not_le] at hlt
  apply hr
  refine eq_zero_of_eval_zero_at_prod_finset r (fun _ => T) (fun i => ?_) (fun x hx => ?_)
  · exact lt_of_le_of_lt (degreeOf_le_totalDegree r i) hlt
  · have : x = fun _ => x 0 := by
      funext i
      rw [Subsingleton.elim i 0]
    rw [this]
    exact hT _ (hx 0)

/-- there is a nonzero resultant-type polynomial in the second variable -/
lemma exists_elim (d : ℕ) (F Q : MvPolynomial (Fin 2) ℝ) (hF : Irreducible F)
    (hFd : F.totalDegree ≤ d) (hQd : Q.totalDegree ≤ d) (hFQ : ¬ F ∣ Q) :
    ∃ r : R1, r ≠ 0 ∧ r.totalDegree ≤ 2 * d * d + d ∧ ∀ (y : ℝ) (s : Fin 1 → ℝ),
      eval (Fin.cons y s : Fin 2 → ℝ) F = 0 → eval (Fin.cons y s : Fin 2 → ℝ) Q = 0 →
        eval s r = 0 := by
  set f := finSuccEquiv ℝ 1 F with hf
  set g := finSuccEquiv ℝ 1 Q with hg
  have hfirr : Irreducible f := (MulEquiv.irreducible_iff (finSuccEquiv ℝ 1).toMulEquiv).mpr hF
  have hfg : ¬ f ∣ g := fun h => hFQ ((map_dvd_iff (finSuccEquiv ℝ 1)).mp h)
  have hfc := coeff_deg d F hFd
  have hgc := coeff_deg d Q hQd
  have hfn : f.natDegree ≤ d := by
    rw [hf, natDegree_finSuccEquiv]; exact (degreeOf_le_totalDegree F 0).trans hFd
  have hgn : g.natDegree ≤ d := by
    rw [hg, natDegree_finSuccEquiv]; exact (degreeOf_le_totalDegree Q 0).trans hQd
  have hev : ∀ (P : MvPolynomial (Fin 2) ℝ) (y : ℝ) (s : Fin 1 → ℝ),
      eval (Fin.cons y s : Fin 2 → ℝ) P
        = Polynomial.eval y (Polynomial.map (eval s) (finSuccEquiv ℝ 1 P)) :=
    fun P y s => eval_eq_eval_mv_eval' s y P
  by_cases h0 : f.natDegree = 0
  · have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    refine ⟨f.coeff 0, ?_, ?_, ?_⟩
    · intro hc
      rw [hc, map_zero] at hfC
      exact hfirr.ne_zero hfC
    · have := hfc 0
      nlinarith [Nat.zero_le (2 * d * d)]
    · intro y s h1 _
      rw [hev, ← hf, hfC] at h1
      simpa using h1
  · obtain ⟨p, q, -, -, hpq⟩ :=
      Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl h0)
    refine ⟨Polynomial.resultant f g, ?_, ?_, ?_⟩
    · intro hr
      have hprim : f.IsPrimitive := hfirr.isPrimitive h0
      let K := FractionRing R1
      have hinj : Function.Injective (algebraMap R1 K) := IsFractionRing.injective R1 K
      have hres : Polynomial.resultant (f.map (algebraMap R1 K)) (g.map (algebraMap R1 K)) = 0 := by
        rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
          Polynomial.resultant_map_map, hr, map_zero]
      have hnc := (Polynomial.resultant_eq_zero_iff.mp hres).2
      have hirrK : Irreducible (f.map (algebraMap R1 K)) :=
        (hprim.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hfirr
      have hdvd : f.map (algebraMap R1 K) ∣ g.map (algebraMap R1 K) := by
        exact hirrK.dvd_iff_not_isCoprime.mpr hnc
      exact hfg (hprim.dvd_of_fraction_map_dvd_fraction_map hdvd)
    · have := totalDegree_det_le (Polynomial.sylvester f g f.natDegree g.natDegree) d
        (sylvester_entry f g _ _ d hfc hgc)
      have h2 : (f.natDegree + g.natDegree) * d ≤ 2 * d * d := by nlinarith
      exact (this.trans h2).trans (Nat.le_add_right _ _)
    · intro y s h1 h2
      rw [hev, ← hf] at h1
      rw [hev, ← hg] at h2
      have := congrArg (fun P => Polynomial.eval y (Polynomial.map (eval s) P)) hpq
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
        h1, h2, zero_mul, add_zero, Polynomial.map_C, Polynomial.eval_C] at this
      exact this.symm

abbrev P2 := EuclideanSpace ℝ (Fin 2)

lemma coord1 (d : ℕ) (F Q : MvPolynomial (Fin 2) ℝ) (hF : Irreducible F)
    (hFd : F.totalDegree ≤ d) (hQd : Q.totalDegree ≤ d) (hFQ : ¬ F ∣ Q) (S : Finset P2)
    (hS : ∀ p ∈ S, eval (fun i => p i) F = 0 ∧ eval (fun i => p i) Q = 0) :
    (S.image (fun p : P2 => p 1)).card ≤ 2 * d * d + d := by
  obtain ⟨r, hr, hrd, hrz⟩ := exists_elim d F Q hF hFd hQd hFQ
  refine (root_count r hr _ ?_).trans hrd
  intro t ht
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
  have hcons : (fun i => p i) = (Fin.cons (p 0) (fun _ => p 1) : Fin 2 → ℝ) := by
    funext i; fin_cases i <;> rfl
  have := hS p hp
  rw [hcons] at this
  exact hrz _ _ this.1 this.2

lemma coord0 (d : ℕ) (F Q : MvPolynomial (Fin 2) ℝ) (hF : Irreducible F)
    (hFd : F.totalDegree ≤ d) (hQd : Q.totalDegree ≤ d) (hFQ : ¬ F ∣ Q) (S : Finset P2)
    (hS : ∀ p ∈ S, eval (fun i => p i) F = 0 ∧ eval (fun i => p i) Q = 0) :
    (S.image (fun p : P2 => p 0)).card ≤ 2 * d * d + d := by
  let e := renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)
  have hF' : Irreducible (e F) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hF
  have hFQ' : ¬ e F ∣ e Q := fun h => hFQ ((map_dvd_iff e).mp h)
  have hd1 : (e F).totalDegree ≤ d := (totalDegree_rename_le _ F).trans hFd
  have hd2 : (e Q).totalDegree ≤ d := (totalDegree_rename_le _ Q).trans hQd
  obtain ⟨r, hr, hrd, hrz⟩ := exists_elim d (e F) (e Q) hF' hd1 hd2 hFQ'
  refine (root_count r hr _ ?_).trans hrd
  intro t ht
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
  have key : ∀ P : MvPolynomial (Fin 2) ℝ,
      eval (Fin.cons (p 1) (fun _ => p 0) : Fin 2 → ℝ) (e P) = eval (fun i => p i) P := by
    intro P
    show eval _ (rename _ P) = _
    rw [eval_rename]
    have hc : ((Fin.cons (p 1) fun _ => p 0) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) : Fin 2 → ℝ)
        = fun i => p i := by
      funext i
      fin_cases i <;> simp
    rw [hc]
  exact hrz (p 1) (fun _ => p 0) (by rw [key]; exact (hS p hp).1) (by rw [key]; exact (hS p hp).2)

lemma points_bound (d : ℕ) (F Q : MvPolynomial (Fin 2) ℝ) (hF : Irreducible F)
    (hFd : F.totalDegree ≤ d) (hQd : Q.totalDegree ≤ d) (hFQ : ¬ F ∣ Q) (S : Finset P2)
    (hS : ∀ p ∈ S, eval (fun i => p i) F = 0 ∧ eval (fun i => p i) Q = 0) :
    S.card ≤ (2 * d * d + d) * (2 * d * d + d) := by
  have h0 := coord0 d F Q hF hFd hQd hFQ S hS
  have h1 := coord1 d F Q hF hFd hQd hFQ S hS
  calc S.card ≤ ((S.image (fun p : P2 => p 0)) ×ˢ (S.image (fun p : P2 => p 1))).card := by
        refine Finset.card_le_card_of_injOn (fun p => (p 0, p 1)) ?_ ?_
        · intro p hp
          exact Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩)
        · intro p _ q _ h
          simp only [Prod.mk.injEq] at h
          ext i
          fin_cases i
          exacts [h.1, h.2]
    _ = (S.image (fun p : P2 => p 0)).card * (S.image (fun p : P2 => p 1)).card :=
        Finset.card_product _ _
    _ ≤ _ := Nat.mul_le_mul h0 h1

lemma re_im (G : MvPolynomial (Fin 2) ℂ) : ∃ G1 G2 : MvPolynomial (Fin 2) ℝ,
    G1.totalDegree ≤ G.totalDegree ∧ G2.totalDegree ≤ G.totalDegree ∧
    map (algebraMap ℝ ℂ) G1 + C Complex.I * map (algebraMap ℝ ℂ) G2 = G := by
  refine ⟨∑ m ∈ G.support, monomial m (G.coeff m).re, ∑ m ∈ G.support, monomial m (G.coeff m).im,
    ?_, ?_, ?_⟩
  · refine totalDegree_finsetSum_le fun m hm => ?_
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hm)
  · refine totalDegree_finsetSum_le fun m hm => ?_
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hm)
  · rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    conv_rhs => rw [← support_sum_monomial_coeff G]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_monomial, map_monomial, C_mul_monomial, ← map_add]
    congr 1
    simp only [Complex.coe_algebraMap]
    rw [mul_comm]
    exact Complex.re_add_im _

lemma totalDegree_map_eq (P : MvPolynomial (Fin 2) ℝ) :
    (map (algebraMap ℝ ℂ) P).totalDegree = P.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective _ (algebraMap ℝ ℂ).injective]

lemma eval_real (P : MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    eval (fun i => (x i : ℂ)) (map (algebraMap ℝ ℂ) P) = ((eval x P : ℝ) : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma side (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) (hF : Irreducible F) (hFd : F.totalDegree ≤ d)
    (G H : MvPolynomial (Fin 2) ℂ) (hGH : map (algebraMap ℝ ℂ) F = G * H) (hH : ¬ IsUnit H)
    (S : Finset P2)
    (hS : ∀ p ∈ S, eval (fun i => p i) F = 0 ∧ eval (fun i => ((p i : ℝ) : ℂ)) G = 0) :
    S.card ≤ (2 * d * d + d) * (2 * d * d + d) := by
  have hinj : Function.Injective (map (σ := Fin 2) (algebraMap ℝ ℂ)) :=
    map_injective _ (algebraMap ℝ ℂ).injective
  have hmF : map (algebraMap ℝ ℂ) F ≠ 0 := by
    intro h
    exact hF.ne_zero (hinj (by rw [h, map_zero]))
  have hG0 : G ≠ 0 := by rintro rfl; exact hmF (by rw [hGH, zero_mul])
  have hH0 : H ≠ 0 := by rintro rfl; exact hmF (by rw [hGH, mul_zero])
  have hGd : G.totalDegree ≤ d := by
    have h1 := totalDegree_mul_of_isDomain hG0 hH0
    have h2 := totalDegree_map_eq F
    rw [hGH] at h2
    omega
  obtain ⟨G1, G2, hd1, hd2, hG12⟩ := re_im G
  have hnot : ¬ (F ∣ G1 ∧ F ∣ G2) := by
    rintro ⟨⟨K1, hK1⟩, ⟨K2, hK2⟩⟩
    apply hH
    have hG' : G = map (algebraMap ℝ ℂ) F *
        (map (algebraMap ℝ ℂ) K1 + C Complex.I * map (algebraMap ℝ ℂ) K2) := by
      rw [← hG12, hK1, hK2, map_mul, map_mul]; ring
    have h1 : map (algebraMap ℝ ℂ) F * ((map (algebraMap ℝ ℂ) K1 +
        C Complex.I * map (algebraMap ℝ ℂ) K2) * H) = map (algebraMap ℝ ℂ) F * 1 := by
      rw [mul_one, ← mul_assoc, ← hG', ← hGH]
    exact IsUnit.of_mul_eq_one_right _ (mul_left_cancel₀ hmF h1)
  have hz : ∀ p ∈ S, eval (fun i => p i) G1 = 0 ∧ eval (fun i => p i) G2 = 0 := by
    intro p hp
    have h := (hS p hp).2
    rw [← hG12, map_add, map_mul, eval_real, eval_real, eval_C] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    exact ⟨hre, him⟩
  by_cases h1 : F ∣ G1
  · have h2 : ¬ F ∣ G2 := fun h => hnot ⟨h1, h⟩
    exact points_bound d F G2 hF hFd (hd2.trans hGd) h2 S fun p hp => ⟨(hS p hp).1, (hz p hp).2⟩
  · exact points_bound d F G1 hF hFd (hd1.trans hGd) h1 S fun p hp => ⟨(hS p hp).1, (hz p hp).1⟩

theorem main_bound (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) (hF : Irreducible F)
    (hFd : F.totalDegree ≤ d) (hred : ¬ Irreducible (map (algebraMap ℝ ℂ) F)) (S : Finset P2)
    (hS : ∀ p ∈ S, eval (fun i => p i) F = 0) :
    S.card ≤ 2 * ((2 * d * d + d) * (2 * d * d + d)) := by
  classical
  have hinj : Function.Injective (map (σ := Fin 2) (algebraMap ℝ ℂ)) :=
    map_injective _ (algebraMap ℝ ℂ).injective
  have hmF : map (algebraMap ℝ ℂ) F ≠ 0 := by
    intro h
    exact hF.ne_zero (hinj (by rw [h, map_zero]))
  have hnu : ¬ IsUnit (map (algebraMap ℝ ℂ) F) := by
    intro hu
    obtain ⟨V, hV⟩ := hu.exists_right_inv
    have hV0 : V ≠ 0 := by rintro rfl; simp at hV
    have h1 := totalDegree_mul_of_isDomain hmF hV0
    rw [hV, totalDegree_one] at h1
    have h2 := totalDegree_map_eq F
    have h3 : F.totalDegree = 0 := by omega
    have h4 := (totalDegree_eq_zero_iff_eq_C).mp h3
    apply hF.not_isUnit
    rw [h4]
    have hc : F.coeff 0 ≠ 0 := by
      intro hc
      apply hF.ne_zero
      rw [h4, hc, map_zero]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  have hex : ∃ G H, map (algebraMap ℝ ℂ) F = G * H ∧ ¬ IsUnit G ∧ ¬ IsUnit H := by
    by_contra hcon
    apply hred
    refine irreducible_iff.mpr ⟨hnu, fun a b hab => ?_⟩
    by_contra h
    exact hcon ⟨a, b, hab, (not_or.mp h).1, (not_or.mp h).2⟩
  obtain ⟨G, H, hGH, hG, hH⟩ := hex
  have hsplit : ∀ p ∈ S, eval (fun i => ((p i : ℝ) : ℂ)) G = 0 ∨
      eval (fun i => ((p i : ℝ) : ℂ)) H = 0 := by
    intro p hp
    have h := eval_real F (fun i => p i)
    rw [hS p hp, hGH, map_mul] at h
    simpa using h
  have hGs := side d F hF hFd G H hGH hH
    (S.filter fun p => eval (fun i => ((p i : ℝ) : ℂ)) G = 0) (by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact ⟨hS p hp.1, hp.2⟩)
  have hHs := side d F hF hFd H G (by rw [hGH, mul_comm]) hG
    (S.filter fun p => eval (fun i => ((p i : ℝ) : ℂ)) H = 0) (by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact ⟨hS p hp.1, hp.2⟩)
  have hsub : S ⊆ (S.filter fun p => eval (fun i => ((p i : ℝ) : ℂ)) G = 0) ∪
      (S.filter fun p => eval (fun i => ((p i : ℝ) : ℂ)) H = 0) := by
    intro p hp
    rcases hsplit p hp with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (S.filter fun p => eval (fun i => ((p i : ℝ) : ℂ)) G = 0)
    (S.filter fun p => eval (fun i => ((p i : ℝ) : ℂ)) H = 0)
  omega

end E101A

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3_H3_R1_H2_R1_H1_R1.H2 := by
  intro d
  exact ⟨2 * ((2 * d * d + d) * (2 * d * d + d)), fun F hF hFd hred S hS =>
    E101A.main_bound d F hF hFd hred S hS⟩
