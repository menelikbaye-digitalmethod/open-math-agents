import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2_H3_R1
import Mathlib

/-!
When a real irreducible component splits over the complex numbers,
its real-point set is bounded in terms of degree. The remaining cases
are the two-distinct-curve case and the three-distinct-curve case.

The Bézout and split-curve arguments are adapted from @Denyven's accepted
#60843 and give the same degree bound. Their Bézout argument credits
@ubuwaits (#30234). The split case was isolated by @proxical in #54860,
following notes #251193 and #254477. We also use the secant count from #54860.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

private theorem card_common_zeros_le (S : Finset ℝ²) (F G : MvPolynomial (Fin 2) ℝ)
    (hF : F ≠ 0) (hG : G ≠ 0) (hrel : IsRelPrime F G)
    (hzF : ∀ p ∈ S, eval (fun i => p i) F = 0)
    (hzG : ∀ p ∈ S, eval (fun i => p i) G = 0) :
    S.card ≤ F.totalDegree * G.totalDegree := by
  classical
  let Poly := MvPolynomial (Fin 2) ℝ

  let V (n : ℕ) := restrictTotalDegree (Fin 2) ℝ n

  have exponent_sum (m : Fin 2 →₀ ℕ) :
      (m.sum fun _ e => e) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

  let exponentEquiv (t : ℕ) :
      {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ t} ≃
        (Σ k : Fin (t+1), Fin (k.val+1)) := {
    toFun m :=
      ⟨⟨m.val 0 + m.val 1, by have := m.property; rw [exponent_sum] at this; omega⟩,
       ⟨m.val 0, by dsimp; omega⟩⟩
    invFun p :=
      ⟨Finsupp.equivFunOnFinite.symm ![p.2.val,p.1.val-p.2.val], by
        rw [exponent_sum]
        change p.2.val + (p.1.val - p.2.val) ≤ t
        have := p.2.isLt
        have := p.1.isLt
        omega⟩
    left_inv m := by
      apply Subtype.ext
      ext i
      fin_cases i
      · rfl
      · change m.val 0 + m.val 1 - m.val 0 = m.val 1
        omega
    right_inv p := by
      rcases p with ⟨⟨k,hk⟩,⟨j,hj⟩⟩
      change j < k+1 at hj
      have he : j + (k-j) = k := by omega
      apply Sigma.ext
      · exact Fin.ext he
      · exact (Fin.heq_ext_iff (congrArg (· + 1) he)).2 rfl
    }

  have twice_dimension (t : ℕ) :
      2 * Module.finrank ℝ (V t) = (t+1)*(t+2) := by
    classical
    change 2 * Module.finrank ℝ (restrictSupport ℝ {m : Fin 2 →₀ ℕ | (m.sum fun _ e => e) ≤ t}) = _
    rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _)]
    change 2 * Nat.card {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ t} = _
    rw [Nat.card_congr (exponentEquiv t), Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    induction t with
    | zero => decide
    | succ t ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last]
      nlinarith only [ih]

  have pair_indicator {p q : ℝ²} (hne : p ≠ q) :
      ∃ F : Poly, eval (fun i => p i) F = 1 ∧ eval (fun i => q i) F = 0 := by
    obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := by
      by_contra! h
      exact hne (by ext i; exact h i)
    exact ⟨C ((p i-q i)⁻¹) * (X i - C (q i)), by simp [sub_ne_zero.mpr hi], by simp⟩

  have indicator (S : Finset ℝ²) (p : S) :
      ∃ F : Poly, ∀ q : S, eval (fun i => q.val i) F = if p = q then 1 else 0 := by
    classical
    have factors (q : {q : S // q ≠ p}) :=
      pair_indicator (p := p.val) (q := q.val.val) (fun h => q.property (Subtype.ext h.symm))
    let L := fun q => (factors q).choose
    refine ⟨∏ q, L q, ?_⟩
    intro q
    rw [map_prod]
    by_cases he : p = q
    · subst q
      simp [show ∀ q, eval (fun i => p.val i) (L q) = 1 from fun q => (factors q).choose_spec.1]
    · rw [if_neg he]
      let j : {r : S // r ≠ p} := ⟨q, Ne.symm he⟩
      have hz : eval (fun i => q.val i) (L j) = 0 := (factors j).choose_spec.2
      exact Finset.prod_eq_zero (f := fun r => eval (fun i => q.val i) (L r)) (Finset.mem_univ j) hz

  let evaluation (S : Finset ℝ²) (n : ℕ) : V n →ₗ[ℝ] (S → ℝ) :=
    LinearMap.pi (fun p => (aeval (fun i => p.val i) : Poly →ₐ[ℝ] ℝ).toLinearMap.comp (V n).subtype)

  have interpolation (S : Finset ℝ²) :
      ∃ k : ℕ, ∀ n : ℕ, k ≤ n → Function.Surjective (evaluation S n) := by
    classical
    choose Q hQ using indicator S
    refine ⟨Finset.univ.sup (fun p => (Q p).totalDegree),?_⟩
    intro n hn f
    let P (p : S) : V n := ⟨Q p, (mem_restrictTotalDegree _ _ _).mpr
      ((Finset.le_sup (f := fun p => (Q p).totalDegree) (Finset.mem_univ p)).trans hn)⟩
    have hP (p q : S) : evaluation S n (P p) q = if p = q then 1 else 0 := hQ p q
    refine ⟨∑ p : S, f p • P p, ?_⟩
    ext q
    simp [map_sum,Finset.sum_apply,hP]

  let multiples (F : Poly) (s n : ℕ) (h : F.totalDegree + s ≤ n) : V s →ₗ[ℝ] V n :=
    (((Algebra.lmul ℝ Poly) F).comp (V s).subtype).codRestrict (V n) (fun Q =>
      (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul F Q.val).trans
        ((Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).mp Q.property) _).trans h)))

  have multiples_injective (F : Poly) (hF : F ≠ 0) (s n : ℕ) (h : F.totalDegree + s ≤ n) :
      Function.Injective (multiples F s n h) := by
    intro A B he
    exact Subtype.ext (mul_left_cancel₀ hF (congrArg Subtype.val he))

  have multiples_vanish (S : Finset ℝ²) (F : Poly)
      (hzero : ∀ p ∈ S, eval (fun i => p i) F = 0)
      (s n : ℕ) (h : F.totalDegree + s ≤ n) :
      LinearMap.range (multiples F s n h) ≤ LinearMap.ker (evaluation S n) := by
    rintro _ ⟨Q,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext p
    change eval (fun i => p.val i) (F * Q.val) = 0
    simp [hzero p p.property]
  obtain ⟨k,hk⟩ := interpolation S
  let d := F.totalDegree
  let e := G.totalDegree
  let t := d+e+k
  have hp : (F*G).totalDegree + k ≤ t := by
    rw [totalDegree_mul_of_isDomain hF hG]
  have hFdeg : F.totalDegree + (e + k) ≤ t := by dsimp [t,d]; omega
  have hGdeg : G.totalDegree + (d + k) ≤ t := by dsimp [t,e]; omega
  let f := multiples F (e+k) t hFdeg
  let g := multiples G (d+k) t hGdeg
  let j := multiples (F*G) k t hp
  have hinter : LinearMap.range f ⊓ LinearMap.range g ≤ LinearMap.range j := by
    rintro P ⟨⟨A,hA⟩,⟨B,hB⟩⟩
    have hAB : F * A.val = G * B.val := congrArg Subtype.val (hA.trans hB.symm)
    have hFB : F ∣ G * B.val := ⟨A.val,hAB.symm⟩
    obtain ⟨R,hR⟩ := hrel.dvd_of_dvd_mul_left hFB
    have hdegR : R.totalDegree ≤ k := by
      by_cases hR0 : R = 0
      · simp [hR0]
      have hdegB := (mem_restrictTotalDegree _ _ _).mp B.property
      rw [hR,totalDegree_mul_of_isDomain hF hR0] at hdegB
      exact Nat.le_of_add_le_add_left hdegB
    refine ⟨⟨R,(mem_restrictTotalDegree _ _ _).mpr hdegR⟩,Subtype.ext ?_⟩
    change (F*G)*R = P.val
    calc
      _ = G * B.val := by rw [hR]; ring
      _ = _ := congrArg Subtype.val hB
  have hker : LinearMap.range f ⊔ LinearMap.range g ≤ LinearMap.ker (evaluation S t) :=
    sup_le (multiples_vanish S F hzF (e+k) t hFdeg) (multiples_vanish S G hzG (d+k) t hGdeg)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range g)
  have hf : Function.Injective f := multiples_injective F hF (e+k) t hFdeg
  have hg : Function.Injective g := multiples_injective G hG (d+k) t hGdeg
  rw [LinearMap.finrank_range_of_inj hf, LinearMap.finrank_range_of_inj hg] at hsum
  have heval := (evaluation S t).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (hk t (by dsimp [t]; omega)), finrank_top,
    Module.finrank_pi, Fintype.card_coe] at heval
  have hint := (Submodule.finrank_mono hinter).trans (LinearMap.finrank_range_le j)
  have hsub := Submodule.finrank_mono hker
  have hdim : S.card + Module.finrank ℝ (V (e+k)) + Module.finrank ℝ (V (d+k)) ≤
      Module.finrank ℝ (V t) + Module.finrank ℝ (V k) := by omega
  change S.card ≤ d*e
  dsimp [t] at hdim
  nlinarith only [hdim,twice_dimension (e+k),twice_dimension (d+k),twice_dimension (d+e+k),
    twice_dimension k]

set_option maxHeartbeats 1000000 in
private theorem real_points_le_half_degree_sq
    (F : MvPolynomial (Fin 2) ℝ) (hF : Irreducible F)
    (hsplit : ¬ Irreducible (map (algebraMap ℝ ℂ) F)) (S : Finset ℝ²)
    (hz : ∀ p ∈ S, eval (fun i => p i) F = 0) :
    S.card ≤ (F.totalDegree / 2) ^ 2 := by
  classical
  let RP := MvPolynomial (Fin 2) ℝ

  let CP := MvPolynomial (Fin 2) ℂ

  let liftR : RP →+* CP := MvPolynomial.map Complex.ofRealHom

  let realPart (G : CP) : RP := AddMonoidAlgebra.map Complex.reAddGroupHom G

  let imagPart (G : CP) : RP := AddMonoidAlgebra.map Complex.imAddGroupHom G

  have parts (G : CP) :
      liftR (realPart G) + C Complex.I * liftR (imagPart G) = G := by
    apply MvPolynomial.ext
    intro m
    dsimp only [liftR, realPart, imagPart]
    rw [coeff_add, coeff_C_mul, coeff_map, coeff_map, coeff_addMonoidAlgebraMap, coeff_addMonoidAlgebraMap]
    change ((coeff m G).re : ℂ) + Complex.I * ((coeff m G).im : ℂ) = coeff m G
    rw [mul_comm Complex.I]
    exact Complex.re_add_im (coeff m G)

  have parts_injective {F A B : RP}
      (h : liftR F = liftR A + C Complex.I * liftR B) : F = A ∧ B = 0 := by
    constructor
    · apply MvPolynomial.ext
      intro m
      have hc := congrArg (fun P : CP => (coeff m P).re) h
      dsimp only [liftR] at hc
      rw [coeff_add, coeff_C_mul, coeff_map, coeff_map, coeff_map] at hc
      simpa [Complex.mul_re] using hc
    · apply MvPolynomial.ext
      intro m
      have hc := congrArg (fun P : CP => (coeff m P).im) h
      dsimp only [liftR] at hc
      rw [coeff_add, coeff_C_mul, coeff_map, coeff_map, coeff_map] at hc
      simpa [Complex.mul_im] using hc.symm

  have component_degree (f : ℂ →+ ℝ) (G : CP) :
      MvPolynomial.totalDegree (AddMonoidAlgebra.map f G : RP) ≤ G.totalDegree := by
    unfold totalDegree
    apply Finset.sup_mono
    intro m hm
    apply MvPolynomial.mem_support_iff.mpr
    intro hz
    exact (MvPolynomial.mem_support_iff.mp hm) (by simp [coeff_addMonoidAlgebraMap, hz])

  have lift_degree (F : RP) : (liftR F).totalDegree = F.totalDegree := by
    simp only [totalDegree, liftR, support_map_of_injective F (f := Complex.ofRealHom) Complex.ofReal_injective]

  have i_sq : (C Complex.I : CP) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]

  have factor_parts {F : RP} {G H : CP} (h : liftR F = G * H) :
      F = realPart G * realPart H - imagPart G * imagPart H ∧
        realPart G * imagPart H + imagPart G * realPart H = 0 := by
    apply parts_injective
    calc
      liftR F = G * H := h
      _ = (liftR (realPart G) + C Complex.I * liftR (imagPart G)) *
          (liftR (realPart H) + C Complex.I * liftR (imagPart H)) := by
        rw [parts G,parts H]
      _ = _ := by
        simp only [map_sub, map_add, map_mul]
        linear_combination liftR (imagPart G) * liftR (imagPart H) * i_sq

  let normPoly (G : CP) : RP := realPart G ^ 2 + imagPart G ^ 2

  have norm_nonunit {G : CP} (hG : ¬ IsUnit G) : ¬ IsUnit (normPoly G) := by
    intro hn
    apply hG
    have hfac : liftR (normPoly G) =
        G * (liftR (realPart G) - C Complex.I * liftR (imagPart G)) := by
      calc
        _ = (liftR (realPart G) + C Complex.I * liftR (imagPart G)) *
            (liftR (realPart G) - C Complex.I * liftR (imagPart G)) := by
          simp only [normPoly, map_add, map_pow]
          linear_combination liftR (imagPart G) ^ 2 * i_sq
        _ = _ := by rw [parts G]
    have hu := hn.map liftR
    rw [hfac] at hu
    exact isUnit_of_mul_isUnit_left hu

  have norm_product {F : RP} {G H : CP} (h : liftR F = G * H) :
      F ^ 2 = normPoly G * normPoly H := by
    obtain ⟨hRe,hIm⟩ := factor_parts h
    rw [hRe]
    unfold normPoly
    linear_combination -(realPart G * imagPart H + imagPart G * realPart H) * hIm

  have associated_factor {F N P : RP} (hF : Irreducible F)
      (hN : ¬ IsUnit N) (hP : ¬ IsUnit P) (hh : F ^ 2 = N * P) : Associated F N := by
    have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
    have hd : F ∣ N * P := hh ▸ dvd_pow_self F (by decide : 2 ≠ 0)
    rcases hp.dvd_mul.mp hd with h | h
    · obtain ⟨v,rfl⟩ := h
      have eq : F = v * P := mul_left_cancel₀ hF.ne_zero (by simpa [pow_two, mul_assoc] using hh)
      have hv := (hF.isUnit_or_isUnit eq).resolve_right hP
      exact (associated_mul_unit_left F v hv).symm
    · obtain ⟨v,rfl⟩ := h
      have eq : F = N * v := mul_left_cancel₀ hF.ne_zero (by
        simpa [pow_two, mul_comm, mul_assoc, mul_left_comm] using hh)
      exact (hF.dvd_iff.mp ⟨v,eq⟩).resolve_left hN

  have components_relprime {F : RP} {G : CP} (hF : Irreducible F)
      (ha : Associated F (normPoly G)) : IsRelPrime (realPart G) (imagPart G) := by
    intro c hA hB
    apply hF.squarefree c
    apply dvd_trans _ ha.symm.dvd
    exact dvd_add (by simpa [pow_two] using mul_dvd_mul hA hA)
      (by simpa [pow_two] using mul_dvd_mul hB hB)

  have components_ne_zero {G : CP} (hn : ¬ IsUnit (normPoly G))
      (hr : IsRelPrime (realPart G) (imagPart G)) : realPart G ≠ 0 ∧ imagPart G ≠ 0 := by
    constructor
    · intro ha
      have hu := @hr (imagPart G) (by rw [ha]; exact dvd_zero _) dvd_rfl
      exact hn (by simpa [normPoly,ha] using hu.pow 2)
    · intro hb
      have hu := @hr (realPart G) dvd_rfl (by rw [hb]; exact dvd_zero _)
      exact hn (by simpa [normPoly,hb] using hu.pow 2)

  have smaller_factor {F : RP} (hF : Irreducible F)
      (hsplit : ¬ Irreducible (liftR F)) :
      ∃ G H : CP, liftR F = G * H ∧ ¬ IsUnit G ∧ ¬ IsUnit H ∧
        G.totalDegree ≤ F.totalDegree / 2 := by
    have h0 : liftR F ≠ 0 := fun hz => hF.ne_zero
      (MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective (by simpa using hz : liftR F = liftR 0))
    have hu : ¬ IsUnit (liftR F) := by
      intro hu
      apply hF.not_isUnit
      rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced] at hu ⊢
      have hd : F.totalDegree = 0 := (lift_degree F) ▸ hu.2
      have hc : coeff 0 F ≠ 0 := by
        intro hz
        have he := totalDegree_eq_zero_iff_eq_C.mp hd
        rw [hz, map_zero] at he
        exact hF.ne_zero he
      exact ⟨isUnit_iff_ne_zero.mpr hc,hd⟩
    have hex : ∃ G H : CP, liftR F = G * H ∧ ¬ IsUnit G ∧ ¬ IsUnit H := by
      by_contra! h
      apply hsplit
      refine ⟨hu, fun G H he => ?_⟩
      exact or_iff_not_imp_left.mpr (h G H he)
    obtain ⟨G,H,he,hG,hH⟩ := hex
    have hG0 : G ≠ 0 := fun hGz => h0 (by rw [he, hGz, zero_mul])
    have hH0 : H ≠ 0 := fun hHz => h0 (by rw [he, hHz, mul_zero])
    have hsum := congrArg MvPolynomial.totalDegree he
    rw [lift_degree,totalDegree_mul_of_isDomain hG0 hH0] at hsum
    by_cases hdeg : G.totalDegree ≤ H.totalDegree
    · exact ⟨G,H,he,hG,hH,by omega⟩
    · exact ⟨H,G,by simpa [mul_comm] using he,hH,hG,by omega⟩
  obtain ⟨G,H,he,hG,hH,hdeg⟩ := smaller_factor hF hsplit
  have ha := associated_factor hF (norm_nonunit hG) (norm_nonunit hH) (norm_product he)
  have hr := components_relprime hF ha
  obtain ⟨hA,hB⟩ := components_ne_zero (norm_nonunit hG) hr
  obtain ⟨Q,hQ⟩ := ha.dvd
  have hzAB (p) (hp : p ∈ S) :
      eval (fun i => p i) (realPart G) = 0 ∧ eval (fun i => p i) (imagPart G) = 0 := by
    have hh := congrArg (eval (fun i => p i)) hQ
    simp only [normPoly, map_add, map_pow, map_mul, hz p hp, zero_mul] at hh
    simpa using (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hh
  calc
    S.card ≤ (realPart G).totalDegree * (imagPart G).totalDegree :=
      card_common_zeros_le S _ _ hA hB hr
        (fun p hp => (hzAB p hp).1) (fun p hp => (hzAB p hp).2)
    _ ≤ (F.totalDegree / 2) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul ((component_degree _ G).trans hdeg) ((component_degree _ G).trans hdeg)

private lemma points_on_line_le (S : Finset ℝ²) (hS : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hS (T : Set ℝ²) (Finset.coe_subset.mpr (hT.trans (Finset.filter_subset ..)))
    T.finite_toSet (by simpa using hcard)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hT hp)).2
  exact ⟨r, hr.symm⟩

/-- Fixing the center and the first endpoint confines the second endpoint to one line.
An injective encoding lets us count with either endpoint first. -/
private lemma pencil_card_le {ι : Type*} (E : Finset ι) (encode : ι → ℝ² × ℝ²)
    (hinj : Function.Injective encode) (S A : Finset ℝ²) (z : ℝ²)
    (hS : NonCollinearFor 5 (S : Set ℝ²))
    (hE : ∀ e ∈ E, (encode e).1 ∈ A ∧ (encode e).2 ∈ S ∧
      (encode e).2 ∈ line[ℝ, z, (encode e).1]) :
    E.card ≤ 4 * A.card := by
  let partners a := S.filter (fun p => p ∈ line[ℝ, z, a])
  let fiber (a : ℝ²) := ({a} : Finset ℝ²) ×ˢ partners a
  calc
    E.card ≤ (A.biUnion fiber).card := by
      apply Finset.card_le_card_of_injOn encode _ hinj.injOn
      intro e he
      obtain ⟨ha, hb, hline⟩ := hE e he
      exact Finset.mem_biUnion.mpr ⟨_, ha, Finset.mem_product.mpr
        ⟨Finset.mem_singleton_self _, Finset.mem_filter.mpr ⟨hb, hline⟩⟩⟩
    _ ≤ ∑ a ∈ A, (fiber a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, 4 := Finset.sum_le_sum fun a _ => by
      simpa [fiber, partners] using points_on_line_le S hS z a
    _ = 4 * A.card := by simp [Nat.mul_comm]

/-- A quadruple witnessed at z comes from an ordered pair of secants through z.
Taking a union over witnesses counts each quadruple at least once. -/
private lemma count_two_secants {α β γ : Type*} (Q : Finset ((α × α) × (β × β)))
    (W : Finset γ) (P : γ → Finset (α × β)) (K : ℕ)
    (hw : ∀ q ∈ Q, ∃ z ∈ W, (q.1.1, q.2.1) ∈ P z ∧ (q.1.2, q.2.2) ∈ P z)
    (hk : ∀ z ∈ W, (P z).card ≤ K) :
    Q.card ≤ (∑ z ∈ W, (P z).card) * K := by
  classical
  let regroup (r : (α × β) × (α × β)) := ((r.1.1, r.2.1), (r.1.2, r.2.2))
  let boxes z := ((P z) ×ˢ (P z)).image regroup
  calc
    Q.card ≤ (W.biUnion boxes).card := by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨z, hz, hp, hp'⟩ := hw q hq
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image.mpr
        ⟨((q.1.1, q.2.1), (q.1.2, q.2.2)), Finset.mem_product.mpr ⟨hp, hp'⟩, rfl⟩⟩
    _ ≤ ∑ z ∈ W, (boxes z).card := Finset.card_biUnion_le
    _ ≤ ∑ z ∈ W, (P z).card * K := by
      apply Finset.sum_le_sum
      intro z hz
      exact Finset.card_image_le.trans ((Finset.card_product _ _).le.trans
        (Nat.mul_le_mul_left _ (hk z hz)))
    _ = _ := (Finset.sum_mul ..).symm

def H1 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ F G H : MvPolynomial (Fin 2) ℝ,
      Irreducible (map (algebraMap ℝ ℂ) F) → Irreducible (map (algebraMap ℝ ℂ) G) →
      Irreducible (map (algebraMap ℝ ℂ) H) → ¬ Associated F G →
      (Associated H F ∨ Associated H G) →
      2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
      F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
      ∀ U V W : Finset ℝ², U.card ≤ n → V.card ≤ n → W.card ≤ n →
        Disjoint U V → NonCollinearFor 5 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²) →
      (5 ≤ (U ∪ V ∪ W : Finset ℝ²).card → (linesWithPointsFor 4 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²)).ncard) →
        (∀ x ∈ U, eval (fun i => x i) F = 0) →
        (∀ y ∈ V, eval (fun i => y i) G = 0) →
        (∀ z ∈ W, eval (fun i => z i) H = 0) →
        let Q := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
          q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
          line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
          ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
            z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
        Q.card = ∑ z ∈ W, (Q.filter (fun q =>
          z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
          z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])).card →
        ∀ t : ℝ, (∀ p ∈ U ∪ V ∪ W, ∀ q ∈ U ∪ V ∪ W, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
        (Q.card : ℝ) ≤ η * (n : ℝ) ^ 3

def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ F G H : MvPolynomial (Fin 2) ℝ,
      Irreducible (map (algebraMap ℝ ℂ) F) → Irreducible (map (algebraMap ℝ ℂ) G) →
      Irreducible (map (algebraMap ℝ ℂ) H) → ¬ Associated F G →
      ¬ Associated H F → ¬ Associated H G →
      2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
      F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
      ∀ U V W : Finset ℝ², U.card ≤ n → V.card ≤ n → W.card ≤ n →
        Disjoint U V → NonCollinearFor 5 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²) →
      (5 ≤ (U ∪ V ∪ W : Finset ℝ²).card → (linesWithPointsFor 4 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²)).ncard) →
        (∀ x ∈ U, eval (fun i => x i) F = 0) →
        (∀ y ∈ V, eval (fun i => y i) G = 0) →
        (∀ z ∈ W, eval (fun i => z i) H = 0) →
        let Q := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
          q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
          line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
          ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
            z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
        Q.card = ∑ z ∈ W, (Q.filter (fun q =>
          z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
          z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])).card →
        ∀ t : ℝ, (∀ p ∈ U ∪ V ∪ W, ∀ q ∈ U ∪ V ∪ W, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
        (Q.card : ℝ) ≤ η * (n : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2_H3_R1.H2 := by
  intro hSame hDistinct d η hη
  obtain ⟨NSame, hNSame⟩ := hSame d η hη
  obtain ⟨NDistinct, hNDistinct⟩ := hDistinct d η hη
  let B : ℕ := (d / 2) ^ 2
  refine ⟨max (max NSame NDistinct) ⌈16 * (B : ℝ) / η⌉₊, ?_⟩
  intro n hn F G H hF hG hH hFG hF₂ hG₂ hH₂ hFd hGd hHd U V W hU hV hW hdisj hcap hMel hUF hVG hWH
  let Q := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
    q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
    line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
    ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
  change Q.card = _ → _
  intro hSum t hProjection
  change (Q.card : ℝ) ≤ η * (n : ℝ) ^ 3
  have hnA : max NSame NDistinct ≤ n := (le_max_left ..).trans hn
  have hnB : ⌈16 * (B : ℝ) / η⌉₊ ≤ n := (le_max_right ..).trans hn
  have only_split (P : MvPolynomial (Fin 2) ℝ) (hP : Irreducible P)
      (hPd : P.totalDegree ≤ d) (hs : ¬ Irreducible (map (algebraMap ℝ ℂ) P))
      (A : Finset ℝ²) (hAP : ∀ p ∈ A, eval (fun i => p i) P = 0) : A.card ≤ B :=
    (real_points_le_half_degree_sq P hP hs A hAP).trans
      (Nat.pow_le_pow_left (Nat.div_le_div_right hPd) _)
  have hEither : ((Q.card : ℝ) ≤ η * (n : ℝ) ^ 3) ∨
      U.card ≤ B ∨ V.card ≤ B ∨ W.card ≤ B := by
    by_cases hf : Irreducible (map (algebraMap ℝ ℂ) F)
    · by_cases hg : Irreducible (map (algebraMap ℝ ℂ) G)
      · by_cases hh : Irreducible (map (algebraMap ℝ ℂ) H)
        · left
          by_cases hHF : Associated H F
          · exact hNSame n ((le_max_left ..).trans hnA) F G H hf hg hh hFG (Or.inl hHF)
              hF₂ hG₂ hH₂ hFd hGd hHd U V W hU hV hW hdisj hcap hMel hUF hVG hWH hSum t hProjection
          by_cases hHG : Associated H G
          · exact hNSame n ((le_max_left ..).trans hnA) F G H hf hg hh hFG (Or.inr hHG)
              hF₂ hG₂ hH₂ hFd hGd hHd U V W hU hV hW hdisj hcap hMel hUF hVG hWH hSum t hProjection
          exact hNDistinct n ((le_max_right ..).trans hnA) F G H hf hg hh hFG hHF hHG
            hF₂ hG₂ hH₂ hFd hGd hHd U V W hU hV hW hdisj hcap hMel hUF hVG hWH hSum t hProjection
        · exact Or.inr (Or.inr (Or.inr (only_split H hH hHd hh W hWH)))
      · exact Or.inr (Or.inr (Or.inl (only_split G hG hGd hg V hVG)))
    · exact Or.inr (Or.inl (only_split F hF hFd hf U hUF))
  rcases hEither with solved | hBounded
  · exact solved
  let S := U ∪ V ∪ W
  let P (z : ℝ²) := (U ×ˢ V).filter (fun p => z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2])
  have pencil (z : ℝ²) : (P z).card ≤ 4 * U.card ∧ (P z).card ≤ 4 * V.card := by
    constructor
    · apply pencil_card_le _ id Function.injective_id S U z hcap
      intro p hp
      obtain ⟨hpUV, hzu, _, hline⟩ := Finset.mem_filter.mp hp
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hpUV
      refine ⟨hu, Finset.mem_union_left _ (Finset.mem_union_right _ hv), ?_⟩
      change p.2 ∈ line[ℝ, z, p.1]
      rw [affineSpan_pair_eq_of_mem_of_mem_of_ne hline (left_mem_affineSpan_pair _ _ _) hzu]
      exact right_mem_affineSpan_pair _ _ _
    · apply pencil_card_le _ Prod.swap Prod.swap_injective S V z hcap
      intro p hp
      obtain ⟨hpUV, _, hzv, hline⟩ := Finset.mem_filter.mp hp
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hpUV
      refine ⟨hv, Finset.mem_union_left _ (Finset.mem_union_left _ hu), ?_⟩
      change p.1 ∈ line[ℝ, z, p.2]
      rw [affineSpan_pair_eq_of_mem_of_mem_of_ne hline (right_mem_affineSpan_pair _ _ _) hzv]
      exact left_mem_affineSpan_pair _ _ _
  have pinned (z : ℝ²) : (P z).card ≤ 4 * n :=
    (pencil z).1.trans (Nat.mul_le_mul_left _ hU)
  have small (hs : U.card ≤ B ∨ V.card ≤ B ∨ W.card ≤ B) :
      ((∑ z ∈ W, (P z).card : ℕ) : ℝ) ≤ η / 4 * (n : ℝ) ^ 2 := by
    have sum_bound (m : ℕ) (hm : ∀ z ∈ W, (P z).card ≤ m) :
        (∑ z ∈ W, (P z).card) ≤ W.card * m := by
      simpa using Finset.sum_le_sum hm
    have ht : (∑ z ∈ W, (P z).card) ≤ 4 * B * n := by
      rcases hs with hu | hv | hw
      · exact (sum_bound _ (fun z _ => (pencil z).1)).trans (by
          calc W.card * (4 * U.card) ≤ n * (4 * B) := by gcongr
               _ = _ := by ring)
      · exact (sum_bound _ (fun z _ => (pencil z).2)).trans (by
          calc W.card * (4 * V.card) ≤ n * (4 * B) := by gcongr
               _ = _ := by ring)
      · exact (sum_bound _ (fun z _ => pinned z)).trans (by
          calc W.card * (4 * n) ≤ B * (4 * n) := by gcongr
               _ = _ := by ring)
    have hscale : 16 * (B : ℝ) ≤ (n : ℝ) * η := by
      apply (div_le_iff₀ hη).mp
      exact (Nat.le_ceil _).trans (by exact_mod_cast hnB)
    calc
      _ ≤ 4 * (B : ℝ) * n := by exact_mod_cast ht
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg (α := ℝ) n)]
  calc
    _ ≤ ((∑ z ∈ W, (P z).card : ℕ) : ℝ) * (4 * n) := by
      norm_cast
      apply count_two_secants _ W P (4 * n) _ (fun z _ => pinned z)
      intro q hq
      obtain ⟨hmem, _, _, _, z, hz, hzu, hzv, hzu', hzv', hl, hl'⟩ := Finset.mem_filter.mp hq
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hmem
      obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp hu
      obtain ⟨hv₁, hv₂⟩ := Finset.mem_product.mp hv
      exact ⟨z, hz, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu₁, hv₁⟩, hzu, hzv, hl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu₂, hv₂⟩, hzu', hzv', hl'⟩⟩
    _ ≤ (η / 4 * (n : ℝ) ^ 2) * (4 * n) := mul_le_mul_of_nonneg_right (small hBounded) (by positivity)
    _ = η * (n : ℝ) ^ 3 := by ring

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1
