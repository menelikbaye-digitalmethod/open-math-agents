import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3_H3_R1

/-!
At a singular point of a real irreducible plane curve, choose a tangent to any
nonzero first partial derivative. Evaluation and differentiation along this
tangent annihilate both the curve and that partial. Distinct points give
independent pairs of first-order conditions. Consequently twice the number of
singular points is at most d(d−1).

The finite-dimensional intersection count and point indicators adapt
@ubuwaits's affine Bézout proof in #30234. The degree drop for a nonzero
partial is due to @DPS0340 in #46638 and #47876. @joffewilliam formulated
the singular-locus target in #57643.
-/
noncomputable section

namespace Erdos101SingularJets

open EuclideanGeometry MvPolynomial
open scoped Classical

private abbrev Poly := MvPolynomial (Fin 2) ℝ
private abbrev V (n : ℕ) := restrictTotalDegree (Fin 2) ℝ n

private lemma exponent_sum (m : Fin 2 →₀ ℕ) :
    (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

private def exponentEquiv (t : ℕ) :
    {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ t} ≃
      (Σ k : Fin (t+1), Fin (k.val+1)) where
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

lemma twice_dimension (t : ℕ) :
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

private lemma pair_indicator {p q : ℝ²} (hne : p ≠ q) :
    ∃ F : Poly, eval (fun i => p i) F = 1 ∧ eval (fun i => q i) F = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := by
    by_contra! h
    exact hne (by ext i; exact h i)
  exact ⟨C ((p i-q i)⁻¹) * (X i - C (q i)), by simp [sub_ne_zero.mpr hi], by simp⟩

private lemma indicator (S : Finset ℝ²) (p : S) :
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

private abbrev atP (p : ℝ²) : Poly →ₗ[ℝ] ℝ :=
  (aeval (fun i => p i) : Poly →ₐ[ℝ] ℝ).toLinearMap

private abbrev partialAt (i : Fin 2) (p : ℝ²) : Poly →ₗ[ℝ] ℝ :=
  (atP p).comp (pderiv i).toLinearMap

private def dir (p : ℝ²) (v : ℝ × ℝ) : Poly →ₗ[ℝ] ℝ :=
  v.1 • partialAt 0 p + v.2 • partialAt 1 p

private lemma dir_apply (p : ℝ²) (v : ℝ × ℝ) (P : Poly) :
    dir p v P = v.1 * atP p (pderiv 0 P) + v.2 * atP p (pderiv 1 P) := rfl

private lemma dir_mul (p : ℝ²) (v : ℝ × ℝ) (P Q : Poly) :
    dir p v (P * Q) = atP p P * dir p v Q + atP p Q * dir p v P := by
  simp only [dir_apply, pderiv_mul]
  change _ * (eval (fun i => p i)) (_ * _ + _ * _) +
    _ * (eval (fun i => p i)) (_ * _ + _ * _) = _
  simp only [map_add,map_mul]
  change _ = eval (fun i => p i) P * (_ * eval _ (pderiv 0 Q) + _ * eval _ (pderiv 1 Q)) +
    eval (fun i => p i) Q * (_ * eval _ (pderiv 0 P) + _ * eval _ (pderiv 1 P))
  ring

private lemma dir_const (p : ℝ²) (v : ℝ × ℝ) (r : ℝ) : dir p v (C r) = 0 := by
  simp [dir_apply]

private def jet (S : Finset ℝ²) (v : S → ℝ × ℝ) (n : ℕ) : V n →ₗ[ℝ] (S → ℝ) × (S → ℝ) :=
  (LinearMap.pi fun p : S => (atP p.val).comp (V n).subtype).prod
    (LinearMap.pi fun p : S => (dir p.val (v p)).comp (V n).subtype)

private lemma jet_surj (S : Finset ℝ²) (v : S → ℝ × ℝ)
    (norm : ∀ p : S, ∃ M : Poly, atP p.val M = 0 ∧ dir p.val (v p) M = 1) :
    ∃ k : ℕ, ∀ n : ℕ, k ≤ n → Function.Surjective (jet S v n) := by
  classical
  choose Q hQ using indicator S
  choose M hM hD using norm
  let A (p : S) : Poly := (Q p * Q p) * (C 3 - (Q p + Q p))
  let B (p : S) : Poly := A p * M p
  have hQ' (p q : S) : atP q.val (Q p) = if p = q then 1 else 0 := hQ p q
  have hA (p q : S) : atP q.val (A p) = if p = q then 1 else 0 := by
    change eval _ ((Q p*Q p)*(C 3-(Q p+Q p))) = _
    by_cases he : p = q <;> norm_num [map_mul, hQ, he]
  have hdA (p q : S) : dir q.val (v q) (A p) = 0 := by
    let D := dir q.val (v q)
    change D ((Q p * Q p) * (C 3 - (Q p + Q p))) = 0
    rw [dir_mul,dir_mul,map_sub,map_add,dir_const]
    change eval _ (Q p * Q p) * _ + eval _ (C 3 - (Q p + Q p)) * _ = _
    by_cases he : p = q <;> simp [map_mul,hQ,he,hQ',dir_apply] <;> ring
  have hB (p q : S) : atP q.val (B p) = 0 := by
    change eval _ (A p * M p) = _
    rw [map_mul]
    change atP q.val (A p) * atP q.val (M p) = _
    rw [hA]
    by_cases he : p = q
    · subst p; simp [hM]
    · simp [he]
  have hdB (p q : S) : dir q.val (v q) (B p) = if p = q then 1 else 0 := by
    rw [show B p = A p * M p from rfl,dir_mul,hdA,hA]
    by_cases he : p = q
    · subst p; simp [hD]
    · simp [he]
  let k := Finset.univ.sup (fun p : S => max (A p).totalDegree (B p).totalDegree)
  refine ⟨k,?_⟩
  intro n hn f
  have hbound (p : S) : max (A p).totalDegree (B p).totalDegree ≤ n :=
    (Finset.le_sup (f := fun p : S => max (A p).totalDegree (B p).totalDegree) (Finset.mem_univ p)).trans hn
  let J (p : S) : V n :=
    ⟨A p,(mem_restrictTotalDegree _ _ _).mpr ((le_max_left ..).trans (hbound p))⟩
  let K (p : S) : V n :=
    ⟨B p,(mem_restrictTotalDegree _ _ _).mpr ((le_max_right ..).trans (hbound p))⟩
  have a (p q : S) : (jet S v n (J p)).1 q = if p = q then 1 else 0 := hA p q
  have b (p q : S) : (jet S v n (J p)).2 q = 0 := hdA p q
  have c (p q : S) : (jet S v n (K p)).1 q = 0 := hB p q
  have d (p q : S) : (jet S v n (K p)).2 q = if p = q then 1 else 0 := hdB p q
  refine ⟨∑ p : S, (f.1 p • J p + f.2 p • K p),Prod.ext ?_ ?_⟩
  · funext q
    simp [map_sum,Prod.fst_sum,Finset.sum_apply,a,c]
  · funext q
    simp [map_sum,Prod.snd_sum,Finset.sum_apply,b,d]

def multiples (F : Poly) (s n : ℕ) (h : F.totalDegree + s ≤ n) : V s →ₗ[ℝ] V n :=
  (((Algebra.lmul ℝ Poly) F).comp (V s).subtype).codRestrict (V n) (fun Q =>
    (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul F Q.val).trans
      ((Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).mp Q.property) _).trans h)))

private lemma multiples_injective (F : Poly) (hF : F ≠ 0) (s n : ℕ) (h : F.totalDegree + s ≤ n) :
    Function.Injective (multiples F s n h) := by
  intro A B he
  exact Subtype.ext (mul_left_cancel₀ hF (congrArg Subtype.val he))

private lemma multiples_vanish (S : Finset ℝ²) (v : S → ℝ × ℝ) (F : Poly)
    (hz : ∀ p : S, atP p.val F = 0 ∧ dir p.val (v p) F = 0)
    (s n : ℕ) (h : F.totalDegree + s ≤ n) :
    LinearMap.range (multiples F s n h) ≤ LinearMap.ker (jet S v n) := by
  rintro _ ⟨Q,rfl⟩
  apply LinearMap.mem_ker.mpr
  apply Prod.ext <;> funext p
  · change eval (fun i => p.val i) (F * Q.val) = 0
    have z : eval (fun i => p.val i) F = 0 := (hz p).1
    simp [z]
  · change dir p.val (v p) (F * Q.val) = 0
    rw [dir_mul,(hz p).1,(hz p).2]
    ring

/-- A common tangent at every point gives two independent interpolation
conditions for each intersection. -/
theorem tangent_bezout (S : Finset ℝ²) (v : S → ℝ × ℝ)
    (norm : ∀ p : S, ∃ M : Poly, atP p.val M = 0 ∧ dir p.val (v p) M = 1)
    (F G : Poly) (hF : Irreducible F) (hdiv : ¬ F ∣ G)
    (hzF : ∀ p : S, atP p.val F = 0 ∧ dir p.val (v p) F = 0)
    (hzG : ∀ p : S, atP p.val G = 0 ∧ dir p.val (v p) G = 0) :
    2 * S.card ≤ F.totalDegree * G.totalDegree := by
  classical
  obtain ⟨k,hk⟩ := jet_surj S v norm
  let d := F.totalDegree
  let e := G.totalDegree
  let t := d+e+k
  have hG : G ≠ 0 := by rintro rfl; exact hdiv (dvd_zero _)
  have hp : (F*G).totalDegree + k ≤ t := by
    rw [totalDegree_mul_of_isDomain hF.ne_zero hG]
  let f := multiples F (e+k) t (by dsimp [t,d]; omega)
  let g := multiples G (d+k) t (by dsimp [t,e]; omega)
  let j := multiples (F*G) k t hp
  have hinter : LinearMap.range f ⊓ LinearMap.range g ≤ LinearMap.range j := by
    rintro P ⟨⟨A,hA⟩,⟨B,hB⟩⟩
    have hAB : F * A.val = G * B.val := congrArg Subtype.val (hA.trans hB.symm)
    have hFB : F ∣ G * B.val := ⟨A.val,hAB.symm⟩
    obtain ⟨R,hR⟩ := ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hF).dvd_mul.mp hFB).resolve_left hdiv
    have hdegR : R.totalDegree ≤ k := by
      by_cases hR0 : R = 0
      · simp [hR0]
      have hdegB := (mem_restrictTotalDegree _ _ _).mp B.property
      rw [hR,totalDegree_mul_of_isDomain hF.ne_zero hR0] at hdegB
      exact Nat.le_of_add_le_add_left hdegB
    refine ⟨⟨R,(mem_restrictTotalDegree _ _ _).mpr hdegR⟩,Subtype.ext ?_⟩
    change (F*G)*R = P.val
    calc
      _ = G * B.val := by rw [hR]; ring
      _ = _ := congrArg Subtype.val hB
  have hker : LinearMap.range f ⊔ LinearMap.range g ≤ LinearMap.ker (jet S v t) :=
    sup_le (multiples_vanish S v F hzF ..) (multiples_vanish S v G hzG ..)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range g)
  have hf : Function.Injective f := multiples_injective F hF.ne_zero ..
  have hg : Function.Injective g := multiples_injective G hG ..
  rw [LinearMap.finrank_range_of_inj hf, LinearMap.finrank_range_of_inj hg] at hsum
  have heval := (jet S v t).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (hk t (by dsimp [t]; omega)), finrank_top,
    Module.finrank_prod, Module.finrank_pi, Fintype.card_coe] at heval
  have hint := (Submodule.finrank_mono hinter).trans (LinearMap.finrank_range_le j)
  have hsub := Submodule.finrank_mono hker
  have hdim : 2 * S.card + Module.finrank ℝ (V (e+k)) + Module.finrank ℝ (V (d+k)) ≤
      Module.finrank ℝ (V t) + Module.finrank ℝ (V k) := by omega
  change 2 * S.card ≤ d*e
  dsimp [t] at hdim
  nlinarith only [hdim,twice_dimension (e+k),twice_dimension (d+k),twice_dimension (d+e+k),
    twice_dimension k]

private lemma pderiv_totalDegree_lt {F : MvPolynomial (Fin 2) ℝ} {k : Fin 2}
    (hpd : pderiv k F ≠ 0) :
    (pderiv k F).totalDegree < F.totalDegree := by
  have hne : (pderiv k F).support.Nonempty := MvPolynomial.support_nonempty.mpr hpd
  obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup (pderiv k F).support hne
    (fun s : Fin 2 →₀ ℕ => s.sum fun _ n => n)
  have hcm : MvPolynomial.coeff m (pderiv k F) ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hcm
  have hcmF : MvPolynomial.coeff (m + Finsupp.single k 1) F ≠ 0 := left_ne_zero_of_mul hcm
  have hmF : m + Finsupp.single k 1 ∈ F.support := MvPolynomial.mem_support_iff.mpr hcmF
  have hle : (m + Finsupp.single k 1).sum (fun _ n => n) ≤ F.totalDegree :=
    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ n => n) hmF
  have hsum : (m + Finsupp.single k 1).sum (fun _ n => n) = m.sum (fun _ n => n) + 1 := by
    rw [exponent_sum, exponent_sum]
    fin_cases k <;> simp <;> omega
  have htot : (pderiv k F).totalDegree = m.sum (fun _ n => n) := hmeq
  omega

private lemma some_partial_nonzero (F : Poly) (hd : 1 ≤ F.totalDegree) :
    ∃ i : Fin 2, pderiv i F ≠ 0 := by
  classical
  have hF : F ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨m,hm,hmax⟩ := Finset.exists_mem_eq_sup F.support (MvPolynomial.support_nonempty.mpr hF)
    (fun s : Fin 2 →₀ ℕ => s.sum fun _ n => n)
  have hsum : F.totalDegree = m 0 + m 1 := hmax.trans (exponent_sum m)
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, 0 < m i := by
    by_cases h : 0 < m 0
    · exact ⟨0,h⟩
    · exact ⟨1,by omega⟩
  let u := m - Finsupp.single i 1
  have he : u + Finsupp.single i 1 = m := by
    ext j
    simp only [u,Finsupp.tsub_apply,Finsupp.add_apply,Finsupp.single_apply]
    by_cases hij : i = j
    · subst j; simp; omega
    · simp [hij]
  refine ⟨i,fun hz => ?_⟩
  have hc := congrArg (coeff u) hz
  rw [coeff_pderiv,he,coeff_zero] at hc
  exact mul_ne_zero (mem_support_iff.mp hm) (by positivity) hc

private lemma tangent_data (Q : Poly) (p : ℝ²) :
    ∃ v : ℝ × ℝ, dir p v Q = 0 ∧ ∃ M : Poly, atP p M = 0 ∧ dir p v M = 1 := by
  classical
  let a := atP p (pderiv 0 Q)
  let b := atP p (pderiv 1 Q)
  by_cases hb : b = 0
  · refine ⟨(0,1),?_,X 1 - C (p 1),?_,?_⟩
    · simpa [dir_apply,b] using hb
    · change eval _ (X 1 - C (p 1)) = 0
      simp
    · simp [dir_apply,atP,aeval_def]
  · refine ⟨(1,-a/b),?_,X 0 - C (p 0),?_,?_⟩
    · change 1*a + (-a/b)*b = 0
      field_simp [hb]
      ring
    · change eval _ (X 0 - C (p 0)) = 0
      simp
    · simp [dir_apply,atP,aeval_def]

theorem twice_singular_card_le (F : Poly) (hF : Irreducible F) (hd : 2 ≤ F.totalDegree)
    (S : Finset ℝ²) (hz : ∀ p ∈ S, eval (fun i => p i) F = 0 ∧
      eval (fun i => p i) (pderiv 0 F) = 0 ∧ eval (fun i => p i) (pderiv 1 F) = 0) :
    2 * S.card ≤ F.totalDegree * (F.totalDegree - 1) := by
  classical
  obtain ⟨i,hi⟩ := some_partial_nonzero F (by omega)
  let Q := pderiv i F
  have hlt : Q.totalDegree < F.totalDegree := pderiv_totalDegree_lt hi
  have hdiv : ¬ F ∣ Q := by
    rintro ⟨A,hA⟩
    have ha : A ≠ 0 := by rintro rfl; simp_all [Q]
    rw [hA,totalDegree_mul_of_isDomain hF.ne_zero ha] at hlt
    omega
  choose v hV hM using fun p : S => tangent_data Q p.val
  have hFjet (p : S) : atP p.val F = 0 ∧ dir p.val (v p) F = 0 := by
    obtain ⟨z,a,b⟩ := hz p p.property
    refine ⟨z,?_⟩
    change (v p).1 * eval _ (pderiv 0 F) + (v p).2 * eval _ (pderiv 1 F) = 0
    rw [a,b]
    ring
  have hQjet (p : S) : atP p.val Q = 0 ∧ dir p.val (v p) Q = 0 := by
    refine ⟨?_,hV p⟩
    fin_cases i
    · exact (hz p p.property).2.1
    · exact (hz p p.property).2.2
  exact (tangent_bezout S v hM F Q hF hdiv hFjet hQjet).trans (Nat.mul_le_mul_left _ (by omega))

end Erdos101SingularJets
end

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3_H3_R1.H2 := by
  intro F hF hd S hz
  have h := Erdos101SingularJets.twice_singular_card_le F hF hd S hz
  omega
