import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2
import Mathlib

/-!
# Proof of `H1` for `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2`
Simultaneous vertical-tangent & singular-locus pruning across three irreducible plane curves
`F, G, H` (`2 ≤ deg ≤ d`) using `Polynomial.resultant` over `ℝ[X]` and line injectivity.
Credit: @DPS0340
-/

namespace ScratchR1H2R1H2R1H1R2H1

open EuclideanGeometry MvPolynomial
open scoped Classical Polynomial

private noncomputable def toPPFun : MvPolynomial (Fin 2) ℝ →+* Polynomial (Polynomial ℝ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    (fun i => if i = 0 then Polynomial.C Polynomial.X else Polynomial.X)

private noncomputable def fromPPFun : Polynomial (Polynomial ℝ) →+* MvPolynomial (Fin 2) ℝ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.X 1)

private noncomputable def toPP : MvPolynomial (Fin 2) ℝ ≃+* Polynomial (Polynomial ℝ) where
  toFun := toPPFun
  invFun := fromPPFun
  left_inv := fun P => by
    have hcomp : fromPPFun.comp toPPFun = RingHom.id (MvPolynomial (Fin 2) ℝ) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [toPPFun, fromPPFun]
      · intro i; fin_cases i <;> simp [toPPFun, fromPPFun]
    exact congrArg (fun f => f P) hcomp
  right_inv := fun P => by
    have hcomp : toPPFun.comp fromPPFun = RingHom.id (Polynomial (Polynomial ℝ)) := by
      apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext r; simp [toPPFun, fromPPFun]
        · simp [toPPFun, fromPPFun]
      · simp [toPPFun, fromPPFun]
    exact congrArg (fun f => f P) hcomp
  map_mul' := toPPFun.map_mul
  map_add' := toPPFun.map_add

private lemma eval_eq_eval_map_toPP (P : MvPolynomial (Fin 2) ℝ) (pt : ℝ²) :
    MvPolynomial.eval (fun i => pt i) P =
      ((toPP P).map (Polynomial.evalRingHom (pt 0))).eval (pt 1) := by
  let lhs : MvPolynomial (Fin 2) ℝ →+* ℝ := MvPolynomial.eval (fun i => pt i)
  let rhs : MvPolynomial (Fin 2) ℝ →+* ℝ :=
    ((Polynomial.evalRingHom (pt 1)).comp
      (Polynomial.mapRingHom (Polynomial.evalRingHom (pt 0)))).comp toPP.toRingHom
  change lhs P = rhs P
  have heq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [lhs, rhs, toPP, toPPFun]
    · intro i; fin_cases i <;> simp [lhs, rhs, toPP, toPPFun]
  exact congrArg (fun f => f P) heq

private lemma toPP_monomial (s : Fin 2 →₀ ℕ) (c : ℝ) :
    toPP (MvPolynomial.monomial s c) =
      Polynomial.monomial (s 1) (Polynomial.monomial (s 0) c) := by
  have h1 : MvPolynomial.monomial s c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ (s 0) * MvPolynomial.X 1 ^ (s 1) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    ring
  rw [h1, map_mul, map_mul, map_pow, map_pow]
  have hC : toPP (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by simp [toPP, toPPFun]
  have hX0 : toPP (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by simp [toPP, toPPFun]
  have hX1 : toPP (MvPolynomial.X 1) = Polynomial.X := by simp [toPP, toPPFun]
  rw [hC, hX0, hX1, ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.C_mul_X_pow_eq_monomial]

private lemma fin2_finsupp_sum (s : Fin 2 →₀ ℕ) : s.sum (fun _ k => k) = s 0 + s 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma toPP_natDegree_le (P : MvPolynomial (Fin 2) ℝ) :
    (toPP P).natDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun s hs => ?_⟩
  simp only [Function.comp_apply, toPP_monomial]
  have hle1 : (Polynomial.monomial (s 1) (Polynomial.monomial (s 0) (MvPolynomial.coeff s P))).natDegree ≤ s 1 :=
    Polynomial.natDegree_monomial_le _
  have hle2 : s 0 + s 1 ≤ P.totalDegree := by
    rw [← fin2_finsupp_sum]
    exact Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m.sum fun _ n => n) hs
  omega

private lemma toPP_coeff_natDegree_le (P : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    ((toPP P).coeff k).natDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun s hs => ?_⟩
  simp only [Function.comp_apply, toPP_monomial, Polynomial.coeff_monomial]
  split_ifs
  · have hle1 : (Polynomial.monomial (s 0) (MvPolynomial.coeff s P)).natDegree ≤ s 0 :=
      Polynomial.natDegree_monomial_le _
    have hle2 : s 0 + s 1 ≤ P.totalDegree := by
      rw [← fin2_finsupp_sum]
      exact Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m.sum fun _ n => n) hs
    omega
  · simp

private lemma isPrimitive_of_irreducible_natDegree_pos {R : Type*} [CommRing R] [IsDomain R]
    {f : Polynomial R} (hf : Irreducible f) (hdeg : f.natDegree ≠ 0) :
    f.IsPrimitive := by
  intro r hr
  obtain ⟨q, hfq⟩ := hr
  rcases hf.isUnit_or_isUnit hfq with hCr | hq
  · exact Polynomial.isUnit_C.mp hCr
  · obtain ⟨u, _, hu⟩ := Polynomial.isUnit_iff.mp hq
    have h0 : f.natDegree = 0 := by
      rw [hfq, ← hu, ← Polynomial.C_mul]
      exact Polynomial.natDegree_C _
    exact absurd h0 hdeg

private lemma map_eval_ne_zero_of_isPrimitive {f : Polynomial (Polynomial ℝ)}
    (hf : f.IsPrimitive) (x₀ : ℝ) :
    f.map (Polynomial.evalRingHom x₀) ≠ 0 := by
  intro hzero
  have hdvd : Polynomial.C (Polynomial.X - Polynomial.C x₀) ∣ f := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro k
    have hk : (f.coeff k).eval x₀ = 0 := by
      have := congrArg (fun p => p.coeff k) hzero
      simpa [Polynomial.coeff_map] using this
    exact Polynomial.dvd_iff_isRoot.mpr hk
  have hunit : IsUnit (Polynomial.X - Polynomial.C x₀) := hf _ hdvd
  have hdeg0 : (Polynomial.X - Polynomial.C x₀).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hdeg1 : (Polynomial.X - Polynomial.C x₀).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C x₀
  omega

private lemma natDegree_resultant_le {f g : Polynomial (Polynomial ℝ)} {d : ℕ}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    (hfc : ∀ k, (f.coeff k).natDegree ≤ d) (hgc : ∀ k, (g.coeff k).natDegree ≤ d) :
    (f.resultant g).natDegree ≤ 2 * d ^ 2 := by
  unfold Polynomial.resultant
  rw [Matrix.det_apply]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  simp only [Function.comp_apply]
  have hsmul : ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (f.natDegree + g.natDegree),
      f.sylvester g f.natDegree g.natDegree (σ i) i).natDegree ≤
      (∏ i : Fin (f.natDegree + g.natDegree),
        f.sylvester g f.natDegree g.natDegree (σ i) i).natDegree := by
    rw [zsmul_eq_mul]
    have hint : ((Equiv.Perm.sign σ : ℤ) : Polynomial ℝ) = Polynomial.C (Equiv.Perm.sign σ : ℝ) := by simp
    rw [hint]; exact Polynomial.natDegree_C_mul_le _ _
  refine le_trans hsmul (le_trans (Polynomial.natDegree_prod_le _ _) ?_)
  have hentry : ∀ i : Fin (f.natDegree + g.natDegree),
      (f.sylvester g f.natDegree g.natDegree (σ i) i).natDegree ≤ d := by
    intro i
    induction i using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hgc _
      · simp
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hfc _
      · simp
  calc ∑ i : Fin (f.natDegree + g.natDegree),
          (f.sylvester g f.natDegree g.natDegree (σ i) i).natDegree
      ≤ ∑ _i : Fin (f.natDegree + g.natDegree), d := Finset.sum_le_sum fun i _ => hentry i
    _ = (f.natDegree + g.natDegree) * d := by simp
    _ ≤ (d + d) * d := Nat.mul_le_mul_right d (by omega)
    _ = 2 * d ^ 2 := by ring

private lemma card_fiber_bound (Z : Finset ℝ²) (Xset : Finset ℝ) (d : ℕ)
    (hX : ∀ pt ∈ Z, pt 0 ∈ Xset)
    (hY : ∀ x₀ ∈ Xset, ∃ q : Polynomial ℝ, q ≠ 0 ∧ q.natDegree ≤ d ∧
      ∀ pt ∈ Z, pt 0 = x₀ → q.eval (pt 1) = 0) :
    Z.card ≤ Xset.card * d := by
  have hmaps : Set.MapsTo (fun pt : ℝ² => pt 0) (Z : Set ℝ²) (Xset : Set ℝ) :=
    fun pt hpt => hX pt hpt
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc ∑ x₀ ∈ Xset, (Z.filter (fun pt => pt 0 = x₀)).card
      ≤ ∑ _x₀ ∈ Xset, d := by
        refine Finset.sum_le_sum fun x₀ hx₀ => ?_
        obtain ⟨q, hq0, hqdeg, hqroot⟩ := hY x₀ hx₀
        let Fib := Z.filter (fun pt => pt 0 = x₀)
        have hinj : Set.InjOn (fun pt : ℝ² => pt 1) (Fib : Set ℝ²) := by
          intro p₁ hp₁ p₂ hp₂ h1
          have h0₁ : p₁ 0 = x₀ := (Finset.mem_filter.mp hp₁).2
          have h0₂ : p₂ 0 = x₀ := (Finset.mem_filter.mp hp₂).2
          ext i; fin_cases i
          · exact h0₁.trans h0₂.symm
          · exact h1
        have himg : Fib.image (fun pt : ℝ² => pt 1) ⊆ q.roots.toFinset := by
          intro y hy
          obtain ⟨pt, hpt, rfl⟩ := Finset.mem_image.mp hy
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq0).mpr
            (hqroot pt (Finset.mem_filter.mp hpt).1 (Finset.mem_filter.mp hpt).2))
        calc Fib.card = (Fib.image (fun pt : ℝ² => pt 1)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ q.roots.toFinset.card := Finset.card_le_card himg
          _ ≤ q.roots.card := Multiset.toFinset_card_le _
          _ ≤ q.natDegree := Polynomial.card_roots' q
          _ ≤ d := hqdeg
    _ = Xset.card * d := by simp

private theorem coprime_common_zeros_card_le (d : ℕ) (S : Finset ℝ²)
    (F G : MvPolynomial (Fin 2) ℝ)
    (hF_irred : Irreducible F) (hG_ne : G ≠ 0) (hndvd : ¬ F ∣ G)
    (hFd : F.totalDegree ≤ d) (hGd : G.totalDegree ≤ d) :
    (S.filter (fun p => eval (fun i => p i) F = 0 ∧ eval (fun i => p i) G = 0)).card ≤
      2 * d ^ 3 + d ^ 2 := by
  let Z := S.filter (fun p => eval (fun i => p i) F = 0 ∧ eval (fun i => p i) G = 0)
  change Z.card ≤ 2 * d ^ 3 + d ^ 2
  set f := toPP F
  set g := toPP G
  have hf_irred : Irreducible f := by
    refine ⟨fun hu => hF_irred.not_isUnit (by simpa [f] using hu.map toPP.symm), ?_⟩
    intro a b hab
    have hFab : F = toPP.symm a * toPP.symm b := by
      have := congrArg toPP.symm hab; simpa [f] using this
    rcases hF_irred.isUnit_or_isUnit hFab with ha | hb
    · exact Or.inl (by simpa using ha.map toPP)
    · exact Or.inr (by simpa using hb.map toPP)
  have hg_ne : g ≠ 0 := by intro h0; exact hG_ne (toPP.injective (by simpa [g] using h0))
  have hndvd_fg : ¬ f ∣ g := by
    intro ⟨q, hq⟩; apply hndvd; exact ⟨toPP.symm q, toPP.injective (by simpa [f, g] using hq)⟩
  have hf_deg : f.natDegree ≤ d := le_trans (toPP_natDegree_le F) hFd
  have hg_deg : g.natDegree ≤ d := le_trans (toPP_natDegree_le G) hGd
  have hf_cdeg : ∀ k, (f.coeff k).natDegree ≤ d := fun k => le_trans (toPP_coeff_natDegree_le F k) hFd
  have hg_cdeg : ∀ k, (g.coeff k).natDegree ≤ d := fun k => le_trans (toPP_coeff_natDegree_le G k) hGd
  have hZ_eval : ∀ pt ∈ Z,
      ((f.map (Polynomial.evalRingHom (pt 0))).eval (pt 1) = 0) ∧
      ((g.map (Polynomial.evalRingHom (pt 0))).eval (pt 1) = 0) := by
    intro pt hpt; obtain ⟨hF0, hG0⟩ := (Finset.mem_filter.mp hpt).2
    rw [eval_eq_eval_map_toPP] at hF0 hG0; exact ⟨hF0, hG0⟩
  by_cases hf0 : f.natDegree = 0
  · obtain ⟨u, hfu⟩ := Polynomial.natDegree_eq_zero.mp hf0
    have hu_irred : Irreducible u := by
      have hCu : Irreducible (Polynomial.C u) := hfu ▸ hf_irred
      refine ⟨fun hu_unit => hCu.not_isUnit (hu_unit.map Polynomial.C), ?_⟩
      intro a b hab
      have hCab : Polynomial.C u = Polynomial.C a * Polynomial.C b := by rw [hab, map_mul]
      rcases hCu.isUnit_or_isUnit hCab with ha | hb
      · exact Or.inl (Polynomial.isUnit_C.mp ha)
      · exact Or.inr (Polynomial.isUnit_C.mp hb)
    have hu_ne : u ≠ 0 := hu_irred.ne_zero
    have hu_deg : u.natDegree ≤ d := by have := hf_cdeg 0; rw [← hfu, Polynomial.coeff_C_zero] at this; exact this
    have hcard : Z.card ≤ u.roots.toFinset.card * d := by
      refine card_fiber_bound Z u.roots.toFinset d ?_ ?_
      · intro pt hpt; have h1 := (hZ_eval pt hpt).1
        rw [← hfu, Polynomial.map_C, Polynomial.eval_C] at h1
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hu_ne).mpr h1)
      · intro x₀ hx₀
        have hx₀_root : u.IsRoot x₀ := (Polynomial.mem_roots hu_ne).mp (Multiset.mem_toFinset.mp hx₀)
        have hlin_dvd_u : Polynomial.X - Polynomial.C x₀ ∣ u := Polynomial.dvd_iff_isRoot.mpr hx₀_root
        have hlin_not_unit : ¬ IsUnit (Polynomial.X - Polynomial.C x₀) := by
          intro hunit; have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
          have h1 := Polynomial.natDegree_X_sub_C x₀; omega
        have hu_dvd_lin : u ∣ Polynomial.X - Polynomial.C x₀ := by
          obtain ⟨w, hw⟩ := hlin_dvd_u
          rcases hu_irred.isUnit_or_isUnit hw with hlin_u | hw_u
          · exact absurd hlin_u hlin_not_unit
          · obtain ⟨v, hv⟩ := hw_u.exists_right_inv; exact ⟨v, by rw [hw, mul_assoc, hv, mul_one]⟩
        refine ⟨g.map (Polynomial.evalRingHom x₀), ?_, le_trans Polynomial.natDegree_map_le hg_deg, ?_⟩
        · intro hgz; apply hndvd_fg; rw [← hfu, Polynomial.C_dvd_iff_dvd_coeff]; intro k
          have hk : (g.coeff k).eval x₀ = 0 := by
            have := congrArg (fun p => p.coeff k) hgz; simpa [Polynomial.coeff_map] using this
          exact dvd_trans hu_dvd_lin (Polynomial.dvd_iff_isRoot.mpr hk)
        · intro pt hpt hpt0; rw [← hpt0]; exact (hZ_eval pt hpt).2
    have hX_le : u.roots.toFinset.card ≤ d :=
      le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' u) hu_deg)
    have hsq : Z.card ≤ d * d := le_trans hcard (Nat.mul_le_mul_right d hX_le)
    nlinarith
  · have hf_prim : f.IsPrimitive := isPrimitive_of_irreducible_natDegree_pos hf_irred hf0
    by_cases hg0 : g.natDegree = 0
    · obtain ⟨v, hgv⟩ := Polynomial.natDegree_eq_zero.mp hg0
      have hv_ne : v ≠ 0 := by intro h0; apply hg_ne; rw [← hgv, h0, map_zero]
      have hv_deg : v.natDegree ≤ d := by have := hg_cdeg 0; rw [← hgv, Polynomial.coeff_C_zero] at this; exact this
      have hcard : Z.card ≤ v.roots.toFinset.card * d := by
        refine card_fiber_bound Z v.roots.toFinset d ?_ ?_
        · intro pt hpt; have h2 := (hZ_eval pt hpt).2
          rw [← hgv, Polynomial.map_C, Polynomial.eval_C] at h2
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hv_ne).mpr h2)
        · intro x₀ _
          exact ⟨f.map (Polynomial.evalRingHom x₀), map_eval_ne_zero_of_isPrimitive hf_prim x₀,
            le_trans Polynomial.natDegree_map_le hf_deg, fun pt hpt hpt0 => by rw [← hpt0]; exact (hZ_eval pt hpt).1⟩
      have hX_le : v.roots.toFinset.card ≤ d :=
        le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' v) hv_deg)
      have hsq : Z.card ≤ d * d := le_trans hcard (Nat.mul_le_mul_right d hX_le)
      nlinarith
    · set R : Polynomial ℝ := f.resultant g
      have hR_ne : R ≠ 0 := by
        let ι := algebraMap (Polynomial ℝ) (RatFunc ℝ)
        have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ)
        have hfK_irred : Irreducible (f.map ι) :=
          hf_prim.irreducible_iff_irreducible_map_fraction_map.mp hf_irred
        have hndvdK : ¬ f.map ι ∣ g.map ι := by
          rwa [← hf_prim.dvd_iff_fraction_map_dvd_fraction_map (RatFunc ℝ)]
        have hcopK : IsCoprime (f.map ι) (g.map ι) := hfK_irred.coprime_iff_not_dvd.mpr hndvdK
        have hresK_ne : (f.map ι).resultant (g.map ι) ≠ 0 :=
          Polynomial.resultant_ne_zero (f.map ι) (g.map ι) hcopK
        have hmap_res : ι R = (f.map ι).resultant (g.map ι) := by
          dsimp only [R]
          rw [← Polynomial.resultant_map_map f g f.natDegree g.natDegree ι,
            Polynomial.natDegree_map_eq_of_injective hι_inj,
            Polynomial.natDegree_map_eq_of_injective hι_inj]
        intro h0; apply hresK_ne; rw [← hmap_res, h0, map_zero]
      have hR_deg : R.natDegree ≤ 2 * d ^ 2 := natDegree_resultant_le hf_deg hg_deg hf_cdeg hg_cdeg
      obtain ⟨p, q, _, _, hbez⟩ :=
        Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hf0)
      have hcard : Z.card ≤ R.roots.toFinset.card * d := by
        refine card_fiber_bound Z R.roots.toFinset d ?_ ?_
        · intro pt hpt; obtain ⟨hF0, hG0⟩ := hZ_eval pt hpt
          let φ : Polynomial (Polynomial ℝ) →+* ℝ :=
            (Polynomial.evalRingHom (pt 1)).comp (Polynomial.mapRingHom (Polynomial.evalRingHom (pt 0)))
          have hφ := congrArg φ hbez
          simp only [map_add, map_mul, φ, RingHom.comp_apply, Polynomial.coe_mapRingHom,
            Polynomial.coe_evalRingHom, Polynomial.map_C, Polynomial.eval_C] at hφ
          rw [hF0, hG0] at hφ
          have hR0 : R.eval (pt 0) = 0 := by simpa [R] using hφ.symm
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR_ne).mpr hR0)
        · intro x₀ _
          exact ⟨f.map (Polynomial.evalRingHom x₀), map_eval_ne_zero_of_isPrimitive hf_prim x₀,
            le_trans Polynomial.natDegree_map_le hf_deg, fun pt hpt hpt0 => by rw [← hpt0]; exact (hZ_eval pt hpt).1⟩
      have hX_le : R.roots.toFinset.card ≤ 2 * d ^ 2 :=
        le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' R) hR_deg)
      have hcube : Z.card ≤ (2 * d ^ 2) * d := le_trans hcard (Nat.mul_le_mul_right d hX_le)
      nlinarith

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
    rw [fin2_finsupp_sum, fin2_finsupp_sum]; fin_cases k <;> simp <;> omega
  have htot : (pderiv k F).totalDegree = m.sum (fun _ n => n) := hmeq
  omega

private lemma pderiv1_ne_zero_of_root {F : MvPolynomial (Fin 2) ℝ}
    (hF : Irreducible F) (hdeg : 2 ≤ F.totalDegree) {p : ℝ²}
    (hp : eval (fun i => p i) F = 0) : pderiv 1 F ≠ 0 := by
  intro hzero
  have hm1_zero : ∀ s ∈ F.support, s 1 = 0 := by
    intro s hs; by_contra hs1
    let s' : Fin 2 →₀ ℕ := s - Finsupp.single 1 1
    have hs_eq : s' + Finsupp.single 1 1 = s := by
      ext i; simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      fin_cases i
      · simp
      · simp; omega
    have hcm : MvPolynomial.coeff s' (pderiv 1 F) = 0 := by rw [hzero, MvPolynomial.coeff_zero]
    rw [MvPolynomial.coeff_pderiv, hs_eq] at hcm
    have hFc : MvPolynomial.coeff s F ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hpos : (0 : ℝ) < (s' 1 : ℝ) + 1 := by positivity
    exact mul_ne_zero hFc hpos.ne' hcm
  have hdegY : (toPP F).natDegree = 0 := by
    have hle : (toPP F).natDegree ≤ 0 := by
      conv_lhs => rw [F.as_sum]
      rw [map_sum]
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun s hs => ?_⟩
      simp only [Function.comp_apply, toPP_monomial, hm1_zero s hs]
      exact Polynomial.natDegree_monomial_le _
    omega
  obtain ⟨u, hfu⟩ := Polynomial.natDegree_eq_zero.mp hdegY
  have hu_irred : Irreducible u := by
    have hf_irred : Irreducible (toPP F) := by
      refine ⟨fun hu => hF.not_isUnit (by simpa using hu.map toPP.symm), ?_⟩
      intro a b hab
      have hFab : F = toPP.symm a * toPP.symm b := by have := congrArg toPP.symm hab; simpa using this
      rcases hF.isUnit_or_isUnit hFab with ha | hb
      · exact Or.inl (by simpa using ha.map toPP)
      · exact Or.inr (by simpa using hb.map toPP)
    have hCu : Irreducible (Polynomial.C u) := hfu ▸ hf_irred
    refine ⟨fun hu_unit => hCu.not_isUnit (hu_unit.map Polynomial.C), ?_⟩
    intro a b hab
    have hCab : Polynomial.C u = Polynomial.C a * Polynomial.C b := by rw [hab, map_mul]
    rcases hCu.isUnit_or_isUnit hCab with ha | hb
    · exact Or.inl (Polynomial.isUnit_C.mp ha)
    · exact Or.inr (Polynomial.isUnit_C.mp hb)
  have hu_root : u.IsRoot (p 0) := by
    have hev := eval_eq_eval_map_toPP F p
    rw [hp, ← hfu, Polynomial.map_C, Polynomial.eval_C] at hev; exact hev.symm
  obtain ⟨w, hw⟩ := Polynomial.dvd_iff_isRoot.mpr hu_root
  have hlin_nu : ¬ IsUnit (Polynomial.X - Polynomial.C (p 0)) := by
    intro hunit; have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    have h1 := Polynomial.natDegree_X_sub_C (p 0); omega
  have hw_unit : IsUnit w := (hu_irred.isUnit_or_isUnit hw).resolve_left hlin_nu
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hw_unit
  have hF_eq : F = (MvPolynomial.X 0 - MvPolynomial.C (p 0)) * MvPolynomial.C c := by
    apply toPP.injective
    have h1 : toPP (MvPolynomial.X 0 - MvPolynomial.C (p 0)) =
        Polynomial.C (Polynomial.X - Polynomial.C (p 0)) := by simp [toPP, toPPFun]
    have h2 : toPP (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by simp [toPP, toPPFun]
    rw [map_mul, h1, h2, ← Polynomial.C_mul, hc, ← hw, hfu]
  have hF_le : F.totalDegree ≤ 1 := by
    rw [hF_eq]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, add_zero, sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
    simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]
  omega

private lemma singular_locus_card_le {d : ℕ} {S : Finset ℝ²} {F : MvPolynomial (Fin 2) ℝ}
    (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (hd : F.totalDegree ≤ d) :
    (S.filter (fun p => eval (fun i => p i) F = 0 ∧ eval (fun i => p i) (pderiv 1 F) = 0)).card ≤
      2 * d ^ 3 + d ^ 2 := by
  by_cases hne : (S.filter (fun p => eval (fun i => p i) F = 0 ∧
      eval (fun i => p i) (pderiv 1 F) = 0)).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have hpd1_ne : pderiv 1 F ≠ 0 := pderiv1_ne_zero_of_root hF h2 (Finset.mem_filter.mp hp₀).2.1
    have hpd1_lt : (pderiv 1 F).totalDegree < F.totalDegree := pderiv_totalDegree_lt hpd1_ne
    have hndvd : ¬ F ∣ pderiv 1 F := by
      rintro ⟨Q, hQ⟩
      have hQne : Q ≠ 0 := by intro h0; apply hpd1_ne; rw [hQ, h0, mul_zero]
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain hF.ne_zero hQne
      rw [← hQ] at hmul; omega
    exact coprime_common_zeros_card_le d S F (pderiv 1 F) hF hpd1_ne hndvd hd (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne]; simp

private lemma mem_line_of_collinear {a b c : ℝ²} (hab : a ≠ b)
    (hcol : Collinear ℝ ({a, b, c} : Set ℝ²)) : c ∈ line[ℝ, a, b] := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show a ∈ ({a, b, c} : Set ℝ²) by simp)).mp hcol
  obtain ⟨r₁, hr₁⟩ := hv b (by simp)
  obtain ⟨r₂, hr₂⟩ := hv c (by simp)
  have hr₁0 : r₁ ≠ 0 := by intro h0; rw [h0, zero_smul, zero_vadd] at hr₁; exact hab hr₁.symm
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨r₂ * r₁⁻¹, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  simp only [vadd_eq_add] at hr₁ hr₂
  rw [hr₁, hr₂]
  have hcancel : (r₂ * r₁⁻¹) * r₁ = r₂ := by field_simp [hr₁0]
  rw [smul_add, smul_smul, hcancel]
  module

theorem h1 :
    ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ S : Finset ℝ², S.card ≤ n →
        ∀ F G H : MvPolynomial (Fin 2) ℝ,
          Irreducible F → Irreducible G → Irreducible H →
          2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
          F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
          ∀ T : Finset (S × S × S), δ * (n : ℝ) ^ 2 ≤ (T.card : ℝ) →
            (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
            (∀ t ∈ T, eval (fun i => (t.1 : ℝ²) i) F = 0 ∧
              eval (fun i => (t.2.1 : ℝ²) i) G = 0 ∧
              eval (fun i => (t.2.2 : ℝ²) i) H = 0 ∧
              (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
              (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
              Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
            ∃ T1 ⊆ T, (δ / 2) * (n : ℝ) ^ 2 ≤ (T1.card : ℝ) ∧
              ∀ t ∈ T1,
                eval (fun i => (t.1 : ℝ²) i) (pderiv 1 F) ≠ 0 ∧
                eval (fun i => (t.2.1 : ℝ²) i) (pderiv 1 G) ≠ 0 ∧
                eval (fun i => (t.2.2 : ℝ²) i) (pderiv 1 H) ≠ 0 := by
  intro d δ hδ
  let C : ℕ := 2 * d ^ 3 + d ^ 2
  refine ⟨Nat.ceil (6 * (C : ℝ) / δ) + 1, ?_⟩
  intro n hn S hS F G H hFi hGi hHi hF2 hG2 hH2 hFd hGd hHd T hT hInj hTri
  let VF := S.filter (fun p => eval (fun i => p i) F = 0 ∧ eval (fun i => p i) (pderiv 1 F) = 0)
  let VG := S.filter (fun p => eval (fun i => p i) G = 0 ∧ eval (fun i => p i) (pderiv 1 G) = 0)
  let VH := S.filter (fun p => eval (fun i => p i) H = 0 ∧ eval (fun i => p i) (pderiv 1 H) = 0)
  let V := VF ∪ (VG ∪ VH)
  have hV_card : V.card ≤ 3 * C := by
    have h1 : VF.card ≤ C := singular_locus_card_le hFi hF2 hFd (S := S)
    have h2 : VG.card ≤ C := singular_locus_card_le hGi hG2 hGd (S := S)
    have h3 : VH.card ≤ C := singular_locus_card_le hHi hH2 hHd (S := S)
    have hu1 := Finset.card_union_le VF (VG ∪ VH)
    have hu2 := Finset.card_union_le VG VH
    linarith
  let Bv (v : ℝ²) := T.filter (fun t => (t.1 : ℝ²) = v ∨ (t.2.1 : ℝ²) = v ∨ (t.2.2 : ℝ²) = v)
  have hBv_card : ∀ v ∈ V, (Bv v).card ≤ n := by
    intro v _
    have himg_sub : (Bv v).image (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) ⊆
        S.image (fun w => line[ℝ, v, w]) := by
      intro L hL
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨htT, htv⟩ := Finset.mem_filter.mp ht
      obtain ⟨_, _, _, h01, h02, _, hcol⟩ := hTri t htT
      have hne01 : (t.1 : ℝ²) ≠ (t.2.1 : ℝ²) := fun h => h01 (congrArg (fun p : ℝ² => p 0) h)
      have hne02 : (t.1 : ℝ²) ≠ (t.2.2 : ℝ²) := fun h => h02 (congrArg (fun p : ℝ² => p 0) h)
      rcases htv with h1 | h2 | h3
      · exact Finset.mem_image.mpr ⟨(t.2.1 : ℝ²), t.2.1.2, by rw [h1]⟩
      · exact Finset.mem_image.mpr ⟨(t.1 : ℝ²), t.1.2, by rw [h2, Set.pair_comm]⟩
      · refine Finset.mem_image.mpr ⟨(t.1 : ℝ²), t.1.2, ?_⟩
        have hmem3 : (t.2.2 : ℝ²) ∈ line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] := mem_line_of_collinear hne01 hcol
        have hline : line[ℝ, (t.2.2 : ℝ²), (t.1 : ℝ²)] = line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne hmem3 (left_mem_affineSpan_pair _ _ _) hne02.symm
        rw [← h3, hline]
    have hInjBv : (Bv v : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) :=
      hInj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    calc (Bv v).card = ((Bv v).image (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)])).card :=
          (Finset.card_image_of_injOn hInjBv).symm
      _ ≤ (S.image (fun w => line[ℝ, v, w])).card := Finset.card_le_card himg_sub
      _ ≤ S.card := Finset.card_image_le
      _ ≤ n := hS
  let Bad := T.filter (fun t => (t.1 : ℝ²) ∈ V ∨ (t.2.1 : ℝ²) ∈ V ∨ (t.2.2 : ℝ²) ∈ V)
  let T1 := T.filter (fun t => ¬ ((t.1 : ℝ²) ∈ V ∨ (t.2.1 : ℝ²) ∈ V ∨ (t.2.2 : ℝ²) ∈ V))
  have hBad_sub : Bad ⊆ V.biUnion Bv := by
    intro t ht
    obtain ⟨htT, htV⟩ := Finset.mem_filter.mp ht
    rcases htV with h1 | h2 | h3
    · exact Finset.mem_biUnion.mpr ⟨(t.1 : ℝ²), h1, Finset.mem_filter.mpr ⟨htT, Or.inl rfl⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(t.2.1 : ℝ²), h2, Finset.mem_filter.mpr ⟨htT, Or.inr (Or.inl rfl)⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(t.2.2 : ℝ²), h3, Finset.mem_filter.mpr ⟨htT, Or.inr (Or.inr rfl)⟩⟩
  have hBad_card : Bad.card ≤ (3 * C) * n := by
    calc Bad.card ≤ (V.biUnion Bv).card := Finset.card_le_card hBad_sub
      _ ≤ ∑ v ∈ V, (Bv v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ V, n := Finset.sum_le_sum hBv_card
      _ = V.card * n := by simp
      _ ≤ (3 * C) * n := Nat.mul_le_mul_right n hV_card
  have hT1_card : (δ / 2) * (n : ℝ) ^ 2 ≤ (T1.card : ℝ) := by
    have hsplit : (Bad.card : ℝ) + (T1.card : ℝ) = (T.card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := T)
        (p := fun t => (t.1 : ℝ²) ∈ V ∨ (t.2.1 : ℝ²) ∈ V ∨ (t.2.2 : ℝ²) ∈ V)
    have hBadR : (Bad.card : ℝ) ≤ (3 * (C : ℝ)) * (n : ℝ) := by exact_mod_cast hBad_card
    have hceil : 6 * (C : ℝ) / δ ≤ (n : ℝ) := by
      have h1n : Nat.ceil (6 * (C : ℝ) / δ) ≤ n := le_trans (Nat.le_succ _) hn
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1n)
    have h6C : 6 * (C : ℝ) ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).mp hceil
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨T1, Finset.filter_subset _ _, hT1_card, ?_⟩
  intro t ht
  obtain ⟨htT, hnotV⟩ := Finset.mem_filter.mp ht
  push Not at hnotV
  obtain ⟨hF0, hG0, hH0, _⟩ := hTri t htT
  refine ⟨?_, ?_, ?_⟩
  · intro h0; exact hnotV.1 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨t.1.2, hF0, h0⟩))
  · intro h0; exact hnotV.2.1 (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨t.2.1.2, hG0, h0⟩)))
  · intro h0; exact hnotV.2.2 (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨t.2.2.2, hH0, h0⟩)))

end ScratchR1H2R1H2R1H1R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2.H1 := ScratchR1H2R1H2R1H1R2H1.h1
