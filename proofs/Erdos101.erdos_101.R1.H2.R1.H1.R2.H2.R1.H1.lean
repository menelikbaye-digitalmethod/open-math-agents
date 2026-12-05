import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1
import Mathlib

/-!
# Proofs of `H1` and `H2` for `Erdos101.erdos_101.R1.H2.R1.H1.R2.H2.R1`
Smooth/non-vertical locus bound `{∂F/∂y = 0}` via `Polynomial.resultant` and `80 * |B| * |S|^2`
quadruple-incidence excision bound.
Credit: @DPS0340
-/

namespace ScratchR1H2R1H1R2H2R1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical Polynomial

private def QRel (S : Finset ℝ²) (u v : ℝ² × ℝ²) : Prop :=
  ∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
    line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
    z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]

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
    have hint : ((Equiv.Perm.sign σ : ℤ) : Polynomial ℝ) = Polynomial.C (Equiv.Perm.sign σ : ℝ) := by
      simp
    rw [hint]
    exact Polynomial.natDegree_C_mul_le _ _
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
          ext i
          fin_cases i
          · exact h0₁.trans h0₂.symm
          · exact h1
        have himg : Fib.image (fun pt : ℝ² => pt 1) ⊆ q.roots.toFinset := by
          intro y hy
          obtain ⟨pt, hpt, rfl⟩ := Finset.mem_image.mp hy
          have hptZ : pt ∈ Z := (Finset.mem_filter.mp hpt).1
          have hpt0 : pt 0 = x₀ := (Finset.mem_filter.mp hpt).2
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq0).mpr (hqroot pt hptZ hpt0))
        calc Fib.card = (Fib.image (fun pt : ℝ² => pt 1)).card :=
              (Finset.card_image_of_injOn hinj).symm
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
      have := congrArg toPP.symm hab
      simpa [f] using this
    rcases hF_irred.isUnit_or_isUnit hFab with ha | hb
    · exact Or.inl (by simpa using ha.map toPP)
    · exact Or.inr (by simpa using hb.map toPP)
  have hg_ne : g ≠ 0 := by
    intro h0; exact hG_ne (toPP.injective (by simpa [g] using h0))
  have hndvd_fg : ¬ f ∣ g := by
    intro ⟨q, hq⟩
    apply hndvd
    refine ⟨toPP.symm q, toPP.injective ?_⟩
    simpa [f, g] using hq
  have hf_deg : f.natDegree ≤ d := le_trans (toPP_natDegree_le F) hFd
  have hg_deg : g.natDegree ≤ d := le_trans (toPP_natDegree_le G) hGd
  have hf_cdeg : ∀ k, (f.coeff k).natDegree ≤ d := fun k => le_trans (toPP_coeff_natDegree_le F k) hFd
  have hg_cdeg : ∀ k, (g.coeff k).natDegree ≤ d := fun k => le_trans (toPP_coeff_natDegree_le G k) hGd
  have hZ_eval : ∀ pt ∈ Z,
      ((f.map (Polynomial.evalRingHom (pt 0))).eval (pt 1) = 0) ∧
      ((g.map (Polynomial.evalRingHom (pt 0))).eval (pt 1) = 0) := by
    intro pt hpt
    obtain ⟨hF0, hG0⟩ := (Finset.mem_filter.mp hpt).2
    rw [eval_eq_eval_map_toPP] at hF0 hG0
    exact ⟨hF0, hG0⟩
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
    have hu_deg : u.natDegree ≤ d := by
      have := hf_cdeg 0; rw [← hfu, Polynomial.coeff_C_zero] at this; exact this
    have hcard : Z.card ≤ u.roots.toFinset.card * d := by
      refine card_fiber_bound Z u.roots.toFinset d ?_ ?_
      · intro pt hpt
        have h1 := (hZ_eval pt hpt).1
        rw [← hfu, Polynomial.map_C, Polynomial.eval_C] at h1
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hu_ne).mpr h1)
      · intro x₀ hx₀
        have hx₀_root : u.IsRoot x₀ := (Polynomial.mem_roots hu_ne).mp (Multiset.mem_toFinset.mp hx₀)
        have hlin_dvd_u : Polynomial.X - Polynomial.C x₀ ∣ u := Polynomial.dvd_iff_isRoot.mpr hx₀_root
        have hlin_not_unit : ¬ IsUnit (Polynomial.X - Polynomial.C x₀) := by
          intro hunit
          have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
          have h1 := Polynomial.natDegree_X_sub_C x₀
          omega
        have hu_dvd_lin : u ∣ Polynomial.X - Polynomial.C x₀ := by
          obtain ⟨w, hw⟩ := hlin_dvd_u
          rcases hu_irred.isUnit_or_isUnit hw with hlin_u | hw_u
          · exact absurd hlin_u hlin_not_unit
          · obtain ⟨v, hv⟩ := hw_u.exists_right_inv
            exact ⟨v, by rw [hw, mul_assoc, hv, mul_one]⟩
        refine ⟨g.map (Polynomial.evalRingHom x₀), ?_, le_trans Polynomial.natDegree_map_le hg_deg, ?_⟩
        · intro hgz
          apply hndvd_fg
          rw [← hfu, Polynomial.C_dvd_iff_dvd_coeff]
          intro k
          have hk : (g.coeff k).eval x₀ = 0 := by
            have := congrArg (fun p => p.coeff k) hgz
            simpa [Polynomial.coeff_map] using this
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
      have hv_deg : v.natDegree ≤ d := by
        have := hg_cdeg 0; rw [← hgv, Polynomial.coeff_C_zero] at this; exact this
      have hcard : Z.card ≤ v.roots.toFinset.card * d := by
        refine card_fiber_bound Z v.roots.toFinset d ?_ ?_
        · intro pt hpt
          have h2 := (hZ_eval pt hpt).2
          rw [← hgv, Polynomial.map_C, Polynomial.eval_C] at h2
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hv_ne).mpr h2)
        · intro x₀ _
          refine ⟨f.map (Polynomial.evalRingHom x₀),
            map_eval_ne_zero_of_isPrimitive hf_prim x₀,
            le_trans Polynomial.natDegree_map_le hf_deg, ?_⟩
          intro pt hpt hpt0; rw [← hpt0]; exact (hZ_eval pt hpt).1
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
        have hcopK : IsCoprime (f.map ι) (g.map ι) :=
          hfK_irred.coprime_iff_not_dvd.mpr hndvdK
        have hresK_ne : (f.map ι).resultant (g.map ι) ≠ 0 :=
          Polynomial.resultant_ne_zero (f.map ι) (g.map ι) hcopK
        have hmap_res : ι R = (f.map ι).resultant (g.map ι) := by
          dsimp only [R]
          rw [← Polynomial.resultant_map_map f g f.natDegree g.natDegree ι,
            Polynomial.natDegree_map_eq_of_injective hι_inj,
            Polynomial.natDegree_map_eq_of_injective hι_inj]
        intro h0; apply hresK_ne; rw [← hmap_res, h0, map_zero]
      have hR_deg : R.natDegree ≤ 2 * d ^ 2 :=
        natDegree_resultant_le hf_deg hg_deg hf_cdeg hg_cdeg
      obtain ⟨p, q, _, _, hbez⟩ :=
        Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hf0)
      have hcard : Z.card ≤ R.roots.toFinset.card * d := by
        refine card_fiber_bound Z R.roots.toFinset d ?_ ?_
        · intro pt hpt
          obtain ⟨hF0, hG0⟩ := hZ_eval pt hpt
          let φ : Polynomial (Polynomial ℝ) →+* ℝ :=
            (Polynomial.evalRingHom (pt 1)).comp (Polynomial.mapRingHom (Polynomial.evalRingHom (pt 0)))
          have hφ := congrArg φ hbez
          simp only [map_add, map_mul, φ, RingHom.comp_apply, Polynomial.coe_mapRingHom,
            Polynomial.coe_evalRingHom, Polynomial.map_C, Polynomial.eval_C] at hφ
          rw [hF0, hG0] at hφ
          have hR0 : R.eval (pt 0) = 0 := by simpa [R] using hφ.symm
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR_ne).mpr hR0)
        · intro x₀ _
          refine ⟨f.map (Polynomial.evalRingHom x₀),
            map_eval_ne_zero_of_isPrimitive hf_prim x₀,
            le_trans Polynomial.natDegree_map_le hf_deg, ?_⟩
          intro pt hpt hpt0; rw [← hpt0]; exact (hZ_eval pt hpt).1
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
    rw [fin2_finsupp_sum, fin2_finsupp_sum]
    fin_cases k <;> simp <;> omega
  have htot : (pderiv k F).totalDegree = m.sum (fun _ n => n) := hmeq
  omega

private lemma pderiv1_ne_zero_of_root {F : MvPolynomial (Fin 2) ℝ}
    (hF : Irreducible F) (hdeg : 2 ≤ F.totalDegree) {p : ℝ²}
    (hp : eval (fun i => p i) F = 0) : pderiv 1 F ≠ 0 := by
  intro hzero
  have hm1_zero : ∀ s ∈ F.support, s 1 = 0 := by
    intro s hs
    by_contra hs1
    let s' : Fin 2 →₀ ℕ := s - Finsupp.single 1 1
    have hs_eq : s' + Finsupp.single 1 1 = s := by
      ext i
      simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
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
      have hFab : F = toPP.symm a * toPP.symm b := by
        have := congrArg toPP.symm hab; simpa using this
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
    rw [hp, ← hfu, Polynomial.map_C, Polynomial.eval_C] at hev
    exact hev.symm
  obtain ⟨w, hw⟩ := Polynomial.dvd_iff_isRoot.mpr hu_root
  have hlin_nu : ¬ IsUnit (Polynomial.X - Polynomial.C (p 0)) := by
    intro hunit
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    have h1 := Polynomial.natDegree_X_sub_C (p 0)
    omega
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

theorem h1 :
    ∀ d : ℕ, ∃ K : ℕ, ∀ S : Finset ℝ²,
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        (S.filter (fun p => eval (fun i => p i) (pderiv 1 F) = 0)).card ≤ K := by
  intro d
  refine ⟨2 * d ^ 3 + d ^ 2, ?_⟩
  intro S F hF h4 hd hSF
  by_cases hSne : S.Nonempty
  · obtain ⟨p₀, hp₀S⟩ := hSne
    have hpd1_ne : pderiv 1 F ≠ 0 := pderiv1_ne_zero_of_root hF (by omega) (hSF p₀ hp₀S)
    have hpd1_lt : (pderiv 1 F).totalDegree < F.totalDegree := pderiv_totalDegree_lt hpd1_ne
    have hndvd : ¬ F ∣ pderiv 1 F := by
      rintro ⟨Q, hQ⟩
      have hQne : Q ≠ 0 := by intro h0; apply hpd1_ne; rw [hQ, h0, mul_zero]
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain hF.ne_zero hQne
      rw [← hQ] at hmul
      omega
    have heq : S.filter (fun p => eval (fun i => p i) (pderiv 1 F) = 0) =
        S.filter (fun p => eval (fun i => p i) F = 0 ∧ eval (fun i => p i) (pderiv 1 F) = 0) := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hpS, hpd⟩ => ⟨hpS, hSF p hpS, hpd⟩, fun ⟨hpS, _, hpd⟩ => ⟨hpS, hpd⟩⟩
    rw [heq]
    exact coprime_common_zeros_card_le d S F (pderiv 1 F) hF hpd1_ne hndvd hd (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    subst hSne; simp

private lemma collinear_finset_of_subset_line {T : Finset ℝ²} {a b : ℝ²}
    (hT : ∀ p ∈ T, p ∈ line[ℝ, a, b]) : Collinear ℝ (T : Set ℝ²) := by
  have hgen : ∀ U : Finset ℝ², (∀ p ∈ U, p ∈ line[ℝ, a, b]) →
      Collinear ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simpa using collinear_pair ℝ a b
    | @insert p U hp ih =>
      intro hU
      have hU' := ih (fun q hq => hU q (Finset.mem_insert_of_mem hq))
      have hpL : p ∈ line[ℝ, a, b] := hU p (Finset.mem_insert_self p U)
      have hsub : ({a, b} : Set ℝ²) ⊆ (U : Set ℝ²) ∪ ({a, b} : Set ℝ²) := Set.subset_union_right
      have hmem : p ∈ affineSpan ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) :=
        affineSpan_mono ℝ hsub hpL
      rw [Finset.coe_insert, Set.insert_union]
      exact (collinear_insert_iff_of_mem_affineSpan hmem).mpr hU'
  exact (hgen T hT).subset Set.subset_union_left

private lemma line_card_le_four {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hcap (T : Set ℝ²) (Finset.coe_subset.mpr (hTsub.trans (Finset.filter_subset _ _)))
  · exact T.finite_toSet
  · rw [Set.ncard_coe_finset]; exact hTcard
  · exact collinear_finset_of_subset_line (fun p hp => (Finset.mem_filter.mp (hTsub hp)).2)

private lemma quad_deg_le_sixteen {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (v : ℝ² × ℝ²) :
    ((S ×ˢ S).filter (fun u => QRel S u v)).card ≤ 16 * S.card := by
  let cover := S.biUnion (fun z =>
    (S.filter (fun p => p ∈ line[ℝ, v.1, z])) ×ˢ (S.filter (fun p => p ∈ line[ℝ, v.2, z])))
  have hsub : (S ×ˢ S).filter (fun u => QRel S u v) ⊆ cover := by
    intro u hu
    obtain ⟨huP, z, hzS, _, _, _, hzv1, _, hzv2, _, hzL1, hzL2⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu1S, hu2S⟩ := Finset.mem_product.mp huP
    refine Finset.mem_biUnion.mpr ⟨z, hzS, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · have hline : line[ℝ, v.1, z] = line[ℝ, u.1, v.1] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair _ _ _) hzL1 hzv1.symm
      exact Finset.mem_filter.mpr ⟨hu1S, hline ▸ left_mem_affineSpan_pair _ _ _⟩
    · have hline : line[ℝ, v.2, z] = line[ℝ, u.2, v.2] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair _ _ _) hzL2 hzv2.symm
      exact Finset.mem_filter.mpr ⟨hu2S, hline ▸ left_mem_affineSpan_pair _ _ _⟩
  calc ((S ×ˢ S).filter (fun u => QRel S u v)).card
      ≤ cover.card := Finset.card_le_card hsub
    _ ≤ ∑ z ∈ S, ((S.filter (fun p => p ∈ line[ℝ, v.1, z])) ×ˢ
        (S.filter (fun p => p ∈ line[ℝ, v.2, z]))).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ S, 16 := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [Finset.card_product]
        have h1 := line_card_le_four hcap v.1 z
        have h2 := line_card_le_four hcap v.2 z
        nlinarith
    _ = 16 * S.card := by simp [mul_comm]

theorem h2 :
    ∀ S B : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) → B ⊆ S →
      ∀ Good : Finset (ℝ² × ℝ²), Good ⊆ S ×ˢ S →
        (∑ v ∈ Good, ((S ×ˢ S).filter (fun u => QRel S u v)).card) ≤
          (∑ v ∈ Good.filter (fun v => v.1 ∈ S \ B ∧ v.2 ∈ S \ B),
            (((S \ B) ×ˢ (S \ B)).filter (fun u => QRel (S \ B) u v)).card) +
          80 * B.card * S.card ^ 2 := by
  intro S B hcap hBS Good hGood
  let S' := S \ B
  let Good' := Good.filter (fun v => v.1 ∈ S' ∧ v.2 ∈ S')
  let E := (Good ×ˢ (S ×ˢ S)).filter (fun p => QRel S p.2 p.1)
  let E' := (Good' ×ˢ (S' ×ˢ S')).filter (fun p => QRel S' p.2 p.1)
  have hEcard : E.card = ∑ v ∈ Good, ((S ×ˢ S).filter (fun u => QRel S u v)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
  have hE'card : E'.card = ∑ v ∈ Good', ((S' ×ˢ S').filter (fun u => QRel S' u v)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
  have hQsym : ∀ u v, QRel S u v → QRel S v u := by
    rintro u v ⟨z, hz, h1, h2, h3, h4, h5, h6, hne, hl1, hl2⟩
    have hL1 : line[ℝ, v.1, u.1] = line[ℝ, u.1, v.1] := by simp [Set.pair_comm]
    have hL2 : line[ℝ, v.2, u.2] = line[ℝ, u.2, v.2] := by simp [Set.pair_comm]
    exact ⟨z, hz, h1.symm, h2.symm, h4, h3, h6, h5, by rw [hL1, hL2]; exact hne,
      by rwa [hL1], by rwa [hL2]⟩
  let Ev1 := ((B ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun p => QRel S p.2 p.1)
  let Ev2 := ((S ×ˢ B) ×ˢ (S ×ˢ S)).filter (fun p => QRel S p.2 p.1)
  let Eu1 := ((S ×ˢ S) ×ˢ (B ×ˢ S)).filter (fun p => QRel S p.2 p.1)
  let Eu2 := ((S ×ˢ S) ×ˢ (S ×ˢ B)).filter (fun p => QRel S p.2 p.1)
  let Ez := ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun p =>
    ∃ z ∈ B, p.2.1 ≠ p.1.1 ∧ p.2.2 ≠ p.1.2 ∧ z ≠ p.2.1 ∧ z ≠ p.1.1 ∧ z ≠ p.2.2 ∧ z ≠ p.1.2 ∧
      line[ℝ, p.2.1, p.1.1] ≠ line[ℝ, p.2.2, p.1.2] ∧
      z ∈ line[ℝ, p.2.1, p.1.1] ∧ z ∈ line[ℝ, p.2.2, p.1.2])
  have hcov : E ⊆ E' ∪ (Ev1 ∪ (Ev2 ∪ (Eu1 ∪ (Eu2 ∪ Ez)))) := by
    intro p hp
    obtain ⟨hpP, hQp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hvG, huS⟩ := Finset.mem_product.mp hpP
    have hvS := hGood hvG
    obtain ⟨hv1S, hv2S⟩ := Finset.mem_product.mp hvS
    obtain ⟨hu1S, hu2S⟩ := Finset.mem_product.mp huS
    by_cases hv1B : p.1.1 ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hv1B, hv2S⟩, huS⟩, hQp⟩))
    by_cases hv2B : p.1.2 ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hv1S, hv2B⟩, huS⟩, hQp⟩)))
    by_cases hu1B : p.2.1 ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hvS, Finset.mem_product.mpr ⟨hu1B, hu2S⟩⟩, hQp⟩))))
    by_cases hu2B : p.2.2 ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hvS, Finset.mem_product.mpr ⟨hu1S, hu2B⟩⟩, hQp⟩)))))
    obtain ⟨z, hzS, hrest⟩ := hQp
    by_cases hzB : z ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hvS, huS⟩, z, hzB, hrest⟩)))))
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hvG, Finset.mem_sdiff.mpr ⟨hv1S, hv1B⟩, Finset.mem_sdiff.mpr ⟨hv2S, hv2B⟩⟩,
         Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hu1S, hu1B⟩, Finset.mem_sdiff.mpr ⟨hu2S, hu2B⟩⟩⟩,
        z, Finset.mem_sdiff.mpr ⟨hzS, hzB⟩, hrest⟩)
  have hEv1 : Ev1.card ≤ 16 * B.card * S.card ^ 2 := by
    rw [Finset.card_filter, Finset.sum_product]
    calc ∑ v ∈ B ×ˢ S, ∑ u ∈ S ×ˢ S, (if QRel S u v then 1 else 0)
        = ∑ v ∈ B ×ˢ S, ((S ×ˢ S).filter (fun u => QRel S u v)).card := by
          refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
      _ ≤ ∑ _v ∈ B ×ˢ S, (16 * S.card) := Finset.sum_le_sum fun v _ => quad_deg_le_sixteen hcap v
      _ = 16 * B.card * S.card ^ 2 := by simp [Finset.card_product]; ring
  have hEv2 : Ev2.card ≤ 16 * B.card * S.card ^ 2 := by
    rw [Finset.card_filter, Finset.sum_product]
    calc ∑ v ∈ S ×ˢ B, ∑ u ∈ S ×ˢ S, (if QRel S u v then 1 else 0)
        = ∑ v ∈ S ×ˢ B, ((S ×ˢ S).filter (fun u => QRel S u v)).card := by
          refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
      _ ≤ ∑ _v ∈ S ×ˢ B, (16 * S.card) := Finset.sum_le_sum fun v _ => quad_deg_le_sixteen hcap v
      _ = 16 * B.card * S.card ^ 2 := by simp [Finset.card_product]; ring
  have hEu1 : Eu1.card ≤ 16 * B.card * S.card ^ 2 := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    calc ∑ u ∈ B ×ˢ S, ∑ v ∈ S ×ˢ S, (if QRel S u v then 1 else 0)
        = ∑ u ∈ B ×ˢ S, ((S ×ˢ S).filter (fun v => QRel S u v)).card := by
          refine Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
      _ ≤ ∑ u ∈ B ×ˢ S, ((S ×ˢ S).filter (fun v => QRel S v u)).card := by
          refine Finset.sum_le_sum fun u _ => Finset.card_le_card fun v hv => by
            obtain ⟨hvS, hq⟩ := Finset.mem_filter.mp hv
            exact Finset.mem_filter.mpr ⟨hvS, hQsym u v hq⟩
      _ ≤ ∑ _u ∈ B ×ˢ S, (16 * S.card) := Finset.sum_le_sum fun u _ => quad_deg_le_sixteen hcap u
      _ = 16 * B.card * S.card ^ 2 := by simp [Finset.card_product]; ring
  have hEu2 : Eu2.card ≤ 16 * B.card * S.card ^ 2 := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    calc ∑ u ∈ S ×ˢ B, ∑ v ∈ S ×ˢ S, (if QRel S u v then 1 else 0)
        = ∑ u ∈ S ×ˢ B, ((S ×ˢ S).filter (fun v => QRel S u v)).card := by
          refine Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
      _ ≤ ∑ u ∈ S ×ˢ B, ((S ×ˢ S).filter (fun v => QRel S v u)).card := by
          refine Finset.sum_le_sum fun u _ => Finset.card_le_card fun v hv => by
            obtain ⟨hvS, hq⟩ := Finset.mem_filter.mp hv
            exact Finset.mem_filter.mpr ⟨hvS, hQsym u v hq⟩
      _ ≤ ∑ _u ∈ S ×ˢ B, (16 * S.card) := Finset.sum_le_sum fun u _ => quad_deg_le_sixteen hcap u
      _ = 16 * B.card * S.card ^ 2 := by simp [Finset.card_product]; ring
  have hEz : Ez.card ≤ 16 * B.card * S.card ^ 2 := by
    let cover := (B ×ˢ (S ×ˢ S)).biUnion (fun zu =>
      ((S.filter (fun p => p ∈ line[ℝ, zu.2.1, zu.1])) ×ˢ
        (S.filter (fun p => p ∈ line[ℝ, zu.2.2, zu.1]))).image (fun v => (v, zu.2)))
    have hsub : Ez ⊆ cover := by
      intro p hp
      obtain ⟨hpP, z, hzB, _, _, hzu1, _, hzu2, _, _, hzL1, hzL2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hvS, huS⟩ := Finset.mem_product.mp hpP
      obtain ⟨hv1S, hv2S⟩ := Finset.mem_product.mp hvS
      have hv1L : p.1.1 ∈ line[ℝ, p.2.1, z] := by
        have hline : line[ℝ, p.2.1, z] = line[ℝ, p.2.1, p.1.1] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) hzL1 hzu1.symm
        rw [hline]; exact right_mem_affineSpan_pair _ _ _
      have hv2L : p.1.2 ∈ line[ℝ, p.2.2, z] := by
        have hline : line[ℝ, p.2.2, z] = line[ℝ, p.2.2, p.1.2] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) hzL2 hzu2.symm
        rw [hline]; exact right_mem_affineSpan_pair _ _ _
      refine Finset.mem_biUnion.mpr ⟨(z, p.2), Finset.mem_product.mpr ⟨hzB, huS⟩,
        Finset.mem_image.mpr ⟨p.1, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hv1S, hv1L⟩, Finset.mem_filter.mpr ⟨hv2S, hv2L⟩⟩, rfl⟩⟩
    calc Ez.card ≤ cover.card := Finset.card_le_card hsub
      _ ≤ ∑ zu ∈ B ×ˢ (S ×ˢ S),
            (((S.filter (fun p => p ∈ line[ℝ, zu.2.1, zu.1])) ×ˢ
              (S.filter (fun p => p ∈ line[ℝ, zu.2.2, zu.1]))).image (fun v => (v, zu.2))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _zu ∈ B ×ˢ (S ×ˢ S), 16 := by
          refine Finset.sum_le_sum fun zu _ => ?_
          refine le_trans Finset.card_image_le ?_
          rw [Finset.card_product]
          have h1 := line_card_le_four hcap zu.2.1 zu.1
          have h2 := line_card_le_four hcap zu.2.2 zu.1
          nlinarith
      _ = 16 * B.card * S.card ^ 2 := by simp [Finset.card_product]; ring
  rw [← hEcard, ← hE'card]
  have h1 := Finset.card_le_card hcov
  have h2 := Finset.card_union_le E' (Ev1 ∪ (Ev2 ∪ (Eu1 ∪ (Eu2 ∪ Ez))))
  have h3 := Finset.card_union_le Ev1 (Ev2 ∪ (Eu1 ∪ (Eu2 ∪ Ez)))
  have h4 := Finset.card_union_le Ev2 (Eu1 ∪ (Eu2 ∪ Ez))
  have h5 := Finset.card_union_le Eu1 (Eu2 ∪ Ez)
  have h6 := Finset.card_union_le Eu2 Ez
  linarith

end ScratchR1H2R1H1R2H2R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1.H1 := ScratchR1H2R1H1R2H2R1.h1
