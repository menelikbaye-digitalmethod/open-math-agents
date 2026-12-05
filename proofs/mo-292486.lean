import OMAStatements.S_mo_292486

-- Credit: @kenja-b
-- The witness factors as 4 * 28723 * 58741.

namespace OMA.TauSeries

open PowerSeries PowerSeries.WithPiTopology

noncomputable def Δ : PowerSeries ℤ := X * ∏' (n : ℕ+), (1 - X ^ (n : ℕ)) ^ 24

noncomputable def τ (n : ℕ) : ℤ := PowerSeries.coeff n Δ

lemma multipliable : Multipliable fun n : ℕ+ ↦ ((1 - X ^ (n : ℕ)) ^ 24 : PowerSeries ℤ) :=
  multipliable_pnat_iff_multipliable_succ (f := fun n : ℕ ↦ ((1 - X ^ n) ^ 24 : PowerSeries ℤ))
    |>.mpr ((multipliable_one_sub_X_pow ℤ).pow 24)

lemma τ_zero : τ 0 = 0 := by simp [τ, Δ]

lemma τ_one : τ 1 = 1 := by
  obtain ⟨i, hi⟩ := by simpa using ((continuous_constantCoeff ℤ).tendsto _).comp multipliable.hasProd
  simp [τ, Δ, hi i]

lemma euler_product : Δ = X * pentagonalSeries ℤ ^ 24 := by
  unfold Δ
  congr 1
  rw [tprod_pnat_eq_tprod_succ (f := fun n => ((1 : PowerSeries ℤ) - X ^ n)^24)]
  rw [(multipliable_one_sub_X_pow ℤ).tprod_pow, tprod_one_sub_X_pow]

end OMA.TauSeries
namespace OMA.TauProduct
open PowerSeries PowerSeries.WithPiTopology

lemma dvd_prod_sub_one {ι : Type*} {R : Type*} [CommRing R] (a : R) (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, a ∣ f i - 1) : a ∣ (∏ i ∈ s, f i) - 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    have h1 := h i (Finset.mem_cons_self i s)
    have h2 := ih (fun j hj => h j (Finset.mem_cons_of_mem hj))
    have : f i * ∏ j ∈ s, f j - 1 = f i * ((∏ j ∈ s, f j) - 1) + (f i - 1) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right h2 _) h1

noncomputable def fp (N : ℕ) : PowerSeries ℤ := ∏ i ∈ Finset.range N, (1 - X ^ (i+1)) ^ 24

lemma coeff_tprod_eq (N j : ℕ) (hj : j ≤ N) :
    coeff j (∏' (n : ℕ+), ((1 : PowerSeries ℤ) - X ^ (n : ℕ)) ^ 24) = coeff j (fp N) := by
  have hP := OMA.TauSeries.multipliable.hasProd
  have ht : Filter.Tendsto
      (fun s : Finset ℕ+ => coeff j (∏ n ∈ s, ((1 : PowerSeries ℤ) - X ^ (n : ℕ)) ^ 24))
      Filter.atTop
      (nhds (coeff j (∏' (n : ℕ+), ((1 : PowerSeries ℤ) - X ^ (n : ℕ)) ^ 24))) :=
    ((continuous_coeff ℤ j).tendsto _).comp hP
  rw [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop] at ht
  obtain ⟨s0, hs0⟩ := ht
  let T : Finset ℕ+ := (Finset.range N).map ⟨Nat.succPNat, fun a b h => by simpa using h⟩
  have hT : ∏ n ∈ T, ((1 : PowerSeries ℤ) - X ^ (n : ℕ)) ^ 24 = fp N := by
    simp only [T, fp, Finset.prod_map]
    rfl
  have hsub : T ⊆ s0 ∪ T := Finset.subset_union_right
  rw [← hs0 (s0 ∪ T) Finset.subset_union_left, ← Finset.prod_sdiff hsub, hT]
  have hd : X ^ (N+1) ∣
      (∏ n ∈ (s0 ∪ T) \ T, ((1 : PowerSeries ℤ) - X ^ (n : ℕ)) ^ 24) - 1 := by
    apply dvd_prod_sub_one
    intro n hn
    have hnT : n ∉ T := (Finset.mem_sdiff.mp hn).2
    have hnN : N + 1 ≤ (n : ℕ) := by
      by_contra hc
      apply hnT
      simp only [T, Finset.mem_map, Finset.mem_range]
      have hpos := n.pos
      have hlt : (n : ℕ) - 1 < N := by omega
      refine ⟨(n : ℕ) - 1, hlt, ?_⟩
      apply PNat.eq
      show (n : ℕ) - 1 + 1 = n
      omega
    have h1 : ((1 : PowerSeries ℤ) - X ^ (n : ℕ)) - 1 ∣
        ((1 : PowerSeries ℤ) - X ^ (n : ℕ)) ^ 24 - 1 ^ 24 := sub_dvd_pow_sub_pow _ _ _
    rw [one_pow] at h1
    refine dvd_trans ?_ h1
    rw [show ((1 : PowerSeries ℤ) - X ^ (n : ℕ)) - 1 = -X ^ (n:ℕ) by ring, dvd_neg]
    exact pow_dvd_pow _ hnN
  obtain ⟨r, hr⟩ := hd
  rw [sub_eq_iff_eq_add] at hr
  rw [hr, add_mul, one_mul, map_add, mul_assoc, coeff_X_pow_mul', if_neg (by omega), zero_add]

lemma tau_eq (k N : ℕ) (h : k ≤ N) : OMA.TauSeries.τ k = coeff k (X * fp N) := by
  cases k with
  | zero => simp [OMA.TauSeries.τ, OMA.TauSeries.Δ]
  | succ j =>
    simp only [OMA.TauSeries.τ, OMA.TauSeries.Δ, coeff_succ_X_mul]
    exact coeff_tprod_eq N j (by omega)

theorem finite_tau_eq (k : ℕ) : S_mo_292486.tau (k + 1) = OMA.TauSeries.τ (k + 1) := by
  rw [tau_eq (k + 1) (k + 1) le_rfl, coeff_succ_X_mul]
  let f (j : ℕ) := (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24
  have he (N : ℕ) : (∏ j ∈ Finset.Icc 1 N, f j) = ∏ j ∈ Finset.range N, f (j + 1) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ, ih]
  have hp : (((∏ j ∈ Finset.range (k + 1), f (j + 1)) : Polynomial ℤ) : PowerSeries ℤ) =
      fp (k + 1) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    simp [fp, f, Polynomial.coeToPowerSeries.ringHom_apply]
  rw [← hp, Polynomial.coeff_coe]
  change (∏ j ∈ Finset.Icc 1 (k + 1), f j).coeff k = _
  rw [he]
end OMA.TauProduct
-- Hecke multiplicativity proof adapted from @yhay81, RamanujanTau.lehmer_ramanujan_tau.R1.H1.
namespace OMA.TauHecke

open UpperHalfPlane ModularForm ModularFormClass MatrixGroups Filter Complex Function.Periodic
open PowerSeries PowerSeries.WithPiTopology
open scoped Topology Manifold

private lemma tendstoLocallyUniformlyOn_const_fun {ι : Type*} {l : Filter ι} {s : Set ℂ}
    (f : ℂ → ℂ) : TendstoLocallyUniformlyOn (fun _ : ι => f) f l s :=
  fun _ hu _ _ => ⟨s, self_mem_nhdsWithin, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩

private lemma tendstoLocallyUniformlyOn_pow {ι : Type*} {l : Filter ι} {s : Set ℂ}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} (k : ℕ)
    (hF : TendstoLocallyUniformlyOn F f l s) (hf : ContinuousOn f s) :
    TendstoLocallyUniformlyOn (fun n z => (F n z) ^ k) (fun z => (f z) ^ k) l s := by
  induction k with
  | zero =>
    simpa only [pow_zero] using
      tendstoLocallyUniformlyOn_const_fun (l := l) (s := s) (fun _ => (1 : ℂ))
  | succ k ih =>
    simp_rw [pow_succ]
    exact ih.mul₀ hF (hf.pow k) hf

private lemma tendstoLocallyUniformlyOn_iteratedDeriv {ι : Type*} {l : Filter ι} {U : Set ℂ}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} (m : ℕ)
    (hF : TendstoLocallyUniformlyOn F f l U)
    (hdiff : ∀ᶠ n in l, DifferentiableOn ℂ (F n) U) (hU : IsOpen U) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv m (F n)) (iteratedDeriv m f) l U := by
  have hdiff_iter : ∀ k : ℕ, ∀ᶠ n in l, DifferentiableOn ℂ (iteratedDeriv k (F n)) U := by
    intro k
    induction k with
    | zero => simpa [iteratedDeriv_zero] using hdiff
    | succ k ih =>
      filter_upwards [ih] with n hn
      rw [iteratedDeriv_succ]
      exact (hn.analyticOnNhd hU).deriv.differentiableOn
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hF
  | succ m ih =>
    have hd := ih.deriv (hdiff_iter m) hU
    simpa only [iteratedDeriv_succ, Function.comp_def] using hd

private lemma poly_contDiffAt (p : Polynomial ℂ) (m : ℕ) (z : ℂ) :
    ContDiffAt ℂ m (fun w => p.eval w) z := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have : (fun w => (p + q).eval w) = fun w => p.eval w + q.eval w := by
      ext w; exact Polynomial.eval_add
    rw [this]
    exact ihp.add ihq
  | monomial k a =>
    have : (fun w => (Polynomial.monomial k a).eval w) = fun w => a * w ^ k := by
      ext w; exact Polynomial.eval_monomial
    rw [this]
    exact contDiffAt_const.mul (contDiffAt_id.pow k)

private lemma iteratedDeriv_poly_eval_zero (p : Polynomial ℂ) (m : ℕ) :
    ((m.factorial : ℂ)⁻¹) * iteratedDeriv m (fun w => p.eval w) 0 = p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hev : (fun w => (p + q).eval w) = fun w => p.eval w + q.eval w := by
      ext w; exact Polynomial.eval_add
    rw [hev, iteratedDeriv_fun_add (poly_contDiffAt p m 0) (poly_contDiffAt q m 0),
      mul_add, ihp, ihq, Polynomial.coeff_add]
  | monomial k a =>
    have hev : (fun w => (Polynomial.monomial k a).eval w) = fun w => a * w ^ k := by
      ext w; exact Polynomial.eval_monomial
    rw [hev, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, Polynomial.coeff_monomial]
    by_cases hmk : k = m
    · subst hmk
      simp only [↓reduceIte]
      have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hfac]
    · have hne : m ≠ k := Ne.symm hmk
      simp [hmk, hne]

private lemma discriminant_qExpansion_coeff_eq_tau (m : ℕ) :
    (qExpansion 1 ModularForm.discriminant).coeff m = (OMA.TauSeries.τ m : ℂ) := by
  let G : Finset ℕ → ℂ → ℂ := fun s q => ∏ i ∈ s, (1 - q ^ (i + 1))
  let g : ℂ → ℂ := fun q => ∏' i : ℕ, (1 - q ^ (i + 1))
  let F : Finset ℕ → ℂ → ℂ := fun s q => q * (G s q) ^ 24
  let f : ℂ → ℂ := fun q => q * (g q) ^ 24
  have hG : TendstoLocallyUniformlyOn G g atTop (Metric.ball (0 : ℂ) 1) :=
    ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
  have hg_cont : ContinuousOn g (Metric.ball (0 : ℂ) 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  have hG24 : TendstoLocallyUniformlyOn (fun s q => (G s q) ^ 24) (fun q => (g q) ^ 24)
      atTop (Metric.ball (0 : ℂ) 1) :=
    tendstoLocallyUniformlyOn_pow 24 hG hg_cont
  have hF : TendstoLocallyUniformlyOn F f atTop (Metric.ball (0 : ℂ) 1) :=
    (tendstoLocallyUniformlyOn_const_fun (fun q : ℂ => q)).mul₀ hG24 continuousOn_id
      (hg_cont.pow 24)
  have hF_diff : ∀ᶠ s in atTop, DifferentiableOn ℂ (F s) (Metric.ball (0 : ℂ) 1) :=
    Eventually.of_forall fun s => by
      have hdG : DifferentiableOn ℂ (G s) (Metric.ball (0 : ℂ) 1) := by
        simpa [G, Finset.prod_fn] using
          DifferentiableOn.finsetProd (fun i (_ : i ∈ s) => (by fun_prop :
            DifferentiableOn ℂ (fun q : ℂ => 1 - q ^ (i + 1)) (Metric.ball (0 : ℂ) 1)))
      exact differentiableOn_id.mul (hdG.pow 24)
  have hiter := tendstoLocallyUniformlyOn_iteratedDeriv m hF hF_diff Metric.isOpen_ball
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have htend1 : Tendsto (fun s : Finset ℕ => ((m.factorial : ℂ)⁻¹) * iteratedDeriv m (F s) 0)
      atTop (𝓝 (((m.factorial : ℂ)⁻¹) * iteratedDeriv m f 0)) :=
    (hiter.tendsto_at h0).const_mul _
  have heqOn : Set.EqOn (cuspFunction 1 ModularForm.discriminant) f (Metric.ball (0 : ℂ) 1) := by
    intro q hq
    rw [ModularForm.discriminant_cuspFunction_eqOn hq]
    have hq' : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    dsimp [f, g]
    rw [(ModularForm.multipliable_one_sub_pow hq').tprod_pow 24]
  have hlim_eq : ((m.factorial : ℂ)⁻¹) * iteratedDeriv m f 0 =
      (qExpansion 1 ModularForm.discriminant).coeff m := by
    rw [qExpansion_coeff, heqOn.iteratedDeriv_of_isOpen Metric.isOpen_ball m h0]
  rw [hlim_eq] at htend1
  let P : Finset ℕ → Polynomial ℤ := fun s =>
    Polynomial.X * (∏ i ∈ s, (1 - Polynomial.X ^ (i + 1))) ^ 24
  have hF_eval (s : Finset ℕ) :
      ((m.factorial : ℂ)⁻¹) * iteratedDeriv m (F s) 0 = (((P s).coeff m : ℤ) : ℂ) := by
    have hfe : F s = fun q => ((P s).map (Int.castRingHom ℂ)).eval q := by
      ext q
      simp [F, G, P, Polynomial.map_prod, Polynomial.eval_prod]
    rw [hfe, iteratedDeriv_poly_eval_zero, Polynomial.coeff_map]
    rfl
  have hps_tend : Tendsto (fun s : Finset ℕ => ((P s : Polynomial ℤ) : PowerSeries ℤ))
      atTop (𝓝 OMA.TauSeries.Δ) := by
    rw [OMA.TauSeries.euler_product]
    have hprod : Tendsto (fun s : Finset ℕ =>
        ∏ i ∈ s, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i + 1)))
        atTop (𝓝 (pentagonalSeries ℤ)) :=
      hasProd_one_sub_X_pow (R := ℤ)
    have hpow : Tendsto (fun s : Finset ℕ =>
        PowerSeries.X * (∏ i ∈ s, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i + 1))) ^ 24)
        atTop (𝓝 (PowerSeries.X * pentagonalSeries ℤ ^ 24)) :=
      tendsto_const_nhds.mul (hprod.pow 24)
    refine hpow.congr fun s => ?_
    have hcast : ((P s : Polynomial ℤ) : PowerSeries ℤ) =
        PowerSeries.X * (∏ i ∈ s, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i + 1))) ^ 24 := by
      dsimp [P]
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_pow, map_prod]
      simp [Polynomial.coeToPowerSeries.ringHom_apply]
    exact hcast.symm
  have hcoeff_tend : Tendsto (fun s : Finset ℕ => (((P s).coeff m : ℤ) : ℂ))
      atTop (𝓝 (OMA.TauSeries.τ m : ℂ)) := by
    have h1 : Tendsto (fun s : Finset ℕ => PowerSeries.coeff m ((P s : Polynomial ℤ) : PowerSeries ℤ))
        atTop (𝓝 (OMA.TauSeries.τ m)) :=
      ((PowerSeries.WithPiTopology.continuous_coeff (R := ℤ) m).tendsto OMA.TauSeries.Δ).comp hps_tend
    have h2 : Tendsto (fun s : Finset ℕ => (P s).coeff m) atTop (𝓝 (OMA.TauSeries.τ m)) :=
      h1.congr fun s => Polynomial.coeff_coe (P s) m
    exact ((continuous_of_discreteTopology (f := (Int.cast : ℤ → ℂ))).tendsto _).comp h2
  have htend1' : Tendsto (fun s : Finset ℕ => (((P s).coeff m : ℤ) : ℂ))
      atTop (𝓝 ((qExpansion 1 ModularForm.discriminant).coeff m)) :=
    htend1.congr hF_eval
  exact tendsto_nhds_unique htend1' hcoeff_tend

/- Hecke representatives and matrices -/

private def heckeSet (m : ℕ) : Finset (ℕ × ℕ) :=
  m.divisors.biUnion fun a => (Finset.range (m / a)).image fun b => (a, b)

private lemma mem_heckeSet {m : ℕ} (hm : 0 < m) {p : ℕ × ℕ} :
    p ∈ heckeSet m ↔ p.1 ∣ m ∧ p.2 < m / p.1 := by
  simp only [heckeSet, Finset.mem_biUnion, Nat.mem_divisors, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨a, ⟨ha, _⟩, b, hb, rfl⟩
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨p.1, ⟨ha, hm.ne'⟩, p.2, hb, rfl⟩

private lemma heckeSet_pos {m : ℕ} (hm : 0 < m) {p : ℕ × ℕ} (hp : p ∈ heckeSet m) :
    0 < p.1 ∧ 0 < m / p.1 ∧ p.1 * (m / p.1) = m ∧ p.2 < m / p.1 := by
  rw [mem_heckeSet hm] at hp
  have ha : 0 < p.1 := Nat.pos_of_dvd_of_pos hp.1 hm
  have hmul : p.1 * (m / p.1) = m := Nat.mul_div_cancel' hp.1
  have hd : 0 < m / p.1 := by
    by_contra h0
    have hzero : m / p.1 = 0 := by omega
    rw [hzero, mul_zero] at hmul
    omega
  exact ⟨ha, hd, hmul, hp.2⟩

private lemma sum_heckeSet {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ × ℕ → α) :
    ∑ p ∈ heckeSet m, f p = ∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a), f (a, b) := by
  unfold heckeSet
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_image]
    intro b₁ _ b₂ _ h
    exact (Prod.mk.inj h).2
  · intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨b₂, _, heq⟩ := Finset.mem_image.mp hx₂
    exact hne (Prod.mk.inj heq).1.symm

private noncomputable def upperGL (a d b : ℕ) : GL (Fin 2) ℝ :=
  if h : 0 < a ∧ 0 < d then
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![(a : ℝ), (b : ℝ)], ![0, (d : ℝ)]]
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      ![![(a : ℝ)⁻¹, -((b : ℝ) / ((a : ℝ) * (d : ℝ)))], ![0, (d : ℝ)⁻¹]]
    { val := A
      inv := B
      val_inv := by
        have ha : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
        have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.2.ne'
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [A, B] <;> (field_simp; try ring)
      inv_val := by
        have ha : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
        have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.2.ne'
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [A, B] <;> (field_simp; try ring) }
  else 1

private noncomputable def heckeGL (m : ℕ) (p : ℕ × ℕ) : GL (Fin 2) ℝ :=
  upperGL p.1 (m / p.1) p.2

private lemma upperGL_val {a d b : ℕ} (ha : 0 < a) (hd : 0 < d) :
    ((upperGL a d b : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      ![![(a : ℝ), (b : ℝ)], ![0, (d : ℝ)]] := by
  have h : 0 < a ∧ 0 < d := ⟨ha, hd⟩
  simp only [upperGL, dif_pos h]
  rfl

private lemma heckeGL_val {m : ℕ} (hm : 0 < m) {p : ℕ × ℕ} (hp : p ∈ heckeSet m) :
    ((heckeGL m p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      ![![(p.1 : ℝ), (p.2 : ℝ)], ![0, ((m / p.1 : ℕ) : ℝ)]] := by
  obtain ⟨ha, hd, _, _⟩ := heckeSet_pos hm hp
  exact upperGL_val ha hd

private lemma heckeGL_det {m : ℕ} (hm : 0 < m) {p : ℕ × ℕ} (hp : p ∈ heckeSet m) :
    (heckeGL m p).det.val = (m : ℝ) := by
  obtain ⟨_, _, hmul, _⟩ := heckeSet_pos hm hp
  have hv := heckeGL_val hm hp
  have hdet : (heckeGL m p).det.val = ((heckeGL m p : Matrix (Fin 2) (Fin 2) ℝ)).det := rfl
  rw [hdet, Matrix.det_fin_two, hv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
  exact_mod_cast hmul

private lemma heckeGL_10 {m : ℕ} (hm : 0 < m) {p : ℕ × ℕ} (hp : p ∈ heckeSet m) :
    (heckeGL m p) 1 0 = 0 := by
  have hv := heckeGL_val hm hp
  change ((heckeGL m p : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 = 0
  rw [hv]
  rfl

private lemma heckeGL_denom {m : ℕ} (hm : 0 < m) {p : ℕ × ℕ} (hp : p ∈ heckeSet m) (τ : ℍ) :
    denom (heckeGL m p) τ = ((m / p.1 : ℕ) : ℂ) := by
  have hv := heckeGL_val hm hp
  simp only [denom]
  change (((heckeGL m p : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℝ) : ℂ) * τ +
      (((heckeGL m p : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℝ) : ℂ) = _
  rw [hv]
  simp

private lemma heckeGL_num {m : ℕ} (hm : 0 < m) {p : ℕ × ℕ} (hp : p ∈ heckeSet m) (τ : ℍ) :
    num (heckeGL m p) τ = (p.1 : ℂ) * τ + (p.2 : ℂ) := by
  have hv := heckeGL_val hm hp
  simp only [num]
  change (((heckeGL m p : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℝ) : ℂ) * τ +
      (((heckeGL m p : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℝ) : ℂ) = _
  rw [hv]
  simp

private lemma coe_SL_to_mat (γ : SL(2, ℤ)) :
    ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = γ.1.map (Int.castRingHom ℝ) := rfl

/- Hermite normal form and SL(2, ℤ)-invariance of the Hecke operator -/

private lemma hecke_mul_SL2Z {m : ℕ} (hm : 0 < m) {p : ℕ × ℕ} (hp : p ∈ heckeSet m)
    (γ : SL(2, ℤ)) :
    ∃ p' ∈ heckeSet m, ∃ γ' : SL(2, ℤ),
      heckeGL m p * (γ : GL (Fin 2) ℝ) = (γ' : GL (Fin 2) ℝ) * heckeGL m p' := by
  obtain ⟨ha, hd, hmul, _⟩ := heckeSet_pos hm hp
  let M : Matrix (Fin 2) (Fin 2) ℤ := ![![(p.1 : ℤ), (p.2 : ℤ)], ![0, ((m / p.1 : ℕ) : ℤ)]]
  have hMdet : M.det = (m : ℤ) := by
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
    exact_mod_cast hmul
  let N : Matrix (Fin 2) (Fin 2) ℤ := M * γ.1
  have hNdet : N.det = (m : ℤ) := by
    simp [N, Matrix.det_mul, hMdet, γ.2]
  let c0 : ℤ := N 0 0
  let c1 : ℤ := N 1 0
  let g : ℕ := Int.gcd c0 c1
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have hc0 : c0 = 0 := Int.gcd_eq_zero_iff.mp hg0 |>.1
    have hc1 : c1 = 0 := Int.gcd_eq_zero_iff.mp hg0 |>.2
    have hdet0 : N.det = 0 := by
      rw [Matrix.det_fin_two]
      change c0 * N 1 1 - N 0 1 * c1 = 0
      rw [hc0, hc1]; ring
    omega
  obtain ⟨p0, hp0⟩ := Int.gcd_dvd_left (a := c0) (b := c1)
  obtain ⟨p1, hp1⟩ := Int.gcd_dvd_right (a := c0) (b := c1)
  let x : ℤ := Int.gcdA c0 c1
  let y : ℤ := Int.gcdB c0 c1
  have hbez : (g : ℤ) = c0 * x + c1 * y := Int.gcd_eq_gcd_ab c0 c1
  have hdetU : x * p0 + y * p1 = 1 := by
    have h1 : (g : ℤ) * (x * p0 + y * p1) = (g : ℤ) * 1 := by
      calc (g : ℤ) * (x * p0 + y * p1)
          = ((g : ℤ) * p0) * x + ((g : ℤ) * p1) * y := by ring
        _ = c0 * x + c1 * y := by rw [← hp0, ← hp1]
        _ = (g : ℤ) := hbez.symm
        _ = (g : ℤ) * 1 := by ring
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg_pos.ne') h1
  let Umat : Matrix (Fin 2) (Fin 2) ℤ := ![![x, y], ![-p1, p0]]
  let U : SL(2, ℤ) := ⟨Umat, by
    rw [Matrix.det_fin_two]
    simp only [Umat, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith⟩
  let UN : Matrix (Fin 2) (Fin 2) ℤ := U.1 * N
  have hUN00 : UN 0 0 = (g : ℤ) := by
    change (Umat * N) 0 0 = (g : ℤ)
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Umat, Matrix.cons_val_zero, Matrix.cons_val_one]
    change x * c0 + y * c1 = (g : ℤ)
    linarith
  have hUN10 : UN 1 0 = 0 := by
    change (Umat * N) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Umat, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcp0 : c0 = (g : ℤ) * p0 := hp0
    have hcp1 : c1 = (g : ℤ) * p1 := hp1
    change -p1 * c0 + p0 * c1 = 0
    rw [hcp0, hcp1]
    ring
  have hUNdet : (g : ℤ) * UN 1 1 = (m : ℤ) := by
    have h1 : UN.det = (m : ℤ) := by simp [UN, Matrix.det_mul, U.2, hNdet]
    rw [Matrix.det_fin_two, hUN00, hUN10] at h1
    linarith
  have hUN11_pos : 0 < UN 1 1 := by nlinarith
  let d' : ℕ := (UN 1 1).toNat
  have hd'_cast : (d' : ℤ) = UN 1 1 := Int.toNat_of_nonneg hUN11_pos.le
  have hd'_pos : 0 < d' := by omega
  have hgd' : g * d' = m := by
    have : ((g * d' : ℕ) : ℤ) = (m : ℤ) := by
      push_cast; rw [hd'_cast]; exact hUNdet
    exact_mod_cast this
  have hg_dvd : g ∣ m := ⟨d', hgd'.symm⟩
  have hdiv_eq : m / g = d' := by
    rw [← hgd', Nat.mul_div_cancel_left _ hg_pos]
  let r : ℤ := UN 0 1
  let q : ℤ := r / (d' : ℤ)
  let bZ : ℤ := r % (d' : ℤ)
  have hbZ_nn : 0 ≤ bZ := Int.emod_nonneg r (Int.natCast_ne_zero.mpr hd'_pos.ne')
  have hbZ_lt : bZ < (d' : ℤ) := Int.emod_lt_of_pos r (by exact_mod_cast hd'_pos)
  have hdivmod : bZ + (d' : ℤ) * q = r := Int.emod_add_mul_ediv r (d' : ℤ)
  let b' : ℕ := bZ.toNat
  have hb'_cast : (b' : ℤ) = bZ := Int.toNat_of_nonneg hbZ_nn
  have hb'_lt : b' < m / g := by rw [hdiv_eq]; omega
  have hp'_mem : (g, b') ∈ heckeSet m := (mem_heckeSet hm).mpr ⟨hg_dvd, hb'_lt⟩
  let Tkmat : Matrix (Fin 2) (Fin 2) ℤ := ![![1, -q], ![0, 1]]
  let Tk : SL(2, ℤ) := ⟨Tkmat, by
    rw [Matrix.det_fin_two]
    simp [Tkmat]⟩
  let M' : Matrix (Fin 2) (Fin 2) ℤ := ![![(g : ℤ), (b' : ℤ)], ![0, (d' : ℤ)]]
  have hTkUN : Tk.1 * UN = M' := by
    ext i j
    change (Tkmat * UN) i j = M' i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Tkmat, M', Matrix.cons_val_zero, Matrix.cons_val_one, hUN00, hUN10]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, Tkmat, M', Matrix.cons_val_zero, Matrix.cons_val_one,
        ← hd'_cast]
      change 1 * r + -q * (d' : ℤ) = (b' : ℤ)
      rw [hb'_cast]; linarith
    · simp only [Fin.zero_eta, Fin.mk_one, Tkmat, M', Matrix.cons_val_zero, Matrix.cons_val_one,
        hUN00, hUN10]
      ring
    · simp only [Fin.mk_one, Tkmat, M', Matrix.cons_val_zero, Matrix.cons_val_one, ← hd'_cast]
      ring
  let γ' : SL(2, ℤ) := (Tk * U)⁻¹
  have hMatEq : M * γ.1 = γ'.1 * M' := by
    have h1 : (Tk * U).1 * (M * γ.1) = M' := by
      calc (Tk * U).1 * (M * γ.1)
          = Tk.1 * (U.1 * N) := by simp [N, Matrix.mul_assoc]
        _ = M' := hTkUN
    have hinv : γ'.1 * (Tk * U).1 = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc M * γ.1
        = (1 : Matrix (Fin 2) (Fin 2) ℤ) * (M * γ.1) := (Matrix.one_mul _).symm
      _ = (γ'.1 * (Tk * U).1) * (M * γ.1) := by rw [hinv]
      _ = γ'.1 * ((Tk * U).1 * (M * γ.1)) := Matrix.mul_assoc _ _ _
      _ = γ'.1 * M' := by rw [h1]
  refine ⟨(g, b'), hp'_mem, γ', ?_⟩
  apply Units.ext
  have hM_eq : ((heckeGL m p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      M.map (Int.castRingHom ℝ) := by
    rw [heckeGL_val hm hp]
    ext i j
    rw [Matrix.map_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, M, Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.coe_castRingHom, Int.cast_natCast, Int.cast_zero]
  have hM'_eq : ((heckeGL m (g, b') : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      M'.map (Int.castRingHom ℝ) := by
    rw [heckeGL_val hm hp'_mem, hdiv_eq]
    ext i j
    rw [Matrix.map_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, M', Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.coe_castRingHom, Int.cast_natCast, Int.cast_zero]
  change ((heckeGL m p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
    ((γ' : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      ((heckeGL m (g, b') : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
  rw [hM_eq, hM'_eq, coe_SL_to_mat γ, coe_SL_to_mat γ']
  have hm1 := congrArg (Matrix.map · (Int.castRingHom ℝ)) hMatEq
  simpa only [Matrix.map_mul] using hm1

private lemma hecke_eq_of_SL2Z_mul {m : ℕ} (hm : 0 < m) {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁ ∈ heckeSet m) (hp₂ : p₂ ∈ heckeSet m) (U : SL(2, ℤ))
    (heq : (U : GL (Fin 2) ℝ) * heckeGL m p₁ = heckeGL m p₂) : p₁ = p₂ := by
  obtain ⟨ha₁, hd₁, _, hb₁⟩ := heckeSet_pos hm hp₁
  obtain ⟨ha₂, _, _, hb₂⟩ := heckeSet_pos hm hp₂
  have hmat : ((U : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      ((heckeGL m p₁ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((heckeGL m p₂ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) :=
    congrArg Units.val heq
  have hent (i j : Fin 2) :
      ((U : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i 0 *
          ((heckeGL m p₁ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 j +
        ((U : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i 1 *
          ((heckeGL m p₁ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 j =
        ((heckeGL m p₂ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A i j) hmat
    rwa [Matrix.mul_apply, Fin.sum_univ_two] at h
  have h10R := hent 1 0
  have h00R := hent 0 0
  have h01R := hent 0 1
  rw [coe_SL_to_mat U, heckeGL_val hm hp₁, heckeGL_val hm hp₂] at h10R h00R h01R
  simp only [Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one, eq_intCast,
    mul_zero, add_zero] at h10R h00R h01R
  have h10 : U.1 1 0 * (p₁.1 : ℤ) = 0 := by exact_mod_cast h10R
  have h00 : U.1 0 0 * (p₁.1 : ℤ) = (p₂.1 : ℤ) := by exact_mod_cast h00R
  have h01 : U.1 0 0 * (p₁.2 : ℤ) + U.1 0 1 * ((m / p₁.1 : ℕ) : ℤ) = (p₂.2 : ℤ) := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    exact h01R
  have hu10 : U.1 1 0 = 0 := by
    rcases mul_eq_zero.mp h10 with h | h
    · exact h
    · omega
  have hdetU : U.1 0 0 * U.1 1 1 = 1 := by
    have hd := U.2
    rw [Matrix.det_fin_two, hu10] at hd
    linarith
  have hu00_pos : 0 < U.1 0 0 := by nlinarith
  have hu00 : U.1 0 0 = 1 := by
    have hle : U.1 0 0 ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ U.1 0 0 := by omega
      have h11 : 1 ≤ U.1 1 1 := by nlinarith
      nlinarith
    omega
  have hp1_eq : p₁.1 = p₂.1 := by
    have : (p₁.1 : ℤ) = (p₂.1 : ℤ) := by rw [hu00, one_mul] at h00; exact h00
    exact_mod_cast this
  rw [hu00, one_mul] at h01
  have hb₂' : p₂.2 < m / p₁.1 := by rw [hp1_eq]; exact hb₂
  have hb1Z : (p₁.2 : ℤ) < ((m / p₁.1 : ℕ) : ℤ) := by exact_mod_cast hb₁
  have hb2Z : (p₂.2 : ℤ) < ((m / p₁.1 : ℕ) : ℤ) := by exact_mod_cast hb₂'
  have hu01 : U.1 0 1 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : U.1 0 1 ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ U.1 0 1 := by omega
      nlinarith
  have hp2_eq : p₁.2 = p₂.2 := by
    rw [hu01, zero_mul, add_zero] at h01
    exact_mod_cast h01
  exact Prod.ext hp1_eq hp2_eq

private noncomputable def heckeFun (m : ℕ) : ℍ → ℂ :=
  ∑ p ∈ heckeSet m, (ModularForm.discriminant ∣[(12 : ℤ)] heckeGL m p)

private lemma heckeFun_apply (m : ℕ) (τ : ℍ) :
    heckeFun m τ = ∑ p ∈ heckeSet m, (ModularForm.discriminant ∣[(12 : ℤ)] heckeGL m p) τ := by
  simp [heckeFun]

private lemma heckeFun_slash_eq {m : ℕ} (hm : 0 < m) (γ : SL(2, ℤ)) :
    heckeFun m ∣[(12 : ℤ)] (γ : GL (Fin 2) ℝ) = heckeFun m := by
  classical
  let φ : ℕ × ℕ → ℕ × ℕ := fun p =>
    if hp : p ∈ heckeSet m then (hecke_mul_SL2Z hm hp γ).choose else p
  have hφ_mem : ∀ p ∈ heckeSet m, φ p ∈ heckeSet m := fun p hp => by
    simp only [φ, dif_pos hp]
    exact (hecke_mul_SL2Z hm hp γ).choose_spec.1
  have hφ_eq : ∀ p ∈ heckeSet m, ∃ γ' : SL(2, ℤ),
      heckeGL m p * (γ : GL (Fin 2) ℝ) = (γ' : GL (Fin 2) ℝ) * heckeGL m (φ p) := fun p hp => by
    simp only [φ, dif_pos hp]
    exact (hecke_mul_SL2Z hm hp γ).choose_spec.2
  have hφ_inj : Set.InjOn φ (heckeSet m) := by
    intro p₁ hp₁ p₂ hp₂ hfeq
    obtain ⟨γ₁, h₁⟩ := hφ_eq p₁ hp₁
    obtain ⟨γ₂, h₂⟩ := hφ_eq p₂ hp₂
    rw [hfeq] at h₁
    have hmul : ((γ₂ * γ₁⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) * heckeGL m p₁ = heckeGL m p₂ := by
      have h1' : heckeGL m p₁ = (γ₁ : GL (Fin 2) ℝ) * heckeGL m (φ p₂) * (γ : GL (Fin 2) ℝ)⁻¹ :=
        eq_mul_inv_of_mul_eq h₁
      have h2' : heckeGL m p₂ = (γ₂ : GL (Fin 2) ℝ) * heckeGL m (φ p₂) * (γ : GL (Fin 2) ℝ)⁻¹ :=
        eq_mul_inv_of_mul_eq h₂
      rw [h1', h2', map_mul, map_inv, map_mul, map_inv]
      group
    exact hecke_eq_of_SL2Z_mul hm hp₁ hp₂ (γ₂ * γ₁⁻¹) hmul
  have hφ_surj : Set.SurjOn φ (heckeSet m) (heckeSet m) :=
    Finset.surjOn_of_injOn_of_card_le φ (fun p hp => hφ_mem p hp) hφ_inj le_rfl
  rw [heckeFun, SlashAction.sum_slash]
  have hrewrite :
      ∑ p ∈ heckeSet m, (ModularForm.discriminant ∣[(12 : ℤ)] heckeGL m p) ∣[(12 : ℤ)]
          (γ : GL (Fin 2) ℝ) =
        ∑ p ∈ heckeSet m, ModularForm.discriminant ∣[(12 : ℤ)] heckeGL m (φ p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨γ', hγ'⟩ := hφ_eq p hp
    rw [← SlashAction.slash_mul, hγ', SlashAction.slash_mul]
    have hinv : ModularForm.discriminant ∣[(12 : ℤ)] (γ' : GL (Fin 2) ℝ) =
        ModularForm.discriminant :=
      CuspForm.discriminant.slash_action_eq' _ (MonoidHom.mem_range.mpr ⟨γ', rfl⟩)
    rw [hinv]
  rw [hrewrite]
  exact Finset.sum_nbij' φ (fun q => if hq : q ∈ heckeSet m then (hφ_surj hq).choose else q)
    (fun p hp => hφ_mem p hp)
    (fun q hq => by simp only [dif_pos hq]; exact (hφ_surj hq).choose_spec.1)
    (fun p hp => by
      have hmem := hφ_mem p hp
      simp only [dif_pos hmem]
      exact hφ_inj (hφ_surj hmem).choose_spec.1 hp (hφ_surj hmem).choose_spec.2)
    (fun q hq => by simp only [dif_pos hq]; exact (hφ_surj hq).choose_spec.2)
    (fun _ _ => rfl)

private lemma mdifferentiable_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hF : ∀ i ∈ s, MDiff (F i)) : MDiff (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun _ => mdifferentiableAt_const
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma heckeFun_isZeroAtImInfty {m : ℕ} (hm : 0 < m) :
    IsZeroAtImInfty (heckeFun m) := by
  change Tendsto (heckeFun m) atImInfty (𝓝 0)
  have hsum : heckeFun m = fun τ =>
      ∑ p ∈ heckeSet m, (ModularForm.discriminant ∣[(12 : ℤ)] heckeGL m p) τ := by
    ext τ; exact heckeFun_apply m τ
  rw [hsum]
  have h0 : (0 : ℂ) = ∑ _p ∈ heckeSet m, (0 : ℂ) := by simp
  rw [h0]
  refine tendsto_finsetSum (heckeSet m) fun p hp => ?_
  have hdet_pos : 0 < (heckeGL m p).det.val := by
    rw [heckeGL_det hm hp]; positivity
  have hterm : (fun τ : ℍ => (ModularForm.discriminant ∣[(12 : ℤ)] heckeGL m p) τ) =
      fun τ : ℍ => ModularForm.discriminant (heckeGL m p • τ) *
        (((m : ℝ) : ℂ) ^ (11 : ℤ) * (((m / p.1 : ℕ) : ℂ) ^ (-12 : ℤ))) := by
    ext τ
    rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hdet_pos, heckeGL_det hm hp,
      abs_of_pos (by positivity : (0 : ℝ) < m), heckeGL_denom hm hp τ]
    simp only [ContinuousAlgEquiv.refl_apply]
    ring
  change Tendsto (fun τ : ℍ => (ModularForm.discriminant ∣[(12 : ℤ)] heckeGL m p) τ)
    atImInfty (𝓝 0)
  rw [hterm]
  have ht1 : Tendsto (fun τ : ℍ => ModularForm.discriminant (heckeGL m p • τ)) atImInfty (𝓝 0) :=
    ModularForm.discriminant_isZeroAtImInfty.comp (tendsto_smul_atImInfty (heckeGL_10 hm hp))
  simpa using ht1.mul_const (((m : ℝ) : ℂ) ^ (11 : ℤ) * (((m / p.1 : ℕ) : ℂ) ^ (-12 : ℤ)))

private noncomputable def heckeDelta (m : ℕ) (hm : 0 < m) : CuspForm 𝒮ℒ 12 where
  toFun := heckeFun m
  slash_action_eq' A hA := by
    obtain ⟨γ, rfl⟩ := hA
    exact heckeFun_slash_eq hm γ
  holo' := mdifferentiable_finset_sum (heckeSet m)
    (fun p => ModularForm.discriminant ∣[(12 : ℤ)] heckeGL m p)
    (fun p _ => CuspForm.discriminant.holo'.slash 12 (heckeGL m p))
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [ModularForm.SL_slash, heckeFun_slash_eq hm γ]
    exact heckeFun_isZeroAtImInfty hm

/- Root-of-unity sum and q-expansion of heckeDelta m -/

private lemma hasSum_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → α → ℂ) (a : ι → ℂ)
    (hf : ∀ i ∈ s, HasSum (f i) (a i)) :
    HasSum (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using hasSum_zero
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma sum_exp_div_eq (d : ℕ) (hd : 0 < d) (k : ℕ) :
    ∑ b ∈ Finset.range d, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) / (d : ℂ)) =
      if d ∣ k then (d : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ))
  have hpow (b : ℕ) : ζ ^ b =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) / (d : ℂ)) := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [← hpow]
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  split_ifs with hdvd
  · obtain ⟨j, rfl⟩ := hdvd
    have hζ : ζ = 1 := by
      dsimp [ζ]
      have harg : 2 * Real.pi * Complex.I * ((d * j : ℕ) : ℂ) / (d : ℂ) =
          (j : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hdC]
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    simp [hζ]
  · have hζd : ζ ^ d = 1 := by
      rw [hpow d]
      have harg : 2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (d : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hdC]
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      obtain ⟨t, ht⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (k : ℂ) / (d : ℂ) = (t : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 * Real.pi * Complex.I : ℂ) * ((k : ℂ) / (d : ℂ))
            = 2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ) := by ring
          _ = (t : ℂ) * (2 * Real.pi * Complex.I) := ht
          _ = (2 * Real.pi * Complex.I) * (t : ℂ) := by ring
      have hmulC : (k : ℂ) = (d : ℂ) * (t : ℂ) := by
        rw [(div_eq_iff hdC).mp hdiv, mul_comm]
      have hmulZ : (k : ℤ) = (d : ℤ) * t := by exact_mod_cast hmulC
      have hdvdZ : (d : ℤ) ∣ (k : ℤ) := ⟨t, hmulZ⟩
      exact hdvd (Int.ofNat_dvd.mp hdvdZ)
    have hgeom := geom_sum_mul ζ d
    rw [hζd, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

private lemma hasSum_hecke_slice {m a : ℕ} (hm : 0 < m) (ha_div : a ∈ m.divisors) (τ : ℍ) :
    HasSum
      (fun n : ℕ =>
        (if a ∣ n then (a : ℂ) ^ 11 * (OMA.TauSeries.τ ((m / a) * (n / a)) : ℂ) else 0) *
          qParam 1 τ ^ n)
      (∑ b ∈ Finset.range (m / a),
        (ModularForm.discriminant ∣[(12 : ℤ)] heckeGL m (a, b)) τ) := by
  have ha_dvd : a ∣ m := (Nat.mem_divisors.mp ha_div).1
  have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd hm
  let d : ℕ := m / a
  have had : a * d = m := Nat.mul_div_cancel' ha_dvd
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    rw [hd0, mul_zero] at had
    exact hm.ne' had.symm
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hterm : ∀ b ∈ Finset.range d,
      HasSum
        (fun k : ℕ =>
          ((m : ℂ) ^ 11 * ((d : ℂ) ^ (-12 : ℤ))) *
            ((OMA.TauSeries.τ k : ℂ) * qParam 1 ((heckeGL m (a, b) • τ : ℍ) : ℂ) ^ k))
        ((ModularForm.discriminant ∣[(12 : ℤ)] heckeGL m (a, b)) τ) := by
    intro b hb
    have hp : (a, b) ∈ heckeSet m := (mem_heckeSet hm).mpr ⟨ha_dvd, Finset.mem_range.mp hb⟩
    have hdet_pos : 0 < (heckeGL m (a, b)).det.val := by rw [heckeGL_det hm hp]; positivity
    have hs := ModularForm.hasSum_qExpansion (f := CuspForm.discriminant) one_pos
      one_mem_strictPeriods_SL (heckeGL m (a, b) • τ)
    simp only [CuspForm.coe_discriminant, discriminant_qExpansion_coeff_eq_tau] at hs
    have hs' := hs.mul_left ((m : ℂ) ^ 11 * ((d : ℂ) ^ (-12 : ℤ)))
    have hval : ((m : ℂ) ^ 11 * ((d : ℂ) ^ (-12 : ℤ))) *
        ModularForm.discriminant (heckeGL m (a, b) • τ) =
        (ModularForm.discriminant ∣[(12 : ℤ)] heckeGL m (a, b)) τ := by
      rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hdet_pos, heckeGL_det hm hp,
        abs_of_pos (by positivity : (0 : ℝ) < m), heckeGL_denom hm hp τ]
      simp only [ContinuousAlgEquiv.refl_apply]
      rw [show (12 : ℤ) - 1 = (11 : ℕ) by rfl, zpow_natCast]
      dsimp only [d]
      push_cast
      ring
    rwa [hval] at hs'
  have hsum_k := hasSum_finset_sum (Finset.range d) _ _ hterm
  have hsimp_k : ∀ k : ℕ,
      (∑ b ∈ Finset.range d,
        ((m : ℂ) ^ 11 * ((d : ℂ) ^ (-12 : ℤ))) *
          ((OMA.TauSeries.τ k : ℂ) * qParam 1 ((heckeGL m (a, b) • τ : ℍ) : ℂ) ^ k)) =
      if d ∣ k then
        (a : ℂ) ^ 11 * (OMA.TauSeries.τ k : ℂ) * qParam 1 τ ^ (a * (k / d))
      else 0 := by
    intro k
    have hq_split : ∀ b ∈ Finset.range d,
        qParam 1 ((heckeGL m (a, b) • τ : ℍ) : ℂ) ^ k =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) * (τ : ℂ) / (d : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) / (d : ℂ)) := by
      intro b hb
      have hp : (a, b) ∈ heckeSet m := (mem_heckeSet hm).mpr ⟨ha_dvd, Finset.mem_range.mp hb⟩
      have hdet_pos : 0 < (heckeGL m (a, b)).det.val := by rw [heckeGL_det hm hp]; positivity
      rw [qParam, ← Complex.exp_nat_mul, coe_smul_of_det_pos hdet_pos,
        heckeGL_num hm hp τ, heckeGL_denom hm hp τ, ← Complex.exp_add]
      congr 1
      dsimp [d]
      ring
    calc ∑ b ∈ Finset.range d,
          ((m : ℂ) ^ 11 * ((d : ℂ) ^ (-12 : ℤ))) *
            ((OMA.TauSeries.τ k : ℂ) * qParam 1 ((heckeGL m (a, b) • τ : ℍ) : ℂ) ^ k)
        = ((m : ℂ) ^ 11 * ((d : ℂ) ^ (-12 : ℤ))) * (OMA.TauSeries.τ k : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) * (τ : ℂ) / (d : ℂ)) *
            ∑ b ∈ Finset.range d,
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) / (d : ℂ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [hq_split b hb]; ring
      _ = ((m : ℂ) ^ 11 * ((d : ℂ) ^ (-12 : ℤ))) * (OMA.TauSeries.τ k : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) * (τ : ℂ) / (d : ℂ)) *
            (if d ∣ k then (d : ℂ) else 0) := by rw [sum_exp_div_eq d hd_pos k]
      _ = if d ∣ k then
            (a : ℂ) ^ 11 * (OMA.TauSeries.τ k : ℂ) * qParam 1 τ ^ (a * (k / d))
          else 0 := by
          split_ifs with hdvd
          · have hpref : (m : ℂ) ^ 11 * ((d : ℂ) ^ (-12 : ℤ)) * (d : ℂ) = (a : ℂ) ^ 11 := by
              have hmC : (m : ℂ) = (a : ℂ) * (d : ℂ) := by exact_mod_cast had.symm
              rw [hmC, mul_pow, zpow_neg]
              field_simp [hdC]
            have hexp :
                Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) * (τ : ℂ) / (d : ℂ)) =
                  qParam 1 τ ^ (a * (k / d)) := by
              rw [qParam, ← Complex.exp_nat_mul]
              congr 1
              have hkC : (k : ℂ) = (d : ℂ) * ((k / d : ℕ) : ℂ) := by
                exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
              rw [hkC]
              push_cast
              field_simp [hdC]
            rw [← hexp]
            calc ((m : ℂ) ^ 11 * ((d : ℂ) ^ (-12 : ℤ))) * (OMA.TauSeries.τ k : ℂ) *
                    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) * (τ : ℂ) / (d : ℂ)) *
                    (d : ℂ)
                = ((m : ℂ) ^ 11 * ((d : ℂ) ^ (-12 : ℤ)) * (d : ℂ)) * (OMA.TauSeries.τ k : ℂ) *
                    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) * (τ : ℂ) / (d : ℂ)) := by
                  ring
              _ = (a : ℂ) ^ 11 * (OMA.TauSeries.τ k : ℂ) *
                    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) * (τ : ℂ) / (d : ℂ)) := by
                  rw [hpref]
          · ring
  simp_rw [hsimp_k] at hsum_k
  -- Reindex k = d * j via Function.Injective.hasSum_iff
  have hinj_d : Function.Injective (fun j : ℕ => d * j) := mul_right_injective₀ hd_pos.ne'
  have hsum_j : HasSum (fun j : ℕ => (a : ℂ) ^ 11 * (OMA.TauSeries.τ (d * j) : ℂ) * qParam 1 τ ^ (a * j))
      (∑ b ∈ Finset.range d, (ModularForm.discriminant ∣[(12 : ℤ)] heckeGL m (a, b)) τ) := by
    have h1 := (hinj_d.hasSum_iff (f := fun k : ℕ =>
      if d ∣ k then (a : ℂ) ^ 11 * (OMA.TauSeries.τ k : ℂ) * qParam 1 τ ^ (a * (k / d)) else 0)
      (by
        intro k hk
        have hnd : ¬ d ∣ k := fun ⟨j, hj⟩ => hk ⟨j, hj.symm⟩
        simp [hnd])).mpr hsum_k
    refine h1.congr_fun fun j => ?_
    simp [Nat.mul_div_cancel_left j hd_pos]
  -- Reindex n = a * j via Function.Injective.hasSum_iff
  have hinj_a : Function.Injective (fun j : ℕ => a * j) := mul_right_injective₀ ha_pos.ne'
  have hsum_n := (hinj_a.hasSum_iff (f := fun n : ℕ =>
    (if a ∣ n then (a : ℂ) ^ 11 * (OMA.TauSeries.τ (d * (n / a)) : ℂ) else 0) * qParam 1 τ ^ n)
    (by
      intro n hn
      have hna : ¬ a ∣ n := fun ⟨j, hj⟩ => hn ⟨j, hj.symm⟩
      simp [hna])).mp
    (hsum_j.congr_fun fun j => by simp [Nat.mul_div_cancel_left j ha_pos])
  exact hsum_n

private lemma heckeDelta_qExpansion_coeff (m : ℕ) (hm : 0 < m) (n : ℕ) :
    (qExpansion 1 (heckeDelta m hm)).coeff n =
      ∑ a ∈ m.divisors,
        if a ∣ n then (a : ℂ) ^ 11 * (OMA.TauSeries.τ ((m / a) * (n / a)) : ℂ) else 0 := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL (f := heckeDelta m hm)
    (c := fun n => ∑ a ∈ m.divisors,
      if a ∣ n then (a : ℂ) ^ 11 * (OMA.TauSeries.τ ((m / a) * (n / a)) : ℂ) else 0)
    (fun τ => ?_) n
  have h := hasSum_finset_sum m.divisors _ _ fun a ha => hasSum_hecke_slice hm ha τ
  have hsum_eq :
      (∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a),
        (ModularForm.discriminant ∣[(12 : ℤ)] heckeGL m (a, b)) τ) = (heckeDelta m hm) τ := by
    change _ = heckeFun m τ
    rw [heckeFun_apply, sum_heckeSet]
  rw [hsum_eq] at h
  refine h.congr_fun fun k => ?_
  simp only [smul_eq_mul, Finset.sum_mul]

private lemma tau_hecke_formula (m : ℕ) (hm : 0 < m) (n : ℕ) :
    OMA.TauSeries.τ m * OMA.TauSeries.τ n =
      ∑ a ∈ m.divisors,
        if a ∣ n then (a : ℤ) ^ 11 * OMA.TauSeries.τ ((m / a) * (n / a)) else 0 := by
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (heckeDelta m hm)
  have hq : qExpansion 1 (heckeDelta m hm) = c • qExpansion 1 ModularForm.discriminant := by
    have hsmul := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c CuspForm.discriminant
    have hcoe : (c • CuspForm.discriminant : ℍ → ℂ) = heckeDelta m hm := congrArg DFunLike.coe hc
    rw [hcoe] at hsmul
    simpa [CuspForm.coe_discriminant] using hsmul
  have hcoeff (k : ℕ) : c * (OMA.TauSeries.τ k : ℂ) =
      ∑ a ∈ m.divisors,
        if a ∣ k then (a : ℂ) ^ 11 * (OMA.TauSeries.τ ((m / a) * (k / a)) : ℂ) else 0 := by
    have hk := congrArg (PowerSeries.coeff k) hq
    rw [heckeDelta_qExpansion_coeff m hm k, PowerSeries.coeff_smul, smul_eq_mul,
      discriminant_qExpansion_coeff_eq_tau k] at hk
    exact hk.symm
  have hc_eq : c = (OMA.TauSeries.τ m : ℂ) := by
    have h1 := hcoeff 1
    rw [OMA.TauSeries.τ_one, Int.cast_one, mul_one] at h1
    rw [h1]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro a _ ha1
      have hnd : ¬ a ∣ 1 := fun h => ha1 (Nat.dvd_one.mp h)
      simp [hnd]
    · intro h1m
      exact absurd (Nat.one_mem_divisors.mpr hm.ne') h1m
  have hn := hcoeff n
  rw [hc_eq] at hn
  have hC : ((OMA.TauSeries.τ m * OMA.TauSeries.τ n : ℤ) : ℂ) =
      ((∑ a ∈ m.divisors,
        if a ∣ n then (a : ℤ) ^ 11 * OMA.TauSeries.τ ((m / a) * (n / a)) else 0 : ℤ) : ℂ) := by
    push_cast
    exact hn
  exact_mod_cast hC

theorem tau_mul : ∀ a b : ℕ, a.Coprime b → OMA.TauSeries.τ (a*b) = OMA.TauSeries.τ a * OMA.TauSeries.τ b := by
  intro a b hab
  by_cases ha : a = 0
  · subst ha
    simp [OMA.TauSeries.τ_zero]
  have h := tau_hecke_formula a (Nat.pos_of_ne_zero ha) b
  rw [Finset.sum_eq_single 1] at h
  · simp at h
    exact h.symm
  · intro d hd hd1
    have hd_a : d ∣ a := (Nat.mem_divisors.mp hd).1
    have hnd : ¬ d ∣ b := fun hd_b =>
      hd1 (Nat.dvd_one.mp (hab ▸ Nat.dvd_gcd hd_a hd_b))
    simp [hnd]
  · intro h1a
    exact absurd (Nat.one_mem_divisors.mpr ha) h1a

end OMA.TauHecke
open Finset PowerSeries

-- Coefficient computation adapted from RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H1.
namespace OMA.TauPack

private def base : ℕ := 2^1008
private def index (j : ℕ) : ℤ := (j : ℤ) - 205
private def weight (i : ℤ) : ℕ := if i % 2 = 0 then 1 else 6748870970

private noncomputable def poly : Polynomial ℕ :=
  ∑ j ∈ range 411, Polynomial.monomial (pentagonal (index j)) (weight (index j))

private def pack (n : ℕ) : ℕ :=
  (List.range n).foldl (fun acc j =>
    acc + (weight (index j) <<< (1008 * pentagonal (index j)))) 0

private def packed : ℕ := pack 411

private theorem pack_eq (n : ℕ) :
    pack n = ∑ j ∈ range n, weight (index j) * base ^ pentagonal (index j) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [show pack (n+1) = pack n + (weight (index n) <<< (1008 * pentagonal (index n))) by
      simp only [pack, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil],
      sum_range_succ, ih, Nat.shiftLeft_eq, base, ← pow_mul]

private theorem packed_eq : packed = poly.eval base := by
  rw [packed, pack_eq, poly, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]

private theorem degree_bound {i : ℤ} {n : ℕ} (h : pentagonal i = n) (hn : n < 62189) :
    -205 ≤ i ∧ i ≤ 205 := by
  have hp := two_mul_natCast_pentagonal i
  rw [h] at hp
  have hn' : (n : ℤ) < 62189 := by exact_mod_cast hn
  constructor
  · by_contra! hi
    nlinarith [mul_nonneg (show 0 ≤ -i-205 by omega) (show 0 ≤ -i by omega)]
  · by_contra! hi
    nlinarith [mul_nonneg (show 0 ≤ i-205 by omega) (show 0 ≤ i by omega)]

private theorem weight_cast (i : ℤ) : (weight i : ZMod 6748870971) = (i.negOnePow : ZMod 6748870971) := by
  unfold weight
  split
  · rw [Int.negOnePow_even _ (Int.even_iff.mpr (by assumption))]
    norm_num
  · have hi : Odd i := Int.odd_iff.mpr (by omega)
    rw [Int.negOnePow_odd _ hi]
    decide

private noncomputable def lifted : (ZMod 6748870971)⟦X⟧ :=
  (poly.map (Nat.castRingHom (ZMod 6748870971)) : Polynomial (ZMod 6748870971))

private theorem lifted_coeff (n : ℕ) (hn : n < 62189) :
    coeff n lifted = coeff n (pentagonalSeries (ZMod 6748870971)) := by
  rw [lifted, Polynomial.coeff_coe, Polynomial.coeff_map, poly, Polynomial.finsetSum_coeff]
  push_cast
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨i, hi⟩ := h
    obtain ⟨hl, hu⟩ := degree_bound hi hn
    let j := (i+205).toNat
    have hj : index j = i := by unfold j index; omega
    have hjm : j ∈ range 411 := by rw [mem_range]; unfold j; omega
    rw [← hi, coeff_pentagonalSeries_pentagonal]
    rw [Finset.sum_eq_single j]
    · simp [hj, weight_cast]
    · intro k _ hkj
      have hk : index k ≠ i := by
        intro he
        apply hkj
        unfold index at he hj
        omega
      simp [Polynomial.coeff_monomial, pentagonal_inj, hk]
    · exact fun hn => (hn hjm).elim
  · rw [coeff_pentagonalSeries_eq_zero _ h]
    apply Finset.sum_eq_zero
    intro j _
    have hj : pentagonal (index j) ≠ n := fun e => h ⟨_,e⟩
    simp [Polynomial.coeff_monomial, hj]

private theorem poly_pow_coeff (n : ℕ) (hn : n < 62189) :
    ((poly^24).coeff n : ZMod 6748870971) = coeff n (pentagonalSeries (ZMod 6748870971) ^ 24) := by
  have ht : trunc 62189 lifted = trunc 62189 (pentagonalSeries (ZMod 6748870971)) := by
    ext i
    rw [coeff_trunc, coeff_trunc]
    split
    · exact lifted_coeff i (by assumption)
    · rfl
  have ht' : trunc 62189 (lifted ^ 24) = trunc 62189 (pentagonalSeries (ZMod 6748870971) ^ 24) := by
    rw [← trunc_trunc_pow lifted 62189 24, ht, trunc_trunc_pow]
  have hc := congrArg (fun P : Polynomial (ZMod 6748870971) => P.coeff n) ht'
  simp only [coeff_trunc, hn, if_true] at hc
  rw [← hc]
  rw [lifted, ← Polynomial.coe_pow, ← Polynomial.map_pow, Polynomial.coeff_coe,
    Polynomial.coeff_map]
  rfl

private theorem get_digit (P : Polynomial ℕ) (b : ℕ) (hb : 0 < b) (i : ℕ)
    (h : ∀ j, P.coeff j < b) : P.eval b / b^i % b = P.coeff i := by
  induction i generalizing P with
  | zero =>
    rw [pow_zero, Nat.div_one]
    have he := congrArg (Polynomial.eval b) (Polynomial.X_mul_divX_add P)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at he
    rw [← he, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (h 0)]
  | succ i ih =>
    have he := congrArg (Polynomial.eval b) (Polynomial.X_mul_divX_add P)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at he
    have hd : P.eval b / b = P.divX.eval b := by
      rw [← he, Nat.mul_add_div hb, Nat.div_eq_of_lt (h 0), add_zero]
    rw [show b^(i+1) = b * b^i by rw [pow_succ, Nat.mul_comm],
      ← Nat.div_div_eq_div_mul, hd, ih, Polynomial.coeff_divX]
    intro j
    rw [Polynomial.coeff_divX]
    exact h _

private theorem digit_bound (i : ℕ) : (poly^24).coeff i < base := by
  let P := poly^24
  have h1 : P.coeff i ≤ P.eval 1 := by
    let N := max i P.natDegree + 1
    rw [Polynomial.eval_eq_sum_range' (n := N) (by dsimp [N]; omega) 1]
    simp only [one_pow, mul_one]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (mem_range.mpr (by dsimp [N]; omega))
  have hP : poly.eval 1 ≤ 411*6748870970 := by
    rw [poly, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial, one_pow, mul_one]
    calc
      _ ≤ ∑ j ∈ range 411, (6748870970 : ℕ) := Finset.sum_le_sum (by
        intro j _
        unfold weight
        split <;> decide)
      _ = _ := by simp
  have hb : (411*6748870970 : ℕ)^24 < base := by
    calc
      _ < (2^42)^24 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = base := by rw [← pow_mul]; rfl
  have htop : P.eval 1 ≤ (411*6748870970)^24 := by
    simpa only [P, Polynomial.eval_pow] using Nat.pow_le_pow_left hP 24
  exact h1.trans_lt (htop.trans_lt hb)

private def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | v+1 => f (v+1)

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

private def cut (m x : ℕ) : ℕ := x &&& ((1 <<< (1008*m))-1)

private theorem cut_eq (m x : ℕ) : cut m x = x % base^m := by
  rw [cut, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, base, ← pow_mul]

private theorem cut_product (m x y : ℕ) :
    cut m (cut m x * cut m y) = cut m (x*y) := by
  simp only [cut_eq]
  exact (Nat.mul_mod x y _).symm

private def square (m x : ℕ) : ℕ := cut m (x*x)

private theorem square_cut (m x : ℕ) : square m (cut m x) = cut m (x*x) :=
  cut_product m x x

private def encodePow (m v : ℕ) : ℕ :=
  force (cut m v) fun u =>
  force (square m u) fun a =>
  force (square m a) fun b =>
  force (square m b) fun c =>
  force (square m c) fun d =>
  cut m (c*d)

private theorem encodePow_eq (m v : ℕ) : encodePow m v = cut m (v^24) := by
  simp only [encodePow, force_eq, square_cut, cut_product]
  congr 1
  ring

private def encoded (m : ℕ) : ℕ := encodePow m packed

private theorem encoded_eq (m : ℕ) : encoded m = cut m (packed^24) :=
  encodePow_eq m packed

private def digit (v n : ℕ) : ℕ := ((v >>> (1008*n)) &&& ((1 <<< 1008)-1)) % 6748870971

private theorem digit_arith (v n : ℕ) : digit v n = (v / base^n % base) % 6748870971 := by
  rw [digit, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
    base, ← pow_mul]

private theorem digit_cut (v m n : ℕ) (h : n < m) : digit (cut m v) n = digit v n := by
  rw [digit_arith, digit_arith, cut_eq]
  have he : m = n+(m-n) := by omega
  rw [he, pow_add, Nat.mod_mul_right_div_self]
  have he' : m-n = 1+(m-n-1) := by omega
  rw [he', pow_add, pow_one, Nat.mod_mul_right_mod]

private theorem digit_coeff (m n : ℕ) (h : n < m) :
    digit (encoded m) n = (poly^24).coeff n % 6748870971 := by
  rw [encoded_eq, digit_cut _ _ _ h, digit_arith, packed_eq, ← Polynomial.eval_pow,
    get_digit _ _ (by unfold base; positivity) _ digit_bound]

private theorem map_pentagonalSeries : map (Int.castRingHom (ZMod 6748870971)) (pentagonalSeries ℤ) =
    pentagonalSeries (ZMod 6748870971) := by
  ext n
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    simp [coeff_map]
  · simp [coeff_map, coeff_pentagonalSeries_eq_zero _ hn]

private theorem tau_cast (n : ℕ) (hn : n < 62189) :
    (OMA.TauSeries.τ (n+1) : ZMod 6748870971) = ((poly^24).coeff n : ZMod 6748870971) := by
  change (Int.castRingHom (ZMod 6748870971)) (coeff (n+1) OMA.TauSeries.Δ) = _
  rw [← coeff_map, OMA.TauSeries.euler_product,
    map_mul, map_X, map_pow, map_pentagonalSeries, coeff_succ_X_mul, poly_pow_coeff _ hn]

private def checkResidues : Bool :=
  force (encoded 58741) fun v =>
    digit v 3 == 6748869499 && digit v 28722 == 3567640373 && digit v 58740 == 5685457748

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem residues_checked : checkResidues = true := by
  decide +kernel

private theorem tau_digit (i : ℕ) (hi : i < 58741) :
    (OMA.TauSeries.τ (i + 1) : ZMod 6748870971) =
      (digit (encoded 58741) i : ZMod 6748870971) := by
  rw [tau_cast i (by omega), digit_coeff _ _ hi, ZMod.natCast_mod]

theorem witness_residue : (OMA.TauSeries.τ 6748870972 : ZMod 6748870971) = 1 := by
  have checks := residues_checked
  rw [checkResidues, force_eq] at checks
  simp only [Bool.and_eq_true, beq_iff_eq] at checks
  rw [show (6748870972 : ℕ) = (4 * 28723) * 58741 from rfl,
    OMA.TauHecke.tau_mul _ _ (by decide), OMA.TauHecke.tau_mul 4 28723 (by decide),
    Int.cast_mul, Int.cast_mul, tau_digit 3 (by decide), tau_digit 28722 (by decide),
    tau_digit 58740 (by decide), checks.1.1, checks.1.2, checks.2]
  decide

end OMA.TauPack

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292486.main) := by
  intro h
  have hc := OMA.TauPack.witness_residue
  rw [← OMA.TauProduct.finite_tau_eq 6748870971] at hc
  have hr := (ZMod.intCast_eq_intCast_iff' _ 1 6748870971).mp hc
  have he := (h 6748870972 (by decide)).mp hr
  omega
