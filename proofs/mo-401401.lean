import OMAStatements.S_mo_401401
import Mathlib

/-
Proof of `OMA.S_mo_401401.main`: an open set with smooth boundary and its closure have the
same `p`-capacity.

Write `A = {φ < 0}` with `φ` smooth and `dφ ≠ 0` on `{φ = 0}`, and `C = closure A` (compact,
contained in `Ω`).

1. Easy inequality. For an open set `U ⊆ Ω` we have `Cap_p(U) = Cap*_p(U)` (take `U` itself in
   the infimum; `Cap*_p` is monotone). Every open `U ⊇ C` contains `A`, so
   `Cap_p(A) = Cap*_p(A) ≤ Cap*_p(U)`, hence `Cap_p(A) ≤ Cap_p(C)`.
2. Superlevel sets. If `v` is smooth, compactly supported in `Ω`, and `v ≥ 1` on `C`, then for
   `0 < ε < 1` the open set `U = Ω ∩ {v > 1 - ε}` contains `C`, and `v / (1 - ε)` is admissible
   for every compact `K ⊆ U`; so `Cap_p(C) ≤ Cap*_p(U) ≤ (1 - ε)^(-p) ∫_Ω |∇v|^p`.
3. Deformation. Choose `r > 0` with the `3r`-neighbourhood of `C` inside `Ω`, a smooth cut-off
   `ψ` equal to `1` on the `r`-neighbourhood of `C` and supported in `Ω`, and the smooth
   compactly supported field `V = ψ ∇φ`, with `|DV| ≤ L` and `|V| ≤ G`. By compactness there is
   `η > 0` with `-φ ≥ η` or `|∇φ|^2 ≥ η` at every point of `C`. For small `t > 0` the map
   `Φ(x) = x - t V(x)` is injective (`tL < 1/2`), has `|DΦ| ≤ 1 + tL`, and
   `|det DΦ| ≥ 1/c` (continuity of the determinant, uniformly on the compact ball `|B| ≤ L`).
   The mean value theorem along the segment from `x` to `x - t ∇φ(x)` (which stays where
   `ψ = 1`) gives `φ(Φ x) ≤ φ(x) - t |∇φ(x)|^2 / 2` for `x ∈ C`, hence `Φ(C)` lies in the
   compact set `K = {φ ≤ -s} ⊆ A`, `s = min(η, tη/2)`.
4. Energy. For `u` admissible for `K`, `v = u ∘ Φ` is smooth, `≥ 1` on `C`, and supported in
   `supp u ∪ supp ψ ⊆ Ω`. Pointwise `|∇v| ≤ (1 + tL) |∇u ∘ Φ|`, and by the change of variables
   formula for the injective map `Φ`, `∫ |∇u ∘ Φ|^p ≤ c ∫ |∇u|^p`. With `(1 + tL)^p ≤ c` this
   gives `∫ |∇v|^p ≤ c^2 ∫ |∇u|^p`, so `Cap_p(C) ≤ (1 - ε)^(-p) c^2 Cap_p(K, Ω)` and
   `Cap_p(K, Ω) ≤ Cap*_p(A) = Cap_p(A)`.
5. Letting `ε → 0` and `c = 1 + ε → 1` yields `Cap_p(C) ≤ Cap_p(A)`.
-/

open MeasureTheory Set

namespace OMA.P_mo_401401

open OMA.S_mo_401401

open Filter Topology Metric

variable {n : ℕ}

lemma capStar_mono {p : ℝ} {A B Ω : Set (Rn n)} (h : A ⊆ B) :
    capStar p A Ω ≤ capStar p B Ω := by
  unfold capStar
  refine iSup₂_le fun K hK => ?_
  exact le_iSup₂_of_le (f := fun (K : Set (Rn n)) (_ : K ⊆ B ∧ IsCompact K) => capK p K Ω)
    K ⟨hK.1.trans h, hK.2⟩ le_rfl

lemma cap_le_capStar {p : ℝ} {E U Ω : Set (Rn n)} (h1 : E ⊆ U) (h2 : U ⊆ Ω) (h3 : IsOpen U) :
    cap p E Ω ≤ capStar p U Ω := by
  unfold cap
  exact iInf₂_le_of_le U ⟨h1, h2, h3⟩ le_rfl

lemma cap_open {p : ℝ} {A Ω : Set (Rn n)} (hA : IsOpen A) (hAΩ : A ⊆ Ω) :
    cap p A Ω = capStar p A Ω := by
  apply le_antisymm (cap_le_capStar subset_rfl hAΩ hA)
  unfold cap
  exact le_iInf₂ fun U hU => capStar_mono hU.1

lemma capK_le {p : ℝ} {K Ω : Set (Rn n)} {u : Rn n → ℝ} (hu : Admissible K Ω u) :
    capK p K Ω ≤ energy p Ω u := by
  unfold capK
  exact iInf₂_le u hu

lemma energy_smul {p : ℝ} {Ω : Set (Rn n)} {v : Rn n → ℝ}
    (hv : Differentiable ℝ v) (c : ℝ) (hc : 0 ≤ c) :
    energy p Ω (fun x => c * v x) = ENNReal.ofReal (c ^ p) * energy p Ω v := by
  unfold energy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  rw [fderiv_const_mul (hv x) c, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc,
    Real.mul_rpow hc (norm_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg hc _)]

lemma cap_le_of_ge_one {p : ℝ} {C Ω : Set (Rn n)} (hΩ : IsOpen Ω) (hCΩ : C ⊆ Ω)
    {v : Rn n → ℝ} (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v) (hvc : HasCompactSupport v)
    (hvs : tsupport v ⊆ Ω) (hv1 : ∀ x ∈ C, 1 ≤ v x) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    cap p C Ω ≤ ENNReal.ofReal (((1 - ε)⁻¹) ^ p) * energy p Ω v := by
  set U : Set (Rn n) := Ω ∩ {x | 1 - ε < v x} with hU
  have hUo : IsOpen U := hΩ.inter (isOpen_lt continuous_const hv.continuous)
  have hCU : C ⊆ U := fun x hx => ⟨hCΩ hx, by have := hv1 x hx; show 1 - ε < v x; linarith⟩
  refine (cap_le_capStar hCU inter_subset_left hUo).trans ?_
  unfold capStar
  refine iSup₂_le fun K hK => ?_
  have hc : 0 ≤ (1 - ε)⁻¹ := inv_nonneg.2 (by linarith)
  rw [← energy_smul (hv.differentiable (by simp)) _ hc]
  apply capK_le
  refine ⟨contDiff_const.mul hv, hvc.mul_left, (tsupport_mul_subset_right).trans hvs, ?_⟩
  intro x hx
  have h1 : 1 - ε < v x := (hK.1 hx).2
  show 1 ≤ (1 - ε)⁻¹ * v x
  rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
  linarith


open scoped Manifold
/-- The Riesz map `ℓ ↦ ∇`, as a continuous `ℝ`-linear map. -/
noncomputable def Rz : StrongDual ℝ (Rn n) →L[ℝ] Rn n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ℓ => (InnerProductSpace.toDual ℝ (Rn n)).symm ℓ
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }

lemma inner_Rz (ℓ : StrongDual ℝ (Rn n)) (v : Rn n) : inner ℝ (Rz ℓ) v = ℓ v :=
  InnerProductSpace.toDual_symm_apply

lemma norm_Rz (ℓ : StrongDual ℝ (Rn n)) : ‖Rz ℓ‖ = ‖ℓ‖ :=
  LinearIsometryEquiv.norm_map _ _

lemma exists_cutoff {C Ω : Set (Rn n)} (hC : IsCompact C) {r : ℝ} (hr : 0 < r)
    (hCΩ : cthickening (3 * r) C ⊆ Ω) :
    ∃ ψ : Rn n → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ω ∧ ∀ x ∈ cthickening r C, ψ x = 1 := by
  obtain ⟨f, hf, -, hfs, hf1⟩ := exists_contMDiff_support_eq_eq_one_iff
    (I := 𝓘(ℝ, Rn n)) (n := (⊤ : ℕ∞)) (isOpen_thickening (δ := 2 * r) (E := C))
    (isClosed_cthickening (δ := r) (E := C))
    (cthickening_subset_thickening' (by linarith) (by linarith) C)
  have hts : tsupport f ⊆ cthickening (2 * r) C := by
    rw [tsupport, hfs]; exact closure_thickening_subset_cthickening _ _
  refine ⟨f, contMDiff_iff_contDiff.1 hf, ?_, ?_, fun x hx => (hf1 x).1 hx⟩
  · exact IsCompact.of_isClosed_subset (hC.cthickening (r := 2 * r)) (isClosed_tsupport _) hts
  · exact hts.trans ((cthickening_mono (by linarith) C).trans hCΩ)


lemma phi_decrease {φ : Rn n → ℝ} (hφ : Differentiable ℝ φ) {V : Rn n → Rn n} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖V y - V x‖ ≤ L * ‖y - x‖) {N : Set (Rn n)}
    (hN : ∀ y ∈ N, ∀ w, inner ℝ (V y) w = fderiv ℝ φ y w) {x : Rn n} {t : ℝ} (ht : 0 < t)
    (htL : t * L ≤ 1 / 2) (hseg : ∀ τ ∈ Icc (0 : ℝ) t, x - τ • V x ∈ N) :
    φ (x - t • V x) ≤ φ x - t * ‖V x‖ ^ 2 / 2 := by
  set g := V x with hg
  set h : ℝ → ℝ := fun τ => φ (x - τ • g) with hh
  have hderiv : ∀ τ : ℝ, HasDerivAt h (fderiv ℝ φ (x - τ • g) (-g)) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => x - τ • g) (-g) τ := by
      simpa using ((hasDerivAt_id τ).smul_const g).const_sub x
    exact (hφ (x - τ • g)).hasFDerivAt.comp_hasDerivAt τ h1
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope h (fun τ => fderiv ℝ φ (x - τ • g) (-g)) ht
    (fun τ _ => (hderiv τ).continuousAt.continuousWithinAt) (fun τ _ => hderiv τ)
  have hyN : x - ξ • g ∈ N := hseg ξ ⟨hξ.1.le, hξ.2.le⟩
  have key : fderiv ℝ φ (x - ξ • g) (-g) ≤ -(‖g‖ ^ 2 / 2) := by
    rw [← hN _ hyN, inner_neg_right]
    have e1 : inner ℝ (V (x - ξ • g)) g = inner ℝ g g + inner ℝ (V (x - ξ • g) - g) g := by
      rw [inner_sub_left]; ring
    have e2 : |inner ℝ (V (x - ξ • g) - g) g| ≤ ‖V (x - ξ • g) - g‖ * ‖g‖ :=
      abs_real_inner_le_norm _ _
    have e3 : ‖V (x - ξ • g) - g‖ ≤ L * (ξ * ‖g‖) := by
      have := hL x (x - ξ • g)
      rw [show x - ξ • g - x = -(ξ • g) by abel, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos hξ.1] at this
      exact this
    have e4 : L * (ξ * ‖g‖) * ‖g‖ ≤ ‖g‖ ^ 2 / 2 := by
      have : L * ξ ≤ 1 / 2 := by nlinarith [hξ.2]
      have hg0 : 0 ≤ ‖g‖ ^ 2 := sq_nonneg _
      nlinarith [norm_nonneg g]
    rw [real_inner_self_eq_norm_sq] at e1
    have e5 := neg_abs_le (inner ℝ (V (x - ξ • g) - g) g)
    have e6 : ‖V (x - ξ • g) - g‖ * ‖g‖ ≤ L * (ξ * ‖g‖) * ‖g‖ :=
      mul_le_mul_of_nonneg_right e3 (norm_nonneg _)
    linarith
  have hslope : h t - h 0 = t * fderiv ℝ φ (x - ξ • g) (-g) := by
    rw [hξeq, sub_zero]; field_simp
  have h0 : h 0 = φ x := by simp [hh]
  have ht' : h t = φ (x - t • g) := rfl
  rw [← ht', ← h0]
  nlinarith


lemma energy_comp {p : ℝ} (hp : 0 < p) {Ω : Set (Rn n)} {V : Rn n → Rn n}
    (hV : Differentiable ℝ V) {L t c : ℝ} (ht : 0 ≤ t) (hLb : ∀ x, ‖fderiv ℝ V x‖ ≤ L)
    (hc : 0 < c)
    (hdet : ∀ x, c⁻¹ ≤ |(ContinuousLinearMap.id ℝ (Rn n) - t • fderiv ℝ V x).det|)
    (hinj : Function.Injective fun x => x - t • V x)
    {u : Rn n → ℝ} (hu : Differentiable ℝ u) (hus : tsupport u ⊆ Ω) :
    energy p Ω (fun x => u (x - t • V x)) ≤
      ENNReal.ofReal ((1 + t * L) ^ p) * ENNReal.ofReal c * energy p Ω u := by
  set Φ : Rn n → Rn n := fun x => x - t • V x with hΦ
  set D : Rn n → (Rn n →L[ℝ] Rn n) :=
    fun x => ContinuousLinearMap.id ℝ (Rn n) - t • fderiv ℝ V x with hD
  have hΦd : ∀ x, HasFDerivAt Φ (D x) x := fun x =>
    (hasFDerivAt_id x).sub ((hV x).hasFDerivAt.const_smul t)
  have hDn : ∀ x, ‖D x‖ ≤ 1 + t * L := by
    intro x
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add (ContinuousLinearMap.norm_id_le) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (hLb x) ht
  set g : Rn n → ENNReal := fun y => ENNReal.ofReal (‖fderiv ℝ u y‖ ^ p) with hg
  have hpt : ∀ x, ENNReal.ofReal (‖fderiv ℝ (fun x => u (x - t • V x)) x‖ ^ p) ≤
      ENNReal.ofReal ((1 + t * L) ^ p) * g (Φ x) := by
    intro x
    have hcomp : fderiv ℝ (fun x => u (x - t • V x)) x = (fderiv ℝ u (Φ x)).comp (D x) := by
      have := ((hu (Φ x)).hasFDerivAt.comp x (hΦd x)).fderiv
      exact this
    rw [hcomp, hg, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by
      have := norm_nonneg (D x); linarith [hDn x]) _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.mul_rpow (by have := norm_nonneg (D x); linarith [hDn x]) (norm_nonneg _)]
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp.le
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hDn x) (norm_nonneg _)
  have hsupp : Function.support g ⊆ Ω := by
    intro y hy
    apply hus
    apply support_fderiv_subset (𝕜 := ℝ)
    intro h0
    apply hy
    simp only [hg, h0, norm_zero, Real.zero_rpow hp.ne', ENNReal.ofReal_zero]
  have hchange : ∫⁻ x, ENNReal.ofReal |(D x).det| * g (Φ x) ≤ ∫⁻ y, g y := by
    have := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ
      (fun x _ => (hΦd x).hasFDerivWithinAt) hinj.injOn g
    rw [Measure.restrict_univ] at this
    rw [← this]
    exact setLIntegral_le_lintegral _ _
  have hdetle : ∀ x, g (Φ x) ≤ ENNReal.ofReal c * (ENNReal.ofReal |(D x).det| * g (Φ x)) := by
    intro x
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le]
    have h1 : 1 ≤ c * |(D x).det| := by
      have := hdet x
      rw [inv_le_iff_one_le_mul₀ hc] at this
      rw [mul_comm]; exact this
    calc g (Φ x) = 1 * g (Φ x) := (one_mul _).symm
      _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal h1
  unfold energy
  calc ∫⁻ x in Ω, ENNReal.ofReal (‖fderiv ℝ (fun x => u (x - t • V x)) x‖ ^ p)
      ≤ ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (fun x => u (x - t • V x)) x‖ ^ p) :=
        setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ x, ENNReal.ofReal ((1 + t * L) ^ p) * g (Φ x) := lintegral_mono hpt
    _ = ENNReal.ofReal ((1 + t * L) ^ p) * ∫⁻ x, g (Φ x) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((1 + t * L) ^ p) *
          ∫⁻ x, ENNReal.ofReal c * (ENNReal.ofReal |(D x).det| * g (Φ x)) := by
        gcongr with x
        exact hdetle x
    _ = ENNReal.ofReal ((1 + t * L) ^ p) * (ENNReal.ofReal c *
          ∫⁻ x, ENNReal.ofReal |(D x).det| * g (Φ x)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal ((1 + t * L) ^ p) * (ENNReal.ofReal c * ∫⁻ y, g y) := by
        gcongr
    _ = ENNReal.ofReal ((1 + t * L) ^ p) * ENNReal.ofReal c * ∫⁻ y in Ω, g y := by
        rw [setLIntegral_eq_of_support_subset hsupp, mul_assoc]


lemma det_eventually {L c : ℝ} (hc : 1 < c) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ B ∈ closedBall (0 : Rn n →L[ℝ] Rn n) L,
      c⁻¹ < |(ContinuousLinearMap.id ℝ (Rn n) - t • B).det| := by
  apply (isCompact_closedBall (0 : Rn n →L[ℝ] Rn n) L).eventually_forall_of_forall_eventually
  intro B _
  have hcont : Continuous fun z : ℝ × (Rn n →L[ℝ] Rn n) =>
      |(ContinuousLinearMap.id ℝ (Rn n) - z.1 • z.2).det| :=
    (ContinuousLinearMap.continuous_det.comp
      (continuous_const.sub (continuous_fst.smul continuous_snd))).abs
  have h0 : c⁻¹ < |(ContinuousLinearMap.id ℝ (Rn n) - (0 : ℝ) • B).det| := by
    simp [ContinuousLinearMap.det]
    exact inv_lt_one_of_one_lt₀ hc
  exact (hcont.tendsto ((0 : ℝ), B)).eventually (lt_mem_nhds h0)


lemma deform {p : ℝ} (hp : 0 < p) {Ω : Set (Rn n)} (hΩ : IsOpen Ω) {φ : Rn n → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφ0 : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hC : IsCompact (closure {x | φ x < 0})) (hCΩ : closure {x | φ x < 0} ⊆ Ω)
    {c : ℝ} (hc : 1 < c) :
    ∃ K : Set (Rn n), K ⊆ {x | φ x < 0} ∧ IsCompact K ∧ ∀ u, Admissible K Ω u →
      ∃ v : Rn n → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v ∧ HasCompactSupport v ∧
        tsupport v ⊆ Ω ∧ (∀ x ∈ closure {x | φ x < 0}, 1 ≤ v x) ∧
        energy p Ω v ≤ ENNReal.ofReal c * ENNReal.ofReal c * energy p Ω u := by
  set C := closure {x | φ x < 0} with hCdef
  have hφc : Continuous φ := hφ.continuous
  obtain ⟨δ0, hδ0, hsub⟩ := hC.exists_cthickening_subset_open hΩ hCΩ
  set r := δ0 / 3 with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨ψ, hψ, hψc, hψs, hψ1⟩ := exists_cutoff (Ω := Ω) hC hr0
    (by rw [show 3 * r = δ0 by rw [hr]; ring]; exact hsub)
  set w : Rn n → Rn n := fun x => Rz (fderiv ℝ φ x) with hw
  have hwd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w :=
    Rz.contDiff.comp (hφ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp))
  set V : Rn n → Rn n := fun x => ψ x • w x with hVdef
  have hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V := hψ.smul hwd
  have hVc : HasCompactSupport V := hψc.smul_right
  have hVd : Differentiable ℝ V := hV.differentiable (by simp)
  have hVz : ∀ x, x ∉ tsupport ψ → V x = 0 := fun x hx => by
    simp [hVdef, image_eq_zero_of_notMem_tsupport hx]
  have hVN : ∀ y ∈ cthickening r C, V y = w y := fun y hy => by simp [hVdef, hψ1 y hy]
  obtain ⟨L0, hL0⟩ := (hV.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hVc.fderiv (𝕜 := ℝ))
  set L := max L0 0 with hLdef
  have hL : 0 ≤ L := le_max_right _ _
  have hLb : ∀ x, ‖fderiv ℝ V x‖ ≤ L := fun x => (hL0 x).trans (le_max_left _ _)
  obtain ⟨G0, hG0⟩ := hV.continuous.bounded_above_of_compact_support hVc
  set G := max G0 1 with hGdef
  have hG : 0 < G := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hGb : ∀ x, ‖V x‖ ≤ G := fun x => (hG0 x).trans (le_max_left _ _)
  have hLip : ∀ x y, ‖V y - V x‖ ≤ L * ‖y - x‖ := fun x y =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hVd z) (fun z _ => hLb z)
      convex_univ (mem_univ x) (mem_univ y)
  -- a uniform positivity on `C`
  obtain ⟨η0, hη0, hη⟩ : ∃ η0 > 0, ∀ x ∈ C, η0 ≤ -φ x ∨ η0 ≤ ‖V x‖ ^ 2 := by
    by_cases hne : C.Nonempty
    · set F : Rn n → ℝ := fun x => max (-φ x) (‖V x‖ ^ 2) with hF
      have hFc : Continuous F := (hφc.neg).max (hV.continuous.norm.pow 2)
      obtain ⟨x0, hx0C, hmin⟩ := hC.exists_isMinOn hne hFc.continuousOn
      have hφle : φ x0 ≤ 0 := closure_lt_subset_le hφc continuous_const hx0C
      have hpos : 0 < F x0 := by
        rcases hφle.lt_or_eq with hlt | heq
        · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
        · have h1 : fderiv ℝ φ x0 ≠ 0 := hφ0 x0 heq
          have h2 : V x0 ≠ 0 := by
            rw [hVN x0 (self_subset_cthickening C hx0C)]
            intro h3
            apply h1
            rw [← norm_eq_zero, ← norm_Rz]
            simpa [hw] using h3
          exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
      refine ⟨F x0, hpos, fun x hx => ?_⟩
      have := hmin hx
      simp only [mem_ofPred_eq] at this
      exact le_max_iff.1 this
    · refine ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hne⟩
  -- choice of the time `t`
  have ev1 : ∀ᶠ t in 𝓝 (0 : ℝ), t * L < 1 / 2 := by
    have : Tendsto (fun t : ℝ => t * L) (𝓝 0) (𝓝 (0 * L)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  have ev2 : ∀ᶠ t in 𝓝 (0 : ℝ), t * G < r := by
    have : Tendsto (fun t : ℝ => t * G) (𝓝 0) (𝓝 (0 * G)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds hr0)
  have ev3 : ∀ᶠ t in 𝓝 (0 : ℝ), (1 + t * L) ^ p < c := by
    have hcont : Continuous fun t : ℝ => (1 + t * L) ^ p :=
      (continuous_const.add (continuous_id.mul continuous_const)).rpow_const
        (fun _ => Or.inr hp.le)
    have : Tendsto (fun t : ℝ => (1 + t * L) ^ p) (𝓝 0) (𝓝 ((1 + 0 * L) ^ p)) :=
      hcont.tendsto 0
    rw [zero_mul, add_zero, Real.one_rpow] at this
    exact this.eventually (gt_mem_nhds hc)
  have ev4 := det_eventually (n := n) (L := L) hc
  obtain ⟨t, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ht⟩ :=
    ((((ev1.and ev2).and ev3).and ev4).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)) |>.exists
  have ht0 : 0 < t := ht
  set Φ : Rn n → Rn n := fun x => x - t • V x with hΦ
  have hΦc : Continuous Φ := continuous_id.sub (hV.continuous.const_smul t)
  have hinj : Function.Injective Φ := by
    intro x y hxy
    have e : x - y = t • (V x - V y) := by
      simp only [hΦ] at hxy
      rw [smul_sub]
      linear_combination (norm := abel_nf) hxy
    have hb : ‖x - y‖ ≤ t * L * ‖x - y‖ := by
      calc ‖x - y‖ = t * ‖V x - V y‖ := by
            rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
        _ ≤ t * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hLip y x) ht0.le
        _ = t * L * ‖x - y‖ := by ring
    have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  set s := min η0 (t * η0 / 2) with hsdef
  have hs : 0 < s := lt_min hη0 (by positivity)
  set K : Set (Rn n) := {y | φ y ≤ -s} with hK
  have hKA : K ⊆ {x | φ x < 0} := fun y hy => by
    simp only [hK, mem_ofPred_eq] at hy ⊢; linarith
  have hKc : IsCompact K :=
    hC.of_isClosed_subset (isClosed_le hφc continuous_const) (hKA.trans subset_closure)
  have hΦK : ∀ x ∈ C, Φ x ∈ K := by
    intro x hx
    have hdec := phi_decrease (hφ.differentiable (by simp)) hL hLip (N := cthickening r C)
      (fun y hy z => by rw [hVN y hy]; exact inner_Rz _ _) ht0 h1.le
      (x := x) (fun τ hτ => by
        apply mem_cthickening_of_dist_le _ x r C hx
        rw [dist_eq_norm, show x - τ • V x - x = -(τ • V x) by abel, norm_neg, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hτ.1]
        calc τ * ‖V x‖ ≤ t * G := mul_le_mul hτ.2 (hGb x) (norm_nonneg _) ht0.le
          _ ≤ r := h2.le)
    have hφx : φ x ≤ 0 := closure_lt_subset_le hφc continuous_const hx
    show φ (x - t • V x) ≤ -s
    have hs1 : s ≤ η0 := min_le_left _ _
    have hs2 : s ≤ t * η0 / 2 := min_le_right _ _
    rcases hη x hx with hcase | hcase
    · have : 0 ≤ t * ‖V x‖ ^ 2 / 2 := by positivity
      linarith
    · have : t * η0 / 2 ≤ t * ‖V x‖ ^ 2 / 2 := by
        have := mul_le_mul_of_nonneg_left hcase ht0.le; linarith
      linarith
  refine ⟨K, hKA, hKc, fun u hu => ?_⟩
  obtain ⟨hud, huc, hus, hu1⟩ := hu
  have hsupp : tsupport (fun x => u (Φ x)) ⊆ tsupport u ∪ tsupport ψ := by
    intro x hx
    have hx' := tsupport_comp_subset_preimage u hΦc hx
    by_cases hxψ : x ∈ tsupport ψ
    · exact Or.inr hxψ
    · left
      have : Φ x = x := by simp [hΦ, hVz x hxψ]
      rw [mem_preimage, this] at hx'
      exact hx'
  refine ⟨fun x => u (Φ x), hud.comp (contDiff_id.sub (hV.const_smul t)), ?_, ?_, ?_, ?_⟩
  · exact IsCompact.of_isClosed_subset (huc.isCompact.union hψc.isCompact) (isClosed_tsupport _)
      hsupp
  · exact hsupp.trans (union_subset hus hψs)
  · intro x hx
    exact hu1 _ (hΦK x hx)
  · have hdet : ∀ x, c⁻¹ ≤ |(ContinuousLinearMap.id ℝ (Rn n) - t • fderiv ℝ V x).det| :=
      fun x => (h4 _ (mem_closedBall_zero_iff.2 (hLb x))).le
    refine (energy_comp hp hVd ht0.le hLb (by linarith) hdet hinj
      (hud.differentiable (by simp)) hus).trans ?_
    gcongr


lemma le_mul_capK {p : ℝ} {K Ω : Set (Rn n)} {X a : ENNReal} (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (h : ∀ u, Admissible K Ω u → X ≤ a * energy p Ω u) : X ≤ a * capK p K Ω := by
  unfold capK
  rw [ENNReal.mul_iInf_of_ne ha0 hat]
  refine le_iInf fun u => ?_
  rw [ENNReal.mul_iInf_of_ne ha0 hat]
  exact le_iInf fun hu => h u hu

theorem main_proof (n : ℕ) (p : ℝ) (hp : 1 < p) (Ω A : Set (Rn n)) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hA : IsOpen A) (hAΩ : closure A ⊆ Ω)
    (hsmooth : ∃ φ : Rn n → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
      A = {x | φ x < 0} ∧ ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0) :
    cap p A Ω = cap p (closure A) Ω := by
  obtain ⟨φ, hφ, rfl, hφ0⟩ := hsmooth
  have hp0 : 0 < p := by linarith
  set A : Set (Rn n) := {x | φ x < 0} with hAdef
  have hAsub : A ⊆ Ω := subset_closure.trans hAΩ
  have hC : IsCompact (closure A) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (hΩb.subset hAΩ)
  have hcapA : cap p A Ω = capStar p A Ω := cap_open hA hAsub
  apply le_antisymm
  · rw [hcapA]
    unfold cap
    exact le_iInf₂ fun U hU => capStar_mono (subset_closure.trans hU.1)
  · -- the key estimate
    have key : ∀ e : ℝ, 0 < e → e < 1 → cap p (closure A) Ω ≤
        ENNReal.ofReal (((1 - e)⁻¹) ^ p * ((1 + e) * (1 + e))) * cap p A Ω := by
      intro e he0 he1
      obtain ⟨K, hKA, hKc, hK⟩ := deform hp0 hΩ hφ hφ0 hC hAΩ (c := 1 + e) (by linarith)
      have hpos : 0 < ((1 - e)⁻¹) ^ p * ((1 + e) * (1 + e)) := by
        have : 0 < (1 - e)⁻¹ := inv_pos.2 (by linarith)
        have : 0 < 1 + e := by linarith
        positivity
      have h1 : cap p (closure A) Ω ≤
          ENNReal.ofReal (((1 - e)⁻¹) ^ p * ((1 + e) * (1 + e))) * capK p K Ω := by
        apply le_mul_capK (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top
        intro u hu
        obtain ⟨v, hv, hvc, hvs, hv1, hve⟩ := hK u hu
        refine (cap_le_of_ge_one hΩ hAΩ hv hvc hvs hv1 he0 he1).trans ?_
        have hinvp : 0 ≤ ((1 - e)⁻¹) ^ p := Real.rpow_nonneg (inv_nonneg.2 (by linarith)) _
        rw [ENNReal.ofReal_mul hinvp, ENNReal.ofReal_mul (by linarith), mul_assoc,
          mul_assoc]
        gcongr
        rw [← mul_assoc]
        exact hve
      refine h1.trans ?_
      gcongr
      rw [hcapA]
      unfold capStar
      exact le_iSup₂_of_le (f := fun (K : Set (Rn n)) (_ : K ⊆ A ∧ IsCompact K) => capK p K Ω)
        K ⟨hKA, hKc⟩ le_rfl
    -- pass to the limit `e → 0`
    set g : ℝ → ℝ := fun e => ((1 - e)⁻¹) ^ p * ((1 + e) * (1 + e)) with hg
    have hgc : ContinuousAt g 0 := by
      have h1 : ContinuousAt (fun e : ℝ => ((1 - e)⁻¹) ^ p) 0 :=
        ((continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)).rpow_const
          (Or.inr hp0.le)
      exact h1.mul ((continuousAt_const.add continuousAt_id).mul
        (continuousAt_const.add continuousAt_id))
    have hg0 : g 0 = 1 := by simp [hg]
    have hlim : Tendsto (fun e => ENNReal.ofReal (g e) * cap p A Ω) (𝓝[>] (0 : ℝ))
        (𝓝 (1 * cap p A Ω)) := by
      apply ENNReal.Tendsto.mul_const _ (Or.inl one_ne_zero)
      rw [← ENNReal.ofReal_one, ← hg0]
      exact (ENNReal.tendsto_ofReal hgc.tendsto).mono_left nhdsWithin_le_nhds
    rw [one_mul] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with e he
    exact key e he.1 he.2

end OMA.P_mo_401401

theorem OMA.solution : type_of% @OMA.S_mo_401401.main := by
  intro n p hp Ω A hΩ hΩb hA hAΩ hsmooth
  exact OMA.P_mo_401401.main_proof n p hp Ω A hΩ hΩb hA hAΩ hsmooth
