import OMAStatements.S_mo_216034
import Mathlib

/-!
Disproof of the statement of MathOverflow 216034: not every smooth vector field with a
non-degenerate zero is linear in suitable smooth coordinates around the zero.

Counterexample: the resonant node V (x, y) = (x, 2 y + x ^ 2) on the plane, at the origin. Its
derivative at 0 is diag(1, 2), and the eigenvalues satisfy the resonance 2 = 2 * 1.

Proof. Let φ be of class C^2 on an open set U containing 0, with L = Dφ(0) bijective, and let A be
linear with Dφ(z) (V z) = A (φ z) on U (`core`; the statement asks for a smooth φ, so two
derivatives are more than enough). Put a = L e1, b = L e2, c = D^2 φ(0)(e1, e1).
* On the second axis V (t e2) = 2 t e2, so 2 t Dφ(t e2) e2 = A φ(t e2) near t = 0; the derivative
  at t = 0 gives 2 b = A b.
* On the first axis V (t e1) = t e1 + t^2 e2, so t Dφ(t e1) e1 + t^2 Dφ(t e1) e2 = A φ(t e1) near
  t = 0. Differentiating once on a neighbourhood of 0 and evaluating at 0 gives a = A a;
  differentiating the resulting identity once more at 0 gives 2 c + 2 b = A c.
* Write c = L w = w0 a + w1 b. Then A c = w0 a + 2 w1 b and the last identity becomes
  w0 a + 2 b = 0, that is L (w0 e1 + 2 e2) = 0, so w0 e1 + 2 e2 = 0 by injectivity, which is false
  in the second coordinate.
-/

namespace OMA.P_mo_216034

open Filter Topology

/-- The plane. -/
abbrev E : Type := EuclideanSpace ℝ (Fin 2)

/-- If `k` is continuous at `0` then `t ↦ t • k t` has derivative `k 0` at `0`. -/
lemma hasDerivAt_smul_self {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℝ → F)
    (hk : ContinuousAt k 0) : HasDerivAt (fun t : ℝ => t • k t) (k 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h1 : Tendsto k (𝓝[≠] 0) (𝓝 (k 0)) := hk.tendsto.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp [smul_smul, inv_mul_cancel₀ ht']

/-- A function that vanishes on an open set has derivative zero there. -/
lemma deriv_zero_of_eqOn {S : Set ℝ} (hS : IsOpen S) {F : ℝ → E} (hF : ∀ t ∈ S, F t = 0)
    {t : ℝ} (ht : t ∈ S) {F' : E} (h : HasDerivAt F F' t) : F' = 0 := by
  have h0 : HasDerivAt F 0 t :=
    (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq
      (by filter_upwards [hS.mem_nhds ht] with s hs using hF s hs)
  exact h.unique h0

section curves

variable {U : Set E} {φ : E → E}

lemma curve_phi (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) (u : E) {t : ℝ} (ht : t • u ∈ U) :
    HasDerivAt (fun s : ℝ => φ (s • u)) (fderiv ℝ φ (t • u) u) t := by
  have h1 : HasFDerivAt φ (fderiv ℝ φ (t • u)) (t • u) :=
    ((hφ.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds ht)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => s • u) u t := by
    simpa using (hasDerivAt_id t).smul_const u
  exact h1.comp_hasDerivAt t h2

lemma curve_D (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) (u v : E) {t : ℝ} (ht : t • u ∈ U) :
    HasDerivAt (fun s : ℝ => fderiv ℝ φ (s • u) v) (fderiv ℝ (fderiv ℝ φ) (t • u) u v) t := by
  have hD : ContDiffOn ℝ 1 (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by norm_num)
  have h1 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (t • u)) (t • u) :=
    ((hD.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds ht)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => s • u) u t := by
    simpa using (hasDerivAt_id t).smul_const u
  have h3 := h1.comp_hasDerivAt t h2
  exact (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt t h3

lemma curve_D2_cont (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) (u v : E) (h0 : (0 : E) ∈ U) :
    ContinuousAt (fun s : ℝ => fderiv ℝ (fderiv ℝ φ) (s • u) u v) 0 := by
  have hD : ContDiffOn ℝ 1 (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by norm_num)
  have hc : ContinuousOn (fderiv ℝ (fderiv ℝ φ)) U := hD.continuousOn_fderiv_of_isOpen hU le_rfl
  have hc0 : ContinuousAt (fderiv ℝ (fderiv ℝ φ)) ((0 : ℝ) • u) := by
    rw [zero_smul]; exact hc.continuousAt (hU.mem_nhds h0)
  have h1 : ContinuousAt (fun s : ℝ => fderiv ℝ (fderiv ℝ φ) (s • u)) 0 :=
    ContinuousAt.comp (g := fderiv ℝ (fderiv ℝ φ)) (f := fun s : ℝ => s • u) hc0 (by fun_prop)
  exact (ContinuousLinearMap.apply ℝ E v).continuous.continuousAt.comp
    ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) u).continuous.continuousAt.comp h1)

end curves

/-- First basis vector. -/
noncomputable def e1 : E := EuclideanSpace.single 0 1

/-- Second basis vector. -/
noncomputable def e2 : E := EuclideanSpace.single 1 1

/-- The resonant node `V (x, y) = (x, 2 y + x ^ 2)`. -/
noncomputable def V (z : E) : E := !₂[z 0, 2 * z 1 + z 0 ^ 2]

lemma V_e1 (t : ℝ) : V (t • e1) = t • e1 + t • (t • e2) := by
  ext i
  fin_cases i <;> simp [V, e1, e2]
  ring

lemma V_e2 (t : ℝ) : V (t • e2) = t • ((2 : ℝ) • e2) := by
  ext i
  fin_cases i <;> simp [V, e2]
  ring

lemma decomp (w : E) : w = w 0 • e1 + w 1 • e2 := by
  ext i
  fin_cases i <;> simp [e1, e2]

theorem core (U : Set E) (φ : E → E) (A : E →L[ℝ] E) (hU : IsOpen U) (h0 : (0 : E) ∈ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hL : Function.Bijective (fderiv ℝ φ 0))
    (hEq : ∀ z ∈ U, fderiv ℝ φ z (V z) = A (φ z)) : False := by
  -- parameter sets of the two axes
  have hS : ∀ u : E, IsOpen {t : ℝ | t • u ∈ U} := fun u =>
    hU.preimage (by fun_prop : Continuous fun t : ℝ => t • u)
  have h0S : ∀ u : E, (0 : ℝ) ∈ {t : ℝ | t • u ∈ U} := fun u => by simpa using h0
  have hPc : ∀ u v : E, ContinuousAt (fun s : ℝ => fderiv ℝ φ (s • u) v) 0 := fun u v =>
    (curve_D hU hφ u v (h0S u)).continuousAt
  -- the second axis: `A b = 2 b`
  have hb : (2 : ℝ) • fderiv ℝ φ 0 e2 - A (fderiv ℝ φ 0 e2) = 0 := by
    have hF : ∀ t ∈ {t : ℝ | t • e2 ∈ U},
        t • ((2 : ℝ) • fderiv ℝ φ (t • e2) e2) - A (φ (t • e2)) = 0 := by
      intro t ht
      have := hEq (t • e2) ht
      rw [V_e2, map_smul, map_smul] at this
      rw [this, sub_self]
    have hd : HasDerivAt (fun t : ℝ => t • ((2 : ℝ) • fderiv ℝ φ (t • e2) e2) - A (φ (t • e2)))
        ((2 : ℝ) • fderiv ℝ φ ((0 : ℝ) • e2) e2 - A (fderiv ℝ φ ((0 : ℝ) • e2) e2)) 0 :=
      (hasDerivAt_smul_self (fun t : ℝ => (2 : ℝ) • fderiv ℝ φ (t • e2) e2)
        (ContinuousAt.fun_smul continuousAt_const (hPc e2 e2))).sub
        (A.hasFDerivAt.comp_hasDerivAt 0 (curve_phi hU hφ e2 (h0S e2)))
    have := deriv_zero_of_eqOn (hS e2) hF (h0S e2) hd
    simpa using this
  -- the first axis
  have hF : ∀ t ∈ {t : ℝ | t • e1 ∈ U},
      t • fderiv ℝ φ (t • e1) e1 + t • (t • fderiv ℝ φ (t • e1) e2) - A (φ (t • e1)) = 0 := by
    intro t ht
    have := hEq (t • e1) ht
    rw [V_e1, map_add, map_smul, map_smul, map_smul] at this
    rw [this, sub_self]
  have hF1 : ∀ t ∈ {t : ℝ | t • e1 ∈ U},
      (t • fderiv ℝ (fderiv ℝ φ) (t • e1) e1 e1 + (1 : ℝ) • fderiv ℝ φ (t • e1) e1)
        + (t • (t • fderiv ℝ (fderiv ℝ φ) (t • e1) e1 e2 + (1 : ℝ) • fderiv ℝ φ (t • e1) e2)
          + (1 : ℝ) • (t • fderiv ℝ φ (t • e1) e2))
        - A (fderiv ℝ φ (t • e1) e1) = 0 := by
    intro t ht
    have hd := (((hasDerivAt_id t).smul (curve_D hU hφ e1 e1 ht)).add
      ((hasDerivAt_id t).smul ((hasDerivAt_id t).smul (curve_D hU hφ e1 e2 ht)))).sub
      (A.hasFDerivAt.comp_hasDerivAt t (curve_phi hU hφ e1 ht))
    exact deriv_zero_of_eqOn (hS e1) hF ht hd
  have ha : fderiv ℝ φ 0 e1 - A (fderiv ℝ φ 0 e1) = 0 := by
    simpa using hF1 0 (h0S e1)
  -- second differentiation at `0`: `2 c + 2 b = A c`
  have hc : fderiv ℝ (fderiv ℝ φ) 0 e1 e1 + fderiv ℝ (fderiv ℝ φ) 0 e1 e1
      + (fderiv ℝ φ 0 e2 + fderiv ℝ φ 0 e2) - A (fderiv ℝ (fderiv ℝ φ) 0 e1 e1) = 0 := by
    have hk : ContinuousAt (fun t : ℝ => t • fderiv ℝ (fderiv ℝ φ) (t • e1) e1 e2
        + (1 : ℝ) • fderiv ℝ φ (t • e1) e2) 0 :=
      (ContinuousAt.fun_smul continuousAt_id (curve_D2_cont hU hφ e1 e2 h0)).add
        (ContinuousAt.fun_smul continuousAt_const (hPc e1 e2))
    have hd := (((hasDerivAt_smul_self _ (curve_D2_cont hU hφ e1 e1 h0)).add
      ((curve_D hU hφ e1 e1 (h0S e1)).const_smul (1 : ℝ))).add
      ((hasDerivAt_smul_self _ hk).add
        (((hasDerivAt_id (0 : ℝ)).smul (curve_D hU hφ e1 e2 (h0S e1))).const_smul (1 : ℝ)))).sub
      (A.hasFDerivAt.comp_hasDerivAt 0 (curve_D hU hφ e1 e1 (h0S e1)))
    have := deriv_zero_of_eqOn (hS e1) hF1 (h0S e1) hd
    simpa using this
  -- linear algebra
  obtain ⟨w, hw⟩ := hL.2 (fderiv ℝ (fderiv ℝ φ) 0 e1 e1)
  have hw' : fderiv ℝ (fderiv ℝ φ) 0 e1 e1 = w 0 • fderiv ℝ φ 0 e1 + w 1 • fderiv ℝ φ 0 e2 := by
    rw [← hw]
    conv_lhs => rw [decomp w]
    simp
  have hAc : A (fderiv ℝ (fderiv ℝ φ) 0 e1 e1)
      = w 0 • A (fderiv ℝ φ 0 e1) + w 1 • A (fderiv ℝ φ 0 e2) := by
    rw [hw']; simp
  have hker : fderiv ℝ φ 0 (w 0 • e1 + (2 : ℝ) • e2) = fderiv ℝ φ 0 0 := by
    rw [map_add, map_smul, map_smul, map_zero]
    rw [hAc, hw'] at hc
    linear_combination (norm := module) hc - w 0 • ha - w 1 • hb
  have hz := hL.1 hker
  have h1 := congrArg (fun z : E => z 1) hz
  simp [e1, e2] at h1

/-- The linear part `B (x, y) = (x, 2 y)` of `V` at the origin. -/
noncomputable def B : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (EuclideanSpace.proj (1 : Fin 2)).smulRight e2

lemma V_eq : V = fun z : E => B z + ((EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ) z) ^ 2 • e2 := by
  funext z
  ext i
  fin_cases i <;> simp [V, B, e2]
  ring

lemma V_zero : V 0 = 0 := by
  ext i
  fin_cases i <;> simp [V]

lemma V_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V := by
  rw [V_eq]
  exact B.contDiff.add
    (((EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).contDiff.pow 2).smul contDiff_const)

lemma V_fderiv : HasFDerivAt V B 0 := by
  rw [V_eq]
  have h1 : HasFDerivAt
      (fun z : E => ((EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ) z) ^ 2 • e2)
      (0 : E →L[ℝ] E) 0 := by
    have h := (((EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).hasFDerivAt (x := (0 : E))).pow
      2).smul_const e2
    have hz : ((2 • (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ) (0 : E) ^ (2 - 1)) •
        (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ)).smulRight e2 = (0 : E →L[ℝ] E) := by
      ext
      simp
    rw [hz] at h
    exact h
  have h2 := B.hasFDerivAt.add h1
  rw [add_zero] at h2
  exact h2

lemma B_bij : Function.Bijective B := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    have h0 := congrArg (fun y : E => y 0) hz
    have h1 := congrArg (fun y : E => y 1) hz
    simp [B, e2] at h0 h1
    ext i
    fin_cases i <;> simp [h0, h1]
  · intro y
    refine ⟨y - (y 1 / 2) • e2, ?_⟩
    ext i
    fin_cases i
    · simp [B, e2]
    · simp [B, e2]
      ring

end OMA.P_mo_216034

open OMA.P_mo_216034 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_216034.main) := by
  intro h
  have hb : Function.Bijective (fderiv ℝ V 0) := by
    rw [V_fderiv.fderiv]
    exact B_bij
  obtain ⟨U, φ, A, hU, h0, hφ, hL, hEq⟩ := h 2 V 0 V_smooth V_zero hb
  exact core U φ A hU h0 (hφ.of_le (WithTop.coe_le_coe.2 le_top)) hL hEq
