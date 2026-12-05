import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1

/-! # One descent and a parity-restricted Taylor jet

The first hypothesis is the central functional equation of the usual completion
at some positive conductor, as furnished by modularity over the rationals. It
is stated near 1 so that no evaluation at a pole of the Gamma factor is needed.
The second is an arithmetic vanishing test: at one positive-count descent it
suffices to check the completed Taylor derivatives of the matching parity.
The other coefficients vanish by reflection. The analytic unit at the center
transfers the jet back to the given ordinary L-function.

The proof of the two-layer convergence estimate below adapts @theopavlove's
desk notes #640135, #640150 and #640174. Credit for this reduction: @Cameron-Lyons.
-/
-- uses note #640135
-- uses note #640150
-- uses note #640174
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H3_R1
open Filter
open scoped Topology

private theorem sum_of_drop (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    (m b : ℕ) (hb : 0 < b) :
    let Y := fun n : ℕ =>
      Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) (2^n)).range) *
        Nat.card {x : B // (2^n : ℕ) • x = 0}
    Y (m+1) < b * Y m → Summable (fun n : ℕ => (Y n : ℝ) / (b : ℝ)^n) := by
  let R (n : ℕ) := (nsmulAddMonoidHom (α := A) (2^n)).range
  let T (n : ℕ) := (nsmulAddMonoidHom (α := B) (2^n)).ker
  let Q (n : ℕ) := (R (n+1)).comap (nsmulAddMonoidHom (2^n))
  let V (n : ℕ) := T 1 ⊓ (nsmulAddMonoidHom (α := B) (2^n)).range
  let X (n : ℕ) := (R n).index * Nat.card (T n)
  let F (n : ℕ) := (Q n).index * Nat.card (V n)

  have quotient_step (n : ℕ) : (R (n+1)).index = (Q n).index * (R n).index := by
    unfold Q
    rw [AddSubgroup.index_comap]
    apply (AddSubgroup.relIndex_mul_index _).symm
    rintro _ ⟨y, rfl⟩
    exact ⟨2 • y, by change (2^n : ℕ) • ((2 : ℕ) • y) = (2^(n+1) : ℕ) • y;
                       rw [← mul_smul, ← pow_succ]⟩

  have torsion_step (n : ℕ) : Nat.card (T (n+1)) = Nat.card (V n) * Nat.card (T n) := by
    let f := (nsmulAddMonoidHom (α := B) (2^n)).comp (T (n+1)).subtype
    have hR : f.range = V n := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨?_, ⟨y.1, rfl⟩⟩
        change (2 : ℕ) • ((2^n : ℕ) • y.val) = 0
        rw [← mul_smul, ← pow_succ']
        exact y.property
      · rintro ⟨hx, y, rfl⟩
        refine ⟨⟨y, ?_⟩, rfl⟩
        change (2^(n+1) : ℕ) • y = 0
        rw [pow_succ', mul_smul]
        exact hx
    let e : f.ker ≃ T n :=
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩
        invFun := fun x ↦ ⟨⟨x.val, by
          change (2^(n+1) : ℕ) • x.val = 0
          rw [pow_succ', mul_smul, show (2^n : ℕ) • x.val = 0 from x.property, smul_zero]⟩, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← hR, ← Nat.card_congr e, ← AddSubgroup.index_ker]
    exact f.ker.index_mul_card.symm

  have step (n : ℕ) : X (n+1) = F n * X n := by
    unfold X F
    rw [quotient_step, torsion_step]
    ring

  have q_mono : Monotone (Q) := by
    apply monotone_nat_of_le_succ
    rintro n x ⟨y, hy⟩
    refine ⟨y, ?_⟩
    change (2^(n+1) : ℕ) • y = (2^n : ℕ) • x at hy
    change (2^(n+1+1) : ℕ) • y = (2^(n+1) : ℕ) • x
    simpa only [← mul_smul, ← pow_succ'] using congrArg (fun z : A ↦ (2 : ℕ) • z) hy

  have v_anti : Antitone (V) := by
    apply antitone_nat_of_succ_le
    rintro n x ⟨hx, y, hy⟩
    refine ⟨hx, ⟨(2 : ℕ) • y, ?_⟩⟩
    change (2^n : ℕ) • ((2 : ℕ) • y) = x
    rw [← mul_smul, ← pow_succ]
    exact hy

  have f_anti (hA : Finite (A ⧸ R 1)) (hB : Finite (T 1)) : Antitone (F) := by
    let _ := hA
    let _ := hB
    intro m n hmn
    apply Nat.mul_le_mul
    · apply Nat.le_of_dvd _ (AddSubgroup.index_dvd_of_le (q_mono hmn))
      refine Nat.pos_of_dvd_of_pos (AddSubgroup.index_dvd_of_le (show R 1 ≤ Q m from ?_)) ?_
      · rintro _ ⟨y, rfl⟩
        exact ⟨y, by change (2^(m+1) : ℕ) • y = (2^m : ℕ) • ((2 : ℕ) • y);
                     rw [pow_succ, mul_smul]⟩
      · exact Nat.card_pos (α := A ⧸ R 1)
    · let : Finite (V m) := Finite.of_injective _ (AddSubgroup.inclusion_injective
        (show V m ≤ T 1 from inf_le_left))
      exact Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective (v_anti hmn))

  have sum_of_two_layers (hA : Finite (A ⧸ R 1)) (hB : Finite (T 1))
      (m b : ℕ) (hb : 0 < b) (h : X (m+1) < b * X m) :
      Summable (fun n : ℕ ↦ (X n : ℝ) / (b : ℝ)^n) := by
    rw [step] at h
    have hf : F m < b := lt_of_not_ge fun hg ↦ (not_le_of_gt h) (Nat.mul_le_mul_right _ hg)
    have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
    apply summable_of_ratio_norm_eventually_le (r := (F m : ℝ) / b)
      ((div_lt_one hb').2 (by exact_mod_cast hf))
    filter_upwards [eventually_ge_atTop m] with n hn
    have hstep : X (n+1) ≤ F m * X n := by
      rw [step]
      exact Nat.mul_le_mul_right _ (f_anti hA hB hn)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ]
    calc
      (X (n+1) : ℝ) / ((b : ℝ)^n * b) ≤
          ((F m : ℝ) * X n) / ((b : ℝ)^n * b) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hstep) (by positivity)
      _ = (F m : ℝ) / b * ((X n : ℝ) / (b : ℝ)^n) := by
        field_simp

  have finite_first_of_positive (n : ℕ) (hx : X (n+1) ≠ 0) :
      Finite (A ⧸ R 1) ∧ Finite (T 1) := by
    obtain ⟨hA, hB⟩ := mul_ne_zero_iff.mp hx
    let : Finite (A ⧸ R (n+1)) := Nat.finite_of_card_ne_zero hA
    let : Finite (T (n+1)) := Nat.finite_of_card_ne_zero hB
    constructor
    · have hc : R (n+1) ≤ (R 1).comap (AddMonoidHom.id A) := by
        rintro _ ⟨x, rfl⟩
        exact ⟨(2^n : ℕ) • x, by change (2 : ℕ) • ((2^n : ℕ) • x) = (2^(n+1) : ℕ) • x;
                                  rw [← mul_smul, ← pow_succ']⟩
      apply Finite.of_surjective (QuotientAddGroup.map _ _ _ hc)
      intro y
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (R 1) y
      exact ⟨QuotientAddGroup.mk' (R (n+1)) x, rfl⟩
    · have hc : T 1 ≤ T (n+1) := by
        intro x hx
        change (2^(n+1) : ℕ) • x = 0
        rw [pow_succ, mul_smul, show (2 : ℕ) • x = 0 from hx, smul_zero]
      exact Finite.of_injective _ (AddSubgroup.inclusion_injective hc)
  change X (m+1) < b * X m → Summable (fun n : ℕ => (X n : ℝ) / (b : ℝ)^n)
  intro h
  by_cases hfin : Finite (A ⧸ R 1) ∧ Finite (T 1)
  · exact sum_of_two_layers hfin.1 hfin.2 m b hb h
  · have zero (n : ℕ) : X (n+1) = 0 :=
      not_not.mp fun hn => hfin (finite_first_of_positive n hn)
    apply (summable_nat_add_iff 1).mp
    simp [zero]

private theorem length_iff {u v k : ℕ} (hp : 0 < u) :
    k < Nat.log 2 (v/u) ↔ 2^(k+1)*u ≤ v := by
  rw [←Nat.le_div_iff_mul_le hp]
  by_cases h : v/u = 0
  · simp [h]
  · exact Nat.le_log_iff_pow_le (by decide) h

/-- Reflection determines all derivatives of the parity opposite to the sign. -/
private theorem forced_zero {F : ℂ → ℂ} {ε : ℂ}
    (reflection : (fun s : ℂ => F (2-s)) =ᶠ[𝓝 1] (fun s => ε * F s))
    (k : ℕ) (mismatch : (-1 : ℂ)^k ≠ ε) : iteratedDeriv k F 1 = 0 := by
  have h := reflection.iteratedDeriv_eq k
  rw [iteratedDeriv_comp_const_sub,iteratedDeriv_const_mul_field] at h
  norm_num only [show (2:ℂ)-1=1 by norm_num,smul_eq_mul] at h
  exact (mul_eq_zero.mp (show ((-1 : ℂ)^k-ε)*iteratedDeriv k F 1=0 by
    rw [sub_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr mismatch)

/-- Multiplication by a nonvanishing local analytic factor preserves the
length of every vanishing jet, including a locally zero germ. -/
private theorem unit_jet {L U : ℂ → ℂ} (hL : AnalyticAt ℂ L 1) (hU : AnalyticAt ℂ U 1)
    (nonzero : U 1 ≠ 0) (j : ℕ) :
    (∀ k < j, iteratedDeriv k L 1 = 0) ↔
    (∀ k < j, iteratedDeriv k (U*L) 1 = 0) := by
  rw [←natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hL,
    ←natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hU.mul hL),
    analyticOrderAt_mul hU hL,hU.analyticOrderAt_eq_zero.mpr nonzero,zero_add]

private theorem signed_jet {L U : ℂ → ℂ} {ε : ℂ} (hL : AnalyticAt ℂ L 1)
    (hU : AnalyticAt ℂ U 1) (hu : U 1 ≠ 0)
    (symm : (fun s : ℂ => (U*L) (2-s)) =ᶠ[𝓝 1] (fun s => ε * (U*L) s)) (j : ℕ) :
    (∀ k < j, iteratedDeriv k L 1 = 0) ↔
    ∀ k < j, (-1 : ℂ)^k = ε → iteratedDeriv k (U*L) 1 = 0 := by
  rw [unit_jet hL hU hu]
  exact ⟨fun h k hk _ => h k hk, fun h k hk => by
    by_cases p : (-1 : ℂ)^k = ε
    · exact h k hk p
    · exact forced_zero symm k p⟩

private theorem center_unit (N : ℕ) :
    let U := fun s : ℂ => Complex.exp (s * (Real.log (Real.sqrt N / (2*Real.pi)) : ℂ)) * Complex.Gamma s
    AnalyticAt ℂ U 1 ∧ U 1 ≠ 0 := by
  intro U
  constructor
  ·
    have gamma : AnalyticAt ℂ Complex.Gamma 1 := by
      apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      have near : ∀ᶠ z : ℂ in 𝓝 1, 0 < z.re := Complex.continuous_re.continuousAt (Ioi_mem_nhds (by norm_num : (0:ℝ) < (1:ℂ).re))
      filter_upwards [near] with z hz
      apply Complex.differentiableAt_Gamma
      intro m hm
      rw [hm] at hz
      simp at hz
      exact (Nat.cast_nonneg m : (0:ℝ) ≤ m).not_gt hz
    exact AnalyticAt.mul (by fun_prop) gamma
  · simp [U,Complex.Gamma_one]

/-- Local signed conductor functional equation. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L →
    ∃ N : ℕ, 0 < N ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      let U := fun s : ℂ => Complex.exp (s * (Real.log (Real.sqrt N / (2*Real.pi)) : ℂ)) * Complex.Gamma s
      ∀ᶠ s : ℂ in 𝓝 1, (U*L) (2-s) = ε*(U*L) s

/-- A finite Taylor-derivative test restricted to the sign of the completion. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L →
    ∀ N : ℕ, 0 < N → ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
      let U := fun s : ℂ => Complex.exp (s * (Real.log (Real.sqrt N / (2*Real.pi)) : ℂ)) * Complex.Gamma s
      (∀ᶠ s : ℂ in 𝓝 1, (U*L) (2-s) = ε*(U*L) s) →
      let X := fun n : ℕ =>
        Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) (2^n)).range) *
          Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
      ∃ m, 0 < X m ∧ ∀ k < Nat.log 2 (X (m+1)/X m),
        (-1:ℂ)^k = ε → iteratedDeriv k (U*L) 1 = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1.H3 := by
  intro eqn bound E _ L cont X k nz
  obtain ⟨N,hN,ε,sign,reflected⟩ := eqn E L cont
  obtain ⟨m,hm,van⟩ := bound E L cont N hN ε sign reflected
  obtain ⟨analytic,unit⟩ := center_unit N
  have ordinary := (signed_jet (cont.1 1) analytic unit reflected
    (Nat.log 2 (X (m+1)/X m))).mpr van
  have drop : X (m+1) < 2^(k+1) * X m := lt_of_not_ge fun h =>
    nz (ordinary k ((length_iff hm).mpr h))
  have win := sum_of_drop E.Point E.tateShafarevich m (2^(k+1)) (by positivity) drop
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using win

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H3_R1
