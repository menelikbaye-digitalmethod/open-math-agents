import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2

/-!
For the short integral models in this branch, doubling on rational points is
injective. The first point-quotient cardinality is therefore the exact
multiplier at every dyadic level. Finiteness of the first Sha layer supplies
its eventual multiplier by the ancestor's torsion-growth theorem.

This separates first-layer finiteness from the arithmetic comparison of the
two integer multipliers with the analytic order. The main theorem yields the
logarithmic slope along the full sequence.
-/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R2.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R2.H3
-- Credit: @Max-Henning-Junghans

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H3_R1

open Filter
open scoped Topology

private theorem product_slope (f s : ℕ → ℕ) {e N : ℕ}
    (hf0 : f 0 = 1) (hfirst : 0 < f 1)
    (hf : ∀ n : ℕ, f (n + 1) = f 1 * f n)
    (hs : ∀ n ≥ N, s n ≠ 0 ∧ s (n + 1) = 2^e * s n) :
    Tendsto (fun n : ℕ ↦ Real.log (f n * s n : ℕ) / n) atTop
      (𝓝 (Real.log (f 1 * 2^e : ℕ))) := by
  have hpos (n : ℕ) : 0 < f n := by
    induction n with
    | zero => simp [hf0]
    | succ n ih => rw [hf n]; exact Nat.mul_pos hfirst ih
  let q : ℝ := (f 1 * 2^e : ℕ)
  let X : ℕ → ℕ := fun n ↦ f n * s n
  have hq : 0 < q := by
    dsimp [q]
    exact_mod_cast Nat.mul_pos hfirst (pow_pos (by decide : 0 < (2 : ℕ)) e)
  have hgeom : ∃ M, ∀ n ≥ M, 0 < (X n : ℝ) ∧ (X (n + 1) : ℝ) = q * X n := by
    refine ⟨N, fun n hn ↦ ⟨?_, ?_⟩⟩
    · exact_mod_cast Nat.mul_pos (hpos n) (Nat.pos_of_ne_zero (hs n hn).1)
    · dsimp [X, q]
      rw [hf n, (hs n hn).2]
      push_cast
      ring
  obtain ⟨c, hc, hnorm⟩ := OMA.BSDAsymptotic.normalized_limit_of_eventual_recurrence hq hgeom
  exact OMA.BSDAsymptotic.real_log_slope_of_normalized X hq hc hnorm

private theorem curve_slope (A B : ℤ) (hroot : ∀ r : ℤ, r^3+A*r+B ≠ 0) :
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    let f := fun n : ℕ ↦ Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) (2^n)).range)
    let s := fun n : ℕ ↦ Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0}
    Finite (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) →
    ∀ e N : ℕ, (∀ n ≥ N, s n ≠ 0 ∧ s (n+1) = 2^e * s n) →
      Tendsto (fun n : ℕ ↦ Real.log (f n * s n : ℕ) / n) atTop
        (𝓝 (Real.log (f 1 * 2^e : ℕ))) := by
  intro W f s hpoint e N hs
  let : Finite (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) := hpoint
  have hf0 : f 0 = 1 := by
    dsimp [f]
    rw [OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2.range_one, ← AddSubgroup.index_eq_card, AddSubgroup.index_top]
  have hf1 : 0 < f 1 := by simp [f, Nat.card_pos]
  have hstep (n : ℕ) : f (n + 1) = f 1 * f n := by
    simpa only [f, W, pow_one] using OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2.exact_point_step
      (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2.short_double_injective A B hroot) n
  exact product_slope f s hf0 hf1 hstep hs

-- The finite quotient and torsion maps follow @theopavlove (note #514312)
-- and their use in the merged R1.H3.R4.H2.R1 reduction by @perturbedmuffin.
private theorem finite_first_layers {G S : Type*} [AddCommGroup G] [AddCommGroup S] (n : ℕ)
    (hn : Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) (2^(n+1))).range) *
      Nat.card {x : S // (2^(n+1) : ℕ) • x = 0} ≠ 0) :
    Finite (G ⧸ (nsmulAddMonoidHom (α := G) 2).range) ∧
      Finite {x : S // (2 : ℕ) • x = 0} := by
  let R := (nsmulAddMonoidHom (α := G) (2^(n+1))).range
  let T := (nsmulAddMonoidHom (α := G) 2).range
  change Nat.card (G ⧸ R) * Nat.card {x : S // (2^(n+1) : ℕ) • x = 0} ≠ 0 at hn
  obtain ⟨hG, hS⟩ := mul_ne_zero_iff.mp hn
  constructor
  · have := Nat.finite_of_card_ne_zero hG
    have hRT : R ≤ T.comap (AddMonoidHom.id G) := by
      rintro _ ⟨x, rfl⟩
      refine ⟨(2^n : ℕ) • x, ?_⟩
      change (2 : ℕ) • ((2^n : ℕ) • x) = (2^(n+1) : ℕ) • x
      rw [pow_succ', mul_smul]
    apply Finite.of_surjective (QuotientAddGroup.map R T (AddMonoidHom.id G) hRT)
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective T y
    exact ⟨QuotientAddGroup.mk' R x, rfl⟩
  · have := Nat.finite_of_card_ne_zero hS
    refine Finite.of_injective (fun x : {s : S // (2 : ℕ) • s = 0} ↦
      (⟨x.val, ?_⟩ : {s : S // (2 ^ (n + 1) : ℕ) • s = 0})) ?_
    · rw [pow_succ, mul_smul, x.property, smul_zero]
    · intro x y hxy
      exact Subtype.ext (congrArg (Subtype.val : {s : S // (2^(n+1) : ℕ) • s = 0} → S) hxy)

/-- Finiteness of the first rational point quotient and first Tate–Shafarevich layer. -/
def H1 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ)^4 ∣ A ∧ (m : ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d → 2 ≤ d →
      Finite (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) ∧
        Finite {x : W.tateShafarevich // (2 : ℕ) • x = 0}

/-- At high analytic order, the product of the point-quotient and eventual Sha multipliers. -/
def H2 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ)^4 ∣ A ∧ (m : ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    let s := fun n : ℕ ↦ Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0}
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d → 2 ≤ d →
      ∀ e N : ℕ, (∀ n ≥ N, s n ≠ 0 ∧ s (n + 1) = 2^e * s n) →
        Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) * 2^e = 2^d

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2.H3 := by
  intro hfinite hcompare A B hdisc hprimitive hroot W X L d hL hord hd
  obtain ⟨hpoint, hsha⟩ := hfinite A B hdisc hprimitive hroot L d hL hord hd
  obtain ⟨e, N, hs⟩ := OMA.BSDLayerArithmetic.torsion_two_pow_growth hsha
  have hbase := hcompare A B hdisc hprimitive hroot L d hL hord hd e N hs
  have hlim := curve_slope A B hroot hpoint e N hs
  simp only [pow_one] at hlim
  rw [hbase, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlim
  exact ⟨id, tendsto_id, hlim⟩

private theorem finite_of_slope (hslope : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2.H3) : H1 := by
  intro A B hdisc hprimitive hroot W L d hL hord hd
  obtain ⟨u, hu, hlim⟩ := hslope A B hdisc hprimitive hroot L d hL hord hd
  have hpos : 0 < (d : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by norm_num))
  obtain ⟨m, hm, hpositive⟩ :=
    ((hu.eventually (eventually_ge_atTop 1)).and (hlim.eventually (lt_mem_nhds hpos))).exists
  obtain ⟨n, hn⟩ : ∃ n, u m = n + 1 := ⟨u m - 1, by omega⟩
  apply finite_first_layers n
  intro hzero
  rw [hn] at hpositive
  change 0 < Real.log ((Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) (2^(n+1))).range) *
    Nat.card {x : W.tateShafarevich // (2^(n+1) : ℕ) • x = 0} : ℕ) : ℝ) /
      ((n+1 : ℕ) : ℝ) at hpositive
  rw [hzero, Nat.cast_zero, Real.log_zero, zero_div] at hpositive
  exact (lt_irrefl 0) hpositive

theorem iff_finite_and_multiplier : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2.H3 ↔ H1 ∧ H2 := by
  refine ⟨fun hslope ↦ ⟨finite_of_slope hslope, ?_⟩, fun h ↦ main h.1 h.2⟩
  · intro A B hdisc hprimitive hroot W s L d hL hord hd e N he
    have hfinite : H1 := finite_of_slope hslope
    obtain ⟨hpoint, _⟩ := hfinite A B hdisc hprimitive hroot L d hL hord hd
    obtain ⟨u, hu, hlim⟩ := hslope A B hdisc hprimitive hroot L d hL hord hd
    have hgeom := curve_slope A B hroot hpoint e N he
    simp only [pow_one] at hgeom
    have hlogs := tendsto_nhds_unique (hgeom.comp hu) hlim
    let : Finite (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) := hpoint
    have hqpos : 0 < (Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) : ℝ) :=
      Nat.cast_pos.mpr Nat.card_pos
    have hq : ((Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) * 2^e : ℕ) : ℝ)
        = (2 : ℝ)^d := by
      apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by push_cast; positivity))
        (Set.mem_Ioi.mpr (by positivity))
      rw [Real.log_pow]
      exact hlogs
    exact_mod_cast hq

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H3_R1
