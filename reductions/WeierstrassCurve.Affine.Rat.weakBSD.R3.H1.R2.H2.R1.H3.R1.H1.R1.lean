import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R1.H3.R1.H1.R1
-- Every short integral Weierstrass curve y^2 = x^3 + Ax + B (A, B != 0, Delta != 0)
-- is Q-isomorphic to a minimal short Weierstrass model (no prime p with p^4 | A and p^6 | B),
-- and is obtained by iterated quadratic twists by primes from a twist-minimal short curve
-- (no prime q with q^2 | A and q^3 | B).
-- H1: Modularity for twist-minimal short curves admitting a semistable integral model (Wiles).
-- H2: Modularity for twist-minimal short curves with no semistable integral model (BCDT).
-- H3: Modularity of short Weierstrass curves is preserved under quadratic twist by a prime.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1_H1_R1

private lemma short_scale (A B : ℤ) (p : ℕ) (hp : p ≠ 0) :
    (⟨Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp), 0, 0, 0⟩ : WeierstrassCurve.VariableChange ℚ) •
      (⟨0, 0, 0, (p : ℤ) ^ 4 * A, (p : ℤ) ^ 6 * B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) =
        (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) := by
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  ext
  · simp [WeierstrassCurve.variableChange_a₁]
  · simp [WeierstrassCurve.variableChange_a₂]
  · simp [WeierstrassCurve.variableChange_a₃]
  · simp [WeierstrassCurve.variableChange_a₄]
    field_simp
    try ring
  · simp [WeierstrassCurve.variableChange_a₆]
    field_simp
    try ring

private lemma short_Δ_twist (A B q : ℤ) :
    (⟨0, 0, 0, q ^ 2 * A, q ^ 3 * B⟩ : WeierstrassCurve ℤ).Δ =
      q ^ 6 * (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).Δ := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma exists_minimal_short_aux (n : ℕ) :
    ∀ A B : ℤ, A.natAbs = n → A ≠ 0 → B ≠ 0 →
      (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).Δ ≠ 0 →
      ∃ (A' B' : ℤ) (C : WeierstrassCurve.VariableChange ℚ),
        A' ≠ 0 ∧ B' ≠ 0 ∧ (⟨0, 0, 0, A', B'⟩ : WeierstrassCurve ℤ).Δ ≠ 0 ∧
        C • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) =
          (⟨0, 0, 0, A', B'⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) ∧
        ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A' ∧ (p : ℤ) ^ 6 ∣ B') := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B hnat hA hB hΔ
    by_cases hred : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B
    · obtain ⟨p, hp, ⟨A₁, hA₁⟩, ⟨B₁, hB₁⟩⟩ := hred
      have hA₁_ne : A₁ ≠ 0 := right_ne_zero_of_mul (hA₁ ▸ hA)
      have hB₁_ne : B₁ ≠ 0 := right_ne_zero_of_mul (hB₁ ▸ hB)
      have hΔ₁ : (⟨0, 0, 0, A₁, B₁⟩ : WeierstrassCurve ℤ).Δ ≠ 0 := by
        intro h0
        apply hΔ
        rw [hA₁, hB₁]
        have hΔeq : (⟨0, 0, 0, (p : ℤ) ^ 4 * A₁, (p : ℤ) ^ 6 * B₁⟩ : WeierstrassCurve ℤ).Δ =
            (p : ℤ) ^ 12 * (⟨0, 0, 0, A₁, B₁⟩ : WeierstrassCurve ℤ).Δ := by
          simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
            WeierstrassCurve.b₆, WeierstrassCurve.b₈]
          ring
        rw [hΔeq, h0, mul_zero]
      have hlt : A₁.natAbs < n := by
        rw [← hnat, hA₁, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hp4 : 1 < p ^ 4 := lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by decide) p)
        exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hA₁_ne) hp4
      obtain ⟨A', B', C₂, hA', hB', hΔ', hC₂, hmin'⟩ :=
        ih A₁.natAbs hlt A₁ B₁ rfl hA₁_ne hB₁_ne hΔ₁
      refine ⟨A', B', C₂ * ⟨Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero), 0, 0, 0⟩,
        hA', hB', hΔ', ?_, hmin'⟩
      rw [mul_smul, hA₁, hB₁, short_scale A₁ B₁ p hp.ne_zero, hC₂]
    · exact ⟨A, B, 1, hA, hB, hΔ, one_smul _ _, fun p hp hdiv ↦ hred ⟨p, hp, hdiv⟩⟩

private lemma twist_reduce {P : ℤ → ℤ → Prop}
    (hbase : ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).Δ ≠ 0 →
      (∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 2 ∣ A ∧ (q : ℤ) ^ 3 ∣ B)) → P A B)
    (htwist : ∀ (A B : ℤ) (q : ℕ), q.Prime → A ≠ 0 → B ≠ 0 →
      (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).Δ ≠ 0 →
      P A B → P ((q : ℤ) ^ 2 * A) ((q : ℤ) ^ 3 * B))
    (n : ℕ) :
    ∀ A B : ℤ, A.natAbs = n → A ≠ 0 → B ≠ 0 →
      (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).Δ ≠ 0 → P A B := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B hnat hA hB hΔ
    by_cases hred : ∃ q : ℕ, q.Prime ∧ (q : ℤ) ^ 2 ∣ A ∧ (q : ℤ) ^ 3 ∣ B
    · obtain ⟨q, hq, ⟨A₁, hA₁⟩, ⟨B₁, hB₁⟩⟩ := hred
      have hA₁_ne : A₁ ≠ 0 := right_ne_zero_of_mul (hA₁ ▸ hA)
      have hB₁_ne : B₁ ≠ 0 := right_ne_zero_of_mul (hB₁ ▸ hB)
      have hΔ₁ : (⟨0, 0, 0, A₁, B₁⟩ : WeierstrassCurve ℤ).Δ ≠ 0 := by
        intro h0
        apply hΔ
        rw [hA₁, hB₁, short_Δ_twist, h0, mul_zero]
      have hlt : A₁.natAbs < n := by
        rw [← hnat, hA₁, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hq2 : 1 < q ^ 2 := lt_of_lt_of_le hq.one_lt (Nat.le_self_pow (by decide) q)
        exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hA₁_ne) hq2
      rw [hA₁, hB₁]
      exact htwist A₁ B₁ q hq hA₁_ne hB₁_ne hΔ₁ (ih A₁.natAbs hlt A₁ B₁ rfl hA₁_ne hB₁_ne hΔ₁)
    · exact hbase A B hA hB hΔ (fun q hq hdiv ↦ hred ⟨q, hq, hdiv⟩)

def H1 : Prop := ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).Δ ≠ 0 →
    (∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 2 ∣ A ∧ (q : ℤ) ^ 3 ∣ B)) →
    (∃ (V : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ),
      D • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) = V.map (Int.castRingHom ℚ) ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ V.Δ → ¬ (p : ℤ) ∣ V.c₄) →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) = W'.map (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
        if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

def H2 : Prop := ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).Δ ≠ 0 →
    (∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 2 ∣ A ∧ (q : ℤ) ^ 3 ∣ B)) →
    (∀ (V : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ),
      D • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) = V.map (Int.castRingHom ℚ) →
      ¬ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ V.Δ → ¬ (p : ℤ) ∣ V.c₄) →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) = W'.map (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
        if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

def H3 : Prop := ∀ (A B : ℤ) (q : ℕ), q.Prime → A ≠ 0 → B ≠ 0 →
    (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).Δ ≠ 0 →
    (∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) = W'.map (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
        if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)) →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, (q : ℤ) ^ 2 * A, (q : ℤ) ^ 3 * B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) =
          W'.map (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
        if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 A B hA hB hΔ _
  obtain ⟨A₁, B₁, C0, hA₁, hB₁, hΔ₁, hC0, _⟩ :=
    exists_minimal_short_aux A.natAbs A B rfl hA hB hΔ
  have hmod :
      ∃ W' : WeierstrassCurve ℤ,
        (∃ C : WeierstrassCurve.VariableChange ℚ,
          C • (⟨0, 0, 0, A₁, B₁⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) =
            W'.map (Int.castRingHom ℚ)) ∧
        ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
          let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
          (a 1 = 1 ∧ ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
          if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) ∧
          ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
            a p = (((Nat.card (ZMod p) : ℤ) + 1 -
              (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ) := by
    refine twist_reduce
      (P := fun X Y ↦
        ∃ W' : WeierstrassCurve ℤ,
          (∃ C : WeierstrassCurve.VariableChange ℚ,
            C • (⟨0, 0, 0, X, Y⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) =
              W'.map (Int.castRingHom ℚ)) ∧
          ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
            let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
            (a 1 = 1 ∧ ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
            if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) ∧
            ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
              a p = (((Nat.card (ZMod p) : ℤ) + 1 -
                (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ))
      ?_ ?_ A₁.natAbs A₁ B₁ rfl hA₁ hB₁ hΔ₁
    · intro X Y hX hY hΔXY htm
      by_cases hss : ∃ (V : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ),
          D • (⟨0, 0, 0, X, Y⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) =
            V.map (Int.castRingHom ℚ) ∧
          ∀ p : ℕ, p.Prime → (p : ℤ) ∣ V.Δ → ¬ (p : ℤ) ∣ V.c₄
      · exact h1 X Y hX hY hΔXY htm hss
      · exact h2 X Y hX hY hΔXY htm (fun V D hD hV ↦ hss ⟨V, D, hD, hV⟩)
    · intro X Y q hq hX hY hΔXY hXY
      exact h3 X Y q hq hX hY hΔXY hXY
  obtain ⟨W', ⟨C, hC⟩, rest⟩ := hmod
  exact ⟨W', ⟨C * C0, by rw [mul_smul, hC0, hC]⟩, rest⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1_H1_R1
