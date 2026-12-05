import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3

/-!
# Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H3.R1

Credit: @gawydion

For any additive commutative group `A` (here `E.tateShafarevich`), a uniform 2-power
exponent on the 2-primary subgroup follows from two independent, necessary properties:
* `H1`: `A[2]` is finite (already known for `E/ℚ` via the 2-Selmer group).
* `H2`: no nonzero element of `A[2]` is infinitely 2-divisible in `A` (absence of a
  Prüfer 2-subgroup `ℚ₂/ℤ₂`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H3_R1

private lemma bounded_two_primary_of_finite_two_torsion
    {A : Type*} [AddCommGroup A]
    (hfin : Finite {x : A // (2 : ℕ) • x = 0})
    (hndiv : ¬ ∃ x : A, x ≠ 0 ∧ (2 : ℕ) • x = 0 ∧ ∀ k : ℕ, ∃ y : A, (2 ^ k : ℕ) • y = x) :
    ∃ b : ℕ, ∀ x : A, (∃ k : ℕ, (2 ^ k : ℕ) • x = 0) → (2 ^ b : ℕ) • x = 0 := by
  classical
  have : Fintype {x : A // (2 : ℕ) • x = 0} := Fintype.ofFinite _
  have hbound : ∀ x : {x : A // (2 : ℕ) • x = 0},
      ∃ k : ℕ, x.1 = 0 ∨ ∀ y : A, (2 ^ k : ℕ) • y ≠ x.1 := by
    intro x
    by_cases hx : x.1 = 0
    · exact ⟨0, Or.inl hx⟩
    · have hnot : ¬ ∀ k : ℕ, ∃ y : A, (2 ^ k : ℕ) • y = x.1 := fun hall =>
        hndiv ⟨x.1, hx, x.2, hall⟩
      push Not at hnot
      obtain ⟨k, hk⟩ := hnot
      exact ⟨k, Or.inr hk⟩
  choose f hf using hbound
  let B : ℕ := Finset.univ.sup f
  refine ⟨B, ?_⟩
  intro y hy
  by_contra hBy
  let m : ℕ := Nat.find hy
  have hm_spec : (2 ^ m : ℕ) • y = 0 := Nat.find_spec hy
  have hBm : B < m := by
    by_contra hle
    push Not at hle
    have hpow : 2 ^ B = 2 ^ m * 2 ^ (B - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    have : (2 ^ B : ℕ) • y = 0 := by
      rw [hpow, mul_nsmul, hm_spec, smul_zero]
    exact hBy this
  have hm1_lt : m - 1 < m := by omega
  have hx_ne : (2 ^ (m - 1) : ℕ) • y ≠ 0 := Nat.find_min hy hm1_lt
  have hx_two : (2 : ℕ) • ((2 ^ (m - 1) : ℕ) • y) = 0 := by
    rw [← mul_nsmul, show 2 ^ (m - 1) * 2 = 2 ^ m by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    exact hm_spec
  let x : {x : A // (2 : ℕ) • x = 0} := ⟨(2 ^ (m - 1) : ℕ) • y, hx_two⟩
  have hfx_le : f x ≤ B := Finset.le_sup (Finset.mem_univ x)
  have hpow2 : 2 ^ (m - 1) = 2 ^ (m - 1 - f x) * 2 ^ (f x) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hdiv : (2 ^ (f x) : ℕ) • ((2 ^ (m - 1 - f x) : ℕ) • y) = x.1 := by
    rw [← mul_nsmul, ← hpow2]
  rcases hf x with h0 | hne
  · exact hx_ne h0
  · exact hne ((2 ^ (m - 1 - f x) : ℕ) • y) hdiv

/-- Finiteness of the 2-torsion subgroup of `Ш(E/ℚ)` (known via 2-descent). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- Absence of nonzero infinitely 2-divisible 2-torsion elements in `Ш(E/ℚ)`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ¬ ∃ x : E.tateShafarevich, x ≠ 0 ∧ (2 : ℕ) • x = 0 ∧
      ∀ k : ℕ, ∃ y : E.tateShafarevich, (2 ^ k : ℕ) • y = x

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3.H3 := by
  intro h1 h2 E _
  exact bounded_two_primary_of_finite_two_torsion (h1 E) (h2 E)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H3_R1
