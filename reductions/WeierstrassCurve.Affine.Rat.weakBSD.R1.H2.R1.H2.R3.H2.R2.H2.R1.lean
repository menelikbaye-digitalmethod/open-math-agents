import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2

/-!
Pass to the Gaussian field, where the dyadic prime has generator 1+i.
The kernel bound on restriction is enough: if restriction kills the first
class of a tower, the next class maps to a nonzero class killed by doubling.
Over the Gaussian field, (1+i)² = 2i lets a doubling tower be reindexed
as a (1+i)-tower. Thus only the last input needs all-rank arithmetic;
restriction and the CM action can be constructed independently.
-/
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1

open WeierstrassCurve WeierstrassCurve.Affine

/-- Restriction to the Gaussian field, with kernel annihilated by the extension degree. -/
def H1 : Prop := ∀ z : ℤ, z ≠ 0 → (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ z) →
    (∀ p : ℕ, p.Prime → p % 8 = 3 → z ≠ -(p : ℤ) ∧ z ≠ 4*(p : ℤ)) →
    let F : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (z : ℚ), 0⟩
    let S := (F.baseChange (CyclotomicField 4 ℚ)).toAffine.tateShafarevich
    ∃ r : F.tateShafarevich →+ S, ∀ x, r x = 0 → (2 : ℕ) • x = 0

/-- Complex multiplication by a square root of minus one acts on Gaussian Sha. -/
def H2 : Prop := ∀ z : ℤ, z ≠ 0 → (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ z) →
    (∀ p : ℕ, p.Prime → p % 8 = 3 → z ≠ -(p : ℤ) ∧ z ≠ 4*(p : ℤ)) →
    let F : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (z : ℚ), 0⟩
    let S := (F.baseChange (CyclotomicField 4 ℚ)).toAffine.tateShafarevich
    ∃ i : S ≃+ S, ∀ x : S, i (i x) = -x

/-- No compatible division tower at the ramified Gaussian prime. -/
def H3 : Prop := ∀ z : ℤ, z ≠ 0 → (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ z) →
    (∀ p : ℕ, p.Prime → p % 8 = 3 → z ≠ -(p : ℤ) ∧ z ≠ 4*(p : ℤ)) →
    let F : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (z : ℚ), 0⟩
    let S := (F.baseChange (CyclotomicField 4 ℚ)).toAffine.tateShafarevich
    ∀ i : S ≃+ S, (∀ x : S, i (i x) = -x) →
      ¬ ∃ y : ℕ → S, y 0 ≠ 0 ∧ y 0 + i (y 0) = 0 ∧
        ∀ n, y (n+1) + i (y (n+1)) = y n

lemma restrict_tower {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (r : A →+ B) (hr : ∀ x, r x = 0 → (2 : ℕ) • x = 0)
    (h : ∃ x : ℕ → A, x 0 ≠ 0 ∧ (2 : ℕ) • x 0 = 0 ∧
      ∀ n, (2 : ℕ) • x (n+1) = x n) :
    ∃ y : ℕ → B, y 0 ≠ 0 ∧ (2 : ℕ) • y 0 = 0 ∧
      ∀ n, (2 : ℕ) • y (n+1) = y n := by
  obtain ⟨x, hx, h2, ht⟩ := h
  by_cases h0 : r (x 0) = 0
  · have h1 : r (x 1) ≠ 0 := fun hh ↦ hx ((ht 0).symm.trans (hr _ hh))
    refine ⟨fun n ↦ r (x (n+1)), h1, ?_, fun n ↦ ?_⟩
    · change (2 : ℕ) • r (x (0+1)) = 0
      rw [← map_nsmul, ht 0, h0]
    · rw [← map_nsmul, ht (n+1)]
  · refine ⟨fun n ↦ r (x n), h0, ?_, fun n ↦ ?_⟩
    · rw [← map_nsmul, h2, map_zero]
    · rw [← map_nsmul, ht n]

open AddMonoid.End

lemma no_tower_of_no_end_tower {A : Type*} [AddCommGroup A]
    (e : AddMonoid.End A) (u : A ≃+ A)
    (hsq : ∀ x : A, e (e x) = (2 : ℕ) • u x)
    (he : ¬ ∃ y : ℕ → A, y 0 ≠ 0 ∧ e (y 0) = 0 ∧ ∀ n, e (y (n+1)) = y n) :
    ¬ ∃ x : ℕ → A, x 0 ≠ 0 ∧ (2 : ℕ) • x 0 = 0 ∧ ∀ n, (2 : ℕ) • x (n+1) = x n := by
  rintro ⟨x, hx, h2, ht⟩
  let v : AddMonoid.End A := u.symm.toAddMonoidHom
  let y (n : ℕ) : A := (e^n) ((v^n) (x n))
  have hy0 : y 0 = x 0 := by simp [y]
  have hy (n : ℕ) : e (y (n+1)) = y n := by
    have heq : e * e^(n+1) = e^n * (e*e) := by
      rw [← pow_succ', show (n+1)+1 = n+2 by omega, pow_add, pow_two]
    change (e * e^(n+1)) ((v^(n+1)) (x (n+1))) = _
    rw [heq, pow_succ' v]
    change (e^n) (e (e (v ((v^n) (x (n+1)))))) = _
    rw [hsq]
    change (e^n) ((2 : ℕ) • u (u.symm ((v^n) (x (n+1))))) = y n
    rw [AddEquiv.apply_symm_apply, ← map_nsmul, ht]
  have hz : e (e (y 0)) = 0 := by
    rw [hsq, hy0, ← map_nsmul, h2, map_zero]
  by_cases h0 : e (y 0) = 0
  · exact he ⟨y, by rw [hy0]; exact hx, h0, hy⟩
  · let z : ℕ → A := fun n ↦ Nat.casesOn n (e (y 0)) y
    refine he ⟨z, h0, hz, fun n ↦ ?_⟩
    cases n with
    | zero => rfl
    | succ n => exact hy n

lemma no_tower_of_no_gaussian_tower {A : Type*} [AddCommGroup A]
    (i : A ≃+ A) (hi : ∀ x : A, i (i x) = -x)
    (h : ¬ ∃ y : ℕ → A, y 0 ≠ 0 ∧ y 0 + i (y 0) = 0 ∧
      ∀ n, y (n+1) + i (y (n+1)) = y n) :
    ¬ ∃ x : ℕ → A, x 0 ≠ 0 ∧ (2 : ℕ) • x 0 = 0 ∧ ∀ n, (2 : ℕ) • x (n+1) = x n := by
  let e : AddMonoid.End A := AddMonoidHom.id A + i.toAddMonoidHom
  apply no_tower_of_no_end_tower e i ?_ h
  intro x
  change (x + i x) + i (x + i x) = (2 : ℕ) • i x
  rw [map_add, hi, two_nsmul]
  abel

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2.H2 := by
  intro hres hi hram z hz hfree hexc F h
  obtain ⟨r, hr⟩ := hres z hz hfree hexc
  obtain ⟨i, hi2⟩ := hi z hz hfree hexc
  exact no_tower_of_no_gaussian_tower i hi2 (hram z hz hfree hexc i hi2)
    (restrict_tower r hr h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1
