import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3
import Mathlib

/-!
Test the ambient Weil–Châtelet group before imposing all local conditions.
The first hypothesis bounds the terms of compatible dyadic towers in this
ambient group. The second detects a tower that fails local triviality in
Mordell–Weil rank zero. A nonzero tower in Sha would generate a cyclic group
of the full allowed size at every level, so no ambient tower could escape Sha.

The rank split follows the ambient divisible-group calculation in
Ciperiani and Stix, arXiv:1106.4255, Proposition 16 and Proposition 21.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R3

open ContinuousCohomology

private theorem tower_exact_order {A : Type*} [AddCommGroup A]
    (x : ℕ → A) (hne : x 0 ≠ 0) (h0 : (2 : ℕ) • x 0 = 0)
    (hstep : ∀ j, (2 : ℕ) • x (j + 1) = x j) (n : ℕ) :
    addOrderOf (x n) = 2 ^ (n + 1) := by
  have hpow (j : ℕ) : (2 ^ j : ℕ) • x j = x 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_smul, hstep j, ih]
  have htop : addOrderOf (x n) ∣ 2 ^ (n + 1) := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [pow_succ', mul_smul, hpow, h0]
  obtain ⟨k, hk, horder⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp htop
  by_contra h
  have hkn : k ≤ n := by
    have hneq : k ≠ n + 1 := fun he ↦ h (horder.trans (congrArg (fun j ↦ 2 ^ j) he))
    omega
  have hzero := addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (show addOrderOf (x n) ∣ 2 ^ n by rw [horder]; exact pow_dvd_pow 2 hkn)
  exact hne ((hpow n).symm.trans hzero)

private theorem tower_cover_is_cyclic {A : Type*} [AddCommGroup A]
    (x : ℕ → A) (hne : x 0 ≠ 0) (h0 : (2 : ℕ) • x 0 = 0)
    (hstep : ∀ j, (2 : ℕ) • x (j + 1) = x j) (n : ℕ) (S : Finset A)
    (hcard : S.card ≤ 2 ^ (n + 1))
    (hcover : ∀ y : ℕ → A, (2 : ℕ) • y 0 = 0 →
      (∀ j, (2 : ℕ) • y (j + 1) = y j) → y n ∈ S) :
    ∀ z ∈ S, z ∈ AddSubgroup.zmultiples (x n) := by
  classical
  let C := AddSubgroup.zmultiples (x n)
  have hCS : (C : Set A) ⊆ S := by
    intro z hz
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    exact hcover (fun j ↦ k • x j)
      (by rw [smul_comm, h0, smul_zero])
      (fun j ↦ by rw [smul_comm, hstep j])
  let T := S.filter fun z ↦ z ∈ C
  have hTC : (T : Set A) = C := by
    ext z
    change z ∈ T ↔ z ∈ C
    exact ⟨fun hz ↦ (Finset.mem_filter.mp hz).2,
      fun hz ↦ Finset.mem_filter.mpr ⟨hCS hz, hz⟩⟩
  have hcardT : T.card = 2 ^ (n + 1) := calc
    _ = Nat.card (T : Set A) := by simp
    _ = Nat.card C := congrArg (fun s : Set A ↦ Nat.card s) hTC
    _ = 2 ^ (n + 1) := (Nat.card_zmultiples (x n)).trans (tower_exact_order x hne h0 hstep n)
  have heq : T = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (hcard.trans_eq hcardT.symm)
  exact fun z hz ↦ (Finset.mem_filter.mp (heq.symm ▸ hz : z ∈ T)).2

/-- Bound the level sizes of the divisible dyadic part of ambient cohomology. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∀ (p : ℕ), p.Prime → p % 8 = 3 → ∀ v : WeierstrassCurve.VariableChange ℚ,
      E ≠ v • (⟨0, 0, 0, -(p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) ∧
      E ≠ v • (⟨0, 0, 0, 4 * (p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ)) →
    let A := continuousCohomology 1 E.galoisRepresentation
    ∀ n : ℕ, ∃ S : Finset A,
      S.card ≤ (if Module.finrank ℤ E.Point = 0 then 2 ^ (n + 1) else 1) ∧
      ∀ x : ℕ → A, (2 : ℕ) • x 0 = 0 →
        (∀ j, (2 : ℕ) • x (j + 1) = x j) → x n ∈ S

/-- In rank zero, detect an ambient dyadic tower by a nontrivial localization. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.finrank ℤ E.Point = 0 →
    ∃ x : ℕ → continuousCohomology 1 E.galoisRepresentation,
      (2 : ℕ) • x 0 = 0 ∧ (∀ j, (2 : ℕ) • x (j + 1) = x j) ∧
      ∃ n, x n ∉ E.tateShafarevich

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3.H2 := by
  intro bound detected E hE outside
  rintro ⟨x, hne, h0, hstep⟩
  classical
  let i := E.tateShafarevich.subtype
  let X := fun n ↦ i (x n)
  have hXne : X 0 ≠ 0 := fun h ↦ hne (Subtype.ext h)
  have hX0 : (2 : ℕ) • X 0 = 0 := by
    simpa only [map_nsmul, map_zero] using congrArg i h0
  have hXstep (n : ℕ) : (2 : ℕ) • X (n + 1) = X n := by
    simpa only [map_nsmul] using congrArg i (hstep n)
  have hRank : Module.finrank ℤ E.Point = 0 := by
    by_contra hRank
    obtain ⟨S, hS, hcover⟩ := bound E outside 0
    simp only [if_neg hRank] at hS
    have hxS := hcover X hX0 hXstep
    have hzero : 0 ∈ S := hcover (fun _ ↦ 0) (by simp) (by simp)
    have hpair : ({0, X 0} : Finset _) ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hzero
      · rwa [Finset.mem_singleton.mp hz]
    have htwo := Finset.card_le_card hpair
    simp [Ne.symm hXne] at htwo
    omega
  obtain ⟨y, hy0, hyStep, n, hyNotSha⟩ := detected E hRank
  obtain ⟨S, hS, hcover⟩ := bound E outside n
  simp only [if_pos hRank] at hS
  have hy := tower_cover_is_cyclic X hXne hX0 hXstep n S hS hcover
    (y n) (hcover y hy0 hyStep)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  exact hyNotSha (hk ▸ E.tateShafarevich.zsmul_mem (x n).property k)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R3
