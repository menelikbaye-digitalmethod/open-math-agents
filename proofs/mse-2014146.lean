import OMAStatements.S_mse_2014146

namespace EuclideanFactorization

variable {R : Type*} [ed : EuclideanDomain R]

theorem exactRemainder (em : ∀ p : Prop, p ∨ ¬p) {b c : R} (hb : b ≠ 0) :
    (b * c) % b = 0 := by
  have h := EuclideanDomain.mod_eq_sub_mul_div (b * c) b
  rw [← mul_sub] at h
  rcases em (c - b * c / b = 0) with he | he
  · rw [h, he, mul_zero]
  · exact (EuclideanDomain.mul_left_not_lt b he (h ▸ EuclideanDomain.mod_lt (b * c) hb)).elim

theorem euclideanNoZeroDivisors (em : ∀ p : Prop, p ∨ ¬p) : NoZeroDivisors R := by
  constructor
  intro a b hab
  rcases em (a = 0) with ha | ha
  · exact Or.inl ha
  rcases em (b = 0) with hb | hb
  · exact Or.inr hb
  have hz := exactRemainder em (c := 0) ha
  rw [mul_zero] at hz
  have hlt : EuclideanDomain.r (a * b) a := by
    rw [hab, ← hz]
    exact EuclideanDomain.mod_lt _ ha
  exact (EuclideanDomain.mul_left_not_lt a hb hlt).elim

theorem bezout (em : ∀ p : Prop, p ∨ ¬p) (a b : R) :
    ∃ g : R, g ∣ a ∧ g ∣ b ∧ ∃ u v : R, g = a * u + b * v := by
  revert b
  refine (@EuclideanDomain.r_wellFounded R ed).induction
    (C := fun a => ∀ b : R, ∃ g : R, g ∣ a ∧ g ∣ b ∧ ∃ u v : R, g = a * u + b * v) a ?_
  intro a ih b
  rcases em (a = 0) with rfl | ha
  · exact ⟨b, dvd_zero _, dvd_rfl, 0, 1, by rw [zero_mul, mul_one, zero_add]⟩
  obtain ⟨g, hr, ha', u, v, huv⟩ := ih (b % a) (EuclideanDomain.mod_lt b ha) a
  refine ⟨g, ha', ?_, v - b / a * u, u, ?_⟩
  · rw [← EuclideanDomain.div_add_mod b a]
    exact dvd_add (dvd_mul_of_dvd_left ha' _) hr
  · rw [huv, EuclideanDomain.mod_eq_sub_mul_div]
    ring

theorem properDivisorAcc [IsCancelMulZero R] (a : R) :
    a ≠ 0 → ∀ b : R, b ∣ a → Acc (DvdNotUnit (α := R)) b := by
  refine (@EuclideanDomain.r_wellFounded R ed).induction
    (C := fun a => a ≠ 0 → ∀ b : R, b ∣ a → Acc (DvdNotUnit (α := R)) b) a ?_
  intro a ih ha b hb
  constructor
  intro y hy
  obtain ⟨hy0, c, hcu, hbc⟩ := hy
  have hyb : y ∣ b := ⟨c, hbc⟩
  have hya : y ∣ a := dvd_trans hyb hb
  have hym : y ∣ y % a := by
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    exact dvd_sub dvd_rfl (dvd_mul_of_dvd_left hya _)
  have hm : y % a ≠ 0 := by
    intro hm
    have hay : a ∣ y := ⟨y / a, by
      have h := EuclideanDomain.div_add_mod y a
      rwa [hm, add_zero, eq_comm] at h⟩
    obtain ⟨d, hd⟩ := dvd_trans hb hay
    have h := calc
      y * 1 = y := mul_one y
      _ = b * d := hd
      _ = y * (c * d) := by rw [hbc, mul_assoc]
    exact hcu (isUnit_of_dvd_one ⟨d, mul_left_cancel₀ hy0 h⟩)
  exact ih (y % a) (EuclideanDomain.mod_lt y ha) hm y hym

theorem euclideanPrime (em : ∀ p : Prop, p ∨ ¬p) {p : R} (hp : Irreducible p) :
    Prime p := by
  refine ⟨hp.ne_zero, hp.not_isUnit, ?_⟩
  intro a b hab
  obtain ⟨g, ⟨c, hpc⟩, hga, u, v, hg⟩ := bezout em p a
  rcases hp.isUnit_or_isUnit hpc with hgu | hcu
  · right
    have hd : p ∣ g * b := by
      rw [hg, add_mul, mul_assoc p u b, mul_right_comm a v b]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hab _)
    exact hgu.dvd_mul_left.mp hd
  · left
    apply dvd_trans _ hga
    have hd : p ∣ g * c := by rw [← hpc]
    exact hcu.dvd_mul_right.mp hd

end EuclideanFactorization

theorem OMA.solution : type_of% @OMA.S_mse_2014146.main := by
  intro R _ em
  have noZero := EuclideanFactorization.euclideanNoZeroDivisors (R := R) em
  have leftCancel {a b c : R} (ha : a ≠ 0) (habc : a * b = a * c) : b = c := by
    have hz : a * (b - c) = 0 := by rw [mul_sub, habc, sub_self]
    exact sub_eq_zero.mp ((noZero.eq_zero_or_eq_zero_of_mul_eq_zero hz).resolve_left ha)
  have cancel : IsCancelMulZero R := {
    mul_left_cancel_of_ne_zero := by
      intro a ha b c h
      exact leftCancel ha h
    mul_right_cancel_of_ne_zero := by
      intro a ha b c h
      exact leftCancel ha (by simpa only [mul_comm] using h) }
  letI : IsCancelMulZero R := cancel
  refine ⟨{ toIsCancelMulZero := cancel, toNontrivial := inferInstance }, ?_⟩
  refine {
    toIsCancelMulZero := inferInstance
    wf := ?_
    irreducible_iff_prime := ?_ }
  · refine ⟨fun a => ?_⟩
    rcases em (a = 0) with rfl | ha
    · exact Acc.intro 0 fun b hb =>
        EuclideanFactorization.properDivisorAcc b hb.1 b dvd_rfl
    · exact EuclideanFactorization.properDivisorAcc a ha a dvd_rfl
  · intro p
    exact ⟨EuclideanFactorization.euclideanPrime em, Prime.irreducible⟩
