import OMAStatements.S_mo_87810
import Mathlib

open TensorProduct
open scoped TensorProduct
open OMA.S_mo_87810

private theorem failure (R : Type) [CommRing R] [IsDomain R]
    (t : R) (ht : t ≠ 0) (hu : ¬ IsUnit t) :
    ¬ Nonempty ((Localization.Away t ⊗[R] zeroExtension R t R) ≃ₗ[R]
      zeroExtension R t (Localization.Away t)) := by
  rintro ⟨e⟩
  have hz : ∀ b : zeroExtension R t R, b = 0 := by
    intro b
    apply Subtype.ext
    have hproper : Ideal.span ({t} : Set R) ≠ ⊤ :=
      fun h => hu (Ideal.span_singleton_eq_top.mp h)
    obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hproper
    have hb := b.property p hp.isPrime (hle (Ideal.subset_span (Set.mem_singleton t)))
    obtain ⟨s, hs, hsb⟩ := hb
    exact (mul_eq_zero.mp hsb).resolve_left (fun hs0 => hs (hs0 ▸ p.zero_mem))
  have hT : ∀ x : Localization.Away t ⊗[R] zeroExtension R t R, x = 0 := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [hz b, tmul_zero]
    | add x y hx hy => simp [hx, hy]
  have hunit : IsUnit (algebraMap R (Localization.Away t) t) :=
    IsLocalization.Away.algebraMap_isUnit t
  let one : zeroExtension R t (Localization.Away t) :=
    ⟨1, fun p hp ht' => (hp.ne_top (Ideal.eq_top_of_isUnit_mem p ht' hunit)).elim⟩
  have ho : one = 0 := by simpa using hT (e.symm one) |> congrArg e
  have h10 : (1 : Localization.Away t) = 0 := congrArg Subtype.val ho
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers t)
    (Localization.Away t) 1).mp (by simpa using h10)
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp m.property
  apply pow_ne_zero n ht
  rw [hn]
  simpa using hm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_87810.main) := by
  intro h
  have ht : (2 : ℤ) ≠ 0 := by norm_num
  have hu : ¬ IsUnit (2 : ℤ) := by norm_num [Int.isUnit_iff]
  exact failure ℤ 2 ht hu (h ℤ 2 ht hu)
