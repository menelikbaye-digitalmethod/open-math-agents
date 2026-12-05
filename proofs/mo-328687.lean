import OMAStatements.S_mo_328687
import Mathlib

open OMA.S_mo_328687

theorem OMA.ncard_pi {ι : Type*} [Fintype ι] {α : ι → Type*} (s : ∀ i, Set (α i)) :
    (Set.univ.pi s).ncard = ∏ i, (s i).ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi s), Nat.card_pi]
  simp [Nat.card_coe_set_eq]

theorem OMA.solution : type_of% @OMA.S_mo_328687.main := by
  refine ⟨1, 1, 1, 0, one_pos, one_pos, one_pos, ?_⟩
  intro m t v h _ hv P hP
  choose hPpoly hPv hPh using hP
  choose V hV using fun i => (hPpoly i).2
  choose a b hab using hPh
  let e : (Fin m → Vec t) ≃ₗ[ℝ] Vec (m*t) :=
    (LinearEquiv.curry ℝ ℝ (Fin m) (Fin t)).symm.trans
      (LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv.symm)
  refine ⟨m*t, m*h, e '' Set.univ.pi P, e.toLinearMap, ?_, ?_, ?_, ?_, ?_, e.injective, ?_⟩
  · rw [one_mul, mul_comm]
  · have : h*1 ≤ h*v := Nat.mul_le_mul_left _ hv
    nlinarith
  · refine ⟨?_, ?_⟩
    · exact (Set.univ_pi_nonempty_iff.2 fun i => (hPpoly i).1).image _
    · have hfin : (e '' Set.univ.pi (fun i => (V i : Set (Vec t)))).Finite :=
        (Set.Finite.pi (fun i => (V i).finite_toSet)).image _
      refine ⟨hfin.toFinset, ?_⟩
      rw [Set.Finite.coe_toFinset]
      have h1 : Set.univ.pi P = Set.univ.pi (fun i => convexHull ℝ (V i : Set (Vec t))) := by
        congr 1; funext i; exact hV i
      rw [h1, ← convexHull_pi]
      exact LinearMap.image_convexHull e.toLinearMap _
  · refine ⟨fun k => (a (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).comp
        ((LinearMap.proj (finProdFinEquiv.symm k).1).comp e.symm.toLinearMap),
      fun k => b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, ?_⟩
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ k
      have := hy (finProdFinEquiv.symm k).1 (Set.mem_univ _)
      rw [hab] at this
      simpa using this (finProdFinEquiv.symm k).2
    · intro H
      refine ⟨e.symm x, ?_, by simp⟩
      intro i _
      rw [hab i]
      intro j
      have := H (finProdFinEquiv (i, j))
      simpa using this
  · have hext : (e '' Set.univ.pi P).extremePoints ℝ
        = e '' Set.univ.pi (fun i => (P i).extremePoints ℝ) := by
      rw [← extremePoints_pi, image_extremePoints]
    rw [hext, Set.ncard_image_of_injective _ e.injective, OMA.ncard_pi]
    have hv' : ∀ i, ((P i).extremePoints ℝ).ncard = v := by
      intro i; rw [Set.ncard_def, hPv i]; rfl
    simp only [hv', Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [one_mul, Real.rpow_natCast]
    push_cast
    exact le_refl _
  · rintro x ⟨y, hy, rfl⟩
    exact ⟨y, rfl, fun i => hy i (Set.mem_univ i)⟩
