import OMAStatements.S_mo_77874
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace OMA.S_mo_77874

open WeierstrassCurve
open scoped Classical WeierstrassCurve

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev K := Padic 2
private abbrev L := AlgebraicClosure K

private def model {R : Type*} [CommRing R] (a : R) : WeierstrassCurve R :=
  ⟨1, 0, 0, 4 * a, a⟩

private abbrev Wminus : WeierstrassCurve (PadicInt 2) := model (-1)
private abbrev Wplus : WeierstrassCurve (PadicInt 2) := model 1
private abbrev Eminus := genericFiber Wminus
private abbrev Eplus := genericFiber Wplus

private theorem model_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : R) : (model a).map f = model (f a) := by
  ext <;> simp [model, map_ofNat]

private theorem model_delta {R : Type*} [CommRing R] (a : R) :
    (model a).Δ = -a - 128 * a ^ 2 - 4096 * a ^ 3 := by
  unfold model WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
    WeierstrassCurve.b₆ WeierstrassCurve.b₈
  dsimp
  ring

private theorem reduction_eq : specialFiber Wminus = specialFiber Wplus := by
  change (model (-1 : PadicInt 2)).map _ = (model (1 : PadicInt 2)).map _
  rw [model_map, model_map, map_neg, map_one]
  exact congrArg model (by decide : (-1 : ZMod 2) = 1)

private theorem plus_reduction_delta : (specialFiber Wplus).Δ ≠ 0 := by
  change ((model (1 : PadicInt 2)).map PadicInt.toZMod).Δ ≠ 0
  rw [model_map, map_one, model_delta]
  decide

private theorem good_of_reduction {W : WeierstrassCurve (PadicInt 2)}
    (h : (specialFiber W).Δ ≠ 0) : IsUnit W.Δ := by
  by_contra hn
  have hm : W.Δ ∈ IsLocalRing.maximalIdeal (PadicInt 2) := hn
  rw [← PadicInt.ker_toZMod] at hm
  apply h
  rw [map_Δ]
  exact hm

private theorem plus_good : IsUnit Wplus.Δ := good_of_reduction plus_reduction_delta

private theorem minus_good : IsUnit Wminus.Δ :=
  good_of_reduction (by rw [reduction_eq]; exact plus_reduction_delta)

private theorem specialIso_refl {k : Type} [Field k] (W : WeierstrassCurve k) (orders : Set ℕ) :
    specialTorsionIso W W orders := by
  refine ⟨fun _ => Equiv.refl _, ?_, ?_⟩ <;> intros <;> rfl

private theorem reduction_ordinary : ordinary 2 (specialFiber Wplus) := by
  let W := ((specialFiber Wplus)⁄(AlgebraicClosure (ZMod 2))).toAffine
  have hW : W = model (1 : AlgebraicClosure (ZMod 2)) := by
    change ((model (1 : PadicInt 2)).map PadicInt.toZMod).map
      (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) = _
    simp only [model_map, map_one]
  have hΔ : W.Δ ≠ 0 := by
    change (((specialFiber Wplus).map (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))).Δ ≠ 0)
    rw [map_Δ]
    simpa only [map_zero] using
      (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective.ne plus_reduction_delta
  have he : W.Equation 0 1 := by rw [hW, Affine.equation_iff]; simp [model]
  have h := (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp he
  refine ⟨Affine.Point.some 0 1 h, Affine.Point.some_ne_zero h, ?_⟩
  rw [two_nsmul, Affine.Point.add_self_of_Y_eq]
  change (1 : AlgebraicClosure (ZMod 2)) = W.negY 0 1
  rw [hW, Affine.negY]
  have h2 : (1 : AlgebraicClosure (ZMod 2)) + 1 = 0 := by
    simpa using congrArg (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))
      (by decide : (1 : ZMod 2) + 1 = 0)
  simpa [model] using eq_neg_of_add_eq_zero_left h2

private theorem geom_minus_eq : (Eminus⁄L).toAffine = model (-1 : L) := by
  change ((model (-1 : PadicInt 2)).map (algebraMap (PadicInt 2) K)).map
    (algebraMap K L) = _
  simp only [model_map, map_neg, map_one]

private theorem geom_plus_eq : (Eplus⁄L).toAffine = model (1 : L) := by
  change ((model (1 : PadicInt 2)).map (algebraMap (PadicInt 2) K)).map
    (algebraMap K L) = _
  simp only [model_map, map_one]

private theorem minus_geom_discr : ((Eminus⁄L).toAffine).Δ ≠ 0 := by
  rw [geom_minus_eq, model_delta]
  norm_num

private theorem plus_geom_discr : ((Eplus⁄L).toAffine).Δ ≠ 0 := by
  rw [geom_plus_eq, model_delta]
  norm_num

private theorem two_torsion_iff {W : WeierstrassCurve.Affine L} {x y : L}
    (h : W.Nonsingular x y) :
    2 • (Affine.Point.some x y h) = 0 ↔ y = W.negY x y := by
  constructor
  · intro ht
    rw [two_nsmul] at ht
    have hp := eq_neg_of_add_eq_zero_left ht
    simpa [Affine.Point.neg_some] using (Affine.Point.some.inj hp).2
  · intro hy
    rw [two_nsmul, Affine.Point.add_self_of_Y_eq hy]

private theorem no_square_root_neg_one (z : K) (hz : z ^ 2 = -1) : False := by
  have hn : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, hz, norm_neg, norm_one]
  have hzunit : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z]
  let zi : PadicInt 2 := ⟨z, hzunit⟩
  have hzi : zi ^ 2 = -1 := by
    apply Subtype.ext
    simpa using hz
  have hmod : (PadicInt.toZModPow 2 zi : ZMod 4) ^ 2 = -1 := by
    simpa using congrArg (PadicInt.toZModPow (p := 2) 2) hzi
  exact (by decide : ∀ t : ZMod 4, t ^ 2 ≠ -1) _ hmod

private theorem nonfixed_plus : ∃ X : geometricTorsion 2 Eplus, ∃ g : AbsoluteGalois 2,
    galoisAction Eplus g X.val ≠ X.val := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) (n := 2) (by decide)
  have he : (Eplus⁄L).toAffine.Equation (2 * i) (-i) := by
    rw [geom_plus_eq, Affine.equation_iff]
    dsimp [model]
    linear_combination (-1 - 8 * i) * hi
  have hx := (Affine.equation_iff_nonsingular_of_Δ_ne_zero plus_geom_discr).mp he
  let X : geometricTorsion 2 Eplus := ⟨Affine.Point.some (2 * i) (-i) hx,
    (two_torsion_iff hx).mpr (by rw [geom_plus_eq, Affine.negY]; dsimp [model]; ring)⟩
  refine ⟨X, ?_⟩
  by_contra hn
  have hall (g : AbsoluteGalois 2) : galoisAction Eplus g X.val = X.val := by
    by_contra hg
    exact hn ⟨g, hg⟩
  have hiFixed (g : AbsoluteGalois 2) : g i = i := by
    have hg := hall g
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _ at hg
    simpa using (Affine.Point.some.inj hg).2
  obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed i).mpr hiFixed
  apply no_square_root_neg_one z
  apply (algebraMap K L).injective
  simpa only [map_pow, map_neg, map_one, hz] using hi

private theorem geom_minus_2torsion (x y : L) (h : (Eminus⁄L).toAffine.Nonsingular x y)
    (ht : 2 • Affine.Point.some x y h = 0) :
    (x = 2 ∨ x = -2 ∨ x = -1 / 4) ∧ y = -x / 2 := by
  have hy := (two_torsion_iff h).mp ht
  rw [geom_minus_eq, Affine.negY] at hy
  dsimp [model] at hy
  have hy' : y = -x / 2 := by linear_combination hy / 2
  have he := h.1
  rw [geom_minus_eq, Affine.equation_iff] at he
  dsimp [model] at he
  have hx : (x - 2) * (x + 2) * (4 * x + 1) = 0 := by
    rw [hy'] at he
    linear_combination -4 * he
  rcases mul_eq_zero.mp hx with hx | hx
  · rcases mul_eq_zero.mp hx with hx | hx
    · exact ⟨Or.inl (sub_eq_zero.mp hx), hy'⟩
    · exact ⟨Or.inr (Or.inl (by linear_combination hx)), hy'⟩
  · exact ⟨Or.inr (Or.inr (by linear_combination hx / 4)), hy'⟩

private theorem some_eq_of_coords {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}
    {x y x' y' : F} {h : W.Nonsingular x y} {h' : W.Nonsingular x' y'}
    (hx : x = x') (hy : y = y') :
    Affine.Point.some x y h = Affine.Point.some x' y' h' := by
  subst x'
  subst y'
  rfl

private theorem fixed_minus (g : AbsoluteGalois 2) (X : geometricTorsion 2 Eminus) :
    galoisAction Eminus g X.val = X.val := by
  obtain ⟨X, hX⟩ := X
  cases X with
  | zero => exact map_zero _
  | some x y h =>
    obtain ⟨hx, hy⟩ := geom_minus_2torsion x y h hX
    change Affine.Point.some (g x) (g y) _ = Affine.Point.some x y _
    have hx' : g x = x := by rcases hx with hx | hx | hx <;> simp [hx, map_ofNat]
    have hy' : g y = y := by simp [hy, hx', map_ofNat]
    exact some_eq_of_coords hx' hy'

private noncomputable def minusPoint (x : L) (hx : (x - 2) * (x + 2) * (4 * x + 1) = 0) :
    geometricTorsion 2 Eminus :=
  let h : (Eminus⁄L).toAffine.Nonsingular x (-x / 2) :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero minus_geom_discr).mp (by
      rw [geom_minus_eq, Affine.equation_iff]
      dsimp [model]
      linear_combination -hx / 4)
  ⟨Affine.Point.some x (-x / 2) h,
    (two_torsion_iff h).mpr (by rw [geom_minus_eq, Affine.negY]; dsimp [model]; ring)⟩

private noncomputable abbrev A : geometricTorsion 2 Eminus := minusPoint 2 (by norm_num)
private noncomputable abbrev B : geometricTorsion 2 Eminus := minusPoint (-2) (by norm_num)
private noncomputable abbrev C : geometricTorsion 2 Eminus := minusPoint (-1 / 4) (by norm_num)

private theorem A_ne_zero : A ≠ 0 := by
  intro h
  exact Affine.Point.some_ne_zero _ (congrArg Subtype.val h)

private theorem B_ne_zero : B ≠ 0 := by
  intro h
  exact Affine.Point.some_ne_zero _ (congrArg Subtype.val h)

private theorem A_ne_B : A ≠ B := by
  intro h
  have hx := (Affine.Point.some.inj (congrArg Subtype.val h)).1
  norm_num at hx

private theorem onlyFour (X : geometricTorsion 2 Eminus) :
    X = 0 ∨ X = A ∨ X = B ∨ X = C := by
  obtain ⟨X, hX⟩ := X
  cases X with
  | zero => exact Or.inl (Subtype.ext rfl)
  | some x y h =>
    obtain ⟨hx, hy⟩ := geom_minus_2torsion x y h hX
    subst y
    rcases hx with rfl | rfl | rfl
    · exact Or.inr (Or.inl (Subtype.ext rfl))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext rfl)))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext rfl)))

private theorem split_minus : splits Eminus := by
  have hAB₀ : A + B ≠ 0 := by
    have hBB : B + B = 0 := Subtype.ext ((two_nsmul B.val).symm.trans B.property)
    intro h
    exact A_ne_B (add_right_cancel (h.trans hBB.symm))
  have hABA : A + B ≠ A := by
    intro h
    exact B_ne_zero (add_left_cancel (h.trans (add_zero A).symm))
  have hABB : A + B ≠ B := by
    intro h
    exact A_ne_zero (add_right_cancel (h.trans (zero_add B).symm))
  have hC : A + B = C :=
    (((onlyFour (A + B)).resolve_left hAB₀).resolve_left hABA).resolve_left hABB
  refine ⟨A, B, ⟨?_, ?_⟩, fun g => ⟨1, by simpa using fixed_minus g A⟩,
    fun g => ⟨1, by simpa using fixed_minus g B⟩⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [A_ne_zero, B_ne_zero, A_ne_B, hAB₀, hABA, hABB,
        Ne.symm A_ne_zero, Ne.symm B_ne_zero, Ne.symm A_ne_B, Ne.symm hAB₀,
        Ne.symm hABA, Ne.symm hABB]
  · intro X
    rcases onlyFour X with rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), by simp⟩
    · exact ⟨(1, 0), by simp⟩
    · exact ⟨(0, 1), by simp⟩
    · exact ⟨(1, 1), by simpa using hC⟩

private theorem split_two_fixed {W : WeierstrassCurve K} (hs : splits W)
    (g : AbsoluteGalois 2) (X : geometricTorsion 2 W) :
    galoisAction W g X.val = X.val := by
  obtain ⟨P, Q, hb, hP, hQ⟩ := hs
  have fixed (Y : geometricTorsion 2 W) (hy : ∃ a : Fin 2,
      galoisAction W g Y.val = a.val • Y.val) : galoisAction W g Y.val = Y.val := by
    obtain ⟨a, ha⟩ := hy
    fin_cases a
    · have hinj := Affine.Point.map_injective (W' := W.toAffine) g.toAlgHom
      have hz : Y.val = 0 := hinj (ha.trans (map_zero _).symm)
      simp [hz]
    · simpa using ha
  obtain ⟨⟨a, b⟩, rfl⟩ := hb.surjective X
  change galoisAction W g (a.val • P.val + b.val • Q.val) = _
  simp only [map_add, map_nsmul, fixed P (hP g), fixed Q (hQ g)]
  rfl

theorem recovery_of_tate_representation_fails : ¬ recoverTate := by
  intro h
  obtain ⟨e, he, _⟩ := h 2 Wminus Wplus minus_good plus_good
    (by rw [reduction_eq]; exact specialIso_refl _ _)
  obtain ⟨X, g, hg⟩ := nonfixed_plus
  let X' : geometricTorsion (2 ^ 1) Eplus := X
  obtain ⟨Y, hY⟩ := (e 1).surjective X'
  have hh := (he 1 g Y Y).mp (fixed_minus g Y)
  rw [hY] at hh
  exact hg hh

theorem recovery_of_ordinary_splitting_fails : ¬ recoverSplitting := by
  intro h
  have hs := (h 2 Wminus Wplus minus_good plus_good (by rw [reduction_eq]; exact reduction_ordinary)
    reduction_ordinary (by rw [reduction_eq]; exact specialIso_refl _ _)).mp split_minus
  obtain ⟨X, g, hg⟩ := nonfixed_plus
  exact hg (split_two_fixed hs g X)

end

end OMA.S_mo_77874

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77874.main) := by
  intro h
  exact h.elim OMA.S_mo_77874.recovery_of_tate_representation_fails
    OMA.S_mo_77874.recovery_of_ordinary_splitting_fails
