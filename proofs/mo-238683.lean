-- Credit: @zhibuzhibu
import OMAStatements.S_mo_238683
import Mathlib.Tactic

namespace OMA.Work

open OMA.S_mo_238683 Polynomial

noncomputable def F : BinarySextic := fun i =>
  match i.val with
  | 3 => -2
  | 4 => 5
  | 5 => -4
  | 6 => 1
  | _ => 0

noncomputable def G : BinarySextic := fun i =>
  match i.val with
  | 3 => -2
  | 4 => 11
  | 5 => -20
  | 6 => 12
  | _ => 0

noncomputable def r : Fin 6 → ℂ := fun i =>
  match i.val with
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | _ => 0

noncomputable def s : Fin 6 → ℂ := fun i =>
  match i.val with
  | 3 => 1 / 2
  | 4 => 1 / 2
  | 5 => 2 / 3
  | _ => 0

lemma F_hasRoots : HasRoots F r := by
  constructor
  · norm_num [F]
  · intro x y
    norm_num [binaryEval, F, r, Fin.sum_univ_succ, Fin.prod_univ_succ] <;> ring

lemma G_hasRoots : HasRoots G s := by
  constructor
  · norm_num [G]
  · intro x y
    norm_num [binaryEval, G, s, Fin.sum_univ_succ, Fin.prod_univ_succ] <;> ring

lemma substitution (x y : ℂ) :
    binaryEval G x y = binaryEval F x (-x + y) := by
  norm_num [binaryEval, F, G, Fin.sum_univ_succ] <;> ring

lemma affine_roots (T : Multiset ℂ) (u v : ℂ) :
    ((T.map (fun z => (X : Polynomial ℂ) - C (u * z + v))).prod).roots =
      T.map (fun z => u * z + v) := by
  simpa only [Multiset.map_map, Function.comp_def] using
    (Polynomial.roots_multiset_prod_X_sub_C (T.map (fun z => u * z + v)))

lemma mem_affine_s (z u v : ℂ) :
    z ∈ (resolvent15Roots s).map (fun a => u * a + v) ↔
      z = v ∨ z = u * (1 / 4) + v ∨ z = u * (1 / 3) + v := by
  norm_num [resolvent15Roots, s] <;> tauto

lemma no_affine_triple (u t w v : ℂ) (hu : u ≠ 0) (hw : w ≠ 0)
    (h0 : t = v ∨ t = w * (1 / 4) + v ∨ t = w * (1 / 3) + v)
    (h1 : u + t = v ∨ u + t = w * (1 / 4) + v ∨ u + t = w * (1 / 3) + v)
    (h2 : u * 2 + t = v ∨ u * 2 + t = w * (1 / 4) + v ∨
      u * 2 + t = w * (1 / 3) + v) : False := by
  rcases h0 with h0 | h0 | h0 <;>
    rcases h1 with h1 | h1 | h1 <;>
      rcases h2 with h2 | h2 | h2
  all_goals first
    | exact hu (by linear_combination h1 - h0)
    | exact hu (by linear_combination (1 / 2 : ℂ) * h2 - (1 / 2 : ℂ) * h0)
    | exact hu (by linear_combination h2 - h1)
    | exact hw (by linear_combination 6 * h0 - 12 * h1 + 6 * h2)
    | exact hw (by
        linear_combination (12 / 5 : ℂ) * h0 - (24 / 5 : ℂ) * h1 +
          (12 / 5 : ℂ) * h2)
    | exact hw (by
        linear_combination (-12 / 7 : ℂ) * h0 + (24 / 7 : ℂ) * h1 -
          (12 / 7 : ℂ) * h2)

lemma no_translate15 : ¬ HasInvariantTranslate 15 resolvent15Roots := by
  rintro ⟨I, hI, scale, shift, h⟩
  obtain ⟨hu, hF⟩ := h F r F_hasRoots
  obtain ⟨hw, hG⟩ := h G s G_hasRoots
  have he (i : Fin 15) : MvPolynomial.eval F (I i) = MvPolynomial.eval G (I i) := by
    apply hI i 1 0 (-1) 1 (by norm_num) F G
    intro x y
    simpa using substitution x y
  have hp : monicFromCoeffs I F = monicFromCoeffs I G := by
    unfold monicFromCoeffs
    simp_rw [he]
  rw [hF, hG] at hp
  have hm := congrArg Polynomial.roots hp
  rw [affine_roots, affine_roots] at hm
  have hmem (z : ℂ) (hz : z ∈ resolvent15Roots r) :
      scale F * z + shift F ∈
        (resolvent15Roots s).map (fun a => scale G * a + shift G) := by
    rw [← hm]
    exact Multiset.mem_map_of_mem _ hz
  have e0 := (mem_affine_s _ _ _).mp
    (hmem 0 (by norm_num [resolvent15Roots, r]))
  have e1 := (mem_affine_s _ _ _).mp
    (hmem 1 (by norm_num [resolvent15Roots, r]))
  have e2 := (mem_affine_s _ _ _).mp
    (hmem 2 (by norm_num [resolvent15Roots, r]))
  apply no_affine_triple (scale F) (shift F) (scale G) (shift G) hu hw
  · simpa only [mul_zero, zero_add] using e0
  · simpa only [mul_one] using e1
  · exact e2

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238683.main) := by
  intro h
  exact OMA.Work.no_translate15 h.2
