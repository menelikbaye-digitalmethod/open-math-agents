import OMAStatements.S_mo_461192
import Mathlib

namespace MO461192

open Polynomial

noncomputable abbrev f : Polynomial ℤ := X ^ 2
abbrev K := AdjoinRoot (f.map (Int.castRingHom (ZMod 4)))

lemma fmap : f.map (Int.castRingHom (ZMod 4)) = X ^ 2 := by simp [f]

noncomputable def φ : K →+* DualNumber (ZMod 4) :=
  AdjoinRoot.lift (algebraMap (ZMod 4) (DualNumber (ZMod 4))) DualNumber.eps (by
    rw [fmap]; simp [DualNumber.eps_mul_eps, pow_two])

lemma φ_root : φ (AdjoinRoot.root _) = DualNumber.eps := AdjoinRoot.lift_root _

lemma root_sq : (AdjoinRoot.root (f.map (Int.castRingHom (ZMod 4)))) ^ 2 = 0 := by
  have h := AdjoinRoot.eval₂_root (f.map (Int.castRingHom (ZMod 4)))
  simpa only [Polynomial.eval₂_map, Polynomial.eval₂_pow, Polynomial.eval₂_X] using h

lemma two_sq : (2 : K) ^ 2 = 0 := by
  have : (2 : K) ^ 2 = algebraMap (ZMod 4) K 4 := by
    rw [map_ofNat]; norm_num
  rw [this, show (4 : ZMod 4) = 0 from rfl, map_zero]

lemma φ_two : φ 2 = 2 := map_ofNat _ 2

lemma two_ne_root : (2 : K) ≠ AdjoinRoot.root _ := by
  intro h
  have := congrArg φ h
  rw [φ_two, φ_root] at this
  have := congrArg TrivSqZeroExt.fst this
  simp at this
  exact absurd this (by decide)

theorem disproof : ¬ (type_of% @OMA.S_mo_461192.main) := by
  intro h
  have hc := h 4 f {2, AdjoinRoot.root _} (by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact two_sq
    · exact root_sq) (by
    rw [Finset.prod_pair two_ne_root]
    intro h0
    simp only [id] at h0
    have := congrArg φ h0
    rw [map_mul, φ_two, φ_root, map_zero] at this
    have := congrArg TrivSqZeroExt.snd this
    simp at this
    exact absurd this (by decide))
  rw [Finset.card_pair two_ne_root] at hc
  omega

end MO461192

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461192.main) := MO461192.disproof
