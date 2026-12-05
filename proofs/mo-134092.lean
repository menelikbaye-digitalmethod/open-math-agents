import OMAStatements.S_mo_134092
import Mathlib

open OMA.S_mo_134092

section Helpers

private def sgn (b : Bool) : ℝ := if b then -1 else 1

private lemma sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by
  cases b <;> norm_num [sgn]

private lemma bit_sub_bit (b x : Bool) : bit x - bit b = sgn b * bit (OMA.S_mo_134092.flip b x) := by
  cases b <;> cases x <;> norm_num [bit, OMA.S_mo_134092.flip, sgn]

private lemma bit_injective : Function.Injective bit := by
  intro x y h
  cases x <;> cases y <;> simp_all [bit]

private lemma coord_eq_iff {D r : ℕ} (b : Fin D → Bool) (a : Fin r → Fin D → Bool)
    (y : Fin D → Bool) (c : Fin r → ℝ) (i : Fin D) :
    bit (y i) = bit (b i) + ∑ j, c j * (bit (a j i) - bit (b i)) ↔
      bit (flip (b i) (y i)) = ∑ j, c j * bit (profile b a i j) := by
  have h1 : bit (y i) = bit (b i) + ∑ j, c j * (bit (a j i) - bit (b i)) ↔
      bit (y i) - bit (b i) = ∑ j, c j * (bit (a j i) - bit (b i)) :=
    ⟨fun h => by linarith, fun h => by linarith⟩
  rw [h1, bit_sub_bit]
  have hsum : ∑ j, c j * (bit (a j i) - bit (b i)) =
      sgn (b i) * ∑ j, c j * bit (profile b a i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bit_sub_bit, profile]
    ring
  rw [hsum]
  exact mul_right_inj' (sgn_ne_zero (b i))

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_134092.main := by
  classical
  intro D r b a y
  constructor
  · rintro ⟨c, hc⟩
    have hc' : ∀ i, bit (flip (b i) (y i)) = ∑ j, c j * bit (profile b a i j) :=
      fun i => (coord_eq_iff b a y c i).mp (hc i)
    let t : (Fin r → Bool) → Bool := fun p =>
      if h : ∃ i, profile b a i = p then flip (b h.choose) (y h.choose) else false
    have ht : ∀ i, t (profile b a i) = flip (b i) (y i) := by
      intro i
      have hex : ∃ i', profile b a i' = profile b a i := ⟨i, rfl⟩
      dsimp only [t]
      rw [dif_pos hex]
      apply bit_injective
      rw [hc', hex.choose_spec, ← hc']
    refine ⟨t, c, ht, ?_⟩
    rintro p ⟨i, rfl⟩
    rw [ht i, hc' i]
  · rintro ⟨t, c, ht, hrange⟩
    refine ⟨c, fun i => (coord_eq_iff b a y c i).mpr ?_⟩
    rw [← ht i]
    exact hrange (profile b a i) ⟨i, rfl⟩
