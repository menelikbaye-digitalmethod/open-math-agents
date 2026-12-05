import OMAStatements.S_mo_475438
import Mathlib

open scoped BigOperators

private theorem sumOne {n : ℕ} (h : n = 1) (g : Fin n → ℝ) :
    ∃ j, (∑ k, g k) = g j := by
  subst n
  exact ⟨0, Fin.sum_univ_one _⟩

theorem OMA.solution : type_of% @OMA.S_mo_475438.main := by
  intro l hl h6
  refine ⟨by linarith, ?_⟩
  intro D hp
  have bound (f : Fin D.faces) : (∑ j, D.inLength f j) ≤ (D.interior f : ℝ) * (l * D.perimeter f) := by
    calc
      _ ≤ ∑ _j : Fin (D.interior f), l * D.perimeter f := Finset.sum_le_sum fun j _ => (hp f j).le
      _ = _ := by simp
  have shell : ∃ f, D.exterior f = 1 ∧ D.interior f ≤ 3 := by
    by_contra! hn
    have hlocal (f : Fin D.faces) : 6 ≤ D.interior f + 2 * D.exterior f := by
      rcases lt_trichotomy (D.exterior f) 1 with h | h | h
      · have hz : D.exterior f = 0 := by omega
        have hzsum : (∑ j, D.outLength f j) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          have := j.isLt
          omega
        have hs := D.length_sum f
        rw [hzsum, zero_add] at hs
        by_contra! hbad
        have hi : (D.interior f : ℝ) ≤ 5 := by exact_mod_cast (show D.interior f ≤ 5 by omega)
        have hpos := D.positive f
        have hmul := mul_le_mul_of_nonneg_right hi (mul_nonneg hl.le hpos.le)
        have hlt := mul_lt_mul_of_pos_right (show 5 * l < 1 by linarith) hpos
        linarith [bound f]
      · have := hn f h
        omega
      · have := D.separated f (by omega)
        omega
    have hsum : 6 * D.faces ≤ 2 * D.edges := by
      rw [← D.sides]
      calc
        _ = ∑ _f : Fin D.faces, 6 := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun f _ => hlocal f
    have he := D.euler
    have hv := D.valence
    omega
  obtain ⟨f, he, hi⟩ := shell
  obtain ⟨j, hj⟩ := sumOne he (D.outLength f)
  refine ⟨f, j, he, hi, ?_⟩
  have hs := D.length_sum f
  rw [hj] at hs
  have hpos := D.positive f
  have hstrong : (∑ k, D.inLength f k) < 3 * l * D.perimeter f := by
    by_cases hh : D.interior f < 3
    · have hh' : (D.interior f : ℝ) < 3 := by exact_mod_cast hh
      have hm := mul_lt_mul_of_pos_right hh' (mul_pos hl hpos)
      linarith [bound f]
    · have hne : (Finset.univ : Finset (Fin (D.interior f))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hm := Finset.sum_lt_sum_of_nonempty hne (fun k _ => hp f k)
      have h3 : D.interior f = 3 := by omega
      simp [h3] at hm
      linarith
  constructor <;> linarith
