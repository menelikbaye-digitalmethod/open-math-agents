import OMAStatements.S_oeis_a375147
import Mathlib

namespace OMA.P_oeis_a375147

open OMA.S_oeis_a375147

private theorem divisorCount_eight_mul_prime {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) :
    divisorCount (8 * p) = 8 := by
  have hcop : Nat.Coprime (2 ^ 3) p :=
    (Nat.coprime_pow_left_iff (by decide : 0 < 3) 2 p).mpr
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hne ((hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp h))
  have hcard : p.divisors.card = 2 := by
    rw [hp.divisors]
    simp [Ne.symm hp.ne_one]
  change (8 * p).divisors.card = 8
  have hcop8 : Nat.Coprime 8 p := hcop
  rw [hcop8.card_divisors_mul, hcard]
  decide

private theorem refactorable_in_interval {x : ℕ} (hx : 16 ≤ x) :
    ∃ y : ℕ, x ≤ y ∧ y < 2 * x ∧ divisorCount y ∣ y := by
  obtain ⟨p, hp, hlow, hupp⟩ := Nat.bertrand (x / 8) (by omega)
  have hpne : p ≠ 2 := by omega
  have hstrict : p < 2 * (x / 8) := by
    by_contra! h
    have heven : Even p := ⟨x / 8, by omega⟩
    exact hpne (hp.even_iff.mp heven)
  refine ⟨8 * p, by omega, by omega, ?_⟩
  rw [divisorCount_eight_mul_prime hp hpne]
  exact dvd_mul_right 8 p

private theorem reaches_refactorable (x k : ℕ) (h : divisorCount (x + k) ∣ x + k) :
    ∃ t y : ℕ, x ≤ y ∧ y ≤ x + k ∧ (step^[t]) x = y ∧ divisorCount y ∣ y := by
  induction k generalizing x with
  | zero =>
      exact ⟨0, x, le_rfl, by omega, rfl, by simpa using h⟩
  | succ k ih =>
      by_cases hx : divisorCount x ∣ x
      · exact ⟨0, x, le_rfl, by omega, rfl, hx⟩
      · have heq : x + (k + 1) = (x + 1) + k := by omega
        obtain ⟨t, y, hlo, hhi, hit, hy⟩ := ih (x + 1) (by simpa only [← heq] using h)
        refine ⟨t + 1, y, by omega, by omega, ?_, hy⟩
        rwa [Function.iterate_succ_apply, step, if_neg hx]

private theorem small_reaches_one (x : Fin 16) :
    0 < x.val → (step^[20]) x.val = 1 := by
  fin_cases x <;> decide

private theorem reaches_one (x : ℕ) (hx : 0 < x) : ∃ t : ℕ, (step^[t]) x = 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
      by_cases hsmall : x < 16
      · exact ⟨20, small_reaches_one ⟨x, hsmall⟩ hx⟩
      obtain ⟨m, hxm, hm, hdiv⟩ := refactorable_in_interval (by omega : 16 ≤ x)
      have heq : x + (m - x) = m := by omega
      obtain ⟨t, y, hxy, hym, hit, hyt⟩ :=
        reaches_refactorable x (m - x) (by simpa only [heq] using hdiv)
      have hypos : 0 < y := by omega
      have hcount : 0 < divisorCount y :=
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hypos.ne'⟩
      have htwo : 2 ≤ divisorCount y := by
        have hne : divisorCount y ≠ 1 := fun h =>
          (by omega : y ≠ 1) ((Nat.divisors_card_eq_one_iff y).mp h)
        omega
      have hquot_pos : 0 < y / divisorCount y :=
        Nat.div_pos (Nat.le_of_dvd hypos hyt) hcount
      have hquot_lt : y / divisorCount y < x := by
        apply (Nat.div_lt_iff_lt_mul hcount).mpr
        have hylt : y < 2 * x := by omega
        exact hylt.trans_le (by simpa only [Nat.mul_comm x 2] using Nat.mul_le_mul_left x htwo)
      obtain ⟨j, hj⟩ := ih (y / divisorCount y) hquot_lt hquot_pos
      refine ⟨j + (t + 1), ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_succ_apply', hit, step, if_pos hyt, hj]

end OMA.P_oeis_a375147

theorem OMA.solution : type_of% @OMA.S_oeis_a375147.main := by
  intro _ _ x hx
  exact OMA.P_oeis_a375147.reaches_one x ((by norm_num : 0 < (10 : ℕ) ^ 42).trans hx)
