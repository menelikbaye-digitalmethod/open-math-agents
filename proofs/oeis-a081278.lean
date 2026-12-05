import OMAStatements.S_oeis_a081278
import Mathlib
-- Credit: @LordMike

namespace OMA.A081278Proof

theorem pascal (g : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 2), Nat.choose (n + 1) k * g k =
      ∑ k ∈ Finset.range (n + 1), Nat.choose n k * g k +
        ∑ k ∈ Finset.range (n + 1), Nat.choose n k * g (k + 1) := by
  rw [Finset.sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_succ_succ', add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (fun k => Nat.choose n (k + 1) * g (k + 1)) n,
    Finset.sum_range_succ' (fun k => Nat.choose n k * g k) n]
  simp only [Nat.choose_succ_self, Nat.choose_zero_right, zero_mul, add_zero]
  ring

theorem gen (n : ℕ) : ∀ c : ℕ,
    9 * ∑ k ∈ Finset.range (n + 1), Nat.choose n k * (2 ^ k * ((k + c) * (k + c + 3))) =
      (4 * n ^ 2 + 20 * n + 12 * c * n + 9 * c ^ 2 + 27 * c) * 3 ^ n := by
  induction n with
  | zero => intro c; simp; ring
  | succ n ih =>
    intro c
    rw [pascal (fun k => 2 ^ k * ((k + c) * (k + c + 3))) n]
    have e : ∑ k ∈ Finset.range (n + 1), Nat.choose n k * (2 ^ (k + 1) * ((k + 1 + c) * (k + 1 + c + 3))) =
        2 * ∑ k ∈ Finset.range (n + 1), Nat.choose n k * (2 ^ k * ((k + (c + 1)) * (k + (c + 1) + 3))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [e]
    have h1 := ih c
    have h2 := ih (c + 1)
    calc _ = 9 * ∑ k ∈ Finset.range (n + 1), Nat.choose n k * (2 ^ k * ((k + c) * (k + c + 3))) +
          2 * (9 * ∑ k ∈ Finset.range (n + 1),
            Nat.choose n k * (2 ^ k * ((k + (c + 1)) * (k + (c + 1) + 3)))) := by ring
      _ = _ := by rw [h1, h2]; ring

theorem four_dvd (k : ℕ) : 4 ∣ 2 ^ k * (k + 1) * (k + 4) := by
  rcases k with _ | k
  · simp
  · have hev : Even ((k + 2) * (k + 5)) := by
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨(m + 1) * (k + 5), by subst hm; ring⟩
      · exact ⟨(k + 2) * (m + 3), by subst hm; ring⟩
    obtain ⟨r, hr⟩ := hev
    exact ⟨2 ^ k * r, by
      calc 2 ^ (k + 1) * (k + 1 + 1) * (k + 1 + 4) = 2 * 2 ^ k * ((k + 2) * (k + 5)) := by ring
        _ = _ := by rw [hr]; ring⟩

end OMA.A081278Proof

open OMA.A081278Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a081278.main := by
  intro n
  have h4 : OMA.S_oeis_a081278.a n * 4 =
      ∑ k ∈ Finset.range (n + 1), Nat.choose n k * (2 ^ k * ((k + 1) * (k + 1 + 3))) := by
    unfold OMA.S_oeis_a081278.a
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_assoc, Nat.div_mul_cancel (four_dvd k)]
    ring
  have hg := gen n 1
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 by norm_num)
  calc 4 * (9 * OMA.S_oeis_a081278.a n) = 9 * (OMA.S_oeis_a081278.a n * 4) := by ring
    _ = _ := by rw [h4, hg]; ring