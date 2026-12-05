import OMAStatements.S_oeis_a224183

/-!
# Reduction oeis-a224183.R1 (Collatz trajectories of the negative integers are eventually periodic)

The Collatz map keeps negative integers negative. If some iterate of n has smaller absolute
value and that iterate is eventually periodic, so is n; so strong induction on |n| reduces the
conjecture to descent. Descent is proved here for every even n (one step, n / 2) and every
n = 1 (mod 4) (three steps, (3n + 1) / 4). The starts -17, ..., -1, which contain the three
cycles through -1, -5 and -17, are checked by a kernel computation (period 90 from step 30).
What is left is descent for n ≤ -18 with n = 3 (mod 8) (H1) or n = 7 (mod 8) (H2).
-/

namespace OMA.R_oeis_a224183_R1

open OMA.S_oeis_a224183

/-- Descent for the class n = 3 (mod 8). -/
def H1 : Prop := ∀ n : ℤ, n ≤ -18 → n % 8 = 3 →
  ∃ k : ℕ, (collatz^[k] n).natAbs < n.natAbs

/-- Descent for the class n = 7 (mod 8). -/
def H2 : Prop := ∀ n : ℤ, n ≤ -18 → n % 8 = 7 →
  ∃ k : ℕ, (collatz^[k] n).natAbs < n.natAbs

lemma collatz_even (m : ℤ) (h : m % 2 = 0) : collatz m = m / 2 := by
  have he : Even m := Int.even_iff.mpr h
  simp [collatz, he]

lemma collatz_odd (m : ℤ) (h : m % 2 = 1) : collatz m = 3 * m + 1 := by
  have he : ¬ Even m := by rw [Int.not_even_iff]; exact h
  simp [collatz, he]

lemma collatz_neg (m : ℤ) (h : m < 0) : collatz m < 0 := by
  rcases Int.emod_two_eq_zero_or_one m with h2 | h2
  · rw [collatz_even m h2]; omega
  · rw [collatz_odd m h2]; omega

lemma iter_neg : ∀ k : ℕ, ∀ m : ℤ, m < 0 → collatz^[k] m < 0
  | 0, m, h => h
  | k + 1, m, h => by
    rw [Function.iterate_succ_apply]
    exact iter_neg k (collatz m) (collatz_neg m h)

lemma periodic_of (x : ℤ) (N p : ℕ) (h : collatz^[N + p] x = collatz^[N] x) :
    ∀ m ≥ N, collatz^[m + p] x = collatz^[m] x := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show N + d + p = d + (N + p) by ring, Function.iterate_add_apply, h,
    ← Function.iterate_add_apply, show d + N = N + d by ring]

set_option maxRecDepth 100000 in
lemma base_check : ∀ n ∈ Finset.Icc (-17 : ℤ) (-1), collatz^[30 + 90] n = collatz^[30] n := by
  decide +kernel

lemma descent_easy (n : ℤ) (hn : n < 0) (h : n % 2 = 0 ∨ n % 4 = 1) :
    ∃ k : ℕ, (collatz^[k] n).natAbs < n.natAbs := by
  rcases h with h | h
  · refine ⟨1, ?_⟩
    show (collatz n).natAbs < n.natAbs
    rw [collatz_even n h]
    omega
  · refine ⟨3, ?_⟩
    show (collatz (collatz (collatz n))).natAbs < n.natAbs
    have e1 : collatz n = 3 * n + 1 := collatz_odd n (by omega)
    have e2 : collatz (3 * n + 1) = (3 * n + 1) / 2 := collatz_even _ (by omega)
    have e3 : collatz ((3 * n + 1) / 2) = (3 * n + 1) / 2 / 2 := collatz_even _ (by omega)
    rw [e1, e2, e3]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224183.main := by
  intro h1 h2
  suffices key : ∀ a : ℕ, ∀ n : ℤ, n < 0 → n.natAbs = a →
      ∃ N p : ℕ, 0 < p ∧ ∀ m ≥ N, collatz^[m + p] n = collatz^[m] n by
    intro n hn
    exact key n.natAbs n hn rfl
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro n hn ha
    by_cases hb : -17 ≤ n
    · exact ⟨30, 90, by norm_num,
        periodic_of n 30 90 (base_check n (Finset.mem_Icc.mpr ⟨hb, by omega⟩))⟩
    have hd : ∃ k : ℕ, (collatz^[k] n).natAbs < n.natAbs := by
      have hr : n % 2 = 0 ∨ n % 4 = 1 ∨ n % 8 = 3 ∨ n % 8 = 7 := by omega
      rcases hr with h | h | h | h
      · exact descent_easy n hn (Or.inl h)
      · exact descent_easy n hn (Or.inr h)
      · exact h1 n (by omega) h
      · exact h2 n (by omega) h
    obtain ⟨k, hk⟩ := hd
    obtain ⟨N, p, hp, hper⟩ :=
      ih _ (by omega) (collatz^[k] n) (iter_neg k n hn) rfl
    refine ⟨N + k, p, hp, ?_⟩
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have e := hper (N + d) (by omega)
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at e
    rw [show N + k + d + p = N + d + p + k by ring, show N + k + d = N + d + k by ring]
    exact e

end OMA.R_oeis_a224183_R1
