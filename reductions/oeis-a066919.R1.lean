import OMAStatements.S_oeis_a066919
import Mathlib

-- Reduction oeis-a066919.R1: the phi/sigma iteration reaches 1 for every n ≥ 1.
-- The even branch is elementary: on even m > 2, phi(m) is even and smaller than m, so
-- iterating phi from any even m ≥ 2 reaches 2 and then 1 (proved below, in main).
-- On odd numbers the step is sigma. An odd non-square has even sigma, so it falls into the
-- even branch at once; an odd square has odd sigma, so the orbit stays odd while it runs
-- through odd squares. The whole conjecture therefore reduces to:
--   H1: from every odd n > 1, the sigma-orbit eventually leaves the squares (the open core;
--       for example 81 → 121 → 133 runs through two squares before leaving), and
--   H2: for odd n, sigma(n) is odd exactly when n is a square (classical parity lemma).

namespace OMA.R_oeis_a066919_R1

open OMA.S_oeis_a066919

/-- From every odd `n > 1`, iterating `sigma` eventually reaches a non-square. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 1 < n → ∃ k : ℕ, ¬ IsSquare (sigma^[k] n)

/-- For odd `n`, `sigma n` is odd exactly when `n` is a perfect square. -/
def H2 : Prop := ∀ n : ℕ, Odd n → (Odd (sigma n) ↔ IsSquare n)

lemma step_of_even {n : ℕ} (h : n % 2 = 0) : step n = n.totient := by
  simp [step, h]

lemma step_of_odd {n : ℕ} (h : Odd n) : step n = sigma n := by
  have : n % 2 ≠ 0 := by rcases h with ⟨k, rfl⟩; omega
  simp [step, this]

/-- `sigma n ≥ n + 1` for `n > 1`: both `1` and `n` are divisors. -/
lemma succ_le_sigma {n : ℕ} (hn : 1 < n) : n + 1 ≤ sigma n := by
  unfold sigma
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [Nat.mem_divisors] <;> omega
  calc n + 1 = ∑ d ∈ ({1, n} : Finset ℕ), d := by
          rw [Finset.sum_pair (by omega)]; ring
    _ ≤ ∑ d ∈ n.divisors, d := Finset.sum_le_sum_of_subset hsub

/-- The even branch: from every even `m ≥ 2` the iteration reaches `1`. -/
lemma even_reaches_one : ∀ m : ℕ, 2 ≤ m → Even m → ∃ j : ℕ, step^[j] m = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm he
    have hmod : m % 2 = 0 := Nat.even_iff.mp he
    rcases Nat.eq_or_lt_of_le hm with h2 | h2
    · subst h2
      exact ⟨1, by simp [step_of_even (show 2 % 2 = 0 by rfl)]⟩
    · have hlt : m.totient < m := Nat.totient_lt m (by omega)
      have hev : Even m.totient := Nat.totient_even h2
      have hpos : 0 < m.totient := Nat.totient_pos.mpr (by omega)
      have h2le : 2 ≤ m.totient := by
        rcases hev with ⟨r, hr⟩; omega
      obtain ⟨j, hj⟩ := ih _ hlt h2le hev
      refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply, step_of_even hmod]
      exact hj

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066919.main := by
  intro h1 h2 n hn
  classical
  rcases Nat.even_or_odd n with he | ho
  · exact even_reaches_one n (by rcases he with ⟨r, hr⟩; omega) he
  · rcases Nat.eq_or_lt_of_le hn with h | hgt
    · exact ⟨0, by simp [← h]⟩
    · have hex := h1 n ho hgt
      let k := Nat.find hex
      have hk : ¬ IsSquare (sigma^[k] n) := Nat.find_spec hex
      have hmin : ∀ j < k, IsSquare (sigma^[j] n) := fun j hj => by
        have := Nat.find_min hex hj
        simpa using this
      -- along the run of squares the orbit stays odd, above 1, and agrees with the step map
      have run : ∀ j ≤ k, Odd (sigma^[j] n) ∧ 1 < sigma^[j] n ∧ step^[j] n = sigma^[j] n := by
        intro j
        induction j with
        | zero => intro _; exact ⟨ho, hgt, rfl⟩
        | succ j ih =>
          intro hj
          obtain ⟨hodd, hgt1, heq⟩ := ih (by omega)
          have hsq := hmin j (by omega)
          refine ⟨?_, ?_, ?_⟩
          · rw [Function.iterate_succ_apply']
            exact (h2 _ hodd).mpr hsq
          · rw [Function.iterate_succ_apply']
            have := succ_le_sigma hgt1
            omega
          · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq,
              step_of_odd hodd]
      obtain ⟨hodd, hgt1, heq⟩ := run k le_rfl
      -- the first non-square has even sigma, which then falls down the even branch
      have hev : Even (sigma (sigma^[k] n)) := by
        rcases Nat.even_or_odd (sigma (sigma^[k] n)) with h | h
        · exact h
        · exact absurd ((h2 _ hodd).mp h) hk
      have hge : 2 ≤ sigma (sigma^[k] n) := by
        have := succ_le_sigma hgt1
        omega
      obtain ⟨j, hj⟩ := even_reaches_one _ hge hev
      refine ⟨j + (k + 1), ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_succ_apply', heq, step_of_odd hodd]
      exact hj

end OMA.R_oeis_a066919_R1
