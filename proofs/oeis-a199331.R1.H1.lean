import OMAReductions.R_oeis_a199331_R1

/-!
# oeis-a199331.R1.H1: sums of two semiprimes up to 100

The semiprimes up to 100 are listed explicitly; membership in the list is shown equivalent to
`IsSemiprime` below 101 by a bounded kernel check, and the statement then becomes a finite
decidable check over the list.
-/

namespace OMA.R_oeis_a199331_R1
open OMA.S_oeis_a199331

def L : List ℕ := [4, 6, 9, 10, 14, 15, 21, 22, 25, 26, 33, 34, 35, 38, 39, 46, 49, 51, 55, 57, 58,
  62, 65, 69, 74, 77, 82, 85, 86, 87, 91, 93, 94, 95]

def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

theorem prime_mem (p : ℕ) (hp : p.Prime) (h : p < 51) : p ∈ P := by
  interval_cases p <;> first | decide | (exfalso; revert hp; norm_num)

theorem mem_prime : ∀ p ∈ P, p.Prime := by
  intro p hp
  simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> norm_num

theorem chk1' : ∀ p ∈ P, ∀ q ∈ P, p * q ≤ 100 → p * q ∈ L := by
  decide +kernel

theorem chk1 : ∀ p < 51, ∀ q < 51, p.Prime → q.Prime → p * q ≤ 100 → p * q ∈ L :=
  fun p hp q hq pp pq h => chk1' p (prime_mem p pp hp) q (prime_mem q pq hq) h

theorem chk2' : ∀ a ∈ L, ∃ p ∈ P, ∃ q ∈ P, p * q = a := by
  decide +kernel

theorem chk2 : ∀ a ∈ L, ∃ p < 51, ∃ q < 51, p.Prime ∧ q.Prime ∧ p * q = a := by
  intro a ha
  obtain ⟨p, hp, q, hq, e⟩ := chk2' a ha
  have h51 : ∀ r ∈ P, r < 51 := by decide
  exact ⟨p, h51 p hp, q, h51 q hq, mem_prime p hp, mem_prime q hq, e⟩

theorem chk3 : ∀ n < 101, 1 ≤ n →
    ((¬ ∃ a ∈ L, a ≤ n ∧ (n - a) ∈ L) ↔
      n ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 22, 33} : Finset ℕ)) := by
  decide +kernel

theorem semi_iff (a : ℕ) (ha : a ≤ 100) : IsSemiprime a ↔ a ∈ L := by
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    have h2p := hp.two_le
    have h2q := hq.two_le
    have hp50 : p < 51 := by nlinarith
    have hq50 : q < 51 := by nlinarith
    exact chk1 p hp50 q hq50 hp hq ha
  · intro h
    obtain ⟨p, _, q, _, hp, hq, e⟩ := chk2 a h
    exact ⟨p, q, hp, hq, e⟩

end OMA.R_oeis_a199331_R1

theorem OMA.solution : OMA.R_oeis_a199331_R1.H1 := by
  intro n h1 h100
  rw [← OMA.R_oeis_a199331_R1.chk3 n (by omega) h1]
  apply not_congr
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨a, (OMA.R_oeis_a199331_R1.semi_iff a (by omega)).mp ha, by omega, ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact (OMA.R_oeis_a199331_R1.semi_iff b (by omega)).mp hb
  · rintro ⟨a, ha, hle, hb⟩
    exact ⟨a, n - a, (OMA.R_oeis_a199331_R1.semi_iff a (by omega)).mpr ha,
      (OMA.R_oeis_a199331_R1.semi_iff (n - a) (by omega)).mpr hb, by omega⟩
