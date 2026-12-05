import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1
import Mathlib

/-!
# Kummer's test as a carry test (`R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1.H2.R1`)

The step asks that a fixed fraction of the windows in `S` pass Kummer's test
`p ∣ (t / p).centralBinom` at every site `t` whose greatest prime factor `p > 17` satisfies
`p ^ 2 ≤ t` and `N < p ^ k`.

`H1` is the carry direction of Kummer theorem: if `v + v` has a carry at base-`p` place
`j ≥ 1`, that is `p ^ j ≤ 2 (v % p ^ j)`, then `p` divides `v.centralBinom`.

`H2` is the step with Kummer's test written as a carry of `t / p + t / p` at some place
`j ≥ 1`. By `H1` every window passing the carry test passes Kummer's test, so `H2` gives the
step. (By Kummer theorem the two tests are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1

open Finset

/-- A carry in `v + v` at a base-`p` place `j ≥ 1` makes `p` divide `v.centralBinom`. -/
def H1 : Prop :=
  ∀ p v j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (v % p ^ j) → p ∣ v.centralBinom

/-- The step with Kummer's test written as a carry of the cofactor. -/
def H2 : Prop := by
  classical
  exact ∃ D : ℕ, ∀ k : ℕ, 1 ≤ k → ∃ J : ℕ, ∀ N ≥ J,
    let S := (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ 2*t)
    S.card ≤ D * (S.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ t →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((t / p) % p ^ j))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1.H2 := by
  classical
  rintro h1 ⟨D, hD⟩
  refine ⟨D, fun k hk => ?_⟩
  obtain ⟨J, hJ⟩ := hD k hk
  refine ⟨J, fun N hN => ?_⟩
  intro S
  refine (hJ N hN).trans (Nat.mul_le_mul_left D (card_le_card ?_))
  intro m hm
  obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
  refine Finset.mem_filter.mpr ⟨hm1, fun t ht p hp hd h17 hNp hmax hsq => ?_⟩
  obtain ⟨j, hj, hc⟩ := hm2 t ht p hp hd h17 hNp hmax hsq
  exact h1 p (t / p) j hp hj hc

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1
