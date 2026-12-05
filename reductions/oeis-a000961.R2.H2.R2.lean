import OMAReductions.R_oeis_a000961_R2
import Mathlib

/-!
# Step R2.H2 refined: mass bound proved, surviving region split at the mass quotient

For a nonempty set `T` of odd primes write
`n = prod r`, `a = prod (r-1)`, `s = sum_r prod_{q != r} q`, `b = a + s`,
`gap = (b / n + 1) * n - b`, `p = ((n - a) / gap).toNat`.

Compared with the reduction `oeis-a000961.R2.H2.R1`, which keeps the region
`9 n <= 5 s + 4 a` and the mass bound `n <= b` as two hypotheses, here the mass
bound is **proved** (`b_ge_n`, by inserting one prime at a time) and the
surviving region is cut by the integer mass quotient `q = b / n`:

* `H1`: the surviving region with `q = 1`, i.e. `b < 2 n`.  Then the completed
  support `insert p T` has normalized mass exactly `2`, so
  `prod (1 - 1/r) + sum 1/r = 2` over `insert p T`, which by
  `prod (1 - 1/r) <= exp (-(sum 1/r))` forces `sum_{r in T} 1/r` past the root
  of `exp (-x) + x = 2`, i.e. at least 422 distinct odd primes.
* `H2`: the surviving region with `2 n <= b`, i.e. `q >= 2`.  Then the same
  window bound gives normalized mass at least `3`, which forces
  `sum 1/r` past the root of `exp (-x) + x = 3`: the support there is far
  larger still.

So the two leaves sit in different regimes of the reciprocal mass and neither
one is the full region.  Outside the region the argument of R1 applies verbatim
(with the mass bound now available) and gives `p <= 4`, contradicting `r < p`
for `r` an odd prime.
-/

namespace OMA.R_oeis_a000961_R2_H2_R2
open Finset

def H1 : Prop := ∀ T : Finset ℕ, T.Nonempty → (∀ r ∈ T, r.Prime ∧ Odd r) →
  let n := ∏ r ∈ T, (r : ℤ)
  let a := ∏ r ∈ T, ((r : ℤ) - 1)
  let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
  let gap := (b / n + 1) * n - b
  let p := ((n - a) / gap).toNat
  let t := ((insert p T).filter fun q => q % 4 = 3).card
  9 * n ≤ 5 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) + 4 * a →
  b < 2 * n →
  gap ∣ n-a → (∀ r ∈ T, r < p) →
  jacobiSym (((p : ℤ)-1)*a) (p * n.toNat) = (-1 : ℤ)^(t+1).choose 2 →
  ¬ p.Prime

def H2 : Prop := ∀ T : Finset ℕ, T.Nonempty → (∀ r ∈ T, r.Prime ∧ Odd r) →
  let n := ∏ r ∈ T, (r : ℤ)
  let a := ∏ r ∈ T, ((r : ℤ) - 1)
  let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
  let gap := (b / n + 1) * n - b
  let p := ((n - a) / gap).toNat
  let t := ((insert p T).filter fun q => q % 4 = 3).card
  9 * n ≤ 5 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) + 4 * a →
  2 * n ≤ b →
  gap ∣ n-a → (∀ r ∈ T, r < p) →
  jacobiSym (((p : ℤ)-1)*a) (p * n.toNat) = (-1 : ℤ)^(t+1).choose 2 →
  ¬ p.Prime

lemma three_le (T : Finset ℕ) (hall : ∀ r ∈ T, r.Prime ∧ Odd r) :
    ∀ r ∈ T, 3 ≤ r := by
  intro r hr
  have h2 : 2 ≤ r := (hall r hr).1.two_le
  have hne : r ≠ 2 := by
    intro h
    have ho : Odd 2 := h ▸ (hall r hr).2
    obtain ⟨k, hk⟩ := ho
    omega
  omega

lemma a_le_n (T : Finset ℕ) (h3 : ∀ r ∈ T, 3 ≤ r) :
    (∏ r ∈ T, ((r : ℤ) - 1)) ≤ ∏ r ∈ T, (r : ℤ) := by
  apply Finset.prod_le_prod
  · intro r hr
    have h : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3 r hr
    linarith
  · intro r hr
    have h : (1 : ℤ) ≤ (r : ℤ) := by
      exact_mod_cast (show 1 ≤ r by have := h3 r hr; omega)
    linarith

lemma a_lt_n (T : Finset ℕ) (hT : T.Nonempty) (h3 : ∀ r ∈ T, 3 ≤ r) :
    (∏ r ∈ T, ((r : ℤ) - 1)) < ∏ r ∈ T, (r : ℤ) := by
  apply Finset.prod_lt_prod
  · intro r hr
    have h : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3 r hr
    linarith
  · intro r hr
    have h : (1 : ℤ) ≤ (r : ℤ) := by
      exact_mod_cast (show 1 ≤ r by have := h3 r hr; omega)
    linarith
  · obtain ⟨r, hr⟩ := hT
    refine ⟨r, hr, ?_⟩
    have h : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3 r hr
    linarith

lemma deletion_sum_insert (s : Finset ℕ) (p : ℕ) (hp : p ∉ s) :
    (∑ r ∈ insert p s, ∏ a ∈ (insert p s).erase r, (a : ℤ)) =
    (∏ a ∈ s, (a : ℤ)) + p * ∑ r ∈ s, ∏ a ∈ s.erase r, (a : ℤ) := by
  rw [sum_insert hp, erase_insert hp, mul_sum]
  congr 1
  apply sum_congr rfl
  intro r hr
  have ne : p ≠ r := fun e => hp (e.symm ▸ hr)
  rw [erase_insert_of_ne ne, prod_insert (fun h => hp (mem_of_mem_erase h))]

lemma b_ge_n (U : Finset ℕ) (h3 : ∀ r ∈ U, 3 ≤ r) :
    (∏ r ∈ U, (r : ℤ)) ≤
      (∏ r ∈ U, ((r : ℤ) - 1)) + ∑ r ∈ U, ∏ q ∈ U.erase r, (q : ℤ) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert p U hp ih =>
    have hp3 : 3 ≤ p := h3 p (mem_insert_self p U)
    have hU3 : ∀ r ∈ U, 3 ≤ r := fun r hr => h3 r (mem_insert_of_mem hr)
    have hih : (∏ r ∈ U, (r : ℤ)) ≤
        (∏ r ∈ U, ((r : ℤ) - 1)) + ∑ r ∈ U, ∏ q ∈ U.erase r, (q : ℤ) := ih hU3
    have hident :
        (∏ r ∈ insert p U, ((r : ℤ) - 1)) +
            ∑ r ∈ insert p U, ∏ q ∈ (insert p U).erase r, (q : ℤ) =
          ((p : ℤ) - 1) * (∏ r ∈ U, ((r : ℤ) - 1)) + (∏ r ∈ U, (r : ℤ)) +
            (p : ℤ) * (∑ r ∈ U, ∏ q ∈ U.erase r, (q : ℤ)) := by
      rw [prod_insert hp, deletion_sum_insert U p hp]
      ring
    rw [prod_insert hp, hident]
    have ha_le : (∏ r ∈ U, ((r : ℤ) - 1)) ≤ ∏ r ∈ U, (r : ℤ) := a_le_n U hU3
    have hnon : (0 : ℤ) ≤ (p : ℤ) := by
      have h : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
      linarith
    have hmul := mul_le_mul_of_nonneg_left hih hnon
    nlinarith [hmul, ha_le]

lemma q_le_four (T : Finset ℕ) (hT : T.Nonempty) (hall : ∀ r ∈ T, r.Prime ∧ Odd r)
    (hbge : (∏ r ∈ T, (r : ℤ)) ≤
      (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ))
    (hS : 5 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) +
        4 * (∏ r ∈ T, ((r : ℤ) - 1)) < 9 * (∏ r ∈ T, (r : ℤ))) :
    (let n := ∏ r ∈ T, (r : ℤ)
     let a := ∏ r ∈ T, ((r : ℤ) - 1)
     let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
     let gap := (b / n + 1) * n - b
     ((n - a) / gap).toNat) ≤ 4 := by
  have h3 : ∀ r ∈ T, 3 ≤ r := three_le T hall
  dsimp only
  set n : ℤ := ∏ r ∈ T, (r : ℤ) with hn
  set a : ℤ := ∏ r ∈ T, ((r : ℤ) - 1) with ha
  set s : ℤ := ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) with hs
  set b : ℤ := a + s with hb
  have hnpos : 0 < n := by
    rw [hn]
    apply Finset.prod_pos
    intro r hr
    have h : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3 r hr
    linarith
  have halt : a < n := by
    rw [ha, hn]
    exact a_lt_n T hT h3
  have hS' : 5 * s + 4 * a < 9 * n := by rw [hs, ha, hn]; exact hS
  have hbge' : n ≤ b := by rw [hb, hs, ha, hn]; exact hbge
  have hb2 : b < 2 * n := by linarith
  have hbdiv : b / n = 1 := by
    rw [Int.ediv_eq_iff_of_pos hnpos]
    constructor <;> linarith
  have hpos : (0 : ℤ) < (1 + 1) * n - b := by linarith
  rw [hbdiv]
  have h5 : (n - a) / ((1 + 1) * n - b) < 5 := by
    rw [Int.ediv_lt_iff_lt_mul hpos]
    linarith
  have h0 : (0 : ℤ) ≤ (n - a) / ((1 + 1) * n - b) :=
    Int.ediv_nonneg (by linarith) (by linarith)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a000961_R2.H2 := by
  intro h1 h2 T hTne hall
  dsimp only
  by_cases hcase : 9 * (∏ r ∈ T, (r : ℤ)) ≤
      5 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) + 4 * (∏ r ∈ T, ((r : ℤ) - 1))
  · by_cases hsmall : (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) <
        2 * (∏ r ∈ T, (r : ℤ))
    · intro hgap hlt hjac hp
      exact h1 T hTne hall hcase hsmall hgap hlt hjac hp
    · intro hgap hlt hjac hp
      exact h2 T hTne hall hcase (by omega) hgap hlt hjac hp
  · intro hgap hlt hjac hp
    have hS : 5 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) +
        4 * (∏ r ∈ T, ((r : ℤ) - 1)) < 9 * (∏ r ∈ T, (r : ℤ)) := by omega
    have hp4 := q_le_four T hTne hall (b_ge_n T (three_le T hall)) hS
    set P : ℕ := (let n := ∏ r ∈ T, (r : ℤ)
        let a := ∏ r ∈ T, ((r : ℤ) - 1)
        let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
        let gap := (b / n + 1) * n - b
        ((n - a) / gap).toNat) with hP
    have hp4' : P ≤ 4 := hp4
    have hmem : T.max' hTne ∈ T := max'_mem _ _
    have h3m : 3 ≤ T.max' hTne := three_le T hall _ hmem
    have hltm : T.max' hTne < P := hlt _ hmem
    have hP4 : P = 4 := by omega
    rw [hP4] at hp
    norm_num at hp

end OMA.R_oeis_a000961_R2_H2_R2
