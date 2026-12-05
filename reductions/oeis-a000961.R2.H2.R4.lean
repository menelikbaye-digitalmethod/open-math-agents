import OMAReductions.R_oeis_a000961_R2
import Mathlib

/-!
# The forced last prime exceeds 43

`R2.H2` asks for the exclusion of the single quotient a nonempty set `T` of
odd primes leaves as a candidate completion:
  p = ((n - a) / gap).toNat,   gap = (b / n + 1) * n - b,
with `n = prod r`, `a = prod (r - 1)`, `s = sum_r prod_{q != r} q`, `b = a + s`.
Writing `x = (s - n) / (n - a)` one has `gap = (n - a) * (1 - x)` and
`p = floor (1 / (1 - x))`.

H1 is the exclusion in the surviving region `87 n <= 44 s + 43 a`, which is
`x >= 43 / 44`; there `p >= 44`.  H2 is the arithmetic input `n <= b` (the
normalized mass `b / n` is at least one).

The complementary region `87 n <= 44 s + 43 a` is proved here.  There
`n <= b < 2 n`, so `b / n = 1` and `gap = 2 n - b`, and `n - a < 44 gap`, so
the candidate is at most 43.  The candidate also exceeds every `r in T`, so
`T` lies below 43, i.e. in `3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41`;
the finite check `small_support` (4095 subsets, kernel `decide`) says that for
every nonempty such `T` either the region inequality holds (impossible here)
or the candidate is not prime.  Hence no candidate survives: `p >= 47`.

This continues the `p <= 4` cutoff of `R2.H2.R1` (PR #171522) and the root
reduction R3 (PR #163421), and supersedes the `p <= 29` version
`R2.H2.R3`: the surviving region there is `30 s + 29 a >= 59 n`
(`x >= 29/30`), against `x >= 43/44` here.  No lemma of this file uses the
prime set or the reciprocal mass of the earlier cutoffs, so the cutoff can be
pushed further by enlarging the finite check.

The scaffolding is the merged `R2`; the shape of the `p <= 4` argument is
@Dolcruz's R2.H2.R1 step.
-/

namespace OMA.R_oeis_a000961_R2_H2_R4
open Finset

def H1 : Prop := ∀ T : Finset ℕ, T.Nonempty → (∀ r ∈ T, r.Prime ∧ Odd r) →
  let n := ∏ r ∈ T, (r : ℤ)
  let a := ∏ r ∈ T, ((r : ℤ) - 1)
  let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
  let gap := (b / n + 1) * n - b
  let p := ((n - a) / gap).toNat
  let t := ((insert p T).filter fun q => q % 4 = 3).card
  87 * n ≤ 44 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) + 43 * a →
  gap ∣ n-a → (∀ r ∈ T, r < p) →
  jacobiSym (((p : ℤ)-1)*a) (p * n.toNat) = (-1 : ℤ)^(t+1).choose 2 →
  ¬ p.Prime

def H2 : Prop := ∀ T : Finset ℕ, T.Nonempty → (∀ r ∈ T, r.Prime ∧ Odd r) →
  (∏ r ∈ T, (r : ℤ)) ≤
    (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)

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

set_option maxRecDepth 100000 in
lemma small_support (T : Finset ℕ) (hT : T.Nonempty)
    (hsub : T ⊆ ({3,5,7,11,13,17,19,23,29,31,37,41} : Finset ℕ)) :
    (let n := ∏ r ∈ T, (r : ℤ)
     let a := ∏ r ∈ T, ((r : ℤ) - 1)
     let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
     let gap := (b / n + 1) * n - b
     let p := ((n - a) / gap).toNat
     87 * n ≤ 44 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) + 43 * a ∨ ¬ p.Prime) := by
  have hall : ∀ U ∈ (({3,5,7,11,13,17,19,23,29,31,37,41} : Finset ℕ).powerset.erase ∅),
      (let n := ∏ r ∈ U, (r : ℤ)
       let a := ∏ r ∈ U, ((r : ℤ) - 1)
       let b := a + ∑ r ∈ U, ∏ q ∈ U.erase r, (q : ℤ)
       let gap := (b / n + 1) * n - b
       let p := ((n - a) / gap).toNat
       87 * n ≤ 44 * (∑ r ∈ U, ∏ q ∈ U.erase r, (q : ℤ)) + 43 * a ∨ ¬ p.Prime) := by
    decide
  exact hall T (Finset.mem_erase.mpr ⟨hT.ne_empty, Finset.mem_powerset.mpr hsub⟩)

lemma p_le_forty_three (T : Finset ℕ) (hT : T.Nonempty) (hall : ∀ r ∈ T, r.Prime ∧ Odd r)
    (hbge : (∏ r ∈ T, (r : ℤ)) ≤
      (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ))
    (hS : 87 * (∏ r ∈ T, (r : ℤ)) >
      44 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) + 43 * (∏ r ∈ T, ((r : ℤ) - 1))) :
    (let n := ∏ r ∈ T, (r : ℤ)
     let a := ∏ r ∈ T, ((r : ℤ) - 1)
     let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
     let gap := (b / n + 1) * n - b
     ((n - a) / gap).toNat) ≤ 43 := by
  have h3 : ∀ r ∈ T, 3 ≤ r := three_le T hall
  dsimp only
  set n : ℤ := ∏ r ∈ T, (r : ℤ) with hn
  set a : ℤ := ∏ r ∈ T, ((r : ℤ) - 1) with ha
  set s : ℤ := ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) with hs
  set b : ℤ := a + s with hb
  have hnpos : 0 < n := by
    rw [hn]
    exact Finset.prod_pos fun r hr => by
      have h : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3 r hr
      linarith
  have halt : a < n := by rw [ha, hn]; exact a_lt_n T hT h3
  have hS' : 44 * s + 43 * a < 87 * n := by rw [hs, ha, hn]; exact hS
  have hbge' : n ≤ b := by rw [hb, hs, ha, hn]; exact hbge
  have hb2 : b < 2 * n := by nlinarith
  have hbdiv : b / n = 1 := by
    rw [Int.ediv_eq_iff_of_pos hnpos]
    constructor <;> linarith
  have hpos : (0 : ℤ) < (1 + 1) * n - b := by linarith
  rw [hbdiv]
  have h44 : (n - a) / ((1 + 1) * n - b) < 44 := by
    rw [Int.ediv_lt_iff_lt_mul hpos]
    linarith
  have h0 : (0 : ℤ) ≤ (n - a) / ((1 + 1) * n - b) :=
    Int.ediv_nonneg (by linarith) (by linarith)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a000961_R2.H2 := by
  intro h1 h2 T hTne hall
  dsimp only
  by_cases hcase : 87 * (∏ r ∈ T, (r : ℤ)) ≤
      44 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) + 43 * (∏ r ∈ T, ((r : ℤ) - 1))
  · intro hgap hlt hjac hp
    exact h1 T hTne hall hcase hgap hlt hjac hp
  · intro hgap hlt hjac hp
    have hS : 87 * (∏ r ∈ T, (r : ℤ)) >
        44 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) + 43 * (∏ r ∈ T, ((r : ℤ) - 1)) := by
      omega
    have hbge : (∏ r ∈ T, (r : ℤ)) ≤
        (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) :=
      h2 T hTne hall
    set P : ℕ := (let n := ∏ r ∈ T, (r : ℤ)
      let a := ∏ r ∈ T, ((r : ℤ) - 1)
      let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
      let gap := (b / n + 1) * n - b
      ((n - a) / gap).toNat) with hP
    have hP43 : P ≤ 43 := p_le_forty_three T hTne hall hbge hS
    have hltP : ∀ r ∈ T, r < P := hlt
    have hsub : T ⊆ ({3,5,7,11,13,17,19,23,29,31,37,41} : Finset ℕ) := by
      intro r hr
      have hP12 : (Finset.range 43).filter (fun n => n.Prime ∧ Odd n) =
          ({3,5,7,11,13,17,19,23,29,31,37,41} : Finset ℕ) := by decide
      rw [← hP12]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := hltP r hr; omega), hall r hr⟩
    have hfin : (87 * (∏ r ∈ T, (r : ℤ)) ≤
        44 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) + 43 * (∏ r ∈ T, ((r : ℤ) - 1)))
        ∨ ¬ P.Prime := small_support T hTne hsub
    rcases hfin with h | h
    · omega
    · exact h hp

end OMA.R_oeis_a000961_R2_H2_R4
