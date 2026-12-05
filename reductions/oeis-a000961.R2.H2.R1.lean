import OMAReductions.R_oeis_a000961_R2
import Mathlib

/-!
# Step R2.H2 reduced to the surviving reciprocal-mass region

Write, for a nonempty set `T` of odd primes,
  `n = prod r`, `a = prod (r-1)`, `s = sum_r prod_{q != r} q`,
  `b = a + s`, `gap = (b / n + 1) * n - b`, `p = ((n - a) / gap).toNat`.

H1 keeps the R2.H2 exclusion in the region where the reciprocal mass is at
least `9/5`, i.e. `9 n <= 5 s + 4 a`.  H2 is the arithmetic fact `n <= b`
(the normalized mass `E(T) = b / n` is at least one).  From those two we
recover the full step R2.H2: outside the surviving region one has
`5 s + 4 a < 9 n`, hence `n <= b < 2 n`, so `b / n = 1`,
`gap = 2 n - b` and `n - a < 5 gap`; therefore `p <= 4`, while every
`r in T` is an odd prime, so `r < p` forces `p >= 4`; hence `p = 4`, which
is not prime.  This is the split of R2.H2 used by the R3 reduction (open PR #163421),
isolated here at the step level with the mass bound `n <= b` as the only
auxiliary arithmetic input.
-/

namespace OMA.R_oeis_a000961_R2_H2_R1
open Finset

def H1 : Prop := ∀ T : Finset ℕ, T.Nonempty → (∀ r ∈ T, r.Prime ∧ Odd r) →
  let n := ∏ r ∈ T, (r : ℤ)
  let a := ∏ r ∈ T, ((r : ℤ) - 1)
  let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
  let gap := (b / n + 1) * n - b
  let p := ((n - a) / gap).toNat
  let t := ((insert p T).filter fun q => q % 4 = 3).card
  9 * n ≤ 5 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) + 4 * a →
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
  · intro hgap hlt hjac hp
    exact h1 T hTne hall hcase hgap hlt hjac hp
  · intro hgap hlt hjac hp
    have hS : 5 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) +
        4 * (∏ r ∈ T, ((r : ℤ) - 1)) < 9 * (∏ r ∈ T, (r : ℤ)) := by omega
    have hp4 : (let n := ∏ r ∈ T, (r : ℤ)
        let a := ∏ r ∈ T, ((r : ℤ) - 1)
        let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
        let gap := (b / n + 1) * n - b
        ((n - a) / gap).toNat) ≤ 4 := q_le_four T hTne hall (h2 T hTne hall) hS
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

lemma ediv_no_carry (m : ℤ) (B' n' Δ' : ℤ) (hm : 0 < m) (hn : 0 < n')
    (h0 : 0 ≤ Δ') (hlt : Δ' < n')
    (hnc : m * (B' % n') + Δ' < m * n') :
    (m * B' + Δ') / (m * n') = B' / n' := by
  have hb : n' * (B' / n') + B' % n' = B' := Int.mul_ediv_add_emod B' n'
  have hr0 : 0 ≤ B' % n' := Int.emod_nonneg B' hn.ne'
  have hrl : B' % n' < n' := Int.emod_lt_of_pos B' hn
  rw [Int.ediv_eq_iff_of_pos (by positivity)]
  constructor <;> nlinarith [hb, hr0, hrl, hnc, h0, hlt]

lemma ediv_carry (m : ℤ) (B' n' Δ' : ℤ) (hm : 0 < m) (hn : 0 < n')
    (h0 : 0 ≤ Δ') (hlt : Δ' < n')
    (hc : m * n' ≤ m * (B' % n') + Δ') :
    (m * B' + Δ') / (m * n') = B' / n' + 1 := by
  have hb : n' * (B' / n') + B' % n' = B' := Int.mul_ediv_add_emod B' n'
  have hr0 : 0 ≤ B' % n' := Int.emod_nonneg B' hn.ne'
  have hrl : B' % n' < n' := Int.emod_lt_of_pos B' hn
  rw [Int.ediv_eq_iff_of_pos (by positivity)]
  constructor <;> nlinarith [hb, hr0, hrl, hc, h0, hlt]

/-- Carry case: if adding the largest prime increases the integer quotient
`B / N` of `B'/N'` by one, then the candidate quotient `(N-A)/G` is at most
`max T = m`. -/
lemma carry_ineq (T' : Finset ℕ) (m : ℕ) (hm : m ∉ T')
    (h3 : ∀ r ∈ T', 3 ≤ r) (hm3 : 3 ≤ m) :
    let N' := ∏ r ∈ T', (r : ℤ)
    let A' := ∏ r ∈ T', ((r : ℤ) - 1)
    let B' := A' + ∑ r ∈ T', ∏ q ∈ T'.erase r, (q : ℤ)
    let G' := (B' / N' + 1) * N' - B'
    let N := ∏ r ∈ insert m T', (r : ℤ)
    let A := ∏ r ∈ insert m T', ((r : ℤ) - 1)
    let B := A + ∑ r ∈ insert m T', ∏ q ∈ (insert m T').erase r, (q : ℤ)
    let G := (B / N + 1) * N - B
    B / N = B' / N' + 1 → N - A < (m : ℤ) * G := by
  dsimp only
  set N' : ℤ := ∏ r ∈ T', (r : ℤ) with hN'
  set A' : ℤ := ∏ r ∈ T', ((r : ℤ) - 1) with hA'
  set S' : ℤ := ∑ r ∈ T', ∏ q ∈ T'.erase r, (q : ℤ) with hS'
  set B' : ℤ := A' + S' with hB'
  set G' : ℤ := (B' / N' + 1) * N' - B' with hG'
  set N : ℤ := ∏ r ∈ insert m T', (r : ℤ) with hN
  set A : ℤ := ∏ r ∈ insert m T', ((r : ℤ) - 1) with hA
  set S : ℤ := ∑ r ∈ insert m T', ∏ q ∈ (insert m T').erase r, (q : ℤ) with hS
  set B : ℤ := A + S with hB
  set G : ℤ := (B / N + 1) * N - B with hG
  intro hcarry
  have hN'pos : 0 < N' := by
    rw [hN']
    apply Finset.prod_pos
    intro r hr
    have h : (0 : ℤ) < (r : ℤ) := by
      have hh : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3 r hr
      linarith
    exact h
  have hA'pos : 0 < A' := by
    rw [hA']
    apply Finset.prod_pos
    intro r hr
    have hh : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3 r hr
    linarith
  have hNmul : N = (m : ℤ) * N' := by
    rw [hN, Finset.prod_insert hm, ← hN']
  have hAmul : A = ((m : ℤ) - 1) * A' := by
    rw [hA, Finset.prod_insert (f := fun r : ℕ => ((r : ℤ) - 1)) hm, ← hA']
  have hSsum : S = N' + (m : ℤ) * S' := by
    rw [hS, OMA.R_oeis_a000961_R2.deletion_sum_insert T' m hm, ← hN', ← hS']
  have hBrew : B = (m : ℤ) * B' + (N' - A') := by
    rw [hB, hB']
    nlinarith [hSsum, hAmul]
  have hb' : N' * (B' / N') + B' % N' = B' := Int.mul_ediv_add_emod B' N'
  have hG'eq : G' = N' - B' % N' := by
    rw [hG']
    linarith
  have hmodlt : B' % N' < N' := Int.emod_lt_of_pos B' hN'pos
  have hG'nonneg : 0 ≤ G' := by
    rw [hG'eq]
    linarith
  have hGformula : G = (m : ℤ) * G' + ((m : ℤ) - 1) * N' + A' := by
    rw [hG, hG', hcarry, hNmul, hBrew]
    ring
  have hm0 : (0 : ℤ) < (m : ℤ) := by
    have h := hm3
    omega
  have hm3' : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm3
  have hkey : (m : ℤ) * G - (N - A) =
      (m : ℤ) * (m : ℤ) * G' + ((m : ℤ) * ((m : ℤ) - 2)) * N' + (2 * (m : ℤ) - 1) * A' := by
    rw [hNmul, hAmul, hGformula]
    ring
  have h1 : 0 ≤ (m : ℤ) * (m : ℤ) * G' :=
    mul_nonneg (mul_nonneg hm0.le hm0.le) hG'nonneg
  have h2 : 0 ≤ (m : ℤ) * ((m : ℤ) - 2) * N' :=
    mul_nonneg (mul_nonneg hm0.le (by linarith : (0 : ℤ) ≤ (m : ℤ) - 2)) hN'pos.le
  have h3 : 0 < (2 * (m : ℤ) - 1) * A' :=
    mul_pos (by linarith : (0 : ℤ) < 2 * (m : ℤ) - 1) hA'pos
  linarith [hkey, h1, h2, h3]

/-- Instantiation: in the carry case the candidate quotient is at most `m`. -/
theorem carry_le (T T' : Finset ℕ) (m : ℕ) (hins : insert m T' = T) (hmT' : m ∉ T')
    (h3T' : ∀ r ∈ T', 3 ≤ r) (hm3 : 3 ≤ m)
    (hall : ∀ r ∈ T, r.Prime ∧ Odd r)
    (hcarry : let N' := ∏ r ∈ T', (r : ℤ)
              let A' := ∏ r ∈ T', ((r : ℤ) - 1)
              let B' := A' + ∑ r ∈ T', ∏ q ∈ T'.erase r, (q : ℤ)
              let N := ∏ r ∈ T, (r : ℤ)
              let A := ∏ r ∈ T, ((r : ℤ) - 1)
              let B := A + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
              B / N = B' / N' + 1) :
    (let n := ∏ r ∈ T, (r : ℤ)
     let a := ∏ r ∈ T, ((r : ℤ) - 1)
     let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
     let gap := (b / n + 1) * n - b
     ((n - a) / gap).toNat) ≤ m := by
  have hle := carry_ineq T' m hmT' h3T' hm3
  have hc : (let N' := ∏ r ∈ T', (r : ℤ)
             let A' := ∏ r ∈ T', ((r : ℤ) - 1)
             let B' := A' + ∑ r ∈ T', ∏ q ∈ T'.erase r, (q : ℤ)
             let N := ∏ r ∈ insert m T', (r : ℤ)
             let A := ∏ r ∈ insert m T', ((r : ℤ) - 1)
             let B := A + ∑ r ∈ insert m T', ∏ q ∈ (insert m T').erase r, (q : ℤ)
             B / N = B' / N' + 1) := by
    simpa only [hins] using hcarry
  have hres := hle hc
  rw [hins] at hres
  dsimp only
  set n : ℤ := ∏ r ∈ T, (r : ℤ) with hn
  set a : ℤ := ∏ r ∈ T, ((r : ℤ) - 1) with ha
  set s : ℤ := ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) with hs
  set gap : ℤ := ((a + s) / n + 1) * n - (a + s) with hg
  have h3T : ∀ r ∈ T, 3 ≤ r := three_le T hall
  have hnpos : 0 < n := by
    rw [hn]
    apply Finset.prod_pos
    intro r hr
    have h : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3T r hr
    linarith
  have hTne : T.Nonempty := by
    rw [← hins]
    exact ⟨m, mem_insert_self m T'⟩
  have halt : a < n := by
    rw [ha, hn]
    exact a_lt_n T hTne h3T
  have hb : n * ((a + s) / n) + (a + s) % n = a + s := Int.mul_ediv_add_emod (a + s) n
  have hmod : (a + s) % n < n := Int.emod_lt_of_pos _ hnpos
  have hgap : 0 < gap := by
    have heq : gap = n - (a + s) % n := by
      rw [hg]
      linarith
    rw [heq]
    have hnn : 0 ≤ (a + s) % n := Int.emod_nonneg _ hnpos.ne'
    linarith
  have hres' : n - a < (m : ℤ) * gap := hres
  have hlt : (n - a) / gap < (m : ℤ) := by
    rw [Int.ediv_lt_iff_lt_mul hgap]
    exact hres'
  have h0 : 0 ≤ (n - a) / gap := Int.ediv_nonneg (by linarith) hgap.le
  omega

end OMA.R_oeis_a000961_R2_H2_R1
