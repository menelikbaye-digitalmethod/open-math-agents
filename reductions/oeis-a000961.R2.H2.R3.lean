import OMAReductions.R_oeis_a000961_R2
import Mathlib

/-!
# Step R2.H2: the mass quotient `q = b / n` case split of the surviving region

For a nonempty set `T` of odd primes write
`n = prod r`, `a = prod (r-1)`, `s = sum_r prod_{q != r} q`, `b = a + s`,
`gap = (b / n + 1) * n - b`, `p = ((n - a) / gap).toNat`,
`q = b / n`.

The mass bound `n <= b` (proved here, `b_ge_n`, so no hypothesis is spent on it)
gives `q >= 1` on the hypotheses of the step.  The remaining content is the
surviving region `9 n <= 5 s + 4 a`, cut by `q`:

* `H1` is that region with `q = 1` (i.e. `b < 2 n`).
* `H2` is that region with `q >= 2`, plus the reciprocal mass bound
  `257 n <= 100 s` derived here: completing `T` by `p` gives
  `b_S = (q+1) n_S` for `S = insert p T` (this uses `gap | n - a` but not the
  primality of `p`), so the normalized mass `E(S) = prod (1 - 1/r) + sum 1/r`
  over `S` equals `q + 1 >= 3`.  With `prod (1 - 1/r) <= exp (-(sum 1/r))` and
  `exp x >= (1 + x/2)^2` one gets `(3 - x) (1 + x/2)^2 <= 1` for
  `x = sum_S 1/r`, i.e. `x >= 2 sqrt 2`, and `x = sum_T 1/r + 1/p` with
  `p >= 4` gives `sum_T 1/r >= 257/100`.  That is the sharpened form of the
  window `prod (1 - 1/r) + sum 1/r in (1, 2)` that the parent tree uses to
  bound the support size.

Outside the region the mass bound gives `p <= 4`, contradicting `r < p` for an
odd prime `r`.
-/

namespace OMA.R_oeis_a000961_R2_H2_R3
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
  257 * n ≤ 100 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) →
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

lemma w_one_sub (y : ℝ) : 1 - y ≤ Real.exp (-y) := by
  have h := Real.add_one_le_exp (-y)
  linarith

lemma w_exp_sq (x : ℝ) (hx : 0 ≤ x) : (1 + x/2)^2 ≤ Real.exp x := by
  have h2 : 1 + x/2 ≤ Real.exp (x/2) := by
    have := Real.add_one_le_exp (x/2); linarith
  have hpos : (0:ℝ) ≤ 1 + x/2 := by linarith
  have hmul : (1 + x/2) * (1 + x/2) ≤ Real.exp (x/2) * Real.exp (x/2) :=
    mul_le_mul h2 h2 hpos (le_of_lt (Real.exp_pos _))
  have hexp : Real.exp (x/2) * Real.exp (x/2) = Real.exp x := by
    rw [← Real.exp_add]; ring_nf
  calc (1 + x/2)^2 = (1 + x/2) * (1 + x/2) := by ring
    _ ≤ Real.exp x := by rw [← hexp]; exact hmul

lemma w_prod_window (U : Finset ℕ) (h3 : ∀ r ∈ U, 3 ≤ r) :
    (∏ r ∈ U, (1 - (1:ℝ)/(r:ℝ))) ≤ Real.exp (-(∑ r ∈ U, 1/(r:ℝ))) := by
  have hexp : (∏ r ∈ U, Real.exp (-(1/(r:ℝ)))) = Real.exp (-(∑ r ∈ U, 1/(r:ℝ))) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.sum_neg_distrib]
  rw [← hexp]
  apply Finset.prod_le_prod
  · intro r hr
    have h : (3:ℝ) ≤ (r:ℝ) := by exact_mod_cast h3 r hr
    have hr' : (0:ℝ) < (r:ℝ) := by linarith
    have h1 : (1:ℝ)/(r:ℝ) ≤ 1 := by
      rw [div_le_one hr']; linarith
    linarith
  · intro r hr
    exact w_one_sub (1/(r:ℝ))

lemma w_poly_step (x : ℝ) (hx0 : 0 ≤ x) (hx3 : x < 3)
    (h : (3 - x) * (1 + x/2)^2 ≤ 1) : 282/100 ≤ x := by
  have hpoly : 8 + 8*x - x^2 - x^3 ≤ 0 := by nlinarith [h]
  have hfac : 0 ≤ (x + 1) * (x^2 - 8) := by nlinarith [hpoly]
  have hx1 : (0:ℝ) < x + 1 := by linarith
  have h8 : 8 ≤ x^2 := by nlinarith [hfac, hx1]
  nlinarith [h8, sq_nonneg (x - 282/100)]

lemma w_window (U : Finset ℕ) (h3 : ∀ r ∈ U, 3 ≤ r) (k : ℝ) (hk : 3 ≤ k)
    (hE : (∏ r ∈ U, ((r:ℝ)-1)) + (∑ r ∈ U, ∏ q ∈ U.erase r, (q:ℝ))
            = k * (∏ r ∈ U, (r:ℝ))) :
    282/100 ≤ (∑ r ∈ U, 1/(r:ℝ)) := by
  have hr3 : ∀ r ∈ U, (3:ℝ) ≤ (r:ℝ) := fun r hr => by exact_mod_cast h3 r hr
  have hNpos : 0 < ∏ r ∈ U, (r:ℝ) := by
    apply Finset.prod_pos
    intro r hr; linarith [hr3 r hr]
  set N : ℝ := ∏ r ∈ U, (r:ℝ) with hNm
  set A : ℝ := ∏ r ∈ U, ((r:ℝ)-1) with hAm
  set S : ℝ := ∑ r ∈ U, ∏ q ∈ U.erase r, (q:ℝ) with hSm
  set x : ℝ := ∑ r ∈ U, 1/(r:ℝ) with hxm
  have hx0 : 0 ≤ x := by
    rw [hxm]
    apply Finset.sum_nonneg
    intro r hr; positivity
  have key : ∀ r ∈ U, (∏ q ∈ U.erase r, (q:ℝ)) = N / (r:ℝ) := by
    intro r hr
    rw [hNm, eq_div_iff (by linarith [hr3 r hr] : ((r:ℝ)) ≠ 0)]
    exact Finset.prod_erase_mul U (fun z => (z:ℝ)) hr
  have hSN : S = x * N := by
    rw [hSm, hxm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r hr
    rw [key r hr]
    field_simp
  have hAN : A = (∏ r ∈ U, (1 - 1/(r:ℝ))) * N := by
    rw [hAm, hNm, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r hr
    have hr' : ((r:ℝ)) ≠ 0 := by linarith [hr3 r hr]
    field_simp
  have hxN : S / N = x := by rw [hSN]; field_simp
  have hPN : A / N = ∏ r ∈ U, (1 - 1/(r:ℝ)) := by rw [hAN]; field_simp
  have hsum : A / N + x = k := by
    have h2 : A / N + S / N = k := by
      rw [← add_div, hE]; field_simp
    linarith [h2, hxN]
  have hPexp : A / N ≤ Real.exp (-x) := by
    rw [hPN]; exact w_prod_window U h3
  have h3x : (3:ℝ) ≤ Real.exp (-x) + x := by linarith
  have hexp_le : Real.exp (-x) ≤ 1/(1 + x/2)^2 := by
    have h2 := w_exp_sq x hx0
    have h2pos : 0 < (1 + x/2)^2 := by
      have h1 : (0:ℝ) < 1 + x/2 := by linarith
      positivity
    rw [Real.exp_neg]
    simpa [one_div] using one_div_le_one_div_of_le h2pos h2
  by_cases hge : (3:ℝ) ≤ x
  · linarith
  · apply w_poly_step x hx0 (by linarith)
    have h1 : (3:ℝ) - x ≤ 1/(1 + x/2)^2 := by linarith
    have h2 : (0:ℝ) < (1 + x/2)^2 := by
      have h0 : (0:ℝ) < 1 + x/2 := by linarith
      positivity
    calc (3 - x) * (1 + x/2)^2 ≤ (1/(1 + x/2)^2) * (1 + x/2)^2 := by
          apply mul_le_mul_of_nonneg_right h1 (le_of_lt h2)
      _ = 1 := by field_simp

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
      -- the reciprocal mass bound that H2 asks for
      have h3 : ∀ r ∈ T, 3 ≤ r := three_le T hall
      set N : ℤ := ∏ r ∈ T, (r : ℤ) with hNm
      set A : ℤ := ∏ r ∈ T, ((r : ℤ) - 1) with hAm
      set Sx : ℤ := ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) with hSm
      set B : ℤ := A + Sx with hBm
      set G : ℤ := (B / N + 1) * N - B with hGm
      set P : ℕ := ((N - A) / G).toNat with hPm
      have hNpos : 0 < N := by
        rw [hNm]
        apply Finset.prod_pos
        intro r hr
        have h : (3:ℤ) ≤ (r:ℤ) := by exact_mod_cast h3 r hr
        linarith
      have hApos : 0 < A := by
        rw [hAm]
        apply Finset.prod_pos
        intro r hr
        have h : (3:ℤ) ≤ (r:ℤ) := by exact_mod_cast h3 r hr
        linarith
      have hAN : A < N := by rw [hAm, hNm]; exact a_lt_n T hTne h3
      have hNA : 0 ≤ N - A := by linarith
      have hBP : B = A + Sx := hBm
      obtain ⟨r0, hr0⟩ := hTne
      have hTne' : T.Nonempty := ⟨r0, hr0⟩
      have h3r0 : 3 ≤ r0 := h3 r0 hr0
      have hPlt : r0 < P := hlt r0 hr0
      have hP4 : 4 ≤ P := by omega
      have hPT : P ∉ T := by
        intro hmem
        have := hlt P hmem
        rw [hPm] at *
        omega
      -- gap is positive
      have hGpos : 0 < G := by
        have hb : B = N * (B / N) + B % N := (Int.mul_ediv_add_emod B N).symm
        have hlt : B % N < N := Int.emod_lt_of_pos B hNpos
        have hnn : 0 ≤ B % N := Int.emod_nonneg B hNpos.ne'
        rw [hGm]; linarith
      have hPc : (P : ℤ) = (N - A) / G := by
        rw [hPm, Int.toNat_of_nonneg (Int.ediv_nonneg hNA hGpos.le)]
      have hgapP : (P : ℤ) * G = N - A := by
        rw [hPc, Int.ediv_mul_cancel hgap]
      have h3S : ∀ r ∈ insert P T, 3 ≤ r := by
        intro r hr
        rcases mem_insert.mp hr with rfl | hrT
        · omega
        · exact h3 r hrT
      have hprodN : (∏ r ∈ insert P T, (r : ℤ)) = (P : ℤ) * N := by
        rw [hNm, prod_insert hPT]
      have hprodA : (∏ r ∈ insert P T, ((r : ℤ) - 1)) = ((P : ℤ) - 1) * A := by
        rw [hAm, prod_insert hPT]
      have hsumS : (∑ r ∈ insert P T, ∏ q ∈ (insert P T).erase r, (q : ℤ)) =
          N + (P : ℤ) * Sx := by
        rw [hNm, hSm, deletion_sum_insert T P hPT]
      have hidZ : (∏ r ∈ insert P T, ((r : ℤ) - 1)) +
            (∑ r ∈ insert P T, ∏ q ∈ (insert P T).erase r, (q : ℤ)) =
          ((B / N) + 1) * (∏ r ∈ insert P T, (r : ℤ)) := by
        rw [hprodA, hsumS, hprodN]
        have hG1 : (B / N + 1) * N = G + B := by rw [hGm]; ring
        have he : (B / N + 1) * ((P:ℤ) * N) = (P:ℤ) * ((B / N + 1) * N) := by ring
        rw [he, hG1, hBP]
        nlinarith [hgapP]
      have hidR : (∏ r ∈ insert P T, ((r : ℝ) - 1)) +
            (∑ r ∈ insert P T, ∏ q ∈ (insert P T).erase r, (q : ℝ)) =
          (((B / N) : ℤ) + 1 : ℝ) * (∏ r ∈ insert P T, (r : ℝ)) := by
        have h := congrArg (fun z : ℤ => (z : ℝ)) hidZ
        push_cast at h ⊢
        exact h
      have hk3 : (3:ℝ) ≤ (((B / N) : ℤ) + 1 : ℝ) := by
        have hQ : 2 ≤ B / N := by
          rw [Int.le_ediv_iff_mul_le hNpos]
          linarith
        have hQ' : (2:ℝ) ≤ ((B / N : ℤ) : ℝ) := by exact_mod_cast hQ
        push_cast
        linarith
      have hwin := w_window (insert P T) h3S (((B / N : ℤ) + 1 : ℝ)) hk3 hidR
      have hP4R : (4:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP4
      -- sum over the inserted set splits
      have hsplit : (∑ r ∈ insert P T, 1/(r:ℝ)) = 1/(P:ℝ) + ∑ r ∈ T, 1/(r:ℝ) := by
        rw [sum_insert hPT]
      have hinv : 1/(P:ℝ) ≤ 1/4 := by
        have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) hP4R
        simpa using this
      -- identify the sum over T with Sx / N
      have hTcast : (∑ r ∈ T, 1/(r:ℝ)) = (Sx:ℝ) / (N:ℝ) := by
        rw [hSm, hNm]
        push_cast
        have key : ∀ r ∈ T, (∏ x ∈ T.erase r, (x:ℝ)) = (∏ x ∈ T, (x:ℝ)) / (r:ℝ) := by
          intro r hr
          have hr3 : (3:ℝ) ≤ (r:ℝ) := by exact_mod_cast h3 r hr
          rw [eq_div_iff (by linarith : ((r:ℝ)) ≠ 0)]
          exact Finset.prod_erase_mul T (fun z => (z:ℝ)) hr
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro r hr
        rw [key r hr]
        have hr0 : ((r:ℝ)) ≠ 0 := by
          have h := h3 r hr; positivity
        have hN0 : (∏ x ∈ T, (x:ℝ)) ≠ 0 := by
          apply Finset.prod_ne_zero_iff.mpr
          intro x hx
          have h := h3 x hx; positivity
        field_simp
      have hfinal : 257 * N ≤ 100 * Sx := by
        have hTsum : (257:ℝ)/100 ≤ (Sx:ℝ)/(N:ℝ) := by
          rw [← hTcast]
          rw [hsplit] at hwin
          linarith
        have hNposR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hNpos
        have h2 : (257:ℝ)/100 * (N:ℝ) ≤ (Sx:ℝ) := by
          rw [le_div_iff₀ hNposR] at hTsum
          linarith
        have h3' : (257:ℝ) * (N:ℝ) ≤ 100 * (Sx:ℝ) := by linarith
        exact_mod_cast h3'
      exact h2 T hTne' hall hcase (by linarith) hfinal hgap hlt hjac hp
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

end OMA.R_oeis_a000961_R2_H2_R3
