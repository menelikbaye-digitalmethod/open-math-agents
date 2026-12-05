import OMAStatements.S_mo_89219
import Mathlib

/-!
# Exact moment and coefficient tests for iterated minimax integrals

For the decreasing half-step h(x)=(1-x)^c, the moments of its iterates
obey an integer binomial transform starting from 1/(k+1). Dynamic programming
evaluates every needed rational moment exactly. The alternate integer-polynomial
description clears the monomial integration denominators and permits modular
certificates excluding equality. The binary case has a direct proof by concavity of an iterate on a fixed
interval. The remaining weak order inequality concerns branching factors
of at least four. For each such arity, a fixed system of real polynomial
inequalities suffices for every depth. Exact interval arithmetic certifies
the ternary case. The arithmetic nonvanishing test applies at every arity.
-/

namespace OMA.R_mo_89219_R1
open Polynomial OMA.S_mo_89219

/-- For branching factor k+1 at least four, either exhibit the three interval
bounds below or prove weak concavity of the rational binomial moments. -/
def H1 : Prop := ∀ (k : ℕ), 3 ≤ k → (let c := k+1
    let U := fun z : ℝ => 1-(1-z^c)^c
    let S := fun w z : ℝ => (c:ℝ)*w^k*((U (U z))^c-2*(U z)^c+z^c) - (U (U z)-2*U z+z)
    ∃ r a b t γ β : ℝ, 0<r ∧ r^c=1-r ∧ r≤a ∧ a≤b ∧ b≤t ∧ t<1 ∧ 0<γ ∧ 0<β ∧
      (∀ w ∈ Set.Icc r 1, ∀ z ∈ Set.Icc r t, 0 ≤ S w z) ∧
      (∀ w ∈ Set.Icc r 1, ∀ z ∈ Set.Icc a b, γ ≤ S w z) ∧
      (∀ w ∈ Set.Icc r 1, ∀ z ∈ Set.Icc t 1, -β ≤ S w z) ∧
      β*(1-U^[3] t) < γ*(U^[3] b-U^[3] a)) ∨
  (let c := k+1
  ∀ M : ℕ → ℕ → ℚ,
  (∀ k, M 0 k = 1 / ((k:ℚ)+1)) →
  (∀ m k, M (m+1) k = ∑ j ∈ Finset.range (c*k+1),
    (-1:ℚ)^j * (Nat.choose (c*k) j : ℚ) * M m j) →
  ∀ n : ℕ, 1 ≤ n → 0 ≤ 2*M (2*(n+1)) 1-M (2*n) 1-M (2*(n+2)) 1)

/-- The cleared integer numerator of the central difference never vanishes. -/
def H2 : Prop := ∀ c n : ℕ, 2 ≤ c → 1 ≤ n →
  let T := fun p : Polynomial ℤ => (1-(1-p)^c)^c
  let P := T^[n+1] X + T^[n+1] X - T^[n] X - T^[n+2] X
  let S := Finset.range (P.natDegree+1)
  (∑ j ∈ S, P.coeff j * ∏ i ∈ S.erase j, ((i:ℤ)+1)) ≠ 0

/-- Binary and ternary branching satisfy strict concavity at every positive
depth. The same conclusion holds at any arity admitting three interval
bounds for the polynomial score and a length comparison at depth three. -/
def H3 : Prop := ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → (k≤2 ∨ (let c := k+1
    let U := fun z : ℝ => 1-(1-z^c)^c
    let S := fun w z : ℝ => (c:ℝ)*w^k*((U (U z))^c-2*(U z)^c+z^c) - (U (U z)-2*U z+z)
    ∃ r a b t γ β : ℝ, 0<r ∧ r^c=1-r ∧ r≤a ∧ a≤b ∧ b≤t ∧ t<1 ∧ 0<γ ∧ 0<β ∧
      (∀ w ∈ Set.Icc r 1, ∀ z ∈ Set.Icc r t, 0 ≤ S w z) ∧
      (∀ w ∈ Set.Icc r 1, ∀ z ∈ Set.Icc a b, γ ≤ S w z) ∧
      (∀ w ∈ Set.Icc r 1, ∀ z ∈ Set.Icc t 1, -β ≤ S w z) ∧
      β*(1-U^[3] t) < γ*(U^[3] b-U^[3] a))) →
  integralValue (k+1) (n+2)-integralValue (k+1) (n+1) <
    integralValue (k+1) (n+1)-integralValue (k+1) n

theorem prime_witness (P : Polynomial ℤ) (p j : ℕ) [Fact p.Prime]
    (hj : j ∈ (Finset.range (P.natDegree+1))) (hz : (j:ZMod p)+1=0)
    (hn : ∀ i ∈ ((Finset.range (P.natDegree+1))).erase j, (i:ZMod p)+1 ≠ 0) (hc : (P.coeff j : ZMod p) ≠ 0) :
    (∑ j ∈ Finset.range (P.natDegree+1), P.coeff j * ∏ i ∈ (Finset.range (P.natDegree+1)).erase j, ((i:ℤ)+1)) ≠ 0 := by
  intro he
  have h := congrArg (Int.castRingHom (ZMod p)) he
  simp only [map_sum,map_mul,map_prod,map_add,map_one,map_natCast,map_zero] at h
  rw [Finset.sum_eq_single_of_mem j hj] at h
  · exact (mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr hn)) h
  · intro i hi hij
    have hj' : j ∈ ((Finset.range (P.natDegree+1))).erase i := Finset.mem_erase.mpr ⟨Ne.symm hij,hj⟩
    rw [Finset.prod_eq_zero (f := fun k : ℕ => (k:ZMod p)+1) hj' hz,mul_zero]

-- The arithmetic reduction also supplies two strict bounds for the binary tree.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem comparison_and_binary_bounds :
    (H1 → H2 → H3 → type_of% @OMA.S_mo_89219.main) ∧
    (1:ℝ)/130 < 2*integralValue 2 2 - integralValue 2 1 - integralValue 2 3 ∧
    (1:ℝ)/151 < 2*integralValue 2 3 - integralValue 2 2 - integralValue 2 4 := by
  let moment (c m : ℕ) : ℕ → ℚ := Nat.rec
    (fun k : ℕ => 1 / ((k:ℚ)+1))
    (fun _ prev k => ∑ j ∈ Finset.range (c*k+1),
      (-1:ℚ)^j * (Nat.choose (c*k) j : ℚ) * prev j) m

  let halfStep (c : ℕ) (x : ℝ) := (1-x)^c

  have half_cont (c m : ℕ) : Continuous ((halfStep c)^[m]) := by
    apply Continuous.iterate
    unfold halfStep
    fun_prop

  have binomial_sub (y : ℝ) (d : ℕ) : (1-y)^d =
      ∑ j ∈ Finset.range (d+1), ((-1:ℝ)^j * (d.choose j:ℝ)) * y^j := by
    rw [show 1-y = -y+1 by ring, add_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [← neg_one_mul y, mul_pow]
    simp only [one_pow, mul_one]
    ring

  have moment_eq (c m k : ℕ) : (Rat.cast (moment c m k) : ℝ) =
      ∫ x in (0:ℝ)..1, (((halfStep c)^[m]) x)^k := by
    induction m generalizing k with
    | zero =>
      simp [moment,integral_pow]
    | succ m ih =>
      change ((∑ j ∈ Finset.range (c*k+1), (-1:ℚ)^j * (Nat.choose (c*k) j:ℚ) * moment c m j : ℚ):ℝ) = _
      push_cast
      have expand (x : ℝ) : ((halfStep c)^[m+1] x)^k =
          ∑ j ∈ Finset.range (c*k+1), ((-1:ℝ)^j * ((c*k).choose j:ℝ)) * ((halfStep c)^[m] x)^j := by
        rw [Function.iterate_succ_apply']
        change ((1-(halfStep c)^[m] x)^c)^k = _
        rw [← pow_mul,binomial_sub]
      simp_rw [expand]
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j _
        rw [intervalIntegral.integral_const_mul,← ih]
      · intro j _
        exact (((half_cont c m).pow j).const_mul _).intervalIntegrable _ _

  have minimax_eq (c n : ℕ) : integralValue c n = (Rat.cast (moment c (2*n) 1) : ℝ) := by
    rw [moment_eq,integralValue,distribution,Function.iterate_mul]
    simp only [pow_one]
    rfl
  let row (c d : ℕ) : ℕ → Array ℚ := Nat.rec
    (fun k => Array.ofFn (fun j : Fin (k+1) => 1 / ((j.val:ℚ)+1)))
    (fun _ rows k =>
      let prev := rows (c*k)
      Array.ofFn (fun j : Fin (k+1) => ∑ i ∈ Finset.range (c*j.val+1),
        (-1:ℚ)^i * (((c*j.val).descFactorial i / i.factorial : ℕ):ℚ) * prev[i]!)) d

  have lookup_row (c d k j : ℕ) (hj : j ≤ k) : (row c d k)[j]! = moment c d j := by
    induction d generalizing k j with
    | zero => simp [row,moment,show j < k+1 by omega]
    | succ d ih =>
      simp [row,show j < k+1 by omega,moment,-one_div]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ c*j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      change (-1:ℚ)^i * (((c*j).descFactorial i / i.factorial : ℕ):ℚ) * (row c d (c*k))[i]! =
        (-1:ℚ)^i * ((c*j).choose i : ℚ) * moment c d i
      rw [ih _ _ (hi'.trans (Nat.mul_le_mul_left c hj)),Nat.choose_eq_descFactorial_div_factorial]

  let gap (c n : ℕ) : ℚ :=
    2 * (row c (2*(n+1)) 1)[1]! - (row c (2*n) 1)[1]! - (row c (2*(n+2)) 1)[1]!

  have gap_eq (c n : ℕ) : (Rat.cast (gap c n) : ℝ) =
      2 * OMA.S_mo_89219.integralValue c (n+1) - OMA.S_mo_89219.integralValue c n -
      OMA.S_mo_89219.integralValue c (n+2) := by
    simp [gap,lookup_row,minimax_eq]
  let iterPoly (c n : ℕ) := (fun p : Polynomial ℤ => (1-(1-p)^c)^c)^[n] X
  let diffPoly (c n : ℕ) : Polynomial ℤ :=
    iterPoly c (n+1) + iterPoly c (n+1) - iterPoly c n - iterPoly c (n+2)

  have eval_iter (c n : ℕ) (x : ℝ) : (iterPoly c n).eval₂ (Int.castRingHom ℝ) x =
      distribution c n x := by
    induction n with
    | zero => simp [iterPoly,distribution]
    | succ n ih =>
      rw [show iterPoly c (n+1) = (1-(1-iterPoly c n)^c)^c by apply Function.iterate_succ_apply']
      simp only [Polynomial.eval₂_pow,Polynomial.eval₂_sub,Polynomial.eval₂_one,ih,
        distribution,Function.iterate_succ_apply']

  let indices (P : Polynomial ℤ) := Finset.range (P.natDegree+1)

  let numerator (P : Polynomial ℤ) : ℤ :=
    ∑ j ∈ indices P, P.coeff j * ∏ i ∈ (indices P).erase j, ((i:ℤ)+1)
  let denominator (P : Polynomial ℤ) : ℤ :=
    ∏ i ∈ indices P, ((i:ℤ)+1)

  have denominator_pos (P : Polynomial ℤ) : 0 < denominator P :=
    Finset.prod_pos (fun _ _ => by positivity)

  have integral_numerator (P : Polynomial ℤ) :
      (∫ x in (0:ℝ)..1, P.eval₂ (Int.castRingHom ℝ) x) * (denominator P : ℝ) =
        (numerator P : ℝ) := by
    simp_rw [Polynomial.eval₂_eq_sum_range]
    rw [intervalIntegral.integral_finsetSum]
    · unfold numerator
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul,integral_pow]
      have prod_eq := Finset.mul_prod_erase (indices P) (fun i => (i:ℤ)+1) (a := j) hj
      change _ * ((∏ i ∈ indices P, ((i:ℤ)+1) : ℤ) : ℝ) = _
      rw [← prod_eq]
      push_cast
      simp only [one_pow,zero_pow (Nat.succ_ne_zero j),sub_zero ]
      field_simp
      rfl
    · intro j _
      exact ((continuous_id.pow j).const_mul _).intervalIntegrable _ _

  have integrated_diff (c n : ℕ) :
      (∫ x in (0:ℝ)..1, (diffPoly c n).eval₂ (Int.castRingHom ℝ) x) =
      2*integralValue c (n+1)-integralValue c n-integralValue c (n+2) := by
    have hi (k : ℕ) : Continuous (distribution c k) := by
      apply Continuous.iterate
      fun_prop
    simp only [diffPoly,Polynomial.eval₂_sub,Polynomial.eval₂_add,eval_iter,integralValue]
    rw [intervalIntegral.integral_sub,intervalIntegral.integral_sub,intervalIntegral.integral_add]
    · ring
    all_goals apply Continuous.intervalIntegrable
    all_goals first | exact hi _ | exact (hi _).add (hi _) | exact ((hi _).add (hi _)).sub (hi _)


  constructor
  · intro hweak hneq binary c n hc hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c≠0)
    by_cases small : k≤2
    · exact binary k n (by omega) hn (Or.inl small)
    rcases hweak k (by omega) with cert|weak
    · exact binary k n (by omega) hn (Or.inr cert)
    have hq := weak (moment (k+1)) (fun _ => rfl) (fun _ _ => rfl) n hn
    have hgr : 0 ≤ gap (k+1) n := by simpa [gap,lookup_row] using hq
    have hgap : 0 ≤ (Rat.cast (gap (k+1) n) : ℝ) := by exact_mod_cast hgr
    rw [gap_eq] at hgap
    have hnu := integral_numerator (diffPoly (k+1) n)
    rw [integrated_diff] at hnu
    have hstrict : 2*integralValue (k+1) (n+1)-integralValue (k+1) n-integralValue (k+1) (n+2) ≠ 0 := by
      intro he
      rw [he,zero_mul] at hnu
      have h0 : numerator (diffPoly (k+1) n) = 0 := by exact_mod_cast hnu.symm
      apply hneq (k+1) n hc hn
      simpa only [numerator,indices,diffPoly,iterPoly] using h0
    have hp := lt_of_le_of_ne hgap (Ne.symm hstrict)
    linarith
  · constructor
    · rw [← gap_eq 2 1]
      have bound : (1:ℚ)/130 < gap 2 1 := by
        dsimp only [gap,row]
        decide +kernel
      have cast_bound : (((1:ℚ)/130 : ℚ):ℝ) < (Rat.cast (gap 2 1) : ℝ) := by exact_mod_cast bound
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using cast_bound
    · rw [← gap_eq 2 2]
      have bound : (1:ℚ)/151 < gap 2 2 := by
        dsimp only [gap,row]
        decide +kernel
      have cast_bound : (((1:ℚ)/151 : ℚ):ℝ) < (Rat.cast (gap 2 2) : ℝ) := by exact_mod_cast bound
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using cast_bound

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_89219.main := comparison_and_binary_bounds.1

end OMA.R_mo_89219_R1
