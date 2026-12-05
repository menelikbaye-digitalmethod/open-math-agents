import OMAStatements.S_mo_478315
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.NumberTheory.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open Finset MvPolynomial

namespace OMA.S_mo_478315

private def ghostNat {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) : R :=
  ∑ d ∈ n.divisors, (d : R) * a d ^ (n / d)

private def lowerGhost {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) : R :=
  ∑ d ∈ n.properDivisors, (d : R) * a d ^ (n / d)

private theorem ghostNat_split {R : Type*} [CommRing R] (a : ℕ → R)
    {n : ℕ} (hn : n ≠ 0) :
    ghostNat a n = (n : R) * a n + lowerGhost a n := by
  rw [ghostNat, ← Nat.cons_self_properDivisors hn, sum_cons]
  simp [lowerGhost, Nat.div_self (Nat.pos_of_ne_zero hn)]

private theorem ghostNat_congr {R : Type*} [CommRing R] {a b : ℕ → R} {n : ℕ}
    (h : ∀ d ≤ n, a d = b d) : ghostNat a n = ghostNat b n := by
  exact sum_congr rfl fun d hd => by rw [h d (Nat.divisor_le hd)]

private theorem lowerGhost_congr {R : Type*} [CommRing R] {a b : ℕ → R} {n : ℕ}
    (h : ∀ d < n, a d = b d) : lowerGhost a n = lowerGhost b n := by
  exact sum_congr rfl fun d hd => by rw [h d (Nat.mem_properDivisors.mp hd).2]

private theorem cast_ordProj_dvd {R : Type*} [CommRing R] (d p : ℕ) :
    (p : R) ^ d.factorization p ∣ (d : R) := by
  simpa using map_dvd (Nat.castRingHom R) (Nat.ordProj_dvd d p)

private theorem power_congr {R : Type*} [CommRing R] {p k : ℕ} {x y : R}
    (h : (p : R) ∣ x - y) :
    (p : R) ^ (k.factorization p + 1) ∣ x ^ k - y ^ k := by
  obtain ⟨j, hj⟩ := Nat.ordProj_dvd k p
  refine (dvd_sub_pow_of_dvd_sub h (k.factorization p)).trans ?_
  have hx : (x ^ p ^ k.factorization p) ^ j = x ^ k := by rw [← pow_mul, ← hj]
  have hy : (y ^ p ^ k.factorization p) ^ j = y ^ k := by rw [← pow_mul, ← hj]
  rw [← hx, ← hy]
  exact sub_dvd_pow_sub_pow _ _ _

/-- The forward Dwork congruence for the universal Witt polynomials. -/
private theorem ghost_congruence {R : Type*} [CommRing R] (a : ℕ → R)
    {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (φ : R →+* R)
    (hφ : ∀ x, (p : R) ∣ x ^ p - φ x) :
    (p : R) ^ (p * m).factorization p ∣ ghostNat a (p * m) - φ (ghostNat a m) := by
  have hn : p * m ≠ 0 := Nat.mul_ne_zero hp.ne_zero hm
  unfold ghostNat
  rw [map_sum, ← Nat.divisors_filter_dvd_of_dvd hn (dvd_mul_left m p), sum_filter,
    ← sum_sub_distrib]
  refine Finset.dvd_sum fun d hd => ?_
  have hdvd := (Nat.mem_divisors.mp hd).1
  have hdpos := Nat.pos_of_mem_divisors hd
  split_ifs with hdm
  · obtain ⟨k, hk⟩ := hdm
    have hk0 : k ≠ 0 := by intro h; simp [h] at hk; exact hm hk
    have hnk : p * m = d * (p * k) := by rw [hk]; ac_rfl
    have hv : (p * m).factorization p = d.factorization p + (k.factorization p + 1) := by
      rw [hnk, Nat.factorization_mul hdpos.ne' (Nat.mul_ne_zero hp.ne_zero hk0),
        Nat.factorization_mul hp.ne_zero hk0]
      simp [hp.factorization_self, Nat.add_comm]
    rw [show p * m / d = p * k by rw [hnk, Nat.mul_div_cancel_left _ hdpos],
      show m / d = k by rw [hk, Nat.mul_div_cancel_left _ hdpos], map_mul, map_natCast, map_pow,
      pow_mul, ← mul_sub, hv, pow_add]
    exact mul_dvd_mul (cast_ordProj_dvd d p) (power_congr (hφ (a d)))
  · obtain ⟨k, hk⟩ := hdvd
    have hk0 : k ≠ 0 := by intro h; exact hn (by simpa only [h, mul_zero] using hk)
    have hpk : ¬ p ∣ k := by
      rintro ⟨j, hj⟩
      apply hdm
      refine ⟨j, Nat.mul_left_cancel hp.pos ?_⟩
      rw [hk, hj]
      ac_rfl
    have hv : (p * m).factorization p = d.factorization p := by
      rw [hk, Nat.factorization_mul hdpos.ne' hk0]
      simp [Nat.factorization_eq_zero_of_not_dvd hpk]
    rw [sub_zero, hv]
    exact (cast_ordProj_dvd d p).trans (dvd_mul_right _ _)

private theorem cast_dvd_of_prime_powers {R : Type*} [CommRing R] {n : ℕ}
    (hn : n ≠ 0) {x : R}
    (h : ∀ p : ℕ, p.Prime → p ∣ n → (p : R) ^ n.factorization p ∣ x) :
    (n : R) ∣ x := by
  have hprod : (n : R) = ∏ p ∈ n.primeFactors, (p : R) ^ n.factorization p := by
    have hcast := congrArg (fun k : ℕ => (k : R)) (Nat.prod_primeFactors_pow_factorization hn)
    simpa only [Nat.cast_prod, Nat.cast_pow] using hcast
  rw [hprod]
  refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_) (fun p hp => ?_)
  · have hc := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).2 hpq
    simpa using (hc.pow _ _).isCoprime.map (Int.castRingHom R)
  · exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

private def IsDworkSequence {R : Type*} [CommRing R] (φ : ℕ → R →+* R)
    (g : ℕ → R) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ m : ℕ, m ≠ 0 →
    (p : R) ^ (p * m).factorization p ∣ g (p * m) - φ p (g m)

private theorem IsDworkSequence.add {R : Type*} [CommRing R] {φ : ℕ → R →+* R}
    {a b : ℕ → R} (ha : IsDworkSequence φ a) (hb : IsDworkSequence φ b) :
    IsDworkSequence φ (fun n => a n + b n) := by
  intro p hp m hm
  rw [map_add, add_sub_add_comm]
  exact dvd_add (ha p hp m hm) (hb p hp m hm)

private theorem IsDworkSequence.mul {R : Type*} [CommRing R] {φ : ℕ → R →+* R}
    {a b : ℕ → R} (ha : IsDworkSequence φ a) (hb : IsDworkSequence φ b) :
    IsDworkSequence φ (fun n => a n * b n) := by
  intro p hp m hm
  rw [map_mul, show a (p * m) * b (p * m) - φ p (a m) * φ p (b m) =
    (a (p * m) - φ p (a m)) * b (p * m) + φ p (a m) * (b (p * m) - φ p (b m)) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (ha p hp m hm) _) (dvd_mul_of_dvd_right (hb p hp m hm) _)

private theorem IsDworkSequence.neg {R : Type*} [CommRing R] {φ : ℕ → R →+* R}
    {a : ℕ → R} (ha : IsDworkSequence φ a) : IsDworkSequence φ (fun n => -a n) := by
  intro p hp m hm
  change (p : R) ^ (p * m).factorization p ∣ -a (p * m) - φ p (-a m)
  rw [map_neg, show -a (p * m) - -(φ p (a m)) = -(a (p * m) - φ p (a m)) by ring]
  exact dvd_neg.mpr (ha p hp m hm)

private noncomputable def recoverCoords {R : Type*} [CommRing R] (g : ℕ → R)
    (n : ℕ) : R := by
  classical
  exact if h : (n : R) ∣ g n - ∑ d ∈ n.properDivisors.attach,
      (d.val : R) * recoverCoords g d.val ^ (n / d.val) then h.choose else 0
termination_by n
decreasing_by exact (Nat.mem_properDivisors.mp d.prop).2

private theorem recoverCoords_spec {R : Type*} [CommRing R] (g : ℕ → R) (n : ℕ)
    (h : (n : R) ∣ g n - lowerGhost (recoverCoords g) n) :
    g n - lowerGhost (recoverCoords g) n = (n : R) * recoverCoords g n := by
  have hsum : (∑ d ∈ n.properDivisors.attach,
      (d.val : R) * recoverCoords g d.val ^ (n / d.val)) = lowerGhost (recoverCoords g) n :=
    sum_attach _ (fun d : ℕ => (d : R) * recoverCoords g d ^ (n / d))
  have h' : (n : R) ∣ g n - ∑ d ∈ n.properDivisors.attach,
      (d.val : R) * recoverCoords g d.val ^ (n / d.val) := by rwa [hsum]
  rw [recoverCoords, dif_pos h', ← hsum]
  exact h'.choose_spec

/-- Dwork's criterion constructs the coordinates in increasing order. -/
private theorem recover_ghost {R : Type*} [CommRing R] (φ : ℕ → R →+* R)
    (hφ : ∀ p : ℕ, p.Prime → ∀ x, (p : R) ∣ x ^ p - φ p x)
    {g : ℕ → R} (hg : IsDworkSequence φ g) :
    ∀ n : ℕ, n ≠ 0 → ghostNat (recoverCoords g) n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n IH =>
    intro hn
    rw [ghostNat_split _ hn]
    have hdiv : (n : R) ∣ g n - lowerGhost (recoverCoords g) n := by
      apply cast_dvd_of_prime_powers hn
      intro p hp hpdiv
      obtain ⟨m, rfl⟩ := hpdiv
      have hm : m ≠ 0 := by intro h; simp [h] at hn
      have hm' : m < p * m := by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hm)
      let a : ℕ → R := fun d => if d < p * m then recoverCoords g d else 0
      have ham : ghostNat a m = g m := by
        rw [← IH m hm' hm]
        exact ghostNat_congr (fun d hd => if_pos (hd.trans_lt hm'))
      have han : ghostNat a (p * m) = lowerGhost (recoverCoords g) (p * m) := by
        rw [ghostNat_split _ hn, lowerGhost_congr (b := recoverCoords g) (fun d hd => if_pos hd)]
        simp [a]
      have ha := ghost_congruence a hp hm (φ p) (hφ p hp)
      rw [ham, han] at ha
      have h := dvd_sub (hg p hp m hm) ha
      simpa only [sub_sub_sub_cancel_right] using h
    exact eq_sub_iff_add_eq.mp (recoverCoords_spec g n hdiv).symm

private theorem polynomial_frobenius {ι : Type*} (p : ℕ) (hp : p.Prime)
    (x : MvPolynomial ι ℤ) :
    (p : MvPolynomial ι ℤ) ∣ x ^ p - expand p x := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← MvPolynomial.C_eq_coe_nat, C_dvd_iff_zmod, map_sub, sub_eq_zero, map_pow,
    map_expand, expand_zmod]

private noncomputable def variableVector {ι : Type*} (i : ι) : BigWitt (MvPolynomial (ι × ℕ+) ℤ) :=
  BigWitt.ofCoords fun n => X (i, n)

private theorem variable_dwork {ι : Type*} (i : ι) :
    IsDworkSequence (fun p => (expand p).toRingHom) (ghostNat (variableVector i).coordNat) :=
  fun p hp _m hm => ghost_congruence _ hp hm _ (polynomial_frobenius p hp)

private noncomputable def additionTarget (n : ℕ) : MvPolynomial (Bool × ℕ+) ℤ :=
  ghostNat (variableVector true).coordNat n + ghostNat (variableVector false).coordNat n

private noncomputable def multiplicationTarget (n : ℕ) : MvPolynomial (Bool × ℕ+) ℤ :=
  ghostNat (variableVector true).coordNat n * ghostNat (variableVector false).coordNat n

private noncomputable def negationTarget (n : ℕ) : MvPolynomial (Unit × ℕ+) ℤ :=
  -ghostNat (variableVector ()).coordNat n

private theorem add_dwork :
    IsDworkSequence (fun p => (expand p).toRingHom) additionTarget :=
  (variable_dwork true).add (variable_dwork false)

private theorem mul_dwork :
    IsDworkSequence (fun p => (expand p).toRingHom) multiplicationTarget :=
  (variable_dwork true).mul (variable_dwork false)

private theorem neg_dwork :
    IsDworkSequence (fun p => (expand p).toRingHom) negationTarget :=
  (variable_dwork ()).neg

private noncomputable def addPoly (n : ℕ+) := recoverCoords additionTarget n
private noncomputable def mulPoly (n : ℕ+) := recoverCoords multiplicationTarget n
private noncomputable def negPoly (n : ℕ+) := recoverCoords negationTarget n

private def mapVector {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : BigWitt R) : BigWitt S := BigWitt.ofCoords fun n => f (x.coord n)

private theorem vector_ext {R : Type*} {x y : BigWitt R}
    (h : ∀ n, x.coord n = y.coord n) : x = y := funext h

@[simp] private theorem coord_ofCoords {R : Type*} (f : ℕ+ → R) (n : ℕ+) :
    (BigWitt.ofCoords f).coord n = f n := rfl

@[simp] private theorem coordNat_coe {R : Type*} [Zero R] (x : BigWitt R) (n : ℕ+) :
    x.coordNat n = x.coord n := dif_pos n.pos

@[simp] private theorem mapVector_coord {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : BigWitt R) (n : ℕ+) :
    (mapVector f x).coord n = f (x.coord n) := rfl

@[simp] private theorem mapVector_coordNat {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : BigWitt R) (n : ℕ) :
    (mapVector f x).coordNat n = f (x.coordNat n) := by
  by_cases h : 0 < n <;> simp [BigWitt.coordNat, h, BigWitt.coord, mapVector, BigWitt.ofCoords]

private theorem ghost_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : BigWitt R) (n : ℕ+) : f (ghost x n) = ghost (mapVector f x) n := by
  simp [ghost, map_sum]

private noncomputable def evaluation {ι R : Type*} [CommRing R] (x : ι → BigWitt R) :
    MvPolynomial (ι × ℕ+) ℤ →+* R :=
  eval₂Hom (Int.castRingHom R) (fun i => (x i.1).coord i.2)

private theorem evaluation_def {ι R : Type*} [CommRing R] (x : ι → BigWitt R)
    (P : MvPolynomial (ι × ℕ+) ℤ) : evaluation x P = evalCoords x P := rfl

@[simp] private theorem evaluation_X {ι R : Type*} [CommRing R]
    (x : ι → BigWitt R) (i : ι) (n : ℕ+) :
    evaluation x (X (i, n)) = (x i).coord n := by simp [evaluation]

@[simp] private theorem mapVariableVector {ι R : Type*} [CommRing R] (x : ι → BigWitt R) (i : ι) :
    mapVector (evaluation x) (variableVector i) = x i := by
  apply vector_ext
  intro n
  simp [variableVector]

private theorem evalCoords_natural {ι R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : ι → BigWitt R) (P : MvPolynomial (ι × ℕ+) ℤ) :
    f (evalCoords x P) = evalCoords (fun i => mapVector f (x i)) P := by
  change (f.comp (evaluation x)) P = evaluation (fun i => mapVector f (x i)) P
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [evaluation]
  · rintro ⟨i, n⟩
    simp

private theorem recover_eval {ι R : Type*} [CommRing R] (x : ι → BigWitt R)
    {g : ℕ → MvPolynomial (ι × ℕ+) ℤ}
    (hg : IsDworkSequence (fun p => (expand p).toRingHom) g) (n : ℕ+) :
    ghost (BigWitt.ofCoords fun d => evalCoords x (recoverCoords g d)) n =
      evaluation x (g n) := by
  rw [← recover_ghost _ polynomial_frobenius hg n n.ne_zero]
  simp only [ghost, ghostNat, map_sum, map_mul, map_natCast, map_pow]
  apply sum_congr rfl
  intro d hd
  simp [BigWitt.coordNat, Nat.pos_of_mem_divisors hd, evaluation_def, BigWitt.coord, BigWitt.ofCoords]

private noncomputable def wAdd {R : Type*} [CommRing R] (x y : BigWitt R) : BigWitt R :=
  BigWitt.ofCoords fun n => evalCoords (fun b : Bool => if b then x else y) (addPoly n)

private noncomputable def wMul {R : Type*} [CommRing R] (x y : BigWitt R) : BigWitt R :=
  BigWitt.ofCoords fun n => evalCoords (fun b : Bool => if b then x else y) (mulPoly n)

private noncomputable def wNeg {R : Type*} [CommRing R] (x : BigWitt R) : BigWitt R :=
  BigWitt.ofCoords fun n => evalCoords (fun _ : Unit => x) (negPoly n)

private def wZero {R : Type*} [CommRing R] : BigWitt R := BigWitt.ofCoords fun _ => 0
private def wOne {R : Type*} [CommRing R] : BigWitt R := single 1 1

@[simp] private theorem ghost_addW {R : Type*} [CommRing R]
    (x y : BigWitt R) (n : ℕ+) :
    ghost (wAdd x y) n = ghost x n + ghost y n := by
  change ghost (BigWitt.ofCoords fun d => evalCoords (fun b : Bool => if b then x else y)
    (recoverCoords additionTarget d)) n = _
  rw [recover_eval (fun b : Bool => if b then x else y) add_dwork n,
    additionTarget, map_add]
  change evaluation _ (ghost (variableVector true) n) +
    evaluation _ (ghost (variableVector false) n) = _
  simp [ghost_map]

@[simp] private theorem ghost_mulW {R : Type*} [CommRing R]
    (x y : BigWitt R) (n : ℕ+) :
    ghost (wMul x y) n = ghost x n * ghost y n := by
  change ghost (BigWitt.ofCoords fun d => evalCoords (fun b : Bool => if b then x else y)
    (recoverCoords multiplicationTarget d)) n = _
  rw [recover_eval (fun b : Bool => if b then x else y) mul_dwork n,
    multiplicationTarget, map_mul]
  change evaluation _ (ghost (variableVector true) n) *
    evaluation _ (ghost (variableVector false) n) = _
  simp [ghost_map]

@[simp] private theorem ghost_negW {R : Type*} [CommRing R] (x : BigWitt R) (n : ℕ+) :
    ghost (wNeg x) n = -ghost x n := by
  change ghost (BigWitt.ofCoords fun d => evalCoords (fun _ : Unit => x)
    (recoverCoords negationTarget d)) n = _
  rw [recover_eval (fun _ : Unit => x) neg_dwork n, negationTarget, map_neg]
  change -evaluation _ (ghost (variableVector ()) n) = _
  simp [ghost_map]

@[simp] private theorem mapVector_addW {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y : BigWitt R) : mapVector f (wAdd x y) = wAdd (mapVector f x) (mapVector f y) := by
  apply vector_ext
  intro n
  change f (evalCoords (fun b : Bool => if b then x else y) (addPoly n)) =
    evalCoords (fun b : Bool => if b then mapVector f x else mapVector f y) (addPoly n)
  rw [evalCoords_natural]
  congr 1
  funext b
  cases b <;> rfl

@[simp] private theorem mapVector_mulW {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y : BigWitt R) : mapVector f (wMul x y) = wMul (mapVector f x) (mapVector f y) := by
  apply vector_ext
  intro n
  change f (evalCoords (fun b : Bool => if b then x else y) (mulPoly n)) =
    evalCoords (fun b : Bool => if b then mapVector f x else mapVector f y) (mulPoly n)
  rw [evalCoords_natural]
  congr 1
  funext b
  cases b <;> rfl

@[simp] private theorem mapVector_negW {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : BigWitt R) : mapVector f (wNeg x) = wNeg (mapVector f x) := by
  apply vector_ext
  intro n
  exact evalCoords_natural f (fun _ : Unit => x) (negPoly n)

@[simp] private theorem mapVector_zeroW {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    mapVector f (wZero (R := R)) = wZero := by
  apply vector_ext
  intro n
  exact f.map_zero

@[simp] private theorem mapVector_single {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (d : ℕ+) (r : R) : mapVector f (single d r) = single d (f r) := by
  apply vector_ext
  intro n
  by_cases h : n = d <;> simp [single, h]

@[simp] private theorem mapVector_teichmuller {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (r : R) : mapVector f (teichmuller r) = teichmuller (f r) :=
  mapVector_single f 1 r

@[simp] private theorem mapVector_oneW {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    mapVector f (wOne (R := R)) = wOne := by simp [wOne]

private theorem ghost_single {R : Type*} [CommRing R] (d n : ℕ+) (r : R) :
    ghost (single d r) n = if (d : ℕ) ∣ (n : ℕ) then (d : ℕ) * r ^ ((n : ℕ) / (d : ℕ)) else 0 := by
  unfold ghost
  calc
    _ = ∑ e ∈ (n : ℕ).divisors,
        if e = (d : ℕ) then (e : R) * r ^ ((n : ℕ) / e) else 0 := by
      apply sum_congr rfl
      intro e he
      have he0 := Nat.pos_of_mem_divisors he
      have hdiv := Nat.div_pos (Nat.divisor_le he) he0
      let ep : ℕ+ := Nat.toPNat e he0
      have heq : ep = d ↔ e = (d : ℕ) := PNat.coe_inj.symm
      rw [BigWitt.coordNat, dif_pos he0]
      change (e : R) * (if ep = d then r else 0) ^ ((n : ℕ) / e) = _
      by_cases h : e = (d : ℕ)
      · rw [if_pos (heq.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (heq.mp h')), if_neg h, zero_pow hdiv.ne', mul_zero]
    _ = _ := by simp [Finset.sum_ite_eq', Nat.mem_divisors, n.ne_zero]

@[simp] private theorem ghost_teichmuller {R : Type*} [CommRing R] (r : R) (n : ℕ+) :
    ghost (teichmuller r) n = r ^ (n : ℕ) := by
  simpa [teichmuller] using ghost_single (1 : ℕ+) n r

private theorem teichmuller_zeroW {R : Type*} [CommRing R] :
    teichmuller (0 : R) = wZero := by
  apply vector_ext
  intro n
  simp [teichmuller, single, wZero]

@[simp] private theorem ghost_zeroW {R : Type*} [CommRing R] (n : ℕ+) :
    ghost (wZero (R := R)) n = 0 := by
  rw [← teichmuller_zeroW, ghost_teichmuller, zero_pow n.ne_zero]

@[simp] private theorem ghost_oneW {R : Type*} [CommRing R] (n : ℕ+) :
    ghost (wOne (R := R)) n = 1 := by
  change ghost (teichmuller (1 : R)) n = 1
  simp

private theorem ghost_agree_through {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {x y : BigWitt R} {N : ℕ} (h : ∀ n : ℕ+, (n : ℕ) ≤ N → ghost x n = ghost y n) :
    ∀ n : ℕ+, (n : ℕ) ≤ N → x.coord n = y.coord n := by
  suffices ∀ (k : ℕ) (hk : 0 < k), k ≤ N → x.coord ⟨k, hk⟩ = y.coord ⟨k, hk⟩ by
    intro n hn
    exact this n n.pos hn
  intro k
  induction k using Nat.strong_induction_on with
  | h k IH =>
    intro hk hkN
    have hlow : lowerGhost x.coordNat k = lowerGhost y.coordNat k := by
      apply lowerGhost_congr
      intro j hj
      by_cases hj0 : 0 < j
      · simp [BigWitt.coordNat, hj0, IH j hj hj0 (hj.le.trans hkN)]
      · simp [BigWitt.coordNat, hj0]
    have he := h ⟨k, hk⟩ hkN
    change ghostNat x.coordNat k = ghostNat y.coordNat k at he
    rw [ghostNat_split _ hk.ne', ghostNat_split _ hk.ne', hlow] at he
    have hc := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk.ne') (add_right_cancel he)
    simpa [BigWitt.coordNat, hk] using hc

private theorem ghost_injective {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {x y : BigWitt R} (h : ∀ n : ℕ+, ghost x n = ghost y n) : x = y := by
  exact vector_ext fun n => ghost_agree_through (N := n) (fun d _ => h d) n le_rfl

/-- Check the ring identities on independent variables and then specialize. -/
private theorem ring_laws {R : Type*} [CommRing R] (x y z : BigWitt R) :
    wAdd (wAdd x y) z = wAdd x (wAdd y z) ∧
    wAdd wZero x = x ∧ wAdd (wNeg x) x = wZero ∧
    wMul (wMul x y) z = wMul x (wMul y z) ∧
    wMul x y = wMul y x ∧ wMul wOne x = x ∧
    wMul x (wAdd y z) = wAdd (wMul x y) (wMul x z) := by
  let f := evaluation (![x, y, z] : Fin 3 → BigWitt R)
  let a := variableVector (0 : Fin 3)
  let b := variableVector (1 : Fin 3)
  let c := variableVector (2 : Fin 3)
  have ha : mapVector f a = x := by simp [f, a]
  have hb : mapVector f b = y := by simp [f, b]
  have hc : mapVector f c = z := by simp [f, c]
  have transfer {u v : BigWitt (MvPolynomial (Fin 3 × ℕ+) ℤ)}
      (h : ∀ n, ghost u n = ghost v n) : mapVector f u = mapVector f v :=
    congrArg (mapVector f) (ghost_injective h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ha, hb, hc] using
      transfer (u := wAdd (wAdd a b) c) (v := wAdd a (wAdd b c))
        (fun n => by simp [add_assoc])
  · simpa [ha] using transfer (u := wAdd wZero a) (v := a) (fun n => by simp)
  · simpa [ha] using transfer (u := wAdd (wNeg a) a) (v := wZero) (fun n => by simp)
  · simpa [ha, hb, hc] using
      transfer (u := wMul (wMul a b) c) (v := wMul a (wMul b c))
        (fun n => by simp [mul_assoc])
  · simpa [ha, hb] using transfer (u := wMul a b) (v := wMul b a) (fun n => by simp [mul_comm])
  · simpa [ha] using transfer (u := wMul wOne a) (v := a) (fun n => by simp)
  · simpa [ha, hb, hc] using
      transfer (u := wMul a (wAdd b c)) (v := wAdd (wMul a b) (wMul a c))
        (fun n => by simp [mul_add])

private noncomputable instance wittRing {R : Type*} [CommRing R] : CommRing (BigWitt R) :=
  letI : Add (BigWitt R) := ⟨wAdd⟩
  letI : Mul (BigWitt R) := ⟨wMul⟩
  letI : Neg (BigWitt R) := ⟨wNeg⟩
  letI : Zero (BigWitt R) := ⟨wZero⟩
  letI : One (BigWitt R) := ⟨wOne⟩
  CommRing.ofMinimalAxioms
    (fun x y z => (ring_laws x y z).1)
    (fun x => (ring_laws x x x).2.1)
    (fun x => (ring_laws x x x).2.2.1)
    (fun x y z => (ring_laws x y z).2.2.2.1)
    (fun x y => (ring_laws x y y).2.2.2.2.1)
    (fun x => (ring_laws x x x).2.2.2.2.2.1)
    (fun x y z => (ring_laws x y z).2.2.2.2.2.2)

private noncomputable def ghostHom {R : Type*} [CommRing R] (n : ℕ+) : BigWitt R →+* R where
  toFun x := ghost x n
  map_zero' := ghost_zeroW n
  map_one' := ghost_oneW n
  map_add' x y := ghost_addW x y n
  map_mul' x y := ghost_mulW x y n

private noncomputable def mapWittHom {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : BigWitt R →+* BigWitt S where
  toFun := mapVector f
  map_zero' := mapVector_zeroW f
  map_one' := mapVector_oneW f
  map_add' := mapVector_addW f
  map_mul' := mapVector_mulW f

private theorem teichmuller_mulW {R : Type*} [CommRing R] (r s : R) :
    teichmuller (r * s) = teichmuller r * teichmuller s := by
  let f : MvPolynomial Bool ℤ →+* R :=
    eval₂Hom (Int.castRingHom R) (fun b => if b then r else s)
  have h : teichmuller ((X true : MvPolynomial Bool ℤ) * X false) =
      wMul (teichmuller (X true)) (teichmuller (X false)) :=
    ghost_injective fun n => by simp [mul_pow]
  have hf₁ : f (X true) = r := by simp [f]
  have hf₂ : f (X false) = s := by simp [f]
  change teichmuller (r * s) = wMul (teichmuller r) (teichmuller s)
  simpa [map_mul, hf₁, hf₂] using congrArg (mapVector f) h

private theorem verschiebung_teichmuller {R : Type*} [CommRing R] (d : ℕ+) (r : R) :
    verschiebung d (teichmuller r) = single d r := by
  apply vector_ext
  intro n
  by_cases hn : (d : ℕ) ∣ (n : ℕ)
  · have hq := Nat.div_pos (Nat.le_of_dvd n.pos hn) d.pos
    have heq : (⟨(n : ℕ) / (d : ℕ), hq⟩ : ℕ+) = 1 ↔ n = d := by
      constructor
      · intro h
        apply PNat.coe_inj.mp
        have hh : (n : ℕ) / (d : ℕ) = 1 := congrArg PNat.val h
        simpa [hh] using (Nat.mul_div_cancel' hn).symm
      · rintro rfl
        apply PNat.coe_inj.mp
        exact Nat.div_self n.pos
    change (if (d : ℕ) ∣ (n : ℕ) then (teichmuller r).coordNat ((n : ℕ) / (d : ℕ)) else 0) =
      (if n = d then r else 0)
    rw [if_pos hn, BigWitt.coordNat, dif_pos hq]
    change (if (⟨(n : ℕ) / (d : ℕ), hq⟩ : ℕ+) = 1 then r else 0) =
      (if n = d then r else 0)
    by_cases h : n = d
    · rw [if_pos (heq.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (heq.mp h')), if_neg h]
  · have hnd : n ≠ d := fun h => hn (h.symm ▸ dvd_rfl)
    simp [verschiebung, hn, single, hnd]

private noncomputable def truncation {R : Type*} [CommRing R] (x : BigWitt R) (N : ℕ) : BigWitt R :=
  ∑ d ∈ Icc 1 N, if hd : 0 < d then single ⟨d, hd⟩ (x.coordNat d) else 0

private theorem truncation_ghost {R : Type*} [CommRing R]
    (x : BigWitt R) (N : ℕ) (n : ℕ+) (hn : (n : ℕ) ≤ N) :
    ghost (truncation x N) n = ghost x n := by
  change ghostHom n (truncation x N) = ghost x n
  rw [truncation, map_sum, ghost]
  have hsubset : (n : ℕ).divisors ⊆ Icc 1 N := fun d hd =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.divisor_le hd).trans hn⟩
  rw [← sum_subset hsubset]
  · apply sum_congr rfl
    intro d hd
    rw [dif_pos (Nat.pos_of_mem_divisors hd)]
    change ghost (single _ _) n = _
    have hs := ghost_single (⟨d, Nat.pos_of_mem_divisors hd⟩ : ℕ+) n (x.coordNat d)
    exact hs.trans (if_pos (Nat.dvd_of_mem_divisors hd))
  · intro d hd hdn
    have hd' : 0 < d := (mem_Icc.mp hd).1
    rw [dif_pos hd']
    have hs := ghost_single (⟨d, hd'⟩ : ℕ+) n (x.coordNat d)
    exact hs.trans (if_neg (fun h => hdn (Nat.mem_divisors.mpr ⟨h, n.ne_zero⟩)))

private theorem truncation_coord {R : Type*} [CommRing R] (x : BigWitt R)
    (N : ℕ) (n : ℕ+) (hn : (n : ℕ) ≤ N) : (truncation x N).coord n = x.coord n := by
  let y := variableVector ()
  let f := evaluation (fun _ : Unit => x)
  have hy : mapVector f y = x := mapVariableVector _ ()
  have h := ghost_agree_through (fun d hd => truncation_ghost y N d hd) n hn
  have hmap : mapVector f (truncation y N) = truncation x N := by
    change mapWittHom f (truncation y N) = _
    rw [truncation, truncation, map_sum]
    apply sum_congr rfl
    intro d hd
    have hd' : 0 < d := (mem_Icc.mp hd).1
    rw [dif_pos hd', dif_pos hd']
    have hs := mapVector_single f (⟨d, hd'⟩ : ℕ+) (y.coordNat d)
    rw [← mapVector_coordNat, hy] at hs
    exact hs
  have hh := congrArg f h
  simpa only [← mapVector_coord, hmap, hy] using hh

end OMA.S_mo_478315

open OMA.S_mo_478315 in
theorem OMA.solution : type_of% @OMA.S_mo_478315.main := by
  refine ⟨addPoly, mulPoly, negPoly, fun R _ => ⟨wittRing, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun _ _ _ => ⟨rfl, rfl⟩
  · exact fun _ _ => rfl
  · exact fun n => ⟨ghostHom n, fun _ => rfl⟩
  · intro r
    simp [teichmuller, single]
  · exact teichmuller_zeroW
  · rfl
  · exact teichmuller_mulW
  · exact verschiebung_teichmuller
  · intro x N n hn
    refine (congrArg (fun v : BigWitt R => v.coord n) ?_).trans (truncation_coord x N n hn)
    unfold truncation
    apply sum_congr rfl
    intro d hd
    have hd' : 0 < d := (mem_Icc.mp hd).1
    rw [dif_pos hd', dif_pos hd']
    exact verschiebung_teichmuller (⟨d, hd'⟩ : ℕ+) (x.coordNat d)
