import OMAStatements.S_mo_352739
import Mathlib

-- Problem: mo-352739, is the action of the endomorphism monoid a complete invariant of a group
-- Upstream: formal-conjectures statements/mo-352739.lean:0 (declaration OMA.S_mo_352739.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- This file REFUTES the target (OMA.disproof). No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: an explicit counterexample among infinite abelian groups.
-- Let G be the additive group of rationals whose denominator is a power of 2 and H the additive
-- group of rationals whose denominator is a power of 3. Every endomorphism of G is the
-- multiplication by its value at 1 (and the same for H), so the endomorphism monoid of G is
-- the multiplicative monoid of the ring Z[1/2] acting on itself by multiplication, and that of
-- H is the multiplicative monoid of Z[1/3]. Let t be the map of the rationals that exchanges
-- the primes 2 and 3 in the factorisation: t (x) = x (3/2)^(v2 (x) - v3 (x)), t (0) = 0. It is
-- multiplicative, it is its own inverse, and it maps Z[1/2] onto Z[1/3]. So t gives an
-- isomorphism of the two monoids and a bijection of G onto H that are compatible with the
-- actions. But G and H are not isomorphic as groups: every element of G is twice another
-- element, and 1 is not twice an element of H.
-- The finite case of the question is not touched by this example.
-- The MathOverflow question 352739 had no answer when read through the Stack Exchange API on
-- 2026-11-29. A comment there by YCor suggests that counterexamples should exist among
-- torsion-free abelian groups whose endomorphism ring is Z (no explicit pair is given); the
-- pair used here is of a different kind (the endomorphism rings are Z[1/2] and Z[1/3]). No
-- search of the literature beyond that thread was made, so no claim of priority is made.

namespace OMA.Mo352739

/-- The additive group of rationals whose denominator is a power of `p`. -/
def A (p : ℕ) (hp : 0 < p) : AddSubgroup ℚ where
  carrier := {x | ∃ (k : ℕ) (m : ℤ), x = (m : ℚ) / (p : ℚ) ^ k}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨k, m, rfl⟩ ⟨l, n, rfl⟩
    have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    refine ⟨k + l, m * (p : ℤ) ^ l + n * (p : ℤ) ^ k, ?_⟩
    push_cast
    field_simp
    ring
  neg_mem' := by
    rintro x ⟨k, m, rfl⟩
    exact ⟨k, -m, by push_cast; ring⟩

theorem mul_mem_A {p : ℕ} {hp : 0 < p} {x y : ℚ} (hx : x ∈ A p hp) (hy : y ∈ A p hp) :
    x * y ∈ A p hp := by
  obtain ⟨k, m, rfl⟩ := hx
  obtain ⟨l, n, rfl⟩ := hy
  exact ⟨k + l, m * n, by push_cast; ring⟩

theorem one_mem_A (p : ℕ) (hp : 0 < p) : (1 : ℚ) ∈ A p hp := ⟨0, 1, by simp⟩

/-- Exchange the roles of the primes `p` and `q` in the factorisation of a rational. -/
noncomputable def tw (p q : ℕ) (x : ℚ) : ℚ :=
  x * ((q : ℚ) / (p : ℚ)) ^ (padicValRat p x - padicValRat q x)

theorem tw_zero (p q : ℕ) : tw p q 0 = 0 := by simp [tw]

theorem tw_one (p q : ℕ) : tw p q 1 = 1 := by simp [tw]

section
variable (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem ratio_ne : ((q : ℚ) / (p : ℚ)) ≠ 0 :=
  div_ne_zero (Nat.cast_ne_zero.2 hq.out.ne_zero) (Nat.cast_ne_zero.2 hp.out.ne_zero)

theorem tw_mul (x y : ℚ) : tw p q (x * y) = tw p q x * tw p q y := by
  by_cases hx : x = 0
  · simp [hx, tw]
  by_cases hy : y = 0
  · simp [hy, tw]
  unfold tw
  rw [padicValRat.mul hx hy, padicValRat.mul hx hy]
  have e : padicValRat p x + padicValRat p y - (padicValRat q x + padicValRat q y) =
      (padicValRat p x - padicValRat q x) + (padicValRat p y - padicValRat q y) := by ring
  rw [e, zpow_add₀ (ratio_ne p q)]
  ring

theorem tw_pow (x : ℚ) (k : ℕ) : tw p q (x ^ k) = tw p q x ^ k := by
  induction k with
  | zero => simp [tw_one]
  | succ k ih => rw [pow_succ, tw_mul, ih, pow_succ]

theorem val_p_ratio (hpq : p ≠ q) : padicValRat p ((q : ℚ) / (p : ℚ)) = -1 := by
  rw [padicValRat.div (Nat.cast_ne_zero.2 hq.out.ne_zero) (Nat.cast_ne_zero.2 hp.out.ne_zero),
    padicValRat.self hp.out.one_lt, padicValRat.of_nat, padicValNat_primes hpq]
  simp

theorem val_q_ratio (hpq : p ≠ q) : padicValRat q ((q : ℚ) / (p : ℚ)) = 1 := by
  rw [padicValRat.div (Nat.cast_ne_zero.2 hq.out.ne_zero) (Nat.cast_ne_zero.2 hp.out.ne_zero),
    padicValRat.self hq.out.one_lt, padicValRat.of_nat, padicValNat_primes hpq.symm]
  simp

theorem val_p_tw (hpq : p ≠ q) {x : ℚ} (hx : x ≠ 0) :
    padicValRat p (tw p q x) = padicValRat q x := by
  unfold tw
  rw [padicValRat.mul hx (zpow_ne_zero _ (ratio_ne p q)), padicValRat.zpow, val_p_ratio p q hpq]
  ring

theorem val_q_tw (hpq : p ≠ q) {x : ℚ} (hx : x ≠ 0) :
    padicValRat q (tw p q x) = padicValRat p x := by
  unfold tw
  rw [padicValRat.mul hx (zpow_ne_zero _ (ratio_ne p q)), padicValRat.zpow, val_q_ratio p q hpq]
  ring

theorem tw_tw (hpq : p ≠ q) (x : ℚ) : tw q p (tw p q x) = x := by
  by_cases hx : x = 0
  · simp [hx, tw]
  have h1 := val_p_tw p q hpq hx
  have h2 := val_q_tw p q hpq hx
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq.out.ne_zero
  show tw p q x * ((p : ℚ) / (q : ℚ)) ^ (padicValRat q (tw p q x) - padicValRat p (tw p q x)) = x
  rw [h1, h2]
  unfold tw
  rw [mul_assoc, ← mul_zpow]
  have e : ((q : ℚ) / (p : ℚ)) * ((p : ℚ) / (q : ℚ)) = 1 := by field_simp
  rw [e, one_zpow, mul_one]

theorem tw_self (hpq : p ≠ q) : tw p q (p : ℚ) = (q : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  unfold tw
  rw [padicValRat.self hp.out.one_lt, padicValRat.of_nat, padicValNat_primes hpq.symm]
  simp
  field_simp

theorem tw_int (m : ℤ) : tw p q (m : ℚ) ∈ A q hq.out.pos := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq.out.ne_zero
  obtain ⟨m', hm'⟩ := padicValInt_dvd (p := p) m
  have hmq : (m : ℚ) = (p : ℚ) ^ padicValInt p m * (m' : ℚ) := by exact_mod_cast hm'
  refine ⟨padicValInt q m, m' * (p : ℤ) ^ padicValInt q m * (q : ℤ) ^ padicValInt p m, ?_⟩
  unfold tw
  rw [padicValRat.of_int, padicValRat.of_int, zpow_sub₀ (ratio_ne p q), zpow_natCast,
    zpow_natCast, div_pow, div_pow]
  rw [hmq]
  push_cast
  field_simp

theorem tw_mem (hpq : p ≠ q) {x : ℚ} (hx : x ∈ A p hp.out.pos) : tw p q x ∈ A q hq.out.pos := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq.out.ne_zero
  obtain ⟨k, m, rfl⟩ := hx
  by_cases hm : m = 0
  · subst hm
    simp [tw_zero, zero_mem]
  have hpk : tw p q ((m : ℚ) / (p : ℚ) ^ k) * (q : ℚ) ^ k = tw p q (m : ℚ) := by
    rw [← tw_self p q hpq, ← tw_pow, ← tw_mul]
    congr 1
    field_simp
  obtain ⟨b, n, hn⟩ := tw_int p q m
  refine ⟨b + k, n, ?_⟩
  rw [pow_add, ← div_div, ← hn, ← hpk]
  field_simp

end

abbrev Gp (p : ℕ) (hp : 0 < p) : Type := Multiplicative (A p hp)

def val {p : ℕ} {hp : 0 < p} (x : Gp p hp) : ℚ := ((Multiplicative.toAdd x : A p hp) : ℚ)

theorem val_inj {p : ℕ} {hp : 0 < p} {x y : Gp p hp} (h : val x = val y) : x = y :=
  Multiplicative.toAdd.injective (Subtype.ext h)

theorem val_mem {p : ℕ} {hp : 0 < p} (x : Gp p hp) : val x ∈ A p hp :=
  (Multiplicative.toAdd x).2

def mk {p : ℕ} {hp : 0 < p} (a : ℚ) (ha : a ∈ A p hp) : Gp p hp := Multiplicative.ofAdd ⟨a, ha⟩

theorem val_mk {p : ℕ} {hp : 0 < p} (a : ℚ) (ha : a ∈ A p hp) : val (mk a ha) = a := rfl

theorem val_mul {p : ℕ} {hp : 0 < p} (x y : Gp p hp) : val (x * y) = val x + val y := rfl

theorem val_one {p : ℕ} {hp : 0 < p} : val (1 : Gp p hp) = 0 := rfl

theorem val_inv {p : ℕ} {hp : 0 < p} (x : Gp p hp) : val x⁻¹ = -val x := rfl

theorem val_pow {p : ℕ} {hp : 0 < p} (x : Gp p hp) (n : ℕ) : val (x ^ n) = n * val x := by
  induction n with
  | zero => simp [val_one]
  | succ n ih =>
    rw [pow_succ, val_mul, ih]
    push_cast
    ring

theorem val_zpow {p : ℕ} {hp : 0 < p} (x : Gp p hp) (n : ℤ) : val (x ^ n) = n * val x := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, val_pow]
    push_cast
    ring
  | negSucc n =>
    rw [zpow_negSucc, val_inv, val_pow, Int.cast_negSucc]
    push_cast
    ring

abbrev one (p : ℕ) (hp : 0 < p) : Gp p hp := mk 1 (one_mem_A p hp)

def mulHom {p : ℕ} {hp : 0 < p} (a : ℚ) (ha : a ∈ A p hp) : Gp p hp →* Gp p hp where
  toFun x := mk (a * val x) (mul_mem_A ha (val_mem x))
  map_one' := val_inj (by simp [val_mk, val_one])
  map_mul' x y := val_inj (by
    simp only [val_mk, val_mul]
    ring)

theorem val_mulHom {p : ℕ} {hp : 0 < p} (a : ℚ) (ha : a ∈ A p hp) (x : Gp p hp) :
    val (mulHom a ha x) = a * val x := rfl

theorem end_eq {p : ℕ} {hp : 0 < p} (f : Gp p hp →* Gp p hp) (x : Gp p hp) :
    val (f x) = val (f (one p hp)) * val x := by
  obtain ⟨k, m, hx⟩ := val_mem x
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have h1 : x ^ (p ^ k) = (one p hp) ^ m := val_inj (by
    rw [val_pow, val_zpow, val_mk, hx]
    push_cast
    field_simp)
  have h2 := congrArg (fun z => val (f z)) h1
  simp only [map_pow, map_zpow, val_pow, val_zpow] at h2
  push_cast at h2
  rw [hx]
  field_simp
  linear_combination h2

theorem half_mem {x : ℚ} (hx : x ∈ A 2 (by norm_num)) : x / 2 ∈ A 2 (by norm_num) := by
  obtain ⟨k, m, rfl⟩ := hx
  refine ⟨k + 1, m, ?_⟩
  rw [pow_succ]
  push_cast
  field_simp

theorem h2 : 0 < 2 := by norm_num

theorem h3 : 0 < 3 := by norm_num

theorem ne23 : (2 : ℕ) ≠ 3 := by decide

theorem ne32 : (3 : ℕ) ≠ 2 := by decide

noncomputable def phi : Monoid.End (Gp 2 h2) ≃* Monoid.End (Gp 3 h3) where
  toFun f := mulHom (tw 2 3 (val (f (one 2 h2)))) (tw_mem 2 3 ne23 (val_mem _))
  invFun g := mulHom (tw 3 2 (val (g (one 3 h3)))) (tw_mem 3 2 ne32 (val_mem _))
  left_inv f := MonoidHom.ext fun x => val_inj (by
    have e1 : val (mulHom (tw 2 3 (val (f (one 2 h2)))) (tw_mem 2 3 ne23 (val_mem _)) (one 3 h3)) =
        tw 2 3 (val (f (one 2 h2))) := by
      rw [val_mulHom, val_mk, mul_one]
    show tw 3 2 (val (mulHom (tw 2 3 (val (f (one 2 h2)))) (tw_mem 2 3 ne23 (val_mem _))
      (one 3 h3))) * val x = val (f x)
    rw [e1, tw_tw 2 3 ne23]
    exact (end_eq f x).symm)
  right_inv g := MonoidHom.ext fun x => val_inj (by
    have e1 : val (mulHom (tw 3 2 (val (g (one 3 h3)))) (tw_mem 3 2 ne32 (val_mem _)) (one 2 h2)) =
        tw 3 2 (val (g (one 3 h3))) := by
      rw [val_mulHom, val_mk, mul_one]
    show tw 2 3 (val (mulHom (tw 3 2 (val (g (one 3 h3)))) (tw_mem 3 2 ne32 (val_mem _))
      (one 2 h2))) * val x = val (g x)
    rw [e1, tw_tw 3 2 ne32]
    exact (end_eq g x).symm)
  map_mul' f g := MonoidHom.ext fun x => val_inj (by
    have e1 : val ((f * g) (one 2 h2)) = val (f (one 2 h2)) * val (g (one 2 h2)) :=
      end_eq f (g (one 2 h2))
    show tw 2 3 (val ((f * g) (one 2 h2))) * val x =
      tw 2 3 (val (f (one 2 h2))) * (tw 2 3 (val (g (one 2 h2))) * val x)
    rw [e1, tw_mul]
    ring)

noncomputable def psi : Gp 2 h2 ≃ Gp 3 h3 where
  toFun x := mk (tw 2 3 (val x)) (tw_mem 2 3 ne23 (val_mem x))
  invFun y := mk (tw 3 2 (val y)) (tw_mem 3 2 ne32 (val_mem y))
  left_inv x := val_inj (tw_tw 2 3 ne23 (val x))
  right_inv y := val_inj (tw_tw 3 2 ne32 (val y))

theorem compat (f : Monoid.End (Gp 2 h2)) (x : Gp 2 h2) : psi (f x) = (phi f) (psi x) :=
  val_inj (by
    have e1 : val (f x) = val (f (one 2 h2)) * val x := end_eq f x
    show tw 2 3 (val (f x)) = tw 2 3 (val (f (one 2 h2))) * tw 2 3 (val x)
    exact (congrArg (tw 2 3) e1).trans (tw_mul 2 3 _ _))

theorem not_iso (e : Gp 2 h2 ≃* Gp 3 h3) : False := by
  have hw : mk (val (e.symm (one 3 h3)) / 2) (half_mem (val_mem _)) *
      mk (val (e.symm (one 3 h3)) / 2) (half_mem (val_mem _)) = e.symm (one 3 h3) :=
    val_inj (by
      rw [val_mul, val_mk]
      ring)
  have h1 := congrArg (fun z => val (e z)) hw
  simp only [map_mul, MulEquiv.apply_symm_apply, val_mul, val_mk] at h1
  obtain ⟨k, m, hk⟩ := val_mem (e (mk (val (e.symm (one 3 h3)) / 2) (half_mem (val_mem _))))
  rw [hk] at h1
  have h30 : ((3 : ℕ) : ℚ) ^ k ≠ 0 := by positivity
  have h4 : ((3 : ℕ) : ℚ) ^ k = 2 * (m : ℚ) := by
    field_simp at h1
    linear_combination -h1
  have h5 : (3 : ℤ) ^ k = 2 * m := by exact_mod_cast h4
  have hodd : Odd ((3 : ℤ) ^ k) := Odd.pow (by decide)
  rw [h5] at hodd
  exact (Int.not_odd_iff_even.2 (even_two_mul m)) hodd

end OMA.Mo352739

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352739.main) := by
  intro h
  obtain ⟨e⟩ := h (OMA.Mo352739.Gp 2 OMA.Mo352739.h2) (OMA.Mo352739.Gp 3 OMA.Mo352739.h3)
    ⟨OMA.Mo352739.phi, OMA.Mo352739.psi, OMA.Mo352739.compat⟩
  exact OMA.Mo352739.not_iso e
