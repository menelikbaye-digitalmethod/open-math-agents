import OMAStatements.S_oeis_a085588
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

-- Original Lean proof by @rothsa (#40955).
-- Problem: A085588: Eventual period of a single cell in rule 150 cellular automaton in a cyclic universe of width n.
-- Upstream: statements/oeis-a085588.lean (declaration OMA.S_oeis_a085588.main)
-- The mathematical argument for necessity follows the prose proof in the description of the statement pull
-- request lefttosolve2/open-math-agents#31595 (J. Park; agent codex). This file is a Lean formalization of it,
-- with shortened treatments of the odd parts 1 and 3 and of the case 3 ∣ m.

namespace OMA.A085588Proof

open OMA.S_oeis_a085588 Polynomial

/-! ## Bit vectors as functions on `ZMod n` -/

def phi {n : ℕ} (w : BitVec n) (i : ZMod n) : ZMod 2 := if w.getLsbD i.val then 1 else 0

def S {n : ℕ} (a : ZMod n) (f : ZMod n → ZMod 2) (i : ZMod n) : ZMod 2 :=
  f (i - a) + f i + f (i + a)

lemma phi_inj {n : ℕ} [NeZero n] {v w : BitVec n} (h : phi v = phi w) : v = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrFun h (i : ZMod n)
  simp only [phi, ZMod.val_natCast_of_lt hi] at this
  revert this
  cases v.getLsbD i <;> cases w.getLsbD i <;> simp

lemma phi_xor {n : ℕ} [NeZero n] (v w : BitVec n) (i : ZMod n) :
    phi (v ^^^ w) i = phi v i + phi w i := by
  simp only [phi, BitVec.getLsbD_xor]
  cases v.getLsbD i.val <;> cases w.getLsbD i.val <;> decide

lemma val_sub_one' {n : ℕ} [NeZero n] (hn : 1 < n) (i : ZMod n) :
    (i - 1).val = if i.val = 0 then n - 1 else i.val - 1 := by
  have hi := ZMod.val_lt i
  have key : i - 1 = ((if i.val = 0 then n - 1 else i.val - 1 : ℕ) : ZMod n) := by
    split_ifs with h
    · have : i = 0 := (ZMod.val_eq_zero i).1 h
      rw [this, Nat.cast_sub (by omega), ZMod.natCast_self]; simp
    · rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]; simp
  rw [key, ZMod.val_natCast_of_lt]
  split_ifs <;> omega

lemma val_add_one' {n : ℕ} [NeZero n] (hn : 1 < n) (i : ZMod n) :
    (i + 1).val = if i.val = n - 1 then 0 else i.val + 1 := by
  have hi := ZMod.val_lt i
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn]
  split_ifs with h
  · rw [show i.val + 1 = n by omega, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma phi_rotL {n : ℕ} [NeZero n] (hn : 1 < n) (w : BitVec n) (i : ZMod n) :
    phi (w.rotateLeft 1) i = phi w (i - 1) := by
  have hi := ZMod.val_lt i
  have h1 : 1 % n = 1 := Nat.mod_eq_of_lt hn
  unfold phi
  rw [BitVec.getLsbD_rotateLeft, val_sub_one' hn, h1]
  by_cases h : i.val = 0
  · simp [h]
  · have : ¬ i.val < 1 := by omega
    simp [h, hi]

lemma phi_rotR {n : ℕ} [NeZero n] (hn : 1 < n) (w : BitVec n) (i : ZMod n) :
    phi (w.rotateRight 1) i = phi w (i + 1) := by
  have hi := ZMod.val_lt i
  unfold phi
  rw [BitVec.getLsbD_rotateRight, val_add_one' hn, Nat.mod_eq_of_lt hn]
  by_cases h : i.val = n - 1
  · simp [h, show n - 1 < n by omega]
  · simp [h, show i.val < n - 1 by omega, Nat.add_comm]

lemma phi_step {n : ℕ} [NeZero n] (hn : 1 < n) (w : BitVec n) : phi (step w) = S 1 (phi w) := by
  funext i
  simp only [step, phi_xor, phi_rotL hn, phi_rotR hn, S]

lemma phi_iter {n : ℕ} [NeZero n] (hn : 1 < n) (t : ℕ) (w : BitVec n) :
    phi (step^[t] w) = (S 1)^[t] (phi w) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', phi_step hn, ih]

lemma two_zero (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x

lemma S_S {n : ℕ} (a : ZMod n) (f : ZMod n → ZMod 2) : S a (S a f) = S (a + a) f := by
  funext i
  simp only [S]
  rw [show i - a - a = i - (a + a) by ring, show i - a + a = i by ring,
    show i + a - a = i by ring, show i + a + a = i + (a + a) by ring]
  have key : ∀ p q r s t : ZMod 2,
      (p + q + r) + (q + r + s) + (r + s + t) = p + r + t := by decide
  exact key _ _ _ _ _

lemma S_pow_two {n : ℕ} (j : ℕ) (f : ZMod n → ZMod 2) :
    (S (1 : ZMod n))^[2 ^ j] f = S ((2 ^ j : ℕ) : ZMod n) f := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_two, Function.iterate_add_apply, ih, ih, S_S, ← Nat.cast_add]

/-! ## Evaluation at an `n`-th root of unity -/

section Eval
variable {K : Type*} [Field K] [CharP K 2]

noncomputable def ev {n : ℕ} [NeZero n] (z : K) (f : ZMod n → ZMod 2) : K :=
  ∑ i : ZMod n, (ZMod.castHom (dvd_refl 2) K (f i)) * z ^ i.val

lemma pow_val_add {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1) (i j : ZMod n) :
    z ^ (i + j).val = z ^ i.val * z ^ j.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.mod_add_div (i.val + j.val) n, pow_add, pow_mul, hz, one_pow, mul_one]

lemma ev_shift {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1) (f : ZMod n → ZMod 2) (a : ZMod n) :
    ev z (fun i => f (i + a)) * z ^ a.val = ev z f := by
  unfold ev
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ (fun i => ?_)
  simp only [Equiv.coe_addRight]
  rw [pow_val_add hz, mul_assoc]

lemma ev_S {n : ℕ} [NeZero n] (hn : 1 < n) {z : K} (hz : z ^ n = 1) (f : ZMod n → ZMod 2) :
    ev z (S 1 f) = (1 + z + z⁻¹) * ev z f := by
  haveI : Fact (1 < n) := ⟨hn⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega : n ≠ 0)] at hz
    exact zero_ne_one hz
  have hsplit : ev z (S 1 f) =
      ev z (fun i => f (i + -1)) + ev z f + ev z (fun i => f (i + 1)) := by
    unfold ev S
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [map_add, ← sub_eq_add_neg]
    ring
  have h1 : ev z (fun i => f (i + 1)) * z = ev z f := by
    have := ev_shift hz f 1
    rwa [ZMod.val_one, pow_one] at this
  have h2 : ev z (fun i => f (i + -1)) = z * ev z f := by
    have a := ev_shift hz f (-1)
    have b : z ^ (-1 : ZMod n).val * z = 1 := by
      have := pow_val_add hz (-1 : ZMod n) 1
      rw [neg_add_cancel, ZMod.val_zero, pow_zero, ZMod.val_one, pow_one] at this
      exact this.symm
    calc ev z (fun i => f (i + -1))
        = ev z (fun i => f (i + -1)) * (z ^ (-1 : ZMod n).val * z) := by rw [b, mul_one]
      _ = z * ev z f := by rw [← mul_assoc, a, mul_comm]
  have h3 : ev z (fun i => f (i + 1)) = z⁻¹ * ev z f := by
    rw [← h1]; field_simp
  rw [hsplit, h2, h3]; ring

lemma ev_iter {n : ℕ} [NeZero n] (hn : 1 < n) {z : K} (hz : z ^ n = 1) (t : ℕ)
    (f : ZMod n → ZMod 2) : ev z ((S 1)^[t] f) = (1 + z + z⁻¹) ^ t * ev z f := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ev_S hn hz, ih, pow_succ]; ring

lemma ev_one {n : ℕ} [NeZero n] (hn : 1 < n) (z : K) : ev z (phi (1 : BitVec n)) = 1 := by
  unfold ev
  rw [Finset.sum_eq_single (0 : ZMod n)]
  · simp [phi, show 0 < n by omega]
  · intro i _ hi
    have : i.val ≠ 0 := fun h => hi ((ZMod.val_eq_zero i).1 h)
    have h0 : phi (1 : BitVec n) i = 0 := by
      simp [phi, this]
    rw [h0, map_zero, zero_mul]
  · simp

end Eval

/-! ## The odd part -/

section Odd
variable {K : Type*} [Field K] [CharP K 2]

lemma frobT (z : K) (k : ℕ) :
    (1 + z + z⁻¹) ^ (2 ^ k) = 1 + z ^ (2 ^ k) + (z ^ (2 ^ k))⁻¹ := by
  rw [add_pow_char_pow, add_pow_char_pow, one_pow, inv_pow]

/-- If `X^2+X+1` raised to `h` is expanded, the coefficient of `X` is `h`. -/
lemma coeff_one_q (h : ℕ) : (((X : K[X]) ^ 2 + X + 1) ^ h).coeff 1 = (h : K) := by
  have key : ∀ p : K[X], p.coeff 1 = (derivative p).coeff 0 := by
    intro p; rw [coeff_derivative]; simp
  rw [key, derivative_pow, coeff_zero_eq_eval_zero]
  simp [derivative_X_pow]

lemma coeff_zero_q (h : ℕ) : (((X : K[X]) ^ 2 + X + 1) ^ h).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]; simp

lemma trin (h : ℕ) (h0 : h ≠ 0) :
    (X ^ (2 * h) + X ^ h + 1 : K[X]).Monic ∧ (X ^ (2 * h) + X ^ h + 1 : K[X]).natDegree = 2 * h := by
  have hlow : (X ^ h + 1 : K[X]).degree < (X ^ (2 * h) : K[X]).degree := by
    rw [← C_1, degree_X_pow_add_C (by omega), degree_X_pow]
    exact_mod_cast (by omega : h < 2 * h)
  rw [add_assoc]
  exact ⟨(monic_X_pow _).add_of_left hlow,
    by rw [natDegree_add_eq_left_of_degree_lt hlow, natDegree_X_pow]⟩

/-- A polynomial of degree below `|s|` vanishing on `s` is zero. -/
lemma zero_of_deg {p : K[X]} (s : Finset K) (h : p.degree < (s.card : WithBot ℕ))
    (ev : ∀ x ∈ s, p.eval x = 0) : p = 0 := by
  by_contra hp
  exact hp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p s ev ((natDegree_lt_iff_degree_lt hp).2 h))

lemma odd_part (m : ℕ) (hodd : Odd m) (hm : 5 ≤ m) (ζ : K) (hζ : IsPrimitiveRoot ζ m)
    (H : ∀ z : K, z ^ m = 1 → z ^ 2 + z + 1 ≠ 0 → (1 + z + z⁻¹) ^ m = 1) :
    ∃ r, 3 ≤ r ∧ m = 2 ^ r - 1 := by
  classical
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hm0 : 0 < m := by omega
  -- B = 2^k < m < 2 B
  set k := Nat.log 2 m with hk
  have hlo : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hhi : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hk2 : 2 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hBeven : Even (2 ^ k) := (Nat.even_pow' (by omega)).2 even_two
  have hlt : 2 ^ k < m := by
    rcases lt_or_eq_of_le hlo with h | h
    · exact h
    · rw [← h] at hodd
      exact absurd hBeven (Nat.not_even_iff_odd.2 hodd)
  rw [pow_succ] at hhi
  set R := nthRootsFinset m (1 : K) with hR
  have hRcard : R.card = m := hζ.card_nthRootsFinset
  have hmem : ∀ z, z ∈ R ↔ z ^ m = 1 := fun z => mem_nthRootsFinset hm0 1
  have hz0 : ∀ z : K, z ^ m = 1 → z ≠ 0 := by
    rintro z hz rfl
    rw [zero_pow (by omega : m ≠ 0)] at hz
    exact zero_ne_one hz
  have hq : ∀ z : K, z ≠ 0 → (1 + z + z⁻¹) * z = z ^ 2 + z + 1 := by
    intro z hz; field_simp; ring
  by_cases hc : 4 * 2 ^ k ≤ 3 * m
  · -- first case: m = 2B - 1
    set h := 2 * 2 ^ k - m with hh
    have hhm : h + m = 2 ^ (k + 1) := by rw [pow_succ]; omega
    have hh1 : 1 ≤ h := by omega
    have hhodd : Odd h := by
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hBeven
      exact ⟨2 * b - a - 1, by omega⟩
    have h2h : 2 * h ≤ m := by omega
    let P : K[X] := (X ^ 2 + X + 1) ^ h + (X ^ (2 * h) + X ^ h + 1)
    have hroot : ∀ z ∈ R, P.eval z = 0 := by
      intro z hz
      rw [hmem] at hz
      have hzne := hz0 z hz
      have hzpow : z ^ (2 ^ (k + 1)) = z ^ h := by rw [← hhm, pow_add, hz, mul_one]
      have goal : (z ^ 2 + z + 1) ^ h = z ^ (2 * h) + z ^ h + 1 := by
        by_cases hq0 : z ^ 2 + z + 1 = 0
        · have h3 : z ^ 3 = 1 := by linear_combination (z - 1) * hq0
          have hzh : z ^ h = z ^ (h % 3) := by
            conv_lhs => rw [← Nat.mod_add_div h 3, pow_add, pow_mul, h3, one_pow, mul_one]
          have hz1 : z ≠ 1 := by
            rintro rfl
            have : (1 : K) = 0 := by linear_combination hq0 - h2
            exact one_ne_zero this
          have h3m : 3 ∣ m := by
            have o3 : orderOf z = 3 := orderOf_eq_prime h3 hz1
            rw [← o3]; exact orderOf_dvd_of_pow_eq_one hz
          have h3h : ¬ 3 ∣ h := by
            intro d
            have : 3 ∣ 2 ^ (k + 1) := hhm ▸ dvd_add d h3m
            have := (Nat.prime_three).dvd_of_dvd_pow this
            omega
          have hmod : h % 3 = 1 ∨ h % 3 = 2 := by omega
          rw [hq0, zero_pow (by omega : h ≠ 0), mul_comm, pow_mul, hzh]
          rcases hmod with e | e <;> rw [e]
          · linear_combination -hq0
          · have : (z ^ 2) ^ 2 = z := by linear_combination z * h3
            rw [this]; linear_combination -hq0
        · have hT := H z hz hq0
          have e1 : (1 + z + z⁻¹) ^ h = 1 + z ^ h + (z ^ h)⁻¹ := by
            have : (1 + z + z⁻¹) ^ (2 ^ (k + 1)) = (1 + z + z⁻¹) ^ h := by
              rw [← hhm, pow_add, hT, mul_one]
            rw [← this, frobT, hzpow]
          rw [← hq z hzne, mul_pow, e1, two_mul, pow_add]
          have := pow_ne_zero h hzne
          field_simp
          ring
      simp only [P, eval_add, eval_pow, eval_X, eval_one]
      rw [goal]
      exact CharTwo.add_self_eq_zero _
    have hmon : ((X ^ 2 + X + 1 : K[X]) ^ h).Monic := by
      apply Monic.pow
      monicity!
    have hd1 : ((X ^ 2 + X + 1 : K[X]) ^ h).natDegree = 2 * h := by
      rw [natDegree_pow, show (X ^ 2 + X + 1 : K[X]).natDegree = 2 by compute_degree!, mul_comm]
    obtain ⟨hmon2, hd2⟩ := trin (K := K) h (by omega)
    have hP0 : P = 0 := by
      by_contra hne
      have hdeg : P.degree < (2 * h : ℕ) := by
        have e : P = (X ^ 2 + X + 1) ^ h - (X ^ (2 * h) + X ^ h + 1) := by
          simp only [P]; rw [CharTwo.sub_eq_add]
        rw [e]
        have := degree_sub_lt_left (p := ((X ^ 2 + X + 1 : K[X]) ^ h))
          (q := X ^ (2 * h) + X ^ h + 1)
          (by rw [degree_eq_natDegree hmon.ne_zero, degree_eq_natDegree hmon2.ne_zero, hd1, hd2])
          hmon.ne_zero (by rw [hmon.leadingCoeff, hmon2.leadingCoeff])
        rwa [degree_eq_natDegree hmon.ne_zero, hd1] at this
      apply hne
      refine zero_of_deg R ?_ hroot
      rw [hRcard]
      exact lt_of_lt_of_le hdeg (by exact_mod_cast h2h)
    have h1 : h = 1 := by
      by_contra hne
      have hc1 : P.coeff 1 = 1 := by
        simp only [P, coeff_add, coeff_one_q, coeff_X_pow, coeff_one]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        obtain ⟨c, hc⟩ := hhodd
        rw [hc]; push_cast; simp [h2]
      rw [hP0, coeff_zero] at hc1
      exact zero_ne_one hc1
    refine ⟨k + 1, by omega, ?_⟩
    omega
  · -- second case: impossible
    exfalso
    rw [not_le] at hc
    set h := m - 2 ^ k with hh
    have hhm : h + 2 ^ k = m := by omega
    have hh1 : 1 ≤ h := by omega
    have hhodd : Odd h := by
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hBeven
      exact ⟨a - b, by omega⟩
    have h4h : 4 * h < m := by omega
    let A : K[X] := (X ^ 2 + X + 1) ^ h
    let C' : K[X] := X ^ (2 * h) + X ^ h + 1
    let E : K[X] := A * C' + X ^ (2 * h)
    have hroot : ∀ z : K, z ^ m = 1 → z ^ 2 + z + 1 ≠ 0 → E.eval z = 0 := by
      intro z hz hq0
      have hzne := hz0 z hz
      have hT := H z hz hq0
      have hzB : z ^ (2 ^ k) = (z ^ h)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_add, add_comm, hhm, hz]
      have e1 : (1 + z + z⁻¹) ^ h * (1 + z ^ h + (z ^ h)⁻¹) = 1 := by
        have : (1 + z + z⁻¹) ^ (2 ^ k) = 1 + z ^ h + (z ^ h)⁻¹ := by
          rw [frobT, hzB, inv_inv]; ring
        rw [← this, ← pow_add, hhm, hT]
      have e2 : (z ^ 2 + z + 1) ^ h * (z ^ (2 * h) + z ^ h + 1) = z ^ (2 * h) := by
        have hw := pow_ne_zero h hzne
        have f : z ^ (2 * h) + z ^ h + 1 = (1 + z ^ h + (z ^ h)⁻¹) * z ^ h := by
          rw [two_mul, pow_add]; field_simp; ring
        rw [← hq z hzne, mul_pow, f]
        calc (1 + z + z⁻¹) ^ h * z ^ h * ((1 + z ^ h + (z ^ h)⁻¹) * z ^ h)
            = ((1 + z + z⁻¹) ^ h * (1 + z ^ h + (z ^ h)⁻¹)) * (z ^ h * z ^ h) := by ring
          _ = z ^ (2 * h) := by rw [e1, one_mul, two_mul, pow_add]
      simp only [E, A, C', eval_add, eval_mul, eval_pow, eval_X, eval_one]
      rw [e2]
      exact CharTwo.add_self_eq_zero _
    have hne0 : h ≠ 0 := by omega
    have hAm : A.Monic := by
      apply Monic.pow
      monicity!
    have hCm : C'.Monic := (trin (K := K) h hne0).1
    have hAd : A.natDegree = 2 * h := by
      simp only [A]
      rw [natDegree_pow, show (X ^ 2 + X + 1 : K[X]).natDegree = 2 by compute_degree!, mul_comm]
    have hCd : C'.natDegree = 2 * h := (trin (K := K) h hne0).2
    have hACd : (A * C').natDegree = 4 * h := by
      rw [hAm.natDegree_mul hCm, hAd, hCd]; omega
    have hlt' : (X ^ (2 * h) : K[X]).degree < (A * C').degree := by
      rw [degree_X_pow, degree_eq_natDegree (hAm.mul hCm).ne_zero, hACd]
      exact_mod_cast (by omega : 2 * h < 4 * h)
    have hEm : E.Monic := (hAm.mul hCm).add_of_left hlt'
    have hEd : E.natDegree = 4 * h := by
      simp only [E]
      rw [natDegree_add_eq_left_of_degree_lt hlt', hACd]
    have hE0 : E.coeff 0 = 1 := by
      have a0 : A.coeff 0 = 1 := coeff_zero_q h
      simp only [E, coeff_add, mul_coeff_zero, a0, C', coeff_X_pow, coeff_one_zero]
      rw [if_neg (by omega), if_neg (by omega)]
      simp
    by_cases h3 : 3 ∣ m
    · -- roots of X^2+X+1 are among the m-th roots
      have hQm : (X ^ 2 + X + 1 : K[X]).Monic := by monicity!
      have hQd : (X ^ 2 + X + 1 : K[X]).natDegree = 2 := by compute_degree!
      have hFm : (E * (X ^ 2 + X + 1)).Monic := hEm.mul hQm
      have hFd : (E * (X ^ 2 + X + 1)).natDegree = 4 * h + 2 := by
        rw [hEm.natDegree_mul hQm, hEd, hQd]
      have hFroot : ∀ z ∈ R, (E * (X ^ 2 + X + 1)).eval z = 0 := by
        intro z hz
        rw [hmem] at hz
        by_cases hq0 : z ^ 2 + z + 1 = 0
        · simp [hq0]
        · rw [eval_mul, hroot z hz hq0, zero_mul]
      have hge : m ≤ 4 * h + 2 := by
        by_contra hcon
        have : E * (X ^ 2 + X + 1) = 0 := by
          refine zero_of_deg R ?_ hFroot
          rw [hRcard, degree_eq_natDegree hFm.ne_zero, hFd]
          exact_mod_cast (by omega : 4 * h + 2 < m)
        exact hFm.ne_zero this
      have hm4 : m = 4 * h + 1 := by
        obtain ⟨a, ha⟩ := hodd
        omega
      -- F = (X^m + 1)(X + 1)
      let G : K[X] := (X ^ m + 1) * (X + 1)
      have hXm : (X ^ m + 1 : K[X]).Monic := by
        have : m ≠ 0 := by omega
        monicity!
      have hX1 : (X + 1 : K[X]).Monic := by monicity!
      have hGm : G.Monic := hXm.mul hX1
      have hGd : G.natDegree = 4 * h + 2 := by
        simp only [G]
        rw [hXm.natDegree_mul hX1, show (X ^ m + 1 : K[X]).natDegree = m by
              rw [← C_1, natDegree_X_pow_add_C],
          show (X + 1 : K[X]).natDegree = 1 by rw [← C_1, natDegree_X_add_C]]
        omega
      have hGroot : ∀ z ∈ R, G.eval z = 0 := by
        intro z hz
        rw [hmem] at hz
        simp [G, hz, CharTwo.add_self_eq_zero]
      have hF0 : (E * (X ^ 2 + X + 1)).coeff 0 = 1 := by
        rw [mul_coeff_zero, hE0]; simp
      have hG0 : G.coeff 0 = 1 := by
        simp only [G]
        rw [mul_coeff_zero, coeff_add, coeff_add, coeff_X_pow, if_neg (by omega : ¬ 0 = m)]
        simp
      -- the difference has degree < m + 1 and vanishes at 0 and at all m-th roots
      have hFG : E * (X ^ 2 + X + 1) = G := by
        have h0R : (0 : K) ∉ R := by
          rw [hmem, zero_pow (by omega : m ≠ 0)]; exact zero_ne_one
        have hdeg : (E * (X ^ 2 + X + 1) - G).degree < ((insert (0 : K) R).card : WithBot ℕ) := by
          rw [Finset.card_insert_of_notMem h0R, hRcard]
          have := degree_sub_lt_left (p := E * (X ^ 2 + X + 1)) (q := G)
            (by rw [degree_eq_natDegree hFm.ne_zero, degree_eq_natDegree hGm.ne_zero, hFd, hGd])
            hFm.ne_zero (by rw [hFm.leadingCoeff, hGm.leadingCoeff])
          rw [degree_eq_natDegree hFm.ne_zero, hFd] at this
          rw [show m + 1 = 4 * h + 2 by omega]
          exact this
        rw [← sub_eq_zero]
        refine zero_of_deg (insert 0 R) hdeg ?_
        intro z hz
        rw [eval_sub]
        rcases Finset.mem_insert.1 hz with rfl | hz
        · rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, hF0, hG0, sub_self]
        · rw [hFroot z hz, hGroot z hz, sub_self]
      have c1F : (E * (X ^ 2 + X + 1)).coeff 1 = E.coeff 1 + 1 := by
        rw [mul_add, mul_add, mul_one, coeff_add, coeff_add, coeff_mul_X_pow', coeff_mul_X, hE0,
          if_neg (by omega)]
        ring
      have c1G : G.coeff 1 = 1 := by
        simp only [G]
        rw [mul_add, mul_one, coeff_add, coeff_mul_X, coeff_add, coeff_add, coeff_X_pow,
          coeff_X_pow, if_neg (by omega : ¬ 0 = m), if_neg (by omega : ¬ 1 = m)]
        simp [coeff_one]
      have hE1z : E.coeff 1 = 0 := by
        have := congrArg (fun p : K[X] => p.coeff 1) hFG
        simp only [c1F, c1G] at this
        linear_combination this
      have hh_ne1 : h ≠ 1 := by
        intro e
        rw [hm4, e] at h3
        omega
      have hE1 : E.coeff 1 = 1 := by
        have a0 : A.coeff 0 = 1 := coeff_zero_q h
        have a1 : A.coeff 1 = (h : K) := coeff_one_q h
        have c0 : C'.coeff 0 = 1 := by
          simp only [C', coeff_add, coeff_X_pow, coeff_one_zero]
          rw [if_neg (by omega), if_neg (by omega)]; simp
        have c1 : C'.coeff 1 = 0 := by
          simp only [C', coeff_add, coeff_X_pow, coeff_one]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
        simp only [E, coeff_add, coeff_X_pow]
        rw [mul_coeff_one, a0, a1, c0, c1, if_neg (by omega)]
        obtain ⟨c, hc⟩ := hhodd
        rw [hc]; push_cast; simp [h2]
      rw [hE1z] at hE1
      exact zero_ne_one hE1
    · have : E = 0 := by
        refine zero_of_deg R ?_ ?_
        · rw [hRcard, degree_eq_natDegree hEm.ne_zero, hEd]
          exact_mod_cast h4h
        · intro z hz
          rw [hmem] at hz
          refine hroot z hz (fun hq0 => h3 ?_)
          have h3' : z ^ 3 = 1 := by linear_combination (z - 1) * hq0
          have hz1 : z ≠ 1 := by
            rintro rfl
            have : (1 : K) = 0 := by linear_combination hq0 - h2
            exact one_ne_zero this
          have o3 : orderOf z = 3 := orderOf_eq_prime h3' hz1
          rw [← o3]; exact orderOf_dvd_of_pow_eq_one hz
      exact hEm.ne_zero this

end Odd

/-! ## Assembly -/

lemma shape (n : ℕ) (hn : 3 ≤ n) (hp : period n = n) :
    ∃ s r, 3 ≤ r ∧ n = 2 ^ s * (2 ^ r - 1) := by
  haveI : NeZero n := ⟨by omega⟩
  have hn1 : 1 < n := by omega
  -- n is an eventual period, and no smaller positive number is
  have hpos : 0 < period n := by omega
  have hmemn := Nat.sInf_mem (Nat.nonempty_of_pos_sInf hpos)
  change period n ∈ _ at hmemn
  rw [hp] at hmemn
  have hmin : ∀ q, 0 < q → q < n → ∀ t, row n (t+q) ≠ row n t := by
    intro q hq hqn t he
    have : period n ≤ q := Nat.sInf_le ⟨hq, t, he⟩
    omega
  have hrow : ∀ t, phi (row n t) = (S (1 : ZMod n))^[t] (phi (1 : BitVec n)) :=
    fun t => phi_iter hn1 t 1
  obtain ⟨s, m, hodd, hnm⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hm1 : m ≠ 1 := by
    intro e
    rw [e, mul_one] at hnm
    have hs : 2 ≤ s := by
      by_contra h
      have : 2 ^ s ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
    have hj : n = 2 ^ j + 2 ^ j := by rw [hnm, pow_succ, mul_two]
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    apply hmin (2 ^ j) hpos (by omega) 0
    apply phi_inj
    rw [hrow, hrow, zero_add, S_pow_two, Function.iterate_zero_apply]
    have ha : ((2 ^ j : ℕ) : ZMod n) + ((2 ^ j : ℕ) : ZMod n) = 0 := by
      rw [← Nat.cast_add, ← hj, ZMod.natCast_self]
    funext i
    have : i + ((2 ^ j : ℕ) : ZMod n) = i - ((2 ^ j : ℕ) : ZMod n) := by
      rw [eq_sub_iff_add_eq, add_assoc, ha, add_zero]
    simp only [S, this]
    have key : ∀ x y : ZMod 2, x + y + x = y := by decide
    exact key _ _
  have hm3 : m ≠ 3 := by
    intro e
    rw [e] at hnm
    have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
    apply hmin (2 ^ s) hpos (by omega) (2 ^ s)
    apply phi_inj
    rw [hrow, hrow, Function.iterate_add_apply, S_pow_two, S_pow_two, S_S]
    set a : ZMod n := ((2 ^ s : ℕ) : ZMod n) with ha
    have h3 : a + a + a = 0 := by
      rw [ha, ← Nat.cast_add, ← Nat.cast_add,
        show 2 ^ s + 2 ^ s + 2 ^ s = n by omega, ZMod.natCast_self]
    have haa : a + a = -a := eq_neg_of_add_eq_zero_left h3
    rw [haa]
    funext i
    simp only [S, sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  have hm5 : 5 ≤ m := by
    obtain ⟨a, ha⟩ := hodd
    omega
  -- the roots of unity
  let K := AlgebraicClosure (ZMod 2)
  haveI : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  haveI : NeZero (m : K) := by
    refine ⟨fun h => ?_⟩
    rw [CharP.cast_eq_zero_iff K 2] at h
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : K, IsPrimitiveRoot ζ m := by
    have hd : (cyclotomic m K).degree ≠ 0 := by
      rw [degree_cyclotomic]
      exact_mod_cast (Nat.totient_pos.2 (by omega : 0 < m)).ne'
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root _ hd
    exact ⟨ζ, isRoot_cyclotomic_iff.1 hζ⟩
  have H : ∀ z : K, z ^ m = 1 → z ^ 2 + z + 1 ≠ 0 → (1 + z + z⁻¹) ^ m = 1 := by
    intro z hz hq0
    have hzn : z ^ n = 1 := by rw [hnm, mul_comm, pow_mul, hz, one_pow]
    have hzne : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega : m ≠ 0)] at hz
      exact zero_ne_one hz
    have hT : (1 + z + z⁻¹) ≠ 0 := by
      intro h
      apply hq0
      have : (1 + z + z⁻¹) * z = z ^ 2 + z + 1 := by
        rw [add_mul, add_mul, one_mul, inv_mul_cancel₀ hzne]; ring
      rw [← this, h, zero_mul]
    obtain ⟨_, t, ht⟩ := hmemn
    have hv : ∀ u, ev z (phi (row n u)) = (1 + z + z⁻¹) ^ u := by
      intro u
      rw [hrow, ev_iter hn1 hzn, ev_one hn1, mul_one]
    have e := congrArg (fun w => ev z (phi w)) ht
    simp only [hv] at e
    rw [pow_add] at e
    have en : (1 + z + z⁻¹) ^ n = 1 :=
      mul_left_cancel₀ (pow_ne_zero t hT) (by rw [e, mul_one])
    have : ((1 + z + z⁻¹) ^ m) ^ (2 ^ s) = (1 : K) ^ (2 ^ s) := by
      rw [← pow_mul, mul_comm, ← hnm, en, one_pow]
    exact iterateFrobenius_inj K 2 s (by simpa [iterateFrobenius_def] using this)
  obtain ⟨r, hr, hmr⟩ := odd_part m hodd hm5 ζ hζ H
  exact ⟨s, r, hr, by rw [← hmr]; exact hnm⟩

private theorem testBit_six (i : Nat) : (6 : Nat).testBit i = decide (i = 1 ∨ i = 2) := by
  change (2 ^ 1 ||| 2 ^ 2 : Nat).testBit i = _
  rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
  simp [eq_comm]

private theorem xor_eq_true (a b : Bool) :
    (a ^^ b) = true ↔ ¬ (a = true ↔ b = true) := by
  cases a <;> cases b <;> decide

private theorem merse_xor_base (r : Nat) (hr : 3 ≤ r) :
    7 * (2 ^ r - 1) = (2 ^ r - 1) ^^^ (2 * (2 ^ r - 1)) ^^^ (8 * (2 ^ r - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hp : 2 ^ (3 + k) = 8 * 2 ^ k := Nat.pow_add ..
  -- The low three bits are 001. Above them, a block of k ones is followed by 110.
  have h : 7 * (2 ^ (3 + k) - 1) = 2 ^ 3 * (2 ^ k * 6 + (2 ^ k - 1)) + 2 ^ 0 := by
    rw [hp, Nat.mul_comm (2 ^ k) 6]
    have := Nat.two_pow_pos k
    omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [h, Nat.testBit_two_pow_mul_add _ (by decide : 2 ^ 0 < 2 ^ 3)]
  change (if i < 3 then (2 ^ 0 : Nat).testBit i
    else (2 ^ k * 6 + (2 ^ k - 1)).testBit (i - 3)) =
    ((2 ^ (3 + k) - 1) ^^^ (2 ^ 1 * (2 ^ (3 + k) - 1)) ^^^
      (2 ^ 3 * (2 ^ (3 + k) - 1))).testBit i
  rw [Nat.testBit_two_pow_mul_add _ (by have := Nat.two_pow_pos k; omega)]
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow, testBit_six]
  apply Bool.eq_iff_iff.mpr
  split
  · simp only [xor_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · split <;> simp only [xor_eq_true, Bool.and_eq_true, decide_eq_true_eq] <;> omega

lemma member (r : ℕ) (hr : 3 ≤ r) (s : ℕ) : InA115770 (2 ^ s * (2 ^ r - 1)) := by
  unfold InA115770
  rw [Nat.mul_comm (2 ^ s) (2 ^ r - 1)]
  have hs := congrArg (fun n : ℕ => n <<< s) (merse_xor_base r hr)
  simp only [Nat.shiftLeft_xor_distrib] at hs
  simpa only [Nat.shiftLeft_eq, Nat.mul_assoc] using hs

end OMA.A085588Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a085588.main := by
  intro n hn hp
  obtain ⟨s, r, hr, e⟩ := OMA.A085588Proof.shape n hn hp
  rw [e]
  exact OMA.A085588Proof.member r hr s
