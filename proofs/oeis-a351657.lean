import OMAStatements.S_oeis_a351657
import Mathlib

/-!
# OEIS A351657: the Fibonacci 2^k-step sequence mod 2^k has least period 2^(k-1)(1+2^k)

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Put r = 2^k, L = r+1, and let T be the integer shift-and-sum matrix on blocks, v the initial block.
(1) v, Tv, ..., T^(r-1)v is a basis over every residue ring, so P is a period iff T^P = I modulo r.
(2) T^r = I + T + ... + T^(r-1), hence T^L = 2T^r - I, and T is invertible. (3) Modulo 2, T^L = I
and no smaller positive power is I (by independence of v, ..., T^(r-1)v): the order modulo 2 is
exactly L. (4) Modulo 2, T - I is invertible (the characteristic polynomial f has f(1) = 1 - r odd),
so B = T^r - I and C = T^r(T^r - I) are nonzero modulo 2. (5) T^L = I + 2B and T^(2L) = I + 4C over
the integers, and by induction T^(L*2^s) = I + 2^(s+1) C_s with C_s = C modulo 2: T^(L*2^s) - I is
divisible by 2^(s+1) but not by 2^(s+2). (6) So L*2^(k-1) is a period modulo 2^k; the least period D
divides it and is a multiple of L, D = L*2^j, and j < k-1 is impossible by (5). Hence D =
2^(k-1)(2^k+1).
-/

open OMA.S_oeis_a351657

namespace OMA.A351657Proof

open Polynomial

noncomputable def characteristic (R : Type*) [CommRing R] (r : ℕ) : R[X] :=
  X ^ (r + 1) - 2 * X ^ r + 1

lemma period_iff (r T : ℕ) :
    IsPeriod r T ↔ 0 < T ∧ state r T = state r 0 := by
  constructor
  · rintro ⟨hT, h⟩
    exact ⟨hT, by simpa using h 0⟩
  · rintro ⟨hT, h⟩
    refine ⟨hT, ?_⟩
    intro t
    induction t with
    | zero => simpa using h
    | succ t ih => simp [Nat.succ_add, state, ih]

noncomputable def blockPoly {r : ℕ} (v : Fin r → ZMod r) : (ZMod r)[X] :=
  ofFn r (fun i => v i.rev)

noncomputable def blockForm {r : ℕ} (v : Fin r → ZMod r) : (ZMod r)[X] :=
  (X - 2) * blockPoly v + C (∑ i, v i)



lemma blockPoly_coeff {r : ℕ} (v : Fin r → ZMod r) (i : Fin r) :
    (blockPoly v).coeff i = v i.rev := by
  simp [blockPoly]

lemma blockPoly_step (n : ℕ) (v : Fin (n + 1) → ZMod (n + 1)) :
    blockPoly (step v) = X * blockPoly v - C (v 0) * X ^ (n + 1) +
      C (∑ i, v i) := by
  ext j
  cases j with
  | zero => simp [blockPoly, step, Fin.rev]
  | succ j =>
    by_cases hj : j < n
    · have hj1 : j + 1 < n + 1 := by omega
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X_mul,
        coeff_C, Nat.succ_ne_zero, ite_false, add_zero]
      unfold blockPoly
      rw [ofFn_coeff_eq_val_of_lt _ hj1, ofFn_coeff_eq_val_of_lt _ (by omega)]
      simp only [step, Fin.rev, Fin.val_mk]
      rw [dif_pos (by omega), if_neg (by omega)]
      simp only [mul_zero, sub_zero]
      congr 1
      apply Fin.ext
      simp
      omega
    · by_cases hje : j = n
      · subst j
        simp [blockPoly, ofFn_coeff_eq_zero_of_ge, Fin.rev]
      · have hnj : n + 1 ≤ j := by omega
        simp [blockPoly, ofFn_coeff_eq_zero_of_ge, hnj, show n + 1 ≤ j + 1 by omega, hje]

lemma sum_step (n : ℕ) (v : Fin (n + 1) → ZMod (n + 1)) :
    (∑ i, step v i) = 2 * (∑ i, v i) - v 0 := by
  have h : ∀ i : Fin n, step v i.castSucc = v i.succ := by
    intro i
    simp [step, i.isLt]
    rfl
  have hl : step v (Fin.last n) = ∑ i, v i := by simp [step]
  rw [Fin.sum_univ_castSucc (f := step v)]
  simp only [h, hl]
  rw [Fin.sum_univ_succ (f := v)]
  ring

lemma blockForm_step (n : ℕ) (v : Fin (n + 1) → ZMod (n + 1)) :
    blockForm (step v) = X * blockForm v - C (v 0) * characteristic (ZMod (n + 1)) (n + 1) := by
  rw [blockForm, blockPoly_step, sum_step]
  simp only [map_sub, map_mul, map_ofNat]
  unfold blockForm characteristic
  rw [pow_succ]
  ring

lemma blockPoly_initial (n : ℕ) : blockPoly (state (n + 1) 0) = 1 := by
  ext j
  by_cases hj : j < n + 1
  · simp only [blockPoly, ofFn_coeff_eq_val_of_lt _ hj, state, Fin.rev, Fin.val_mk,
      coeff_one]
    by_cases h0 : j = 0
    · simp [h0]
    · simp [h0, show n - j ≠ n by omega]
  · unfold blockPoly
    rw [ofFn_coeff_eq_zero_of_ge _ (by omega : n + 1 ≤ j)]
    symm
    exact coeff_eq_zero_of_natDegree_lt (by simpa using (show 0 < j by omega))

lemma sum_initial (n : ℕ) : (∑ i, state (n + 1) 0 i) = 1 := by
  have h : ∀ i : Fin n, state (n + 1) 0 i.castSucc = 0 := by
    intro i
    simp only [state, Fin.val_castSucc]
    rw [if_neg (by omega)]
  rw [Fin.sum_univ_castSucc (f := state (n + 1) 0)]
  simp only [h, Finset.sum_const_zero, zero_add]
  simp [state]

lemma blockForm_initial (n : ℕ) : blockForm (state (n + 1) 0) = X - 1 := by
  rw [blockForm, blockPoly_initial, sum_initial]
  simp only [map_one, mul_one]
  ring

lemma blockForm_injective {r : ℕ} :
    Function.Injective (@blockForm r) := by
  intro v w h
  have hs : (∑ i, v i) = ∑ i, w i := by
    have he := congrArg (eval 2) h
    simpa only [blockForm, eval_add, eval_sub, eval_ofNat, eval_mul, eval_X, eval_one, eval_C,
      sub_self, zero_mul, zero_add] using he
  have hp : blockPoly v = blockPoly w := by
    apply (monic_X_sub_C (2 : ZMod r)).isRegular.left
    change (X - 2) * blockPoly v = (X - 2) * blockPoly w
    unfold blockForm at h
    rw [hs] at h
    exact add_right_cancel h
  have hv := injective_ofFn r hp
  funext i
  have he := congrFun hv i.rev
  simpa using he

lemma blockForm_degree (n : ℕ) (v : Fin (n + 1) → ZMod (n + 1)) :
    (blockForm v).natDegree ≤ n + 1 := by
  have hb : (blockPoly v).natDegree ≤ n := by
    have := ofFn_natDegree_lt (by omega : 1 ≤ n + 1) (fun i => v i.rev)
    exact Nat.le_of_lt_succ this
  have hx : (X - 2 : (ZMod (n + 1))[X]).natDegree ≤ 1 := by compute_degree
  unfold blockForm
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_mul_le).trans (by omega)) (by rw [natDegree_C]; omega))


lemma characteristic_degree {R : Type*} [CommRing R] [Nontrivial R] (r : ℕ) :
    (characteristic R r).natDegree = r + 1 := by
  have h : (2 * (X : R[X]) ^ r).natDegree ≤ r := by compute_degree
  have hs : ((X : R[X]) ^ (r + 1) - 2 * X ^ r).natDegree = r + 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp_all
  unfold characteristic
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact hs
  · rw [hs]; simp

lemma characteristic_monic {R : Type*} [CommRing R] [Nontrivial R] (r : ℕ) :
    (characteristic R r).Monic := by
  rw [Monic, leadingCoeff, characteristic_degree]
  simp [characteristic, coeff_one]

abbrev A (R : Type*) [CommRing R] (r : ℕ) := AdjoinRoot (characteristic R r)

noncomputable def root (R : Type*) [CommRing R] (r : ℕ) : A R r :=
  AdjoinRoot.root (characteristic R r)

lemma root_relation {R : Type*} [CommRing R] (r : ℕ) :
    root R r ^ (r + 1) = 2 * root R r ^ r - 1 := by
  have h := AdjoinRoot.mk_self (f := characteristic R r)
  change (AdjoinRoot.mk (characteristic R r))
    (X ^ (r + 1) - 2 * X ^ r + 1) = 0 at h
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] at h
  change root R r ^ (r + 1) - 2 * root R r ^ r + 1 = 0 at h
  linear_combination h

lemma mk_block_state (n t : ℕ) :
    AdjoinRoot.mk (characteristic (ZMod (n + 1)) (n + 1))
      (blockForm (state (n + 1) t)) =
        root (ZMod (n + 1)) (n + 1) ^ t * (root (ZMod (n + 1)) (n + 1) - 1) := by
  induction t with
  | zero => simp [blockForm_initial, root]
  | succ t ih =>
    rw [state, blockForm_step]
    simp only [map_sub, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero, ih]
    change root _ _ * (root _ _ ^ t * (root _ _ - 1)) = _
    rw [pow_succ]
    ring

lemma period_iff_root (n T : ℕ) [Nontrivial (ZMod (n + 1))] :
    IsPeriod (n + 1) T ↔ 0 < T ∧
      root (ZMod (n + 1)) (n + 1) ^ T * (root (ZMod (n + 1)) (n + 1) - 1) =
        root (ZMod (n + 1)) (n + 1) - 1 := by
  rw [period_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h
    have he := mk_block_state n T
    rw [h, blockForm_initial] at he
    simpa [root] using he.symm
  · intro h
    apply blockForm_injective
    have he : AdjoinRoot.mk (characteristic (ZMod (n + 1)) (n + 1))
        (blockForm (state (n + 1) T) - blockForm (state (n + 1) 0)) = 0 := by
      rw [map_sub, mk_block_state, mk_block_state]
      simpa using sub_eq_zero.mpr h
    apply sub_eq_zero.mp
    by_contra hn
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt (characteristic_monic (n + 1)) hn _ he
    rw [characteristic_degree]
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt
      (by have := blockForm_degree n (state (n + 1) T); omega)
      (by have := blockForm_degree n (state (n + 1) 0); omega))

lemma cast_modulus (m r : ℕ) : (m : A (ZMod m) r) = 0 := by
  have h := congrArg (AdjoinRoot.of (characteristic (ZMod m) r)) (ZMod.natCast_self m)
  simpa only [map_natCast, map_zero] using h

lemma root_two_power (r : ℕ) : root (ZMod 2) r ^ (r + 1) = 1 := by
  have h := root_relation (R := ZMod 2) r
  have h2 := cast_modulus 2 r
  linear_combination h + (root (ZMod 2) r ^ r - 1) * h2

lemma small_return_two (r d : ℕ) (hr : 2 ≤ r) (hd : 0 < d) (hdr : d < r + 1) :
    (root (ZMod 2) r ^ d - 1) * (root (ZMod 2) r - 1) ≠ 0 := by
  by_cases h : d < r
  · have hn : ((X : (ZMod 2)[X]) ^ d - 1) * (X - 1) ≠ 0 := by
      apply mul_ne_zero
      · exact X_pow_sub_C_ne_zero hd 1
      · exact X_sub_C_ne_zero 1
    have hb : (((X : (ZMod 2)[X]) ^ d - 1) * (X - 1)).natDegree <
        (characteristic (ZMod 2) r).natDegree := by
      rw [characteristic_degree]
      have : (((X : (ZMod 2)[X]) ^ d - 1) * (X - 1)).natDegree ≤ d + 1 := by
        compute_degree
      omega
    simpa [root] using AdjoinRoot.mk_ne_zero_of_natDegree_lt
      (characteristic_monic r) hn hb
  · have he : d = r := by omega
    subst d
    have hn : (X ^ r + X : (ZMod 2)[X]) ≠ 0 := by
      intro hz
      have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff r) hz
      simp [coeff_X, show 1 ≠ r by omega] at hc
    have hb : (X ^ r + X : (ZMod 2)[X]).natDegree <
        (characteristic (ZMod 2) r).natDegree := by
      rw [characteristic_degree]
      have : (X ^ r + X : (ZMod 2)[X]).natDegree ≤ r := by compute_degree; omega
      omega
    have hn' : root (ZMod 2) r ^ r + root (ZMod 2) r ≠ 0 := by
      simpa [root] using AdjoinRoot.mk_ne_zero_of_natDegree_lt
        (characteristic_monic r) hn hb
    intro hz
    apply hn'
    have hp := root_two_power r
    rw [pow_succ] at hp
    have h2 := cast_modulus 2 r
    linear_combination hp - hz + h2

lemma return_mul {S : Type*} [Monoid S] (t a : S) (D q : ℕ)
    (h : t ^ D * a = a) : t ^ (D * q) * a = a := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, pow_add, mul_assoc, h, ih]

lemma return_mod {S : Type*} [Monoid S] (t a : S) (D T : ℕ)
    (h : t ^ D * a = a) : t ^ T * a = t ^ (T % D) * a := by
  conv_lhs => rw [← Nat.mod_add_div T D]
  rw [pow_add, mul_assoc, return_mul t a D (T / D) h]

lemma two_dvd_return (r T : ℕ) (hr : 2 ≤ r)
    (h : root (ZMod 2) r ^ T * (root (ZMod 2) r - 1) = root (ZMod 2) r - 1) :
    r + 1 ∣ T := by
  have hp : root (ZMod 2) r ^ (r + 1) * (root (ZMod 2) r - 1) =
      root (ZMod 2) r - 1 := by rw [root_two_power, one_mul]
  rw [return_mod _ _ (r + 1) T hp] at h
  apply Nat.dvd_of_mod_eq_zero
  by_contra hz
  apply small_return_two r (T % (r + 1)) hr (Nat.pos_of_ne_zero hz)
    (Nat.mod_lt _ (by omega))
  linear_combination h

noncomputable def reduction {m : ℕ} (hm : 2 ∣ m) (r : ℕ) :
    A (ZMod m) r →+* A (ZMod 2) r :=
  AdjoinRoot.map (ZMod.castHom hm (ZMod 2))
    (characteristic (ZMod m) r) (characteristic (ZMod 2) r)
    (by simp [characteristic])

@[simp] lemma reduction_root {m : ℕ} (hm : 2 ∣ m) (r : ℕ) :
    reduction hm r (root (ZMod m) r) = root (ZMod 2) r := by
  simp [reduction, AdjoinRoot.map, root]

lemma reduction_mk {m : ℕ} (hm : 2 ∣ m) (r : ℕ) (p : (ZMod m)[X]) :
    reduction hm r (AdjoinRoot.mk (characteristic (ZMod m) r) p) =
      AdjoinRoot.mk (characteristic (ZMod 2) r) (p.map (ZMod.castHom hm (ZMod 2))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [reduction, AdjoinRoot.map, AdjoinRoot.lift_mk, eval₂_C,
      RingHom.comp_apply, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, AdjoinRoot.mk_X,
      AdjoinRoot.lift_root]
    rfl

lemma scalar_reduction {m n : ℕ} [NeZero m] (hm : 2 ∣ m) (hn : 0 < n)
    (hd : 2 * n ∣ m) (z : ZMod m) (hz : (n : ZMod m) * z = 0) :
    ZMod.castHom hm (ZMod 2) z = 0 := by
  have hd' : m ∣ n * z.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa using hz
  have hc : 2 ∣ z.val := by
    apply Nat.dvd_of_mul_dvd_mul_left hn
    simpa [Nat.mul_comm] using hd.trans hd'
  rw [← ZMod.natCast_zmod_val z, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hc

lemma annihilator_reduction {m n : ℕ} [NeZero m] [Nontrivial (ZMod m)]
    (hm : 2 ∣ m) (hn : 0 < n) (hd : 2 * n ∣ m) (r : ℕ)
    (a : A (ZMod m) r) (ha : (n : A (ZMod m) r) * a = 0) :
    reduction hm r a = 0 := by
  let f := characteristic (ZMod m) r
  let H := AdjoinRoot.modByMonicHom (characteristic_monic (R := ZMod m) r)
  have hs : (n : ZMod m) • a = 0 := by
    simpa only [Algebra.smul_def, map_natCast] using ha
  have hp : (n : ZMod m) • H a = 0 := by
    simpa only [map_smul, map_zero] using congrArg H hs
  have hmap : (H a).map (ZMod.castHom hm (ZMod 2)) = 0 := by
    ext i
    have hc := congrArg (fun p : (ZMod m)[X] => p.coeff i) hp
    simp only [coeff_smul, smul_eq_mul, coeff_zero] at hc
    simpa using scalar_reduction hm hn hd ((H a).coeff i) hc
  have he : AdjoinRoot.mk f (H a) = a := AdjoinRoot.mk_leftInverse _ a
  rw [← he, reduction_mk, hmap, map_zero]

def liftCoeff {S : Type*} [CommRing S] (b : S) : ℕ → S
  | 0 => b
  | s + 1 => liftCoeff b s + 2 ^ s * (liftCoeff b s) ^ 2

lemma lift_power {S : Type*} [CommRing S] (t b : S) (L : ℕ)
    (h : t ^ L = 1 + 2 * b) (s : ℕ) :
    t ^ (L * 2 ^ s) = 1 + 2 ^ (s + 1) * liftCoeff b s := by
  induction s with
  | zero => simpa [liftCoeff] using h
  | succ s ih =>
    rw [pow_succ (n := s), ← Nat.mul_assoc, pow_mul, ih, liftCoeff]
    rw [pow_succ, pow_succ]
    ring

lemma liftCoeff_reduction {m : ℕ} (hm : 2 ∣ m) (r s : ℕ) :
    reduction hm r (liftCoeff (root (ZMod m) r ^ r - 1) s) =
      if s = 0 then root (ZMod 2) r ^ r - 1
      else root (ZMod 2) r ^ r * (root (ZMod 2) r ^ r - 1) := by
  induction s with
  | zero => simp [liftCoeff]
  | succ s ih =>
    simp only [liftCoeff, map_add, map_mul, map_pow, map_ofNat, ih]
    rw [if_neg (by omega : s + 1 ≠ 0)]
    by_cases hs : s = 0
    · subst s
      simp only [ite_true, pow_zero, one_mul]
      ring
    · have h2 : (2 : A (ZMod 2) r) = 0 := by
        simpa only [Nat.cast_ofNat] using cast_modulus 2 r
      rw [if_neg hs, h2, zero_pow hs, zero_mul, add_zero]

lemma lifted_nonzero {m : ℕ} [NeZero m] [Nontrivial (ZMod m)] (hm : 2 ∣ m)
    (r s : ℕ) (hr : 2 ≤ r) (hd : 2 * 2 ^ (s + 1) ∣ m) :
    (root (ZMod m) r ^ ((r + 1) * 2 ^ s) - 1) * (root (ZMod m) r - 1) ≠ 0 := by
  have hrel : root (ZMod m) r ^ (r + 1) = 1 + 2 * (root (ZMod m) r ^ r - 1) := by
    linear_combination root_relation (R := ZMod m) r
  rw [lift_power _ _ _ hrel, add_sub_cancel_left, mul_assoc]
  intro hz
  have hz' : ((2 ^ (s + 1) : ℕ) : A (ZMod m) r) *
      (liftCoeff (root (ZMod m) r ^ r - 1) s * (root (ZMod m) r - 1)) = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hz
  have he := annihilator_reduction hm (by positivity : 0 < 2 ^ (s + 1)) hd r _ hz'
  rw [map_mul, liftCoeff_reduction, map_sub, reduction_root, map_one] at he
  have hb := small_return_two r r hr (by omega) (by omega)
  by_cases hs : s = 0
  · rw [if_pos hs] at he
    exact hb he
  · rw [if_neg hs] at he
    apply hb
    have hc := congrArg (fun z => root (ZMod 2) r * z) he
    have hp := root_two_power r
    rw [pow_succ] at hp
    calc
      (root (ZMod 2) r ^ r - 1) * (root (ZMod 2) r - 1) =
          (root (ZMod 2) r ^ r * root (ZMod 2) r) *
            ((root (ZMod 2) r ^ r - 1) * (root (ZMod 2) r - 1)) := by rw [hp, one_mul]
      _ = root (ZMod 2) r *
          (root (ZMod 2) r ^ r * (root (ZMod 2) r ^ r - 1) *
            (root (ZMod 2) r - 1)) := by ring
      _ = 0 := by simpa using hc

lemma upper_power (k r : ℕ) (hk : 1 ≤ k) :
    root (ZMod (2 ^ k)) r ^ ((r + 1) * 2 ^ (k - 1)) = 1 := by
  have hrel : root (ZMod (2 ^ k)) r ^ (r + 1) =
      1 + 2 * (root (ZMod (2 ^ k)) r ^ r - 1) := by
    linear_combination root_relation (R := ZMod (2 ^ k)) r
  rw [lift_power _ _ _ hrel, Nat.sub_add_cancel hk]
  have hz : (2 : A (ZMod (2 ^ k)) r) ^ k = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using cast_modulus (2 ^ k) r
  rw [hz, zero_mul, add_zero]

lemma least_return {S : Type*} [Monoid S] (t a : S) (L e : ℕ) (hL : 0 < L)
    (hu : t ^ (L * 2 ^ e) * a = a)
    (hd : ∀ T, 0 < T → t ^ T * a = a → L ∣ T)
    (hn : ∀ j, j < e → t ^ (L * 2 ^ j) * a ≠ a) :
    IsLeast {T : ℕ | 0 < T ∧ t ^ T * a = a} (L * 2 ^ e) := by
  classical
  have hex : ∃ T : ℕ, 0 < T ∧ t ^ T * a = a := ⟨L * 2 ^ e, by positivity, hu⟩
  let D := Nat.find hex
  have hD : 0 < D ∧ t ^ D * a = a := Nat.find_spec hex
  have hmin : ∀ T, 0 < T → t ^ T * a = a → D ≤ T := by
    intro T hT he
    exact Nat.find_min' hex ⟨hT, he⟩
  have hDM : D ∣ L * 2 ^ e := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra hz
    have he : t ^ ((L * 2 ^ e) % D) * a = a := by
      rw [← return_mod t a D (L * 2 ^ e) hD.2]
      exact hu
    have := hmin _ (Nat.pos_of_ne_zero hz) he
    have := Nat.mod_lt (L * 2 ^ e) hD.1
    omega
  obtain ⟨q, hq⟩ := hd D hD.1 hD.2
  have hqdiv : q ∣ 2 ^ e := by
    apply Nat.dvd_of_mul_dvd_mul_left hL
    rwa [← hq]
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hqdiv
  have hje : j = e := by
    by_contra hne
    apply hn j (by omega)
    simpa [hq, he] using hD.2
  have hDe : D = L * 2 ^ e := by rw [hq, he, hje]
  refine ⟨⟨by positivity, hu⟩, ?_⟩
  intro T hT
  rw [← hDe]
  exact hmin T hT.1 hT.2

lemma least_root (k : ℕ) (hk : 1 ≤ k) :
    IsLeast {T : ℕ | 0 < T ∧
      root (ZMod (2 ^ k)) (2 ^ k) ^ T * (root (ZMod (2 ^ k)) (2 ^ k) - 1) =
        root (ZMod (2 ^ k)) (2 ^ k) - 1}
      ((2 ^ k + 1) * 2 ^ (k - 1)) := by
  have hr : 2 ≤ 2 ^ k := Nat.le_pow (by omega : 0 < k)
  let : Fact (1 < 2 ^ k) := ⟨by omega⟩
  have hm : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega : k ≠ 0)
  apply least_return _ _ (2 ^ k + 1) (k - 1) (by positivity)
  · rw [upper_power k (2 ^ k) hk, one_mul]
  · intro T _ hT
    apply two_dvd_return (2 ^ k) T hr
    have he := congrArg (reduction hm (2 ^ k)) hT
    simpa only [map_mul, map_pow, map_sub, map_one, reduction_root] using he
  · intro j hj hT
    have hd : 2 * 2 ^ (j + 1) ∣ 2 ^ k := by
      rw [← pow_succ']
      exact pow_dvd_pow 2 (by omega : j + 1 + 1 ≤ k)
    apply lifted_nonzero hm (2 ^ k) j hr hd
    linear_combination hT

lemma period_iff_root' (r T : ℕ) (hr : 0 < r) [Nontrivial (ZMod r)] :
    IsPeriod r T ↔ 0 < T ∧ root (ZMod r) r ^ T * (root (ZMod r) r - 1) =
      root (ZMod r) r - 1 := by
  cases r with
  | zero => omega
  | succ n => exact period_iff_root n T

end OMA.A351657Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a351657.main := by
  intro k hk
  have hr : 2 ≤ 2 ^ k := Nat.le_pow (by omega : 0 < k)
  let : Fact (1 < 2 ^ k) := ⟨by omega⟩
  have h := OMA.A351657Proof.least_root k hk
  have he : {T : ℕ | IsPeriod (2 ^ k) T} = {T : ℕ | 0 < T ∧
      OMA.A351657Proof.root (ZMod (2 ^ k)) (2 ^ k) ^ T *
        (OMA.A351657Proof.root (ZMod (2 ^ k)) (2 ^ k) - 1) =
          OMA.A351657Proof.root (ZMod (2 ^ k)) (2 ^ k) - 1} := by
    ext T
    exact OMA.A351657Proof.period_iff_root' (2 ^ k) T (by omega)
  rw [he]
  simpa only [Nat.add_comm, Nat.mul_comm] using h
