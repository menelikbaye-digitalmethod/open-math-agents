import OMAStatements.S_oeis_a266883
import Mathlib

/-!
# OEIS A266883: the coefficient of q^d in Sum_{n>=1} q^n Prod_{k>=2n-1} (1 - q^k) is 1 for d = m(4m+1)+1 and 0 otherwise

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. All series are formal. (1) Finite q-binomial theorem: prod_{j<M} (1 + z Q^j) = sum_r z^r
Q^(r(r-1)/2) G(M,r), with the Gaussian polynomials G(M+1,r) = G(M,r) + Q^(M+1-r) G(M,r-1). (2)
Centering at M = 2N and letting N grow gives, coefficient by coefficient, the triple-product
identities E(t^4) * prod_{j>=0} (1 + e t^(2j+1)) = sum_{k in Z} e^k t^(2k^2-k) for e = 1 and e = -1,
where E(Q) = prod_{j>=1} (1 - Q^j). (3) With E_m(q) = prod_{j<=m} (1 - q^j): sum_m z^m / E_m(q) = 1
/ prod_{j>=0} (1 - z q^j), since both sides satisfy (1 - z) H(z) = H(qz) with constant term 1. (4)
The tails are prod_{k>=2n-1} (1 - q^k) = E(q)/E_(2n-2)(q), so with q = t^2 the series is (t^2
E(t^2)/2) (H(t) + H(-t)) = (t^2/2) E(t^4) (P_+ + P_-), where P_e = prod_{j>=0} (1 + e t^(2j+1)); by
(2) this is the sum of t^(2k^2-k+2) over even k. Putting k = -2m and comparing powers of q = t^2
gives sum over integers m of q^(m(4m+1)+1), and the exponents are pairwise different.
-/

open OMA.S_oeis_a266883

namespace OMA.A266883Proof

/-
This proof uses only finite polynomials over the integers.

The Gaussian recurrence proves the homogeneous finite q-binomial theorem.
Its centered specialization gives a finite sum with exponents k * (2 * k - 1).
CoeffEq records equality of coefficients up to a chosen bound. Gaussian
polynomials supply finite approximations to inverses of Euler products, and
the centered Gaussian factors disappear after multiplication by the Euler
product at sufficiently low degrees.

The finite reciprocal sum telescopes under multiplication by successive odd
factors. This identifies its Euler-product multiple with the odd plus-product.
Taking even coefficients, using Polynomial.expand, recovers exactly the tail
sum in expansionCoeff. In the centered sum, an even exponent forces k = -2*m,
and the remaining exponent is m * (4*m + 1) + 1. The exponents are distinct.

This implements the supplied q-binomial proof with finite coefficient
agreement instead of infinite products, rational functions, or division by 2.
-/

noncomputable def euler (q : Polynomial ℤ) (n : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range n, (1 - q ^ (i + 1))

lemma euler_zero (q : Polynomial ℤ) : euler q 0 = 1 := by
  simp [euler]

lemma euler_succ (q : Polynomial ℤ) (n : ℕ) :
    euler q (n + 1) = euler q n * (1 - q ^ (n + 1)) := by
  simp [euler, Finset.prod_range_succ]

noncomputable def gaussian (q : Polynomial ℤ) : ℕ → ℕ → Polynomial ℤ
  | 0, r => if r = 0 then 1 else 0
  | _n + 1, 0 => 1
  | n + 1, r + 1 => gaussian q n (r + 1) + q ^ (n - r) * gaussian q n r

lemma gaussian_zero (q : Polynomial ℤ) (n : ℕ) : gaussian q n 0 = 1 := by
  cases n <;> simp [gaussian]

lemma gaussian_gt (q : Polynomial ℤ) {n r : ℕ} (h : n < r) :
    gaussian q n r = 0 := by
  induction n generalizing r with
  | zero => simp [gaussian, Nat.ne_of_gt h]
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r => simp [gaussian, ih (by omega : n < r + 1), ih (by omega : n < r)]

lemma gaussian_diag (q : Polynomial ℤ) (n : ℕ) : gaussian q n n = 1 := by
  induction n with
  | zero => simp [gaussian]
  | succ n ih => simp [gaussian, gaussian_gt q (Nat.lt_succ_self n), ih]

lemma gaussian_euler (q : Polynomial ℤ) {n r : ℕ} (h : r ≤ n) :
    gaussian q n r * euler q r * euler q (n - r) = euler q n := by
  induction n generalizing r with
  | zero =>
    obtain rfl : r = 0 := by omega
    simp [gaussian, euler]
  | succ n ih =>
    cases r with
    | zero => simp [gaussian_zero, euler_zero]
    | succ r =>
      by_cases hr : r = n
      · subst r; simp [gaussian_diag, euler_zero]
      have hrn : r + 1 ≤ n := by omega
      have hnr : n + 1 - (r + 1) = n - (r + 1) + 1 := by omega
      have hpow : n - (r + 1) + 1 = n - r := by omega
      have hsum : n - r + (r + 1) = n + 1 := by omega
      have h1 := ih hrn
      have h2 := ih (show r ≤ n by omega)
      rw [gaussian, hnr, euler_succ, hpow]
      calc
        _ = (gaussian q n (r + 1) * euler q (r + 1) * euler q (n - (r + 1))) *
            (1 - q ^ (n - r)) + q ^ (n - r) *
            (gaussian q n r * euler q r * euler q (n - r)) * (1 - q ^ (r + 1)) := by
          rw [show n - r = n - (r + 1) + 1 by omega, euler_succ, euler_succ]
          ring
        _ = euler q n * (1 - q ^ (n - r)) +
            q ^ (n - r) * euler q n * (1 - q ^ (r + 1)) := by rw [h1, h2]
        _ = euler q (n + 1) := by
          rw [euler_succ, ← hsum, pow_add]
          ring

noncomputable def binomialTerm (q a b : Polynomial ℤ) (n r : ℕ) : Polynomial ℤ :=
  a ^ (n - r) * b ^ r * q ^ (r.choose 2) * gaussian q n r

lemma binomialTerm_zero (q a b : Polynomial ℤ) (n : ℕ) :
    binomialTerm q a b n 0 = a ^ n := by
  simp [binomialTerm, gaussian_zero]

lemma binomialTerm_gt (q a b : Polynomial ℤ) {n r : ℕ} (h : n < r) :
    binomialTerm q a b n r = 0 := by
  simp [binomialTerm, gaussian_gt q h]

lemma choose_two_succ (r : ℕ) : (r + 1).choose 2 = r.choose 2 + r := by
  simp [Nat.choose_succ_succ, add_comm]

lemma binomialTerm_succ (q a b : Polynomial ℤ) {n r : ℕ} (h : r ≤ n) :
    binomialTerm q a b (n + 1) (r + 1) =
      a * binomialTerm q a b n (r + 1) + b * q ^ n * binomialTerm q a b n r := by
  have hsub : n + 1 - (r + 1) = n - r := by omega
  have hpow : q ^ r * q ^ (n - r) = q ^ n := by
    rw [← pow_add, Nat.add_sub_of_le h]
  by_cases hr : r = n
  · subst r
    simp [binomialTerm, gaussian_diag, gaussian_gt q (Nat.lt_succ_self n),
      choose_two_succ, pow_add, pow_succ]
    ring
  have hsub' : n - r = n - (r + 1) + 1 := by omega
  unfold binomialTerm
  rw [gaussian, hsub, choose_two_succ, pow_add, pow_succ b]
  calc
    _ = a ^ (n - r) * b ^ r * b * q ^ (r.choose 2) * q ^ r * gaussian q n (r + 1) +
        a ^ (n - r) * b ^ r * b * q ^ (r.choose 2) * (q ^ r * q ^ (n - r)) * gaussian q n r := by
      ring
    _ = a * (a ^ (n - (r + 1)) * (b ^ r * b) *
          (q ^ (r.choose 2) * q ^ r) * gaussian q n (r + 1)) +
        b * q ^ n * (a ^ (n - r) * b ^ r * q ^ (r.choose 2) * gaussian q n r) := by
      rw [hpow, hsub', pow_succ]
      ring
    _ = _ := by simp only [pow_add, pow_zero, one_mul]

lemma finite_q_binomial (q a b : Polynomial ℤ) (n : ℕ) :
    (∏ j ∈ Finset.range n, (a + b * q ^ j)) =
      ∑ r ∈ Finset.range (n + 1), binomialTerm q a b n r := by
  induction n with
  | zero => simp [binomialTerm, gaussian]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    have hs : (∑ r ∈ Finset.range (n + 1), binomialTerm q a b (n + 1) (r + 1)) =
        ∑ r ∈ Finset.range (n + 1),
          (a * binomialTerm q a b n (r + 1) + b * q ^ n * binomialTerm q a b n r) := by
      apply Finset.sum_congr rfl
      intro r hr
      exact binomialTerm_succ q a b (by simpa using hr)
    rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, binomialTerm_zero]
    have ht : (∑ r ∈ Finset.range (n + 1), binomialTerm q a b n (r + 1)) + a ^ n =
        ∑ r ∈ Finset.range (n + 1), binomialTerm q a b n r := by
      rw [← binomialTerm_zero q a b n, ← Finset.sum_range_succ', Finset.sum_range_succ,
        binomialTerm_gt q a b (Nat.lt_succ_self n), add_zero]
    rw [pow_succ]
    calc
      _ = a * ((∑ r ∈ Finset.range (n + 1), binomialTerm q a b n (r + 1)) + a ^ n) +
          b * q ^ n * (∑ r ∈ Finset.range (n + 1), binomialTerm q a b n r) := by
        rw [ht]
        ring
      _ = _ := by ring

noncomputable def tail (a n : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.Icc a n, (1 - (Polynomial.X : Polynomial ℤ) ^ k)

lemma tail_succ (a n : ℕ) (h : a ≤ n + 1) :
    tail a (n + 1) = tail a n * (1 - (Polynomial.X : Polynomial ℤ) ^ (n + 1)) := by
  exact Finset.prod_Icc_succ_top h _

lemma tail_empty (a n : ℕ) (h : n < a) : tail a n = 1 := by
  simp [tail, Finset.Icc_eq_empty_of_lt h]

lemma coeff_mul_one_sub_high (p : Polynomial ℤ) {d k : ℕ} (h : d < k) :
    (p * (1 - (Polynomial.X : Polynomial ℤ) ^ k)).coeff d = p.coeff d := by
  simp [mul_sub, Polynomial.coeff_mul_X_pow', Nat.not_le.mpr h]

lemma coeff_mul_tail (p : Polynomial ℤ) (d a n : ℕ) (h : d ≤ n) :
    (p * tail a n).coeff d = (p * tail a d).coeff d := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    by_cases ha : a ≤ n + 1
    · rw [tail_succ a n ha, ← mul_assoc, coeff_mul_one_sub_high _ (by omega), ih]
    · rw [tail_empty a (n + 1) (by omega), tail_empty a d (by omega)]

lemma coeff_truncated_sum (d n : ℕ) (h : d ≤ n) :
    (∑ r ∈ Finset.Icc 1 n, (Polynomial.X : Polynomial ℤ) ^ r *
      tail (2 * r - 1) n).coeff d = expansionCoeff d := by
  unfold expansionCoeff
  change (∑ r ∈ Finset.Icc 1 n, (Polynomial.X : Polynomial ℤ) ^ r *
      tail (2 * r - 1) n).coeff d =
    (∑ r ∈ Finset.Icc 1 d, (Polynomial.X : Polynomial ℤ) ^ r * tail (2 * r - 1) d).coeff d
  simp only [Polynomial.finsetSum_coeff]
  calc
    _ = ∑ r ∈ Finset.Icc 1 d, ((Polynomial.X : Polynomial ℤ) ^ r * tail (2 * r - 1) n).coeff d := by
      symm
      apply Finset.sum_subset (Finset.Icc_subset_Icc (by rfl) h)
      intro r hr hrd
      have hd : d < r := by
        simp only [Finset.mem_Icc] at hr hrd
        omega
      simp [Polynomial.coeff_X_pow_mul', Nat.not_le.mpr hd]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      exact coeff_mul_tail _ d _ n h

def exponent (m : ℤ) : ℕ := (m * (4 * m + 1) + 1).toNat

lemma exponent_positive (m : ℤ) : 0 < m * (4 * m + 1) + 1 := by
  nlinarith [sq_nonneg (8 * m + 1)]

lemma exponent_cast (m : ℤ) : (exponent m : ℤ) = m * (4 * m + 1) + 1 := by
  exact Int.toNat_of_nonneg (le_of_lt (exponent_positive m))

lemma exponent_injective : Function.Injective exponent := by
  intro m k h
  have he : m * (4 * m + 1) + 1 = k * (4 * k + 1) + 1 := by
    simpa only [exponent_cast] using congrArg (fun n : ℕ => (n : ℤ)) h
  have hf : (m - k) * (4 * (m + k) + 1) = 0 := by nlinarith [he]
  rcases mul_eq_zero.mp hf with hmk | hmk
  · omega
  · omega

lemma exponent_bounds {d : ℕ} {m : ℤ} (h : exponent m = d) :
    -(d : ℤ) ≤ m ∧ m ≤ (d : ℤ) := by
  have he := exponent_cast m
  rw [h] at he
  constructor
  · nlinarith [sq_nonneg (4 * m + 1)]
  · nlinarith [sq_nonneg m]

lemma support_iff (d : ℕ) :
    (∃ m : ℤ, (d : ℤ) = m * (4 * m + 1) + 1) ↔ ∃ m : ℤ, exponent m = d := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    exact_mod_cast (exponent_cast m).trans hm.symm
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [← hm, exponent_cast]⟩

noncomputable def supportCoeff (d : ℕ) : ℤ :=
  ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), if exponent m = d then 1 else 0

lemma supportCoeff_of_mem (d : ℕ) (h : ∃ m : ℤ, exponent m = d) : supportCoeff d = 1 := by
  obtain ⟨m, hm⟩ := h
  have hb := exponent_bounds hm
  unfold supportCoeff
  rw [Finset.sum_eq_single m]
  · simp [hm]
  · intro k hk hkm
    have : exponent k ≠ d := fun hk => hkm (exponent_injective (hk.trans hm.symm))
    simp [this]
  · intro hnot
    exact (hnot (Finset.mem_Icc.mpr hb)).elim

lemma supportCoeff_of_not_mem (d : ℕ) (h : ¬ ∃ m : ℤ, exponent m = d) : supportCoeff d = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  simp only [if_neg (show exponent m ≠ d from fun he => h ⟨m, he⟩)]

lemma choose_two_identity (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [choose_two_succ]; nlinarith

def centerShift (n : ℕ) : ℕ := n + 4 * n.choose 2 + 4 * n * n

def centerExponent (n r : ℕ) : ℕ :=
  (((r : ℤ) - n) * (2 * ((r : ℤ) - n) - 1)).toNat

lemma centerExponent_cast (n r : ℕ) :
    (centerExponent n r : ℤ) = ((r : ℤ) - n) * (2 * ((r : ℤ) - n) - 1) := by
  apply Int.toNat_of_nonneg
  have h : (r : ℤ) - n ≤ 0 ∨ 1 ≤ (r : ℤ) - n := by omega
  rcases h with h | h <;> nlinarith

lemma center_exponent_identity (n r : ℕ) (h : r ≤ 2 * n) :
    4 * n * (2 * n - r) + r + 4 * r.choose 2 = centerShift n + centerExponent n r := by
  have hn : (2 : ℤ) * (n.choose 2 : ℤ) + n = (n : ℤ) * n := by
    exact_mod_cast choose_two_identity n
  have hr : (2 : ℤ) * (r.choose 2 : ℤ) + r = (r : ℤ) * r := by
    exact_mod_cast choose_two_identity r
  apply Int.ofNat_injective
  change ((4 * n * (2 * n - r) + r + 4 * r.choose 2 : ℕ) : ℤ) =
    ((centerShift n + centerExponent n r : ℕ) : ℤ)
  simp only [centerShift, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub h, centerExponent_cast]
  nlinarith

lemma center_low_product (x : Polynomial ℤ) (n : ℕ) :
    (∏ j ∈ Finset.range n, (x ^ (4 * n) + x ^ (4 * j + 1))) =
      x ^ (n + 4 * n.choose 2) * ∏ j ∈ Finset.range n, (1 + x ^ (4 * j + 3)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [Finset.prod_range_succ']
    have ht (j : ℕ) : x ^ (4 * (n + 1)) + x ^ (4 * (j + 1) + 1) =
        x ^ 4 * (x ^ (4 * n) + x ^ (4 * j + 1)) := by ring_nf
    simp_rw [ht]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ih,
      Finset.prod_range_succ, choose_two_succ]
    ring_nf

lemma center_high_product (x : Polynomial ℤ) (n : ℕ) :
    (∏ j ∈ Finset.range n, (x ^ (4 * n) + x ^ (4 * (n + j) + 1))) =
      x ^ (4 * n * n) * ∏ j ∈ Finset.range n, (1 + x ^ (4 * j + 1)) := by
  have ht (j : ℕ) : x ^ (4 * n) + x ^ (4 * (n + j) + 1) =
      x ^ (4 * n) * (1 + x ^ (4 * j + 1)) := by ring_nf
  simp_rw [ht]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]

lemma center_product (x : Polynomial ℤ) (n : ℕ) :
    (∏ j ∈ Finset.range (2 * n), (x ^ (4 * n) + x ^ (4 * j + 1))) =
      x ^ centerShift n *
        ((∏ j ∈ Finset.range n, (1 + x ^ (4 * j + 1))) *
          ∏ j ∈ Finset.range n, (1 + x ^ (4 * j + 3))) := by
  have hsplit : (∏ j ∈ Finset.range (2 * n), (x ^ (4 * n) + x ^ (4 * j + 1))) =
      (∏ j ∈ Finset.range n, (x ^ (4 * n) + x ^ (4 * j + 1))) *
        ∏ j ∈ Finset.range n, (x ^ (4 * n) + x ^ (4 * (n + j) + 1)) := by
    simpa [two_mul, add_comm] using
      (Finset.prod_range_add (fun j => x ^ (4 * n) + x ^ (4 * j + 1)) n n)
  rw [hsplit, center_low_product, center_high_product]
  simp only [centerShift, pow_add]
  ring

lemma finite_centered_identity (n : ℕ) :
    ((∏ j ∈ Finset.range n, (1 + (Polynomial.X : Polynomial ℤ) ^ (4 * j + 1))) *
      ∏ j ∈ Finset.range n, (1 + (Polynomial.X : Polynomial ℤ) ^ (4 * j + 3))) =
    ∑ r ∈ Finset.range (2 * n + 1),
      (Polynomial.X : Polynomial ℤ) ^ centerExponent n r *
        gaussian ((Polynomial.X : Polynomial ℤ) ^ 4) (2 * n) r := by
  apply mul_left_cancel₀ (pow_ne_zero (centerShift n) Polynomial.X_ne_zero)
  rw [← center_product]
  have ht : (∏ j ∈ Finset.range (2 * n),
      ((Polynomial.X : Polynomial ℤ) ^ (4 * n) + (Polynomial.X : Polynomial ℤ) ^ (4 * j + 1))) =
    ∏ j ∈ Finset.range (2 * n),
      ((Polynomial.X : Polynomial ℤ) ^ (4 * n) + Polynomial.X * (Polynomial.X ^ 4) ^ j) := by
    apply Finset.prod_congr rfl
    intro j hj
    ring_nf
  rw [ht, finite_q_binomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have h : r ≤ 2 * n := by simpa using hr
  unfold binomialTerm
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, center_exponent_identity n r h, pow_add]
  ring


def CoeffEq (d : ℕ) (p q : Polynomial ℤ) : Prop :=
  ∀ k ≤ d, p.coeff k = q.coeff k

lemma CoeffEq.refl (d : ℕ) (p : Polynomial ℤ) : CoeffEq d p p := fun _ _ => rfl

lemma CoeffEq.symm {d : ℕ} {p q : Polynomial ℤ} (h : CoeffEq d p q) : CoeffEq d q p :=
  fun k hk => (h k hk).symm

lemma CoeffEq.trans {d : ℕ} {p q r : Polynomial ℤ}
    (h : CoeffEq d p q) (h' : CoeffEq d q r) : CoeffEq d p r :=
  fun k hk => (h k hk).trans (h' k hk)

lemma CoeffEq.add {d : ℕ} {p q r s : Polynomial ℤ}
    (h : CoeffEq d p q) (h' : CoeffEq d r s) : CoeffEq d (p + r) (q + s) := by
  intro k hk
  simp only [Polynomial.coeff_add, h k hk, h' k hk]

lemma CoeffEq.mul {d : ℕ} {p q r s : Polynomial ℤ}
    (h : CoeffEq d p q) (h' : CoeffEq d r s) : CoeffEq d (p * r) (q * s) := by
  intro k hk
  simp only [Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hij
  have hij' : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [h i (by omega), h' j (by omega)]

lemma CoeffEq.sum {ι : Type*} {d : ℕ} (s : Finset ι) (p q : ι → Polynomial ℤ)
    (h : ∀ i ∈ s, CoeffEq d (p i) (q i)) : CoeffEq d (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  intro k hk
  simp only [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  exact h i hi k hk

lemma coeff_mul_range (p q : Polynomial ℤ) (k : ℕ) :
    (p * q).coeff k = ∑ i ∈ Finset.range (k + 1), p.coeff i * q.coeff (k - i) := by
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map]
  simp only [Finset.sum_map]
  rfl

lemma CoeffEq.cancel {d : ℕ} {p q f : Polynomial ℤ}
    (hf : f.coeff 0 = 1) (h : CoeffEq d (p * f) (q * f)) : CoeffEq d p q := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have he := h k hk
    rw [coeff_mul_range, coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_succ] at he
    have hs : (∑ i ∈ Finset.range k, p.coeff i * f.coeff (k - i)) =
        ∑ i ∈ Finset.range k, q.coeff i * f.coeff (k - i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      rw [ih i hik (by omega)]
    simpa only [hs, Nat.sub_self, hf, mul_one, add_left_cancel_iff] using he

lemma high_power_mul (d k : ℕ) (h : d < k) (p : Polynomial ℤ) :
    CoeffEq d ((Polynomial.X : Polynomial ℤ) ^ k * p) 0 := by
  intro i hi
  simp [Polynomial.coeff_X_pow_mul', show ¬ k ≤ i by omega]

lemma euler_coeff_zero (s n : ℕ) (hs : 0 < s) :
    (euler ((Polynomial.X : Polynomial ℤ) ^ s) n).coeff 0 = 1 := by
  induction n with
  | zero => simp [euler_zero]
  | succ n ih =>
    rw [euler_succ, Polynomial.mul_coeff_zero, ih]
    simp [← pow_mul, Polynomial.coeff_X_pow, Nat.ne_of_gt hs]

lemma euler_stable (s d m n : ℕ) (hs : 0 < s) (hd : d ≤ m) (hm : m ≤ n) :
    CoeffEq d (euler ((Polynomial.X : Polynomial ℤ) ^ s) n)
      (euler ((Polynomial.X : Polynomial ℤ) ^ s) m) := by
  induction n, hm using Nat.le_induction with
  | base => exact CoeffEq.refl _ _
  | succ n hn ih =>
    intro k hk
    rw [euler_succ, ← pow_mul, coeff_mul_one_sub_high _ (by nlinarith)]
    exact ih k hk

noncomputable def inverseEuler (s d m : ℕ) : Polynomial ℤ :=
  gaussian ((Polynomial.X : Polynomial ℤ) ^ s) (d + m) m

lemma inverseEuler_spec (s d m : ℕ) (hs : 0 < s) :
    CoeffEq d (inverseEuler s d m * euler ((Polynomial.X : Polynomial ℤ) ^ s) m) 1 := by
  apply CoeffEq.cancel (f := euler ((Polynomial.X : Polynomial ℤ) ^ s) d)
    (euler_coeff_zero s d hs)
  have he := gaussian_euler ((Polynomial.X : Polynomial ℤ) ^ s) (show m ≤ d + m by omega)
  rw [show d + m - m = d by omega] at he
  intro k hk
  change (gaussian ((Polynomial.X : Polynomial ℤ) ^ s) (d + m) m *
      euler ((Polynomial.X : Polynomial ℤ) ^ s) m *
      euler ((Polynomial.X : Polynomial ℤ) ^ s) d).coeff k = _
  rw [he, one_mul]
  exact euler_stable s d d (d + m) hs le_rfl (by omega) k hk

lemma inverseEuler_zero (s d : ℕ) : inverseEuler s d 0 = 1 := by
  simp [inverseEuler, gaussian_zero]

lemma inverseEuler_step (s d m : ℕ) (hs : 0 < s) :
    CoeffEq d (inverseEuler s d (m + 1) *
      (1 - (Polynomial.X : Polynomial ℤ) ^ (s * (m + 1)))) (inverseEuler s d m) := by
  apply CoeffEq.cancel (f := euler ((Polynomial.X : Polynomial ℤ) ^ s) m)
    (euler_coeff_zero s m hs)
  have h1 := inverseEuler_spec s d (m + 1) hs
  have h2 := inverseEuler_spec s d m hs
  have he : inverseEuler s d (m + 1) * (1 - (Polynomial.X : Polynomial ℤ) ^ (s * (m + 1))) *
      euler ((Polynomial.X : Polynomial ℤ) ^ s) m =
    inverseEuler s d (m + 1) * euler ((Polynomial.X : Polynomial ℤ) ^ s) (m + 1) := by
    rw [euler_succ, ← pow_mul]
    ring
  rw [he]
  exact h1.trans h2.symm

lemma gaussian_stable (s d n r : ℕ) (hs : 0 < s) (hr : r ≤ n)
    (hdr : d ≤ r) (hdnr : d ≤ n - r) :
    CoeffEq d (gaussian ((Polynomial.X : Polynomial ℤ) ^ s) n r *
      euler ((Polynomial.X : Polynomial ℤ) ^ s) d) 1 := by
  apply CoeffEq.cancel (f := euler ((Polynomial.X : Polynomial ℤ) ^ s) d)
    (euler_coeff_zero s d hs)
  have hl := ((CoeffEq.refl d (gaussian ((Polynomial.X : Polynomial ℤ) ^ s) n r)).mul
    (euler_stable s d d r hs le_rfl hdr)).mul (euler_stable s d d (n - r) hs le_rfl hdnr)
  intro k hk
  rw [← hl k hk, gaussian_euler _ hr, one_mul]
  exact euler_stable s d d n hs le_rfl (by omega) k hk


noncomputable def reciprocalTerm (d j m : ℕ) : Polynomial ℤ :=
  (Polynomial.X : Polynomial ℤ) ^ ((2 * j + 1) * m) * inverseEuler 2 d m

noncomputable def reciprocalSum (d l j : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range l, reciprocalTerm d j m

lemma reciprocalTerm_zero (d j : ℕ) : reciprocalTerm d j 0 = 1 := by
  simp [reciprocalTerm, inverseEuler_zero]

lemma reciprocalTerm_step (d j m : ℕ) :
    CoeffEq d (reciprocalTerm d j (m + 1) - reciprocalTerm d (j + 1) (m + 1))
      ((Polynomial.X : Polynomial ℤ) ^ (2 * j + 1) * reciprocalTerm d j m) := by
  have h := (CoeffEq.refl d ((Polynomial.X : Polynomial ℤ) ^ ((2 * j + 1) * (m + 1)))).mul
    (inverseEuler_step 2 d m (by omega))
  convert h using 1 <;> unfold reciprocalTerm <;> ring_nf

lemma reciprocalSum_shift (d l j : ℕ) (hl : d < l) :
    CoeffEq d ((∑ m ∈ Finset.range l, reciprocalTerm d j (m + 1)) + 1) (reciprocalSum d l j) := by
  have he : (∑ m ∈ Finset.range l, reciprocalTerm d j (m + 1)) + 1 =
      reciprocalSum d l j + reciprocalTerm d j l := by
    rw [← reciprocalTerm_zero d j, ← Finset.sum_range_succ', Finset.sum_range_succ]
    rfl
  rw [he]
  have hz : CoeffEq d (reciprocalTerm d j l) 0 :=
    high_power_mul d ((2 * j + 1) * l) (by nlinarith) _
  simpa using (CoeffEq.refl d (reciprocalSum d l j)).add hz

lemma reciprocalSum_step (d l j : ℕ) (hl : d < l) :
    CoeffEq d ((1 - (Polynomial.X : Polynomial ℤ) ^ (2 * j + 1)) * reciprocalSum d l j)
      (reciprocalSum d l (j + 1)) := by
  have ht : CoeffEq d
      ((∑ m ∈ Finset.range l, reciprocalTerm d j (m + 1)) -
        ∑ m ∈ Finset.range l, reciprocalTerm d (j + 1) (m + 1))
      ((Polynomial.X : Polynomial ℤ) ^ (2 * j + 1) * reciprocalSum d l j) := by
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, reciprocalSum] using
      CoeffEq.sum (Finset.range l) _ _ (fun m _ => reciprocalTerm_step d j m)
  intro k hk
  have ha := reciprocalSum_shift d l j hl k hk
  have hb := reciprocalSum_shift d l (j + 1) hl k hk
  have hc := ht k hk
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub] at ha hb hc
  rw [sub_mul, one_mul, Polynomial.coeff_sub]
  omega

noncomputable def oddMinus (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * j + 1))

noncomputable def oddPlus (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range n, (1 + (Polynomial.X : Polynomial ℤ) ^ (2 * j + 1))

lemma oddMinus_succ (n : ℕ) : oddMinus (n + 1) =
    oddMinus n * (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * n + 1)) := by
  exact Finset.prod_range_succ _ _

lemma oddPlus_succ (n : ℕ) : oddPlus (n + 1) =
    oddPlus n * (1 + (Polynomial.X : Polynomial ℤ) ^ (2 * n + 1)) := by
  exact Finset.prod_range_succ _ _

lemma reciprocalSum_product (d l n : ℕ) (hl : d < l) :
    CoeffEq d (oddMinus n * reciprocalSum d l 0) (reciprocalSum d l n) := by
  induction n with
  | zero => simpa [oddMinus] using CoeffEq.refl d (reciprocalSum d l 0)
  | succ n ih =>
    have h := (CoeffEq.refl d (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * n + 1))).mul ih
    have ht := h.trans (reciprocalSum_step d l n hl)
    convert ht using 1
    rw [oddMinus_succ]
    ring

lemma reciprocalSum_high (d l j : ℕ) (hl : 0 < l) (hj : d < 2 * j + 1) :
    CoeffEq d (reciprocalSum d l j) 1 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  unfold reciprocalSum
  rw [Finset.sum_range_succ', reciprocalTerm_zero]
  have hz : CoeffEq d (∑ m ∈ Finset.range l, reciprocalTerm d j (m + 1)) 0 := by
    intro k hk
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
    apply Finset.sum_eq_zero
    intro m hm
    exact high_power_mul d ((2 * j + 1) * (m + 1)) (by nlinarith) _ k hk
  simpa using hz.add (CoeffEq.refl d 1)

lemma euler_odd_factorization (n : ℕ) :
    euler ((Polynomial.X : Polynomial ℤ) ^ 2) (2 * n) =
      euler ((Polynomial.X : Polynomial ℤ) ^ 4) n * oddMinus n * oddPlus n := by
  induction n with
  | zero => simp [euler_zero, oddMinus, oddPlus]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, euler_succ, euler_succ, ih,
      euler_succ, oddMinus_succ, oddPlus_succ]
    ring_nf

lemma reciprocalSum_to_product (d l n : ℕ) (hl : d < l) (hn : d < 2 * n + 1) :
    CoeffEq d (euler ((Polynomial.X : Polynomial ℤ) ^ 2) (2 * n) * reciprocalSum d l 0)
      (euler ((Polynomial.X : Polynomial ℤ) ^ 4) n * oddPlus n) := by
  have h := (reciprocalSum_product d l n hl).trans (reciprocalSum_high d l n (by omega) hn)
  have ht := (CoeffEq.refl d (euler ((Polynomial.X : Polynomial ℤ) ^ 4) n * oddPlus n)).mul h
  convert ht using 1
  · rw [euler_odd_factorization]
    ring
  · ring


lemma oddPlus_pair (n : ℕ) : oddPlus (2 * n) =
    (∏ j ∈ Finset.range n, (1 + (Polynomial.X : Polynomial ℤ) ^ (4 * j + 1))) *
      ∏ j ∈ Finset.range n, (1 + (Polynomial.X : Polynomial ℤ) ^ (4 * j + 3)) := by
  induction n with
  | zero => simp [oddPlus]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, oddPlus_succ, oddPlus_succ, ih,
      Finset.prod_range_succ, Finset.prod_range_succ]
    ring_nf

lemma centerExponent_bounds (n r d : ℕ) (h : centerExponent n r ≤ d) :
    (r : ℤ) - n ≤ d ∧ -(d : ℤ) ≤ (r : ℤ) - n := by
  have he := centerExponent_cast n r
  have hd : (centerExponent n r : ℤ) ≤ d := by exact_mod_cast h
  constructor
  · by_cases hr : (r : ℤ) - n ≤ 0
    · omega
    have hr' : 1 ≤ (r : ℤ) - n := by omega
    nlinarith
  · nlinarith [sq_nonneg ((r : ℤ) - n)]

lemma centerExponent_injective (n : ℕ) : Function.Injective (centerExponent n) := by
  intro r s h
  have he : ((r : ℤ) - n) * (2 * ((r : ℤ) - n) - 1) =
      ((s : ℤ) - n) * (2 * ((s : ℤ) - n) - 1) := by
    simpa only [centerExponent_cast] using congrArg (fun k : ℕ => (k : ℤ)) h
  have hf : ((r : ℤ) - s) * (2 * ((r : ℤ) + s - 2 * n) - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hf with h' | h' <;> omega

lemma centered_stable (d n b : ℕ) (hn : 2 * d ≤ n) (hb : d ≤ b) :
    CoeffEq d (euler ((Polynomial.X : Polynomial ℤ) ^ 4) b * oddPlus (2 * n))
      (∑ r ∈ Finset.range (2 * n + 1), (Polynomial.X : Polynomial ℤ) ^ centerExponent n r) := by
  intro k hk
  rw [oddPlus_pair, finite_centered_identity, Finset.mul_sum,
    Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro r hr
  have hrn : r ≤ 2 * n := by simpa using hr
  have he : euler ((Polynomial.X : Polynomial ℤ) ^ 4) b *
      ((Polynomial.X : Polynomial ℤ) ^ centerExponent n r *
        gaussian ((Polynomial.X : Polynomial ℤ) ^ 4) (2 * n) r) =
      (Polynomial.X : Polynomial ℤ) ^ centerExponent n r *
        (gaussian ((Polynomial.X : Polynomial ℤ) ^ 4) (2 * n) r *
          euler ((Polynomial.X : Polynomial ℤ) ^ 4) b) := by ring
  rw [he]
  by_cases heq : centerExponent n r ≤ k
  · have hbounds := centerExponent_bounds n r d (heq.trans hk)
    have hdr : d ≤ r := by omega
    have hdnr : d ≤ 2 * n - r := by omega
    have hg := ((CoeffEq.refl d (gaussian ((Polynomial.X : Polynomial ℤ) ^ 4) (2 * n) r)).mul
      (euler_stable 4 d d b (by omega) le_rfl hb)).trans
      (gaussian_stable 4 d (2 * n) r (by omega) hrn hdr hdnr)
    have ht := (CoeffEq.refl d ((Polynomial.X : Polynomial ℤ) ^ centerExponent n r)).mul hg
    simpa using ht k hk
  · simp [Polynomial.coeff_X_pow_mul', heq, Polynomial.coeff_X_pow,
      show k ≠ centerExponent n r by omega]

lemma support_to_center (d n : ℕ) (hn : 2 * d ≤ n)
    (h : ∃ m : ℤ, exponent m = d) :
    ∃ r ∈ Finset.range (2 * n + 1), 2 + centerExponent n r = 2 * d := by
  obtain ⟨m, hm⟩ := h
  have hb := exponent_bounds hm
  let r : ℕ := ((n : ℤ) - 2 * m).toNat
  have hr : (r : ℤ) = (n : ℤ) - 2 * m := Int.toNat_of_nonneg (by omega)
  refine ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
  have he := centerExponent_cast n r
  have hm' := exponent_cast m
  rw [hm] at hm'
  have hr' : (r : ℤ) - n = -2 * m := by omega
  rw [hr'] at he
  have hh : (2 : ℤ) + (centerExponent n r : ℤ) = 2 * d := by nlinarith
  exact_mod_cast hh

lemma center_to_support (d n r : ℕ) (h : 2 + centerExponent n r = 2 * d) :
    ∃ m : ℤ, exponent m = d := by
  have he := centerExponent_cast n r
  have hh : (2 : ℤ) + (centerExponent n r : ℤ) = 2 * d := by exact_mod_cast h
  let k : ℤ := (r : ℤ) - n
  let m : ℤ := (d : ℤ) - k * k - 1
  have hk : k = -2 * m := by
    dsimp [k, m]
    nlinarith
  have he' : (centerExponent n r : ℤ) = k * (2 * k - 1) := he
  rw [hk] at he'
  apply (support_iff d).mp
  exact ⟨m, by nlinarith⟩

lemma theta_coeff_support (d n : ℕ) (hn : 2 * d ≤ n) :
    ((Polynomial.X : Polynomial ℤ) ^ 2 *
      ∑ r ∈ Finset.range (2 * n + 1), (Polynomial.X : Polynomial ℤ) ^ centerExponent n r).coeff
        (2 * d) = supportCoeff d := by
  rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
  simp only [← pow_add]
  by_cases hs : ∃ m : ℤ, exponent m = d
  · rw [supportCoeff_of_mem d hs]
    obtain ⟨r, hr, he⟩ := support_to_center d n hn hs
    rw [Finset.sum_eq_single r]
    · simp [he]
    · intro s hs hsr
      have hne : 2 * d ≠ 2 + centerExponent n s := by
        intro hbad
        apply hsr
        apply centerExponent_injective n
        omega
      simp [Polynomial.coeff_X_pow, hne]
    · exact fun hnot => (hnot hr).elim
  · rw [supportCoeff_of_not_mem d hs]
    apply Finset.sum_eq_zero
    intro r hr
    have hne : 2 * d ≠ 2 + centerExponent n r := fun he => hs (center_to_support d n r he.symm)
    simp [Polynomial.coeff_X_pow, hne]


noncomputable def qtail (q : Polynomial ℤ) (a n : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.Icc a n, (1 - q ^ k)

lemma qtail_empty (q : Polynomial ℤ) (a n : ℕ) (h : n < a) : qtail q a n = 1 := by
  simp [qtail, Finset.Icc_eq_empty_of_lt h]

lemma qtail_succ (q : Polynomial ℤ) (a n : ℕ) (h : a ≤ n + 1) :
    qtail q a (n + 1) = qtail q a n * (1 - q ^ (n + 1)) := by
  exact Finset.prod_Icc_succ_top h _

lemma euler_tail_factor (q : Polynomial ℤ) (m n : ℕ) (h : m ≤ n) :
    euler q n = euler q m * qtail q (m + 1) n := by
  induction n, h using Nat.le_induction with
  | base => rw [qtail_empty q (m + 1) m (by omega), mul_one]
  | succ n hn ih =>
    rw [euler_succ, ih, qtail_succ q (m + 1) n (by omega), mul_assoc]

lemma expand_tail (a n : ℕ) : Polynomial.expand ℤ 2 (tail a n) =
    qtail ((Polynomial.X : Polynomial ℤ) ^ 2) a n := by
  simp [tail, qtail, map_prod, map_sub, map_pow]

lemma inverseEuler_tail (s d m n : ℕ) (hs : 0 < s) (hm : m ≤ n) :
    CoeffEq d (euler ((Polynomial.X : Polynomial ℤ) ^ s) n * inverseEuler s d m)
      (qtail ((Polynomial.X : Polynomial ℤ) ^ s) (m + 1) n) := by
  have h := (inverseEuler_spec s d m hs).mul
    (CoeffEq.refl d (qtail ((Polynomial.X : Polynomial ℤ) ^ s) (m + 1) n))
  convert h using 1
  · rw [euler_tail_factor _ m n hm]
    ring
  · ring

lemma reciprocalSum_tail (d l : ℕ) :
    CoeffEq d (euler ((Polynomial.X : Polynomial ℤ) ^ 2) l * reciprocalSum d l 0)
      (∑ m ∈ Finset.range l, (Polynomial.X : Polynomial ℤ) ^ m *
        qtail ((Polynomial.X : Polynomial ℤ) ^ 2) (m + 1) l) := by
  unfold reciprocalSum
  rw [Finset.mul_sum]
  apply CoeffEq.sum
  intro m hm
  have h := (CoeffEq.refl d ((Polynomial.X : Polynomial ℤ) ^ m)).mul
    (inverseEuler_tail 2 d m l (by omega) (by simpa using (Finset.mem_range.mp hm).le))
  convert h using 1
  unfold reciprocalTerm
  simp only [mul_zero, zero_add, one_mul]
  ring

lemma coeff_truncated_sum_bounds (d m n : ℕ) (hd : d ≤ m) (hm : m ≤ n) :
    (∑ r ∈ Finset.Icc 1 m, (Polynomial.X : Polynomial ℤ) ^ r *
      tail (2 * r - 1) n).coeff d = expansionCoeff d := by
  rw [← coeff_truncated_sum d n (hd.trans hm)]
  simp only [Polynomial.finsetSum_coeff]
  apply Finset.sum_subset (Finset.Icc_subset_Icc (by rfl) hm)
  intro r hr hrm
  have hdr : d < r := by
    simp only [Finset.mem_Icc] at hr hrm
    omega
  simp [Polynomial.coeff_X_pow_mul', Nat.not_le.mpr hdr]

lemma sum_range_pairs (f : ℕ → Polynomial ℤ) (n : ℕ) :
    (∑ m ∈ Finset.range (2 * n), f m) =
      ∑ r ∈ Finset.range n, (f (2 * r) + f (2 * r + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

lemma sum_range_shift (f : ℕ → Polynomial ℤ) (n : ℕ) :
    (∑ r ∈ Finset.range n, f (r + 1)) = ∑ r ∈ Finset.Icc 1 n, f r := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]

lemma even_tail_coeff (d n r : ℕ) :
    ((Polynomial.X : Polynomial ℤ) ^ 2 * ((Polynomial.X : Polynomial ℤ) ^ (2 * r) *
      qtail ((Polynomial.X : Polynomial ℤ) ^ 2) (2 * r + 1) (2 * n))).coeff (2 * d) =
    ((Polynomial.X : Polynomial ℤ) ^ (r + 1) * tail (2 * r + 1) (2 * n)).coeff d := by
  have he : (Polynomial.X : Polynomial ℤ) ^ 2 * ((Polynomial.X : Polynomial ℤ) ^ (2 * r) *
      qtail ((Polynomial.X : Polynomial ℤ) ^ 2) (2 * r + 1) (2 * n)) =
    Polynomial.expand ℤ 2 ((Polynomial.X : Polynomial ℤ) ^ (r + 1) * tail (2 * r + 1) (2 * n)) := by
    rw [map_mul, map_pow, Polynomial.expand_X, expand_tail]
    ring_nf
  rw [he, Polynomial.coeff_expand_mul' (by omega)]

lemma odd_tail_coeff (d n r : ℕ) :
    ((Polynomial.X : Polynomial ℤ) ^ 2 * ((Polynomial.X : Polynomial ℤ) ^ (2 * r + 1) *
      qtail ((Polynomial.X : Polynomial ℤ) ^ 2) (2 * r + 2) (2 * n))).coeff (2 * d) = 0 := by
  have he : (Polynomial.X : Polynomial ℤ) ^ 2 * ((Polynomial.X : Polynomial ℤ) ^ (2 * r + 1) *
      qtail ((Polynomial.X : Polynomial ℤ) ^ 2) (2 * r + 2) (2 * n)) =
    (Polynomial.X : Polynomial ℤ) ^ 1 * Polynomial.expand ℤ 2
      ((Polynomial.X : Polynomial ℤ) ^ (r + 1) * tail (2 * r + 2) (2 * n)) := by
    rw [map_mul, map_pow, Polynomial.expand_X, expand_tail]
    ring_nf
  rw [he, Polynomial.coeff_X_pow_mul']
  split_ifs with hd
  · rw [Polynomial.coeff_expand (by omega)]
    simp [show ¬ 2 ∣ 2 * d - 1 by omega]
  · rfl

lemma tail_sum_coeff (d n : ℕ) (hd : d ≤ n) :
    ((Polynomial.X : Polynomial ℤ) ^ 2 *
      ∑ m ∈ Finset.range (2 * n), (Polynomial.X : Polynomial ℤ) ^ m *
        qtail ((Polynomial.X : Polynomial ℤ) ^ 2) (m + 1) (2 * n)).coeff (2 * d) =
    expansionCoeff d := by
  rw [sum_range_pairs, Finset.mul_sum, Polynomial.finsetSum_coeff]
  simp only [mul_add, Polynomial.coeff_add]
  simp_rw [show ∀ r : ℕ, 2 * r + 1 + 1 = 2 * r + 2 by omega]
  simp_rw [even_tail_coeff, odd_tail_coeff, add_zero]
  rw [← coeff_truncated_sum_bounds d n (2 * n) hd (by omega)]
  rw [← sum_range_shift, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro r hr
  rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega]

lemma product_coeff_expansion (d n : ℕ) (hd : d < n) :
    ((Polynomial.X : Polynomial ℤ) ^ 2 *
      (euler ((Polynomial.X : Polynomial ℤ) ^ 4) n * oddPlus n)).coeff (2 * d) = expansionCoeff d := by
  have hp := reciprocalSum_to_product (2 * d) (2 * n) n (by omega) (by omega)
  have ht := reciprocalSum_tail (2 * d) (2 * n)
  have he := (CoeffEq.refl (2 * d) ((Polynomial.X : Polynomial ℤ) ^ 2)).mul (hp.symm.trans ht)
  rw [he (2 * d) le_rfl]
  exact tail_sum_coeff d n (by omega)

lemma expansion_eq_support (d : ℕ) : expansionCoeff d = supportCoeff d := by
  let n := 4 * d + 1
  have hp := product_coeff_expansion d (2 * n) (by dsimp [n]; omega)
  have hs := centered_stable (2 * d) n (2 * n) (by dsimp [n]; omega) (by dsimp [n]; omega)
  have he := (CoeffEq.refl (2 * d) ((Polynomial.X : Polynomial ℤ) ^ 2)).mul hs
  rw [← hp, he (2 * d) le_rfl]
  exact theta_coeff_support d n (by dsimp [n]; omega)


end OMA.A266883Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a266883.main := by
  intro d
  rw [OMA.A266883Proof.expansion_eq_support]
  constructor
  · intro h
    exact OMA.A266883Proof.supportCoeff_of_mem d ((OMA.A266883Proof.support_iff d).mp h)
  · intro h
    exact OMA.A266883Proof.supportCoeff_of_not_mem d
      (fun hm => h ((OMA.A266883Proof.support_iff d).mpr hm))
