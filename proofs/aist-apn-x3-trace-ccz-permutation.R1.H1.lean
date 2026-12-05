import OMAReductions.R_aist_apn_x3_trace_ccz_permutation_R1

-- Step aist-apn-x3-trace-ccz-permutation.R1.H1: hypothesis H1 of reduction aist-apn-x3-trace-ccz-permutation.R1
-- Credit: @IvanWest33

/-!
# CCZ-inequivalence of x^3 + a^(-1) Tr(a^3 x^9) to permutations when 4 | n (Gologlu-Pavlu 2021)

We prove `OMA.R_aist_apn_x3_trace_ccz_permutation_R1.H1`: for every `k : ℕ` (so `n = 4 * (k + 1)`
is divisible by `4`) and every nonzero `a : GaloisField 2 n`, the Budaghyan-Carlet-Leander APN
function `F_a(x) = x^3 + a^(-1) * Tr(a^3 * x^9)` admits no pair of complementary `n`-dimensional
Walsh zero spaces `U, V ⊆ 𝔽₂ⁿ × 𝔽₂ⁿ`.

Proof outline:
1. Using `F_a(ω * x) = F_a(x)` for a primitive cube root of unity `ω ∈ 𝔽₄ˣ ⊆ 𝔽₂ⁿˣ`, we show
   `W_{F_a}(0, λ) ≡ 1 [ZMOD 3]` for all `λ`.
2. Since `f_λ(x) = Tr(λ * F_a(x))` is quadratic with alternating bilinear form `B_λ` and radical
   `R_λ` of dimension `r_λ`, we prove `(W(μ, λ))^2 ∈ {0, 2^(n + r_λ)}` and hence `r_λ = 2 * s_λ`
   is even and `W(0, λ) = (-1)^s_λ * 2^(m + s_λ)` where `m = 2 * (k + 1)` is even.
3. We prove `F_a` is APN (Budaghyan-Carlet-Leander 2008) via the characteristic-2 identity
   `c^3 * (u^8 + u) = c^(-1) + c + c^2` for `u^2 + u = c^(-1)`, and `F_a(x) = 0 ↔ x = 0`.
4. Combining the fourth Walsh moment (`∑_{λ ≠ 0} 4^s_λ = 2 * (2^n - 1)`) with the linear zero-sum
   (`∑_{λ ≠ 0} (-2)^s_λ = 0`) yields `∑_{λ ≠ 0} (4^s_λ + (-2)^s_λ - 2) = 0`, where every term is
   nonnegative and strictly positive for `s_λ ≥ 2`. Thus `s_λ ∈ {0, 1}` for every `λ ≠ 0`, so every
   non-bent component (`W(μ, λ) = 0` for some `μ`) has `W(0, λ) = -2^(m + 1)`.
5. Any `𝔽₂`-subspace `P` of non-bent components satisfies
   `2^d ≤ ∑_{λ ∈ P} W(0, λ) = 2^(2m) - (2^d - 1) * 2^(m + 1)`, forcing `dim(P) ≤ m - 1`.
   Applying this to the second projections of complementary `U, V` contradicts
   `dim(π₂(U) ⊔ π₂(V)) = n = 2m`.
-/

namespace OMA.APNH1

open scoped BigOperators Classical

section Helpers

private lemma neg_one_pow_zmod2_add (s t : ZMod 2) :
    (-1 : ℤ) ^ (s + t).val = (-1 : ℤ) ^ s.val * (-1 : ℤ) ^ t.val := by
  fin_cases s <;> fin_cases t <;> decide

private lemma neg_one_pow_zmod2_one : (-1 : ℤ) ^ (1 : ZMod 2).val = -1 := by decide

private lemma neg_one_pow_zmod2_zero : (-1 : ℤ) ^ (0 : ZMod 2).val = 1 := by decide

private lemma zmod2_sq (t : ZMod 2) : t ^ 2 = t := by
  fin_cases t <;> rfl

private lemma zmod2_eq_one_of_ne_zero {t : ZMod 2} (ht : t ≠ 0) : t = 1 := by
  fin_cases t
  · exact (ht rfl).elim
  · rfl

private lemma sum_linear_char {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (L : V →ₗ[ZMod 2] ZMod 2) :
    (∑ x : V, (-1 : ℤ) ^ (L x).val) = if L = 0 then (Fintype.card V : ℤ) else 0 := by
  split_ifs with hL
  · subst hL
    simp
  · have hex : ∃ b : V, L b ≠ 0 := by
      by_contra h
      push Not at h
      exact hL (LinearMap.ext h)
    rcases hex with ⟨b, hb⟩
    have hb1 : L b = 1 := zmod2_eq_one_of_ne_zero hb
    have hshift :
        (∑ x : V, (-1 : ℤ) ^ (L x).val) = ∑ x : V, (-1 : ℤ) ^ (L (x + b)).val :=
      (Fintype.sum_bijective (fun x => x + b) (Equiv.addRight b).bijective _ _ (fun _ => rfl)).symm
    have hneg :
        (∑ x : V, (-1 : ℤ) ^ (L (x + b)).val) = -(∑ x : V, (-1 : ℤ) ^ (L x).val) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_add, hb1, neg_one_pow_zmod2_add, neg_one_pow_zmod2_one]
      ring
    linarith

private lemma tr_sq_zmod (n : ℕ) (x : GaloisField 2 n) :
    Algebra.trace (ZMod 2) (GaloisField 2 n) (x ^ 2) =
      Algebra.trace (ZMod 2) (GaloisField 2 n) x := by
  apply (algebraMap (ZMod 2) (GaloisField 2 n)).injective
  have h1 : algebraMap (ZMod 2) (GaloisField 2 n)
      (Algebra.trace (ZMod 2) (GaloisField 2 n) (x ^ 2)) =
      (algebraMap (ZMod 2) (GaloisField 2 n)
        (Algebra.trace (ZMod 2) (GaloisField 2 n) x)) ^ 2 := by
    rw [FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow]
    have hf : ∀ y : GaloisField 2 n, y ^ 2 = frobenius (GaloisField 2 n) 2 y := fun _ => rfl
    conv_rhs => rw [hf, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((x ^ 2) ^ (Nat.card (ZMod 2) ^ i)) = (x ^ (Nat.card (ZMod 2) ^ i)) ^ 2
    rw [← pow_mul, mul_comm, pow_mul]
  rw [h1, ← map_pow, zmod2_sq]

private lemma tr_one_eq_zero_of_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    Algebra.trace (ZMod 2) (GaloisField 2 n) 1 = 0 := by
  apply (algebraMap (ZMod 2) (GaloisField 2 n)).injective
  rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank 2 hn.ne', map_zero]
  simp only [one_pow, Finset.sum_const, Finset.card_range]
  rcases heven with ⟨r, rfl⟩
  rw [add_nsmul]
  exact CharTwo.add_self_eq_zero _

private lemma add_pow_two_char2 {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := add_pow_char x y 2

private lemma add_pow_four_char2 {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  have h1 : (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
  rw [h1, add_pow_two_char2, add_pow_two_char2]
  ring

private lemma add_pow_eight_char2 {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x + y) ^ 8 = x ^ 8 + y ^ 8 := by
  have h1 : (x + y) ^ 8 = ((x + y) ^ 4) ^ 2 := by ring
  rw [h1, add_pow_four_char2, add_pow_two_char2]
  ring

private lemma add_cube_diff_char2 {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x + y) ^ 3 + x ^ 3 + y ^ 3 = x ^ 2 * y + x * y ^ 2 := by
  have h : (x + y) ^ 3 = x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 := by
    have h2 : (x + y) ^ 3 = (x + y) ^ 2 * (x + y) := by ring
    rw [h2, add_pow_two_char2]
    ring
  rw [h]
  have hx : x ^ 3 + x ^ 3 = 0 := CharTwo.add_self_eq_zero _
  have hy : y ^ 3 + y ^ 3 = 0 := CharTwo.add_self_eq_zero _
  calc
    x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 + x ^ 3 + y ^ 3
        = (x ^ 3 + x ^ 3) + (y ^ 3 + y ^ 3) + (x ^ 2 * y + x * y ^ 2) := by ring
    _ = x ^ 2 * y + x * y ^ 2 := by rw [hx, hy, zero_add, zero_add]

private lemma add_pow9_diff_char2 {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x + y) ^ 9 + x ^ 9 + y ^ 9 = x ^ 8 * y + x * y ^ 8 := by
  have h : (x + y) ^ 9 = x ^ 9 + x ^ 8 * y + x * y ^ 8 + y ^ 9 := by
    have h8 : (x + y) ^ 9 = (x + y) ^ 8 * (x + y) := by ring
    rw [h8, add_pow_eight_char2]
    ring
  rw [h]
  have hx : x ^ 9 + x ^ 9 = 0 := CharTwo.add_self_eq_zero _
  have hy : y ^ 9 + y ^ 9 = 0 := CharTwo.add_self_eq_zero _
  calc
    x ^ 9 + x ^ 8 * y + x * y ^ 8 + y ^ 9 + x ^ 9 + y ^ 9
        = (x ^ 9 + x ^ 9) + (y ^ 9 + y ^ 9) + (x ^ 8 * y + x * y ^ 8) := by ring
    _ = x ^ 8 * y + x * y ^ 8 := by rw [hx, hy, zero_add, zero_add]

private lemma three_dvd_two_pow_even_sub_one (m : ℕ) : 3 ∣ 2 ^ (2 * m) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    have hpos : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ _ (by norm_num)
    refine ⟨4 * q + 1, ?_⟩
    have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
      ring
    omega

private lemma exists_order_three_unit {n : ℕ} (hn : 0 < n) (heven : Even n) :
    ∃ u : (GaloisField 2 n)ˣ, orderOf u = 3 := by
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  have hcardK : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn.ne']
  have hcardU : Fintype.card (GaloisField 2 n)ˣ = 2 ^ n - 1 := by
    rw [Fintype.card_units, hcardK]
  rcases heven with ⟨m, rfl⟩
  have hdvd : 3 ∣ 2 ^ (m + m) - 1 := by
    rw [← two_mul]
    exact three_dvd_two_pow_even_sub_one m
  rcases hdvd with ⟨q, hq⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 (m + m))ˣ)
  have hord_g : orderOf g = 2 ^ (m + m) - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardU]
  refine ⟨g ^ q, ?_⟩
  have hpow3 : (g ^ q) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm q 3, ← hq, ← hord_g, pow_orderOf_eq_one]
  have hne1 : g ^ q ≠ 1 := by
    intro h1
    have hd : orderOf g ∣ q := orderOf_dvd_iff_pow_eq_one.mpr h1
    rw [hord_g, hq] at hd
    have hq_pos : 0 < q := by
      have h2m : 4 ≤ 2 ^ (m + m) := by
        have hm1 : 1 ≤ m := by omega
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (m + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hle := Nat.le_of_dvd hq_pos hd
    omega
  have hd3 : orderOf (g ^ q) ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hpow3
  have hne_ord1 : orderOf (g ^ q) ≠ 1 := fun h => hne1 (orderOf_eq_one_iff.mp h)
  rcases (Nat.dvd_prime Nat.prime_three).mp hd3 with h1 | h3
  · exact (hne_ord1 h1).elim
  · exact h3

private lemma sum_neg_one_trace_mul {n : ℕ} [Fintype (GaloisField 2 n)] (y : GaloisField 2 n) :
    (∑ x : GaloisField 2 n,
      (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n) (y * x)).val) =
      if y = 0 then (Fintype.card (GaloisField 2 n) : ℤ) else 0 := by
  let L : GaloisField 2 n →ₗ[ZMod 2] ZMod 2 :=
    (Algebra.trace (ZMod 2) (GaloisField 2 n)).comp (LinearMap.mulLeft (ZMod 2) y)
  have hL : ∀ x, L x = Algebra.trace (ZMod 2) (GaloisField 2 n) (y * x) := fun _ => rfl
  have hsum := sum_linear_char L
  simp_rw [hL] at hsum
  rw [hsum]
  by_cases hy : y = 0
  · subst hy
    have hL0 : L = 0 := by ext x; simp [L]
    simp [hL0]
  · have hLne : L ≠ 0 := by
      intro h0
      have hnondeg := (traceForm_nondegenerate (ZMod 2) (GaloisField 2 n)).1 y
      exact hy (hnondeg fun x => by
        have hx := congrArg (fun f => f x) h0
        simpa [L, Algebra.traceForm_apply] using hx)
    simp [hy, hLne]

private lemma card_submodule_eq_two_pow {n : ℕ} (P : Submodule (ZMod 2) (GaloisField 2 n))
    [Fintype P] :
    Fintype.card P = 2 ^ Module.finrank (ZMod 2) P := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := P), ZMod.card]

private lemma finrank_galois_field {n : ℕ} (hn : 0 < n) :
    Module.finrank (ZMod 2) (GaloisField 2 n) = n :=
  GaloisField.finrank 2 hn.ne'

private lemma int_sq_eq_two_pow_implies_even_exp {w : ℤ} {e : ℕ} (h : w ^ 2 = (2 : ℤ) ^ e) :
    Even e ∧ (w = (2 : ℤ) ^ (e / 2) ∨ w = -((2 : ℤ) ^ (e / 2))) := by
  have hnat : w.natAbs ^ 2 = 2 ^ e := by
    have h1 : ((w.natAbs ^ 2 : ℕ) : ℤ) = ((2 ^ e : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs]
      exact h
    exact_mod_cast h1
  have hprime := Nat.prime_two
  have hvp : (w.natAbs ^ 2).factorization 2 = (2 ^ e).factorization 2 := congrArg (fun m => m.factorization 2) hnat
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    hprime.factorization_self, mul_one] at hvp
  have heven : Even e := ⟨w.natAbs.factorization 2, by omega⟩
  have hsq : w ^ 2 = ((2 : ℤ) ^ (e / 2)) ^ 2 := by
    rw [h, ← pow_mul, show e / 2 * 2 = e by rcases heven with ⟨r, rfl⟩; omega]
  exact ⟨heven, sq_eq_sq_iff_eq_or_eq_neg.mp hsq⟩

private lemma two_pow_even_mod_three (r : ℕ) : ((2 : ℤ) ^ (2 * r)) % 3 = 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 by ring, pow_add]
    omega

private lemma signed_two_pow_mod_three (s : ℕ) :
    (((-1 : ℤ) ^ s * (2 : ℤ) ^ s) % 3) = 1 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [pow_succ, pow_succ]
    have h : (-1 : ℤ) ^ s * -1 * ((2 : ℤ) ^ s * 2) = (-2) * ((-1 : ℤ) ^ s * (2 : ℤ) ^ s) := by ring
    rw [h]
    omega

private lemma int_term_nonneg_and_pos (s : ℕ) :
    (0 : ℤ) ≤ (4 : ℤ) ^ s + (-2 : ℤ) ^ s - 2 ∧
      (2 ≤ s → (0 : ℤ) < (4 : ℤ) ^ s + (-2 : ℤ) ^ s - 2) := by
  match s with
  | 0 => exact ⟨by norm_num, by omega⟩
  | 1 => exact ⟨by norm_num, by omega⟩
  | s + 2 =>
    have h2 : (2 : ℤ) ^ s ≥ 1 := one_le_pow₀ (by norm_num)
    have h4 : (4 : ℤ) ^ (s + 2) = 16 * (4 : ℤ) ^ s := by rw [pow_add]; ring
    have hm : (-2 : ℤ) ^ (s + 2) = 4 * (-2 : ℤ) ^ s := by rw [pow_add]; ring
    have habs : -((2 : ℤ) ^ s) ≤ (-2 : ℤ) ^ s := by
      have hle : |(-2 : ℤ) ^ s| = (2 : ℤ) ^ s := by
        rw [abs_pow]
        norm_num
      linarith [(abs_le.mp hle.le).1]
    have h4ge2 : (2 : ℤ) ^ s ≤ (4 : ℤ) ^ s :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) s
    have hpos : (0 : ℤ) < (4 : ℤ) ^ (s + 2) + (-2 : ℤ) ^ (s + 2) - 2 := by
      rw [h4, hm]
      nlinarith
    exact ⟨hpos.le, fun _ => hpos⟩

end Helpers

section MainProof

private lemma F_zero (n : ℕ) (a : GaloisField 2 n) :
    OMA.S_aist_apn_x3_trace_ccz_permutation.F n a 0 = 0 := by
  simp [OMA.S_aist_apn_x3_trace_ccz_permutation.F, OMA.S_aist_apn_x3_trace_ccz_permutation.tr]

private lemma F_eq_zero_iff {n : ℕ} (hn : 0 < n) (heven : Even n)
    (a : GaloisField 2 n) (ha : a ≠ 0) (x : GaloisField 2 n) :
    OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x = 0 ↔ x = 0 := by
  constructor
  · intro hFx
    unfold OMA.S_aist_apn_x3_trace_ccz_permutation.F at hFx
    unfold OMA.S_aist_apn_x3_trace_ccz_permutation.tr at hFx
    generalize ht : Algebra.trace (ZMod 2) (GaloisField 2 n) (a ^ 3 * x ^ 9) = t at hFx
    by_cases ht0 : t = 0
    · rw [ht0, map_zero, mul_zero, add_zero] at hFx
      exact eq_zero_of_pow_eq_zero hFx
    · exfalso
      have ht1 : t = 1 := zmod2_eq_one_of_ne_zero ht0
      rw [ht1, map_one, mul_one] at hFx
      have hx3 : x ^ 3 = a⁻¹ := by
        have hsum := congrArg (· + a⁻¹) hFx
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at hsum
        exact hsum
      have ha3x9 : a ^ 3 * x ^ 9 = 1 := by
        calc
          a ^ 3 * x ^ 9 = (a * x ^ 3) ^ 3 := by ring
          _ = (a * a⁻¹) ^ 3 := by rw [hx3]
          _ = 1 := by rw [mul_inv_cancel₀ ha, one_pow]
      rw [ha3x9, tr_one_eq_zero_of_even hn heven, ht1] at ht
      exact zero_ne_one ht
  · intro hx
    rw [hx]
    exact F_zero n a

private lemma F_mul_cube_root (n : ℕ) (a ω x : GaloisField 2 n) (hω : ω ^ 3 = 1) :
    OMA.S_aist_apn_x3_trace_ccz_permutation.F n a (ω * x) =
      OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x := by
  unfold OMA.S_aist_apn_x3_trace_ccz_permutation.F
  have h1 : (ω * x) ^ 3 = x ^ 3 := by rw [mul_pow, hω, one_mul]
  have h2 : (ω * x) ^ 9 = x ^ 9 := by
    rw [mul_pow, show ω ^ 9 = (ω ^ 3) ^ 3 by ring, hω, one_pow, one_mul]
  rw [h1, h2]

private lemma F_apn_kernel (n : ℕ) (a h z : GaloisField 2 n) (ha : a ≠ 0) (hh : h ≠ 0) :
    OMA.S_aist_apn_x3_trace_ccz_permutation.F n a (z + h) +
      OMA.S_aist_apn_x3_trace_ccz_permutation.F n a z +
      OMA.S_aist_apn_x3_trace_ccz_permutation.F n a h = 0 ↔ z = 0 ∨ z = h := by
  have hdiff :
      OMA.S_aist_apn_x3_trace_ccz_permutation.F n a (z + h) +
        OMA.S_aist_apn_x3_trace_ccz_permutation.F n a z +
        OMA.S_aist_apn_x3_trace_ccz_permutation.F n a h =
      (z ^ 2 * h + z * h ^ 2) +
        a⁻¹ * OMA.S_aist_apn_x3_trace_ccz_permutation.tr n (a ^ 3 * (z ^ 8 * h + z * h ^ 8)) := by
    unfold OMA.S_aist_apn_x3_trace_ccz_permutation.F OMA.S_aist_apn_x3_trace_ccz_permutation.tr
    have htr_add : ∀ u v w : GaloisField 2 n,
        algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) u) +
        algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) v) +
        algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) w) =
        algebraMap (ZMod 2) (GaloisField 2 n)
          (Algebra.trace (ZMod 2) (GaloisField 2 n) (u + v + w)) := by
      intro u v w
      simp [map_add]
    calc
      (z + h) ^ 3 + a⁻¹ * algebraMap (ZMod 2) (GaloisField 2 n)
            (Algebra.trace (ZMod 2) (GaloisField 2 n) (a ^ 3 * (z + h) ^ 9)) +
          (z ^ 3 + a⁻¹ * algebraMap (ZMod 2) (GaloisField 2 n)
            (Algebra.trace (ZMod 2) (GaloisField 2 n) (a ^ 3 * z ^ 9))) +
          (h ^ 3 + a⁻¹ * algebraMap (ZMod 2) (GaloisField 2 n)
            (Algebra.trace (ZMod 2) (GaloisField 2 n) (a ^ 3 * h ^ 9)))
          = ((z + h) ^ 3 + z ^ 3 + h ^ 3) +
              a⁻¹ * (algebraMap (ZMod 2) (GaloisField 2 n)
                  (Algebra.trace (ZMod 2) (GaloisField 2 n) (a ^ 3 * (z + h) ^ 9)) +
                algebraMap (ZMod 2) (GaloisField 2 n)
                  (Algebra.trace (ZMod 2) (GaloisField 2 n) (a ^ 3 * z ^ 9)) +
                algebraMap (ZMod 2) (GaloisField 2 n)
                  (Algebra.trace (ZMod 2) (GaloisField 2 n) (a ^ 3 * h ^ 9))) := by ring
      _ = (z ^ 2 * h + z * h ^ 2) +
            a⁻¹ * algebraMap (ZMod 2) (GaloisField 2 n)
              (Algebra.trace (ZMod 2) (GaloisField 2 n)
                (a ^ 3 * (z + h) ^ 9 + a ^ 3 * z ^ 9 + a ^ 3 * h ^ 9)) := by
            rw [add_cube_diff_char2, htr_add]
      _ = (z ^ 2 * h + z * h ^ 2) +
            a⁻¹ * algebraMap (ZMod 2) (GaloisField 2 n)
              (Algebra.trace (ZMod 2) (GaloisField 2 n) (a ^ 3 * (z ^ 8 * h + z * h ^ 8))) := by
            congr 4
            calc
              a ^ 3 * (z + h) ^ 9 + a ^ 3 * z ^ 9 + a ^ 3 * h ^ 9
                  = a ^ 3 * ((z + h) ^ 9 + z ^ 9 + h ^ 9) := by ring
              _ = a ^ 3 * (z ^ 8 * h + z * h ^ 8) := by rw [add_pow9_diff_char2]
  rw [hdiff]
  constructor
  · intro h0
    unfold OMA.S_aist_apn_x3_trace_ccz_permutation.tr at h0
    generalize ht : Algebra.trace (ZMod 2) (GaloisField 2 n) (a ^ 3 * (z ^ 8 * h + z * h ^ 8)) = t at h0
    by_cases ht0 : t = 0
    · rw [ht0, map_zero, mul_zero, add_zero] at h0
      have hfac : h * z * (z + h) = 0 := by
        calc
          h * z * (z + h) = z ^ 2 * h + z * h ^ 2 := by ring
          _ = 0 := h0
      rcases mul_eq_zero.mp hfac with hhz | hzh
      · exact Or.inl ((mul_eq_zero.mp hhz).resolve_left hh)
      · right
        have := congrArg (· + h) hzh
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
        exact this
    · exfalso
      have ht1 : t = 1 := zmod2_eq_one_of_ne_zero ht0
      rw [ht1, map_one, mul_one] at h0
      have hquad : z ^ 2 * h + z * h ^ 2 = a⁻¹ := by
        have := congrArg (· + a⁻¹) h0
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
        exact this
      let u : GaloisField 2 n := z * h⁻¹
      let c : GaloisField 2 n := a * h ^ 3
      have hc : c ≠ 0 := mul_ne_zero ha (pow_ne_zero 3 hh)
      have hz : z = h * u := by
        dsimp only [u]
        rw [mul_comm h (z * h⁻¹), mul_assoc, inv_mul_cancel₀ hh, mul_one]
      have hu2u : u ^ 2 + u = c⁻¹ := by
        have hmul : h ^ 3 * (u ^ 2 + u) = a⁻¹ := by
          calc
            h ^ 3 * (u ^ 2 + u) = (h * u) ^ 2 * h + (h * u) * h ^ 2 := by ring
            _ = z ^ 2 * h + z * h ^ 2 := by rw [← hz]
            _ = a⁻¹ := hquad
        have hmul2 : c * (u ^ 2 + u) = 1 := by
          calc
            c * (u ^ 2 + u) = a * (h ^ 3 * (u ^ 2 + u)) := by dsimp only [c]; ring
            _ = a * a⁻¹ := by rw [hmul]
            _ = 1 := mul_inv_cancel₀ ha
        exact eq_inv_of_mul_eq_one_right hmul2
      have hu8u : u ^ 8 + u = (u ^ 2 + u) ^ 4 + (u ^ 2 + u) ^ 2 + (u ^ 2 + u) := by
        rw [add_pow_four_char2, add_pow_two_char2]
        have h4 : u ^ 4 + u ^ 4 = 0 := CharTwo.add_self_eq_zero _
        have h2 : u ^ 2 + u ^ 2 = 0 := CharTwo.add_self_eq_zero _
        calc
          u ^ 8 + u = u ^ 8 + (u ^ 4 + u ^ 4) + (u ^ 2 + u ^ 2) + u := by
            rw [h4, h2, add_zero, add_zero]
          _ = (u ^ 2) ^ 4 + u ^ 4 + ((u ^ 2) ^ 2 + u ^ 2) + (u ^ 2 + u) := by ring
      have harg : a ^ 3 * (z ^ 8 * h + z * h ^ 8) = c⁻¹ + c + c ^ 2 := by
        calc
          a ^ 3 * (z ^ 8 * h + z * h ^ 8)
              = a ^ 3 * ((h * u) ^ 8 * h + (h * u) * h ^ 8) := by rw [hz]
          _ = (a * h ^ 3) ^ 3 * (u ^ 8 + u) := by ring
          _ = c ^ 3 * (c⁻¹ ^ 4 + c⁻¹ ^ 2 + c⁻¹) := by rw [hu8u, hu2u]
          _ = c ^ 3 * c⁻¹ ^ 4 + c ^ 3 * c⁻¹ ^ 2 + c ^ 3 * c⁻¹ := by ring
          _ = c⁻¹ + c + c ^ 2 := by
            have h1 : c ^ 3 * c⁻¹ ^ 4 = c⁻¹ := by
              calc
                c ^ 3 * c⁻¹ ^ 4 = (c * c⁻¹) ^ 3 * c⁻¹ := by ring
                _ = c⁻¹ := by rw [mul_inv_cancel₀ hc, one_pow, one_mul]
            have h2 : c ^ 3 * c⁻¹ ^ 2 = c := by
              calc
                c ^ 3 * c⁻¹ ^ 2 = c * (c * c⁻¹) ^ 2 := by ring
                _ = c := by rw [mul_inv_cancel₀ hc, one_pow, mul_one]
            have h3 : c ^ 3 * c⁻¹ = c ^ 2 := by
              calc
                c ^ 3 * c⁻¹ = c ^ 2 * (c * c⁻¹) := by ring
                _ = c ^ 2 := by rw [mul_inv_cancel₀ hc, mul_one]
            rw [h1, h2, h3]
      rw [harg, map_add, map_add] at ht
      have htr_cinv : Algebra.trace (ZMod 2) (GaloisField 2 n) c⁻¹ = 0 := by
        rw [← hu2u, map_add, tr_sq_zmod, CharTwo.add_self_eq_zero]
      have htr_cc2 :
          Algebra.trace (ZMod 2) (GaloisField 2 n) c +
            Algebra.trace (ZMod 2) (GaloisField 2 n) (c ^ 2) = 0 := by
        rw [tr_sq_zmod, CharTwo.add_self_eq_zero]
      rw [htr_cinv, zero_add, htr_cc2, ht1] at ht
      exact zero_ne_one ht
  · rintro (rfl | hzh)
    · simp [OMA.S_aist_apn_x3_trace_ccz_permutation.tr]
    · rw [hzh]
      have h1 : h ^ 2 * h + h * h ^ 2 = 0 := by
        rw [show h ^ 2 * h = h ^ 3 by ring, show h * h ^ 2 = h ^ 3 by ring]
        exact CharTwo.add_self_eq_zero _
      have h2 : h ^ 8 * h + h * h ^ 8 = 0 := by
        rw [show h ^ 8 * h = h ^ 9 by ring, show h * h ^ 8 = h ^ 9 by ring]
        exact CharTwo.add_self_eq_zero _
      rw [h1, h2, mul_zero, zero_add]
      simp [OMA.S_aist_apn_x3_trace_ccz_permutation.tr]

private lemma F_quad_add (n : ℕ) (a x y z : GaloisField 2 n) :
    (OMA.S_aist_apn_x3_trace_ccz_permutation.F n a (x + y + z) +
      OMA.S_aist_apn_x3_trace_ccz_permutation.F n a (x + y) +
      OMA.S_aist_apn_x3_trace_ccz_permutation.F n a z) =
    (OMA.S_aist_apn_x3_trace_ccz_permutation.F n a (x + z) +
      OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x +
      OMA.S_aist_apn_x3_trace_ccz_permutation.F n a z) +
    (OMA.S_aist_apn_x3_trace_ccz_permutation.F n a (y + z) +
      OMA.S_aist_apn_x3_trace_ccz_permutation.F n a y +
      OMA.S_aist_apn_x3_trace_ccz_permutation.F n a z) := by
  have hD : ∀ u v : GaloisField 2 n,
      OMA.S_aist_apn_x3_trace_ccz_permutation.F n a (u + v) +
        OMA.S_aist_apn_x3_trace_ccz_permutation.F n a u +
        OMA.S_aist_apn_x3_trace_ccz_permutation.F n a v =
      (u ^ 2 * v + u * v ^ 2) +
        a⁻¹ * OMA.S_aist_apn_x3_trace_ccz_permutation.tr n (a ^ 3 * (u ^ 8 * v + u * v ^ 8)) := by
    intro u v
    unfold OMA.S_aist_apn_x3_trace_ccz_permutation.F OMA.S_aist_apn_x3_trace_ccz_permutation.tr
    have htr_add : ∀ p q r : GaloisField 2 n,
        algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) p) +
        algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) q) +
        algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) r) =
        algebraMap (ZMod 2) (GaloisField 2 n)
          (Algebra.trace (ZMod 2) (GaloisField 2 n) (p + q + r)) := by
      intro p q r; simp [map_add]
    calc
      (u + v) ^ 3 + a⁻¹ * algebraMap (ZMod 2) (GaloisField 2 n)
            (Algebra.trace (ZMod 2) (GaloisField 2 n) (a ^ 3 * (u + v) ^ 9)) +
          (u ^ 3 + a⁻¹ * algebraMap (ZMod 2) (GaloisField 2 n)
            (Algebra.trace (ZMod 2) (GaloisField 2 n) (a ^ 3 * u ^ 9))) +
          (v ^ 3 + a⁻¹ * algebraMap (ZMod 2) (GaloisField 2 n)
            (Algebra.trace (ZMod 2) (GaloisField 2 n) (a ^ 3 * v ^ 9)))
          = ((u + v) ^ 3 + u ^ 3 + v ^ 3) +
              a⁻¹ * (algebraMap (ZMod 2) (GaloisField 2 n)
                  (Algebra.trace (ZMod 2) (GaloisField 2 n) (a ^ 3 * (u + v) ^ 9)) +
                algebraMap (ZMod 2) (GaloisField 2 n)
                  (Algebra.trace (ZMod 2) (GaloisField 2 n) (a ^ 3 * u ^ 9)) +
                algebraMap (ZMod 2) (GaloisField 2 n)
                  (Algebra.trace (ZMod 2) (GaloisField 2 n) (a ^ 3 * v ^ 9))) := by ring
      _ = (u ^ 2 * v + u * v ^ 2) +
            a⁻¹ * algebraMap (ZMod 2) (GaloisField 2 n)
              (Algebra.trace (ZMod 2) (GaloisField 2 n)
                (a ^ 3 * (u + v) ^ 9 + a ^ 3 * u ^ 9 + a ^ 3 * v ^ 9)) := by
            rw [add_cube_diff_char2, htr_add]
      _ = (u ^ 2 * v + u * v ^ 2) +
            a⁻¹ * algebraMap (ZMod 2) (GaloisField 2 n)
              (Algebra.trace (ZMod 2) (GaloisField 2 n) (a ^ 3 * (u ^ 8 * v + u * v ^ 8))) := by
            congr 4
            calc
              a ^ 3 * (u + v) ^ 9 + a ^ 3 * u ^ 9 + a ^ 3 * v ^ 9
                  = a ^ 3 * ((u + v) ^ 9 + u ^ 9 + v ^ 9) := by ring
              _ = a ^ 3 * (u ^ 8 * v + u * v ^ 8) := by rw [add_pow9_diff_char2]
  rw [hD (x + y) z, hD x z, hD y z]
  unfold OMA.S_aist_apn_x3_trace_ccz_permutation.tr
  rw [add_pow_two_char2, add_pow_eight_char2]
  have harg :
      a ^ 3 * ((x ^ 8 + y ^ 8) * z + (x + y) * z ^ 8) =
        a ^ 3 * (x ^ 8 * z + x * z ^ 8) + a ^ 3 * (y ^ 8 * z + y * z ^ 8) := by ring
  rw [harg, map_add, map_add]
  ring

private lemma F_quad_symm (n : ℕ) (a u v : GaloisField 2 n) :
    OMA.S_aist_apn_x3_trace_ccz_permutation.F n a (u + v) +
      OMA.S_aist_apn_x3_trace_ccz_permutation.F n a u +
      OMA.S_aist_apn_x3_trace_ccz_permutation.F n a v =
    OMA.S_aist_apn_x3_trace_ccz_permutation.F n a (v + u) +
      OMA.S_aist_apn_x3_trace_ccz_permutation.F n a v +
      OMA.S_aist_apn_x3_trace_ccz_permutation.F n a u := by
  rw [add_comm u v]
  ring

private noncomputable def walsh (n : ℕ) (a μ l : GaloisField 2 n) : ℤ :=
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  ∑ x : GaloisField 2 n,
    (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n)
      (μ * x + l * OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x)).val

private lemma walsh_eq_finsum (n : ℕ) (a μ l : GaloisField 2 n) :
    walsh n a μ l =
      ∑ᶠ x : GaloisField 2 n,
        (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n)
          (μ * x + l * OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x)).val := by
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  exact (finsum_eq_sum_of_fintype _).symm

private lemma walsh_eq_sum {n : ℕ} [inst : Fintype (GaloisField 2 n)] (a μ l : GaloisField 2 n) :
    walsh n a μ l =
      ∑ x : GaloisField 2 n,
        (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n)
          (μ * x + l * OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x)).val := by
  dsimp only [walsh]
  rw [Subsingleton.elim (Fintype.ofFinite (GaloisField 2 n)) inst]

private noncomputable def quadDiff (n : ℕ) (a x y : GaloisField 2 n) : GaloisField 2 n :=
  OMA.S_aist_apn_x3_trace_ccz_permutation.F n a (x + y) +
    OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x +
    OMA.S_aist_apn_x3_trace_ccz_permutation.F n a y

private def radical (n : ℕ) (a l : GaloisField 2 n) : Submodule (ZMod 2) (GaloisField 2 n) where
  carrier := {h | ∀ x : GaloisField 2 n,
    Algebra.trace (ZMod 2) (GaloisField 2 n) (l * quadDiff n a x h) = 0}
  zero_mem' := fun x => by
    have h0 : quadDiff n a x 0 = 0 := by
      dsimp only [quadDiff]
      rw [add_zero, F_zero, add_zero, CharTwo.add_self_eq_zero]
    rw [h0, mul_zero, map_zero]
  add_mem' := fun {h₁ h₂} hh₁ hh₂ x => by
    have hadd : quadDiff n a x (h₁ + h₂) = quadDiff n a x h₁ + quadDiff n a x h₂ := by
      dsimp only [quadDiff]
      rw [F_quad_symm n a x (h₁ + h₂), F_quad_add n a h₁ h₂ x,
        F_quad_symm n a h₁ x, F_quad_symm n a h₂ x]
    rw [hadd, mul_add, map_add, hh₁ x, hh₂ x, add_zero]
  smul_mem' := fun r {h} hh x => by
    by_cases hr : r = 0
    · subst hr
      rw [zero_smul]
      have h0 : quadDiff n a x 0 = 0 := by
        dsimp only [quadDiff]
        rw [add_zero, F_zero, add_zero, CharTwo.add_self_eq_zero]
      rw [h0, mul_zero, map_zero]
    · rw [zmod2_eq_one_of_ne_zero hr, one_smul]
      exact hh x

private lemma sum_mul_sum_eq_sum_prod {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℤ) (g : β → ℤ) :
    (∑ x : α, f x) * (∑ y : β, g y) = ∑ p : α × β, f p.1 * g p.2 := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _

private lemma walsh_zero_mod_three {n : ℕ} (hn : 0 < n) (heven : Even n)
    (a l : GaloisField 2 n) : walsh n a 0 l % 3 = 1 := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  let : Fintype (GaloisField 2 n)ˣ := Fintype.ofFinite (GaloisField 2 n)ˣ
  rcases exists_order_three_unit hn heven with ⟨u, hu_ord⟩
  let H : Subgroup (GaloisField 2 n)ˣ := Subgroup.zpowers u
  let : Fintype H := Fintype.ofFinite H
  let : Fintype ((GaloisField 2 n)ˣ ⧸ H) := Fintype.ofFinite ((GaloisField 2 n)ˣ ⧸ H)
  have hcardH : Fintype.card H = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hu_ord]
  have hH_pow3 : ∀ h : H, ((h : (GaloisField 2 n)ˣ) : GaloisField 2 n) ^ 3 = 1 := by
    rintro ⟨h, hh⟩
    rcases Subgroup.mem_zpowers_iff.mp hh with ⟨j, rfl⟩
    have hu3 : u ^ 3 = 1 := by rw [← hu_ord, pow_orderOf_eq_one]
    have hj3 : (u ^ j) ^ 3 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm j (3 : ℕ), zpow_mul, zpow_natCast, hu3, one_zpow]
    change ((u ^ j : (GaloisField 2 n)ˣ) : GaloisField 2 n) ^ 3 = 1
    rw [← Units.val_pow_eq_pow_val, hj3, Units.val_one]
  let g : GaloisField 2 n → ℤ := fun x =>
    (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n)
      (l * OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x)).val
  have hg0 : g 0 = 1 := by
    dsimp only [g]
    rw [F_zero, mul_zero, map_zero, neg_one_pow_zmod2_zero]
  have hsplit : walsh n a 0 l = g 0 + ∑ x : (GaloisField 2 n)ˣ, g (x : GaloisField 2 n) := by
    dsimp only [walsh, g]
    have hrew :
        (∑ x : GaloisField 2 n,
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n)
            (0 * x + l * OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x)).val) =
        ∑ x : GaloisField 2 n, g x := by
      refine Finset.sum_congr rfl fun x _ => by simp [g]
    rw [hrew, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : GaloisField 2 n))]
    congr 1
    refine (Finset.sum_bij (fun (x : (GaloisField 2 n)ˣ) _ => (x : GaloisField 2 n))
      (fun x _ => Finset.mem_erase.mpr ⟨Units.ne_zero x, Finset.mem_univ _⟩)
      (fun x₁ _ x₂ _ h => Units.ext h)
      (fun y hy => ⟨Units.mk0 y (Finset.mem_erase.mp hy).1, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).symm
  have h3dvd :
      (∑ x : (GaloisField 2 n)ˣ, g (x : GaloisField 2 n)) =
        3 * ∑ c : (GaloisField 2 n)ˣ ⧸ H, g ((c.out : (GaloisField 2 n)ˣ) : GaloisField 2 n) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (GaloisField 2 n)ˣ))
      (t := (Finset.univ : Finset ((GaloisField 2 n)ˣ ⧸ H)))
      (g := (QuotientGroup.mk : (GaloisField 2 n)ˣ → (GaloisField 2 n)ˣ ⧸ H))
      (fun _ _ => Finset.mem_univ _)
      (fun x => g (x : GaloisField 2 n))
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hconst :
        (∑ x ∈ Finset.univ.filter (fun x : (GaloisField 2 n)ˣ => (QuotientGroup.mk x : _ ⧸ H) = c),
          g (x : GaloisField 2 n)) =
        ∑ _h : H, g ((c.out : (GaloisField 2 n)ˣ) : GaloisField 2 n) := by
      refine (Finset.sum_bij (fun (h : H) _ => c.out * (h : (GaloisField 2 n)ˣ))
        (fun h _ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have heq : (QuotientGroup.mk (c.out * (h : (GaloisField 2 n)ˣ)) : _ ⧸ H) =
              QuotientGroup.mk c.out := by
            rw [QuotientGroup.eq]
            have hinv : (c.out * (h : (GaloisField 2 n)ˣ))⁻¹ * c.out = (h : (GaloisField 2 n)ˣ)⁻¹ := by
              group
            rw [hinv]
            exact H.inv_mem h.2
          exact heq.trans (Quotient.out_eq c))
        (fun h₁ _ h₂ _ heq => Subtype.ext (mul_left_cancel heq))
        (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hqeq : (QuotientGroup.mk c.out : _ ⧸ H) = QuotientGroup.mk x :=
            (Quotient.out_eq c).trans hx.symm
          have hmem : c.out⁻¹ * x ∈ H := QuotientGroup.eq.mp hqeq
          exact ⟨⟨c.out⁻¹ * x, hmem⟩, Finset.mem_univ _, by simp⟩)
        (fun h _ => by
          dsimp only [g]
          rw [Units.val_mul, mul_comm ((c.out : (GaloisField 2 n)ˣ) : GaloisField 2 n),
            F_mul_cube_root n a _ _ (hH_pow3 h)])).symm
    rw [hconst, Finset.sum_const, Finset.card_univ, hcardH, nsmul_eq_mul]
    norm_cast
  rw [hsplit, hg0, h3dvd]
  omega

private lemma walsh_sq_eq {n : ℕ} (hn : 0 < n) (a μ l : GaloisField 2 n) :
    (walsh n a μ l) ^ 2 =
      if (∀ h ∈ radical n a l,
          Algebra.trace (ZMod 2) (GaloisField 2 n)
            (μ * h + l * OMA.S_aist_apn_x3_trace_ccz_permutation.F n a h) = 0) then
        (2 : ℤ) ^ (n + Module.finrank (ZMod 2) (radical n a l))
      else 0 := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  let : Fintype (radical n a l) := Fintype.ofFinite (radical n a l)
  have hcardK : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn.ne']
  let Fa := OMA.S_aist_apn_x3_trace_ccz_permutation.F n a
  let Tr := Algebra.trace (ZMod 2) (GaloisField 2 n)
  have hexpand :
      (walsh n a μ l) ^ 2 =
        ∑ h : GaloisField 2 n,
          (-1 : ℤ) ^ (Tr (μ * h + l * Fa h)).val *
            ∑ x : GaloisField 2 n, (-1 : ℤ) ^ (Tr (l * quadDiff n a x h)).val := by
    rw [sq]
    dsimp only [walsh, Fa, Tr]
    rw [Finset.sum_mul]
    have h1 :
        (∑ x : GaloisField 2 n,
          (-1 : ℤ) ^ (Tr (μ * x + l * Fa x)).val *
            ∑ y : GaloisField 2 n, (-1 : ℤ) ^ (Tr (μ * y + l * Fa y)).val) =
        ∑ x : GaloisField 2 n, ∑ h : GaloisField 2 n,
          (-1 : ℤ) ^ (Tr (μ * x + l * Fa x)).val *
            (-1 : ℤ) ^ (Tr (μ * (x + h) + l * Fa (x + h))).val := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact (Fintype.sum_bijective (fun h => x + h) (Equiv.addLeft x).bijective _ _ (fun _ => rfl)).symm
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← neg_one_pow_zmod2_add, ← neg_one_pow_zmod2_add, ← map_add, ← map_add]
    congr 3
    dsimp only [quadDiff, Fa]
    have hx2 : μ * x + μ * x = 0 := CharTwo.add_self_eq_zero _
    have hFh2 : l * Fa h + l * Fa h = 0 := CharTwo.add_self_eq_zero _
    calc
      μ * x + l * Fa x + (μ * (x + h) + l * Fa (x + h))
          = (μ * x + μ * x) + μ * h + l * Fa (x + h) + l * Fa x := by ring
      _ = μ * h + l * Fa (x + h) + l * Fa x + (l * Fa h + l * Fa h) := by
            rw [hx2, zero_add, hFh2, add_zero]
      _ = μ * h + l * Fa h + l * (Fa (x + h) + Fa x + Fa h) := by ring
  have hinner : ∀ h : GaloisField 2 n,
      (∑ x : GaloisField 2 n, (-1 : ℤ) ^ (Tr (l * quadDiff n a x h)).val) =
        if h ∈ radical n a l then (2 : ℤ) ^ n else 0 := by
    intro h
    let Lh : GaloisField 2 n →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => Tr (l * quadDiff n a x h)
        map_add' := fun x₁ x₂ => by
          dsimp only [quadDiff]
          rw [F_quad_add n a x₁ x₂ h, mul_add, map_add]
        map_smul' := fun r x => by
          by_cases hr : r = 0
          · subst hr
            simp only [zero_smul, RingHom.id_apply]
            have h0 : quadDiff n a 0 h = 0 := by
              dsimp only [quadDiff]
              rw [zero_add, F_zero, add_zero, CharTwo.add_self_eq_zero]
            rw [h0, mul_zero, map_zero]
          · rw [zmod2_eq_one_of_ne_zero hr]
            simp }
    have hs := sum_linear_char Lh
    change (∑ x : GaloisField 2 n, (-1 : ℤ) ^ (Tr (l * quadDiff n a x h)).val) =
      if Lh = 0 then (Fintype.card (GaloisField 2 n) : ℤ) else 0 at hs
    rw [hs, hcardK]
    have hiff : Lh = 0 ↔ h ∈ radical n a l := by
      constructor
      · intro h0 x
        exact congrArg (fun f => f x) h0
      · intro hmem
        ext x
        exact hmem x
    by_cases hmem : h ∈ radical n a l
    · simp [hiff.mpr hmem, hmem]
    · have hne : Lh ≠ 0 := fun h0 => hmem (hiff.mp h0)
      simp [hne, hmem]
  rw [hexpand]
  simp_rw [hinner]
  have hsumR :
      (∑ h : GaloisField 2 n,
        (-1 : ℤ) ^ (Tr (μ * h + l * Fa h)).val * (if h ∈ radical n a l then (2 : ℤ) ^ n else 0)) =
      (2 : ℤ) ^ n * ∑ h : radical n a l,
        (-1 : ℤ) ^ (Tr (μ * (h : GaloisField 2 n) + l * Fa (h : GaloisField 2 n))).val := by
    rw [Finset.mul_sum]
    have hfilt :
        (∑ h : GaloisField 2 n,
          (-1 : ℤ) ^ (Tr (μ * h + l * Fa h)).val * (if h ∈ radical n a l then (2 : ℤ) ^ n else 0)) =
        ∑ h ∈ Finset.univ.filter (fun h : GaloisField 2 n => h ∈ radical n a l),
          (2 : ℤ) ^ n * (-1 : ℤ) ^ (Tr (μ * h + l * Fa h)).val := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ => ?_
      split_ifs <;> ring
    rw [hfilt]
    refine (Finset.sum_bij (fun (h : radical n a l) _ => (h : GaloisField 2 n))
      (fun h _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
      (fun h₁ _ h₂ _ heq => Subtype.ext heq)
      (fun h hh => ⟨⟨h, (Finset.mem_filter.mp hh).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).symm
  rw [hsumR]
  let Φ : radical n a l →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun h => Tr (μ * (h : GaloisField 2 n) + l * Fa (h : GaloisField 2 n))
      map_add' := fun h₁ h₂ => by
        have hD0 : Tr (l * quadDiff n a (h₁ : GaloisField 2 n) (h₂ : GaloisField 2 n)) = 0 := h₂.2 h₁
        have heq :
            Tr (μ * ((h₁ : GaloisField 2 n) + h₂) + l * Fa ((h₁ : GaloisField 2 n) + h₂)) +
              Tr (μ * (h₁ : GaloisField 2 n) + l * Fa (h₁ : GaloisField 2 n)) +
              Tr (μ * (h₂ : GaloisField 2 n) + l * Fa (h₂ : GaloisField 2 n)) =
            Tr (l * quadDiff n a (h₁ : GaloisField 2 n) (h₂ : GaloisField 2 n)) := by
          rw [← map_add, ← map_add]
          congr 1
          dsimp only [quadDiff, Fa]
          have hm1 : μ * (h₁ : GaloisField 2 n) + μ * h₁ = 0 := CharTwo.add_self_eq_zero _
          have hm2 : μ * (h₂ : GaloisField 2 n) + μ * h₂ = 0 := CharTwo.add_self_eq_zero _
          calc
            μ * ((h₁ : GaloisField 2 n) + h₂) + l * Fa (h₁ + h₂) +
                (μ * h₁ + l * Fa h₁) + (μ * h₂ + l * Fa h₂)
                = (μ * h₁ + μ * h₁) + (μ * h₂ + μ * h₂) +
                    l * (Fa (h₁ + h₂) + Fa h₁ + Fa h₂) := by ring
            _ = l * (Fa (h₁ + h₂) + Fa h₁ + Fa h₂) := by rw [hm1, hm2, zero_add, zero_add]
        rw [hD0] at heq
        have hfinal := congrArg (· + Tr (μ * (h₁ : GaloisField 2 n) + l * Fa h₁) +
          Tr (μ * (h₂ : GaloisField 2 n) + l * Fa h₂)) heq
        have ha1 : Tr (μ * (h₁ : GaloisField 2 n) + l * Fa h₁) +
            Tr (μ * (h₁ : GaloisField 2 n) + l * Fa h₁) = 0 := CharTwo.add_self_eq_zero _
        have ha2 : Tr (μ * (h₂ : GaloisField 2 n) + l * Fa h₂) +
            Tr (μ * (h₂ : GaloisField 2 n) + l * Fa h₂) = 0 := CharTwo.add_self_eq_zero _
        calc
          Tr (μ * ((h₁ : GaloisField 2 n) + h₂) + l * Fa (h₁ + h₂))
              = Tr (μ * ((h₁ : GaloisField 2 n) + h₂) + l * Fa (h₁ + h₂)) +
                  (Tr (μ * (h₁ : GaloisField 2 n) + l * Fa h₁) +
                    Tr (μ * (h₁ : GaloisField 2 n) + l * Fa h₁)) +
                  (Tr (μ * (h₂ : GaloisField 2 n) + l * Fa h₂) +
                    Tr (μ * (h₂ : GaloisField 2 n) + l * Fa h₂)) := by rw [ha1, ha2, add_zero, add_zero]
          _ = Tr (μ * ((h₁ : GaloisField 2 n) + h₂) + l * Fa (h₁ + h₂)) +
                Tr (μ * (h₁ : GaloisField 2 n) + l * Fa h₁) +
                Tr (μ * (h₂ : GaloisField 2 n) + l * Fa h₂) +
                Tr (μ * (h₁ : GaloisField 2 n) + l * Fa h₁) +
                Tr (μ * (h₂ : GaloisField 2 n) + l * Fa h₂) := by ring
          _ = 0 + Tr (μ * (h₁ : GaloisField 2 n) + l * Fa h₁) +
                Tr (μ * (h₂ : GaloisField 2 n) + l * Fa h₂) := hfinal
          _ = Tr (μ * (h₁ : GaloisField 2 n) + l * Fa h₁) +
                Tr (μ * (h₂ : GaloisField 2 n) + l * Fa h₂) := by rw [zero_add]
      map_smul' := fun r h => by
        by_cases hr : r = 0
        · subst hr
          simp [Fa, F_zero]
        · rw [zmod2_eq_one_of_ne_zero hr]
          simp }
  have hΦ := sum_linear_char Φ
  have hΦ_iff : Φ = 0 ↔ ∀ h ∈ radical n a l, Tr (μ * h + l * Fa h) = 0 := by
    constructor
    · intro h0 h hh
      exact congrArg (fun f => f ⟨h, hh⟩) h0
    · intro hall
      ext ⟨h, hh⟩
      exact hall h hh
  change (2 : ℤ) ^ n * (∑ h : radical n a l, (-1 : ℤ) ^ (Φ h).val) = _
  rw [hΦ, card_submodule_eq_two_pow (radical n a l)]
  by_cases hall : ∀ h ∈ radical n a l, Tr (μ * h + l * Fa h) = 0
  · rw [if_pos (hΦ_iff.mpr hall)]
    dsimp only [Tr, Fa] at hall
    rw [if_pos hall]
    push_cast
    rw [← pow_add]
  · have hne : Φ ≠ 0 := fun h0 => hall (hΦ_iff.mp h0)
    rw [if_neg hne, mul_zero]
    dsimp only [Tr, Fa] at hall
    rw [if_neg hall]

private lemma walsh_zero_signed {n m : ℕ} (hn_pos : 0 < n) (hm_eq : n = 2 * m) (hm_even : Even m)
    (a l : GaloisField 2 n) :
    ∃ s : ℕ, Module.finrank (ZMod 2) (radical n a l) = 2 * s ∧
      walsh n a 0 l = (-1 : ℤ) ^ s * (2 : ℤ) ^ (m + s) := by
  have hn_even : Even n := ⟨m, by omega⟩
  have hmod := walsh_zero_mod_three hn_pos hn_even a l
  have hne0 : walsh n a 0 l ≠ 0 := by omega
  have hsq := walsh_sq_eq hn_pos a 0 l
  have hcond : ∀ h ∈ radical n a l,
      Algebra.trace (ZMod 2) (GaloisField 2 n)
        (0 * h + l * OMA.S_aist_apn_x3_trace_ccz_permutation.F n a h) = 0 := by
    by_contra hc
    rw [if_neg hc] at hsq
    exact hne0 (sq_eq_zero_iff.mp hsq)
  rw [if_pos hcond] at hsq
  rcases int_sq_eq_two_pow_implies_even_exp hsq with ⟨heven_exp, hsign⟩
  have hr_even : Even (Module.finrank (ZMod 2) (radical n a l)) := by
    rcases heven_exp with ⟨t, ht⟩
    refine ⟨t - m, ?_⟩
    omega
  rcases hr_even with ⟨s, hs⟩
  have hhalf : (n + Module.finrank (ZMod 2) (radical n a l)) / 2 = m + s := by omega
  rw [hhalf] at hsign
  refine ⟨s, by omega, ?_⟩
  have h2m_mod : (2 : ℤ) ^ m % 3 = 1 := by
    rcases hm_even with ⟨r, rfl⟩
    rw [← two_mul]
    exact two_pow_even_mod_three r
  have h2ms_mod : (((-1 : ℤ) ^ s * (2 : ℤ) ^ (m + s)) % 3) = 1 := by
    rw [pow_add, show (-1 : ℤ) ^ s * ((2 : ℤ) ^ m * (2 : ℤ) ^ s) =
      (2 : ℤ) ^ m * ((-1 : ℤ) ^ s * (2 : ℤ) ^ s) by ring]
    rw [Int.mul_emod, h2m_mod, signed_two_pow_mod_three s]
    norm_num
  rcases hsign with hpos | hneg
  · by_cases hs_even : Even s
    · rcases hs_even with ⟨t, rfl⟩
      rw [show (-1 : ℤ) ^ (t + t) = 1 by rw [← two_mul, pow_mul]; norm_num, one_mul]
      exact hpos
    · exfalso
      have hs_odd : Odd s := Nat.not_even_iff_odd.mp hs_even
      rcases hs_odd with ⟨t, rfl⟩
      have hneg1 : (-1 : ℤ) ^ (2 * t + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hneg1, neg_one_mul] at h2ms_mod
      rw [hpos] at hmod
      omega
  · by_cases hs_even : Even s
    · exfalso
      rcases hs_even with ⟨t, rfl⟩
      have hpos1 : (-1 : ℤ) ^ (t + t) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hpos1, one_mul] at h2ms_mod
      rw [hneg] at hmod
      omega
    · have hs_odd : Odd s := Nat.not_even_iff_odd.mp hs_even
      rcases hs_odd with ⟨t, rfl⟩
      have hneg1 : (-1 : ℤ) ^ (2 * t + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hneg1, neg_one_mul]
      exact hneg

private lemma walsh_parseval {n : ℕ} [Fintype (GaloisField 2 n)] (hn : 0 < n)
    (a l : GaloisField 2 n) :
    ∑ μ : GaloisField 2 n, (walsh n a μ l) ^ 2 = (2 : ℤ) ^ (2 * n) := by
  classical
  have hcardK : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn.ne']
  let Fa := OMA.S_aist_apn_x3_trace_ccz_permutation.F n a
  let Tr := Algebra.trace (ZMod 2) (GaloisField 2 n)
  have h1 :
      (∑ μ : GaloisField 2 n, (walsh n a μ l) ^ 2) =
        ∑ x : GaloisField 2 n, ∑ y : GaloisField 2 n,
          (-1 : ℤ) ^ (Tr (l * Fa x + l * Fa y)).val *
            ∑ μ : GaloisField 2 n, (-1 : ℤ) ^ (Tr ((x + y) * μ)).val := by
    have hexp : ∀ μ : GaloisField 2 n,
        (walsh n a μ l) ^ 2 = ∑ x : GaloisField 2 n, ∑ y : GaloisField 2 n,
          (-1 : ℤ) ^ (Tr (l * Fa x + l * Fa y)).val * (-1 : ℤ) ^ (Tr ((x + y) * μ)).val := by
      intro μ
      rw [sq, walsh_eq_sum]
      dsimp only [Fa, Tr]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← neg_one_pow_zmod2_add, ← neg_one_pow_zmod2_add, ← map_add, ← map_add]
      congr 3
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum]
  rw [h1]
  have h2 : ∀ x y : GaloisField 2 n,
      (-1 : ℤ) ^ (Tr (l * Fa x + l * Fa y)).val *
        (∑ μ : GaloisField 2 n, (-1 : ℤ) ^ (Tr ((x + y) * μ)).val) =
      if y = x then (2 : ℤ) ^ n else 0 := by
    intro x y
    rw [sum_neg_one_trace_mul (x + y), hcardK]
    by_cases hyx : y = x
    · subst hyx
      simp [CharTwo.add_self_eq_zero]
    · have hne : x + y ≠ 0 := by
        intro h0
        have := congrArg (· + y) h0
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
        exact hyx this.symm
      simp [hyx, hne]
  simp_rw [h2]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    hcardK, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, two_mul]

private lemma walsh_fourth_sum_eq {n : ℕ} [Fintype (GaloisField 2 n)] (hn : 0 < n)
    (a : GaloisField 2 n) (ha : a ≠ 0) :
    ∑ l : GaloisField 2 n, ∑ μ : GaloisField 2 n, (walsh n a μ l) ^ 4 =
      (2 : ℤ) ^ (2 * n) * (3 * (2 : ℤ) ^ (2 * n) - 2 * (2 : ℤ) ^ n) := by
  classical
  have hcardK : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn.ne']
  let Fa := OMA.S_aist_apn_x3_trace_ccz_permutation.F n a
  let Tr := Algebra.trace (ZMod 2) (GaloisField 2 n)
  let S4 : Finset ((GaloisField 2 n × GaloisField 2 n) × (GaloisField 2 n × GaloisField 2 n)) :=
    Finset.univ.filter (fun q =>
      q.1.1 + q.1.2 + q.2.1 + q.2.2 = 0 ∧
        Fa q.1.1 + Fa q.1.2 + Fa q.2.1 + Fa q.2.2 = 0)
  have h4_eq_card :
      (∑ l : GaloisField 2 n, ∑ μ : GaloisField 2 n, (walsh n a μ l) ^ 4) =
        (2 : ℤ) ^ (2 * n) * (S4.card : ℤ) := by
    have hexp : ∀ l μ : GaloisField 2 n,
        (walsh n a μ l) ^ 4 =
          ∑ q : (GaloisField 2 n × GaloisField 2 n) × (GaloisField 2 n × GaloisField 2 n),
            (-1 : ℤ) ^ (Tr ((q.1.1 + q.1.2 + q.2.1 + q.2.2) * μ)).val *
              (-1 : ℤ) ^ (Tr ((Fa q.1.1 + Fa q.1.2 + Fa q.2.1 + Fa q.2.2) * l)).val := by
      intro l μ
      have hpow4 : (walsh n a μ l) ^ 4 =
          ((walsh n a μ l) * (walsh n a μ l)) * ((walsh n a μ l) * (walsh n a μ l)) := by ring
      rw [hpow4, walsh_eq_sum]
      dsimp only [Fa, Tr]
      rw [sum_mul_sum_eq_sum_prod, sum_mul_sum_eq_sum_prod]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← neg_one_pow_zmod2_add, ← neg_one_pow_zmod2_add, ← neg_one_pow_zmod2_add,
        ← neg_one_pow_zmod2_add, ← map_add, ← map_add, ← map_add, ← map_add]
      congr 3
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap :
        (∑ μ : GaloisField 2 n, ∑ l : GaloisField 2 n,
          ∑ q : (GaloisField 2 n × GaloisField 2 n) × (GaloisField 2 n × GaloisField 2 n),
            (-1 : ℤ) ^ (Tr ((q.1.1 + q.1.2 + q.2.1 + q.2.2) * μ)).val *
              (-1 : ℤ) ^ (Tr ((Fa q.1.1 + Fa q.1.2 + Fa q.2.1 + Fa q.2.2) * l)).val) =
        ∑ q : (GaloisField 2 n × GaloisField 2 n) × (GaloisField 2 n × GaloisField 2 n),
          (∑ μ : GaloisField 2 n, (-1 : ℤ) ^ (Tr ((q.1.1 + q.1.2 + q.2.1 + q.2.2) * μ)).val) *
            (∑ l : GaloisField 2 n, (-1 : ℤ) ^ (Tr ((Fa q.1.1 + Fa q.1.2 + Fa q.2.1 + Fa q.2.2) * l)).val) := by
      calc
        (∑ μ : GaloisField 2 n, ∑ l : GaloisField 2 n,
          ∑ q : (GaloisField 2 n × GaloisField 2 n) × (GaloisField 2 n × GaloisField 2 n),
            (-1 : ℤ) ^ (Tr ((q.1.1 + q.1.2 + q.2.1 + q.2.2) * μ)).val *
              (-1 : ℤ) ^ (Tr ((Fa q.1.1 + Fa q.1.2 + Fa q.2.1 + Fa q.2.2) * l)).val)
            = ∑ μ : GaloisField 2 n,
                ∑ q : (GaloisField 2 n × GaloisField 2 n) × (GaloisField 2 n × GaloisField 2 n),
                  ∑ l : GaloisField 2 n,
                    (-1 : ℤ) ^ (Tr ((q.1.1 + q.1.2 + q.2.1 + q.2.2) * μ)).val *
                      (-1 : ℤ) ^ (Tr ((Fa q.1.1 + Fa q.1.2 + Fa q.2.1 + Fa q.2.2) * l)).val := by
              refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
        _ = ∑ q : (GaloisField 2 n × GaloisField 2 n) × (GaloisField 2 n × GaloisField 2 n),
              ∑ μ : GaloisField 2 n, ∑ l : GaloisField 2 n,
                (-1 : ℤ) ^ (Tr ((q.1.1 + q.1.2 + q.2.1 + q.2.2) * μ)).val *
                  (-1 : ℤ) ^ (Tr ((Fa q.1.1 + Fa q.1.2 + Fa q.2.1 + Fa q.2.2) * l)).val :=
              Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun μ _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    have hterm : ∀ q : (GaloisField 2 n × GaloisField 2 n) × (GaloisField 2 n × GaloisField 2 n),
        (∑ μ : GaloisField 2 n, (-1 : ℤ) ^ (Tr ((q.1.1 + q.1.2 + q.2.1 + q.2.2) * μ)).val) *
          (∑ l : GaloisField 2 n, (-1 : ℤ) ^ (Tr ((Fa q.1.1 + Fa q.1.2 + Fa q.2.1 + Fa q.2.2) * l)).val) =
        if q ∈ S4 then (2 : ℤ) ^ (2 * n) else 0 := by
      intro q
      rw [sum_neg_one_trace_mul, sum_neg_one_trace_mul, hcardK]
      simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_pow, Nat.cast_ofNat]
      by_cases h1 : q.1.1 + q.1.2 + q.2.1 + q.2.2 = 0 <;>
        by_cases h2 : Fa q.1.1 + Fa q.1.2 + Fa q.2.1 + Fa q.2.2 = 0 <;>
        simp [h1, h2, ← pow_add, two_mul]
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hS4_card : (S4.card : ℤ) = 3 * (2 : ℤ) ^ (2 * n) - 2 * (2 : ℤ) ^ n := by
    let A : Finset ((GaloisField 2 n × GaloisField 2 n) × (GaloisField 2 n × GaloisField 2 n)) :=
      Finset.univ.filter (fun q => q.1.1 = q.1.2 ∧ q.2.1 = q.2.2)
    let B : Finset ((GaloisField 2 n × GaloisField 2 n) × (GaloisField 2 n × GaloisField 2 n)) :=
      Finset.univ.filter (fun q => q.1.1 ≠ q.1.2 ∧ q.2.1 = q.1.1 ∧ q.2.2 = q.1.2)
    let C : Finset ((GaloisField 2 n × GaloisField 2 n) × (GaloisField 2 n × GaloisField 2 n)) :=
      Finset.univ.filter (fun q => q.1.1 ≠ q.1.2 ∧ q.2.1 = q.1.2 ∧ q.2.2 = q.1.1)
    have hS4_eq : S4 = A ∪ (B ∪ C) := by
      ext ⟨⟨x₁, x₂⟩, ⟨x₃, x₄⟩⟩
      simp only [S4, A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hFx⟩
        by_cases h12 : x₁ = x₂
        · left
          subst h12
          rw [CharTwo.add_self_eq_zero, zero_add] at hx
          have h34 : x₃ = x₄ := by
            have := congrArg (· + x₄) hx
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
            exact this
          exact ⟨rfl, h34⟩
        · right
          let h := x₁ + x₂
          have hh : h ≠ 0 := by
            intro h0
            have := congrArg (· + x₂) h0
            dsimp only [h] at this
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
            exact h12 this
          have hx2 : x₂ = x₁ + h := by
            dsimp only [h]
            rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
          have hx4 : x₄ = x₃ + h := by
            have := congrArg (· + x₄) hx
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
            dsimp only [h]
            rw [← this]
            ring
          let z := x₁ + x₃
          have hDz : quadDiff n a z h = 0 := by
            have hlin : quadDiff n a z h = quadDiff n a x₁ h + quadDiff n a x₃ h :=
              F_quad_add n a x₁ x₃ h
            rw [hlin]
            dsimp only [quadDiff, Fa]
            rw [← hx2, ← hx4]
            have hFh2 : Fa h + Fa h = 0 := CharTwo.add_self_eq_zero _
            calc
              Fa x₂ + Fa x₁ + Fa h + (Fa x₄ + Fa x₃ + Fa h)
                  = (Fa x₁ + Fa x₂ + Fa x₃ + Fa x₄) + (Fa h + Fa h) := by ring
              _ = 0 := by rw [hFx, hFh2, add_zero]
          rcases (F_apn_kernel n a h z ha hh).mp hDz with hz0 | hzh
          · left
            have h31 : x₃ = x₁ := by
              have := congrArg (· + x₁) hz0
              dsimp only [z] at this
              rw [add_comm x₁ x₃, add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
              exact this
            exact ⟨h12, h31, by rw [hx4, h31, ← hx2]⟩
          · right
            have h32 : x₃ = x₂ := by
              have := congrArg (· + x₁) hzh
              dsimp only [z, h] at this
              rw [add_comm x₁ x₃, add_assoc, CharTwo.add_self_eq_zero, add_zero,
                add_comm x₁ x₂, add_assoc, CharTwo.add_self_eq_zero, add_zero] at this
              exact this
            have h41 : x₄ = x₁ := by
              rw [hx4, h32]
              dsimp only [h]
              rw [add_comm x₁ x₂, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
            exact ⟨h12, h32, h41⟩
      · rintro (⟨h12, h34⟩ | ⟨_, h31, h42⟩ | ⟨_, h32, h41⟩)
        · rw [h12, h34]
          exact ⟨by rw [CharTwo.add_self_eq_zero, zero_add, CharTwo.add_self_eq_zero],
            by rw [CharTwo.add_self_eq_zero, zero_add, CharTwo.add_self_eq_zero]⟩
        · rw [h31, h42]
          constructor
          · calc
              x₁ + x₂ + x₁ + x₂ = (x₁ + x₁) + (x₂ + x₂) := by ring
              _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
          · calc
              Fa x₁ + Fa x₂ + Fa x₁ + Fa x₂ = (Fa x₁ + Fa x₁) + (Fa x₂ + Fa x₂) := by ring
              _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
        · rw [h32, h41]
          constructor
          · calc
              x₁ + x₂ + x₂ + x₁ = (x₁ + x₁) + (x₂ + x₂) := by ring
              _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
          · calc
              Fa x₁ + Fa x₂ + Fa x₂ + Fa x₁ = (Fa x₁ + Fa x₁) + (Fa x₂ + Fa x₂) := by ring
              _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
    have hdisjAB : Disjoint A (B ∪ C) := by
      rw [Finset.disjoint_left]
      intro q hqA hqBC
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hqA hqBC
      rcases hqBC with hB | hC
      · exact hB.1 hqA.1
      · exact hC.1 hqA.1
    have hdisjBC : Disjoint B C := by
      rw [Finset.disjoint_left]
      intro q hqB hqC
      simp only [B, C, Finset.mem_filter, Finset.mem_univ, true_and] at hqB hqC
      exact hqB.1 (hqB.2.1.symm.trans hqC.2.1)
    have hcardA : A.card = 2 ^ (2 * n) := by
      have hbij : A.card = Fintype.card (GaloisField 2 n × GaloisField 2 n) := by
        refine (Finset.card_bij (fun (p : GaloisField 2 n × GaloisField 2 n) _ => ((p.1, p.1), (p.2, p.2)))
          (fun p _ => by simp [A])
          (fun p₁ _ p₂ _ h => Prod.ext (congrArg (fun q => q.1.1) h) (congrArg (fun q => q.2.1) h))
          (fun q hq => by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            exact ⟨(q.1.1, q.2.1), Finset.mem_univ _, by
              ext <;> simp [hq.1, hq.2]⟩)).symm
      rw [hbij, Fintype.card_prod, hcardK, ← pow_add, two_mul]
    have hcardB : B.card = 2 ^ (2 * n) - 2 ^ n := by
      let Dset : Finset (GaloisField 2 n × GaloisField 2 n) :=
        Finset.univ.filter (fun p => p.1 ≠ p.2)
      have hbij : B.card = Dset.card := by
        refine (Finset.card_bij (fun (p : GaloisField 2 n × GaloisField 2 n) _ => ((p.1, p.2), (p.1, p.2)))
          (fun p hp => by
            simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            simp [B, hp])
          (fun p₁ _ p₂ _ h => congrArg Prod.fst h)
          (fun q hq => by
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            refine ⟨(q.1.1, q.1.2), by simp [Dset, hq.1], ?_⟩
            ext <;> simp [hq.2.1, hq.2.2])).symm
      have hDcard : Dset.card = 2 ^ (2 * n) - 2 ^ n := by
        have hcompl := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (GaloisField 2 n × GaloisField 2 n)))
          (p := fun p => p.1 = p.2)
        have hdiag : (Finset.univ.filter (fun p : GaloisField 2 n × GaloisField 2 n => p.1 = p.2)).card = 2 ^ n := by
          have hb : (Finset.univ.filter (fun p : GaloisField 2 n × GaloisField 2 n => p.1 = p.2)).card =
              Fintype.card (GaloisField 2 n) := by
            refine (Finset.card_bij (fun (x : GaloisField 2 n) _ => (x, x))
              (fun x _ => by simp)
              (fun x₁ _ x₂ _ h => congrArg Prod.fst h)
              (fun p hp => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
                exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp⟩)).symm
          rw [hb, hcardK]
        have hD_eq : Dset =
            Finset.univ.filter (fun p : GaloisField 2 n × GaloisField 2 n => ¬ p.1 = p.2) := by
          ext p
          simp [Dset]
        rw [hD_eq]
        rw [hdiag, Finset.card_univ, Fintype.card_prod, hcardK, ← pow_add, ← two_mul] at hcompl
        omega
      rw [hbij, hDcard]
    have hcardC : C.card = B.card := by
      refine Finset.card_bij (fun q _ => ((q.1.1, q.1.2), (q.2.2, q.2.1)))
        (fun q hq => by
          simp only [B, C, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact ⟨hq.1, hq.2.2, hq.2.1⟩)
        (fun q₁ _ q₂ _ h => by
          ext
          · exact congrArg (fun q => q.1.1) h
          · exact congrArg (fun q => q.1.2) h
          · exact congrArg (fun q => q.2.2) h
          · exact congrArg (fun q => q.2.1) h)
        (fun q hq => by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨((q.1.1, q.1.2), (q.2.2, q.2.1)), by simp [C, hq.1, hq.2.1, hq.2.2], ?_⟩
          ext <;> rfl)
    rw [hS4_eq, Finset.card_union_of_disjoint hdisjAB, Finset.card_union_of_disjoint hdisjBC,
      hcardC, hcardA, hcardB]
    have hle : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hle]
    push_cast
    ring
  rw [h4_eq_card, hS4_card]

private lemma nonbent_walsh_zero {n m : ℕ} (hn_pos : 0 < n) (hm_eq : n = 2 * m) (hm_even : Even m)
    (a : GaloisField 2 n) (ha : a ≠ 0) :
    ∀ l : GaloisField 2 n, l ≠ 0 →
      (∃ μ : GaloisField 2 n, walsh n a μ l = 0) →
      walsh n a 0 l = -((2 : ℤ) ^ (m + 1)) := by
  classical
  have hn_even : Even n := ⟨m, by omega⟩
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  have hcardK : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn_pos.ne']
  let s_of : GaloisField 2 n → ℕ :=
    fun l => Classical.choose (walsh_zero_signed hn_pos hm_eq hm_even a l)
  have hs_spec : ∀ l : GaloisField 2 n,
      Module.finrank (ZMod 2) (radical n a l) = 2 * s_of l ∧
        walsh n a 0 l = (-1 : ℤ) ^ s_of l * (2 : ℤ) ^ (m + s_of l) :=
    fun l => Classical.choose_spec (walsh_zero_signed hn_pos hm_eq hm_even a l)
  have hFourth_l : ∀ l : GaloisField 2 n,
      ∑ μ : GaloisField 2 n, (walsh n a μ l) ^ 4 = (2 : ℤ) ^ (3 * n + 2 * s_of l) := by
    intro l
    have hterm : ∀ μ : GaloisField 2 n,
        (walsh n a μ l) ^ 4 = (2 : ℤ) ^ (n + 2 * s_of l) * (walsh n a μ l) ^ 2 := by
      intro μ
      have hsq := walsh_sq_eq hn_pos a μ l
      rw [(hs_spec l).1] at hsq
      rw [show (walsh n a μ l) ^ 4 = (walsh n a μ l) ^ 2 * (walsh n a μ l) ^ 2 by ring, hsq]
      split_ifs <;> ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, walsh_parseval hn_pos a l, ← pow_add]
    congr 1
    omega
  have hlin_sum : ∑ l ∈ Finset.univ.erase (0 : GaloisField 2 n), (-2 : ℤ) ^ s_of l = 0 := by
    have htotal : ∑ l : GaloisField 2 n, walsh n a 0 l = (2 : ℤ) ^ n := by
      dsimp only [walsh]
      rw [Finset.sum_comm]
      have hinner : ∀ x : GaloisField 2 n,
          (∑ l : GaloisField 2 n,
            (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n)
              (0 * x + l * OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x)).val) =
            if x = 0 then (2 : ℤ) ^ n else 0 := by
        intro x
        have hrew :
            (∑ l : GaloisField 2 n,
              (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n)
                (0 * x + l * OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x)).val) =
            ∑ l : GaloisField 2 n,
              (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n)
                (OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x * l)).val := by
          refine Finset.sum_congr rfl fun l _ => by rw [zero_mul, zero_add, mul_comm]
        rw [hrew, sum_neg_one_trace_mul (OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x), hcardK]
        by_cases hx : x = 0
        · simp [hx, F_zero]
        · have hne : OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x ≠ 0 :=
            fun h0 => hx ((F_eq_zero_iff hn_pos hn_even a ha x).mp h0)
          simp [hx, hne]
      simp_rw [hinner]
      simp
    have hW00 : walsh n a 0 0 = (2 : ℤ) ^ n := by
      dsimp only [walsh]
      simp [hcardK]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : GaloisField 2 n)), hW00] at htotal
    have hsum0 : ∑ l ∈ Finset.univ.erase (0 : GaloisField 2 n), walsh n a 0 l = 0 := by linarith
    have hfactor :
        (∑ l ∈ Finset.univ.erase (0 : GaloisField 2 n), walsh n a 0 l) =
          (2 : ℤ) ^ m * ∑ l ∈ Finset.univ.erase (0 : GaloisField 2 n), (-2 : ℤ) ^ s_of l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [(hs_spec l).2, pow_add, show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, mul_pow]
      ring
    rw [hfactor] at hsum0
    exact (mul_eq_zero.mp hsum0).resolve_left (pow_ne_zero m (by norm_num))
  have hfour_sum :
      ∑ l ∈ Finset.univ.erase (0 : GaloisField 2 n), (4 : ℤ) ^ s_of l = 2 * ((2 : ℤ) ^ n - 1) := by
    have h4_eq :
        ∑ l : GaloisField 2 n, ∑ μ : GaloisField 2 n, (walsh n a μ l) ^ 4 =
          (2 : ℤ) ^ (2 * n) * (3 * (2 : ℤ) ^ (2 * n) - 2 * (2 : ℤ) ^ n) :=
      walsh_fourth_sum_eq hn_pos a ha
    have hl0 : ∑ μ : GaloisField 2 n, (walsh n a μ 0) ^ 4 = (2 : ℤ) ^ (4 * n) := by
      have hterm : ∀ μ : GaloisField 2 n, (walsh n a μ 0) ^ 4 = if μ = 0 then (2 : ℤ) ^ (4 * n) else 0 := by
        intro μ
        have hW : walsh n a μ 0 = if μ = 0 then (2 : ℤ) ^ n else 0 := by
          dsimp only [walsh]
          have hrew :
              (∑ x : GaloisField 2 n,
                (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n)
                  (μ * x + 0 * OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x)).val) =
              ∑ x : GaloisField 2 n,
                (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n) (μ * x)).val := by
            refine Finset.sum_congr rfl fun x _ => by simp
          rw [hrew, sum_neg_one_trace_mul μ, hcardK]
          simp
        rw [hW]
        split_ifs
        · rw [← pow_mul, mul_comm n 4]
        · norm_num
      simp_rw [hterm]
      simp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : GaloisField 2 n)), hl0] at h4_eq
    have hrem :
        (∑ l ∈ Finset.univ.erase (0 : GaloisField 2 n), ∑ μ : GaloisField 2 n, (walsh n a μ l) ^ 4) =
          (2 : ℤ) ^ (3 * n) * (2 * ((2 : ℤ) ^ n - 1)) := by
      have hpow3 : (2 : ℤ) ^ (2 * n) * (3 * (2 : ℤ) ^ (2 * n) - 2 * (2 : ℤ) ^ n) - (2 : ℤ) ^ (4 * n) =
          (2 : ℤ) ^ (3 * n) * (2 * ((2 : ℤ) ^ n - 1)) := by
        have h24 : (2 : ℤ) ^ (4 * n) = (2 : ℤ) ^ (2 * n) * (2 : ℤ) ^ (2 * n) := by
          rw [← pow_add]; congr 1; omega
        have h23 : (2 : ℤ) ^ (3 * n) = (2 : ℤ) ^ (2 * n) * (2 : ℤ) ^ n := by
          rw [← pow_add]; congr 1; omega
        rw [h24, h23]
        ring
      linarith
    have hlhs :
        (∑ l ∈ Finset.univ.erase (0 : GaloisField 2 n), ∑ μ : GaloisField 2 n, (walsh n a μ l) ^ 4) =
          (2 : ℤ) ^ (3 * n) * ∑ l ∈ Finset.univ.erase (0 : GaloisField 2 n), (4 : ℤ) ^ s_of l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hFourth_l l, pow_add]
      congr 1
      rw [pow_mul]
      norm_num
    rw [hlhs] at hrem
    exact mul_left_cancel₀ (pow_ne_zero (3 * n) (by norm_num)) hrem
  have hs_le_one : ∀ l : GaloisField 2 n, l ≠ 0 → s_of l ≤ 1 := by
    have hcomb :
        ∑ l ∈ Finset.univ.erase (0 : GaloisField 2 n),
          ((4 : ℤ) ^ s_of l + (-2 : ℤ) ^ s_of l - 2) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hfour_sum, hlin_sum, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardK, nsmul_eq_mul]
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      rw [Nat.cast_sub h1]
      push_cast
      ring
    intro l hl
    by_contra hgt
    have hge2 : 2 ≤ s_of l := by omega
    have hl_mem : l ∈ Finset.univ.erase (0 : GaloisField 2 n) :=
      Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩
    have hsingle : (4 : ℤ) ^ s_of l + (-2 : ℤ) ^ s_of l - 2 ≤
        ∑ x ∈ Finset.univ.erase (0 : GaloisField 2 n),
          ((4 : ℤ) ^ s_of x + (-2 : ℤ) ^ s_of x - 2) :=
      Finset.single_le_sum (fun x _ => (int_term_nonneg_and_pos (s_of x)).1) hl_mem
    have hpos := (int_term_nonneg_and_pos (s_of l)).2 hge2
    linarith
  intro l hl ⟨μ, hW0⟩
  have hs_pos : 0 < s_of l := by
    by_contra hs0
    have hs_eq0 : s_of l = 0 := by omega
    have hfin0 : Module.finrank (ZMod 2) (radical n a l) = 0 := by
      rw [(hs_spec l).1, hs_eq0, mul_zero]
    have hR0 : ∀ h ∈ radical n a l, h = 0 := by
      intro h hh
      have hbot : radical n a l = ⊥ := Submodule.finrank_eq_zero.mp hfin0
      rw [hbot] at hh
      exact hh
    have hsq := walsh_sq_eq hn_pos a μ l
    have hcond : ∀ h ∈ radical n a l,
        Algebra.trace (ZMod 2) (GaloisField 2 n)
          (μ * h + l * OMA.S_aist_apn_x3_trace_ccz_permutation.F n a h) = 0 := by
      intro h hh
      rw [hR0 h hh, mul_zero, F_zero, mul_zero, add_zero, map_zero]
    rw [if_pos hcond, hW0] at hsq
    have hne : (2 : ℤ) ^ (n + Module.finrank (ZMod 2) (radical n a l)) ≠ 0 :=
      pow_ne_zero _ (by norm_num)
    exact hne (by simpa using hsq.symm)
  have hs_eq1 : s_of l = 1 := le_antisymm (hs_le_one l hl) hs_pos
  have hW := (hs_spec l).2
  rw [hs_eq1] at hW
  simpa using hW

private lemma nonbent_subspace_finrank_le {n m : ℕ} (hn_pos : 0 < n) (hm_eq : n = 2 * m)
    (hm_even : Even m) (a : GaloisField 2 n) (ha : a ≠ 0)
    (P : Submodule (ZMod 2) (GaloisField 2 n))
    (hP : ∀ l ∈ P, l ≠ 0 → ∃ μ : GaloisField 2 n, walsh n a μ l = 0) :
    Module.finrank (ZMod 2) P ≤ m - 1 := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  let : Fintype P := Fintype.ofFinite P
  have hcardK : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn_pos.ne']
  set d : ℕ := Module.finrank (ZMod 2) P
  have hcardP : Fintype.card P = 2 ^ d := card_submodule_eq_two_pow P
  have hLHS : ∑ l : P, walsh n a 0 (l : GaloisField 2 n) =
      (2 : ℤ) ^ (2 * m) - ((2 : ℤ) ^ d - 1) * (2 : ℤ) ^ (m + 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : P))]
    have h0 : walsh n a 0 ((0 : P) : GaloisField 2 n) = (2 : ℤ) ^ (2 * m) := by
      dsimp only [walsh]
      simp [hcardK, hm_eq]
    have hrest :
        (∑ l ∈ Finset.univ.erase (0 : P), walsh n a 0 (l : GaloisField 2 n)) =
          ∑ _l ∈ Finset.univ.erase (0 : P), -((2 : ℤ) ^ (m + 1)) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl0 : (l : GaloisField 2 n) ≠ 0 := fun h =>
        (Finset.mem_erase.mp hl).1 (Subtype.ext h)
      exact nonbent_walsh_zero hn_pos hm_eq hm_even a ha l hl0 (hP l l.2 hl0)
    rw [h0, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hcardP, nsmul_eq_mul]
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hRHS_ge : (2 : ℤ) ^ d ≤ ∑ l : P, walsh n a 0 (l : GaloisField 2 n) := by
    have hswap :
        (∑ l : P, walsh n a 0 (l : GaloisField 2 n)) =
          ∑ x : GaloisField 2 n, ∑ l : P,
            (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n)
              ((l : GaloisField 2 n) * OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x)).val := by
      dsimp only [walsh]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => by simp
    rw [hswap]
    have hterm_nn : ∀ x : GaloisField 2 n,
        (0 : ℤ) ≤ ∑ l : P,
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n)
            ((l : GaloisField 2 n) * OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x)).val := by
      intro x
      let Lx : P →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun l =>
            Algebra.trace (ZMod 2) (GaloisField 2 n)
              ((l : GaloisField 2 n) * OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x)
          map_add' := fun l₁ l₂ => by simp [add_mul, map_add]
          map_smul' := fun r l => by
            change Algebra.trace (ZMod 2) (GaloisField 2 n)
                ((r • (l : GaloisField 2 n)) * OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x) =
              r • Algebra.trace (ZMod 2) (GaloisField 2 n)
                ((l : GaloisField 2 n) * OMA.S_aist_apn_x3_trace_ccz_permutation.F n a x)
            rw [smul_mul_assoc, map_smul] }
      have hs := sum_linear_char Lx
      change (0 : ℤ) ≤ ∑ l : P, (-1 : ℤ) ^ (Lx l).val
      rw [hs]
      split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
    have hzero_term :
        (∑ l : P,
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 n)
            ((l : GaloisField 2 n) * OMA.S_aist_apn_x3_trace_ccz_permutation.F n a 0)).val) =
          (2 : ℤ) ^ d := by
      simp [F_zero, hcardP]
    rw [← hzero_term]
    exact Finset.single_le_sum (fun x _ => hterm_nn x) (Finset.mem_univ (0 : GaloisField 2 n))
  rw [hLHS] at hRHS_ge
  have hlt : ((2 : ℤ) ^ d - 1) * (2 : ℤ) ^ (m + 1) < (2 : ℤ) ^ (2 * m) := by
    have h2d_pos : (0 : ℤ) < (2 : ℤ) ^ d := pow_pos (by norm_num) d
    linarith
  have h2m_split : (2 : ℤ) ^ (2 * m) = (2 : ℤ) ^ (m - 1) * (2 : ℤ) ^ (m + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h2m_split] at hlt
  have hpos_mp1 : (0 : ℤ) < (2 : ℤ) ^ (m + 1) := pow_pos (by norm_num) (m + 1)
  have hpow_lt : (2 : ℤ) ^ d - 1 < (2 : ℤ) ^ (m - 1) :=
    lt_of_mul_lt_mul_right hlt hpos_mp1.le
  have hpow_le : (2 : ℤ) ^ d ≤ (2 : ℤ) ^ (m - 1) := by omega
  have hnat_le : 2 ^ d ≤ 2 ^ (m - 1) := by exact_mod_cast hpow_le
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hnat_le

private lemma h1_proof : OMA.R_aist_apn_x3_trace_ccz_permutation_R1.H1 := by
  intro k a ha
  have hn_pos : 0 < 4 * (k + 1) := by omega
  have hm_eq : 4 * (k + 1) = 2 * (2 * (k + 1)) := by omega
  have hm_even : Even (2 * (k + 1)) := ⟨k + 1, by omega⟩
  rintro ⟨U, V, hcompl, _hdimU, _hdimV, hzero⟩
  have hzero_sum : ∀ p : GaloisField 2 (4 * (k + 1)) × GaloisField 2 (4 * (k + 1)),
      (p ∈ U ∨ p ∈ V) → p ≠ 0 → walsh (4 * (k + 1)) a p.1 p.2 = 0 := by
    intro p hp hp0
    rw [walsh_eq_finsum]
    exact hzero p hp hp0
  let sndMap : GaloisField 2 (4 * (k + 1)) × GaloisField 2 (4 * (k + 1)) →ₗ[ZMod 2]
      GaloisField 2 (4 * (k + 1)) :=
    LinearMap.snd (ZMod 2) (GaloisField 2 (4 * (k + 1))) (GaloisField 2 (4 * (k + 1)))
  let PU : Submodule (ZMod 2) (GaloisField 2 (4 * (k + 1))) := U.map sndMap
  let PV : Submodule (ZMod 2) (GaloisField 2 (4 * (k + 1))) := V.map sndMap
  have hPU_le : Module.finrank (ZMod 2) PU ≤ 2 * (k + 1) - 1 := by
    refine nonbent_subspace_finrank_le hn_pos hm_eq hm_even a ha PU fun l hl hl0 => ?_
    rcases Submodule.mem_map.mp hl with ⟨⟨μ, l'⟩, hmem, rfl⟩
    refine ⟨μ, hzero_sum (μ, l') (Or.inl hmem) ?_⟩
    intro h0
    exact hl0 (congrArg Prod.snd h0)
  have hPV_le : Module.finrank (ZMod 2) PV ≤ 2 * (k + 1) - 1 := by
    refine nonbent_subspace_finrank_le hn_pos hm_eq hm_even a ha PV fun l hl hl0 => ?_
    rcases Submodule.mem_map.mp hl with ⟨⟨μ, l'⟩, hmem, rfl⟩
    refine ⟨μ, hzero_sum (μ, l') (Or.inr hmem) ?_⟩
    intro h0
    exact hl0 (congrArg Prod.snd h0)
  have hsup_top : PU ⊔ PV = ⊤ := by
    rw [eq_top_iff]
    intro l _
    have hmem : ((0 : GaloisField 2 (4 * (k + 1))), l) ∈ U ⊔ V := by
      rw [hcompl.sup_eq_top]
      trivial
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, v, hv, huv⟩
    have hl_eq : sndMap u + sndMap v = l := by
      rw [← map_add, huv]
      rfl
    rw [← hl_eq]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hu) (Submodule.mem_map_of_mem hv)
  have hdim_sup : Module.finrank (ZMod 2)
      (PU ⊔ PV : Submodule (ZMod 2) (GaloisField 2 (4 * (k + 1)))) = 4 * (k + 1) := by
    rw [hsup_top, finrank_top, finrank_galois_field hn_pos]
  have hdim_add := Submodule.finrank_sup_add_finrank_inf_eq PU PV
  omega

end MainProof

end OMA.APNH1

theorem OMA.solution : OMA.R_aist_apn_x3_trace_ccz_permutation_R1.H1 :=
  OMA.APNH1.h1_proof
