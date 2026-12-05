import OMAStatements.S_oeis_a337212
import Mathlib

/-!
# OEIS A337212: the r-bonacci sequence mod 3 has least period 3^(2k) - 1 for r = 3^k - 1 and 3^k(3^k+1) + 1 for r = 3^k

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Let C be the shift-and-sum operator on blocks and v the initial block; v, Cv, ..., C^(r-1)v is a
basis and f_r(C) = 0 for f_r = X^r - (1 + X + ... + X^(r-1)), so T is a period iff f_r divides X^T -
1 over F_3. In characteristic 3, (X-1) f_r = X^(r+1) + X^r + 1. Put q = 3^k. For r = q the
polynomial P = X^(q+1) + X^q + 1 has q+1 distinct roots z in an algebraic closure, with z^q =
-1/(z+1), hence z^(q^2) = -(z+1)/z and z^(q^2+q+1) = 1: M = q^2+q+1 is a period. The ratios x/y of
distinct roots are pairwise different (the ratio determines y), giving with 1 exactly M elements
killed by X^M - 1, so they are all its roots; if T is a period, they all satisfy z^T = 1, and
writing T = hM + s forces s = 0. For r = q-1 the polynomial Q = X^q + X^(q-1) + 1 has q distinct
roots with z^q = -z/(z+1), z^(q^2) = z, so M = q^2 - 1 is a period; the q^2-q+1 ratios of roots
satisfy z^g = 1 for g = gcd(M,T), so g >= q^2-q+1 > M/2 and g = M.
-/

open OMA.S_oeis_a337212

namespace OMA.A337212Proof

open Polynomial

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

noncomputable def blockPoly {r : ℕ} (v : Fin r → ZMod 3) : (ZMod 3)[X] :=
  ofFn r (fun i => v i.rev)

noncomputable def blockForm {r : ℕ} (v : Fin r → ZMod 3) : (ZMod 3)[X] :=
  (X + 1) * blockPoly v + C (∑ i, v i)

noncomputable def characteristic (r : ℕ) : (ZMod 3)[X] := X ^ (r + 1) + X ^ r + 1

lemma blockPoly_coeff {r : ℕ} (v : Fin r → ZMod 3) (i : Fin r) :
    (blockPoly v).coeff i = v i.rev := by
  simp [blockPoly]

lemma blockPoly_step (n : ℕ) (v : Fin (n + 1) → ZMod 3) :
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

lemma sum_step (n : ℕ) (v : Fin (n + 1) → ZMod 3) :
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

lemma blockForm_step (n : ℕ) (v : Fin (n + 1) → ZMod 3) :
    blockForm (step v) = X * blockForm v - C (v 0) * characteristic (n + 1) := by
  rw [blockForm, blockPoly_step, sum_step]
  simp only [map_sub, map_mul, map_ofNat]
  unfold blockForm characteristic
  rw [pow_succ]
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C (R := ZMod 3)) (show (3 : ZMod 3) = 0 by decide)
  linear_combination C (∑ i, v i) * h3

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
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C (R := ZMod 3)) (show (3 : ZMod 3) = 0 by decide)
  simp only [map_one, mul_one]
  linear_combination h3

lemma blockForm_injective {r : ℕ} :
    Function.Injective (@blockForm r) := by
  intro v w h
  have hs : (∑ i, v i) = ∑ i, w i := by
    have he := congrArg (eval (-1)) h
    simpa only [blockForm, eval_add, eval_mul, eval_X, eval_one, eval_C,
      neg_add_cancel, zero_mul, zero_add] using he
  have hp : blockPoly v = blockPoly w := by
    apply mul_left_cancel₀ (show (X + 1 : (ZMod 3)[X]) ≠ 0 by
      exact X_add_C_ne_zero 1)
    unfold blockForm at h
    rw [hs] at h
    exact add_right_cancel h
  have hv := injective_ofFn r hp
  funext i
  have he := congrFun hv i.rev
  simpa using he

lemma blockForm_degree (n : ℕ) (v : Fin (n + 1) → ZMod 3) :
    (blockForm v).natDegree ≤ n + 1 := by
  have hb : (blockPoly v).natDegree ≤ n := by
    have := ofFn_natDegree_lt (by omega : 1 ≤ n + 1) (fun i => v i.rev)
    exact Nat.le_of_lt_succ this
  have hx : (X + 1 : (ZMod 3)[X]).natDegree ≤ 1 := by compute_degree
  unfold blockForm
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_mul_le).trans (by omega)) (by rw [natDegree_C]; omega))

lemma eval_block_state {K : Type*} [Field K] (e : ZMod 3 →+* K)
    (n t : ℕ) (z : K) (hz : (characteristic (n + 1)).eval₂ e z = 0) :
    (blockForm (state (n + 1) t)).eval₂ e z = z ^ t * (z - 1) := by
  induction t with
  | zero => simp [blockForm_initial]
  | succ t ih =>
    rw [state, blockForm_step]
    simp only [eval₂_sub, eval₂_mul, eval₂_X, eval₂_C, hz, mul_zero, sub_zero, ih]
    rw [pow_succ]
    ring

lemma period_roots {K : Type*} [Field K] (e : ZMod 3 →+* K)
    (n T : ℕ) (hT : IsPeriod (n + 1) T) (z : K)
    (hz : (characteristic (n + 1)).eval₂ e z = 0) : z ^ T = 1 := by
  have hs := (period_iff _ _).mp hT |>.2
  have he := eval_block_state e n T z hz
  rw [hs, blockForm_initial] at he
  simp only [eval₂_sub, eval₂_X, eval₂_one] at he
  by_cases h : z = 1
  · simp [h]
  · exact (mul_right_cancel₀ (sub_ne_zero.mpr h)) (by simpa using he.symm)

lemma roots_period {K : Type*} [Field K] (e : ZMod 3 →+* K)
    (n T : ℕ) (hT : 0 < T) (s : Finset K) (hc : s.card = n + 2)
    (hs : ∀ z ∈ s, (characteristic (n + 1)).eval₂ e z = 0)
    (hp : ∀ z ∈ s, z ^ T = 1) : IsPeriod (n + 1) T := by
  apply (period_iff _ _).mpr
  refine ⟨hT, blockForm_injective ?_⟩
  apply (map_injective e e.injective)
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ s
  · intro z hz
    simp only [eval_map]
    rw [eval_block_state e n T z (hs z hz), hp z hz, one_mul]
    simp [blockForm_initial]
  · rw [hc, natDegree_map, natDegree_map]
    exact max_lt (by have := blockForm_degree n (state (n + 1) T); omega)
      (by have := blockForm_degree n (state (n + 1) 0); omega)

lemma characteristic_degree (r : ℕ) : (characteristic r).natDegree = r + 1 := by
  have h : ((X : (ZMod 3)[X]) ^ (r + 1) + X ^ r).natDegree = r + 1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  unfold characteristic
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact h
  · rw [h]
    simp

lemma characteristic_ne_zero (r : ℕ) : characteristic r ≠ 0 := by
  intro h
  have := characteristic_degree r
  simp [h] at this

lemma power_cast (k : ℕ) (hk : 0 < k) : ((3 ^ k : ℕ) : ZMod 3) = 0 := by
  simp [Nat.cast_pow, show (3 : ZMod 3) = 0 by decide, hk.ne']

lemma characteristic_sep_power (k : ℕ) (hk : 0 < k) :
    (characteristic (3 ^ k)).Separable := by
  have hd : derivative (characteristic (3 ^ k)) = X ^ (3 ^ k) := by
    simp [characteristic, derivative_X_pow, power_cast k hk]
  rw [separable_def, hd]
  refine ⟨1, -(X + 1), ?_⟩
  unfold characteristic
  rw [pow_succ]
  ring

lemma characteristic_sep_pred (k : ℕ) (hk : 0 < k) :
    (characteristic (3 ^ k - 1)).Separable := by
  have hq : 3 ≤ 3 ^ k := Nat.le_pow hk
  have hc : ((3 ^ k - 1 : ℕ) : ZMod 3) = -1 := by
    rw [Nat.cast_sub (by omega), power_cast k hk]
    simp
  have hd : derivative (characteristic (3 ^ k - 1)) = -X ^ (3 ^ k - 2) := by
    simp [characteristic, derivative_X_pow, Nat.sub_add_cancel (by omega : 1 ≤ 3 ^ k),
      power_cast k hk, hc, Nat.sub_sub]
  rw [separable_def, hd]
  refine ⟨1, X ^ 2 + X, ?_⟩
  unfold characteristic
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 3 ^ k)]
  have h1 : (3 ^ k - 2) + 1 = 3 ^ k - 1 := by omega
  have h2 : (3 ^ k - 2) + 2 = 3 ^ k := by omega
  have hp1 : (X : (ZMod 3)[X]) ^ (3 ^ k - 1) = X ^ (3 ^ k - 2) * X := by
    rw [← pow_succ, h1]
  have hp2 : (X : (ZMod 3)[X]) ^ (3 ^ k) = X ^ (3 ^ k - 2) * X ^ 2 := by
    rw [← pow_add, h2]
  rw [hp1, hp2]
  ring

lemma root_finset {K : Type*} [Field K] [IsAlgClosed K] (e : ZMod 3 →+* K)
    (r : ℕ) (hsep : (characteristic r).Separable) :
    ∃ s : Finset K, s.card = r + 1 ∧
      ∀ z, z ∈ s ↔ (characteristic r).eval₂ e z = 0 := by
  classical
  refine ⟨((characteristic r).map e).roots.toFinset, ?_, ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots (hsep.map)),
      IsAlgClosed.card_roots_eq_natDegree, natDegree_map, characteristic_degree]
  · intro z
    simp only [Multiset.mem_toFinset]
    exact mem_roots_map_of_injective e.injective (characteristic_ne_zero r)

lemma P_root_power {K : Type*} [Field K] [CharP K 3] (k : ℕ) (_hk : 0 < k)
    (z : K) (hz : z ^ (3 ^ k) * z + z ^ (3 ^ k) + 1 = 0) :
    z ^ (3 ^ k * (3 ^ k + 1) + 1) = 1 := by
  have hf := congrArg (fun x : K => x ^ (3 ^ k)) hz
  simp only [add_pow_char_pow, mul_pow, one_pow, zero_pow (by positivity : 3 ^ k ≠ 0),
    ← pow_mul] at hf
  have he : z ^ (3 ^ k * 3 ^ k) * z ^ (3 ^ k) * z = 1 := by
    linear_combination z ^ (3 ^ k * 3 ^ k) * hz - hf
  convert he using 1
  simp [Nat.mul_add, pow_add, pow_one, mul_assoc]

lemma Q_root_nonzero {K : Type*} [Field K] (q : ℕ) (hq : 2 ≤ q)
    (z : K) (hz : z ^ q + z ^ (q - 1) + 1 = 0) : z ≠ 0 := by
  intro h
  subst z
  simp [show q ≠ 0 by omega, show q - 1 ≠ 0 by omega] at hz

lemma Q_root_power {K : Type*} [Field K] [CharP K 3] (k : ℕ) (hk : 0 < k)
    (z : K) (hz : z ^ (3 ^ k) + z ^ (3 ^ k - 1) + 1 = 0) :
    z ^ (3 ^ k * 3 ^ k - 1) = 1 := by
  have hq : 3 ≤ 3 ^ k := Nat.le_pow hk
  have hn : z ≠ 0 := Q_root_nonzero _ (by omega) z hz
  have hb : z ^ (3 ^ k) * z + z ^ (3 ^ k) + z = 0 := by
    have ht : z ^ (3 ^ k - 1) * z = z ^ (3 ^ k) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    linear_combination z * hz - ht
  have hf := congrArg (fun x : K => x ^ (3 ^ k)) hb
  simp only [add_pow_char_pow, mul_pow, zero_pow (by omega : 3 ^ k ≠ 0),
    ← pow_mul] at hf
  have he : z ^ (3 ^ k) * (z ^ (3 ^ k * 3 ^ k) - z) = 0 := by
    linear_combination z ^ (3 ^ k * 3 ^ k) * hb - z * hf
  have heq : z ^ (3 ^ k * 3 ^ k) = z :=
    sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hn))
  apply mul_right_cancel₀ hn
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by nlinarith : 1 ≤ 3 ^ k * 3 ^ k)]
  exact heq

lemma ratios_injective_aux {K : Type*} [Field K] {x y u v L : K}
    (hy : y ≠ 0) (hv : v ≠ 0) (hxy : x ≠ y) (h : x / y = u / v)
    (h1 : L * (x + 1) = y + 1) (h2 : L * (u + 1) = v + 1) :
    x = u ∧ y = v := by
  have hc : x * v = u * y := (div_eq_div_iff hy hv).mp h
  have hl : x + v = y + u := by
    linear_combination (u + 1) * h1 - (x + 1) * h2 - hc
  have he : (x - y) * (v - y) = 0 := by
    linear_combination hc - y * hl
  have hvy : v = y := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hxy))
  subst v
  exact ⟨mul_right_cancel₀ hy hc, rfl⟩

lemma P_ratios_injective {K : Type*} [Field K] (q : ℕ) {x y u v : K}
    (hy : y ≠ 0) (hv : v ≠ 0) (hxy : x ≠ y) (h : x / y = u / v)
    (hx : x ^ q * (x + 1) + 1 = 0) (hyroot : y ^ q * (y + 1) + 1 = 0)
    (hu : u ^ q * (u + 1) + 1 = 0) (hvroot : v ^ q * (v + 1) + 1 = 0) :
    x = u ∧ y = v := by
  have h1 : (x / y) ^ q * (x + 1) = y + 1 := by
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hy)]
    linear_combination hx - hyroot
  have h2 : (x / y) ^ q * (u + 1) = v + 1 := by
    rw [h, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hv)]
    linear_combination hu - hvroot
  exact ratios_injective_aux hy hv hxy h h1 h2

lemma Q_ratios_injective {K : Type*} [Field K] (q : ℕ) {x y u v : K}
    (hx0 : x ≠ 0) (hy : y ≠ 0) (hv : v ≠ 0) (hxy : x ≠ y) (h : x / y = u / v)
    (hx : x ^ q * (x + 1) + x = 0) (hyroot : y ^ q * (y + 1) + y = 0)
    (hu : u ^ q * (u + 1) + u = 0) (hvroot : v ^ q * (v + 1) + v = 0) :
    x = u ∧ y = v := by
  have h1 : (x / y) ^ q * (x + 1) = (x / y) * (y + 1) := by
    rw [div_pow]
    field_simp
    linear_combination y * hx - x * hyroot
  have h2 : (x / y) ^ q * (u + 1) = (x / y) * (v + 1) := by
    rw [h, div_pow]
    field_simp
    linear_combination v * hu - u * hvroot
  have hn : x / y ≠ 0 := div_ne_zero hx0 hy
  apply ratios_injective_aux hy hv hxy h (L := (x / y) ^ q / (x / y))
  · rw [div_mul_eq_mul_div, div_eq_iff hn]
    simpa [mul_comm] using h1
  · rw [div_mul_eq_mul_div, div_eq_iff hn]
    simpa [mul_comm] using h2

lemma ratio_count_bound {K : Type*} [Field K] (s : Finset K)
    (hn : ∀ z ∈ s, z ≠ 0)
    (hi : ∀ x ∈ s, ∀ y ∈ s, ∀ u ∈ s, ∀ v ∈ s,
      x ≠ y → u ≠ v → x / y = u / v → x = u ∧ y = v)
    (T : ℕ) (hT : 0 < T) (hp : ∀ z ∈ s, z ^ T = 1) :
    s.card * s.card - s.card + 1 ≤ T := by
  classical
  let d := s.offDiag.image (fun p : K × K => p.1 / p.2)
  have hd : d.card = s.card * s.card - s.card := by
    rw [Finset.card_image_iff.mpr, Finset.offDiag_card]
    intro p hp q hq he
    obtain ⟨hpx, hpy, hpne⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨hqx, hqy, hqne⟩ := Finset.mem_offDiag.mp hq
    exact Prod.ext_iff.mpr (hi p.1 hpx p.2 hpy q.1 hqx q.2 hqy hpne hqne he)
  have h1 : 1 ∉ d := by
    intro h
    obtain ⟨⟨x, y⟩, hxy, he⟩ := Finset.mem_image.mp h
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    exact hne ((div_eq_one_iff_eq (hn y hy)).mp he)
  have hc : (insert 1 d).card = s.card * s.card - s.card + 1 := by
    rw [Finset.card_insert_of_notMem h1, hd]
  have hpow : ∀ z ∈ insert 1 d, z ^ T = 1 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h | h
    · simp [h]
    · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hx, hy, _⟩ := Finset.mem_offDiag.mp hxy
      simp [div_pow, hp x hx, hp y hy]
  have hbound : (insert 1 d).card ≤ ((X : K[X]) ^ T - 1).natDegree := by
    apply card_le_degree_of_subset_roots
    intro z hz
    apply (mem_roots (X_pow_sub_C_ne_zero hT (1 : K))).mpr
    simp [IsRoot, hpow z hz]
  rw [hc] at hbound
  simpa only [← C_1, natDegree_X_pow_sub_C] using hbound

lemma pow_gcd_one {K : Type*} [Monoid K] {z : K} {M T : ℕ}
    (hM : z ^ M = 1) (hT : z ^ T = 1) : z ^ Nat.gcd M T = 1 := by
  exact orderOf_dvd_iff_pow_eq_one.mp
    (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hM) (orderOf_dvd_of_pow_eq_one hT))

lemma large_divisor {M g : ℕ} (hM : 0 < M) (hd : g ∣ M) (hg : M < 2 * g) : g = M := by
  obtain ⟨d, rfl⟩ := hd
  have hg0 : 0 < g := by nlinarith
  have hd0 : 0 < d := by nlinarith
  have hd2 : d < 2 := by nlinarith
  have : d = 1 := by omega
  simp [this]

lemma period_iff_roots {K : Type*} [Field K] (e : ZMod 3 →+* K)
    {r T : ℕ} (hr : 0 < r) (s : Finset K) (hc : s.card = r + 1)
    (hs : ∀ z ∈ s, (characteristic r).eval₂ e z = 0) :
    IsPeriod r T ↔ 0 < T ∧ ∀ z ∈ s, z ^ T = 1 := by
  cases r with
  | zero => omega
  | succ n =>
    constructor
    · intro h
      exact ⟨h.1, fun z hz => period_roots e n T h z (hs z hz)⟩
    · rintro ⟨hT, hp⟩
      exact roots_period e n T hT s hc hs hp

abbrev Closure := AlgebraicClosure (ZMod 3)

lemma least_power (k : ℕ) (hk : 0 < k) :
    IsLeast {T : ℕ | IsPeriod (3 ^ k) T} (3 ^ k * (3 ^ k + 1) + 1) := by
  let e : ZMod 3 →+* Closure := algebraMap (ZMod 3) Closure
  obtain ⟨s, hc, hs⟩ := root_finset e (3 ^ k) (characteristic_sep_power k hk)
  have hq : 3 ≤ 3 ^ k := Nat.le_pow hk
  have hroot : ∀ z ∈ s, z ^ (3 ^ k) * (z + 1) + 1 = 0 := by
    intro z hz
    simpa [characteristic, pow_succ, mul_add] using (hs z).mp hz
  have hperiod : ∀ z ∈ s, z ^ (3 ^ k * (3 ^ k + 1) + 1) = 1 := by
    intro z hz
    apply P_root_power k hk z
    simpa [mul_add] using hroot z hz
  have hn : ∀ z ∈ s, z ≠ 0 := by
    intro z hz h
    have := hroot z hz
    simp [h] at this
  have hi : ∀ x ∈ s, ∀ y ∈ s, ∀ u ∈ s, ∀ v ∈ s,
      x ≠ y → u ≠ v → x / y = u / v → x = u ∧ y = v := by
    intro x hx y hy u hu v hv hxy _ h
    exact P_ratios_injective _ (hn y hy) (hn v hv) hxy h
      (hroot x hx) (hroot y hy) (hroot u hu) (hroot v hv)
  have hcrit := fun T => period_iff_roots e (T := T) (by omega : 0 < 3 ^ k)
    s hc (fun z hz => (hs z).mp hz)
  constructor
  · exact (hcrit _).mpr ⟨by positivity, hperiod⟩
  · intro T hT
    have ht := (hcrit T).mp hT
    have hb := ratio_count_bound s hn hi T ht.1 ht.2
    rw [hc] at hb
    nlinarith [Nat.sub_add_cancel (show 3 ^ k + 1 ≤ (3 ^ k + 1) * (3 ^ k + 1) by nlinarith)]

lemma least_pred (k : ℕ) (hk : 0 < k) :
    IsLeast {T : ℕ | IsPeriod (3 ^ k - 1) T} (3 ^ k * 3 ^ k - 1) := by
  let e : ZMod 3 →+* Closure := algebraMap (ZMod 3) Closure
  have hq : 3 ≤ 3 ^ k := Nat.le_pow hk
  obtain ⟨s, hc, hs⟩ := root_finset e (3 ^ k - 1) (characteristic_sep_pred k hk)
  have hc' : s.card = 3 ^ k := by omega
  have hroot : ∀ z ∈ s, z ^ (3 ^ k) + z ^ (3 ^ k - 1) + 1 = 0 := by
    intro z hz
    simpa [characteristic, Nat.sub_add_cancel (by omega : 1 ≤ 3 ^ k)] using (hs z).mp hz
  have hperiod : ∀ z ∈ s, z ^ (3 ^ k * 3 ^ k - 1) = 1 := by
    intro z hz
    exact Q_root_power k hk z (hroot z hz)
  have hn : ∀ z ∈ s, z ≠ 0 := by
    intro z hz
    exact Q_root_nonzero _ (by omega) z (hroot z hz)
  have hrel : ∀ z ∈ s, z ^ (3 ^ k) * (z + 1) + z = 0 := by
    intro z hz
    have ht : z ^ (3 ^ k - 1) * z = z ^ (3 ^ k) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    linear_combination z * hroot z hz - ht
  have hi : ∀ x ∈ s, ∀ y ∈ s, ∀ u ∈ s, ∀ v ∈ s,
      x ≠ y → u ≠ v → x / y = u / v → x = u ∧ y = v := by
    intro x hx y hy u hu v hv hxy _ h
    exact Q_ratios_injective _ (hn x hx) (hn y hy) (hn v hv) hxy h
      (hrel x hx) (hrel y hy) (hrel u hu) (hrel v hv)
  have hcrit := fun T => period_iff_roots e (T := T) (by omega : 0 < 3 ^ k - 1)
    s hc (fun z hz => (hs z).mp hz)
  have hM : 0 < 3 ^ k * 3 ^ k - 1 := by
    have : 1 < 3 ^ k * 3 ^ k := by nlinarith
    omega
  constructor
  · exact (hcrit _).mpr ⟨hM, hperiod⟩
  · intro T hT
    have ht := (hcrit T).mp hT
    let g := Nat.gcd (3 ^ k * 3 ^ k - 1) T
    have hg : 0 < g := Nat.gcd_pos_of_pos_left T hM
    have hb := ratio_count_bound s hn hi g hg
      (fun z hz => pow_gcd_one (hperiod z hz) (ht.2 z hz))
    rw [hc'] at hb
    have hl : 3 ^ k * 3 ^ k - 1 < 2 * g := by
      have h1 : 3 ^ k ≤ 3 ^ k * 3 ^ k := by nlinarith
      have h2 := Nat.sub_add_cancel h1
      have h3 := Nat.sub_add_cancel (show 1 ≤ 3 ^ k * 3 ^ k by nlinarith)
      nlinarith
    have he : g = 3 ^ k * 3 ^ k - 1 :=
      large_divisor hM (Nat.gcd_dvd_left _ _) hl
    have hle : g ≤ T := Nat.le_of_dvd ht.1 (Nat.gcd_dvd_right _ _)
    omega

end OMA.A337212Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a337212.main := by
  intro k hk
  refine ⟨?_, OMA.A337212Proof.least_power k hk⟩
  have h := OMA.A337212Proof.least_pred k hk
  simpa [pow_mul, pow_two, Nat.mul_comm] using h
