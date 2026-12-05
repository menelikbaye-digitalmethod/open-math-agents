import OMAStatements.S_oeis_a092119
import Mathlib

/-!
Proof of the A092119 claims (A173238 matrix limit, and P(x) = A(x)/A(x^2)).

* Truncation: (1 - x^k)^(-1) = 1 + x^k (1 - x^k)^(-1), so factors with k > n do not change the
  coefficient of x^n (`coeff_mul_prod`, `coeff_mul_prod_sub`); hence A092119(n) and the
  partition numbers are coefficients of any long enough finite product (`a_eq`, `p_eq`; the
  latter from the Mathlib product formula for partitions with restricted parts, all parts allowed).
* `key`: since ruler(k) = v_2(k) + 1, Product (1-x^k)^(-ruler k) = P(x) * Product (1-x^k)^(-v_2(k)),
  and the second factor is Product_k (1 - x^(2k))^(-ruler k), the expansion x -> x^2 of A.
  So A(x) = P(x) A(x^2), i.e. A092119(n) = Sum_{l <= n/2} p(n-2l) A092119(l) (`key2`).
* `pow_entry`: by induction on m, the entries of the m-th power of the truncated matrix in rows
  i < 2^m are A092119(i) in column 0 and 0 elsewhere (M(i,l) = 0 unless 2l <= i).
-/

namespace OMA.P_a092119
open OMA.S_oeis_a092119 PowerSeries Finset
open scoped PowerSeries.WithPiTopology

noncomputable def F (k : ℕ) : PowerSeries ℚ := (1 - X ^ k)⁻¹

lemma cc_one_sub {k : ℕ} (hk : 1 ≤ k) : constantCoeff (1 - X ^ k : PowerSeries ℚ) ≠ 0 := by
  simp [map_sub, map_pow, constantCoeff_X, zero_pow (by omega : k ≠ 0)]

lemma F_mul {k : ℕ} (hk : 1 ≤ k) : F k * (1 - X ^ k) = 1 :=
  PowerSeries.inv_mul_cancel _ (cc_one_sub hk)

lemma F_eq {k : ℕ} (hk : 1 ≤ k) : F k = 1 + X ^ k * F k := by
  have h := F_mul hk
  linear_combination h

lemma coeff_mul_F_pow {n k : ℕ} (hk : n < k) (e : ℕ) (G : PowerSeries ℚ) :
    coeff n (G * F k ^ e) = coeff n G := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h := F_eq (by omega : 1 ≤ k)
    have : G * F k ^ (e + 1) = G * F k ^ e + X ^ k * (G * F k ^ (e + 1)) := by
      rw [pow_succ]; linear_combination (G * F k ^ e) * h
    rw [this, map_add, ih, coeff_X_pow_mul', if_neg (by omega), add_zero]

lemma coeff_mul_prod {n : ℕ} (u e : ℕ → ℕ) (S : Finset ℕ) (hS : ∀ i ∈ S, n < u i)
    (G : PowerSeries ℚ) : coeff n (G * ∏ i ∈ S, F (u i) ^ e i) = coeff n G := by
  induction S using Finset.induction_on generalizing G with
  | empty => simp
  | insert x S hx ih =>
    rw [prod_insert hx, ← mul_assoc, ih (fun i hi => hS i (mem_insert_of_mem hi)),
      coeff_mul_F_pow (hS x (mem_insert_self x S))]

lemma coeff_mul_prod_sub {n : ℕ} (u e : ℕ → ℕ) {S S' : Finset ℕ} (hsub : S ⊆ S')
    (hS : ∀ i ∈ S', i ∉ S → n < u i) (G : PowerSeries ℚ) :
    coeff n (G * ∏ i ∈ S', F (u i) ^ e i) = coeff n (G * ∏ i ∈ S, F (u i) ^ e i) := by
  rw [← prod_sdiff hsub, mul_comm (∏ i ∈ S' \ S, _), ← mul_assoc,
    coeff_mul_prod u e (S' \ S) (fun i hi => by
      rw [mem_sdiff] at hi; exact hS i hi.1 hi.2)]

lemma a_eq {n N : ℕ} (h : n ≤ N) : a n = coeff n (∏ k ∈ Icc 1 N, F k ^ ruler k) := by
  have := coeff_mul_prod_sub (n := n) id ruler (S := Icc 1 n) (S' := Icc 1 N)
    (Icc_subset_Icc_right h) (fun i hi hi' => by
      simp only [mem_Icc] at hi hi'; simp only [id]; omega) 1
  simp only [one_mul, id] at this
  rw [this]; rfl

lemma tsum_geom (i : ℕ) : ∑' j : ℕ, (X : PowerSeries ℚ) ^ ((i + 1) * j) = F (i + 1) := by
  simp_rw [pow_mul]
  exact (eq_inv_iff_mul_eq_one (cc_one_sub (by omega))).mpr
    (WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp))

lemma p_eq {n N : ℕ} (h : n ≤ N) : (p n : ℚ) = coeff n (∏ k ∈ Icc 1 N, F k) := by
  have hp := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℚ (fun _ => True)
  simp only [if_true, tsum_geom] at hp
  have hc : ∀ m, ((Nat.Partition.restricted m fun _ => True).card : ℚ) = p m := by
    intro m; simp [Nat.Partition.restricted, p]
  simp only [hc] at hp
  have ht := (WithPiTopology.tendsto_iff_coeff_tendsto ℚ _ _ _).mp hp.tendsto_prod_nat n
  simp only [coeff_mk] at ht
  have hev : ∀ᶠ s in Filter.atTop, coeff n (∏ i ∈ range s, F (i + 1)) =
      coeff n (∏ i ∈ range n, F (i + 1)) := by
    filter_upwards [Filter.eventually_ge_atTop n] with s hs
    have := coeff_mul_prod_sub (n := n) (· + 1) (fun _ => 1) (range_subset_range.mpr hs)
      (fun i _ hi' => by simp only [mem_range] at hi'; omega) 1
    simpa using this
  have h1 := tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hev))
  rw [h1]
  have h2 := coeff_mul_prod_sub (n := n) id (fun _ => 1) (S := Icc 1 n) (S' := Icc 1 N)
    (Icc_subset_Icc_right h) (fun i hi hi' => by
      simp only [mem_Icc] at hi hi'; simp only [id]; omega) 1
  simp only [one_mul, id, pow_one] at h2
  rw [h2]; congr 1
  apply prod_nbij' (· + 1) (· - 1) <;> intro i hi <;> simp only [mem_range, mem_Icc] at hi ⊢ <;>
    omega

lemma ruler_eq {k : ℕ} (hk : 1 ≤ k) : ruler k = padicValNat 2 k + 1 := by
  unfold ruler
  rw [padicValNat.mul two_ne_zero (by omega)]
  simp [add_comm]

lemma a_zero : a 0 = 1 := by
  simp [a, eulerTransform]

lemma expand_F {k : ℕ} (hk : 1 ≤ k) : expand 2 two_ne_zero (F k) = F (2 * k) := by
  rw [show F (2 * k) = (1 - X ^ (2 * k))⁻¹ from rfl]
  refine (eq_inv_iff_mul_eq_one (cc_one_sub (by omega))).mpr ?_
  have : (1 - X ^ (2 * k) : PowerSeries ℚ) = expand 2 two_ne_zero (1 - X ^ k) := by
    simp [map_sub, map_pow, expand_X, ← pow_mul]
  rw [this, ← map_mul, F_mul hk, map_one]

lemma key (n : ℕ) :
    a n = coeff n (PowerSeries.mk (fun m => (p m : ℚ)) * expand 2 two_ne_zero (PowerSeries.mk a)) := by
  have h1 : ∏ k ∈ Icc 1 n, F k ^ ruler k =
      (∏ k ∈ Icc 1 n, F k) * ∏ k ∈ Icc 1 n, F k ^ padicValNat 2 k := by
    rw [← prod_mul_distrib]; refine prod_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk; rw [ruler_eq hk.1, pow_succ, mul_comm]
  have h2 : ∏ k ∈ Icc 1 n, F k ^ padicValNat 2 k = ∏ k ∈ Icc 1 (n / 2), F (2 * k) ^ ruler k := by
    have e : ∏ k ∈ Icc 1 (n / 2), F (2 * k) ^ ruler k =
        ∏ j ∈ (Icc 1 (n / 2)).image (2 * ·), F j ^ padicValNat 2 j := by
      rw [prod_image (fun x _ y _ hxy => by simpa using hxy)]; rfl
    rw [e]; symm; apply prod_subset
    · intro j hj; simp only [mem_image, mem_Icc] at hj ⊢; obtain ⟨x, hx, rfl⟩ := hj; omega
    · intro j hj hj'
      have hodd : ¬ 2 ∣ j := by
        rintro ⟨c, rfl⟩; apply hj'; simp only [mem_image, mem_Icc] at hj ⊢
        exact ⟨c, by omega, rfl⟩
      rw [padicValNat.eq_zero_of_not_dvd hodd, pow_zero]
  have h3 : coeff n ((∏ k ∈ Icc 1 n, F k) * ∏ k ∈ Icc 1 (n / 2), F (2 * k) ^ ruler k) =
      coeff n ((∏ k ∈ Icc 1 n, F k) * ∏ k ∈ Icc 1 n, F (2 * k) ^ ruler k) :=
    (coeff_mul_prod_sub (2 * ·) ruler (Icc_subset_Icc_right (Nat.div_le_self n 2))
      (fun i hi hi' => by simp only [mem_Icc] at hi hi'; omega) _).symm
  have h4 : ∏ k ∈ Icc 1 n, F (2 * k) ^ ruler k =
      expand 2 two_ne_zero (∏ k ∈ Icc 1 n, F k ^ ruler k) := by
    rw [map_prod]; refine prod_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk; rw [map_pow, expand_F hk.1]
  have h5 : coeff n ((∏ k ∈ Icc 1 n, F k) * expand 2 two_ne_zero (∏ k ∈ Icc 1 n, F k ^ ruler k)) =
      coeff n (PowerSeries.mk (fun m => (p m : ℚ)) * expand 2 two_ne_zero (PowerSeries.mk a)) := by
    rw [coeff_mul, coeff_mul]; refine sum_congr rfl fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_mk, ← p_eq (n := x.1) (N := n) (by omega), coeff_expand, coeff_expand]
    split_ifs
    · rw [coeff_mk, a_eq (n := x.2 / 2) (N := n) (by omega)]
    · rfl
  rw [a_eq (le_refl n), h1, h2, h3, h4, h5]

lemma key2 (n : ℕ) : a n = ∑ l ∈ range (n / 2 + 1), (p (n - 2 * l) : ℚ) * a l := by
  rw [key n, coeff_mul]
  simp_rw [coeff_mk, coeff_expand, coeff_mk, mul_ite, mul_zero]
  rw [← sum_filter]; symm
  apply sum_nbij' (fun l => (n - 2 * l, 2 * l)) (fun x => x.2 / 2)
  · intro l hl; simp only [mem_range, mem_filter, HasAntidiagonal.mem_antidiagonal] at hl ⊢
    exact ⟨by omega, ⟨l, rfl⟩⟩
  · intro x hx; simp only [mem_range, mem_filter, HasAntidiagonal.mem_antidiagonal] at hx ⊢
    omega
  · intro l hl; simp only; omega
  · intro x hx; simp only [mem_range, mem_filter, HasAntidiagonal.mem_antidiagonal] at hx ⊢
    obtain ⟨h1, c, hc⟩ := hx
    ext <;> simp only <;> omega
  · intro l hl; simp

lemma pow_entry (d : ℕ) (j : Fin d) : ∀ m : ℕ, ∀ i : Fin d, (i : ℕ) < 2 ^ m →
    (T d ^ m) i j = if (j : ℕ) = 0 then a i else 0 := by
  intro m
  induction m with
  | zero =>
    intro i hi
    have hi0 : (i : ℕ) = 0 := by simpa using hi
    rw [pow_zero, Matrix.one_apply]
    by_cases hj : (j : ℕ) = 0
    · have : i = j := Fin.ext (by omega)
      rw [if_pos this, if_pos hj, hi0, a_zero]
    · have : i ≠ j := fun h => hj (by rw [← h]; exact hi0)
      rw [if_neg this, if_neg hj]
  | succ m ih =>
    intro i hi
    rw [pow_succ', Matrix.mul_apply]
    have hterm : ∀ l : Fin d, T d i l * (T d ^ m) l j =
        (M i l : ℚ) * (if (j : ℕ) = 0 then a l else 0) := by
      intro l
      by_cases hl : 2 * (l : ℕ) ≤ i
      · rw [ih l (by rw [pow_succ] at hi; omega)]; rfl
      · simp [T, M, hl]
    simp_rw [hterm]
    by_cases hj : (j : ℕ) = 0
    · simp only [hj, if_true]
      rw [key2 i, Fin.sum_univ_eq_sum_range (fun l => (M i l : ℚ) * a l)]
      have hle : (i : ℕ) / 2 + 1 ≤ d := by have := i.isLt; omega
      rw [← sum_subset (range_subset_range.mpr hle) (fun l _ hl' => by
        simp only [mem_range] at hl'; simp [M, show ¬ 2 * l ≤ (i : ℕ) by omega])]
      refine sum_congr rfl fun l hl => ?_
      simp only [mem_range] at hl
      simp [M, show 2 * l ≤ (i : ℕ) by omega]
    · simp [hj]

end OMA.P_a092119

theorem OMA.solution : type_of% @OMA.S_oeis_a092119.main := by
  open OMA.S_oeis_a092119 OMA.P_a092119 PowerSeries in
  refine ⟨fun d i j => ⟨i + 1, fun m hm => pow_entry d j m i ?_⟩, ?_⟩
  · calc (i : ℕ) < 2 ^ (i : ℕ) := Nat.lt_two_pow_self
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  · have hE : (PowerSeries.mk fun n => if 2 ∣ n then a (n / 2) else 0) =
        expand 2 two_ne_zero (PowerSeries.mk a) := by
      ext n; rw [coeff_mk, coeff_expand, coeff_mk]
    rw [hE, eq_mul_inv_iff_mul_eq (by rw [constantCoeff_expand]; simp [a_zero])]
    ext n
    rw [show coeff n (PowerSeries.mk a) = a n from coeff_mk _ _, key n]
