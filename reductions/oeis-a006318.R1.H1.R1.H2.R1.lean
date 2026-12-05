import OMAReductions.R_oeis_a006318_R1_H1_R1

/-!
The leading coefficients preclude complete splitting for small complementary
degrees. Removing the root at zero when it occurs leaves two smaller
divisibility problems involving only the nonzero field elements.
-/

open Finset Polynomial OMA.S_oeis_a006318

namespace OMA.R_oeis_a006318_R1_H1_R1_H2_R1

private theorem sch_coeff (p n j : ℕ) (hj : j ≤ n) :
    (schroderPoly p n).coeff j = (schroder (n - j) : ZMod p) := by
  unfold schroderPoly
  rw [finsetSum_coeff, sum_eq_single (n - j)]
  · have h : j = n - (n - j) := by omega
    rw [coeff_C_mul, coeff_X_pow, if_pos h, mul_one]
  · intro k hk hne
    have hkn := mem_range.mp hk
    have h : j ≠ n - k := by omega
    simp [coeff_X_pow, h]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

private theorem sch_degree (p n : ℕ) [Fact p.Prime] : (schroderPoly p n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold schroderPoly
    apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · rw [sch_coeff p n n le_rfl]
    simp [schroder]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem sch_table (k : ℕ) (hk : k ≤ 13) :
    schroder k =
      ([1, 2, 6, 22, 90, 394, 1806, 8558, 41586, 206098, 1037718, 5293446, 27297738,
        142078746] : List ℕ).getD k 0 := by
  simp only [schroder, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose_eq_fast_choose]
  interval_cases k <;> decide

private theorem reciprocal_coeff (p n : ℕ) [Fact p.Prime] (hn : 13 ≤ n) (hp : 14 < p)
    (q : (ZMod p)[X]) (hprod : X ^ p - X = schroderPoly p n * q) :
    ∀ k ≤ 13, q.reverse.coeff k =
      (([1, -2, -2, -6, -22, -90, -394, -1806, -8558, -41586, -206098, -1037718, -5293446,
        -27297738] : List ℤ).getD k 0 : ZMod p) := by
  let ts := fun k : ℕ => ([1, -2, -2, -6, -22, -90, -394, -1806, -8558, -41586, -206098,
    -1037718, -5293446, -27297738] : List ℤ).getD k 0
  change ∀ k ≤ 13, q.reverse.coeff k = (ts k : ZMod p)
  have hpP : p.Prime := Fact.out
  have htop : (X ^ p - X : (ZMod p)[X]).natDegree = p :=
    FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hpP.one_lt
  have hrev (i : ℕ) (hi : i ≤ n) :
      (schroderPoly p n).reverse.coeff i = (schroder i : ZMod p) := by
    rw [coeff_reverse, sch_degree, revAt_le hi, sch_coeff p n _ (Nat.sub_le _ _)]
    rw [show n - (n - i) = i by omega]
  have hrhs (k : ℕ) (hk : k ≤ 13) :
      (X ^ p - X : (ZMod p)[X]).reverse.coeff k = if k = 0 then 1 else 0 := by
    rw [coeff_reverse, htop, revAt_le (by omega), coeff_sub, coeff_X_pow, coeff_X]
    have hne : p - k ≠ 1 := by omega
    have heq : (p - k = p) ↔ k = 0 := by omega
    simp only [Ne.symm hne, if_false, sub_zero, heq]
  have hconvolution (k : ℕ) (hk : k ≤ 13) :
      (∑ i ∈ range (k + 1), q.reverse.coeff i * ((schroder (k - i) : ℕ) : ZMod p)) =
        if k = 0 then 1 else 0 := by
    have he : q.reverse * (schroderPoly p n).reverse = (X ^ p - X : (ZMod p)[X]).reverse := by
      rw [hprod, reverse_mul_of_domain, mul_comm]
    rw [← hrhs k hk, ← he, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro i hi
    rw [hrev (k - i) (by omega)]
  have htable (k : ℕ) (hk : k ≤ 13) :
      (∑ i ∈ range k, ts i *
        (([1, 2, 6, 22, 90, 394, 1806, 8558, 41586, 206098, 1037718, 5293446, 27297738,
          142078746] : List ℕ).getD (k - i) 0 : ℤ)) + ts k = if k = 0 then 1 else 0 := by
    interval_cases k <;> decide
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hc := hconvolution k hk
    rw [sum_range_succ, Nat.sub_self, show schroder 0 = 1 by simp [schroder], Nat.cast_one, mul_one] at hc
    have hsum : (∑ i ∈ range k, q.reverse.coeff i * ((schroder (k - i) : ℕ) : ZMod p)) =
        ∑ i ∈ range k, (ts i : ZMod p) *
          ((([1, 2, 6, 22, 90, 394, 1806, 8558, 41586, 206098, 1037718, 5293446, 27297738,
            142078746] : List ℕ).getD (k - i) 0 : ℕ) : ZMod p) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [ih i hi' (by omega), sch_table _ (by omega)]
    rw [hsum] at hc
    have ht := congrArg (fun z : ℤ => (z : ZMod p)) (htable k hk)
    push_cast at ht
    by_cases hzero : k = 0
    · simp only [hzero, if_true] at hc ht ⊢
      exact add_left_cancel (hc.trans ht.symm)
    · simp only [hzero, if_false] at hc ht
      exact add_left_cancel (hc.trans ht.symm)

private theorem split_gap {p n : ℕ} [Fact p.Prime] (hn : 13 < n) (hnp : n < p)
    (h : schroderPoly p n ∣ (X ^ p - X : (ZMod p)[X])) : n + 12 ≤ p := by
  obtain ⟨q, hq⟩ := h
  have hp : p.Prime := Fact.out
  have hf : (schroderPoly p n) ≠ 0 := ne_zero_of_natDegree_gt (by rw [sch_degree]; omega)
  have hq₀ : q ≠ 0 := by
    intro hzero
    exact FiniteField.X_pow_card_sub_X_ne_zero (ZMod p) hp.one_lt (by simp [hq, hzero])
  have htop : (X ^ p - X : (ZMod p)[X]).natDegree = p :=
    FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp.one_lt
  have hdeg : q.natDegree = p - n := by
    rw [hq, natDegree_mul hf hq₀, sch_degree] at htop
    omega
  by_contra! hbad
  have hle : q.reverse.natDegree ≤ p - n := q.reverse_natDegree_le.trans_eq hdeg
  have h12 := reciprocal_coeff p n (by omega) (by omega) q hq 12 (by decide)
  have h13 := reciprocal_coeff p n (by omega) (by omega) q hq 13 (by decide)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : q.reverse.natDegree < 12)] at h12
  rw [coeff_eq_zero_of_natDegree_lt (by omega : q.reverse.natDegree < 13)] at h13
  have hA : ((5293446 : ℕ) : ZMod p) = 0 := by
    norm_num [List.getD] at h12
    simpa only [Nat.cast_ofNat] using h12
  have hB : ((27297738 : ℕ) : ZMod p) = 0 := by
    norm_num [List.getD] at h13
    simpa only [Nat.cast_ofNat] using h13
  have hd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hA)
    ((ZMod.natCast_eq_zero_iff _ _).mp hB)
  have h6 : p ∣ 6 := hd
  exact (not_le_of_gt (by omega : 6 < p)) (Nat.le_of_dvd (by decide) h6)

private theorem times_X (p m : ℕ) :
    schroderPoly p (m + 1) =
      X * schroderPoly p m + C (schroder (m + 1) : ZMod p) := by
  unfold schroderPoly
  rw [show m + 1 + 1 = (m + 1) + 1 by rfl, Finset.sum_range_succ, mul_sum]
  simp only [Nat.sub_self, pow_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hi := mem_range.mp hk
  rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]
  ring

private theorem at_least_n_roots {p n : ℕ} [Fact p.Prime] (hn : 3 < n) (hsmall : n ≤ 13)
    (h : schroderPoly p n ∣ (X ^ p - X : (ZMod p)[X])) :
    n ≤ ((range p).filter (fun x =>
      (∑ k ∈ range (n + 1),
        ([1, 2, 6, 22, 90, 394, 1806, 8558, 41586, 206098, 1037718, 5293446, 27297738,
          142078746] : List ℕ).getD k 0 * x ^ (n - k)) % p = 0)).card := by
  classical
  have hp : p.Prime := Fact.out
  let F := schroderPoly p n
  have hF : F ≠ 0 := by
    apply ne_zero_of_natDegree_gt
    change 0 < (schroderPoly p n).natDegree
    rw [sch_degree]
    omega
  have hbase : (X ^ p - X : (ZMod p)[X]).Splits := by
    have hroots : (X ^ p - X : (ZMod p)[X]).roots = (univ : Finset (ZMod p)).val := by
      simpa only [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
    rw [splits_iff_card_roots, hroots, ← Finset.card_def, card_univ, ZMod.card]
    exact (FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp.one_lt).symm
  have hsplit : F.Splits :=
    hbase.of_dvd (FiniteField.X_pow_card_sub_X_ne_zero (ZMod p) hp.one_lt) h
  have hsep : (X ^ p - X : (ZMod p)[X]).Separable := galois_poly_separable p p dvd_rfl
  have hnodup : F.roots.Nodup := Polynomial.nodup_roots (hsep.of_dvd h)
  let emb : ZMod p ↪ ℕ := ⟨ZMod.val, ZMod.val_injective p⟩
  have hsub : F.roots.toFinset.map emb ⊆ (range p).filter (fun x =>
      (∑ k ∈ range (n + 1),
        ([1, 2, 6, 22, 90, 394, 1806, 8558, 41586, 206098, 1037718, 5293446, 27297738,
          142078746] : List ℕ).getD k 0 * x ^ (n - k)) % p = 0) := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_map.mp ht
    apply mem_filter.mpr
    refine ⟨mem_range.mpr x.val_lt, ?_⟩
    apply Nat.dvd_iff_mod_eq_zero.mp
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change (((∑ k ∈ range (n + 1),
        ([1, 2, 6, 22, 90, 394, 1806, 8558, 41586, 206098, 1037718, 5293446, 27297738,
          142078746] : List ℕ).getD k 0 * x.val ^ (n - k)) : ℕ) : ZMod p) = 0
    have hx' := (mem_roots hF).mp (Multiset.mem_toFinset.mp hx)
    change eval x (schroderPoly p n) = 0 at hx'
    rw [← hx', schroderPoly, eval_finsetSum]
    push_cast
    apply sum_congr rfl
    intro k hk
    have hkn := mem_range.mp hk
    rw [← sch_table k (by omega), ZMod.natCast_zmod_val]
    simp
  have hcard := card_le_card hsub
  rwa [card_map, Multiset.toFinset_card_of_nodup hnodup, hsplit.natDegree_eq_card_roots.symm,
    show F.natDegree = n from sch_degree p n] at hcard

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem small_checks :
    ∀ n : Fin 14, ∀ p : Fin 182, 3 < n.val → n.val.Prime → p.val.Prime → n.val < p.val →
      p.val < n.val * (n.val + 1) →
      ((range p.val).filter (fun x =>
        (∑ k ∈ range (n.val + 1),
          ([1, 2, 6, 22, 90, 394, 1806, 8558, 41586, 206098, 1037718, 5293446, 27297738,
            142078746] : List ℕ).getD k 0 * x ^ (n.val - k)) % p.val = 0)).card < n.val := by
  decide

/-- If zero is a root, remove it and test the smaller polynomial on the nonzero field. -/
def H1 : Prop :=
  ∀ n : ℕ, 13 < n → n.Prime → ∀ p : ℕ, p.Prime → n + 12 ≤ p → p < n * (n + 1) →
    (schroder n : ZMod p) = 0 → (schroder (n - 1) : ZMod p) ≠ 0 →
    ¬ schroderPoly p (n - 1) ∣ (X ^ (p - 1) - 1 : (ZMod p)[X])

/-- If zero is absent, only the nonzero field elements can provide the roots. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 < n → n.Prime → ∀ p : ℕ, p.Prime → n + 12 ≤ p → p < n * (n + 1) →
    (schroder n : ZMod p) ≠ 0 →
    ¬ schroderPoly p n ∣ (X ^ (p - 1) - 1 : (ZMod p)[X])

theorem main : H1 → H2 → OMA.R_oeis_a006318_R1_H1_R1.H2 := by
  intro hzero hnonzero n hn hnPrime p hp hnp hrange hdiv
  let : Fact p.Prime := ⟨hp⟩
  by_cases hnlarge : 13 < n
  · have hGap := split_gap hnlarge hnp hdiv
    have hfactor : (X ^ p - X : (ZMod p)[X]) = X * (X ^ (p - 1) - 1) := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp.pos]
    by_cases h₀ : (schroder n : ZMod p) = 0
    · have hprev := times_X p (n - 1)
      rw [Nat.sub_add_cancel (show 1 ≤ n by omega), h₀, map_zero, add_zero] at hprev
      rw [hprev, hfactor] at hdiv
      have hdiv' := (mul_dvd_mul_iff_left (X_ne_zero (R := ZMod p))).mp hdiv
      have h₁ : (schroder (n - 1) : ZMod p) ≠ 0 := by
        intro hbad
        have hx : X ∣ schroderPoly p (n - 1) :=
          X_dvd_iff.mpr (by simpa using (sch_coeff p (n - 1) 0 (by omega)).trans hbad)
        have hx' := X_dvd_iff.mp (hx.trans hdiv')
        have hpos : p - 1 ≠ 0 := by omega
        simp [coeff_X_pow, Ne.symm hpos] at hx'
      exact hzero n hnlarge hnPrime p hp hGap hrange h₀ h₁ hdiv'
    · rw [hfactor] at hdiv
      obtain ⟨q, he⟩ := hdiv
      have hq : X ∣ q := by
        rcases (prime_X (R := ZMod p)).dvd_mul.mp (he ▸ dvd_mul_right X _) with hl | hr
        · exact False.elim (h₀ (by simpa [sch_coeff p n 0 (by omega)] using X_dvd_iff.mp hl))
        · exact hr
      obtain ⟨r, hr⟩ := hq
      refine hnonzero n hnlarge hnPrime p hp hGap hrange h₀ ⟨r, ?_⟩
      rw [hr, ← mul_assoc, mul_comm (schroderPoly p n) X, mul_assoc] at he
      exact mul_left_cancel₀ X_ne_zero he
  · have hsmall : n ≤ 13 := by omega
    have hp182 : p < 182 := by
      have hbound : n * (n + 1) ≤ 13 * (13 + 1) :=
        Nat.mul_le_mul hsmall (by omega)
      omega
    exact (not_lt_of_ge (at_least_n_roots hn hsmall hdiv))
      (small_checks ⟨n, by omega⟩ ⟨p, hp182⟩ hn hnPrime hp hnp hrange)

end OMA.R_oeis_a006318_R1_H1_R1_H2_R1
