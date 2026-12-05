import OMAStatements.S_mo_302181

open Polynomial BigOperators

namespace OMA.P_mo_302181

section Helpers

variable {p : ℕ} [Fact p.Prime]

lemma hp_prime : p.Prime := Fact.out

lemma natCast_ne_zero_of_lt {n : ℕ} (h0 : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h
  have hle : p ≤ n := Nat.le_of_dvd h0 hdvd
  omega

lemma natCast_poly_ne_zero_of_lt {n : ℕ} (h0 : 0 < n) (hlt : n < p) :
    ((n : (ZMod p)[X])) ≠ 0 := by
  rw [← Polynomial.C_eq_natCast, ne_eq, C_eq_zero]
  exact natCast_ne_zero_of_lt h0 hlt

lemma ofNat_eq_C {R : Type*} [Semiring R] (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : R[X]) = C (OfNat.ofNat n : R) :=
  (map_ofNat C n).symm

lemma coeff_ofNat_mul {R : Type*} [Semiring R] (n : ℕ) [n.AtLeastTwo] (P : R[X]) (k : ℕ) :
    ((OfNat.ofNat n : R[X]) * P).coeff k = (OfNat.ofNat n : R) * P.coeff k := by
  rw [ofNat_eq_C, coeff_C_mul]

lemma natDegree_ofNat_mul_le {R : Type*} [Semiring R] (n : ℕ) [n.AtLeastTwo] (P : R[X]) :
    ((OfNat.ofNat n : R[X]) * P).natDegree ≤ P.natDegree := by
  rw [ofNat_eq_C]
  exact natDegree_C_mul_le _ _

lemma natDegree_mul_le_add {R : Type*} [Semiring R] {P Q : R[X]} {a b : ℕ}
    (hP : P.natDegree ≤ a) (hQ : Q.natDegree ≤ b) : (P * Q).natDegree ≤ a + b :=
  natDegree_mul_le.trans (Nat.add_le_add hP hQ)

lemma natDegree_pow_le_mul {R : Type*} [Semiring R] {P : R[X]} {a : ℕ} (k : ℕ)
    (hP : P.natDegree ≤ a) : (P ^ k).natDegree ≤ k * a :=
  natDegree_pow_le.trans (Nat.mul_le_mul_left k hP)

lemma derivative_X_pow_p : derivative (X ^ p : (ZMod p)[X]) = 0 := by
  rw [derivative_X_pow, CharP.cast_eq_zero, C_0, zero_mul]

lemma X_sub_C_pow_p (a : ZMod p) : (X - C a : (ZMod p)[X]) ^ p = X ^ p - C a := by
  rw [sub_pow_char, ← C_pow, ZMod.pow_card]

lemma prod_univ_X_sub_C : (∏ a : ZMod p, (X - C a : (ZMod p)[X])) = X ^ p - X := by
  have hp1 : 1 < p := (hp_prime (p := p)).one_lt
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hroots : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
    have := FiniteField.roots_X_pow_card_sub_X (ZMod p)
    simpa [hcard] using this
  have hdeg : (X ^ p - X : (ZMod p)[X]).natDegree = p :=
    FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp1
  have hmonic : (X ^ p - X : (ZMod p)[X]).Monic := by
    have hlt : (X : (ZMod p)[X]).natDegree < (X ^ p : (ZMod p)[X]).natDegree := by
      rw [natDegree_X, natDegree_X_pow]; exact hp1
    exact (monic_X_pow p).sub_of_left (degree_lt_degree hlt)
  have hsplits : (X ^ p - X : (ZMod p)[X]).Splits := by
    rw [splits_iff_card_roots, hroots, Finset.card_val, Finset.card_univ, hcard, hdeg]
  have heq := hsplits.eq_prod_roots_of_monic hmonic
  rw [hroots] at heq
  rw [Finset.prod_eq_multiset_prod]
  exact heq.symm

lemma coeff_mul_of_natDegree_le {R : Type*} [Semiring R] {P Q : R[X]} {m n : ℕ}
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ n) :
    (P * Q).coeff (m + n) = P.coeff m * Q.coeff n := by
  rw [coeff_mul]
  refine Finset.sum_eq_single (m, n) ?_ ?_
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    by_cases him : m < i
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP him), zero_mul]
    · have hjn : n < j := by
        by_contra hle
        have hi : i = m := by omega
        have hj : j = n := by omega
        exact hne (Prod.ext hi hj)
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hjn), mul_zero]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : m + n = m + n)) h

lemma coeff_pow_of_natDegree_le {R : Type*} [CommSemiring R] {P : R[X]} {m : ℕ}
    (hP : P.natDegree ≤ m) : ∀ k : ℕ, (P ^ k).coeff (k * m) = (P.coeff m) ^ k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_succ, Nat.add_mul, one_mul]
    rw [coeff_mul_of_natDegree_le (natDegree_pow_le_mul k hP) hP, coeff_pow_of_natDegree_le hP k]

lemma coeff_derivative_top {P : (ZMod p)[X]} {m : ℕ} (hm : 1 ≤ m) :
    (derivative P).coeff (m - 1) = (m : ZMod p) * P.coeff m := by
  rw [coeff_derivative, Nat.sub_add_cancel hm]
  have h1 : ((m - 1 : ℕ) : ZMod p) + 1 = (m : ZMod p) := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hm]
  rw [h1, mul_comm]

lemma natDegree_derivative_eq_of_lt {P : (ZMod p)[X]} (h1 : 1 ≤ P.natDegree) (h2 : P.natDegree < p) :
    (derivative P).natDegree = P.natDegree - 1 := by
  have hle : (derivative P).natDegree ≤ P.natDegree - 1 := natDegree_derivative_le P
  have hne : (derivative P).coeff (P.natDegree - 1) ≠ 0 := by
    rw [coeff_derivative_top h1]
    have hlc : P.coeff P.natDegree ≠ 0 := by
      rw [← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr (by intro h0; simp [h0] at h1)
    exact mul_ne_zero (natCast_ne_zero_of_lt (by omega) h2) hlc
  exact le_antisymm hle (le_natDegree_of_ne_zero hne)

lemma derivative_ne_zero_of_lt {P : (ZMod p)[X]} (h1 : 1 ≤ P.natDegree) (h2 : P.natDegree < p) :
    derivative P ≠ 0 := by
  intro h0
  have hne : (derivative P).coeff (P.natDegree - 1) ≠ 0 := by
    rw [coeff_derivative_top h1]
    have hlc : P.coeff P.natDegree ≠ 0 := by
      rw [← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at h1)
    exact mul_ne_zero (natCast_ne_zero_of_lt (by omega) h2) hlc
  rw [h0, coeff_zero] at hne
  exact hne rfl

lemma eq_C_of_derivative_eq_zero {P : (ZMod p)[X]} (hP : P.natDegree < p)
    (hd : derivative P = 0) : ∃ c : ZMod p, P = C c := by
  have hdeg : P.natDegree = 0 := by
    by_contra hne
    exact derivative_ne_zero_of_lt (by omega) hP hd
  exact ⟨P.coeff 0, eq_C_of_natDegree_eq_zero hdeg⟩

lemma natDegree_le_of_derivative_natDegree_le {P : (ZMod p)[X]} {k : ℕ}
    (hP : P.natDegree < p) (hd : (derivative P).natDegree ≤ k) : P.natDegree ≤ k + 1 := by
  by_cases h0 : P.natDegree = 0
  · omega
  · have := natDegree_derivative_eq_of_lt (by omega) hP
    omega

lemma monic_X_pow_add {m : ℕ} {r : (ZMod p)[X]} (hr : r.natDegree < m) :
    (X ^ m + r).Monic ∧ (X ^ m + r).natDegree = m := by
  have hdegX : (X ^ m : (ZMod p)[X]).natDegree = m := natDegree_X_pow m
  have hlt : r.natDegree < (X ^ m : (ZMod p)[X]).natDegree := by rw [hdegX]; exact hr
  refine ⟨(monic_X_pow m).add_of_left (degree_lt_degree hlt), ?_⟩
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, hdegX]

lemma monic_splits_prod_rootMultiplicity {f : (ZMod p)[X]} (hm : f.Monic) (hs : f.Splits) :
    f = ∏ a : ZMod p, (X - C a) ^ (f.rootMultiplicity a) ∧
    ∑ a : ZMod p, f.rootMultiplicity a = f.natDegree := by
  have hprod := hs.eq_prod_roots_of_monic hm
  have hcard : f.roots.card = f.natDegree := hs.natDegree_eq_card_roots.symm
  have hcount : ∀ a : ZMod p, f.roots.count a = f.rootMultiplicity a :=
    fun a => count_roots f
  have hsum : ∑ a : ZMod p, f.rootMultiplicity a = f.roots.card := by
    simp_rw [← hcount]
    have hsub : f.roots.toFinset ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · exact Multiset.toFinset_sum_count_eq f.roots
    · intro a _ ha
      rw [Multiset.mem_toFinset] at ha
      exact Multiset.count_eq_zero.mpr ha
  have hmul : (f.roots.map (fun a => X - C a)).prod =
      ∏ a : ZMod p, (X - C a) ^ (f.rootMultiplicity a) := by
    have h1 : f.roots = (Finset.univ : Finset (ZMod p)).val.bind
        (fun a => Multiset.replicate (f.roots.count a) a) := by
      ext a
      rw [Multiset.count_bind]
      simp only [Multiset.count_replicate]
      change Multiset.count a f.roots =
        ∑ x : ZMod p, if x = a then Multiset.count x f.roots else 0
      simp
    conv_lhs => rw [h1]
    rw [Multiset.map_bind, Multiset.prod_bind, ← Finset.prod_eq_multiset_prod]
    refine Finset.prod_congr rfl ?_
    intro a _
    rw [Multiset.map_replicate, Multiset.prod_replicate, hcount]
  exact ⟨hprod.trans hmul, hsum.trans hcard⟩

lemma prod_X_sub_C_pow_sub_one_dvd_derivative {S : Finset (ZMod p)} {m : ZMod p → ℕ}
    (hm : ∀ a ∈ S, 1 ≤ m a) :
    (∏ a ∈ S, (X - C a) ^ (m a - 1)) ∣ derivative (∏ a ∈ S, (X - C a) ^ (m a)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
    rw [Finset.prod_insert hbs, Finset.prod_insert hbs, derivative_mul]
    have hmb : 1 ≤ m b := hm b (Finset.mem_insert_self b s)
    have hms : ∀ a ∈ s, 1 ≤ m a := fun a ha => hm a (Finset.mem_insert_of_mem ha)
    obtain ⟨q1, hq1⟩ := ih hms
    have h2 : (∏ a ∈ s, (X - C a) ^ (m a - 1)) ∣ (∏ a ∈ s, (X - C a) ^ m a) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun a _ => pow_dvd_pow _ (Nat.sub_le _ _))
    obtain ⟨q2, hq2⟩ := h2
    have hdb : derivative ((X - C b) ^ m b) = C (m b : ZMod p) * (X - C b) ^ (m b - 1) := by
      rw [derivative_pow, derivative_X_sub_C, mul_one]
    have hpowb : (X - C b : (ZMod p)[X]) ^ m b = (X - C b) ^ (m b - 1) * (X - C b) := by
      rw [← pow_succ, Nat.sub_add_cancel hmb]
    rw [hdb, hq1, hq2, hpowb]
    refine ⟨C (m b : ZMod p) * q2 + (X - C b) * q1, ?_⟩
    ring

lemma derivative_prod_X_sub_C_ne_zero {S : Finset (ZMod p)} {m : ZMod p → ℕ}
    (hS : S.Nonempty) (hm1 : ∀ a ∈ S, 1 ≤ m a) (hmp : ∀ a ∈ S, m a < p) :
    derivative (∏ a ∈ S, (X - C a) ^ m a) ≠ 0 := by
  obtain ⟨b, hb⟩ := hS
  set Q := ∏ a ∈ S.erase b, (X - C a) ^ m a
  have hsplit : (∏ a ∈ S, (X - C a) ^ m a) = (X - C b) ^ m b * Q :=
    (Finset.mul_prod_erase S (fun a => (X - C a) ^ m a) hb).symm
  intro h0
  rw [hsplit, derivative_mul, derivative_pow, derivative_X_sub_C, mul_one] at h0
  have hmb : m b = (m b - 1) + 1 := (Nat.sub_add_cancel (hm1 b hb)).symm
  have hfac : (X - C b) ^ (m b - 1) * (C (m b : ZMod p) * Q + (X - C b) * derivative Q) = 0 := by
    calc (X - C b) ^ (m b - 1) * (C (m b : ZMod p) * Q + (X - C b) * derivative Q)
        = C (m b : ZMod p) * (X - C b) ^ (m b - 1) * Q +
          (X - C b) ^ ((m b - 1) + 1) * derivative Q := by rw [pow_succ]; ring
      _ = C (m b : ZMod p) * (X - C b) ^ (m b - 1) * Q + (X - C b) ^ m b * derivative Q := by
          rw [← hmb]
      _ = 0 := h0
  have hpow_ne : ((X - C b : (ZMod p)[X]) ^ (m b - 1)) ≠ 0 :=
    pow_ne_zero _ (X_sub_C_ne_zero b)
  have hrest : C (m b : ZMod p) * Q + (X - C b) * derivative Q = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hpow_ne
  have heval := congrArg (eval b) hrest
  simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero,
    eval_zero] at heval
  have hQeval : Q.eval b ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro a ha
    have hab : a ≠ b := Finset.ne_of_mem_erase ha
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr hab.symm)
  exact mul_ne_zero (natCast_ne_zero_of_lt (hm1 b hb) (hmp b hb)) hQeval heval

lemma prod_X_sub_C_dvd_of_eval_eq_zero {S : Finset (ZMod p)} {P : (ZMod p)[X]}
    (h : ∀ a ∈ S, P.eval a = 0) : (∏ a ∈ S, (X - C a)) ∣ P := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty => simp
  | insert b s hbs ih =>
    rw [Finset.prod_insert hbs]
    have h1 : (X - C b) ∣ P := dvd_iff_isRoot.mpr (h b (Finset.mem_insert_self b s))
    obtain ⟨Q, hQ⟩ := h1
    have hQroots : ∀ a ∈ s, Q.eval a = 0 := by
      intro a ha
      have hPa := h a (Finset.mem_insert_of_mem ha)
      rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at hPa
      have hab : a - b ≠ 0 := sub_ne_zero.mpr (fun heq => hbs (heq ▸ ha))
      exact (mul_eq_zero.mp hPa).resolve_left hab
    obtain ⟨R, hR⟩ := ih hQroots
    exact ⟨R, by rw [hQ, hR]; ring⟩

lemma mini_redei (hp : 5 ≤ p) {r : (ZMod p)[X]} (hr : 2 * r.natDegree < p)
    (hs : (X ^ p + r).Splits) :
    X ^ p + r = X ^ p - X ∨ ∃ t : ZMod p, X ^ p + r = (X - C t) ^ p := by
  have hrp : r.natDegree < p := by omega
  obtain ⟨hm, hdeg⟩ := monic_X_pow_add (p := p) hrp
  obtain ⟨hprod, hsum⟩ := monic_splits_prod_rootMultiplicity hm hs
  let m : ZMod p → ℕ := fun a => (X ^ p + r).rootMultiplicity a
  have hsum_p : ∑ a : ZMod p, m a = p := hsum.trans hdeg
  by_cases hex : ∃ t : ZMod p, p ≤ m t
  · obtain ⟨t, ht⟩ := hex
    right; refine ⟨t, ?_⟩
    have hmt : m t = p := by
      have hle : m t ≤ ∑ a : ZMod p, m a :=
        Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      omega
    have hother : ∀ a : ZMod p, a ≠ t → m a = 0 := by
      intro a hat
      by_contra ha0
      have hsum2 : m t + m a ≤ ∑ x : ZMod p, m x := by
        have hsub : ({t, a} : Finset (ZMod p)) ⊆ Finset.univ := Finset.subset_univ _
        calc m t + m a = ∑ x ∈ ({t, a} : Finset (ZMod p)), m x := by
              rw [Finset.sum_pair hat.symm]
          _ ≤ ∑ x : ZMod p, m x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      omega
    calc X ^ p + r = ∏ a : ZMod p, (X - C a) ^ m a := hprod
      _ = (X - C t) ^ m t := by
        refine Finset.prod_eq_single t ?_ (fun h => absurd (Finset.mem_univ t) h)
        intro a _ hat; rw [hother a hat, pow_zero]
      _ = (X - C t) ^ p := by rw [hmt]
  · push Not at hex
    by_cases hdr : derivative r = 0
    · right
      obtain ⟨c, hc⟩ := eq_C_of_derivative_eq_zero hrp hdr
      refine ⟨-c, ?_⟩
      rw [X_sub_C_pow_p, map_neg, sub_neg_eq_add, hc]
    · by_cases hrX : r + X = 0
      · left
        have hr_eq : r = -X := eq_neg_of_add_eq_zero_left hrX
        rw [hr_eq, sub_eq_add_neg]
      · exfalso
        let S : Finset (ZMod p) := Finset.univ.filter (fun a => 0 < m a)
        have hprodS : X ^ p + r = ∏ a ∈ S, (X - C a) ^ m a := by
          calc X ^ p + r = ∏ a : ZMod p, (X - C a) ^ m a := hprod
            _ = ∏ a ∈ S, (X - C a) ^ m a := by
              refine (Finset.prod_subset (Finset.subset_univ S) ?_).symm
              intro a _ ha
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at ha
              rw [ha, pow_zero]
        have hsumS : ∑ a ∈ S, m a = p := by
          calc ∑ a ∈ S, m a = ∑ a : ZMod p, m a := by
                refine Finset.sum_subset (Finset.subset_univ S) ?_
                intro a _ ha
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at ha
                exact ha
            _ = p := hsum_p
        have hder_q : derivative (X ^ p + r) = derivative r := by
          rw [derivative_add, derivative_X_pow_p, zero_add]
        have hdvd1 : (∏ a ∈ S, (X - C a) ^ (m a - 1)) ∣ derivative r := by
          rw [← hder_q, hprodS]
          exact prod_X_sub_C_pow_sub_one_dvd_derivative (fun a ha => (Finset.mem_filter.mp ha).2)
        have hdegD : (∏ a ∈ S, (X - C a) ^ (m a - 1)).natDegree = p - S.card := by
          rw [natDegree_prod_of_monic S (fun a => (X - C a) ^ (m a - 1))
            (fun a _ => (monic_X_sub_C a).pow _)]
          have hterm : ∀ a ∈ S, ((X - C a : (ZMod p)[X]) ^ (m a - 1)).natDegree = m a - 1 := by
            intro a _
            rw [natDegree_pow, natDegree_X_sub_C, mul_one]
          rw [Finset.sum_congr rfl hterm]
          have hle : ∀ a ∈ S, 1 ≤ m a := fun a ha => (Finset.mem_filter.mp ha).2
          have hsub := Finset.sum_tsub_distrib S hle
          rw [Finset.sum_const, smul_eq_mul, mul_one, hsumS] at hsub
          exact hsub
        have hle1 : p - S.card ≤ (derivative r).natDegree := by
          rw [← hdegD]
          exact natDegree_le_of_dvd hdvd1 hdr
        have hle_dr : (derivative r).natDegree ≤ r.natDegree - 1 := natDegree_derivative_le r
        have hr_pos : 1 ≤ r.natDegree := by
          by_contra h0
          have hr0 : r.natDegree = 0 := by omega
          exact hdr (by rw [eq_C_of_natDegree_eq_zero hr0, derivative_C])
        have hS_lb : p - r.natDegree + 1 ≤ S.card := by omega
        have hroots_rX : ∀ a ∈ S, (r + X).eval a = 0 := by
          intro a ha
          have hma : 0 < m a := (Finset.mem_filter.mp ha).2
          have hqa : (X ^ p + r).eval a = 0 := (rootMultiplicity_pos hm.ne_zero).mp hma
          have hpow : a ^ p = a := ZMod.pow_card a
          simp only [eval_add, eval_pow, eval_X, hpow] at hqa
          simpa [add_comm] using hqa
        have hdvd2 : (∏ a ∈ S, (X - C a)) ∣ (r + X) := prod_X_sub_C_dvd_of_eval_eq_zero hroots_rX
        have hdegR : (∏ a ∈ S, (X - C a)).natDegree = S.card :=
          natDegree_finsetProd_X_sub_C_eq_card S id
        have hS_ub : S.card ≤ (r + X).natDegree := by
          rw [← hdegR]
          exact natDegree_le_of_dvd hdvd2 hrX
        have hrX_deg : (r + X).natDegree ≤ max r.natDegree 1 := by
          calc (r + X).natDegree ≤ max r.natDegree (X : (ZMod p)[X]).natDegree := natDegree_add_le r X
            _ = max r.natDegree 1 := by rw [natDegree_X]
        omega

lemma quad_eq_zero_of_deg_lt {R : Type*} [CommRing R] [IsDomain R]
    {y D2 D1 D0 : R[X]} {K : ℕ}
    (h2 : D2.natDegree ≤ K) (h1 : D1.natDegree ≤ K) (h0 : D0.natDegree ≤ K)
    (hK : K < y.natDegree) (heq : D2 * y ^ 2 + D1 * y + D0 = 0) :
    D2 = 0 ∧ D1 = 0 ∧ D0 = 0 := by
  have hy0 : y ≠ 0 := by intro h; simp [h] at hK
  have hD2 : D2 = 0 := by
    by_contra hne
    have hdeg2 : (D2 * y ^ 2).natDegree = D2.natDegree + 2 * y.natDegree := by
      rw [natDegree_mul hne (pow_ne_zero 2 hy0), natDegree_pow]
    have hdeg10 : (D1 * y + D0).natDegree ≤ K + y.natDegree :=
      (natDegree_add_le _ _).trans (max_le (natDegree_mul_le_add h1 le_rfl) (by omega))
    have hlt : (D1 * y + D0).natDegree < (D2 * y ^ 2).natDegree := by omega
    have hsum_ne : (D2 * y ^ 2 + (D1 * y + D0)) ≠ 0 := by
      intro hzero
      have := natDegree_add_eq_left_of_natDegree_lt hlt
      rw [hzero, natDegree_zero] at this
      omega
    exact hsum_ne (by linear_combination heq)
  subst hD2
  simp only [zero_mul, zero_add] at heq
  have hD1 : D1 = 0 := by
    by_contra hne
    have hdeg1 : (D1 * y).natDegree = D1.natDegree + y.natDegree := natDegree_mul hne hy0
    have hlt : D0.natDegree < (D1 * y).natDegree := by omega
    have hsum_ne : (D1 * y + D0) ≠ 0 := by
      intro hzero
      have := natDegree_add_eq_left_of_natDegree_lt hlt
      rw [hzero, natDegree_zero] at this
      omega
    exact hsum_ne heq
  subst hD1
  simp only [zero_mul, zero_add] at heq
  exact ⟨rfl, rfl, heq⟩

lemma cubic_to_quad_zero
    {L M1 y W0 B2 B1 B0 : (ZMod p)[X]} {K : ℕ}
    (hL : L.natDegree ≤ K) (hM1 : M1.natDegree ≤ K)
    (hW0 : W0.natDegree ≤ K) (hB2 : B2.natDegree ≤ K)
    (hB1 : B1.natDegree ≤ K) (hB0 : B0.natDegree ≤ K)
    (hK : 4 * K < y.natDegree)
    (hode : 3 * L * derivative y = derivative L * y + M1)
    (hcub : W0 * L * (X ^ p - X) = W0 * y ^ 3 + B2 * y ^ 2 + B1 * y + B0) :
    (3 * W0 ^ 2 * M1 + 3 * W0 * L * derivative B2 - 3 * derivative W0 * L * B2 -
        W0 * derivative L * B2 = 0) ∧
    (2 * W0 * B2 * M1 + 3 * W0 * L * derivative B1 - 3 * derivative W0 * L * B1 -
        2 * W0 * derivative L * B1 = 0) ∧
    (W0 * B1 * M1 + 3 * W0 * L * derivative B0 - 3 * derivative W0 * L * B0 -
        3 * W0 * derivative L * B0 + 3 * W0 ^ 2 * L ^ 2 = 0) := by
  have hdxp : derivative (X ^ p - X : (ZMod p)[X]) = -1 := by
    rw [derivative_sub, derivative_X_pow_p, derivative_X, zero_sub]
  have hd : (derivative W0 * L + W0 * derivative L) * (X ^ p - X) - W0 * L =
      derivative W0 * y ^ 3 + 3 * W0 * y ^ 2 * derivative y +
      derivative B2 * y ^ 2 + 2 * B2 * y * derivative y +
      derivative B1 * y + B1 * derivative y + derivative B0 := by
    have h0 := congrArg derivative hcub
    simp only [derivative_mul, derivative_add, derivative_pow, hdxp, Nat.cast_ofNat, map_ofNat] at h0
    norm_num at h0
    linear_combination h0
  have hquad :
      (3 * W0 ^ 2 * M1 + 3 * W0 * L * derivative B2 - 3 * derivative W0 * L * B2 -
        W0 * derivative L * B2) * y ^ 2 +
      (2 * W0 * B2 * M1 + 3 * W0 * L * derivative B1 - 3 * derivative W0 * L * B1 -
        2 * W0 * derivative L * B1) * y +
      (W0 * B1 * M1 + 3 * W0 * L * derivative B0 - 3 * derivative W0 * L * B0 -
        3 * W0 * derivative L * B0 + 3 * W0 ^ 2 * L ^ 2) = 0 := by
    linear_combination
      3 * (derivative W0 * L + W0 * derivative L) * hcub
      - 3 * W0 * L * hd
      - (3 * W0 ^ 2 * y ^ 2 + 2 * W0 * B2 * y + W0 * B1) * hode
  have hdW0 : (derivative W0).natDegree ≤ K := (natDegree_derivative_le W0).trans ((Nat.sub_le _ _).trans hW0)
  have hdL : (derivative L).natDegree ≤ K := (natDegree_derivative_le L).trans ((Nat.sub_le _ _).trans hL)
  have hdB2 : (derivative B2).natDegree ≤ K := (natDegree_derivative_le B2).trans ((Nat.sub_le _ _).trans hB2)
  have hdB1 : (derivative B1).natDegree ≤ K := (natDegree_derivative_le B1).trans ((Nat.sub_le _ _).trans hB1)
  have hdB0 : (derivative B0).natDegree ≤ K := (natDegree_derivative_le B0).trans ((Nat.sub_le _ _).trans hB0)
  have h3 : ∀ {a b c : (ZMod p)[X]}, a.natDegree ≤ K → b.natDegree ≤ K → c.natDegree ≤ K →
      (a * b * c).natDegree ≤ 4 * K := fun ha hb hc =>
    (natDegree_mul_le_add (natDegree_mul_le_add ha hb) hc).trans (by omega)
  have hc3 : ∀ {n : ℕ} [n.AtLeastTwo] {a b c : (ZMod p)[X]},
      a.natDegree ≤ K → b.natDegree ≤ K → c.natDegree ≤ K →
      ((OfNat.ofNat n : (ZMod p)[X]) * a * b * c).natDegree ≤ 4 * K := fun ha hb hc => by
    rw [mul_assoc, mul_assoc]
    exact (natDegree_ofNat_mul_le _ _).trans
      ((natDegree_mul_le_add ha (natDegree_mul_le_add hb hc)).trans (by omega))
  have hD2_deg : (3 * W0 ^ 2 * M1 + 3 * W0 * L * derivative B2 - 3 * derivative W0 * L * B2 -
      W0 * derivative L * B2).natDegree ≤ 4 * K := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ?_ (hc3 hW0 hL hdB2))) (hc3 hdW0 hL hB2))) (h3 hW0 hdL hB2))
    rw [mul_assoc]
    exact (natDegree_ofNat_mul_le _ _).trans
      ((natDegree_mul_le_add (natDegree_pow_le_mul 2 hW0) hM1).trans (by omega))
  have hD1_deg : (2 * W0 * B2 * M1 + 3 * W0 * L * derivative B1 - 3 * derivative W0 * L * B1 -
      2 * W0 * derivative L * B1).natDegree ≤ 4 * K :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (hc3 hW0 hB2 hM1) (hc3 hW0 hL hdB1)))
      (hc3 hdW0 hL hB1))) (hc3 hW0 hdL hB1))
  have hD0_deg : (W0 * B1 * M1 + 3 * W0 * L * derivative B0 - 3 * derivative W0 * L * B0 -
      3 * W0 * derivative L * B0 + 3 * W0 ^ 2 * L ^ 2).natDegree ≤ 4 * K := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (h3 hW0 hB1 hM1) (hc3 hW0 hL hdB0))) (hc3 hdW0 hL hB0))) (hc3 hW0 hdL hB0))) ?_)
    rw [mul_assoc]
    exact (natDegree_ofNat_mul_le _ _).trans
      ((natDegree_mul_le_add (natDegree_pow_le_mul 2 hW0) (natDegree_pow_le_mul 2 hL)).trans (by omega))
  exact quad_eq_zero_of_deg_lt hD2_deg hD1_deg hD0_deg hK hquad

lemma kill_case1
    {L M1 y : (ZMod p)[X]} {ℓ : ℕ}
    (hp : 100 * ℓ + 100 ≤ p) (hℓ1 : 1 ≤ ℓ)
    (hL_deg : L.natDegree = ℓ) (hM1_deg : M1.natDegree ≤ ℓ)
    (hy_deg : 40 * ℓ + 20 < y.natDegree) (hy_p : y.natDegree < p)
    (hode : 3 * L * derivative y = derivative L * y + M1)
    (hql : (X ^ p - X) * L * (2 * (derivative L) ^ 3 * y +
        (3 * L * derivative (derivative L) * (M1 - 3 * L) -
         3 * L * derivative L * derivative M1 + 2 * (derivative L) ^ 2 * M1)) =
      (derivative L * y + M1) * (derivative L * y + (M1 - 3 * L)) *
        (2 * (y + X) * (derivative L * y + (M1 - 3 * L)) + L * derivative L))
    (hA1 : 2 * (derivative L) ^ 2 * M1 -
        (3 * L * derivative (derivative L) * (M1 - 3 * L) -
         3 * L * derivative L * derivative M1 + 2 * (derivative L) ^ 2 * M1) = 0) :
    False := by
  set Lp := derivative L
  set Lpp := derivative Lp
  set M1p := derivative M1
  set N1 := M1 - 3 * L
  have hL_ne : L ≠ 0 := by intro h; simp [h] at hL_deg; omega
  have hLp_deg : Lp.natDegree = ℓ - 1 := by
    rw [← hL_deg]; exact natDegree_derivative_eq_of_lt (by omega) (by omega)
  have hLp_ne : Lp ≠ 0 := derivative_ne_zero_of_lt (by omega) (by omega)
  have hLpp_deg : Lpp.natDegree ≤ ℓ - 2 := (natDegree_derivative_le Lp).trans (by omega)
  have hN1_deg : N1.natDegree ≤ ℓ :=
    (natDegree_sub_le _ _).trans (max_le hM1_deg ((natDegree_ofNat_mul_le 3 L).trans (by omega)))
  have hL_le : L.natDegree ≤ ℓ := le_of_eq hL_deg
  have hLp_le : Lp.natDegree ≤ ℓ - 1 := le_of_eq hLp_deg
  have h3_ne : (3 : (ZMod p)[X]) ≠ 0 := natCast_poly_ne_zero_of_lt (n := 3) (by omega) (by omega)
  have h4_ne : (4 : (ZMod p)[X]) ≠ 0 := natCast_poly_ne_zero_of_lt (n := 4) (by omega) (by omega)
  have hrel1 : Lp * M1p - Lpp * N1 = 0 := by
    have : 3 * L * (Lp * M1p - Lpp * N1) = 0 := by linear_combination hA1
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h3_ne hL_ne)
  have hF1_ne : Lp * y + M1 ≠ 0 := by
    rw [← hode]
    exact mul_ne_zero (mul_ne_zero h3_ne hL_ne) (derivative_ne_zero_of_lt (by omega) hy_p)
  set W0 := 2 * Lp ^ 2
  set B2 := 2 * X * Lp ^ 2 + 4 * Lp * N1
  set B1 := 4 * X * Lp * N1 + 2 * N1 ^ 2 + L * Lp ^ 2
  set B0 := 2 * X * N1 ^ 2 + L * Lp * N1
  have hcub1 : W0 * L * (X ^ p - X) = W0 * y ^ 3 + B2 * y ^ 2 + B1 * y + B0 := by
    have hmul : (Lp * y + M1) * (W0 * L * (X ^ p - X) -
        (W0 * y ^ 3 + B2 * y ^ 2 + B1 * y + B0)) = 0 := by
      linear_combination hql + (X ^ p - X) * L * hA1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hF1_ne)
  have hW0_deg : W0.natDegree ≤ 3 * ℓ :=
    (natDegree_ofNat_mul_le 2 _).trans ((natDegree_pow_le_mul 2 hLp_le).trans (by omega))
  have hB2_deg : B2.natDegree ≤ 3 * ℓ := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [mul_assoc]
      exact (natDegree_ofNat_mul_le 2 _).trans
        ((natDegree_mul_le_add natDegree_X_le (natDegree_pow_le_mul 2 hLp_le)).trans (by omega))
    · rw [mul_assoc]
      exact (natDegree_ofNat_mul_le 4 _).trans ((natDegree_mul_le_add hLp_le hN1_deg).trans (by omega))
  have hB1_deg : B1.natDegree ≤ 3 * ℓ := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · rw [mul_assoc, mul_assoc]
      exact (natDegree_ofNat_mul_le 4 _).trans
        ((natDegree_mul_le_add natDegree_X_le (natDegree_mul_le_add hLp_le hN1_deg)).trans (by omega))
    · exact (natDegree_ofNat_mul_le 2 _).trans ((natDegree_pow_le_mul 2 hN1_deg).trans (by omega))
    · exact (natDegree_mul_le_add hL_le (natDegree_pow_le_mul 2 hLp_le)).trans (by omega)
  have hB0_deg : B0.natDegree ≤ 3 * ℓ := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [mul_assoc]
      exact (natDegree_ofNat_mul_le 2 _).trans
        ((natDegree_mul_le_add natDegree_X_le (natDegree_pow_le_mul 2 hN1_deg)).trans (by omega))
    · exact (natDegree_mul_le_add (natDegree_mul_le_add hL_le hLp_le) hN1_deg).trans (by omega)
  obtain ⟨hD2, _, _⟩ := cubic_to_quad_zero (K := 3 * ℓ)
    (by omega) (by omega) hW0_deg hB2_deg hB1_deg hB0_deg (by omega) hode hcub1
  have hdW0 : derivative W0 = 4 * Lp * Lpp := by
    simp only [W0, derivative_mul, derivative_pow, derivative_ofNat, Nat.cast_ofNat, map_ofNat]
    norm_num; ring
  have hdB2 : derivative B2 = 2 * Lp ^ 2 + 4 * X * Lp * Lpp + 4 * Lpp * N1 + 4 * Lp * (M1p - 3 * Lp) := by
    simp only [B2, N1, derivative_add, derivative_sub, derivative_mul, derivative_pow,
      derivative_X, derivative_ofNat, Nat.cast_ofNat, map_ofNat]
    norm_num; ring
  have hD2_simp : 4 * Lp ^ 4 * (M1 - 9 * L - X * Lp) = 0 := by
    linear_combination hD2 - 3 * W0 * L * hdB2 + 3 * L * B2 * hdW0 - 24 * L * Lp ^ 2 * hrel1
  have hM1_eq : M1 = 9 * L + X * Lp := by
    have := (mul_eq_zero.mp hD2_simp).resolve_left (mul_ne_zero h4_ne (pow_ne_zero 4 hLp_ne))
    linear_combination this
  have hM1p_eq : M1p = 10 * Lp + X * Lpp := by
    have := congrArg derivative hM1_eq
    simp only [derivative_add, derivative_mul, derivative_X, derivative_ofNat] at this
    linear_combination this
  have hkill1 : 10 * Lp ^ 2 - 6 * L * Lpp = 0 := by
    linear_combination hrel1 - Lp * hM1p_eq + Lpp * hM1_eq
  set b : ZMod p := L.coeff ℓ
  have hb_ne : b ≠ 0 := by rw [show b = L.leadingCoeff by rw [leadingCoeff, hL_deg]]; exact leadingCoeff_ne_zero.mpr hL_ne
  have hLp_coeff : Lp.coeff (ℓ - 1) = (ℓ : ZMod p) * b := coeff_derivative_top hℓ1
  have hc := congrArg (fun q : (ZMod p)[X] => q.coeff (2 * ℓ - 2)) hkill1
  rw [coeff_zero, coeff_sub] at hc
  have h10 : (10 * Lp ^ 2).coeff (2 * ℓ - 2) = 10 * ((ℓ : ZMod p) * b) ^ 2 := by
    rw [coeff_ofNat_mul, show 2 * ℓ - 2 = 2 * (ℓ - 1) by omega,
      coeff_pow_of_natDegree_le hLp_le 2, hLp_coeff]
  have h6 : (6 * L * Lpp).coeff (2 * ℓ - 2) = 6 * (ℓ : ZMod p) * ((ℓ : ZMod p) - 1) * b ^ 2 := by
    rw [mul_assoc, coeff_ofNat_mul]
    by_cases hℓ2 : 2 ≤ ℓ
    · have hLpp_c : Lpp.coeff (ℓ - 2) = (ℓ : ZMod p) * ((ℓ : ZMod p) - 1) * b := by
        rw [show ℓ - 2 = (ℓ - 1) - 1 by omega, coeff_derivative_top (by omega), hLp_coeff,
          Nat.cast_sub hℓ1, Nat.cast_one]
        ring
      rw [show 2 * ℓ - 2 = ℓ + (ℓ - 2) by omega, coeff_mul_of_natDegree_le hL_le hLpp_deg, hLpp_c]
      ring
    · have hℓ1' : ℓ = 1 := by omega
      subst hℓ1'
      have hLpp0 : Lpp = 0 := by
        rw [show Lpp = derivative Lp from rfl,
          eq_C_of_natDegree_eq_zero (show Lp.natDegree = 0 by omega), derivative_C]
      simp [hLpp0]
  rw [h10, h6] at hc
  have hfac : (2 : ZMod p) * (ℓ : ZMod p) * ((2 * ℓ + 3 : ℕ) : ZMod p) * b ^ 2 = 0 := by
    push_cast; linear_combination hc
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (natCast_ne_zero_of_lt (n := 2) (by omega) (by omega))
    (natCast_ne_zero_of_lt (by omega) (by omega)))
    (natCast_ne_zero_of_lt (by omega) (by omega)))
    (pow_ne_zero 2 hb_ne) hfac

lemma kill_case2
    {L M1 y : (ZMod p)[X]} {ℓ : ℕ}
    (hp : 100 * ℓ + 100 ≤ p) (hℓ1 : 1 ≤ ℓ)
    (hL_deg : L.natDegree = ℓ) (hM1_deg : M1.natDegree ≤ ℓ)
    (hy_deg : 40 * ℓ + 20 < y.natDegree) (hy_p : y.natDegree < p)
    (hode : 3 * L * derivative y = derivative L * y + M1)
    (hql : (X ^ p - X) * L * (2 * (derivative L) ^ 3 * y +
        (3 * L * derivative (derivative L) * (M1 - 3 * L) -
         3 * L * derivative L * derivative M1 + 2 * (derivative L) ^ 2 * M1)) =
      (derivative L * y + M1) * (derivative L * y + (M1 - 3 * L)) *
        (2 * (y + X) * (derivative L * y + (M1 - 3 * L)) + L * derivative L))
    (hA2 : 2 * (derivative L) ^ 2 * (M1 - 3 * L) -
        (3 * L * derivative (derivative L) * (M1 - 3 * L) -
         3 * L * derivative L * derivative M1 + 2 * (derivative L) ^ 2 * M1) = 0) :
    False := by
  set Lp := derivative L
  set Lpp := derivative Lp
  set M1p := derivative M1
  set N1 := M1 - 3 * L
  have hL_ne : L ≠ 0 := by intro h; simp [h] at hL_deg; omega
  have hLp_deg : Lp.natDegree = ℓ - 1 := by
    rw [← hL_deg]; exact natDegree_derivative_eq_of_lt (by omega) (by omega)
  have hLp_ne : Lp ≠ 0 := derivative_ne_zero_of_lt (by omega) (by omega)
  have hLpp_deg : Lpp.natDegree ≤ ℓ - 2 := (natDegree_derivative_le Lp).trans (by omega)
  have hM1p_deg : M1p.natDegree ≤ ℓ - 1 := (natDegree_derivative_le M1).trans (by omega)
  have hN1_deg : N1.natDegree ≤ ℓ :=
    (natDegree_sub_le _ _).trans (max_le hM1_deg ((natDegree_ofNat_mul_le 3 L).trans (by omega)))
  have hMN_deg : (M1 + N1).natDegree ≤ ℓ := (natDegree_add_le _ _).trans (max_le hM1_deg hN1_deg)
  have hL_le : L.natDegree ≤ ℓ := le_of_eq hL_deg
  have hLp_le : Lp.natDegree ≤ ℓ - 1 := le_of_eq hLp_deg
  have h3_ne : (3 : (ZMod p)[X]) ≠ 0 := natCast_poly_ne_zero_of_lt (n := 3) (by omega) (by omega)
  have h4_ne : (4 : (ZMod p)[X]) ≠ 0 := natCast_poly_ne_zero_of_lt (n := 4) (by omega) (by omega)
  have hrel2 : Lp * M1p - Lpp * N1 - 2 * Lp ^ 2 = 0 := by
    have : 3 * L * (Lp * M1p - Lpp * N1 - 2 * Lp ^ 2) = 0 := by linear_combination hA2
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h3_ne hL_ne)
  have hF2_ne : Lp * y + N1 ≠ 0 := by
    have h1 : Lp * y + N1 = 3 * L * (derivative y - 1) := by linear_combination -hode
    rw [h1]
    have hdy1_ne : derivative y - 1 ≠ 0 := by
      intro h0
      have hdy1 : derivative y = 1 := sub_eq_zero.mp h0
      have hdeg_dy := natDegree_derivative_eq_of_lt (by omega) hy_p
      rw [hdy1, natDegree_one] at hdeg_dy
      omega
    exact mul_ne_zero (mul_ne_zero h3_ne hL_ne) hdy1_ne
  set W0 := 2 * Lp ^ 2
  set B2 := 2 * X * Lp ^ 2 + 2 * Lp * (M1 + N1)
  set B1 := 2 * X * Lp * (M1 + N1) + 2 * M1 * N1 + L * Lp ^ 2
  set B0 := 2 * X * M1 * N1 + L * Lp * M1
  have hcub2 : W0 * L * (X ^ p - X) = W0 * y ^ 3 + B2 * y ^ 2 + B1 * y + B0 := by
    have hmul : (Lp * y + N1) * (W0 * L * (X ^ p - X) -
        (W0 * y ^ 3 + B2 * y ^ 2 + B1 * y + B0)) = 0 := by
      linear_combination hql + (X ^ p - X) * L * hA2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hF2_ne)
  have hW0_deg : W0.natDegree ≤ 3 * ℓ :=
    (natDegree_ofNat_mul_le 2 _).trans ((natDegree_pow_le_mul 2 hLp_le).trans (by omega))
  have hB2_deg : B2.natDegree ≤ 3 * ℓ := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [mul_assoc]
      exact (natDegree_ofNat_mul_le 2 _).trans
        ((natDegree_mul_le_add natDegree_X_le (natDegree_pow_le_mul 2 hLp_le)).trans (by omega))
    · rw [mul_assoc]
      exact (natDegree_ofNat_mul_le 2 _).trans ((natDegree_mul_le_add hLp_le hMN_deg).trans (by omega))
  have hB1_deg : B1.natDegree ≤ 3 * ℓ := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · rw [mul_assoc, mul_assoc]
      exact (natDegree_ofNat_mul_le 2 _).trans
        ((natDegree_mul_le_add natDegree_X_le (natDegree_mul_le_add hLp_le hMN_deg)).trans (by omega))
    · rw [mul_assoc]
      exact (natDegree_ofNat_mul_le 2 _).trans ((natDegree_mul_le_add hM1_deg hN1_deg).trans (by omega))
    · exact (natDegree_mul_le_add hL_le (natDegree_pow_le_mul 2 hLp_le)).trans (by omega)
  have hB0_deg : B0.natDegree ≤ 3 * ℓ := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [mul_assoc, mul_assoc]
      exact (natDegree_ofNat_mul_le 2 _).trans
        ((natDegree_mul_le_add natDegree_X_le (natDegree_mul_le_add hM1_deg hN1_deg)).trans (by omega))
    · exact (natDegree_mul_le_add (natDegree_mul_le_add hL_le hLp_le) hM1_deg).trans (by omega)
  obtain ⟨hD2, hD1, _⟩ := cubic_to_quad_zero (K := 3 * ℓ)
    (by omega) (by omega) hW0_deg hB2_deg hB1_deg hB0_deg (by omega) hode hcub2
  set b : ZMod p := L.coeff ℓ
  set m0 : ZMod p := M1.coeff ℓ
  have hb_ne : b ≠ 0 := by rw [show b = L.leadingCoeff by rw [leadingCoeff, hL_deg]]; exact leadingCoeff_ne_zero.mpr hL_ne
  have hLp_coeff : Lp.coeff (ℓ - 1) = (ℓ : ZMod p) * b := coeff_derivative_top hℓ1
  by_cases hℓ3 : 3 ≤ ℓ
  · have hW0_le2 : W0.natDegree ≤ 2 * ℓ - 2 :=
      (natDegree_ofNat_mul_le 2 _).trans ((natDegree_pow_le_mul 2 hLp_le).trans (by omega))
    have hdW0_le : (derivative W0).natDegree ≤ 2 * ℓ - 3 :=
      (natDegree_derivative_le W0).trans (by omega)
    have hB2_le2 : B2.natDegree ≤ 2 * ℓ - 1 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [mul_assoc]
        exact (natDegree_ofNat_mul_le 2 _).trans
          ((natDegree_mul_le_add natDegree_X_le (natDegree_pow_le_mul 2 hLp_le)).trans (by omega))
      · rw [mul_assoc]
        exact (natDegree_ofNat_mul_le 2 _).trans ((natDegree_mul_le_add hLp_le hMN_deg).trans (by omega))
    have hB1_le2 : B1.natDegree ≤ 3 * ℓ - 2 := by
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · rw [mul_assoc, mul_assoc]
        exact (natDegree_ofNat_mul_le 2 _).trans
          ((natDegree_mul_le_add natDegree_X_le (natDegree_mul_le_add hLp_le hMN_deg)).trans (by omega))
      · rw [mul_assoc]
        exact (natDegree_ofNat_mul_le 2 _).trans ((natDegree_mul_le_add hM1_deg hN1_deg).trans (by omega))
      · exact (natDegree_mul_le_add hL_le (natDegree_pow_le_mul 2 hLp_le)).trans (by omega)
    have hdB1_le : (derivative B1).natDegree ≤ 3 * ℓ - 3 :=
      (natDegree_derivative_le B1).trans (by omega)
    have hW0_c : W0.coeff (2 * ℓ - 2) = 2 * (ℓ : ZMod p) ^ 2 * b ^ 2 := by
      rw [show W0 = 2 * Lp ^ 2 from rfl, coeff_ofNat_mul,
        show 2 * ℓ - 2 = 2 * (ℓ - 1) by omega, coeff_pow_of_natDegree_le hLp_le 2, hLp_coeff]
      ring
    have hdW0_c : (derivative W0).coeff (2 * ℓ - 3) =
        ((2 * ℓ - 2 : ℕ) : ZMod p) * (2 * (ℓ : ZMod p) ^ 2 * b ^ 2) := by
      rw [show 2 * ℓ - 3 = (2 * ℓ - 2) - 1 by omega, coeff_derivative_top (by omega), hW0_c]
    have hB1_c : B1.coeff (3 * ℓ - 2) = (ℓ : ZMod p) ^ 2 * b ^ 3 := by
      have hlt1 : (2 * X * Lp * (M1 + N1) + 2 * M1 * N1).natDegree < 3 * ℓ - 2 := by
        refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · rw [mul_assoc, mul_assoc]
          exact (natDegree_ofNat_mul_le 2 _).trans_lt
            ((natDegree_mul_le_add natDegree_X_le (natDegree_mul_le_add hLp_le hMN_deg)).trans_lt (by omega))
        · rw [mul_assoc]
          exact (natDegree_ofNat_mul_le 2 _).trans_lt ((natDegree_mul_le_add hM1_deg hN1_deg).trans_lt (by omega))
      rw [show B1 = (2 * X * Lp * (M1 + N1) + 2 * M1 * N1) + L * Lp ^ 2 from rfl,
        coeff_add, coeff_eq_zero_of_natDegree_lt hlt1, zero_add,
        show 3 * ℓ - 2 = ℓ + 2 * (ℓ - 1) by omega,
        coeff_mul_of_natDegree_le hL_le (natDegree_pow_le_mul 2 hLp_le),
        coeff_pow_of_natDegree_le hLp_le 2, hLp_coeff]
      ring
    have hdB1_c : (derivative B1).coeff (3 * ℓ - 3) =
        ((3 * ℓ - 2 : ℕ) : ZMod p) * ((ℓ : ZMod p) ^ 2 * b ^ 3) := by
      rw [show 3 * ℓ - 3 = (3 * ℓ - 2) - 1 by omega, coeff_derivative_top (by omega), hB1_c]
    have hterm0 : (2 * W0 * B2 * M1).coeff (6 * ℓ - 5) = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      rw [mul_assoc, mul_assoc]
      exact (natDegree_ofNat_mul_le 2 _).trans_lt
        ((natDegree_mul_le_add hW0_le2 (natDegree_mul_le_add hB2_le2 hM1_deg)).trans_lt (by omega))
    have hc := congrArg (fun q : (ZMod p)[X] => q.coeff (6 * ℓ - 5)) hD1
    rw [coeff_zero, coeff_sub, coeff_sub, coeff_add, hterm0, zero_add] at hc
    have ht1 : (3 * W0 * L * derivative B1).coeff (6 * ℓ - 5) =
        3 * (2 * (ℓ : ZMod p) ^ 2 * b ^ 2) * b *
          (((3 * ℓ - 2 : ℕ) : ZMod p) * ((ℓ : ZMod p) ^ 2 * b ^ 3)) := by
      rw [mul_assoc, mul_assoc, coeff_ofNat_mul,
        show 6 * ℓ - 5 = (2 * ℓ - 2) + (ℓ + (3 * ℓ - 3)) by omega,
        coeff_mul_of_natDegree_le hW0_le2 (natDegree_mul_le_add hL_le hdB1_le),
        coeff_mul_of_natDegree_le hL_le hdB1_le, hW0_c, hdB1_c]
      ring
    have ht2 : (3 * derivative W0 * L * B1).coeff (6 * ℓ - 5) =
        3 * (((2 * ℓ - 2 : ℕ) : ZMod p) * (2 * (ℓ : ZMod p) ^ 2 * b ^ 2)) * b *
          ((ℓ : ZMod p) ^ 2 * b ^ 3) := by
      rw [mul_assoc, mul_assoc, coeff_ofNat_mul,
        show 6 * ℓ - 5 = (2 * ℓ - 3) + (ℓ + (3 * ℓ - 2)) by omega,
        coeff_mul_of_natDegree_le hdW0_le (natDegree_mul_le_add hL_le hB1_le2),
        coeff_mul_of_natDegree_le hL_le hB1_le2, hdW0_c, hB1_c]
      ring
    have ht3 : (2 * W0 * Lp * B1).coeff (6 * ℓ - 5) =
        2 * (2 * (ℓ : ZMod p) ^ 2 * b ^ 2) * ((ℓ : ZMod p) * b) *
          ((ℓ : ZMod p) ^ 2 * b ^ 3) := by
      rw [mul_assoc, mul_assoc, coeff_ofNat_mul,
        show 6 * ℓ - 5 = (2 * ℓ - 2) + ((ℓ - 1) + (3 * ℓ - 2)) by omega,
        coeff_mul_of_natDegree_le hW0_le2 (natDegree_mul_le_add hLp_le hB1_le2),
        coeff_mul_of_natDegree_le hLp_le hB1_le2, hW0_c, hLp_coeff, hB1_c]
      ring
    rw [ht1, ht2, ht3,
      show ((3 * ℓ - 2 : ℕ) : ZMod p) = 3 * (ℓ : ZMod p) - 2 by rw [Nat.cast_sub (by omega)]; push_cast; rfl,
      show ((2 * ℓ - 2 : ℕ) : ZMod p) = 2 * (ℓ : ZMod p) - 2 by rw [Nat.cast_sub (by omega)]; push_cast; rfl] at hc
    have hkill : (2 : ZMod p) * (ℓ : ZMod p) ^ 5 * b ^ 6 = 0 := by linear_combination hc
    exact mul_ne_zero (mul_ne_zero (natCast_ne_zero_of_lt (n := 2) (by omega) (by omega))
      (pow_ne_zero 5 (natCast_ne_zero_of_lt (by omega) (by omega)))) (pow_ne_zero 6 hb_ne) hkill
  · have hdW0 : derivative W0 = 4 * Lp * Lpp := by
      simp only [W0, derivative_mul, derivative_pow, derivative_ofNat, Nat.cast_ofNat, map_ofNat]
      norm_num; ring
    have hdB2 : derivative B2 = 2 * Lp ^ 2 + 4 * X * Lp * Lpp + 2 * Lpp * (M1 + N1) +
        2 * Lp * (2 * M1p - 3 * Lp) := by
      simp only [B2, N1, derivative_add, derivative_sub, derivative_mul, derivative_pow,
        derivative_X, derivative_ofNat, Nat.cast_ofNat, map_ofNat]
      norm_num; ring
    have hD2_simp : 4 * Lp ^ 2 * (Lp ^ 2 * (M1 + 9 * L - X * Lp) - 9 * L ^ 2 * Lpp) = 0 := by
      linear_combination hD2 - 3 * W0 * L * hdB2 + 3 * L * B2 * hdW0 - 24 * L * Lp ^ 2 * hrel2
    have hD2_eq : Lp ^ 2 * (M1 + 9 * L - X * Lp) - 9 * L ^ 2 * Lpp = 0 :=
      (mul_eq_zero.mp hD2_simp).resolve_left (mul_ne_zero h4_ne (pow_ne_zero 2 hLp_ne))
    have hM1p_coeff : M1p.coeff (ℓ - 1) = (ℓ : ZMod p) * m0 := coeff_derivative_top hℓ1
    have hN1_coeff : N1.coeff ℓ = m0 - 3 * b := by
      rw [show N1 = M1 - 3 * L from rfl, coeff_sub, coeff_ofNat_mul]
    have hr2 := congrArg (fun q : (ZMod p)[X] => q.coeff (2 * ℓ - 2)) hrel2
    rw [coeff_zero, coeff_sub, coeff_sub] at hr2
    have hrel_m0 : (ℓ : ZMod p) * b * (m0 + ((ℓ : ZMod p) - 3) * b) = 0 := by
      have ht1 : (Lp * M1p).coeff (2 * ℓ - 2) = ((ℓ : ZMod p) * b) * ((ℓ : ZMod p) * m0) := by
        rw [show 2 * ℓ - 2 = (ℓ - 1) + (ℓ - 1) by omega,
          coeff_mul_of_natDegree_le hLp_le hM1p_deg, hLp_coeff, hM1p_coeff]
      have ht3 : (2 * Lp ^ 2).coeff (2 * ℓ - 2) = 2 * ((ℓ : ZMod p) * b) ^ 2 := by
        rw [coeff_ofNat_mul, show 2 * ℓ - 2 = 2 * (ℓ - 1) by omega,
          coeff_pow_of_natDegree_le hLp_le 2, hLp_coeff]
      have ht2 : (Lpp * N1).coeff (2 * ℓ - 2) =
          (ℓ : ZMod p) * ((ℓ : ZMod p) - 1) * b * (m0 - 3 * b) := by
        by_cases hℓ2 : 2 ≤ ℓ
        · have hLpp_c : Lpp.coeff (ℓ - 2) = (ℓ : ZMod p) * ((ℓ : ZMod p) - 1) * b := by
            rw [show ℓ - 2 = (ℓ - 1) - 1 by omega, coeff_derivative_top (by omega), hLp_coeff,
              Nat.cast_sub hℓ1, Nat.cast_one]
            ring
          rw [show 2 * ℓ - 2 = (ℓ - 2) + ℓ by omega,
            coeff_mul_of_natDegree_le hLpp_deg hN1_deg, hLpp_c, hN1_coeff]
        · have hℓ1' : ℓ = 1 := by omega
          subst hℓ1'
          have hLpp0 : Lpp = 0 := by
            rw [show Lpp = derivative Lp from rfl,
              eq_C_of_natDegree_eq_zero (show Lp.natDegree = 0 by omega), derivative_C]
          simp [hLpp0]
      rw [ht1, ht2, ht3] at hr2
      linear_combination hr2
    have hm0 : m0 = (3 - (ℓ : ZMod p)) * b := by
      have hnz := mul_ne_zero (natCast_ne_zero_of_lt (n := ℓ) (by omega) (by omega)) hb_ne
      have := (mul_eq_zero.mp hrel_m0).resolve_left hnz
      linear_combination this
    have hd2c := congrArg (fun q : (ZMod p)[X] => q.coeff (3 * ℓ - 2)) hD2_eq
    rw [coeff_zero, coeff_sub] at hd2c
    have hM9_deg : (M1 + 9 * L - X * Lp).natDegree ≤ ℓ := by
      refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le hM1_deg ((natDegree_ofNat_mul_le 9 L).trans hL_le))) ?_)
      have hXLp : (X * Lp).natDegree ≤ 1 + (ℓ - 1) := natDegree_mul_le_add natDegree_X_le hLp_le
      omega
    have hM9_c : (M1 + 9 * L - X * Lp).coeff ℓ = m0 + 9 * b - (ℓ : ZMod p) * b := by
      have hXLp_c : (X * Lp).coeff ℓ = (ℓ : ZMod p) * b := by
        have h1 : (X * Lp).coeff (1 + (ℓ - 1)) = (ℓ : ZMod p) * b := by
          rw [coeff_mul_of_natDegree_le natDegree_X_le hLp_le, coeff_X_one, one_mul, hLp_coeff]
        rwa [show 1 + (ℓ - 1) = ℓ by omega] at h1
      rw [coeff_sub, coeff_add, coeff_ofNat_mul, hXLp_c]
    have ht1 : (Lp ^ 2 * (M1 + 9 * L - X * Lp)).coeff (3 * ℓ - 2) =
        ((ℓ : ZMod p) * b) ^ 2 * (m0 + 9 * b - (ℓ : ZMod p) * b) := by
      rw [show 3 * ℓ - 2 = 2 * (ℓ - 1) + ℓ by omega,
        coeff_mul_of_natDegree_le (natDegree_pow_le_mul 2 hLp_le) hM9_deg,
        coeff_pow_of_natDegree_le hLp_le 2, hLp_coeff, hM9_c]
    have ht2 : (9 * L ^ 2 * Lpp).coeff (3 * ℓ - 2) =
        9 * b ^ 2 * ((ℓ : ZMod p) * ((ℓ : ZMod p) - 1) * b) := by
      rw [mul_assoc, coeff_ofNat_mul]
      by_cases hℓ2 : 2 ≤ ℓ
      · have hLpp_c : Lpp.coeff (ℓ - 2) = (ℓ : ZMod p) * ((ℓ : ZMod p) - 1) * b := by
          rw [show ℓ - 2 = (ℓ - 1) - 1 by omega, coeff_derivative_top (by omega), hLp_coeff,
            Nat.cast_sub hℓ1, Nat.cast_one]
          ring
        rw [show 3 * ℓ - 2 = 2 * ℓ + (ℓ - 2) by omega,
          coeff_mul_of_natDegree_le (natDegree_pow_le_mul 2 hL_le) hLpp_deg,
          coeff_pow_of_natDegree_le hL_le 2, hLpp_c]
        ring
      · have hℓ1' : ℓ = 1 := by omega
        subst hℓ1'
        have hLpp0 : Lpp = 0 := by
          rw [show Lpp = derivative Lp from rfl,
            eq_C_of_natDegree_eq_zero (show Lp.natDegree = 0 by omega), derivative_C]
        simp [hLpp0]
    rw [ht1, ht2, hm0] at hd2c
    have hℓ12 : ℓ = 1 ∨ ℓ = 2 := by omega
    rcases hℓ12 with rfl | rfl
    · have h10 : (10 : ZMod p) * b ^ 3 = 0 := by push_cast at hd2c; linear_combination hd2c
      exact mul_ne_zero (natCast_ne_zero_of_lt (n := 10) (by omega) (by omega))
        (pow_ne_zero 3 hb_ne) h10
    · have h14 : (14 : ZMod p) * b ^ 3 = 0 := by push_cast at hd2c; linear_combination hd2c
      exact mul_ne_zero (natCast_ne_zero_of_lt (n := 14) (by omega) (by omega))
        (pow_ne_zero 3 hb_ne) h14

lemma kill_case3
    {L M1 y : (ZMod p)[X]} {ℓ : ℕ}
    (hp : 100 * ℓ + 100 ≤ p) (hℓ1 : 1 ≤ ℓ)
    (hL_deg : L.natDegree = ℓ) (hM1_deg : M1.natDegree ≤ ℓ)
    (hy_deg : 40 * ℓ + 20 < y.natDegree)
    (hode : 3 * L * derivative y = derivative L * y + M1)
    (hql : (X ^ p - X) * L * (2 * (derivative L) ^ 3 * y +
        (3 * L * derivative (derivative L) * (M1 - 3 * L) -
         3 * L * derivative L * derivative M1 + 2 * (derivative L) ^ 2 * M1)) =
      (derivative L * y + M1) * (derivative L * y + (M1 - 3 * L)) *
        (2 * (y + X) * (derivative L * y + (M1 - 3 * L)) + L * derivative L))
    (hP1_ne : 2 * (derivative L) ^ 3 * y +
        (3 * L * derivative (derivative L) * (M1 - 3 * L) -
         3 * L * derivative L * derivative M1 + 2 * (derivative L) ^ 2 * M1) ≠ 0)
    (hA3 : 2 * (2 * X * (derivative L) ^ 3 -
          (3 * L * derivative (derivative L) * (M1 - 3 * L) -
           3 * L * derivative L * derivative M1 + 2 * (derivative L) ^ 2 * M1)) *
        (2 * (derivative L) ^ 2 * (M1 - 3 * L) -
          (3 * L * derivative (derivative L) * (M1 - 3 * L) -
           3 * L * derivative L * derivative M1 + 2 * (derivative L) ^ 2 * M1)) +
        4 * (derivative L) ^ 6 * L = 0) :
    False := by
  set Lp := derivative L
  set Lpp := derivative Lp
  set M1p := derivative M1
  set N1 := M1 - 3 * L
  set R0 := 3 * L * Lpp * N1 - 3 * L * Lp * M1p + 2 * Lp ^ 2 * M1
  set P1 := 2 * Lp ^ 3 * y + R0
  have hL_ne : L ≠ 0 := by intro h; simp [h] at hL_deg; omega
  have hLp_deg : Lp.natDegree = ℓ - 1 := by
    rw [← hL_deg]; exact natDegree_derivative_eq_of_lt (by omega) (by omega)
  have hLpp_deg : Lpp.natDegree ≤ ℓ - 2 := (natDegree_derivative_le Lp).trans (by omega)
  have hM1p_deg : M1p.natDegree ≤ ℓ - 1 := (natDegree_derivative_le M1).trans (by omega)
  have hN1_deg : N1.natDegree ≤ ℓ :=
    (natDegree_sub_le _ _).trans (max_le hM1_deg ((natDegree_ofNat_mul_le 3 L).trans (by omega)))
  have hMN_deg : (M1 + N1).natDegree ≤ ℓ := (natDegree_add_le _ _).trans (max_le hM1_deg hN1_deg)
  have hL_le : L.natDegree ≤ ℓ := le_of_eq hL_deg
  have hLp_le : Lp.natDegree ≤ ℓ - 1 := le_of_eq hLp_deg
  have hR0_deg : R0.natDegree ≤ 3 * ℓ - 2 := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    · by_cases hℓ2 : 2 ≤ ℓ
      · rw [mul_assoc, mul_assoc]
        have hsub := natDegree_mul_le_add hL_le (natDegree_mul_le_add hLpp_deg hN1_deg)
        exact (natDegree_ofNat_mul_le 3 _).trans (by omega)
      · have hLpp0 : Lpp = 0 := by
          rw [show Lpp = derivative Lp from rfl,
            eq_C_of_natDegree_eq_zero (show Lp.natDegree = 0 by omega), derivative_C]
        simp [hLpp0]
    · rw [mul_assoc, mul_assoc]
      have hsub := natDegree_mul_le_add hL_le (natDegree_mul_le_add hLp_le hM1p_deg)
      exact (natDegree_ofNat_mul_le 3 _).trans (by omega)
    · rw [mul_assoc]
      have hsub := natDegree_mul_le_add (natDegree_pow_le_mul 2 hLp_le) hM1_deg
      exact (natDegree_ofNat_mul_le 2 _).trans (by omega)
  set b : ZMod p := L.coeff ℓ
  set m0 : ZMod p := M1.coeff ℓ
  have hb_ne : b ≠ 0 := by rw [show b = L.leadingCoeff by rw [leadingCoeff, hL_deg]]; exact leadingCoeff_ne_zero.mpr hL_ne
  have hLp_coeff : Lp.coeff (ℓ - 1) = (ℓ : ZMod p) * b := coeff_derivative_top hℓ1
  have hM1p_coeff : M1p.coeff (ℓ - 1) = (ℓ : ZMod p) * m0 := coeff_derivative_top hℓ1
  have hN1_coeff : N1.coeff ℓ = m0 - 3 * b := by
    rw [show N1 = M1 - 3 * L from rfl, coeff_sub, coeff_ofNat_mul]
  by_cases hℓ3 : 3 ≤ ℓ
  · have hc := congrArg (fun q : (ZMod p)[X] => q.coeff (7 * ℓ - 6)) hA3
    rw [coeff_zero, coeff_add] at hc
    have h1 : (2 * X * Lp ^ 3 - R0).natDegree ≤ 3 * ℓ - 2 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ hR0_deg)
      rw [mul_assoc]
      have hsub := natDegree_mul_le_add natDegree_X_le (natDegree_pow_le_mul 3 hLp_le)
      exact (natDegree_ofNat_mul_le 2 _).trans (by omega)
    have h2 : (2 * Lp ^ 2 * N1 - R0).natDegree ≤ 3 * ℓ - 2 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ hR0_deg)
      rw [mul_assoc]
      have hsub := natDegree_mul_le_add (natDegree_pow_le_mul 2 hLp_le) hN1_deg
      exact (natDegree_ofNat_mul_le 2 _).trans (by omega)
    have hlt : (2 * (2 * X * Lp ^ 3 - R0) * (2 * Lp ^ 2 * N1 - R0)).natDegree < 7 * ℓ - 6 := by
      rw [mul_assoc]
      exact (natDegree_ofNat_mul_le 2 _).trans_lt ((natDegree_mul_le_add h1 h2).trans_lt (by omega))
    rw [coeff_eq_zero_of_natDegree_lt hlt, zero_add, mul_assoc, coeff_ofNat_mul,
      show 7 * ℓ - 6 = 6 * (ℓ - 1) + ℓ by omega,
      coeff_mul_of_natDegree_le (natDegree_pow_le_mul 6 hLp_le) hL_le,
      coeff_pow_of_natDegree_le hLp_le 6, hLp_coeff] at hc
    have hkill : (4 : ZMod p) * (ℓ : ZMod p) ^ 6 * b ^ 7 = 0 := by linear_combination hc
    exact mul_ne_zero (mul_ne_zero (natCast_ne_zero_of_lt (n := 4) (by omega) (by omega))
      (pow_ne_zero 6 (natCast_ne_zero_of_lt (by omega) (by omega)))) (pow_ne_zero 7 hb_ne) hkill
  · set S0 := 2 * X * Lp ^ 3 + 2 * Lp ^ 2 * N1 - R0
    set W0 := 4 * Lp ^ 5
    set B2 := 2 * Lp ^ 2 * S0 + 4 * Lp ^ 4 * (M1 + N1)
    set B1 := 2 * Lp * (M1 + N1) * S0 + 4 * Lp ^ 3 * M1 * N1
    set B0 := 2 * M1 * N1 * S0
    have hcub3 : W0 * L * (X ^ p - X) = W0 * y ^ 3 + B2 * y ^ 2 + B1 * y + B0 := by
      have hF3 : 4 * Lp ^ 5 * (2 * (y + X) * (Lp * y + N1) + L * Lp) =
          2 * P1 * (2 * Lp ^ 3 * y + S0) := by
        dsimp only [P1, S0]
        linear_combination hA3
      have hmul : P1 * (W0 * L * (X ^ p - X) - (W0 * y ^ 3 + B2 * y ^ 2 + B1 * y + B0)) = 0 := by
        dsimp only [W0, B2, B1, B0]
        linear_combination 4 * Lp ^ 5 * hql + (Lp * y + M1) * (Lp * y + N1) * hF3
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hP1_ne)
    have hS0_deg : S0.natDegree ≤ 3 * ℓ - 2 := by
      refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) hR0_deg)
      · rw [mul_assoc]
        have hsub := natDegree_mul_le_add natDegree_X_le (natDegree_pow_le_mul 3 hLp_le)
        exact (natDegree_ofNat_mul_le 2 _).trans (by omega)
      · rw [mul_assoc]
        have hsub := natDegree_mul_le_add (natDegree_pow_le_mul 2 hLp_le) hN1_deg
        exact (natDegree_ofNat_mul_le 2 _).trans (by omega)
    have hW0_deg : W0.natDegree ≤ 5 * (ℓ - 1) :=
      (natDegree_ofNat_mul_le 4 _).trans (natDegree_pow_le_mul 5 hLp_le)
    have hB2_deg : B2.natDegree ≤ 5 * ℓ - 4 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [mul_assoc]
        have hsub := natDegree_mul_le_add (natDegree_pow_le_mul 2 hLp_le) hS0_deg
        exact (natDegree_ofNat_mul_le 2 _).trans (by omega)
      · rw [mul_assoc]
        have hsub := natDegree_mul_le_add (natDegree_pow_le_mul 4 hLp_le) hMN_deg
        exact (natDegree_ofNat_mul_le 4 _).trans (by omega)
    have hB1_deg : B1.natDegree ≤ 5 * ℓ - 3 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [mul_assoc, mul_assoc]
        have hsub := natDegree_mul_le_add hLp_le (natDegree_mul_le_add hMN_deg hS0_deg)
        exact (natDegree_ofNat_mul_le 2 _).trans (by omega)
      · rw [mul_assoc, mul_assoc]
        have hsub := natDegree_mul_le_add (natDegree_pow_le_mul 3 hLp_le) (natDegree_mul_le_add hM1_deg hN1_deg)
        exact (natDegree_ofNat_mul_le 4 _).trans (by omega)
    have hB0_deg : B0.natDegree ≤ 5 * ℓ - 2 := by
      dsimp only [B0]
      rw [mul_assoc, mul_assoc]
      have hsub := natDegree_mul_le_add hM1_deg (natDegree_mul_le_add hN1_deg hS0_deg)
      exact (natDegree_ofNat_mul_le 2 _).trans (by omega)
    obtain ⟨hD2, hD1, _⟩ := cubic_to_quad_zero (K := 6 * ℓ)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hode hcub3
    have hℓ12 : ℓ = 1 ∨ ℓ = 2 := by omega
    rcases hℓ12 with rfl | rfl
    · -- ℓ = 1
      have hLp_eq : Lp = C b := by
        have := eq_C_of_natDegree_eq_zero (show Lp.natDegree = 0 by omega)
        rw [this, show Lp.coeff 0 = b by simpa using hLp_coeff]
      have hLpp0 : Lpp = 0 := by rw [show Lpp = derivative Lp from rfl, hLp_eq, derivative_C]
      have hM1p_eq : M1p = C m0 := by
        have := eq_C_of_natDegree_eq_zero (show M1p.natDegree = 0 by omega)
        rw [this, show M1p.coeff 0 = m0 by simpa using hM1p_coeff]
      have hR0_c : R0.coeff 1 = -b ^ 2 * m0 := by
        have : R0 = C (-3 * b * m0) * L + C (2 * b ^ 2) * M1 := by
          simp only [R0, hLpp0, hLp_eq, hM1p_eq, map_mul, map_neg, map_pow, map_ofNat]; ring
        rw [this, coeff_add, coeff_C_mul, coeff_C_mul]; ring
      have hA3c := congrArg (fun q : (ZMod p)[X] => q.coeff 2) hA3
      rw [coeff_zero, coeff_add] at hA3c
      have h4Lp6L_lt : (4 * Lp ^ 6 * L).natDegree < 2 := by
        rw [mul_assoc]
        exact (natDegree_ofNat_mul_le 4 _).trans_lt
          ((natDegree_mul_le_add (natDegree_pow_le_mul 6 hLp_le) hL_le).trans_lt (by omega))
      rw [coeff_eq_zero_of_natDegree_lt h4Lp6L_lt, add_zero] at hA3c
      have hF1_deg : (2 * X * Lp ^ 3 - R0).natDegree ≤ 1 := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ (by omega))
        rw [mul_assoc]
        exact (natDegree_ofNat_mul_le 2 _).trans
          ((natDegree_mul_le_add natDegree_X_le (natDegree_pow_le_mul 3 hLp_le)).trans (by omega))
      have hF2_deg : (2 * Lp ^ 2 * N1 - R0).natDegree ≤ 1 := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ (by omega))
        rw [mul_assoc]
        exact (natDegree_ofNat_mul_le 2 _).trans
          ((natDegree_mul_le_add (natDegree_pow_le_mul 2 hLp_le) hN1_deg).trans (by omega))
      have hF1_c : (2 * X * Lp ^ 3 - R0).coeff 1 = 2 * b ^ 3 + b ^ 2 * m0 := by
        rw [coeff_sub, hR0_c, show 2 * X * Lp ^ 3 = C (2 * b ^ 3) * X by
          rw [hLp_eq]; simp only [map_mul, map_pow, map_ofNat]; ring,
          coeff_C_mul, coeff_X_one, mul_one]; ring
      have hF2_c : (2 * Lp ^ 2 * N1 - R0).coeff 1 = 3 * b ^ 2 * m0 - 6 * b ^ 3 := by
        rw [coeff_sub, hR0_c, show 2 * Lp ^ 2 * N1 = C (2 * b ^ 2) * N1 by
          rw [hLp_eq]; simp only [map_mul, map_pow, map_ofNat], coeff_C_mul, hN1_coeff]; ring
      have hA3_mul : (2 * (2 * X * Lp ^ 3 - R0) * (2 * Lp ^ 2 * N1 - R0)).coeff 2 =
          2 * ((2 * b ^ 3 + b ^ 2 * m0) * (3 * b ^ 2 * m0 - 6 * b ^ 3)) := by
        rw [mul_assoc, coeff_ofNat_mul]
        have hm := coeff_mul_of_natDegree_le hF1_deg hF2_deg
        rw [hF1_c, hF2_c] at hm
        exact congrArg (2 * ·) hm
      rw [hA3_mul] at hA3c
      have hW0_eq : W0 = C (4 * b ^ 5) := by simp only [W0, hLp_eq, map_mul, map_pow, map_ofNat]
      have hdW0_0 : derivative W0 = 0 := by rw [hW0_eq, derivative_C]
      have hS0_c : S0.coeff 1 = 3 * b ^ 2 * m0 - 4 * b ^ 3 := by
        rw [show S0 = (2 * X * Lp ^ 3 - R0) + 2 * Lp ^ 2 * N1 by ring, coeff_add, hF1_c,
          show 2 * Lp ^ 2 * N1 = C (2 * b ^ 2) * N1 by rw [hLp_eq]; simp only [map_mul, map_pow, map_ofNat],
          coeff_C_mul, hN1_coeff]; ring
      have hB2_c : B2.coeff 1 = b ^ 4 * (14 * m0 - 20 * b) := by
        rw [show B2 = C (2 * b ^ 2) * S0 + C (4 * b ^ 4) * (M1 + N1) by
          simp only [B2, hLp_eq, map_mul, map_pow, map_ofNat],
          coeff_add, coeff_C_mul, coeff_C_mul, hS0_c, coeff_add, hN1_coeff]; ring
      have hD2c := congrArg (fun q : (ZMod p)[X] => q.coeff 1) hD2
      rw [hdW0_0, show 3 * (0 : (ZMod p)[X]) * L * B2 = 0 by ring, sub_zero] at hD2c
      simp only [coeff_zero, coeff_sub, coeff_add] at hD2c
      have hdB2_0 : (derivative B2).natDegree = 0 := by have := natDegree_derivative_le B2; omega
      have hdB2_c : (derivative B2).coeff 0 = b ^ 4 * (14 * m0 - 20 * b) := by
        have := coeff_derivative_top (p := p) (P := B2) (m := 1) le_rfl
        simpa [hB2_c] using this
      have hL_dB2_c : (L * derivative B2).coeff 1 = b * (b ^ 4 * (14 * m0 - 20 * b)) := by
        have hm := coeff_mul_of_natDegree_le hL_le (le_of_eq hdB2_0)
        rw [hdB2_c] at hm; exact hm
      rw [show 3 * W0 ^ 2 * M1 = C (48 * b ^ 10) * M1 by rw [hW0_eq]; simp only [map_mul, map_pow, map_ofNat]; ring,
        show 3 * W0 * L * derivative B2 = C (12 * b ^ 5) * (L * derivative B2) by rw [hW0_eq]; simp only [map_mul, map_ofNat]; ring,
        show W0 * Lp * B2 = C (4 * b ^ 6) * B2 by rw [hW0_eq, hLp_eq]; simp only [map_mul, map_pow, map_ofNat]; ring,
        coeff_C_mul, coeff_C_mul, coeff_C_mul, hL_dB2_c, hB2_c] at hD2c
      have hm0_eq_b : m0 = b := by
        have h160 : (160 : ZMod p) * b ^ 10 * (m0 - b) = 0 := by linear_combination hD2c
        have hnz := mul_ne_zero (natCast_ne_zero_of_lt (n := 160) (by omega) (by omega)) (pow_ne_zero 10 hb_ne)
        exact sub_eq_zero.mp ((mul_eq_zero.mp h160).resolve_left hnz)
      rw [hm0_eq_b] at hA3c
      have h18 : (18 : ZMod p) * b ^ 6 = 0 := by linear_combination -hA3c
      exact mul_ne_zero (natCast_ne_zero_of_lt (n := 18) (by omega) (by omega)) (pow_ne_zero 6 hb_ne) h18
    · -- ℓ = 2
      have hLp_c1 : Lp.coeff 1 = 2 * b := by simpa using hLp_coeff
      have hLpp_c0 : Lpp.coeff 0 = 2 * b := by
        have := coeff_derivative_top (p := p) (P := Lp) (m := 1) le_rfl
        simpa [hLp_c1] using this
      have hM1p_c1 : M1p.coeff 1 = 2 * m0 := by simpa using hM1p_coeff
      have hR0_c4 : R0.coeff 4 = b ^ 2 * (2 * m0 - 18 * b) := by
        simp only [R0, coeff_add, coeff_sub]
        have t1 : (3 * L * Lpp * N1).coeff 4 = 3 * b * (2 * b) * (m0 - 3 * b) := by
          rw [mul_assoc, mul_assoc, coeff_ofNat_mul]
          have hm1 := coeff_mul_of_natDegree_le hL_le (natDegree_mul_le_add hLpp_deg hN1_deg)
          have hm2 := coeff_mul_of_natDegree_le hLpp_deg hN1_deg
          rw [hm1, hm2, hLpp_c0, hN1_coeff]; ring
        have t2 : (3 * L * Lp * M1p).coeff 4 = 3 * b * (2 * b) * (2 * m0) := by
          rw [mul_assoc, mul_assoc, coeff_ofNat_mul]
          have hm1 := coeff_mul_of_natDegree_le hL_le (natDegree_mul_le_add hLp_le hM1p_deg)
          have hm2 := coeff_mul_of_natDegree_le hLp_le hM1p_deg
          rw [hm1, hm2, hLp_c1, hM1p_c1]; ring
        have t3 : (2 * Lp ^ 2 * M1).coeff 4 = 2 * (2 * b) ^ 2 * m0 := by
          rw [mul_assoc, coeff_ofNat_mul]
          have hm1 := coeff_mul_of_natDegree_le (natDegree_pow_le_mul 2 hLp_le) hM1_deg
          have hm2 := coeff_pow_of_natDegree_le hLp_le 2
          rw [hm1, hm2, hLp_c1]; ring
        rw [t1, t2, t3]; ring
      have hS0_c4 : S0.coeff 4 = b ^ 2 * (6 * m0 + 10 * b) := by
        simp only [S0, coeff_sub, coeff_add, hR0_c4]
        have t1 : (2 * X * Lp ^ 3).coeff 4 = 2 * (2 * b) ^ 3 := by
          rw [mul_assoc, coeff_ofNat_mul]
          have hm1 := coeff_mul_of_natDegree_le natDegree_X_le (natDegree_pow_le_mul 3 hLp_le)
          have hm2 := coeff_pow_of_natDegree_le hLp_le 3
          rw [hm1, coeff_X_one, one_mul, hm2, hLp_c1]
        have t2 : (2 * Lp ^ 2 * N1).coeff 4 = 2 * (2 * b) ^ 2 * (m0 - 3 * b) := by
          rw [mul_assoc, coeff_ofNat_mul]
          have hm1 := coeff_mul_of_natDegree_le (natDegree_pow_le_mul 2 hLp_le) hN1_deg
          have hm2 := coeff_pow_of_natDegree_le hLp_le 2
          rw [hm1, hm2, hLp_c1, hN1_coeff]; ring
        rw [t1, t2]; ring
      have hW0_c5 : W0.coeff 5 = 128 * b ^ 5 := by
        rw [show W0 = 4 * Lp ^ 5 from rfl, coeff_ofNat_mul]
        have hm := coeff_pow_of_natDegree_le hLp_le 5
        rw [hm, hLp_c1]; ring
      have hdW0_deg : (derivative W0).natDegree ≤ 4 := (natDegree_derivative_le W0).trans (by omega)
      have hdW0_c4 : (derivative W0).coeff 4 = 640 * b ^ 5 := by
        have := coeff_derivative_top (p := p) (P := W0) (m := 5) (by omega)
        rw [hW0_c5] at this
        simpa using this.trans (by ring)
      have hB2_c6 : B2.coeff 6 = b ^ 4 * (176 * m0 - 112 * b) := by
        simp only [B2, coeff_add]
        have t1 : (2 * Lp ^ 2 * S0).coeff 6 = 2 * (2 * b) ^ 2 * (b ^ 2 * (6 * m0 + 10 * b)) := by
          rw [mul_assoc, coeff_ofNat_mul]
          have hm1 := coeff_mul_of_natDegree_le (natDegree_pow_le_mul 2 hLp_le) (show S0.natDegree ≤ 4 by omega)
          have hm2 := coeff_pow_of_natDegree_le hLp_le 2
          rw [hm1, hm2, hLp_c1, hS0_c4]; ring
        have t2 : (4 * Lp ^ 4 * (M1 + N1)).coeff 6 = 4 * (2 * b) ^ 4 * (2 * m0 - 3 * b) := by
          rw [mul_assoc, coeff_ofNat_mul]
          have hm1 := coeff_mul_of_natDegree_le (natDegree_pow_le_mul 4 hLp_le) hMN_deg
          have hm2 := coeff_pow_of_natDegree_le hLp_le 4
          rw [hm1, hm2, hLp_c1, coeff_add, hN1_coeff]; ring
        rw [t1, t2]; ring
      have hdB2_deg : (derivative B2).natDegree ≤ 5 := (natDegree_derivative_le B2).trans (by omega)
      have hdB2_c5 : (derivative B2).coeff 5 = 6 * (b ^ 4 * (176 * m0 - 112 * b)) := by
        have := coeff_derivative_top (p := p) (P := B2) (m := 6) (by omega)
        simpa [hB2_c6] using this
      have hB1_c7 : B1.coeff 7 = 4 * b ^ 3 * (20 * m0 ^ 2 - 22 * m0 * b - 30 * b ^ 2) := by
        simp only [B1, coeff_add]
        have t1 : (2 * Lp * (M1 + N1) * S0).coeff 7 =
            2 * (2 * b) * (2 * m0 - 3 * b) * (b ^ 2 * (6 * m0 + 10 * b)) := by
          rw [mul_assoc, mul_assoc, coeff_ofNat_mul]
          have hm1 := coeff_mul_of_natDegree_le hLp_le (natDegree_mul_le_add hMN_deg (show S0.natDegree ≤ 4 by omega))
          have hm2 := coeff_mul_of_natDegree_le hMN_deg (show S0.natDegree ≤ 4 by omega)
          rw [hm1, hm2, hLp_c1, coeff_add, hN1_coeff, hS0_c4]; ring
        have t2 : (4 * Lp ^ 3 * M1 * N1).coeff 7 = 4 * (2 * b) ^ 3 * m0 * (m0 - 3 * b) := by
          rw [mul_assoc, mul_assoc, coeff_ofNat_mul]
          have hm1 := coeff_mul_of_natDegree_le (natDegree_pow_le_mul 3 hLp_le) (natDegree_mul_le_add hM1_deg hN1_deg)
          have hm2 := coeff_mul_of_natDegree_le hM1_deg hN1_deg
          have hm3 := coeff_pow_of_natDegree_le hLp_le 3
          rw [hm1, hm2, hm3, hLp_c1, hN1_coeff]; ring
        rw [t1, t2]; ring
      have hdB1_deg : (derivative B1).natDegree ≤ 6 := (natDegree_derivative_le B1).trans (by omega)
      have hdB1_c6 : (derivative B1).coeff 6 = 7 * (4 * b ^ 3 * (20 * m0 ^ 2 - 22 * m0 * b - 30 * b ^ 2)) := by
        have := coeff_derivative_top (p := p) (P := B1) (m := 7) (by omega)
        simpa [hB1_c7] using this
      have hD2c := congrArg (fun q : (ZMod p)[X] => q.coeff 12) hD2
      rw [coeff_zero, coeff_sub, coeff_sub, coeff_add] at hD2c
      have d2_1 : (3 * W0 ^ 2 * M1).coeff 12 = 3 * (128 * b ^ 5) ^ 2 * m0 := by
        rw [mul_assoc, coeff_ofNat_mul]
        have hm1 := coeff_mul_of_natDegree_le (natDegree_pow_le_mul 2 hW0_deg) hM1_deg
        have hm2 := coeff_pow_of_natDegree_le hW0_deg 2
        rw [hm1, hm2, hW0_c5]; ring
      have d2_2 : (3 * W0 * L * derivative B2).coeff 12 =
          3 * (128 * b ^ 5) * b * (6 * (b ^ 4 * (176 * m0 - 112 * b))) := by
        rw [mul_assoc, mul_assoc, coeff_ofNat_mul]
        have hm1 := coeff_mul_of_natDegree_le hW0_deg (natDegree_mul_le_add hL_le hdB2_deg)
        have hm2 := coeff_mul_of_natDegree_le hL_le hdB2_deg
        rw [hm1, hm2, hW0_c5, hdB2_c5]; ring
      have d2_3 : (3 * derivative W0 * L * B2).coeff 12 =
          3 * (640 * b ^ 5) * b * (b ^ 4 * (176 * m0 - 112 * b)) := by
        rw [mul_assoc, mul_assoc, coeff_ofNat_mul]
        have hm1 := coeff_mul_of_natDegree_le hdW0_deg (natDegree_mul_le_add hL_le hB2_deg)
        have hm2 := coeff_mul_of_natDegree_le hL_le hB2_deg
        rw [hm1, hm2, hdW0_c4, hB2_c6]; ring
      have d2_4 : (W0 * Lp * B2).coeff 12 =
          (128 * b ^ 5) * (2 * b) * (b ^ 4 * (176 * m0 - 112 * b)) := by
        rw [mul_assoc]
        have hm1 := coeff_mul_of_natDegree_le hW0_deg (natDegree_mul_le_add hLp_le hB2_deg)
        have hm2 := coeff_mul_of_natDegree_le hLp_le hB2_deg
        rw [hm1, hm2, hW0_c5, hLp_c1, hB2_c6]; ring
      rw [d2_1, d2_2, d2_3, d2_4] at hD2c
      have h5m0 : 5 * m0 = b := by
        have h14336 : (2 : ZMod p) ^ 11 * (7 : ZMod p) * b ^ 10 * (5 * m0 - b) = 0 := by
          linear_combination hD2c
        have hnz := mul_ne_zero (mul_ne_zero
          (pow_ne_zero 11 (natCast_ne_zero_of_lt (n := 2) (by omega) (by omega)))
          (natCast_ne_zero_of_lt (n := 7) (by omega) (by omega))) (pow_ne_zero 10 hb_ne)
        exact sub_eq_zero.mp ((mul_eq_zero.mp h14336).resolve_left hnz)
      have hD1c := congrArg (fun q : (ZMod p)[X] => q.coeff 13) hD1
      rw [coeff_zero, coeff_sub, coeff_sub, coeff_add] at hD1c
      have d1_1 : (2 * W0 * B2 * M1).coeff 13 =
          2 * (128 * b ^ 5) * (b ^ 4 * (176 * m0 - 112 * b)) * m0 := by
        rw [mul_assoc, mul_assoc, coeff_ofNat_mul]
        have hm1 := coeff_mul_of_natDegree_le hW0_deg (natDegree_mul_le_add hB2_deg hM1_deg)
        have hm2 := coeff_mul_of_natDegree_le hB2_deg hM1_deg
        rw [hm1, hm2, hW0_c5, hB2_c6]; ring
      have d1_2 : (3 * W0 * L * derivative B1).coeff 13 =
          3 * (128 * b ^ 5) * b * (7 * (4 * b ^ 3 * (20 * m0 ^ 2 - 22 * m0 * b - 30 * b ^ 2))) := by
        rw [mul_assoc, mul_assoc, coeff_ofNat_mul]
        have hm1 := coeff_mul_of_natDegree_le hW0_deg (natDegree_mul_le_add hL_le hdB1_deg)
        have hm2 := coeff_mul_of_natDegree_le hL_le hdB1_deg
        rw [hm1, hm2, hW0_c5, hdB1_c6]; ring
      have d1_3 : (3 * derivative W0 * L * B1).coeff 13 =
          3 * (640 * b ^ 5) * b * (4 * b ^ 3 * (20 * m0 ^ 2 - 22 * m0 * b - 30 * b ^ 2)) := by
        rw [mul_assoc, mul_assoc, coeff_ofNat_mul]
        have hm1 := coeff_mul_of_natDegree_le hdW0_deg (natDegree_mul_le_add hL_le hB1_deg)
        have hm2 := coeff_mul_of_natDegree_le hL_le hB1_deg
        rw [hm1, hm2, hdW0_c4, hB1_c7]; ring
      have d1_4 : (2 * W0 * Lp * B1).coeff 13 =
          2 * (128 * b ^ 5) * (2 * b) * (4 * b ^ 3 * (20 * m0 ^ 2 - 22 * m0 * b - 30 * b ^ 2)) := by
        rw [mul_assoc, mul_assoc, coeff_ofNat_mul]
        have hm1 := coeff_mul_of_natDegree_le hW0_deg (natDegree_mul_le_add hLp_le hB1_deg)
        have hm2 := coeff_mul_of_natDegree_le hLp_le hB1_deg
        rw [hm1, hm2, hW0_c5, hLp_c1, hB1_c7]; ring
      rw [d1_1, d1_2, d1_3, d1_4] at hD1c
      have hkill : (2 : ZMod p) ^ 13 * (9 : ZMod p) * (13 : ZMod p) * b ^ 11 = 0 := by
        linear_combination -25 * hD1c + 2048 * b ^ 9 * (32 * (5 * m0 + b) - 125 * b) * h5m0
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero 13 (natCast_ne_zero_of_lt (n := 2) (by omega) (by omega)))
        (natCast_ne_zero_of_lt (n := 9) (by omega) (by omega)))
        (natCast_ne_zero_of_lt (n := 13) (by omega) (by omega)))
        (pow_ne_zero 11 hb_ne) hkill

lemma kill_all_cases
    {L M1 y : (ZMod p)[X]} {ℓ : ℕ}
    (hp : 100 * ℓ + 100 ≤ p) (hℓ1 : 1 ≤ ℓ)
    (hL_deg : L.natDegree = ℓ) (hM1_deg : M1.natDegree ≤ ℓ)
    (hy_deg : 40 * ℓ + 20 < y.natDegree) (hy_p : y.natDegree < p)
    (hode : 3 * L * derivative y = derivative L * y + M1)
    (hql : (X ^ p - X) * L * (2 * (derivative L) ^ 3 * y +
        (3 * L * derivative (derivative L) * (M1 - 3 * L) -
         3 * L * derivative L * derivative M1 + 2 * (derivative L) ^ 2 * M1)) =
      (derivative L * y + M1) * (derivative L * y + (M1 - 3 * L)) *
        (2 * (y + X) * (derivative L * y + (M1 - 3 * L)) + L * derivative L)) :
    False := by
  set Lp := derivative L
  set Lpp := derivative Lp
  set M1p := derivative M1
  set N1 := M1 - 3 * L
  set R0 := 3 * L * Lpp * N1 - 3 * L * Lp * M1p + 2 * Lp ^ 2 * M1
  set P1 := 2 * Lp ^ 3 * y + R0
  set A1 := 2 * Lp ^ 2 * M1 - R0
  set A2 := 2 * Lp ^ 2 * N1 - R0
  set A3 := 2 * (2 * X * Lp ^ 3 - R0) * (2 * Lp ^ 2 * N1 - R0) + 4 * Lp ^ 6 * L
  have hLp_deg : Lp.natDegree = ℓ - 1 := by
    rw [← hL_deg]; exact natDegree_derivative_eq_of_lt (by omega) (by omega)
  have hLp_ne : Lp ≠ 0 := derivative_ne_zero_of_lt (by omega) (by omega)
  have hLpp_deg : Lpp.natDegree ≤ ℓ - 2 := (natDegree_derivative_le Lp).trans (by omega)
  have hM1p_deg : M1p.natDegree ≤ ℓ - 1 := (natDegree_derivative_le M1).trans (by omega)
  have hN1_deg : N1.natDegree ≤ ℓ :=
    (natDegree_sub_le _ _).trans (max_le hM1_deg ((natDegree_ofNat_mul_le 3 L).trans (by omega)))
  have hL_le : L.natDegree ≤ ℓ := le_of_eq hL_deg
  have hLp_le : Lp.natDegree ≤ ℓ - 1 := le_of_eq hLp_deg
  have hR0_deg : R0.natDegree ≤ 3 * ℓ - 2 := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    · by_cases hℓ2 : 2 ≤ ℓ
      · rw [mul_assoc, mul_assoc]
        have hsub := natDegree_mul_le_add hL_le (natDegree_mul_le_add hLpp_deg hN1_deg)
        exact (natDegree_ofNat_mul_le 3 _).trans (by omega)
      · have hLpp0 : Lpp = 0 := by
          rw [show Lpp = derivative Lp from rfl,
            eq_C_of_natDegree_eq_zero (show Lp.natDegree = 0 by omega), derivative_C]
        simp [hLpp0]
    · rw [mul_assoc, mul_assoc]
      have hsub := natDegree_mul_le_add hL_le (natDegree_mul_le_add hLp_le hM1p_deg)
      exact (natDegree_ofNat_mul_le 3 _).trans (by omega)
    · rw [mul_assoc]
      have hsub := natDegree_mul_le_add (natDegree_pow_le_mul 2 hLp_le) hM1_deg
      exact (natDegree_ofNat_mul_le 2 _).trans (by omega)
  have h2Lp3y_deg : (2 * Lp ^ 3 * y).natDegree = 3 * (ℓ - 1) + y.natDegree := by
    have h2ne : (2 : (ZMod p)[X]) ≠ 0 := natCast_poly_ne_zero_of_lt (n := 2) (by omega) (by omega)
    have h2deg : (2 : (ZMod p)[X]).natDegree = 0 := by rw [ofNat_eq_C]; exact natDegree_C _
    have hy_ne : y ≠ 0 := by intro h; simp [h] at hy_deg
    have hLp3_ne : Lp ^ 3 ≠ 0 := pow_ne_zero 3 hLp_ne
    rw [natDegree_mul (mul_ne_zero h2ne hLp3_ne) hy_ne, natDegree_mul h2ne hLp3_ne, h2deg, zero_add,
      natDegree_pow, hLp_deg]
  have hP1_deg : P1.natDegree = 3 * (ℓ - 1) + y.natDegree := by
    have hlt : R0.natDegree < (2 * Lp ^ 3 * y).natDegree := by omega
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, h2Lp3y_deg]
  have hP1_ne : P1 ≠ 0 := by intro h; rw [h, natDegree_zero] at hP1_deg; omega
  have hP1_dvd : P1 ∣ A1 * A2 * A3 := by
    have hF1 : 2 * Lp ^ 2 * (Lp * y + M1) = P1 + A1 := by ring
    have hF2 : 2 * Lp ^ 2 * (Lp * y + N1) = P1 + A2 := by ring
    have hF3 : 4 * Lp ^ 5 * (2 * (y + X) * (Lp * y + N1) + L * Lp) =
        2 * P1 * (2 * Lp ^ 3 * y + 2 * X * Lp ^ 3 + 2 * Lp ^ 2 * N1 - R0) + A3 := by ring
    have hprod : 16 * Lp ^ 9 * ((X ^ p - X) * L * P1) =
        (P1 + A1) * (P1 + A2) *
          (2 * P1 * (2 * Lp ^ 3 * y + 2 * X * Lp ^ 3 + 2 * Lp ^ 2 * N1 - R0) + A3) := by
      calc 16 * Lp ^ 9 * ((X ^ p - X) * L * P1)
          = (2 * Lp ^ 2) * (2 * Lp ^ 2) * (4 * Lp ^ 5) *
              ((Lp * y + M1) * (Lp * y + N1) * (2 * (y + X) * (Lp * y + N1) + L * Lp)) := by
            rw [← hql]; ring
        _ = (2 * Lp ^ 2 * (Lp * y + M1)) * (2 * Lp ^ 2 * (Lp * y + N1)) *
              (4 * Lp ^ 5 * (2 * (y + X) * (Lp * y + N1) + L * Lp)) := by ring
        _ = _ := by rw [hF1, hF2, hF3]
    set S3 := 2 * (2 * Lp ^ 3 * y + 2 * X * Lp ^ 3 + 2 * Lp ^ 2 * N1 - R0)
    refine ⟨16 * Lp ^ 9 * ((X ^ p - X) * L) -
      (P1 ^ 2 * S3 + P1 * (A1 + A2) * S3 + A1 * A2 * S3 + P1 * A3 + (A1 + A2) * A3), ?_⟩
    linear_combination -hprod
  have hA1_deg : A1.natDegree ≤ 3 * ℓ - 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ hR0_deg)
    rw [mul_assoc]
    have hsub := natDegree_mul_le_add (natDegree_pow_le_mul 2 hLp_le) hM1_deg
    exact (natDegree_ofNat_mul_le 2 _).trans (by omega)
  have hA2_deg : A2.natDegree ≤ 3 * ℓ - 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ hR0_deg)
    rw [mul_assoc]
    have hsub := natDegree_mul_le_add (natDegree_pow_le_mul 2 hLp_le) hN1_deg
    exact (natDegree_ofNat_mul_le 2 _).trans (by omega)
  have hA3_deg : A3.natDegree ≤ 7 * ℓ := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · have h1 : (2 * X * Lp ^ 3 - R0).natDegree ≤ 3 * ℓ - 2 := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ hR0_deg)
        rw [mul_assoc]
        have hsub := natDegree_mul_le_add natDegree_X_le (natDegree_pow_le_mul 3 hLp_le)
        exact (natDegree_ofNat_mul_le 2 _).trans (by omega)
      rw [mul_assoc]
      exact (natDegree_ofNat_mul_le 2 _).trans ((natDegree_mul_le_add h1 hA2_deg).trans (by omega))
    · rw [mul_assoc]
      exact (natDegree_ofNat_mul_le 4 _).trans
        ((natDegree_mul_le_add (natDegree_pow_le_mul 6 hLp_le) hL_le).trans (by omega))
  have hA123_zero : A1 * A2 * A3 = 0 := by
    by_contra hne
    have hle := natDegree_le_of_dvd hP1_dvd hne
    have hdeg123 : (A1 * A2 * A3).natDegree ≤ 13 * ℓ :=
      (natDegree_mul_le_add (natDegree_mul_le_add hA1_deg hA2_deg) hA3_deg).trans (by omega)
    omega
  rcases mul_eq_zero.mp hA123_zero with h12 | hA3
  · rcases mul_eq_zero.mp h12 with hA1 | hA2
    · exact kill_case1 hp hℓ1 hL_deg hM1_deg hy_deg hy_p hode hql hA1
    · exact kill_case2 hp hℓ1 hL_deg hM1_deg hy_deg hy_p hode hql hA2
  · exact kill_case3 hp hℓ1 hL_deg hM1_deg hy_deg hode hql hP1_ne hA3

lemma derive_ql_and_kill
    {y Z Q P : (ZMod p)[X]} {d q : ℕ}
    (hp : 100 * (q + 1) + 100 ≤ p)
    (hy_deg : y.natDegree = d)
    (hd_lb : 40 * (q + 1) + 20 < d)
    (hd_p : d < p)
    (hQ_deg : Q.natDegree = q)
    (hP_deg : P.natDegree = d + 1)
    (h3d_eq : 3 * d = p + q + 1)
    (hdy1_deg : (derivative y - 1).natDegree ≤ d - 1)
    (hEq1 : (derivative y - 1) * Z = Q * (X ^ p - X))
    (hdP : derivative P = Q - 2 * y)
    (hZ_eq : Z = y ^ 2 + 2 * X * y + P)
    (hdZ : derivative Z = 2 * (y + X) * derivative y + Q) :
    False := by
  set G3 := y ^ 3 + 3 * X * y ^ 2 + 3 * y * P
  set L := G3 /ₘ (X ^ p)
  set G0 := G3 %ₘ (X ^ p)
  have hG3_split : G3 = X ^ p * L + G0 := by
    have := modByMonic_add_div G3 (X ^ p)
    linear_combination -this
  have hG0_lt_p : G0.natDegree < p := by
    have hlt := degree_modByMonic_lt G3 (monic_X_pow (R := ZMod p) p)
    by_cases hG00 : G0 = 0
    · rw [hG00, natDegree_zero]; omega
    · rw [degree_eq_natDegree hG00, degree_eq_natDegree (pow_ne_zero p X_ne_zero),
        natDegree_X_pow] at hlt
      exact Nat.cast_lt.mp hlt
  have hG3_deg : G3.natDegree = 3 * d := by
    have hy3_deg : (y ^ 3).natDegree = 3 * d := by rw [natDegree_pow, hy_deg]
    have hlt : (3 * X * y ^ 2 + 3 * y * P).natDegree < (y ^ 3).natDegree := by
      refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [mul_assoc]
        exact (natDegree_ofNat_mul_le 3 _).trans_lt
          ((natDegree_mul_le_add natDegree_X_le (natDegree_pow_le_mul 2 (le_of_eq hy_deg))).trans_lt (by omega))
      · rw [mul_assoc]
        exact (natDegree_ofNat_mul_le 3 _).trans_lt
          ((natDegree_mul_le_add (le_of_eq hy_deg) (le_of_eq hP_deg)).trans_lt (by omega))
    rw [show G3 = y ^ 3 + (3 * X * y ^ 2 + 3 * y * P) by ring,
      natDegree_add_eq_left_of_natDegree_lt hlt, hy3_deg]
  have hL_ne : L ≠ 0 := by
    intro hL0
    rw [hL0, mul_zero, zero_add] at hG3_split
    rw [hG3_split] at hG3_deg
    omega
  have hL_deg : L.natDegree = q + 1 := by
    have hXpL_deg : (X ^ p * L).natDegree = p + L.natDegree := by
      rw [natDegree_mul (pow_ne_zero p X_ne_zero) hL_ne, natDegree_X_pow]
    have hlt : G0.natDegree < (X ^ p * L).natDegree := by omega
    rw [hG3_split, natDegree_add_eq_left_of_natDegree_lt hlt, hXpL_deg] at hG3_deg
    omega
  have hdG3_1 : derivative G3 = 3 * Q * X ^ p + (3 * (2 * X + Q) * y + 3 * P - 3 * X * Q) := by
    have hd1 : derivative G3 = 3 * y ^ 2 * derivative y + 3 * y ^ 2 + 6 * X * y * derivative y +
        3 * derivative y * P + 3 * y * derivative P := by
      simp only [G3, derivative_add, derivative_mul, derivative_pow, derivative_X,
        derivative_ofNat, Nat.cast_ofNat, map_ofNat]
      norm_num; ring
    linear_combination hd1 + 3 * y * hdP + 3 * hEq1 + 3 * (1 - derivative y) * hZ_eq
  have hdG3_2 : derivative G3 = X ^ p * derivative L + derivative G0 := by
    rw [hG3_split, derivative_add, derivative_mul, derivative_X_pow_p, zero_mul, zero_add]
  have hdL_eq : derivative L = 3 * Q := by
    have hdiff : (derivative L - 3 * Q) * X ^ p =
        (3 * (2 * X + Q) * y + 3 * P - 3 * X * Q) - derivative G0 := by
      linear_combination hdG3_1 - hdG3_2
    by_contra hne
    have hLdeg : ((derivative L - 3 * Q) * X ^ p).natDegree ≥ p := by
      rw [natDegree_mul (sub_ne_zero.mpr hne) (pow_ne_zero p X_ne_zero), natDegree_X_pow]
      omega
    have hRdeg : ((3 * (2 * X + Q) * y + 3 * P - 3 * X * Q) - derivative G0).natDegree < p := by
      refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ((natDegree_derivative_le G0).trans_lt (by omega)))
      refine (natDegree_sub_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_)
      · rw [mul_assoc]
        have h2XQ : (2 * X + Q).natDegree ≤ q + 1 :=
          (natDegree_add_le _ _).trans (max_le ((natDegree_ofNat_mul_le 2 X).trans (natDegree_X_le.trans (by omega))) (by omega))
        exact (natDegree_ofNat_mul_le 3 _).trans_lt ((natDegree_mul_le_add h2XQ (le_of_eq hy_deg)).trans_lt (by omega))
      · exact (natDegree_ofNat_mul_le 3 P).trans_lt (by omega)
      · rw [mul_assoc]
        exact (natDegree_ofNat_mul_le 3 _).trans_lt ((natDegree_mul_le_add natDegree_X_le (le_of_eq hQ_deg)).trans_lt (by omega))
    rw [hdiff] at hLdeg
    omega
  have hdG0_eq : derivative G0 = 3 * (2 * X + Q) * y + 3 * P - 3 * X * Q := by
    linear_combination hdG3_1 - hdG3_2 - X ^ p * hdL_eq
  have hG0_deg : G0.natDegree ≤ d + q + 2 := by
    refine natDegree_le_of_derivative_natDegree_le hG0_lt_p ?_
    rw [hdG0_eq]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · rw [mul_assoc]
      have h2XQ : (2 * X + Q).natDegree ≤ q + 1 :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_ofNat_mul_le 2 X).trans (natDegree_X_le.trans (by omega))) (by omega))
      exact (natDegree_ofNat_mul_le 3 _).trans ((natDegree_mul_le_add h2XQ (le_of_eq hy_deg)).trans (by omega))
    · exact (natDegree_ofNat_mul_le 3 P).trans (by omega)
    · rw [mul_assoc]
      exact (natDegree_ofNat_mul_le 3 _).trans ((natDegree_mul_le_add natDegree_X_le (le_of_eq hQ_deg)).trans (by omega))
  set M1 := 3 * L * derivative y - derivative L * y
  set N1 := M1 - 3 * L
  have hN1_xp : X ^ p * (-N1) = 3 * (derivative y - 1) * (G0 - X * y ^ 2 - 2 * y * P) + X * y * derivative L := by
    have hyZ : y * Z - G3 = -X * y ^ 2 - 2 * y * P := by simp only [G3]; linear_combination y * hZ_eq
    dsimp only [N1, M1]
    linear_combination 3 * (derivative y - 1) * hyZ + 3 * (derivative y - 1) * hG3_split
      - 3 * y * hEq1 + y * (X ^ p - X) * hdL_eq
  have hN1_deg : N1.natDegree ≤ q + 1 := by
    by_cases hN0 : N1 = 0
    · rw [hN0, natDegree_zero]; omega
    · have hLdeg : (X ^ p * (-N1)).natDegree = p + N1.natDegree := by
        rw [natDegree_mul (pow_ne_zero p X_ne_zero) (neg_ne_zero.mpr hN0), natDegree_X_pow, natDegree_neg]
      have hmid_deg : (G0 - X * y ^ 2 - 2 * y * P).natDegree ≤ 2 * d + 1 := by
        refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le (by omega) ?_)) ?_)
        · exact (natDegree_mul_le_add natDegree_X_le (natDegree_pow_le_mul 2 (le_of_eq hy_deg))).trans (by omega)
        · rw [mul_assoc]
          exact (natDegree_ofNat_mul_le 2 _).trans ((natDegree_mul_le_add (le_of_eq hy_deg) (le_of_eq hP_deg)).trans (by omega))
      have hRdeg : (3 * (derivative y - 1) * (G0 - X * y ^ 2 - 2 * y * P) + X * y * derivative L).natDegree ≤ 3 * d := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · rw [mul_assoc]
          exact (natDegree_ofNat_mul_le 3 _).trans ((natDegree_mul_le_add hdy1_deg hmid_deg).trans (by omega))
        · have hdL_le : (derivative L).natDegree ≤ q := by rw [hdL_eq]; exact (natDegree_ofNat_mul_le 3 Q).trans (le_of_eq hQ_deg)
          exact (natDegree_mul_le_add (natDegree_mul_le_add natDegree_X_le (le_of_eq hy_deg)) hdL_le).trans (by omega)
      rw [← hN1_xp, hLdeg] at hRdeg
      omega
  have hM1_deg : M1.natDegree ≤ q + 1 := by
    rw [show M1 = N1 + 3 * L by simp [N1]]
    exact (natDegree_add_le _ _).trans (max_le hN1_deg ((natDegree_ofNat_mul_le 3 L).trans (le_of_eq hL_deg)))
  have hode : 3 * L * derivative y = derivative L * y + M1 := by simp [M1]
  have hd_ode : 3 * L * derivative (derivative y) + 2 * derivative L * derivative y =
      derivative (derivative L) * y + derivative M1 := by
    have := congrArg derivative hode
    simp only [derivative_mul, derivative_add, derivative_ofNat] at this
    linear_combination this
  have h9L2ypp : 9 * L ^ 2 * derivative (derivative y) =
      (3 * L * derivative (derivative L) - 2 * (derivative L) ^ 2) * y +
      (3 * L * derivative M1 - 2 * derivative L * M1) := by
    linear_combination 3 * L * hd_ode - 2 * derivative L * hode
  have hdEq1 : derivative (derivative y) * Z + (derivative y - 1) * derivative Z =
      derivative Q * (X ^ p - X) - Q := by
    have := congrArg derivative hEq1
    have hdxp : derivative (X ^ p - X : (ZMod p)[X]) = -1 := by
      rw [derivative_sub, derivative_X_pow_p, derivative_X, zero_sub]
    simp only [derivative_mul, derivative_sub, derivative_one, sub_zero, hdxp] at this
    linear_combination this
  have hd2L : derivative (derivative L) = 3 * derivative Q := by
    have := congrArg derivative hdL_eq
    simp only [derivative_mul, derivative_ofNat, zero_mul, zero_add] at this
    exact this
  have hbase : (derivative (derivative L) * (derivative y - 1) -
        derivative L * derivative (derivative y)) * (X ^ p - X) =
      derivative y * (derivative y - 1) * (6 * (y + X) * (derivative y - 1) + derivative L) := by
    linear_combination
      (derivative y - 1) * (X ^ p - X) * hd2L
      - derivative (derivative y) * (X ^ p - X) * hdL_eq
      - derivative y * (derivative y - 1) * hdL_eq
      - 3 * (derivative y - 1) * hdEq1
      + 3 * (derivative y - 1) ^ 2 * hdZ
      + 3 * derivative (derivative y) * hEq1
  have hql : (X ^ p - X) * L * (2 * (derivative L) ^ 3 * y +
        (3 * L * derivative (derivative L) * (M1 - 3 * L) -
         3 * L * derivative L * derivative M1 + 2 * (derivative L) ^ 2 * M1)) =
      (derivative L * y + M1) * (derivative L * y + (M1 - 3 * L)) *
        (2 * (y + X) * (derivative L * y + (M1 - 3 * L)) + L * derivative L) := by
    have h9 : 9 * L ^ 2 * (derivative (derivative L) * (derivative y - 1) -
        derivative L * derivative (derivative y)) =
        2 * (derivative L) ^ 3 * y +
        (3 * L * derivative (derivative L) * (M1 - 3 * L) -
         3 * L * derivative L * derivative M1 + 2 * (derivative L) ^ 2 * M1) := by
      linear_combination 3 * L * derivative (derivative L) * hode - derivative L * h9L2ypp
    have hR9 : 9 * L ^ 3 * (derivative y * (derivative y - 1) *
        (6 * (y + X) * (derivative y - 1) + derivative L)) =
        (derivative L * y + M1) * (derivative L * y + (M1 - 3 * L)) *
        (2 * (y + X) * (derivative L * y + (M1 - 3 * L)) + L * derivative L) := by
      have h1 : 3 * L * (derivative y - 1) = derivative L * y + (M1 - 3 * L) := by linear_combination hode
      have h2 : 6 * L * (derivative y - 1) = 2 * (derivative L * y + (M1 - 3 * L)) := by linear_combination 2 * h1
      calc 9 * L ^ 3 * (derivative y * (derivative y - 1) *
            (6 * (y + X) * (derivative y - 1) + derivative L))
          = (3 * L * derivative y) * (3 * L * (derivative y - 1)) *
            ((y + X) * (6 * L * (derivative y - 1)) + L * derivative L) := by ring
        _ = (derivative L * y + M1) * (derivative L * y + (M1 - 3 * L)) *
            ((y + X) * (2 * (derivative L * y + (M1 - 3 * L))) + L * derivative L) := by
          rw [hode, h1, h2]
        _ = _ := by ring
    calc (X ^ p - X) * L * (2 * (derivative L) ^ 3 * y +
            (3 * L * derivative (derivative L) * (M1 - 3 * L) -
             3 * L * derivative L * derivative M1 + 2 * (derivative L) ^ 2 * M1))
        = (X ^ p - X) * L * (9 * L ^ 2 * (derivative (derivative L) * (derivative y - 1) -
            derivative L * derivative (derivative y))) := by rw [← h9]
      _ = 9 * L ^ 3 * ((derivative (derivative L) * (derivative y - 1) -
            derivative L * derivative (derivative y)) * (X ^ p - X)) := by ring
      _ = 9 * L ^ 3 * (derivative y * (derivative y - 1) *
            (6 * (y + X) * (derivative y - 1) + derivative L)) := by rw [hbase]
      _ = _ := hR9
  exact kill_all_cases (ℓ := q + 1) hp (by omega) hL_deg hM1_deg (by omega) (by omega) hode hql

end Helpers

theorem no_lacunary_splitting :
    ¬ (∃ C0 : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ g h : (ZMod p)[X],
        3 * g.natDegree < p + 3 * C0 ∧
        3 * h.natDegree < 2 * p + 3 * C0 ∧
        (X ^ (2 * p) + g * X ^ p + h).Splits ∧
        X ^ (2 * p) + g * X ^ p + h ≠ (X ^ p - X) ^ 2 ∧
        (∀ t s : ZMod p, X ^ (2 * p) + g * X ^ p + h ≠ (X - C t) ^ p * (X - C s) ^ p) ∧
        (∀ t : ZMod p, X ^ (2 * p) + g * X ^ p + h ≠ (X ^ p - X) * (X - C t) ^ p)) := by
  rintro ⟨C0, hC0⟩
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (500 * C0 + 500)
  have hp_ne2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨g, h, hg, hh, hf_splits, hne1, hne2, hne3⟩ := hC0 p hp_prime hp_ne2
  set f : (ZMod p)[X] := X ^ (2 * p) + g * X ^ p + h
  have hgp : g.natDegree < p := by omega
  have hhp : h.natDegree < p := by omega
  have hrest_deg : (g * X ^ p + h).natDegree < 2 * p :=
    (natDegree_add_le _ _).trans_lt (max_lt
      ((natDegree_mul_le_add le_rfl (natDegree_X_pow_le p)).trans_lt (by omega)) (by omega))
  have hf_eq : f = X ^ (2 * p) + (g * X ^ p + h) := by simp only [f]; ring
  obtain ⟨hf_monic, hf_deg⟩ := by
    have := monic_X_pow_add (p := p) hrest_deg
    rwa [← hf_eq] at this
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  obtain ⟨hf_prod, hf_sum⟩ := monic_splits_prod_rootMultiplicity hf_monic hf_splits
  have hmult_lt : ∀ a : ZMod p, f.rootMultiplicity a < p := by
    intro t
    by_contra hge
    push Not at hge
    have hdvd : (X - C t) ^ p ∣ f := by
      rw [hf_prod]
      have hsplit := (Finset.mul_prod_erase Finset.univ
        (fun a => (X - C a) ^ f.rootMultiplicity a) (Finset.mem_univ t)).symm
      rw [hsplit]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ hge) _
    obtain ⟨q, hq⟩ := hdvd
    have hq_splits : q.Splits :=
      Splits.of_dvd hf_splits hf_ne ⟨(X - C t) ^ p, by rw [hq, mul_comm]⟩
    have hxt_monic : ((X - C t : (ZMod p)[X]) ^ p).Monic := (monic_X_sub_C t).pow p
    have hxt_deg : ((X - C t : (ZMod p)[X]) ^ p).natDegree = p := by
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hf_ne hq
    have hq_deg : q.natDegree = p := by
      have := natDegree_mul hxt_monic.ne_zero hq_ne
      rw [← hq, hf_deg, hxt_deg] at this
      omega
    have hq_monic : q.Monic := by
      have hlc : ((X - C t) ^ p * q).leadingCoeff = 1 := by rw [← hq]; exact hf_monic.leadingCoeff
      rw [leadingCoeff_mul, hxt_monic.leadingCoeff, one_mul] at hlc
      exact hlc
    set r := q - X ^ p
    have hq_eq : q = X ^ p + r := by simp [r]
    have hr_deg : r.natDegree < p := by
      by_contra hrge
      push Not at hrge
      have hle : r.natDegree ≤ p :=
        (natDegree_sub_le q (X ^ p)).trans (max_le (by omega) (natDegree_X_pow_le p))
      have hreq : r.natDegree = p := by omega
      have hrc : r.coeff p = 0 := by
        simp only [r, coeff_sub, coeff_X_pow_self]
        have hqc : q.coeff p = q.leadingCoeff := by rw [leadingCoeff, hq_deg]
        rw [hqc, hq_monic.leadingCoeff, sub_self]
      have hne0 : r.coeff r.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr (by
        intro h0; rw [h0, natDegree_zero] at hreq; omega)
      rw [hreq] at hne0
      exact hne0 hrc
    have hmatch : (g - (r - C t)) * X ^ p = -C t * r - h := by
      have hf1 : X ^ (2 * p) + g * X ^ p + h = (X ^ p - C t) * (X ^ p + r) := by
        rw [← X_sub_C_pow_p, ← hq_eq]; exact hq
      have h2p : (X : (ZMod p)[X]) ^ (2 * p) = (X ^ p) ^ 2 := by rw [← pow_mul, mul_comm]
      linear_combination hf1 - h2p
    have hgr : g = r - C t := by
      by_contra hne
      have hsub_ne : g - (r - C t) ≠ 0 := sub_ne_zero.mpr hne
      have hdegL : ((g - (r - C t)) * X ^ p).natDegree ≥ p := by
        rw [natDegree_mul hsub_ne (pow_ne_zero p X_ne_zero), natDegree_X_pow]
        omega
      have hdegR : (-C t * r - h).natDegree < p := by
        refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ hhp)
        rw [neg_mul, natDegree_neg]
        exact (natDegree_C_mul_le t r).trans_lt hr_deg
      rw [hmatch] at hdegL
      omega
    have hr_eq : r = g + C t := by linear_combination -hgr
    have hr_deg2 : 2 * r.natDegree < p := by
      have : r.natDegree ≤ g.natDegree := by
        rw [hr_eq]; exact (natDegree_add_le _ _).trans (max_le le_rfl (by simp))
      omega
    rcases mini_redei (p := p) (by omega) hr_deg2 (hq_eq ▸ hq_splits) with hcase | ⟨s, hcase⟩
    · exact hne3 t (by rw [hq, hq_eq, hcase, mul_comm])
    · exact hne2 t s (by rw [hq, hq_eq, hcase])
  set B : (ZMod p)[X] := h + X * g + X ^ 2
  have hf_B : f = (X ^ p - X) * (X ^ p + (g + X)) + B := by
    have h2p : (X : (ZMod p)[X]) ^ (2 * p) = (X ^ p) ^ 2 := by rw [← pow_mul, mul_comm]
    simp only [f, B]
    linear_combination h2p
  have hB_ne : B ≠ 0 := by
    intro hB0
    rw [hB0, add_zero] at hf_B
    have hq_splits : (X ^ p + (g + X)).Splits :=
      Splits.of_dvd hf_splits hf_ne ⟨X ^ p - X, by rw [hf_B, mul_comm]⟩
    have hgx_deg : 2 * (g + X).natDegree < p := by
      have : (g + X).natDegree ≤ max g.natDegree 1 :=
        (natDegree_add_le g X).trans (max_le (le_max_left _ _) (natDegree_X_le.trans (le_max_right _ _)))
      omega
    rcases mini_redei (p := p) (by omega) hgx_deg hq_splits with hcase | ⟨t, hcase⟩
    · exact hne1 (by rw [hf_B, hcase, sq])
    · exact hne3 t (by rw [hf_B, hcase])
  let m : ZMod p → ℕ := fun a => f.rootMultiplicity a
  let S : Finset (ZMod p) := Finset.univ.filter (fun a => 0 < m a)
  set s := S.card
  set D : (ZMod p)[X] := ∏ a ∈ S, (X - C a) ^ (m a - 1)
  set R : (ZMod p)[X] := ∏ a ∈ S, (X - C a)
  set T : (ZMod p)[X] := ∏ a ∈ Sᶜ, (X - C a)
  have hS_le_p : s ≤ p := by
    calc s ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ S
      _ = Fintype.card (ZMod p) := Finset.card_univ
      _ = p := ZMod.card p
  have hf_prodS : f = ∏ a ∈ S, (X - C a) ^ m a := by
    calc f = ∏ a : ZMod p, (X - C a) ^ m a := hf_prod
      _ = ∏ a ∈ S, (X - C a) ^ m a := by
        refine (Finset.prod_subset (Finset.subset_univ S) ?_).symm
        intro a _ ha
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at ha
        rw [ha, pow_zero]
  have hf_sumS : ∑ a ∈ S, m a = 2 * p := by
    calc ∑ a ∈ S, m a = ∑ a : ZMod p, m a := by
          refine Finset.sum_subset (Finset.subset_univ S) ?_
          intro a _ ha
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at ha
          exact ha
      _ = f.natDegree := hf_sum
      _ = 2 * p := hf_deg
  have hDR : D * R = f := by
    rw [hf_prodS, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro a ha
    have hma : 1 ≤ m a := (Finset.mem_filter.mp ha).2
    rw [← pow_succ, Nat.sub_add_cancel hma]
  have hRT : R * T = X ^ p - X := by
    rw [← prod_univ_X_sub_C]
    exact Finset.prod_mul_prod_compl S (fun a => X - C a)
  have hR_monic : R.Monic := monic_prod_of_monic S _ (fun a _ => monic_X_sub_C a)
  have hD_monic : D.Monic := monic_prod_of_monic S _ (fun a _ => (monic_X_sub_C a).pow _)
  have hR_deg : R.natDegree = s := natDegree_finsetProd_X_sub_C_eq_card S id
  have hD_deg : D.natDegree = 2 * p - s := by
    rw [natDegree_prod_of_monic S (fun a => (X - C a) ^ (m a - 1))
      (fun a _ => (monic_X_sub_C a).pow _)]
    have hterm : ∀ a ∈ S, ((X - C a : (ZMod p)[X]) ^ (m a - 1)).natDegree = m a - 1 := by
      intro a _; rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    rw [Finset.sum_congr rfl hterm]
    have hle : ∀ a ∈ S, 1 ≤ m a := fun a ha => (Finset.mem_filter.mp ha).2
    have hsub := Finset.sum_tsub_distrib S hle
    rw [Finset.sum_const, smul_eq_mul, mul_one, hf_sumS] at hsub
    exact hsub
  have hR_dvd_B : R ∣ B := by
    refine prod_X_sub_C_dvd_of_eval_eq_zero ?_
    intro a ha
    have hfa : f.eval a = 0 := (rootMultiplicity_pos hf_ne).mp (Finset.mem_filter.mp ha).2
    have hpow : a ^ p = a := ZMod.pow_card a
    rw [hf_B, eval_add, eval_mul, eval_sub, eval_pow, eval_X, hpow, sub_self, zero_mul, zero_add] at hfa
    exact hfa
  obtain ⟨E, hBE⟩ := hR_dvd_B
  have hE_ne : E ≠ 0 := by intro h0; rw [h0, mul_zero] at hBE; exact hB_ne hBE
  have hB_deg_eq : B.natDegree = s + E.natDegree := by
    rw [hBE, natDegree_mul hR_monic.ne_zero hE_ne, hR_deg]
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hf_sumS
    omega
  have hder_f_ne : derivative f ≠ 0 := by
    rw [hf_prodS]
    exact derivative_prod_X_sub_C_ne_zero hS_ne
      (fun a ha => (Finset.mem_filter.mp ha).2)
      (fun a _ => hmult_lt a)
  have hD_dvd_df : D ∣ derivative f := by
    rw [hf_prodS]
    exact prod_X_sub_C_pow_sub_one_dvd_derivative (fun a ha => (Finset.mem_filter.mp ha).2)
  obtain ⟨U, hdfU⟩ := hD_dvd_df
  have hU_ne : U ≠ 0 := by intro h0; rw [h0, mul_zero] at hdfU; exact hder_f_ne hdfU
  have hdf_deg_eq : (derivative f).natDegree = (2 * p - s) + U.natDegree := by
    rw [hdfU, natDegree_mul hD_monic.ne_zero hU_ne, hD_deg]
  have hdf_formula : derivative f = derivative g * X ^ p + derivative h := by
    have hd2p : derivative (X ^ (2 * p) : (ZMod p)[X]) = 0 := by
      rw [derivative_X_pow]
      have : ((2 * p : ℕ) : ZMod p) = 0 := by rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
      rw [this, C_0, zero_mul]
    simp only [f, derivative_add, derivative_mul, hd2p, derivative_X_pow_p, mul_zero, add_zero, zero_add]
  have hdg_ne : derivative g ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hdf_formula
    have h1 : (derivative f).natDegree ≤ h.natDegree := by
      rw [hdf_formula]; exact (natDegree_derivative_le h).trans (Nat.sub_le _ _)
    omega
  have hg_pos : 1 ≤ g.natDegree := by
    by_contra h0
    have hg0 : g.natDegree = 0 := by omega
    exact hdg_ne (by rw [eq_C_of_natDegree_eq_zero hg0, derivative_C])
  have hdg_deg : (derivative g).natDegree = g.natDegree - 1 :=
    natDegree_derivative_eq_of_lt hg_pos hgp
  have hdf_deg2 : (derivative f).natDegree = p + g.natDegree - 1 := by
    rw [hdf_formula]
    have hdh_lt : (derivative h).natDegree < (derivative g * X ^ p).natDegree := by
      rw [natDegree_mul hdg_ne (pow_ne_zero p X_ne_zero), natDegree_X_pow, hdg_deg]
      have := natDegree_derivative_le h
      omega
    rw [natDegree_add_eq_left_of_natDegree_lt hdh_lt,
      natDegree_mul hdg_ne (pow_ne_zero p X_ne_zero), natDegree_X_pow, hdg_deg]
    omega
  set d := g.natDegree
  set e := E.natDegree
  set u := U.natDegree
  have hB_deg_ub : B.natDegree ≤ max (max h.natDegree (d + 1)) 2 := by
    have h1 : (h + X * g).natDegree ≤ max h.natDegree (d + 1) :=
      (natDegree_add_le _ _).trans (max_le (le_max_left _ _)
        (((natDegree_mul_le_add natDegree_X_le le_rfl).trans (by omega)).trans (le_max_right _ _)))
    exact (natDegree_add_le _ _).trans (max_le (h1.trans (le_max_left _ _))
      ((natDegree_X_pow_le 2).trans (le_max_right _ _)))
  have h3B : 3 * B.natDegree < 2 * p + 3 * C0 + 6 := by omega
  have hs_eq : s = p - d + u + 1 := by omega
  have hue : u + e ≤ 2 * C0 := by omega
  have h3s : 2 * p - 3 * C0 < 3 * s := by omega
  have h3d : p - 3 * C0 - 6 < 3 * d := by omega
  have hfU_eq : f * U = derivative f * R := by
    calc f * U = (D * R) * U := by rw [hDR]
      _ = (D * U) * R := by ring
      _ = derivative f * R := by rw [← hdfU]
  set W := derivative g * R - U * X ^ p
  have hWXp : W * X ^ p = g * U * X ^ p + h * U - derivative h * R := by
    have h2p : (X : (ZMod p)[X]) ^ (2 * p) = (X ^ p) ^ 2 := by rw [← pow_mul, mul_comm]
    dsimp only [W, f] at hfU_eq ⊢
    linear_combination -hfU_eq + U * h2p - R * hdf_formula
  have hW_deg : W.natDegree < p / 3 + 3 * C0 + 5 := by
    by_cases hW0 : W = 0
    · rw [hW0, natDegree_zero]; omega
    · have hL : (W * X ^ p).natDegree = W.natDegree + p := by
        rw [natDegree_mul hW0 (pow_ne_zero p X_ne_zero), natDegree_X_pow]
      have hR_ub : (g * U * X ^ p + h * U - derivative h * R).natDegree ≤
          max (max (d + u + p) (h.natDegree + u)) (h.natDegree + s) := by
        have h1 : (g * U * X ^ p + h * U).natDegree ≤ max (d + u + p) (h.natDegree + u) :=
          (natDegree_add_le _ _).trans (max_le
            ((natDegree_mul_le_add (natDegree_mul_le_add le_rfl le_rfl) (natDegree_X_pow_le p)).trans (le_max_left _ _))
            ((natDegree_mul_le (p := h) (q := U)).trans (le_max_right _ _)))
        have h2 : (derivative h * R).natDegree ≤ h.natDegree + s :=
          natDegree_mul_le_add ((natDegree_derivative_le h).trans (Nat.sub_le _ _)) (le_of_eq hR_deg)
        exact (natDegree_sub_le _ _).trans (max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _)))
      rw [← hWXp, hL] at hR_ub
      omega
  have hW_plus : W + X * U = R * (derivative g - U * T) := by
    dsimp only [W]
    linear_combination U * hRT
  have hdg_eq : derivative g = U * T := by
    have h0 : R * (derivative g - U * T) = 0 := by
      by_contra hne
      have hle := natDegree_le_of_dvd ⟨derivative g - U * T, rfl⟩ hne
      rw [← hW_plus, hR_deg] at hle
      have hub : (W + X * U).natDegree ≤ max W.natDegree (u + 1) :=
        (natDegree_add_le _ _).trans (max_le (le_max_left _ _)
          (((natDegree_mul_le_add natDegree_X_le le_rfl).trans (by omega)).trans (le_max_right _ _)))
      omega
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hR_monic.ne_zero)
  have hdh_eq : derivative h = (g + X) * derivative g + E * U := by
    have hW_eq : W = -X * U := by
      have : W + X * U = 0 := by rw [hW_plus, hdg_eq, sub_self, mul_zero]
      linear_combination this
    have hRmul : R * ((g + X) * (U * T) + E * U - derivative h) = 0 := by
      dsimp only [B] at hBE
      linear_combination -hWXp + X ^ p * hW_eq - U * hBE + (g + X) * U * hRT
    have hzero := (mul_eq_zero.mp hRmul).resolve_left hR_monic.ne_zero
    rw [hdg_eq]; linear_combination -hzero
  set y := g + X
  set Z := 2 * B
  set Q := 2 * E * U
  set P := 2 * h - y ^ 2
  have h2_ne : (2 : (ZMod p)[X]) ≠ 0 := natCast_poly_ne_zero_of_lt (n := 2) (by omega) (by omega)
  have hy_deg : y.natDegree = d := by
    have hlt : (X : (ZMod p)[X]).natDegree < g.natDegree := by rw [natDegree_X]; omega
    exact natDegree_add_eq_left_of_natDegree_lt hlt
  have hdy_eq : derivative y = derivative g + 1 := by simp only [y, derivative_add, derivative_X]
  have hQ_ne : Q ≠ 0 := mul_ne_zero (mul_ne_zero h2_ne hE_ne) hU_ne
  have hQ_deg : Q.natDegree = e + u := by
    rw [natDegree_mul (mul_ne_zero h2_ne hE_ne) hU_ne, natDegree_mul h2_ne hE_ne,
      show (2 : (ZMod p)[X]).natDegree = 0 by rw [ofNat_eq_C]; exact natDegree_C _, zero_add]
  set q := e + u
  have hEq1 : (derivative y - 1) * Z = Q * (X ^ p - X) := by
    have hdy1 : derivative y - 1 = U * T := by rw [hdy_eq, hdg_eq]; ring
    rw [hdy1]
    dsimp only [Z, Q]
    linear_combination 2 * U * T * hBE + 2 * E * U * hRT
  have hdP : derivative P = Q - 2 * y := by
    have : derivative P = 2 * derivative h - 2 * y * derivative y := by
      simp only [P, derivative_sub, derivative_mul, derivative_pow, derivative_ofNat,
        Nat.cast_ofNat, map_ofNat]
      norm_num
    linear_combination this + 2 * hdh_eq - 2 * y * hdy_eq
  have hP_lt_p : P.natDegree < p :=
    (natDegree_sub_le _ _).trans_lt (max_lt
      ((natDegree_ofNat_mul_le 2 h).trans_lt hhp)
      ((natDegree_pow_le_mul 2 (le_of_eq hy_deg)).trans_lt (by omega)))
  have hdP_deg : (derivative P).natDegree = d := by
    rw [hdP]
    have h2y_deg : (2 * y).natDegree = d := by
      rw [natDegree_mul h2_ne (by intro h0; rw [h0, natDegree_zero] at hy_deg; omega),
        show (2 : (ZMod p)[X]).natDegree = 0 by rw [ofNat_eq_C]; exact natDegree_C _, zero_add, hy_deg]
    have hlt : Q.natDegree < (2 * y).natDegree := by omega
    rw [sub_eq_add_neg, natDegree_add_eq_right_of_natDegree_lt (by rwa [natDegree_neg]),
      natDegree_neg, h2y_deg]
  have hP_deg : P.natDegree = d + 1 := by
    have hle : P.natDegree ≤ d + 1 := natDegree_le_of_derivative_natDegree_le hP_lt_p (le_of_eq hdP_deg)
    have hge : d + 1 ≤ P.natDegree := by have := natDegree_derivative_le P; omega
    omega
  have hZ_eq : Z = y ^ 2 + 2 * X * y + P := by simp only [Z, B, P, y]; ring
  have hZ_deg : Z.natDegree = 2 * d := by
    rw [hZ_eq, add_assoc]
    have hy2_deg : (y ^ 2).natDegree = 2 * d := by rw [natDegree_pow, hy_deg]
    have hlt : (2 * X * y + P).natDegree < (y ^ 2).natDegree := by
      refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by omega))
      rw [mul_assoc]
      exact (natDegree_ofNat_mul_le 2 _).trans_lt
        ((natDegree_mul_le_add natDegree_X_le (le_of_eq hy_deg)).trans_lt (by omega))
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, hy2_deg]
  have hdZ : derivative Z = 2 * (y + X) * derivative y + Q := by
    have : derivative Z = 2 * y * derivative y + 2 * y + 2 * X * derivative y + derivative P := by
      rw [hZ_eq]
      simp only [derivative_add, derivative_mul, derivative_pow, derivative_X, derivative_ofNat,
        Nat.cast_ofNat, map_ofNat]
      norm_num; ring
    linear_combination this + hdP
  have h3d_eq : 3 * d = p + q + 1 := by
    have hL : ((derivative y - 1) * Z).natDegree = (d - 1) + 2 * d := by
      have hdy1_eq : derivative y - 1 = derivative g := by rw [hdy_eq]; ring
      rw [hdy1_eq, natDegree_mul hdg_ne (by intro h0; rw [h0, natDegree_zero] at hZ_deg; omega),
        hdg_deg, hZ_deg]
    have hR : (Q * (X ^ p - X)).natDegree = q + p := by
      have hxpx_ne : (X ^ p - X : (ZMod p)[X]) ≠ 0 :=
        FiniteField.X_pow_card_sub_X_ne_zero (ZMod p) hp_prime.one_lt
      have hxpx_deg : (X ^ p - X : (ZMod p)[X]).natDegree = p :=
        FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp_prime.one_lt
      rw [natDegree_mul hQ_ne hxpx_ne, hQ_deg, hxpx_deg]
    rw [hEq1] at hL
    omega
  have hdy1_deg : (derivative y - 1).natDegree ≤ d - 1 := by
    rw [hdy_eq, add_sub_cancel_right]; exact le_of_eq hdg_deg
  exact derive_ql_and_kill (by omega) hy_deg (by omega) hgp hQ_deg hP_deg h3d_eq
    hdy1_deg hEq1 hdP hZ_eq hdZ

end OMA.P_mo_302181

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302181.main) :=
  OMA.P_mo_302181.no_lacunary_splitting
