import OMAStatements.S_oeis_a117215

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Polynomial Finset
open scoped BigOperators

namespace DisproofA117215

open OMA.S_oeis_a117215

/-! ### Part 1: Number theory for `n = 156279 = 3 * 113 * 461` -/

private lemma prime_3 : Nat.Prime 3 := by norm_num
private lemma prime_113 : Nat.Prime 113 := by norm_num
private lemma prime_461 : Nat.Prime 461 := by norm_num

private lemma odd_156279 : Odd (156279 : ℕ) := ⟨78139, by norm_num⟩

private lemma squarefree_156279 : Squarefree (156279 : ℕ) := by
  have h1 : Squarefree (3 * 113 : ℕ) :=
    (Nat.squarefree_mul (by norm_num)).2 ⟨prime_3.squarefree, prime_113.squarefree⟩
  have h2 : Squarefree (3 * 113 * 461 : ℕ) :=
    (Nat.squarefree_mul (by norm_num)).2 ⟨h1, prime_461.squarefree⟩
  exact h2

private lemma primeFactors_156279 : (156279 : ℕ).primeFactors = {3, 113, 461} := by
  have h1 : (3 * 113 * 461 : ℕ).primeFactors =
      (3 * 113 : ℕ).primeFactors ∪ (461 : ℕ).primeFactors :=
    Nat.primeFactors_mul (by norm_num) (by norm_num)
  have h2 : (3 * 113 : ℕ).primeFactors = (3 : ℕ).primeFactors ∪ (113 : ℕ).primeFactors :=
    Nat.primeFactors_mul (by norm_num) (by norm_num)
  have h3 : (3 : ℕ).primeFactors = {3} := prime_3.primeFactors
  have h113 : (113 : ℕ).primeFactors = {113} := prime_113.primeFactors
  have h461 : (461 : ℕ).primeFactors = {461} := prime_461.primeFactors
  change (3 * 113 * 461 : ℕ).primeFactors = {3, 113, 461}
  rw [h1, h2, h3, h113, h461]
  decide

private lemma card_primeFactors_156279 : 2 ≤ (156279 : ℕ).primeFactors.card := by
  rw [primeFactors_156279]
  decide

private lemma divisors_3 : (3 : ℕ).divisors = {1, 3} := by
  rw [prime_3.divisors]

private lemma divisors_113 : (113 : ℕ).divisors = {1, 113} := by
  rw [prime_113.divisors]

private lemma divisors_461 : (461 : ℕ).divisors = {1, 461} := by
  rw [prime_461.divisors]

private lemma divisors_339 : (339 : ℕ).divisors = {1, 3, 113, 339} := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, _⟩
    have hmul : d ∣ 3 * 113 := hd
    have h3 : Nat.gcd d 3 ∣ 3 := Nat.gcd_dvd_right d 3
    have hd3 : d = Nat.gcd d 3 * (d / Nat.gcd d 3) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d 3)).symm
    have hdiv113 : d / Nat.gcd d 3 ∣ 113 := by
      rcases (Nat.dvd_prime prime_3).mp h3 with h | h
      · rw [h, Nat.div_one]
        exact (Nat.coprime_iff_gcd_eq_one.mpr h).dvd_of_dvd_mul_left hmul
      · have h' : d = 3 * (d / 3) := by rw [← h]; exact hd3
        have : 3 * (d / 3) ∣ 3 * 113 := by rwa [← h']
        rw [h]; exact (mul_dvd_mul_iff_left (by norm_num)).mp this
    rcases (Nat.dvd_prime prime_3).mp h3 with h | h <;>
    rcases (Nat.dvd_prime prime_113).mp hdiv113 with hq | hq <;>
    · rw [hd3, hq, h]; norm_num
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num

private lemma divisors_1383 : (1383 : ℕ).divisors = {1, 3, 461, 1383} := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, _⟩
    have hmul : d ∣ 3 * 461 := hd
    have h3 : Nat.gcd d 3 ∣ 3 := Nat.gcd_dvd_right d 3
    have hd3 : d = Nat.gcd d 3 * (d / Nat.gcd d 3) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d 3)).symm
    have hdiv461 : d / Nat.gcd d 3 ∣ 461 := by
      rcases (Nat.dvd_prime prime_3).mp h3 with h | h
      · rw [h, Nat.div_one]
        exact (Nat.coprime_iff_gcd_eq_one.mpr h).dvd_of_dvd_mul_left hmul
      · have h' : d = 3 * (d / 3) := by rw [← h]; exact hd3
        have : 3 * (d / 3) ∣ 3 * 461 := by rwa [← h']
        rw [h]; exact (mul_dvd_mul_iff_left (by norm_num)).mp this
    rcases (Nat.dvd_prime prime_3).mp h3 with h | h <;>
    rcases (Nat.dvd_prime prime_461).mp hdiv461 with hq | hq <;>
    · rw [hd3, hq, h]; norm_num
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num

private lemma divisors_52093 : (52093 : ℕ).divisors = {1, 113, 461, 52093} := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, _⟩
    have hmul : d ∣ 113 * 461 := hd
    have h113 : Nat.gcd d 113 ∣ 113 := Nat.gcd_dvd_right d 113
    have hd1 : d = Nat.gcd d 113 * (d / Nat.gcd d 113) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left d 113)).symm
    have hdiv461 : d / Nat.gcd d 113 ∣ 461 := by
      rcases (Nat.dvd_prime prime_113).mp h113 with h | h
      · rw [h, Nat.div_one]
        exact (Nat.coprime_iff_gcd_eq_one.mpr h).dvd_of_dvd_mul_left hmul
      · have h' : d = 113 * (d / 113) := by rw [← h]; exact hd1
        have : 113 * (d / 113) ∣ 113 * 461 := by rwa [← h']
        rw [h]; exact (mul_dvd_mul_iff_left (by norm_num)).mp this
    rcases (Nat.dvd_prime prime_113).mp h113 with h | h <;>
    rcases (Nat.dvd_prime prime_461).mp hdiv461 with hq | hq <;>
    · rw [hd1, hq, h]; norm_num
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num

private lemma divisors_156279 :
    (156279 : ℕ).divisors = {1, 3, 113, 339, 461, 1383, 52093, 156279} := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, _⟩
    have hmul : d ∣ 3 * 52093 := hd
    have h3 : Nat.gcd d 3 ∣ 3 := Nat.gcd_dvd_right d 3
    have hd3 : d = Nat.gcd d 3 * (d / Nat.gcd d 3) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d 3)).symm
    have hdiv52 : d / Nat.gcd d 3 ∣ 52093 := by
      rcases (Nat.dvd_prime prime_3).mp h3 with h | h
      · rw [h, Nat.div_one]
        exact (Nat.coprime_iff_gcd_eq_one.mpr h).dvd_of_dvd_mul_left hmul
      · have h' : d = 3 * (d / 3) := by rw [← h]; exact hd3
        have : 3 * (d / 3) ∣ 3 * 52093 := by rwa [← h']
        rw [h]; exact (mul_dvd_mul_iff_left (by norm_num)).mp this
    have hmem : d / Nat.gcd d 3 ∈ (52093 : ℕ).divisors :=
      Nat.mem_divisors.mpr ⟨hdiv52, by norm_num⟩
    rw [divisors_52093] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases (Nat.dvd_prime prime_3).mp h3 with h | h <;>
    rcases hmem with hq | hq | hq | hq <;>
    · rw [hd3, hq, h]; norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

/-! ### Part 2: Height, L1 norm, reverse, expand, and cyclotomic toolkit -/

private noncomputable def l1Norm (P : Polynomial ℤ) : ℕ :=
  ∑ i ∈ P.support, (P.coeff i).natAbs

private lemma coeff_natAbs_le_height (P : Polynomial ℤ) (i : ℕ) :
    (P.coeff i).natAbs ≤ height P := by
  by_cases hi : i ∈ P.support
  · exact Finset.le_sup (f := fun j => (P.coeff j).natAbs) hi
  · rw [Polynomial.notMem_support_iff.mp hi]
    simp

private lemma height_le_iff (P : Polynomial ℤ) (B : ℕ) :
    height P ≤ B ↔ ∀ i, (P.coeff i).natAbs ≤ B := by
  constructor
  · intro h i
    exact (coeff_natAbs_le_height P i).trans h
  · intro h
    exact Finset.sup_le fun i _ => h i

private lemma height_neg (P : Polynomial ℤ) : height (-P) = height P := by
  apply le_antisymm <;> rw [height_le_iff] <;> intro i
  · simpa using coeff_natAbs_le_height P i
  · have := coeff_natAbs_le_height (-P) i
    simpa using this

private lemma l1Norm_neg (P : Polynomial ℤ) : l1Norm (-P) = l1Norm P := by
  unfold l1Norm
  rw [Polynomial.support_neg]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

private lemma l1Norm_eq_sum_range (P : Polynomial ℤ) {N : ℕ} (hN : P.natDegree < N) :
    l1Norm P = ∑ i ∈ Finset.range N, (P.coeff i).natAbs := by
  unfold l1Norm
  refine Finset.sum_subset (fun i hi => ?_) (fun i _ hi => ?_)
  · exact Finset.mem_range.mpr ((Polynomial.le_natDegree_of_mem_supp i hi).trans_lt hN)
  · rw [Polynomial.notMem_support_iff.mp hi]
    simp

private lemma l1Norm_le_mul_height (P : Polynomial ℤ) :
    l1Norm P ≤ (P.natDegree + 1) * height P := by
  rw [l1Norm_eq_sum_range P (Nat.lt_succ_self _)]
  calc ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).natAbs
      ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), height P :=
        Finset.sum_le_sum fun i _ => coeff_natAbs_le_height P i
    _ = (P.natDegree + 1) * height P := by simp

private lemma sum_natAbs_le_sum {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma height_mul_le_height_mul_l1Norm (P Q : Polynomial ℤ) :
    height (P * Q) ≤ height P * l1Norm Q := by
  rw [height_le_iff]
  intro k
  rw [Polynomial.coeff_mul]
  let S := (antidiagonal k).filter (fun p => p.2 ∈ Q.support)
  have hsum : ∑ x ∈ antidiagonal k, P.coeff x.1 * Q.coeff x.2 =
      ∑ x ∈ S, P.coeff x.1 * Q.coeff x.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxf => ?_
    simp only [S, Finset.mem_filter, hx, true_and] at hxf
    rw [Polynomial.notMem_support_iff.mp hxf, mul_zero]
  rw [hsum]
  refine (sum_natAbs_le_sum S _).trans ?_
  calc ∑ x ∈ S, (P.coeff x.1 * Q.coeff x.2).natAbs
      ≤ ∑ x ∈ S, height P * (Q.coeff x.2).natAbs := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul_right _ (coeff_natAbs_le_height P x.1)
    _ = height P * ∑ x ∈ S, (Q.coeff x.2).natAbs := by rw [← Finset.mul_sum]
    _ ≤ height P * l1Norm Q := by
        apply Nat.mul_le_mul_left
        unfold l1Norm
        have hinj : Set.InjOn Prod.snd (S : Set (ℕ × ℕ)) := by
          rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy hxy
          simp only [S, Finset.mem_coe, Finset.mem_filter, HasAntidiagonal.mem_antidiagonal] at hx hy
          dsimp only at hxy
          exact Prod.ext (by omega) hxy
        have himg : ∑ j ∈ S.image Prod.snd, (Q.coeff j).natAbs = ∑ x ∈ S, (Q.coeff x.2).natAbs :=
          Finset.sum_image hinj
        rw [← himg]
        refine Finset.sum_le_sum_of_subset (fun j hj => ?_)
        rcases Finset.mem_image.mp hj with ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.mp hx).2

private lemma l1Norm_mul_le (P Q : Polynomial ℤ) :
    l1Norm (P * Q) ≤ l1Norm P * l1Norm Q := by
  rw [l1Norm_eq_sum_range (P * Q) (lt_of_le_of_lt Polynomial.natDegree_mul_le (Nat.lt_succ_self _))]
  have hle : ∀ k, ((P * Q).coeff k).natAbs ≤
      ∑ x ∈ (antidiagonal k).filter (fun p => p.1 ≤ P.natDegree ∧ p.2 ≤ Q.natDegree),
        (P.coeff x.1).natAbs * (Q.coeff x.2).natAbs := by
    intro k
    rw [Polynomial.coeff_mul]
    have hsub : ∑ x ∈ antidiagonal k, P.coeff x.1 * Q.coeff x.2 =
        ∑ x ∈ (antidiagonal k).filter (fun p => p.1 ≤ P.natDegree ∧ p.2 ≤ Q.natDegree),
          P.coeff x.1 * Q.coeff x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxf => ?_
      simp only [Finset.mem_filter, hx, true_and, not_and, not_le] at hxf
      by_cases h1 : x.1 ≤ P.natDegree
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hxf h1), mul_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp h1), zero_mul]
    rw [hsub]
    exact (sum_natAbs_le_sum _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun x _ => Int.natAbs_mul _ _))
  refine (Finset.sum_le_sum fun k _ => hle k).trans ?_
  rw [l1Norm_eq_sum_range P (Nat.lt_succ_self _), l1Norm_eq_sum_range Q (Nat.lt_succ_self _)]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hdisj : ((Finset.range (P.natDegree + Q.natDegree + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k => (antidiagonal k).filter (fun p => p.1 ≤ P.natDegree ∧ p.2 ≤ Q.natDegree)) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨x1, x2⟩ hxa hxb
    simp only [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal] at hxa hxb
    exact hab (hxa.1.symm.trans hxb.1)
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum_of_subset (f := fun x : ℕ × ℕ => (P.coeff x.1).natAbs * (Q.coeff x.2).natAbs) ?_
  rintro ⟨x1, x2⟩ hx
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, HasAntidiagonal.mem_antidiagonal] at hx
  rcases hx with ⟨k, _, _, h1, h2⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1),
    Finset.mem_range.mpr (Nat.lt_succ_of_le h2)⟩

private lemma height_expand (G : Polynomial ℤ) {D : ℕ} (hD : 0 < D) :
    height (Polynomial.expand ℤ D G) = height G := by
  apply le_antisymm <;> rw [height_le_iff] <;> intro i
  · rw [Polynomial.coeff_expand hD]
    split_ifs
    · exact coeff_natAbs_le_height G _
    · simp
  · have := coeff_natAbs_le_height (Polynomial.expand ℤ D G) (i * D)
    rwa [Polynomial.coeff_expand_mul hD] at this

private lemma l1Norm_expand (G : Polynomial ℤ) {D : ℕ} (hD : 0 < D) :
    l1Norm (Polynomial.expand ℤ D G) = l1Norm G := by
  have hdeg : (Polynomial.expand ℤ D G).natDegree < (G.natDegree + 1) * D := by
    rw [Polynomial.natDegree_expand, add_mul, one_mul]
    omega
  rw [l1Norm_eq_sum_range (Polynomial.expand ℤ D G) hdeg,
      l1Norm_eq_sum_range G (Nat.lt_succ_self _)]
  have hmap : Finset.image (fun j => j * D) (Finset.range (G.natDegree + 1)) ⊆
      Finset.range ((G.natDegree + 1) * D) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj ⊢
    have : (j + 1) * D ≤ (G.natDegree + 1) * D := Nat.mul_le_mul_right D hj
    linarith
  rw [← Finset.sum_subset hmap]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.coeff_expand_mul hD]
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right hD hab
  · intro x hx hxn
    rw [Polynomial.coeff_expand hD]
    split_ifs with hd
    · exfalso
      apply hxn
      rw [Finset.mem_image]
      refine ⟨x / D, ?_, Nat.div_mul_cancel hd⟩
      rw [Finset.mem_range] at hx ⊢
      exact (Nat.div_lt_iff_lt_mul hD).mpr hx
    · simp

private lemma height_expand_mul_le (G R : Polynomial ℤ) {D : ℕ} (hD : 0 < D) :
    height (Polynomial.expand ℤ D G * R) ≤ height G * height R * (R.natDegree / D + 1) := by
  rw [height_le_iff]
  intro k
  rw [Polynomial.coeff_mul]
  let S := (antidiagonal k).filter (fun x => D ∣ x.1 ∧ x.2 ≤ R.natDegree)
  have hsum : ∑ x ∈ antidiagonal k, (Polynomial.expand ℤ D G).coeff x.1 * R.coeff x.2 =
      ∑ x ∈ S, (Polynomial.expand ℤ D G).coeff x.1 * R.coeff x.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxs => ?_
    simp only [S, Finset.mem_filter, hx, true_and, not_and, not_le] at hxs
    by_cases hd : D ∣ x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hxs hd), mul_zero]
    · rw [Polynomial.coeff_expand hD, if_neg hd, zero_mul]
  rw [hsum]
  refine (sum_natAbs_le_sum S _).trans ?_
  have hterm : ∑ x ∈ S, ((Polynomial.expand ℤ D G).coeff x.1 * R.coeff x.2).natAbs ≤
      ∑ _x ∈ S, height G * height R := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Int.natAbs_mul]
    apply Nat.mul_le_mul
    · rw [← height_expand G hD]
      exact coeff_natAbs_le_height _ _
    · exact coeff_natAbs_le_height _ _
  refine hterm.trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm]
  apply Nat.mul_le_mul_left
  have hcard : S.card ≤ (Finset.range (R.natDegree / D + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.2 / D) ?_ ?_
    · intro x hx
      simp only [S, Finset.mem_coe, Finset.mem_filter] at hx
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hx.2.2)
    · rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy hxy
      simp only [S, Finset.mem_coe, Finset.mem_filter, HasAntidiagonal.mem_antidiagonal] at hx hy
      dsimp only at hxy
      have hmod : x2 % D = y2 % D := by
        rcases hx.2.1 with ⟨qx, hqx⟩
        rcases hy.2.1 with ⟨qy, hqy⟩
        have h1 : (D * qx + x2) % D = k % D := by rw [← hqx, hx.1]
        have h2 : (D * qy + y2) % D = k % D := by rw [← hqy, hy.1]
        rw [Nat.mul_add_mod] at h1 h2
        exact h1.trans h2.symm
      have hx2y2 : x2 = y2 := by
        have h1 := Nat.div_add_mod x2 D
        have h2 := Nat.div_add_mod y2 D
        rw [hxy, hmod] at h1
        linarith
      exact Prod.ext (by omega) hx2y2
  simpa using hcard

private lemma height_le_of_reverse (P : Polynomial ℤ) (B : ℕ)
    (hrev : P.reverse = P ∨ P.reverse = -P)
    (hhalf : ∀ k ≤ P.natDegree / 2, (P.coeff k).natAbs ≤ B) :
    height P ≤ B := by
  rw [height_le_iff]
  intro i
  by_cases h1 : P.natDegree < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1]
    simp
  by_cases h2 : i ≤ P.natDegree / 2
  · exact hhalf i h2
  · have hi : i ≤ P.natDegree := not_lt.mp h1
    have hj : P.natDegree - i ≤ P.natDegree / 2 := by omega
    have hcoeff : (P.coeff i).natAbs = (P.coeff (P.natDegree - i)).natAbs := by
      have hr : P.reverse.coeff (P.natDegree - i) = P.coeff i := by
        rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.sub_le _ _)]
        congr 1
        omega
      rcases hrev with h | h
      · rw [← hr, h]
      · rw [← hr, h, Polynomial.coeff_neg, Int.natAbs_neg]
    rw [hcoeff]
    exact hhalf _ hj

private lemma reverse_X_pow_sub_one {n : ℕ} (hn : 0 < n) :
    (X ^ n - 1 : Polynomial ℤ).reverse = -(X ^ n - 1) := by
  have hdeg : (X ^ n - 1 : Polynomial ℤ).natDegree = n := Polynomial.natDegree_X_pow_sub_C
  ext k
  rw [Polynomial.coeff_reverse, hdeg, Polynomial.coeff_neg]
  by_cases hk : k ≤ n
  · rw [Polynomial.revAt_le hk]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    by_cases hk0 : k = 0
    · subst hk0; simp [hn.ne', hn.ne]
    · by_cases hkn : k = n
      · subst hkn; simp [hn.ne', hn.ne]
      · have h1 : n - k ≠ n := by omega
        have h2 : n - k ≠ 0 := by omega
        simp [hk0, hkn, h1, h2]
  · have hrev : Polynomial.revAt n k = k := by
      change (if k ≤ n then n - k else k) = k
      rw [if_neg hk]
    rw [hrev]
    have hk0 : k ≠ 0 := by omega
    have hkn : k ≠ n := by omega
    simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one, hk0, hkn]

private lemma cyclotomic_reverse : ∀ n : ℕ, 2 ≤ n →
    (Polynomial.cyclotomic n ℤ).reverse = Polynomial.cyclotomic n ℤ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hpos : 0 < n := by omega
    have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hpos ℤ
    have hrev_prod : (∏ d ∈ n.divisors, Polynomial.cyclotomic d ℤ).reverse =
        ∏ d ∈ n.divisors, (Polynomial.cyclotomic d ℤ).reverse := by
      induction n.divisors using Finset.cons_induction with
      | empty => simp [Polynomial.reverse]
      | cons a s ha hih =>
        rw [Finset.prod_cons, Finset.prod_cons, Polynomial.reverse_mul_of_domain, hih]
    rw [hprod, reverse_X_pow_sub_one hpos, ← hprod] at hrev_prod
    have h1mem : (1 : ℕ) ∈ n.divisors := Nat.one_mem_divisors.mpr hpos.ne'
    have hnmem : n ∈ n.divisors := Nat.mem_divisors_self n hpos.ne'
    have h1n : (1 : ℕ) ≠ n := by omega
    have hsplit : ∀ f : ℕ → Polynomial ℤ,
        ∏ d ∈ n.divisors, f d = f 1 * f n * ∏ d ∈ (n.divisors.erase n).erase 1, f d := by
      intro f
      have h1' : 1 ∈ n.divisors.erase n := Finset.mem_erase.mpr ⟨h1n, h1mem⟩
      rw [← Finset.mul_prod_erase _ f hnmem, ← Finset.mul_prod_erase _ f h1']
      ring
    have h1rev : (Polynomial.cyclotomic 1 ℤ).reverse = -Polynomial.cyclotomic 1 ℤ := by
      rw [Polynomial.cyclotomic_one]
      simpa using reverse_X_pow_sub_one (n := 1) Nat.one_pos
    have hrest : ∏ d ∈ (n.divisors.erase n).erase 1, (Polynomial.cyclotomic d ℤ).reverse =
        ∏ d ∈ (n.divisors.erase n).erase 1, Polynomial.cyclotomic d ℤ := by
      refine Finset.prod_congr rfl fun d hd => ?_
      have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
      have hdn : d ≠ n := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
      have hddiv : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hddiv hpos
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hpos hddiv) hdn
      exact ih d hdlt (by omega)
    rw [hsplit (fun d => (Polynomial.cyclotomic d ℤ).reverse), hsplit (fun d => Polynomial.cyclotomic d ℤ),
        h1rev, hrest] at hrev_prod
    have hneq : Polynomial.cyclotomic 1 ℤ *
        ∏ d ∈ (n.divisors.erase n).erase 1, Polynomial.cyclotomic d ℤ ≠ 0 := by
      refine mul_ne_zero (Polynomial.cyclotomic_ne_zero 1 ℤ) ?_
      rw [Finset.prod_ne_zero_iff]
      intro d _
      exact Polynomial.cyclotomic_ne_zero d ℤ
    have heq : (Polynomial.cyclotomic n ℤ).reverse *
        (Polynomial.cyclotomic 1 ℤ * ∏ d ∈ (n.divisors.erase n).erase 1, Polynomial.cyclotomic d ℤ) =
        Polynomial.cyclotomic n ℤ *
        (Polynomial.cyclotomic 1 ℤ * ∏ d ∈ (n.divisors.erase n).erase 1, Polynomial.cyclotomic d ℤ) := by
      have : -((Polynomial.cyclotomic n ℤ).reverse *
          (Polynomial.cyclotomic 1 ℤ * ∏ d ∈ (n.divisors.erase n).erase 1, Polynomial.cyclotomic d ℤ)) =
          -(Polynomial.cyclotomic n ℤ *
          (Polynomial.cyclotomic 1 ℤ * ∏ d ∈ (n.divisors.erase n).erase 1, Polynomial.cyclotomic d ℤ)) := by
        linear_combination -hrev_prod
      exact neg_injective this
    exact mul_right_cancel₀ hneq heq

/-! ### Simple polynomial heights & L1 norms -/

private lemma height_one : height (1 : Polynomial ℤ) ≤ 1 := by
  rw [height_le_iff]; intro i; rw [Polynomial.coeff_one]; split_ifs <;> norm_num

private lemma l1Norm_one : l1Norm (1 : Polynomial ℤ) ≤ 1 := by
  rw [l1Norm_eq_sum_range (1 : Polynomial ℤ) (N := 1) (by simp)]
  simp

private lemma height_X_pow_sub_one {n : ℕ} (hn : 0 < n) :
    height (X ^ n - 1 : Polynomial ℤ) ≤ 1 := by
  rw [height_le_iff]; intro i
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  by_cases hi : i = n <;> by_cases hi0 : i = 0 <;> simp [hi, hi0] <;> omega

private lemma l1Norm_X_pow_sub_one {n : ℕ} (hn : 0 < n) :
    l1Norm (X ^ n - 1 : Polynomial ℤ) ≤ 2 := by
  have hdeg : (X ^ n - 1 : Polynomial ℤ).natDegree < n + 1 := by
    have : (X ^ n - 1 : Polynomial ℤ).natDegree = n := Polynomial.natDegree_X_pow_sub_C
    omega
  rw [l1Norm_eq_sum_range (X ^ n - 1 : Polynomial ℤ) hdeg]
  have hsum : ∑ i ∈ Finset.range (n + 1), ((X ^ n - 1 : Polynomial ℤ).coeff i).natAbs =
      ((X ^ n - 1 : Polynomial ℤ).coeff 0).natAbs + ((X ^ n - 1 : Polynomial ℤ).coeff n).natAbs := by
    cases n with
    | zero => omega
    | succ m =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hmid : ∑ k ∈ Finset.range m, ((X ^ (m + 1) - 1 : Polynomial ℤ).coeff (k + 1)).natAbs = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
        have h1 : k ≠ m := by omega
        simp [h1]
      rw [hmid]
      ring
  rw [hsum]
  simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one, hn.ne', hn.ne]

private lemma l1Norm_one_sub_X_pow {n : ℕ} (hn : 0 < n) :
    l1Norm (1 - X ^ n : Polynomial ℤ) ≤ 2 := by
  have : (1 - X ^ n : Polynomial ℤ) = -(X ^ n - 1) := by ring
  rw [this, l1Norm_neg]
  exact l1Norm_X_pow_sub_one hn

private lemma height_geom_sum (m : ℕ) :
    height (∑ i ∈ Finset.range m, (X : Polynomial ℤ) ^ i) ≤ 1 := by
  rw [height_le_iff]; intro k
  rw [Polynomial.finsetSum_coeff]
  have : ∑ i ∈ Finset.range m, ((X : Polynomial ℤ) ^ i).coeff k = if k < m then 1 else 0 := by
    simp only [Polynomial.coeff_X_pow]
    by_cases hk : k < m
    · rw [if_pos hk, Finset.sum_eq_single k]
      · simp
      · intro i _ hik; rw [if_neg (Ne.symm hik)]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [if_neg (by omega)]
  rw [this]; split_ifs <;> norm_num

private lemma l1Norm_geom_sum (m : ℕ) :
    l1Norm (∑ i ∈ Finset.range m, (X : Polynomial ℤ) ^ i) ≤ m := by
  let P : Polynomial ℤ := ∑ i ∈ Finset.range m, (X : Polynomial ℤ) ^ i
  have hcoeff : ∀ k, P.coeff k = if k < m then 1 else 0 := by
    intro k
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    by_cases hk : k < m
    · rw [if_pos hk, Finset.sum_eq_single k]
      · simp
      · intro i _ hik; rw [if_neg (Ne.symm hik)]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [if_neg (by omega)]
  have hsupp : P.support ⊆ Finset.range m := by
    intro k hk
    rw [Polynomial.mem_support_iff, hcoeff] at hk
    by_contra hnm
    rw [if_neg (by simpa [Finset.mem_range] using hnm)] at hk
    exact hk rfl
  change l1Norm P ≤ m
  unfold l1Norm
  calc ∑ i ∈ P.support, (P.coeff i).natAbs
      ≤ ∑ i ∈ P.support, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hcoeff]; split_ifs <;> norm_num
    _ = P.support.card := by simp
    _ ≤ (Finset.range m).card := Finset.card_le_card hsupp
    _ = m := Finset.card_range m

private lemma height_cyclotomic_prime {p : ℕ} (hp : p.Prime) :
    height (Polynomial.cyclotomic p ℤ) ≤ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Polynomial.cyclotomic_prime]
  exact height_geom_sum p

private lemma l1Norm_cyclotomic_prime {p : ℕ} (hp : p.Prime) :
    l1Norm (Polynomial.cyclotomic p ℤ) ≤ p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Polynomial.cyclotomic_prime]
  exact l1Norm_geom_sum p

/-! ### Part 3: General `(1 - xm a) * (1 - xm b)` recurrence & `Ncount` convolution -/

private noncomputable def xm (n : ℕ) : Polynomial ℤ := Polynomial.monomial n 1

private lemma xm_eq_X_pow (n : ℕ) : xm n = X ^ n :=
  (Polynomial.X_pow_eq_monomial n).symm

private lemma xm_mul (a b : ℕ) : xm a * xm b = xm (a + b) := by
  simp [xm, Polynomial.monomial_mul_monomial]

private lemma coeff_xm (n k : ℕ) : (xm n).coeff k = if k = n then 1 else 0 := by
  rw [xm_eq_X_pow, Polynomial.coeff_X_pow]

private lemma coeff_xm_mul (P : Polynomial ℤ) (a k : ℕ) :
    (xm a * P).coeff k = if a ≤ k then P.coeff (k - a) else 0 := by
  rw [xm_eq_X_pow, Polynomial.coeff_X_pow_mul']

private lemma height_xm_sub_one {n : ℕ} (hn : 0 < n) : height (xm n - 1) ≤ 1 := by
  rw [xm_eq_X_pow]; exact height_X_pow_sub_one hn

private lemma l1Norm_xm_sub_one {n : ℕ} (hn : 0 < n) : l1Norm (xm n - 1) ≤ 2 := by
  rw [xm_eq_X_pow]; exact l1Norm_X_pow_sub_one hn

private lemma l1Norm_one_sub_xm {n : ℕ} (hn : 0 < n) : l1Norm (1 - xm n) ≤ 2 := by
  rw [xm_eq_X_pow]; exact l1Norm_one_sub_X_pow hn

private lemma prod_cyclotomic_eq_xm_sub_one {n : ℕ} (hn : 0 < n) :
    ∏ d ∈ n.divisors, Polynomial.cyclotomic d ℤ = xm n - 1 := by
  rw [Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ, xm_eq_X_pow]

private lemma coeff_mul_one_sub_xm (P : Polynomial ℤ) (a k : ℕ) :
    (P * (1 - xm a)).coeff k = P.coeff k - (if a ≤ k then P.coeff (k - a) else 0) := by
  rw [mul_sub, mul_one, Polynomial.coeff_sub, mul_comm P (xm a), coeff_xm_mul]

private lemma coeff_mul_two_one_sub_xm (P : Polynomial ℤ) (a b k : ℕ) :
    (P * (1 - xm a) * (1 - xm b)).coeff k =
      P.coeff k - (if a ≤ k then P.coeff (k - a) else 0) -
      (if b ≤ k then P.coeff (k - b) else 0) +
      (if a + b ≤ k then P.coeff (k - a - b) else 0) := by
  rw [coeff_mul_one_sub_xm, coeff_mul_one_sub_xm]
  by_cases hb : b ≤ k
  · rw [if_pos hb, if_pos hb, coeff_mul_one_sub_xm]
    by_cases hab : a + b ≤ k
    · have ha : a ≤ k - b := by omega
      rw [if_pos ha, if_pos hab]
      have hsub : k - b - a = k - a - b := by omega
      rw [hsub]; ring
    · have ha : ¬ a ≤ k - b := by omega
      rw [if_neg ha, if_neg hab]; ring
  · have hab : ¬ a + b ≤ k := by omega
    rw [if_neg hb, if_neg hb, if_neg hab]; ring

private def Ncount (a b k : ℕ) : ℤ :=
  ∑ x ∈ Finset.range (k / a + 1), if b ∣ (k - a * x) then 1 else 0

private lemma Ncount_step_a {a : ℕ} (ha : 0 < a) (b k : ℕ) :
    Ncount a b k - (if a ≤ k then Ncount a b (k - a) else 0) = if b ∣ k then 1 else 0 := by
  unfold Ncount
  by_cases hk : a ≤ k
  · rw [if_pos hk]
    have hdiv : k / a = (k - a) / a + 1 := by
      rw [Nat.div_eq_sub_div ha hk]
    rw [hdiv, Finset.sum_range_succ']
    have hcongr : ∑ x ∈ Finset.range ((k - a) / a + 1),
        (if b ∣ (k - a * (x + 1)) then (1 : ℤ) else 0) =
        ∑ x ∈ Finset.range ((k - a) / a + 1),
        (if b ∣ (k - a - a * x) then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have : k - a * (x + 1) = k - a - a * x := by ring_nf; omega
      rw [this]
    rw [hcongr]
    simp
  · rw [if_neg hk, sub_zero]
    have hdiv : k / a = 0 := Nat.div_eq_of_lt (not_le.mp hk)
    rw [hdiv, zero_add, Finset.range_one, Finset.sum_singleton]
    simp

private lemma Ncount_recurrence {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    Ncount a b k - (if a ≤ k then Ncount a b (k - a) else 0) -
      (if b ≤ k then Ncount a b (k - b) else 0) +
      (if a + b ≤ k then Ncount a b (k - a - b) else 0) =
      if k = 0 then 1 else 0 := by
  have h1 := Ncount_step_a ha b k
  by_cases hbk : b ≤ k
  · have h2 := Ncount_step_a ha b (k - b)
    have hsub : (if a + b ≤ k then Ncount a b (k - a - b) else 0) =
        (if a ≤ k - b then Ncount a b (k - b - a) else 0) := by
      by_cases hab : a + b ≤ k
      · rw [if_pos hab, if_pos (by omega : a ≤ k - b)]
        congr 1; omega
      · rw [if_neg hab, if_neg (by omega : ¬ a ≤ k - b)]
    rw [if_pos hbk, hsub]
    have hdiff : (Ncount a b k - (if a ≤ k then Ncount a b (k - a) else 0)) -
        (Ncount a b (k - b) - (if a ≤ k - b then Ncount a b (k - b - a) else 0)) =
        (if b ∣ k then (1 : ℤ) else 0) - (if b ∣ (k - b) then 1 else 0) := by
      rw [h1, h2]
    have hdvd : b ∣ k ↔ b ∣ (k - b) := by
      rw [Nat.dvd_sub_self_right]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | h)
        · exact h
        · have : k = b := by omega
          rw [this]
    have hk0 : k ≠ 0 := by omega
    rw [if_neg hk0]
    have hzero : (if b ∣ k then (1 : ℤ) else 0) - (if b ∣ (k - b) then 1 else 0) = 0 := by
      by_cases h : b ∣ k
      · rw [if_pos h, if_pos (hdvd.mp h)]; ring
      · rw [if_neg h, if_neg (mt hdvd.mpr h)]; ring
    linarith
  · have hab : ¬ a + b ≤ k := by omega
    rw [if_neg hbk, if_neg hab]
    have hbdvd : b ∣ k ↔ k = 0 := by
      constructor
      · intro h
        by_contra hk0
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h
        omega
      · rintro rfl; exact dvd_zero b
    have hite : (if b ∣ k then (1 : ℤ) else 0) = if k = 0 then 1 else 0 := by
      by_cases h : b ∣ k
      · rw [if_pos h, if_pos (hbdvd.mp h)]
      · rw [if_neg h, if_neg (mt hbdvd.mpr h)]
    rw [hite] at h1
    linarith

private lemma Ncount_nonneg (a b k : ℕ) : 0 ≤ Ncount a b k := by
  unfold Ncount
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs <;> norm_num

private lemma Ncount_le_one {a b k : ℕ} (ha : 0 < a) (_hb : 0 < b) (hk : k < Nat.lcm a b) :
    Ncount a b k ≤ 1 := by
  unfold Ncount
  have hcard : ((Finset.range (k / a + 1)).filter (fun x => b ∣ (k - a * x))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hx hy
    have hax : a * x ≤ k := by
      have : x ≤ k / a := Nat.lt_succ_iff.mp hx.1
      calc a * x ≤ a * (k / a) := Nat.mul_le_mul_left a this
        _ ≤ k := Nat.mul_div_le k a
    have hay : a * y ≤ k := by
      have : y ≤ k / a := Nat.lt_succ_iff.mp hy.1
      calc a * y ≤ a * (k / a) := Nat.mul_le_mul_left a this
        _ ≤ k := Nat.mul_div_le k a
    wlog hxy : x ≤ y generalizing x y
    · exact (this y x hy hx hay hax (le_of_not_ge hxy)).symm
    have hdvd_b : b ∣ a * (y - x) := by
      have hsub : (k - a * x) - (k - a * y) = a * (y - x) := by
        rw [Nat.mul_sub]
        omega
      rw [← hsub]
      exact Nat.dvd_sub hx.2 hy.2
    have hdvd_a : a ∣ a * (y - x) := dvd_mul_right a _
    have hdvd_lcm : Nat.lcm a b ∣ a * (y - x) := Nat.lcm_dvd hdvd_a hdvd_b
    have hlt : a * (y - x) < Nat.lcm a b := by
      have : a * (y - x) ≤ a * y := Nat.mul_le_mul_left a (Nat.sub_le y x)
      omega
    have hzero : a * (y - x) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_lcm hlt
    have hyx : y - x = 0 := (mul_eq_zero.mp hzero).resolve_left ha.ne'
    omega
  have hsum : ∑ x ∈ Finset.range (k / a + 1), (if b ∣ (k - a * x) then (1 : ℤ) else 0) =
      (((Finset.range (k / a + 1)).filter (fun x => b ∣ (k - a * x))).card : ℤ) := by
    rw [Finset.sum_boole]
  rw [hsum]
  exact_mod_cast hcard

private lemma Ncount_eq_zero_of_not_dvd {d a b k : ℕ} (hda : d ∣ a) (hdb : d ∣ b)
    (hk : ¬ d ∣ k) : Ncount a b k = 0 := by
  unfold Ncount
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [if_neg]
  intro hbk
  have h1 : d ∣ k - a * x := dvd_trans hdb hbk
  have h2 : d ∣ a * x := dvd_mul_of_dvd_left hda x
  by_cases hax : a * x ≤ k
  · have := Nat.dvd_add h1 h2
    rw [Nat.sub_add_cancel hax] at this
    exact hk this
  · rw [Finset.mem_range] at hx
    have : a * x ≤ k := by
      calc a * x ≤ a * (k / a) := Nat.mul_le_mul_left a (Nat.lt_succ_iff.mp hx)
        _ ≤ k := Nat.mul_div_le k a
    exact hax this

private lemma coeff_eq_conv_Ncount {P G : Polynomial ℤ} {a b M : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hPG : ∀ k < M, (P * (1 - xm a) * (1 - xm b)).coeff k = G.coeff k) :
    ∀ k < M, P.coeff k = ∑ j ∈ Finset.range (k + 1), G.coeff j * Ncount a b (k - j) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have h1 := hPG k hk
    rw [coeff_mul_two_one_sub_xm] at h1
    let h : ℕ → ℤ := fun m => ∑ j ∈ Finset.range (m + 1), G.coeff j * Ncount a b (m - j)
    have hrec : h k - (if a ≤ k then h (k - a) else 0) -
        (if b ≤ k then h (k - b) else 0) +
        (if a + b ≤ k then h (k - a - b) else 0) = G.coeff k := by
      have hext : ∀ m ≤ k, h m = ∑ j ∈ Finset.range (k + 1),
          G.coeff j * (if j ≤ m then Ncount a b (m - j) else 0) := by
        intro m hmk
        dsimp [h]
        rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmk))]
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        · intro j _ hjm
          rw [if_neg (by simp only [Finset.mem_range] at hjm; omega), mul_zero]
      have ha_eq : (if a ≤ k then h (k - a) else 0) =
          ∑ j ∈ Finset.range (k + 1),
            G.coeff j * (if a ≤ k - j then Ncount a b (k - j - a) else 0) := by
        by_cases hak : a ≤ k
        · rw [if_pos hak, hext (k - a) (Nat.sub_le _ _)]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          by_cases h1 : j ≤ k - a
          · rw [if_pos h1, if_pos (by omega : a ≤ k - j)]
            congr 2; omega
          · rw [if_neg h1, if_neg (by omega : ¬ a ≤ k - j)]
        · rw [if_neg hak]
          symm; refine Finset.sum_eq_zero fun j _ => ?_
          rw [if_neg (by omega : ¬ a ≤ k - j), mul_zero]
      have hb_eq : (if b ≤ k then h (k - b) else 0) =
          ∑ j ∈ Finset.range (k + 1),
            G.coeff j * (if b ≤ k - j then Ncount a b (k - j - b) else 0) := by
        by_cases hbk : b ≤ k
        · rw [if_pos hbk, hext (k - b) (Nat.sub_le _ _)]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          by_cases h1 : j ≤ k - b
          · rw [if_pos h1, if_pos (by omega : b ≤ k - j)]
            congr 2; omega
          · rw [if_neg h1, if_neg (by omega : ¬ b ≤ k - j)]
        · rw [if_neg hbk]
          symm; refine Finset.sum_eq_zero fun j _ => ?_
          rw [if_neg (by omega : ¬ b ≤ k - j), mul_zero]
      have hab_eq : (if a + b ≤ k then h (k - a - b) else 0) =
          ∑ j ∈ Finset.range (k + 1),
            G.coeff j * (if a + b ≤ k - j then Ncount a b (k - j - a - b) else 0) := by
        by_cases habk : a + b ≤ k
        · rw [if_pos habk, hext (k - a - b) (by omega)]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          by_cases h1 : j ≤ k - a - b
          · rw [if_pos h1, if_pos (by omega : a + b ≤ k - j)]
            congr 2; omega
          · rw [if_neg h1, if_neg (by omega : ¬ a + b ≤ k - j)]
        · rw [if_neg habk]
          symm; refine Finset.sum_eq_zero fun j _ => ?_
          rw [if_neg (by omega : ¬ a + b ≤ k - j), mul_zero]
      rw [ha_eq, hb_eq, hab_eq]
      dsimp [h]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      have hsimp : ∀ j ∈ Finset.range (k + 1),
          G.coeff j * Ncount a b (k - j) -
            G.coeff j * (if a ≤ k - j then Ncount a b (k - j - a) else 0) -
            G.coeff j * (if b ≤ k - j then Ncount a b (k - j - b) else 0) +
            G.coeff j * (if a + b ≤ k - j then Ncount a b (k - j - a - b) else 0) =
          G.coeff j * (if k - j = 0 then 1 else 0) := by
        intro j _
        rw [← Ncount_recurrence ha hb (k - j)]
        ring
      rw [Finset.sum_congr rfl hsimp]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j hj hjk
        have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [if_neg (by omega), mul_zero]
      · simp
    have hpa : (if a ≤ k then P.coeff (k - a) else 0) = (if a ≤ k then h (k - a) else 0) := by
      split_ifs with hak
      · exact ih (k - a) (by omega) (by omega)
      · rfl
    have hpb : (if b ≤ k then P.coeff (k - b) else 0) = (if b ≤ k then h (k - b) else 0) := by
      split_ifs with hbk
      · exact ih (k - b) (by omega) (by omega)
      · rfl
    have hpab : (if a + b ≤ k then P.coeff (k - a - b) else 0) =
        (if a + b ≤ k then h (k - a - b) else 0) := by
      split_ifs with habk
      · exact ih (k - a - b) (by omega) (by omega)
      · rfl
    rw [hpa, hpb, hpab] at h1
    linarith

private lemma coeff_natAbs_le_l1Norm_of_two_sub {P G : Polynomial ℤ} {a b M : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hM : M ≤ Nat.lcm a b)
    (hPG : ∀ k < M, (P * (1 - xm a) * (1 - xm b)).coeff k = G.coeff k) :
    ∀ k < M, (P.coeff k).natAbs ≤ l1Norm G := by
  intro k hk
  rw [coeff_eq_conv_Ncount ha hb hPG k hk]
  refine (sum_natAbs_le_sum _ _).trans ?_
  calc ∑ j ∈ Finset.range (k + 1), (G.coeff j * Ncount a b (k - j)).natAbs
      ≤ ∑ j ∈ Finset.range (k + 1), (G.coeff j).natAbs := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Int.natAbs_mul]
        have h0 : 0 ≤ Ncount a b (k - j) := Ncount_nonneg a b _
        have h1 : Ncount a b (k - j) ≤ 1 := Ncount_le_one ha hb (by omega)
        have habs : (Ncount a b (k - j)).natAbs ≤ 1 := by omega
        calc (G.coeff j).natAbs * (Ncount a b (k - j)).natAbs
            ≤ (G.coeff j).natAbs * 1 := Nat.mul_le_mul_left _ habs
          _ = (G.coeff j).natAbs := mul_one _
    _ ≤ l1Norm G := by
        unfold l1Norm
        have hsub : (Finset.range (k + 1)).filter (fun j => j ∈ G.support) ⊆ G.support :=
          fun _ hj => (Finset.mem_filter.mp hj).2
        have hfeq : ∑ j ∈ Finset.range (k + 1), (G.coeff j).natAbs =
            ∑ j ∈ (Finset.range (k + 1)).filter (fun j => j ∈ G.support), (G.coeff j).natAbs := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hfj => ?_
          simp only [Finset.mem_filter, hj, true_and] at hfj
          rw [Polynomial.notMem_support_iff.mp hfj]
          simp
        rw [hfeq]
        exact Finset.sum_le_sum_of_subset hsub

/-! ### Cyclotomic identities for divisors of `156279` -/

private lemma prod_X_pow_sub_3 :
    Polynomial.cyclotomic 1 ℤ * Polynomial.cyclotomic 3 ℤ = xm 3 - 1 := by
  have h := prod_cyclotomic_eq_xm_sub_one (n := 3) (by norm_num)
  rw [divisors_3, Finset.prod_pair (by norm_num)] at h
  exact h

private lemma prod_X_pow_sub_113 :
    Polynomial.cyclotomic 1 ℤ * Polynomial.cyclotomic 113 ℤ = xm 113 - 1 := by
  have h := prod_cyclotomic_eq_xm_sub_one (n := 113) (by norm_num)
  rw [divisors_113, Finset.prod_pair (by norm_num)] at h
  exact h

private lemma prod_X_pow_sub_461 :
    Polynomial.cyclotomic 1 ℤ * Polynomial.cyclotomic 461 ℤ = xm 461 - 1 := by
  have h := prod_cyclotomic_eq_xm_sub_one (n := 461) (by norm_num)
  rw [divisors_461, Finset.prod_pair (by norm_num)] at h
  exact h

private lemma prod_X_pow_sub_339 :
    Polynomial.cyclotomic 1 ℤ * Polynomial.cyclotomic 3 ℤ *
      Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 339 ℤ = xm 339 - 1 := by
  have h := prod_cyclotomic_eq_xm_sub_one (n := 339) (by norm_num)
  rw [divisors_339] at h
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simpa only [mul_assoc] using h

private lemma prod_X_pow_sub_1383 :
    Polynomial.cyclotomic 1 ℤ * Polynomial.cyclotomic 3 ℤ *
      Polynomial.cyclotomic 461 ℤ * Polynomial.cyclotomic 1383 ℤ = xm 1383 - 1 := by
  have h := prod_cyclotomic_eq_xm_sub_one (n := 1383) (by norm_num)
  rw [divisors_1383] at h
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simpa only [mul_assoc] using h

private lemma prod_X_pow_sub_52093 :
    Polynomial.cyclotomic 1 ℤ * Polynomial.cyclotomic 113 ℤ *
      Polynomial.cyclotomic 461 ℤ * Polynomial.cyclotomic 52093 ℤ = xm 52093 - 1 := by
  have h := prod_cyclotomic_eq_xm_sub_one (n := 52093) (by norm_num)
  rw [divisors_52093] at h
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simpa only [mul_assoc] using h

private lemma prod_X_pow_sub_156279 :
    Polynomial.cyclotomic 1 ℤ * Polynomial.cyclotomic 3 ℤ *
      Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 339 ℤ *
      Polynomial.cyclotomic 461 ℤ * Polynomial.cyclotomic 1383 ℤ *
      Polynomial.cyclotomic 52093 ℤ * Polynomial.cyclotomic 156279 ℤ = xm 156279 - 1 := by
  have h := prod_cyclotomic_eq_xm_sub_one (n := 156279) (by norm_num)
  rw [divisors_156279] at h
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simpa only [mul_assoc] using h

private lemma height_cyclotomic_pq {p q N : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hN : N = p * q)
    (hid : Polynomial.cyclotomic N ℤ * (1 - xm p) * (1 - xm q) =
      (1 - X) * (1 - xm N)) :
    height (Polynomial.cyclotomic N ℤ) ≤ 1 := by
  subst hN
  have hdeg : (Polynomial.cyclotomic (p * q) ℤ).natDegree < p * q := by
    rw [Polynomial.natDegree_cyclotomic]
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.sub_lt hp.pos Nat.one_pos) (Nat.sub_lt hq.pos Nat.one_pos)
  have hPG : ∀ k < p * q,
      (Polynomial.cyclotomic (p * q) ℤ * (1 - xm p) * (1 - xm q)).coeff k =
        (1 - X : Polynomial ℤ).coeff k := by
    intro k hk
    rw [hid, coeff_mul_one_sub_xm, if_neg (not_le.mpr hk), sub_zero]
  rw [height_le_iff]
  intro k
  by_cases hk : k < p * q
  · rw [coeff_eq_conv_Ncount hp.pos hq.pos hPG k hk]
    have hlcm : Nat.lcm p q = p * q :=
      ((Nat.coprime_primes hp hq).mpr hpq).lcm_eq_mul
    have hconv : ∑ j ∈ Finset.range (k + 1), (1 - X : Polynomial ℤ).coeff j * Ncount p q (k - j) =
        Ncount p q k - (if 1 ≤ k then Ncount p q (k - 1) else 0) := by
      cases k with
      | zero => simp
      | succ m =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest : ∑ j ∈ Finset.range m,
            (1 - X : Polynomial ℤ).coeff (j + 2) * Ncount p q (m + 1 - (j + 2)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
          simp
        rw [hrest]
        simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
        ring
    rw [hconv]
    have h0a := Ncount_nonneg p q k
    have h1a := Ncount_le_one hp.pos hq.pos (by omega : k < Nat.lcm p q)
    split_ifs with hk1
    · have h0b := Ncount_nonneg p q (k - 1)
      have h1b := Ncount_le_one hp.pos hq.pos (by omega : k - 1 < Nat.lcm p q)
      omega
    · omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (not_lt.mp hk))]
    simp

private lemma one_sub_eq_neg_sub (a : Polynomial ℤ) : 1 - a = -(a - 1) := by abel

private lemma id_phi339 :
    Polynomial.cyclotomic 339 ℤ * (1 - xm 3) * (1 - xm 113) = (1 - X) * (1 - xm 339) := by
  rw [one_sub_eq_neg_sub (xm 3), one_sub_eq_neg_sub (xm 113),
      one_sub_eq_neg_sub X, one_sub_eq_neg_sub (xm 339),
      ← prod_X_pow_sub_3, ← prod_X_pow_sub_113, ← prod_X_pow_sub_339, ← Polynomial.cyclotomic_one ℤ]
  ring

private lemma id_phi1383 :
    Polynomial.cyclotomic 1383 ℤ * (1 - xm 3) * (1 - xm 461) = (1 - X) * (1 - xm 1383) := by
  rw [one_sub_eq_neg_sub (xm 3), one_sub_eq_neg_sub (xm 461),
      one_sub_eq_neg_sub X, one_sub_eq_neg_sub (xm 1383),
      ← prod_X_pow_sub_3, ← prod_X_pow_sub_461, ← prod_X_pow_sub_1383, ← Polynomial.cyclotomic_one ℤ]
  ring

private lemma id_phi52093 :
    Polynomial.cyclotomic 52093 ℤ * (1 - xm 113) * (1 - xm 461) = (1 - X) * (1 - xm 52093) := by
  rw [one_sub_eq_neg_sub (xm 113), one_sub_eq_neg_sub (xm 461),
      one_sub_eq_neg_sub X, one_sub_eq_neg_sub (xm 52093),
      ← prod_X_pow_sub_113, ← prod_X_pow_sub_461, ← prod_X_pow_sub_52093, ← Polynomial.cyclotomic_one ℤ]
  ring

private lemma height_phi339 : height (Polynomial.cyclotomic 339 ℤ) ≤ 1 :=
  height_cyclotomic_pq prime_3 prime_113 (by norm_num) (by norm_num) id_phi339

private lemma height_phi1383 : height (Polynomial.cyclotomic 1383 ℤ) ≤ 1 :=
  height_cyclotomic_pq prime_3 prime_461 (by norm_num) (by norm_num) id_phi1383

private lemma height_phi52093 : height (Polynomial.cyclotomic 52093 ℤ) ≤ 1 :=
  height_cyclotomic_pq prime_113 prime_461 (by norm_num) (by norm_num) id_phi52093

private lemma id_phi156279 :
    Polynomial.cyclotomic 156279 ℤ * (1 - xm 339) * (1 - xm 1383) * (1 - xm 52093) =
      (1 - xm 156279) * Polynomial.cyclotomic 3 ℤ * (1 - xm 113) * (1 - xm 461) := by
  rw [one_sub_eq_neg_sub (xm 339), one_sub_eq_neg_sub (xm 1383),
      one_sub_eq_neg_sub (xm 52093), one_sub_eq_neg_sub (xm 156279),
      one_sub_eq_neg_sub (xm 113), one_sub_eq_neg_sub (xm 461),
      ← prod_X_pow_sub_339, ← prod_X_pow_sub_1383, ← prod_X_pow_sub_52093,
      ← prod_X_pow_sub_156279, ← prod_X_pow_sub_113, ← prod_X_pow_sub_461]
  ring

private lemma deg_phi113 : (Polynomial.cyclotomic 113 ℤ).natDegree = 112 := by
  rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime prime_113]

private lemma deg_phi339 : (Polynomial.cyclotomic 339 ℤ).natDegree = 224 := by
  rw [Polynomial.natDegree_cyclotomic, show (339 : ℕ) = 3 * 113 by norm_num,
    Nat.totient_mul (by norm_num), Nat.totient_prime prime_3, Nat.totient_prime prime_113]

private lemma deg_phi461 : (Polynomial.cyclotomic 461 ℤ).natDegree = 460 := by
  rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime prime_461]

private lemma deg_phi1383 : (Polynomial.cyclotomic 1383 ℤ).natDegree = 920 := by
  rw [Polynomial.natDegree_cyclotomic, show (1383 : ℕ) = 3 * 461 by norm_num,
    Nat.totient_mul (by norm_num), Nat.totient_prime prime_3, Nat.totient_prime prime_461]

private lemma deg_phi52093 : (Polynomial.cyclotomic 52093 ℤ).natDegree = 51520 := by
  rw [Polynomial.natDegree_cyclotomic, show (52093 : ℕ) = 113 * 461 by norm_num,
    Nat.totient_mul (by norm_num), Nat.totient_prime prime_113, Nat.totient_prime prime_461]

private lemma deg_phi156279 : (Polynomial.cyclotomic 156279 ℤ).natDegree = 103040 := by
  rw [Polynomial.natDegree_cyclotomic, show (156279 : ℕ) = 3 * 113 * 461 by norm_num,
    Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
    Nat.totient_prime prime_3, Nat.totient_prime prime_113, Nat.totient_prime prime_461]

private lemma height_phi156279 : height (Polynomial.cyclotomic 156279 ℤ) ≤ 2 := by
  refine height_le_of_reverse _ 2 (Or.inl (cyclotomic_reverse 156279 (by norm_num))) ?_
  intro k hk
  rw [deg_phi156279] at hk
  have hklt : k < 52093 := by omega
  have hPG : ∀ m < 52093,
      (Polynomial.cyclotomic 156279 ℤ * (1 - xm 339) * (1 - xm 1383)).coeff m =
        (Polynomial.cyclotomic 3 ℤ * ((1 - xm 113) * (1 - xm 461))).coeff m := by
    intro m hm
    have h1 := congrArg (fun P => P.coeff m) id_phi156279
    rw [coeff_mul_one_sub_xm _ 52093, if_neg (not_le.mpr hm), sub_zero] at h1
    have hr : (1 - xm 156279) * Polynomial.cyclotomic 3 ℤ * (1 - xm 113) * (1 - xm 461) =
        (Polynomial.cyclotomic 3 ℤ * ((1 - xm 113) * (1 - xm 461))) * (1 - xm 156279) := by ac_rfl
    rw [hr, coeff_mul_one_sub_xm _ 156279, if_neg (by omega), sub_zero] at h1
    exact h1
  rw [coeff_eq_conv_Ncount (by norm_num) (by norm_num) hPG k hklt]
  let N3 : ℕ → ℤ := fun m =>
    Ncount 339 1383 m + (if 1 ≤ m then Ncount 339 1383 (m - 1) else 0) +
      (if 2 ≤ m then Ncount 339 1383 (m - 2) else 0)
  have hN3_bounds : ∀ m < 52093, 0 ≤ N3 m ∧ N3 m ≤ 1 := by
    intro m hm
    have hlcm : Nat.lcm 339 1383 = 156279 := by decide
    have h00 := Ncount_nonneg 339 1383 m
    have h01 := Ncount_nonneg 339 1383 (m - 1)
    have h02 := Ncount_nonneg 339 1383 (m - 2)
    have h10 := Ncount_le_one (a := 339) (b := 1383) (k := m) (by norm_num) (by norm_num) (by omega)
    have h11 := Ncount_le_one (a := 339) (b := 1383) (k := m - 1) (by norm_num) (by norm_num) (by omega)
    have h12 := Ncount_le_one (a := 339) (b := 1383) (k := m - 2) (by norm_num) (by norm_num) (by omega)
    dsimp only [N3]
    by_cases hm0 : 3 ∣ m
    · have hz1 : 1 ≤ m → Ncount 339 1383 (m - 1) = 0 := fun h1 =>
        Ncount_eq_zero_of_not_dvd (d := 3) (by norm_num) (by norm_num) (by omega)
      have hz2 : 2 ≤ m → Ncount 339 1383 (m - 2) = 0 := fun h2 =>
        Ncount_eq_zero_of_not_dvd (d := 3) (by norm_num) (by norm_num) (by omega)
      by_cases h1 : 1 ≤ m <;> by_cases h2 : 2 ≤ m
      · rw [if_pos h1, if_pos h2, hz1 h1, hz2 h2]; omega
      · rw [if_pos h1, if_neg h2, hz1 h1]; omega
      · omega
      · rw [if_neg h1, if_neg h2]; omega
    · have hz0 : Ncount 339 1383 m = 0 :=
        Ncount_eq_zero_of_not_dvd (d := 3) (by norm_num) (by norm_num) hm0
      by_cases hm1 : 1 ≤ m ∧ 3 ∣ (m - 1)
      · have hz2 : 2 ≤ m → Ncount 339 1383 (m - 2) = 0 := fun h2 =>
          Ncount_eq_zero_of_not_dvd (d := 3) (by norm_num) (by norm_num) (by omega)
        by_cases h1 : 1 ≤ m <;> by_cases h2 : 2 ≤ m
        · rw [if_pos h1, if_pos h2, hz0, hz2 h2]; omega
        · rw [if_pos h1, if_neg h2, hz0]; omega
        · omega
        · rw [if_neg h1, if_neg h2, hz0]; omega
      · have hz1 : 1 ≤ m → Ncount 339 1383 (m - 1) = 0 := fun h1 =>
          Ncount_eq_zero_of_not_dvd (d := 3) (by norm_num) (by norm_num) (fun h => hm1 ⟨h1, h⟩)
        by_cases h1 : 1 ≤ m <;> by_cases h2 : 2 ≤ m
        · rw [if_pos h1, if_pos h2, hz0, hz1 h1]; omega
        · rw [if_pos h1, if_neg h2, hz0, hz1 h1]; omega
        · omega
        · rw [if_neg h1, if_neg h2, hz0]; omega
  let H : Polynomial ℤ := (1 - xm 113) * (1 - xm 461)
  have hPhi3 : Polynomial.cyclotomic 3 ℤ = 1 + X + X ^ 2 := by
    rw [Polynomial.cyclotomic_three]; ring
  have hcoeff_prod : ∀ j, (Polynomial.cyclotomic 3 ℤ * H).coeff j =
      H.coeff j + (if 1 ≤ j then H.coeff (j - 1) else 0) +
        (if 2 ≤ j then H.coeff (j - 2) else 0) := by
    intro j
    rw [hPhi3, add_mul, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_add,
      show X * H = X ^ 1 * H by simp, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
  have hsum_eq : ∑ j ∈ Finset.range (k + 1), (Polynomial.cyclotomic 3 ℤ * H).coeff j * Ncount 339 1383 (k - j) =
      ∑ j ∈ Finset.range (k + 1), H.coeff j * N3 (k - j) := by
    simp_rw [hcoeff_prod, add_mul, Finset.sum_add_distrib]
    have hs1 : ∑ j ∈ Finset.range (k + 1),
        (if 1 ≤ j then H.coeff (j - 1) else 0) * Ncount 339 1383 (k - j) =
        ∑ j ∈ Finset.range (k + 1),
          H.coeff j * (if 1 ≤ k - j then Ncount 339 1383 (k - j - 1) else 0) := by
      cases k with
      | zero => simp
      | succ m =>
        conv_lhs => rw [Finset.sum_range_succ']
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [Nat.not_le.mpr Nat.zero_lt_one, if_false, zero_mul, add_zero,
          Nat.sub_self, mul_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j < m + 1 := Finset.mem_range.mp hj
        rw [if_pos (Nat.succ_le_succ (Nat.zero_le j)), Nat.add_sub_cancel,
          if_pos (by omega : 1 ≤ m + 1 - j)]
        have : m + 1 - (j + 1) = m + 1 - j - 1 := by omega
        rw [this]
    have hs2 : ∑ j ∈ Finset.range (k + 1),
        (if 2 ≤ j then H.coeff (j - 2) else 0) * Ncount 339 1383 (k - j) =
        ∑ j ∈ Finset.range (k + 1),
          H.coeff j * (if 2 ≤ k - j then Ncount 339 1383 (k - j - 2) else 0) := by
      cases k with
      | zero => simp
      | succ m =>
        cases m with
        | zero => simp [Finset.sum_range_succ]
        | succ r =>
          conv_lhs => rw [Finset.sum_range_succ', Finset.sum_range_succ']
          conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
          simp only [show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega,
            show ¬ (2 ≤ r + 2 - (r + 2)) by omega, show ¬ (2 ≤ r + 2 - (r + 1)) by omega,
            if_false, zero_mul, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjr : j < r + 1 := Finset.mem_range.mp hj
          rw [if_pos (by omega : 2 ≤ j + 2), show j + 2 - 2 = j by omega,
            if_pos (by omega : 2 ≤ r + 2 - j)]
          have : r + 2 - (j + 2) = r + 2 - j - 2 := by omega
          rw [this]
    rw [hs1, hs2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [N3]; ring
  rw [hsum_eq]
  have hHexp : H = 1 - xm 113 - xm 461 + xm 574 := by
    dsimp only [H]
    rw [sub_mul, one_mul, mul_sub, mul_one, xm_mul]
    have : 113 + 461 = 574 := by norm_num
    rw [this]; abel
  have hHcoeff : ∀ j, H.coeff j =
      (if j = 0 then (1 : ℤ) else 0) - (if j = 113 then 1 else 0) -
      (if j = 461 then 1 else 0) + (if j = 574 then 1 else 0) := by
    intro j
    rw [hHexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, coeff_xm]
  have hfinal : ∑ j ∈ Finset.range (k + 1), H.coeff j * N3 (k - j) =
      N3 k - (if 113 ≤ k then N3 (k - 113) else 0) -
      (if 461 ≤ k then N3 (k - 461) else 0) +
      (if 574 ≤ k then N3 (k - 574) else 0) := by
    simp_rw [hHcoeff, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hpt : ∀ c : ℕ, ∑ j ∈ Finset.range (k + 1), (if j = c then (1 : ℤ) else 0) * N3 (k - j) =
        if c ≤ k then N3 (k - c) else 0 := by
      intro c
      by_cases hc : c ≤ k
      · rw [if_pos hc, Finset.sum_eq_single c]
        · simp
        · intro j _ hjc; rw [if_neg hjc, zero_mul]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)) h
      · rw [if_neg hc]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [if_neg (by omega), zero_mul]
    rw [hpt 0, hpt 113, hpt 461, hpt 574]
    simp
  rw [hfinal]
  have h0 := hN3_bounds k hklt
  have h1 := hN3_bounds (k - 113) (by omega)
  have h2 := hN3_bounds (k - 461) (by omega)
  have h3 := hN3_bounds (k - 574) (by omega)
  split_ifs <;> omega

/-! ### Algebraic bounds for `0xd4` (height ≤ 678) and `0xe8` (height ≤ 1350) -/

private lemma height_0xd4 :
    height (Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ *
      Polynomial.cyclotomic 52093 ℤ * Polynomial.cyclotomic 156279 ℤ) ≤ 678 := by
  let P := Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ *
    Polynomial.cyclotomic 52093 ℤ * Polynomial.cyclotomic 156279 ℤ
  let G := Polynomial.cyclotomic 3 ℤ * (1 - xm 461) * Polynomial.cyclotomic 113 ℤ
  have hid : P * (1 - xm 339) * (1 - xm 1383) = (1 - xm 156279) * G := by
    dsimp only [P, G]
    rw [one_sub_eq_neg_sub (xm 339), one_sub_eq_neg_sub (xm 1383),
        one_sub_eq_neg_sub (xm 461), one_sub_eq_neg_sub (xm 156279),
        ← prod_X_pow_sub_339, ← prod_X_pow_sub_1383, ← prod_X_pow_sub_461, ← prod_X_pow_sub_156279]
    ring
  have hdeg : P.natDegree < 156279 := by
    dsimp only [P]
    have h1 := Polynomial.natDegree_mul_le (p := Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ *
      Polynomial.cyclotomic 52093 ℤ) (q := Polynomial.cyclotomic 156279 ℤ)
    have h2 := Polynomial.natDegree_mul_le (p := Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ)
      (q := Polynomial.cyclotomic 52093 ℤ)
    have h3 := Polynomial.natDegree_mul_le (p := Polynomial.cyclotomic 113 ℤ) (q := Polynomial.cyclotomic 461 ℤ)
    have hd1 := deg_phi113
    have hd2 := deg_phi461
    have hd3 := deg_phi52093
    have hd4 := deg_phi156279
    omega
  have hl1 : l1Norm G ≤ 678 := by
    have h1 := l1Norm_mul_le (Polynomial.cyclotomic 3 ℤ * (1 - xm 461)) (Polynomial.cyclotomic 113 ℤ)
    have h2 := l1Norm_mul_le (Polynomial.cyclotomic 3 ℤ) (1 - xm 461)
    have ha := l1Norm_cyclotomic_prime prime_3
    have hb := l1Norm_one_sub_xm (n := 461) (by norm_num)
    have hc := l1Norm_cyclotomic_prime prime_113
    nlinarith
  have hPG : ∀ k < 156279, (P * (1 - xm 339) * (1 - xm 1383)).coeff k = G.coeff k := by
    intro k hk
    rw [hid, mul_comm (1 - xm 156279), coeff_mul_one_sub_xm, if_neg (not_le.mpr hk), sub_zero]
  rw [height_le_iff]
  intro k
  by_cases hk : k < 156279
  · exact (coeff_natAbs_le_l1Norm_of_two_sub (by norm_num) (by norm_num) (by decide) hPG k hk).trans hl1
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (not_lt.mp hk))]
    simp

private lemma height_0xe8 :
    height (Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ *
      Polynomial.cyclotomic 52093 ℤ * Polynomial.cyclotomic 156279 ℤ) ≤ 1350 := by
  let P := Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ *
    Polynomial.cyclotomic 52093 ℤ * Polynomial.cyclotomic 156279 ℤ
  let G := (1 - X) * (Polynomial.cyclotomic 3 ℤ * Polynomial.cyclotomic 1383 ℤ) *
    Polynomial.cyclotomic 339 ℤ
  have hid : P * (1 - xm 339) * (1 - xm 1383) = (1 - xm 156279) * G := by
    dsimp only [P, G]
    rw [one_sub_eq_neg_sub X, one_sub_eq_neg_sub (xm 339), one_sub_eq_neg_sub (xm 1383),
        one_sub_eq_neg_sub (xm 156279), ← Polynomial.cyclotomic_one ℤ,
        ← prod_X_pow_sub_339, ← prod_X_pow_sub_1383, ← prod_X_pow_sub_156279]
    ring
  have hdeg : P.natDegree < 156279 := by
    dsimp only [P]
    have h1 := Polynomial.natDegree_mul_le (p := Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ *
      Polynomial.cyclotomic 52093 ℤ) (q := Polynomial.cyclotomic 156279 ℤ)
    have h2 := Polynomial.natDegree_mul_le (p := Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ)
      (q := Polynomial.cyclotomic 52093 ℤ)
    have h3 := Polynomial.natDegree_mul_le (p := Polynomial.cyclotomic 339 ℤ) (q := Polynomial.cyclotomic 1383 ℤ)
    have hd1 := deg_phi339
    have hd2 := deg_phi1383
    have hd3 := deg_phi52093
    have hd4 := deg_phi156279
    omega
  have hl1 : l1Norm G ≤ 1350 := by
    have h1 := l1Norm_mul_le ((1 - X) * (Polynomial.cyclotomic 3 ℤ * Polynomial.cyclotomic 1383 ℤ))
      (Polynomial.cyclotomic 339 ℤ)
    have h2 := l1Norm_mul_le (1 - X) (Polynomial.cyclotomic 3 ℤ * Polynomial.cyclotomic 1383 ℤ)
    have ha : l1Norm (1 - X : Polynomial ℤ) ≤ 2 := by
      simpa using l1Norm_one_sub_X_pow (n := 1) Nat.one_pos
    have hb : l1Norm (Polynomial.cyclotomic 3 ℤ * Polynomial.cyclotomic 1383 ℤ) ≤ 3 := by
      have hexp := Polynomial.cyclotomic_expand_eq_cyclotomic_mul prime_461 (n := 3) (by norm_num) ℤ
      rw [show 3 * 461 = 1383 by norm_num, mul_comm] at hexp
      rw [← hexp, l1Norm_expand _ (by norm_num)]
      exact l1Norm_cyclotomic_prime prime_3
    have hc : l1Norm (Polynomial.cyclotomic 339 ℤ) ≤ 225 := by
      have hd := deg_phi339
      have := l1Norm_le_mul_height (Polynomial.cyclotomic 339 ℤ)
      have := height_phi339
      nlinarith
    nlinarith
  have hPG : ∀ k < 156279, (P * (1 - xm 339) * (1 - xm 1383)).coeff k = G.coeff k := by
    intro k hk
    rw [hid, mul_comm (1 - xm 156279), coeff_mul_one_sub_xm, if_neg (not_le.mpr hk), sub_zero]
  rw [height_le_iff]
  intro k
  by_cases hk : k < 156279
  · exact (coeff_natAbs_le_l1Norm_of_two_sub (by norm_num) (by norm_num) (by decide) hPG k hk).trans hl1
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (not_lt.mp hk))]
    simp

/-! ### Part 4: Periodic `A(r0) + c(j)` framework for `0x68`, `0x69`, `0x94` -/

private def sumRange (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumRange f n + f n

private lemma sumRange_eq_finset (f : ℕ → ℤ) (n : ℕ) :
    sumRange f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp [sumRange, Finset.sum_range_succ, ih]

private def uRec (g : ℕ → ℤ) : ℕ → ℤ
  | k => g k + if h : 113 ≤ k then uRec g (k - 113) else 0
termination_by k => k

private def hRec (g : ℕ → ℤ) : ℕ → ℤ
  | k => uRec g k + if h : 461 ≤ k then hRec g (k - 461) else 0
termination_by k => k

private lemma uRec_eq (g : ℕ → ℤ) (k : ℕ) :
    uRec g k = g k + if 113 ≤ k then uRec g (k - 113) else 0 := by
  rw [uRec]; simp only [dite_eq_ite]

private lemma hRec_eq (g : ℕ → ℤ) (k : ℕ) :
    hRec g k = uRec g k + if 461 ≤ k then hRec g (k - 461) else 0 := by
  rw [hRec]; simp only [dite_eq_ite]

private lemma hRec_step (g : ℕ → ℤ) (k : ℕ) :
    hRec g k - (if 113 ≤ k then hRec g (k - 113) else 0) -
      (if 461 ≤ k then hRec g (k - 461) else 0) +
      (if 113 + 461 ≤ k then hRec g (k - 113 - 461) else 0) = g k := by
  have h0 := hRec_eq g k
  have hu := uRec_eq g k
  by_cases h1 : 113 ≤ k
  · have h113 := hRec_eq g (k - 113)
    rw [if_pos h1] at hu ⊢
    by_cases h2 : 113 + 461 ≤ k
    · have h461 : 461 ≤ k := by omega
      have h461' : 461 ≤ k - 113 := by omega
      rw [if_pos h461] at h0 ⊢
      rw [if_pos h461'] at h113
      rw [if_pos h2]
      linarith
    · rw [if_neg h2]
      have h461' : ¬ 461 ≤ k - 113 := by omega
      rw [if_neg h461'] at h113
      by_cases h461 : 461 ≤ k
      · rw [if_pos h461] at h0 ⊢; linarith
      · rw [if_neg h461] at h0 ⊢; linarith
  · have h2 : ¬ 113 + 461 ≤ k := by omega
    have h461 : ¬ 461 ≤ k := by omega
    rw [if_neg h1] at hu ⊢
    rw [if_neg h461] at h0 ⊢
    rw [if_neg h2]
    linarith

private lemma seq_eq_hRec {f g : ℕ → ℤ} {M : ℕ}
    (hrec : ∀ k < M,
      f k - (if 113 ≤ k then f (k - 113) else 0) -
      (if 461 ≤ k then f (k - 461) else 0) +
      (if 113 + 461 ≤ k then f (k - 113 - 461) else 0) = g k) :
    ∀ k < M, f k = hRec g k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have h1 := hrec k hk
    have h2 := hRec_step g k
    have ha : (if 113 ≤ k then f (k - 113) else 0) = (if 113 ≤ k then hRec g (k - 113) else 0) := by
      split_ifs with h
      · exact ih _ (by omega) (by omega)
      · rfl
    have hb : (if 461 ≤ k then f (k - 461) else 0) = (if 461 ≤ k then hRec g (k - 461) else 0) := by
      split_ifs with h
      · exact ih _ (by omega) (by omega)
      · rfl
    have hab : (if 113 + 461 ≤ k then f (k - 113 - 461) else 0) =
        (if 113 + 461 ≤ k then hRec g (k - 113 - 461) else 0) := by
      split_ifs with h
      · exact ih _ (by omega) (by omega)
      · rfl
    rw [ha, hb, hab] at h1
    linarith

private lemma uRec_eq_sum (g : ℕ → ℤ) (k : ℕ) :
    uRec g k = ∑ j ∈ Finset.range (k / 113 + 1), g (k % 113 + 113 * j) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [uRec_eq]
    by_cases hk : 113 ≤ k
    · rw [if_pos hk, ih (k - 113) (by omega)]
      have hdiv : k / 113 = (k - 113) / 113 + 1 := Nat.div_eq_sub_div (by norm_num) hk
      have hmod : (k - 113) % 113 = k % 113 := by omega
      rw [hdiv, hmod]
      conv_rhs => rw [Finset.sum_range_succ]
      have hlast : k % 113 + 113 * ((k - 113) / 113 + 1) = k := by omega
      rw [hlast]
      ring
    · rw [if_neg hk, add_zero]
      have hdiv : k / 113 = 0 := Nat.div_eq_of_lt (not_le.mp hk)
      have hmod : k % 113 = k := Nat.mod_eq_of_lt (not_le.mp hk)
      rw [hdiv, hmod]
      simp

private def uPer (g : ℕ → ℤ) (J r : ℕ) : ℤ :=
  sumRange (fun j => g (r % 113 + 113 * j)) J

private lemma uRec_eq_uPer {g : ℕ → ℤ} {K J : ℕ}
    (hg : ∀ k, K * 461 ≤ k → g k = 0) (hJ : K * 461 ≤ 113 * J)
    {m : ℕ} (hm : K * 461 ≤ m) :
    uRec g m = uPer g J (m % 113) := by
  rw [uRec_eq_sum, uPer, sumRange_eq_finset, Nat.mod_mod]
  have h1 : ∀ j, J ≤ j → g (m % 113 + 113 * j) = 0 := by
    intro j hj; apply hg; omega
  have h2 : ∀ j, m / 113 + 1 ≤ j → g (m % 113 + 113 * j) = 0 := by
    intro j hj; apply hg
    have : m < m % 113 + 113 * j := by omega
    omega
  by_cases hle : m / 113 + 1 ≤ J
  · refine Finset.sum_subset (Finset.range_mono hle) fun j _ hj => ?_
    exact h2 j (by simp only [Finset.mem_range] at hj; omega)
  · symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    exact h1 j (by simp only [Finset.mem_range] at hj; omega)

private lemma hRec_eq_sum (g : ℕ → ℤ) (r0 k : ℕ) (hr0 : r0 < 461) :
    hRec g (r0 + 461 * k) = ∑ t ∈ Finset.range (k + 1), uRec g (r0 + 461 * t) := by
  induction k with
  | zero =>
    rw [mul_zero, add_zero, hRec_eq, if_neg (not_le.mpr hr0), add_zero]
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    conv_lhs => rw [hRec_eq]
    have hge : 461 ≤ r0 + 461 * (k + 1) := by omega
    rw [if_pos hge]
    have hsub : r0 + 461 * (k + 1) - 461 = r0 + 461 * k := by omega
    rw [hsub]
    ring

private def cSum (g : ℕ → ℤ) (J n : ℕ) : ℤ :=
  sumRange (fun t => uPer g J ((461 * t) % 113)) n

private lemma cSum_period {g : ℕ → ℤ} {J : ℕ} (h0 : cSum g J 113 = 0) :
    ∀ n : ℕ, cSum g J (n + 113) = cSum g J n := by
  intro n
  induction n with
  | zero => rw [zero_add, h0]; rfl
  | succ n ih =>
    unfold cSum at ih ⊢
    rw [show n + 1 + 113 = (n + 113) + 1 by omega]
    conv_lhs => rw [sumRange]
    conv_rhs => rw [sumRange]
    rw [ih]
    have hmod : (461 * (n + 113)) % 113 = (461 * n) % 113 := by omega
    rw [hmod]

private lemma cSum_mod {g : ℕ → ℤ} {J : ℕ} (h0 : cSum g J 113 = 0) (n : ℕ) :
    cSum g J n = cSum g J (n % 113) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 113
    · rw [Nat.mod_eq_of_lt hn]
    · have hsub : n = (n - 113) + 113 := by omega
      conv_lhs => rw [hsub, cSum_period h0]
      rw [ih (n - 113) (by omega)]
      have hmod : (n - 113) % 113 = n % 113 := by omega
      rw [hmod]

private lemma hRec_periodic_formula {g : ℕ → ℤ} {K J : ℕ}
    (hg : ∀ k, K * 461 ≤ k → g k = 0) (hJ : K * 461 ≤ 113 * J)
    (hc0 : cSum g J 113 = 0) (r0 k : ℕ) (hr0 : r0 < 461) (hk : K ≤ k) :
    let p0 := (r0 * 88) % 113
    hRec g (r0 + 461 * k) =
      (sumRange (fun t => uRec g (r0 + 461 * t)) K - cSum g J ((p0 + K) % 113)) +
        cSum g J ((p0 + k + 1) % 113) := by
  intro p0
  rw [hRec_eq_sum g r0 k hr0]
  have hsplit : ∑ t ∈ Finset.range (k + 1), uRec g (r0 + 461 * t) =
      ∑ t ∈ Finset.range K, uRec g (r0 + 461 * t) +
      ∑ t ∈ Finset.Ico K (k + 1), uRec g (r0 + 461 * t) := by
    rw [Finset.sum_range_add_sum_Ico _ (by omega)]
  rw [hsplit, sumRange_eq_finset]
  have htail : ∑ t ∈ Finset.Ico K (k + 1), uRec g (r0 + 461 * t) =
      cSum g J (p0 + k + 1) - cSum g J (p0 + K) := by
    have hcongr : ∑ t ∈ Finset.Ico K (k + 1), uRec g (r0 + 461 * t) =
        ∑ t ∈ Finset.Ico K (k + 1), uPer g J ((461 * (p0 + t)) % 113) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have htK : K ≤ t := (Finset.mem_Ico.mp ht).1
      rw [uRec_eq_uPer hg hJ (by nlinarith)]
      have hmod : (r0 + 461 * t) % 113 = (461 * (p0 + t)) % 113 := by
        dsimp only [p0]
        have h88 : (461 * 88) % 113 = 1 := by decide
        have h1 : (461 * ((r0 * 88) % 113) + 461 * t) % 113 = (461 * (r0 * 88) + 461 * t) % 113 := by
          simp [Nat.add_mod, Nat.mul_mod]
        symm
        rw [mul_add, h1]
        have h2 : 461 * (r0 * 88) = r0 * (461 * 88) := by ring
        rw [h2, Nat.add_mod, Nat.mul_mod r0, h88, mul_one, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod]
    rw [hcongr]
    have hshift : ∑ t ∈ Finset.Ico K (k + 1), uPer g J ((461 * (p0 + t)) % 113) =
        ∑ s ∈ Finset.Ico (p0 + K) (p0 + k + 1), uPer g J ((461 * s) % 113) := by
      have h1 := Finset.sum_Ico_add (fun s => uPer g J ((461 * s) % 113)) K (k + 1) p0
      have h2 : K + p0 = p0 + K := by omega
      have h3 : k + 1 + p0 = p0 + k + 1 := by omega
      rw [h2, h3] at h1
      exact h1
    rw [hshift]
    unfold cSum
    rw [sumRange_eq_finset, sumRange_eq_finset]
    have := Finset.sum_range_add_sum_Ico (fun s => uPer g J ((461 * s) % 113)) (m := p0 + K) (n := p0 + k + 1) (by omega)
    linarith
  rw [htail, cSum_mod hc0 (p0 + k + 1), cSum_mod hc0 (p0 + K)]
  ring

/-! ### Fast depth-9 divide-and-conquer verifier for `cSum` and `A(r0)` -/

private def checkPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => checkPow2 f d lo && checkPow2 f d (lo + 2 ^ d)

private lemma checkPow2_sound (f : ℕ → Bool) :
    ∀ d lo, checkPow2 f d lo = true → ∀ k < 2 ^ d, f (lo + k) = true := by
  intro d
  induction d with
  | zero =>
    intro lo h k hk
    have : k = 0 := by omega
    subst this
    simpa [checkPow2] using h
  | succ d ih =>
    intro lo h k hk
    simp only [checkPow2, Bool.and_eq_true] at h
    by_cases hlt : k < 2 ^ d
    · exact ih lo h.1 k hlt
    · have h1 := ih (lo + 2 ^ d) h.2 (k - 2 ^ d) (by rw [pow_succ] at hk; omega)
      rwa [show lo + 2 ^ d + (k - 2 ^ d) = lo + k by omega] at h1

private def checkCStep (g : ℕ → ℤ) (J : ℕ) (cs : List ℤ) (j : ℕ) : Bool :=
  if 112 ≤ j then true
  else decide (cs.getD (j + 1) 0 = cs.getD j 0 + uPer g J ((461 * j) % 113))

private lemma cLit_eq_cSum {g : ℕ → ℤ} {J : ℕ} {cs : List ℤ}
    (h0 : cs.getD 0 0 = 0)
    (hstep : checkPow2 (checkCStep g J cs) 7 0 = true) :
    ∀ j < 113, cs.getD j 0 = cSum g J j := by
  intro j
  induction j with
  | zero => intro _; simpa [cSum, sumRange] using h0
  | succ j ih =>
    intro hj
    have hs := checkPow2_sound (checkCStep g J cs) 7 0 hstep j (by omega)
    simp only [zero_add, checkCStep, if_neg (by omega : ¬ 112 ≤ j), decide_eq_true_eq] at hs
    rw [hs, ih (by omega)]
    rfl

private def checkCBound (cs : List ℤ) (lo hi : ℤ) (j : ℕ) : Bool :=
  if 113 ≤ j then true
  else decide (lo ≤ cs.getD j 0 ∧ cs.getD j 0 ≤ hi)

private def uFast (g : ℕ → ℤ) (k : ℕ) : ℤ :=
  sumRange (fun j => g (k % 113 + 113 * j)) (k / 113 + 1)

private lemma uFast_eq_uRec (g : ℕ → ℤ) (k : ℕ) : uFast g k = uRec g k := by
  rw [uFast, sumRange_eq_finset, uRec_eq_sum]

private def checkTransAndSum (g : ℕ → ℤ) (B r0 : ℕ) : ℕ → ℕ → ℤ → Option ℤ
  | 0, _, acc => some acc
  | rem + 1, t, acc =>
    let acc' := acc + uFast g (r0 + 461 * t)
    if acc'.natAbs ≤ B then checkTransAndSum g B r0 rem (t + 1) acc' else none

private lemma checkTransAndSum_sound (g : ℕ → ℤ) (B r0 : ℕ) :
    ∀ rem t acc res, checkTransAndSum g B r0 rem t acc = some res →
      res = acc + ∑ s ∈ Finset.range rem, uRec g (r0 + 461 * (t + s)) ∧
      ∀ j < rem, (acc + ∑ s ∈ Finset.range (j + 1), uRec g (r0 + 461 * (t + s))).natAbs ≤ B := by
  intro rem
  induction rem with
  | zero =>
    intro t acc res h
    simp only [checkTransAndSum, Option.some.injEq] at h
    exact ⟨by simp [h], fun _ hj => by omega⟩
  | succ rem ih =>
    intro t acc res h
    simp only [checkTransAndSum] at h
    split_ifs at h with hle
    have hih := ih (t + 1) (acc + uFast g (r0 + 461 * t)) res h
    rw [uFast_eq_uRec] at hle hih
    constructor
    · rw [hih.1, Finset.sum_range_succ']
      simp only [add_zero]
      have hcongr : ∑ s ∈ Finset.range rem, uRec g (r0 + 461 * (t + (s + 1))) =
          ∑ s ∈ Finset.range rem, uRec g (r0 + 461 * (t + 1 + s)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have : t + (s + 1) = t + 1 + s := by omega
        rw [this]
      rw [hcongr]; ring
    · intro j hj
      cases j with
      | zero => simpa [Finset.sum_range_succ] using hle
      | succ j =>
        have h1 := hih.2 j (by omega)
        have hsum : acc + ∑ s ∈ Finset.range (j + 1 + 1), uRec g (r0 + 461 * (t + s)) =
            (acc + uRec g (r0 + 461 * t)) +
            ∑ s ∈ Finset.range (j + 1), uRec g (r0 + 461 * (t + 1 + s)) := by
          rw [Finset.sum_range_succ']
          simp only [add_zero]
          have hcongr : ∑ s ∈ Finset.range (j + 1), uRec g (r0 + 461 * (t + (s + 1))) =
              ∑ s ∈ Finset.range (j + 1), uRec g (r0 + 461 * (t + 1 + s)) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            have : t + (s + 1) = t + 1 + s := by omega
            rw [this]
          rw [hcongr]; ring
        rw [hsum]
        exact h1

private def checkR0One (g : ℕ → ℤ) (cs : List ℤ) (K : ℕ) (loA hiA : ℤ) (B r0 : ℕ) : Bool :=
  if 461 ≤ r0 then true
  else
    match checkTransAndSum g B r0 K 0 0 with
    | none => false
    | some T =>
      let p0 := (r0 * 88) % 113
      let A := T - cs.getD ((p0 + K) % 113) 0
      decide (loA ≤ A ∧ A ≤ hiA)

private def checkCOnly (g : ℕ → ℤ) (cs : List ℤ) (J : ℕ) (loA hiA loC hiC : ℤ) (B : ℕ) : Bool :=
  decide (cs.getD 0 0 = 0) &&
  checkPow2 (checkCStep g J cs) 7 0 &&
  decide (cs.getD 112 0 + uPer g J ((461 * 112) % 113) = 0) &&
  checkPow2 (checkCBound cs loC hiC) 7 0 &&
  decide (-(B : ℤ) ≤ loA + loC ∧ hiA + hiC ≤ (B : ℤ))

private lemma hRec_bound_of_chunks {g : ℕ → ℤ} {cs : List ℤ} {K J : ℕ}
    {loA hiA loC hiC : ℤ} {B : ℕ}
    (hg : ∀ k, K * 461 ≤ k → g k = 0) (hJ : K * 461 ≤ 113 * J)
    (hC : checkCOnly g cs J loA hiA loC hiC B = true)
    (hR0 : checkPow2 (checkR0One g cs K loA hiA B) 7 0 = true)
    (hR1 : checkPow2 (checkR0One g cs K loA hiA B) 7 128 = true)
    (hR2 : checkPow2 (checkR0One g cs K loA hiA B) 7 256 = true)
    (hR3 : checkPow2 (checkR0One g cs K loA hiA B) 7 384 = true) :
    ∀ m : ℕ, (hRec g m).natAbs ≤ B := by
  simp only [checkCOnly, Bool.and_eq_true, decide_eq_true_eq] at hC
  rcases hC with ⟨⟨⟨⟨hcstart, hcstep⟩, hczero⟩, hcbnd⟩, hsum_bnd⟩
  have hcs : ∀ j < 113, cs.getD j 0 = cSum g J j := cLit_eq_cSum hcstart hcstep
  have hc0 : cSum g J 113 = 0 := by
    have h1 := hcs 112 (by norm_num)
    rw [h1] at hczero
    exact hczero
  have hc_bounds : ∀ j < 113, loC ≤ cSum g J j ∧ cSum g J j ≤ hiC := by
    intro j hj
    have h1 := checkPow2_sound (checkCBound cs loC hiC) 7 0 hcbnd j (by omega)
    simp only [zero_add, checkCBound, if_neg (not_le.mpr hj), decide_eq_true_eq] at h1
    rwa [hcs j hj] at h1
  intro m
  let r0 := m % 461
  let k := m / 461
  have hr0 : r0 < 461 := Nat.mod_lt m (by norm_num)
  have hm : m = r0 + 461 * k := by omega
  rw [hm]
  have hr0_one : checkR0One g cs K loA hiA B r0 = true := by
    by_cases h1 : r0 < 128
    · simpa using checkPow2_sound (checkR0One g cs K loA hiA B) 7 0 hR0 r0 h1
    · by_cases h2 : r0 < 256
      · have := checkPow2_sound (checkR0One g cs K loA hiA B) 7 128 hR1 (r0 - 128) (by omega)
        rwa [show 128 + (r0 - 128) = r0 by omega] at this
      · by_cases h3 : r0 < 384
        · have := checkPow2_sound (checkR0One g cs K loA hiA B) 7 256 hR2 (r0 - 256) (by omega)
          rwa [show 256 + (r0 - 256) = r0 by omega] at this
        · have := checkPow2_sound (checkR0One g cs K loA hiA B) 7 384 hR3 (r0 - 384) (by omega)
          rwa [show 384 + (r0 - 384) = r0 by omega] at this
  simp only [checkR0One, if_neg (not_le.mpr hr0)] at hr0_one
  cases hts : checkTransAndSum g B r0 K 0 0 with
  | none => rw [hts] at hr0_one; simp at hr0_one
  | some T =>
    rw [hts] at hr0_one
    simp only [decide_eq_true_eq] at hr0_one
    rcases checkTransAndSum_sound g B r0 K 0 0 T hts with ⟨hTeq, htrans⟩
    by_cases hk : k < K
    · rw [hRec_eq_sum g r0 k hr0]
      simpa using htrans k hk
    · have hkge : K ≤ k := not_lt.mp hk
      rw [hRec_periodic_formula hg hJ hc0 r0 k hr0 hkge]
      rw [hcs ((r0 * 88 % 113 + K) % 113) (Nat.mod_lt _ (by norm_num))] at hr0_one
      have hTeq' : sumRange (fun t => uRec g (r0 + 461 * t)) K = T := by
        rw [sumRange_eq_finset]; simpa using hTeq.symm
      rw [hTeq']
      have hCb := hc_bounds ((r0 * 88 % 113 + k + 1) % 113) (Nat.mod_lt _ (by norm_num))
      omega

/-! ### Part 5: Explicit O(1) formulas for `0x68`, `0x69`, `0x94` and witnesses -/

private def f_phi3q (q k : ℕ) : ℤ :=
  if 2 * q - 1 ≤ k then 0
  else if k % 3 = 0 then if k < q then 1 else 0
  else if k % 3 = 1 then -1
  else if q ≤ k then 1 else 0

private lemma cyclotomic_3q_mul_one_sub_X3 {q N : ℕ} (hq : q.Prime) (hN : N = 3 * q)
    (hid : Polynomial.cyclotomic N ℤ * (1 - xm 3) * (1 - xm q) =
      (1 - X) * (1 - xm N)) :
    Polynomial.cyclotomic N ℤ * (1 - xm 3) =
      (1 - X) * (1 + xm q + xm (2 * q)) := by
  subst hN
  have hfac : (1 - xm (3 * q) : Polynomial ℤ) = (1 + xm q + xm (2 * q)) * (1 - xm q) := by
    rw [xm_eq_X_pow (3 * q), xm_eq_X_pow q, xm_eq_X_pow (2 * q)]
    have : (X : Polynomial ℤ) ^ (3 * q) = (X ^ q) ^ 3 := by rw [← pow_mul, mul_comm]
    have h2 : (X : Polynomial ℤ) ^ (2 * q) = (X ^ q) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [this, h2]; ring
  rw [hfac, ← mul_assoc] at hid
  have hne : (1 - xm q : Polynomial ℤ) ≠ 0 := by
    intro h
    have := congrArg (fun P => P.coeff 0) h
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, coeff_xm, Polynomial.coeff_zero] at this
    simp [hq.pos.ne] at this
  exact mul_right_cancel₀ hne hid

private lemma one_sub_X_mul_three (q : ℕ) :
    ((1 - X) * (1 + xm q + xm (2 * q)) : Polynomial ℤ) =
      1 - X + xm q - xm (q + 1) + xm (2 * q) - xm (2 * q + 1) := by
  rw [xm_eq_X_pow q, xm_eq_X_pow (2 * q), xm_eq_X_pow (q + 1), xm_eq_X_pow (2 * q + 1),
      sub_mul, one_mul, mul_add, mul_add, mul_one, ← pow_succ', ← pow_succ']
  abel

private lemma coeff_cyclotomic_339 (k : ℕ) :
    (Polynomial.cyclotomic 339 ℤ).coeff k = f_phi3q 113 k := by
  have hmul := cyclotomic_3q_mul_one_sub_X3 prime_113 (by norm_num) id_phi339
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have h1 := congrArg (fun P => P.coeff k) hmul
    rw [coeff_mul_one_sub_xm] at h1
    have hrhs : ((1 - X) * (1 + xm 113 + xm (2 * 113)) : Polynomial ℤ).coeff k =
        (if k = 0 then (1 : ℤ) else 0) - (if k = 1 then 1 else 0) +
        (if k = 113 then 1 else 0) - (if k = 114 then 1 else 0) +
        (if k = 226 then 1 else 0) - (if k = 227 then 1 else 0) := by
      rw [one_sub_X_mul_three 113]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_X, coeff_xm]
      omega
    have hrec_f : f_phi3q 113 k - (if 3 ≤ k then f_phi3q 113 (k - 3) else 0) =
        (if k = 0 then (1 : ℤ) else 0) - (if k = 1 then 1 else 0) +
        (if k = 113 then 1 else 0) - (if k = 114 then 1 else 0) +
        (if k = 226 then 1 else 0) - (if k = 227 then 1 else 0) := by
      unfold f_phi3q
      omega
    have hprev : (if 3 ≤ k then (Polynomial.cyclotomic 339 ℤ).coeff (k - 3) else 0) =
        (if 3 ≤ k then f_phi3q 113 (k - 3) else 0) := by
      split_ifs with hk
      · exact ih _ (by omega)
      · rfl
    rw [hrhs, hprev] at h1
    linarith

private lemma coeff_cyclotomic_1383 (k : ℕ) :
    (Polynomial.cyclotomic 1383 ℤ).coeff k = f_phi3q 461 k := by
  have hmul := cyclotomic_3q_mul_one_sub_X3 prime_461 (by norm_num) id_phi1383
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have h1 := congrArg (fun P => P.coeff k) hmul
    rw [coeff_mul_one_sub_xm] at h1
    have hrhs : ((1 - X) * (1 + xm 461 + xm (2 * 461)) : Polynomial ℤ).coeff k =
        (if k = 0 then (1 : ℤ) else 0) - (if k = 1 then 1 else 0) +
        (if k = 461 then 1 else 0) - (if k = 462 then 1 else 0) +
        (if k = 922 then 1 else 0) - (if k = 923 then 1 else 0) := by
      rw [one_sub_X_mul_three 461]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_X, coeff_xm]
      omega
    have hrec_f : f_phi3q 461 k - (if 3 ≤ k then f_phi3q 461 (k - 3) else 0) =
        (if k = 0 then (1 : ℤ) else 0) - (if k = 1 then 1 else 0) +
        (if k = 461 then 1 else 0) - (if k = 462 then 1 else 0) +
        (if k = 922 then 1 else 0) - (if k = 923 then 1 else 0) := by
      unfold f_phi3q
      omega
    have hprev : (if 3 ≤ k then (Polynomial.cyclotomic 1383 ℤ).coeff (k - 3) else 0) =
        (if 3 ≤ k then f_phi3q 461 (k - 3) else 0) := by
      split_ifs with hk
      · exact ih _ (by omega)
      · rfl
    rw [hrhs, hprev] at h1
    linarith

private def natMin (x y : ℕ) : ℕ := if Nat.ble x y then x else y
private def natMax (x y : ℕ) : ℕ := if Nat.ble x y then y else x

private def icNat (a b c d n : ℕ) : ℕ :=
  if Nat.ble c n then (natMin b (n - c) + 1) - natMax a (n - d) else 0

private def icNatPred (a b c d m : ℕ) : ℕ :=
  if Nat.beq m 0 then 0 else icNat a b c d (m - 1)

private def f_prod (k : ℕ) : ℤ :=
  if k % 3 = 0 then
    (icNat 0 37 0 153 (k / 3) : ℤ) -
      (icNatPred 0 74 153 306 (k / 3) : ℤ) -
      (icNatPred 37 74 0 306 (k / 3) : ℤ)
  else if k % 3 = 1 then
    -(icNat 0 37 0 306 (k / 3) : ℤ) -
      (icNat 0 74 0 153 (k / 3) : ℤ) +
      (icNatPred 37 74 153 306 (k / 3) : ℤ)
  else
    (icNat 0 37 153 306 (k / 3) : ℤ) +
      (icNat 0 74 0 306 (k / 3) : ℤ) +
      (icNat 37 74 0 153 (k / 3) : ℤ)

private lemma icNat_zero_of_gt (a b c d n : ℕ) (h : b + d < n) :
    icNat a b c d n = 0 := by
  unfold icNat natMin natMax
  simp only [Nat.ble_eq]
  split_ifs <;> omega

private lemma icNatPred_zero_of_gt (a b c d m : ℕ) (h : b + d + 1 < m) :
    icNatPred a b c d m = 0 := by
  unfold icNatPred
  simp only [Nat.beq_eq]
  split_ifs
  · rfl
  · exact icNat_zero_of_gt a b c d (m - 1) (by omega)

private lemma f_prod_zero_of_ge (k : ℕ) (hk : 1145 ≤ k) : f_prod k = 0 := by
  unfold f_prod
  split_ifs with h0 h1
  · rw [icNat_zero_of_gt _ _ _ _ _ (by omega),
        icNatPred_zero_of_gt _ _ _ _ _ (by omega),
        icNatPred_zero_of_gt _ _ _ _ _ (by omega)]
    norm_num
  · rw [icNat_zero_of_gt _ _ _ _ _ (by omega),
        icNat_zero_of_gt _ _ _ _ _ (by omega),
        icNatPred_zero_of_gt _ _ _ _ _ (by omega)]
    norm_num
  · rw [icNat_zero_of_gt _ _ _ _ _ (by omega),
        icNat_zero_of_gt _ _ _ _ _ (by omega),
        icNat_zero_of_gt _ _ _ _ _ (by omega)]
    norm_num

private def checkProdRecStep (k : ℕ) : Bool :=
  if 1148 ≤ k then true
  else
    decide (f_prod k - (if 3 ≤ k then f_prod (k - 3) else 0) =
      f_phi3q 461 k - (if 1 ≤ k then f_phi3q 461 (k - 1) else 0) +
      (if 113 ≤ k then f_phi3q 461 (k - 113) else 0) -
      (if 114 ≤ k then f_phi3q 461 (k - 114) else 0) +
      (if 226 ≤ k then f_phi3q 461 (k - 226) else 0) -
      (if 227 ≤ k then f_phi3q 461 (k - 227) else 0))

private lemma checkProdRecAll_1148 : checkPow2 checkProdRecStep 11 0 = true := by decide

private lemma f_prod_rec (k : ℕ) :
    f_prod k - (if 3 ≤ k then f_prod (k - 3) else 0) =
      f_phi3q 461 k - (if 1 ≤ k then f_phi3q 461 (k - 1) else 0) +
      (if 113 ≤ k then f_phi3q 461 (k - 113) else 0) -
      (if 114 ≤ k then f_phi3q 461 (k - 114) else 0) +
      (if 226 ≤ k then f_phi3q 461 (k - 226) else 0) -
      (if 227 ≤ k then f_phi3q 461 (k - 227) else 0) := by
  by_cases hk : k < 1148
  · have h := checkPow2_sound checkProdRecStep 11 0 checkProdRecAll_1148 k (by omega)
    simp only [zero_add, checkProdRecStep, if_neg (not_le.mpr hk), decide_eq_true_eq] at h
    exact h
  · have hge : 1148 ≤ k := not_lt.mp hk
    have hphi : ∀ m, 921 ≤ m → f_phi3q 461 m = 0 := fun m hm => by unfold f_phi3q; omega
    rw [f_prod_zero_of_ge k (by omega), if_pos (by omega : 3 ≤ k),
        f_prod_zero_of_ge (k - 3) (by omega),
        hphi k (by omega), if_pos (by omega : 1 ≤ k), hphi (k - 1) (by omega),
        if_pos (by omega : 113 ≤ k), hphi (k - 113) (by omega),
        if_pos (by omega : 114 ≤ k), hphi (k - 114) (by omega),
        if_pos (by omega : 226 ≤ k), hphi (k - 226) (by omega),
        if_pos (by omega : 227 ≤ k), hphi (k - 227) (by omega)]
    norm_num

private lemma coeff_phi339_mul_phi1383 (k : ℕ) :
    (Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ).coeff k = f_prod k := by
  have hmul := cyclotomic_3q_mul_one_sub_X3 prime_113 (by norm_num) id_phi339
  have hprod : (Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ) * (1 - xm 3) =
      (1 - X + xm 113 - xm 114 + xm 226 - xm 227) * Polynomial.cyclotomic 1383 ℤ := by
    have h1 := one_sub_X_mul_three 113
    calc (Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ) * (1 - xm 3)
        = (Polynomial.cyclotomic 339 ℤ * (1 - xm 3)) * Polynomial.cyclotomic 1383 ℤ := by ac_rfl
      _ = ((1 - X) * (1 + xm 113 + xm (2 * 113))) * Polynomial.cyclotomic 1383 ℤ := by rw [hmul]
      _ = _ := by rw [h1]
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have h1 := congrArg (fun P => P.coeff k) hprod
    rw [coeff_mul_one_sub_xm] at h1
    have hrhs : ((1 - X + xm 113 - xm 114 + xm 226 - xm 227) *
        Polynomial.cyclotomic 1383 ℤ).coeff k =
        f_phi3q 461 k - (if 1 ≤ k then f_phi3q 461 (k - 1) else 0) +
        (if 113 ≤ k then f_phi3q 461 (k - 113) else 0) -
        (if 114 ≤ k then f_phi3q 461 (k - 114) else 0) +
        (if 226 ≤ k then f_phi3q 461 (k - 226) else 0) -
        (if 227 ≤ k then f_phi3q 461 (k - 227) else 0) := by
      have hX : ∀ c : ℕ, (xm c * Polynomial.cyclotomic 1383 ℤ).coeff k =
          if c ≤ k then f_phi3q 461 (k - c) else 0 := by
        intro c
        rw [coeff_xm_mul]
        split_ifs
        · exact coeff_cyclotomic_1383 _
        · rfl
      have hX1 : (X * Polynomial.cyclotomic 1383 ℤ).coeff k =
          if 1 ≤ k then f_phi3q 461 (k - 1) else 0 := by
        have : (X : Polynomial ℤ) = xm 1 := by rw [xm_eq_X_pow, pow_one]
        rw [this]; exact hX 1
      simp only [sub_mul, add_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
        coeff_cyclotomic_1383, hX1, hX]
    have hrec_f := f_prod_rec k
    have hprev : (if 3 ≤ k then (Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ).coeff (k - 3) else 0) =
        (if 3 ≤ k then f_prod (k - 3) else 0) := by
      split_ifs with hk
      · exact ih _ (by omega)
      · rfl
    rw [hrhs, hprev] at h1
    linarith

private def f68 (k : ℕ) : ℤ :=
  f_prod k - if 1 ≤ k then f_prod (k - 1) else 0

private def f69 (k : ℕ) : ℤ :=
  (if 1 ≤ k then f68 (k - 1) else 0) - f68 k

private lemma f68_zero_of_ge (k : ℕ) (hk : 3 * 461 ≤ k) : f68 k = 0 := by
  unfold f68
  rw [f_prod_zero_of_ge k (by omega), if_pos (by omega : 1 ≤ k), f_prod_zero_of_ge (k - 1) (by omega)]
  norm_num

private lemma f69_zero_of_ge (k : ℕ) (hk : 3 * 461 ≤ k) : f69 k = 0 := by
  unfold f69 f68
  rw [if_pos (by omega : 1 ≤ k), if_pos (by omega : 1 ≤ k - 1),
      f_prod_zero_of_ge k (by omega), f_prod_zero_of_ge (k - 1) (by omega),
      f_prod_zero_of_ge (k - 1 - 1) (by omega)]
  norm_num

private lemma coeff_g68 (k : ℕ) :
    ((1 - X) * Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ).coeff k = f68 k := by
  have h1 : (1 - X : Polynomial ℤ) = 1 - xm 1 := by rw [xm_eq_X_pow, pow_one]
  have : (1 - X) * Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ =
      (Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ) * (1 - xm 1) := by
    rw [h1]; ac_rfl
  rw [this, coeff_mul_one_sub_xm, coeff_phi339_mul_phi1383]
  unfold f68
  split_ifs
  · rw [coeff_phi339_mul_phi1383]
  · rfl

private lemma coeff_g69 (k : ℕ) :
    ((X - 1) * ((1 - X) * Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ)).coeff k = f69 k := by
  let G := (1 - X) * Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ
  change ((X - 1) * G).coeff k = f69 k
  rw [sub_mul, one_mul, Polynomial.coeff_sub,
      show X * G = xm 1 * G by rw [xm_eq_X_pow, pow_one], coeff_xm_mul]
  unfold f69
  by_cases hk : 1 ≤ k
  · rw [if_pos hk, if_pos hk]; dsimp only [G]; rw [coeff_g68, coeff_g68]
  · rw [if_neg hk, if_neg hk]; dsimp only [G]; rw [coeff_g68]

private def f_113_461 (k : ℕ) : ℤ :=
  (icNat 0 112 0 460 k : ℤ)

private def fA_1 (k : ℕ) : ℤ :=
  f_113_461 k - if 113 ≤ k then f_113_461 (k - 113) else 0

private def fA_2 (k : ℕ) : ℤ :=
  fA_1 k - if 461 ≤ k then fA_1 (k - 461) else 0

private def fA (k : ℕ) : ℤ :=
  fA_2 k + (if 1 ≤ k then fA_2 (k - 1) else 0) + (if 2 ≤ k then fA_2 (k - 2) else 0)

private lemma fA_zero_of_ge_aux (m : ℕ) (hm : 1149 ≤ m) : fA m = 0 := by
  have h0 : ∀ n, 573 ≤ n → f_113_461 n = 0 := fun n hn => by
    unfold f_113_461
    rw [icNat_zero_of_gt _ _ _ _ _ (by omega)]
    rfl
  have h1 : ∀ n, 686 ≤ n → fA_1 n = 0 := fun n hn => by
    unfold fA_1
    rw [h0 n (by omega), if_pos (by omega : 113 ≤ n), h0 (n - 113) (by omega)]
    norm_num
  have h2 : ∀ n, 1147 ≤ n → fA_2 n = 0 := fun n hn => by
    unfold fA_2
    rw [h1 n (by omega), if_pos (by omega : 461 ≤ n), h1 (n - 461) (by omega)]
    norm_num
  unfold fA
  rw [h2 m (by omega), if_pos (by omega : 1 ≤ m), h2 (m - 1) (by omega),
      if_pos (by omega : 2 ≤ m), h2 (m - 2) (by omega)]
  norm_num

private lemma fA_zero_of_ge (k : ℕ) (hk : 1 * 461 ≤ k) : fA (3 * k) = 0 ∧ fA (3 * k + 1) = 0 ∧ fA (3 * k + 2) = 0 :=
  ⟨fA_zero_of_ge_aux _ (by omega), fA_zero_of_ge_aux _ (by omega), fA_zero_of_ge_aux _ (by omega)⟩

private lemma coeff_phi113_mul_phi461 (k : ℕ) :
    (Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ).coeff k = f_113_461 k := by
  have h113 : Polynomial.cyclotomic 113 ℤ * (1 - X) = 1 - xm 113 := by
    rw [one_sub_eq_neg_sub X, one_sub_eq_neg_sub (xm 113),
        ← Polynomial.cyclotomic_one ℤ, ← prod_X_pow_sub_113]
    ring
  have hprod : (Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ) * (1 - xm 1) =
      Polynomial.cyclotomic 461 ℤ * (1 - xm 113) := by
    have h1 : (1 - xm 1 : Polynomial ℤ) = 1 - X := by rw [xm_eq_X_pow, pow_one]
    rw [h1]
    calc (Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ) * (1 - X)
        = (Polynomial.cyclotomic 113 ℤ * (1 - X)) * Polynomial.cyclotomic 461 ℤ := by ac_rfl
      _ = (1 - xm 113) * Polynomial.cyclotomic 461 ℤ := by rw [h113]
      _ = _ := by ac_rfl
  have : Fact (Nat.Prime 461) := ⟨prime_461⟩
  have h461 : ∀ m, (Polynomial.cyclotomic 461 ℤ).coeff m = if m < 461 then 1 else 0 := by
    intro m
    rw [Polynomial.cyclotomic_prime, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    by_cases hm : m < 461
    · rw [if_pos hm, Finset.sum_eq_single m]
      · simp
      · intro i _ him; rw [if_neg (Ne.symm him)]
      · intro h; exact absurd (Finset.mem_range.mpr hm) h
    · rw [if_neg hm]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [if_neg (by omega)]
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have h1 := congrArg (fun P => P.coeff k) hprod
    rw [coeff_mul_one_sub_xm, coeff_mul_one_sub_xm, h461] at h1
    have h113c : (if 113 ≤ k then (Polynomial.cyclotomic 461 ℤ).coeff (k - 113) else 0) =
        if 113 ≤ k then (if k - 113 < 461 then 1 else 0) else 0 := by
      by_cases h : 113 ≤ k
      · rw [if_pos h, if_pos h, h461]
      · rw [if_neg h, if_neg h]
    rw [h113c] at h1
    have hprev : (if 1 ≤ k then (Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ).coeff (k - 1) else 0) =
        if 1 ≤ k then f_113_461 (k - 1) else 0 := by
      split_ifs with hk
      · exact ih _ (by omega)
      · rfl
    rw [hprev] at h1
    have hic : ∀ n, (icNat 0 112 0 460 n : ℤ) =
        if n ≤ 112 then (n : ℤ) + 1
        else if n ≤ 460 then 113
        else if n ≤ 572 then 573 - (n : ℤ)
        else 0 := by
      intro n
      unfold icNat natMin natMax
      simp only [Nat.ble_eq]
      split_ifs <;> omega
    have hrec_f : f_113_461 k - (if 1 ≤ k then f_113_461 (k - 1) else 0) =
        (if k < 461 then (1 : ℤ) else 0) - if 113 ≤ k then (if k - 113 < 461 then 1 else 0) else 0 := by
      unfold f_113_461
      rw [hic k, hic (k - 1)]
      omega
    linarith

private lemma coeff_gA (k : ℕ) :
    (Polynomial.cyclotomic 3 ℤ * (1 - xm 113) * (1 - xm 461) *
      Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ).coeff k = fA k := by
  let P0 := Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ
  let P1 := P0 * (1 - xm 113)
  let P2 := P1 * (1 - xm 461)
  have hP1 : ∀ m, P1.coeff m = fA_1 m := by
    intro m
    dsimp only [P1, P0, fA_1]
    rw [coeff_mul_one_sub_xm, coeff_phi113_mul_phi461]
    split_ifs
    · rw [coeff_phi113_mul_phi461]
    · rfl
  have hP2 : ∀ m, P2.coeff m = fA_2 m := by
    intro m
    dsimp only [P2, fA_2]
    rw [coeff_mul_one_sub_xm, hP1]
    split_ifs
    · rw [hP1]
    · rfl
  have heq : Polynomial.cyclotomic 3 ℤ * (1 - xm 113) * (1 - xm 461) *
      Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ =
      (1 + X + X ^ 2) * P2 := by
    have h3 : Polynomial.cyclotomic 3 ℤ = 1 + X + X ^ 2 := by
      rw [Polynomial.cyclotomic_three]; ring
    dsimp only [P2, P1, P0]; rw [h3]; ac_rfl
  rw [heq, add_mul, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_add,
    show X * P2 = X ^ 1 * P2 by simp, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul', hP2]
  unfold fA
  split_ifs <;> simp [hP2]

/-! ### Decidable periodic verification of `0x68`, `0x69`, `0x94` -/

private def cLit_68 : List ℤ := [
  0, (-24), (-18), 18, 81, 171, 288, 432, 603, 801, 1026, 1278, 1557, 1863, 2178, 2475,
  2727, 2925, 3069, 3159, 3195, 3177, 3105, 2979, 2799, 2565, 2277, 1962, 1647, 1359, 1098, 864,
  657, 477, 324, 198, 99, 27, (-18), (-33), (-18), 27, 99, 198, 324, 477, 657, 864,
  1098, 1359, 1647, 1962, 2277, 2565, 2799, 2979, 3105, 3177, 3195, 3159, 3069, 2925, 2727, 2475,
  2178, 1863, 1557, 1278, 1026, 801, 603, 432, 288, 171, 81, 18, (-18), (-24), 0, 54,
  135, 243, 378, 540, 729, 945, 1188, 1458, 1755, 2070, 2376, 2646, 2862, 3024, 3132, 3186,
  3186, 3132, 3024, 2862, 2646, 2376, 2070, 1755, 1458, 1188, 945, 729, 540, 378, 243, 135,
  54
]

private def cLit_69 : List ℤ := [
  0, (-264), (-585), (-936), (-1287), (-1638), (-1989), (-2340), (-2691), (-3042), (-3393), (-3744), (-4095), (-4446), (-4776), (-5058),
  (-5265), (-5391), (-5436), (-5400), (-5283), (-5085), (-4806), (-4446), (-4005), (-3483), (-2880), (-2250), (-1647), (-1125), (-684), (-324),
  (-45), 153, 270, 306, 261, 135, (-72), (-354), (-684), (-1035), (-1386), (-1737), (-2088), (-2439), (-2790), (-3141),
  (-3492), (-3843), (-4194), (-4545), (-4866), (-5130), (-5310), (-5409), (-5427), (-5364), (-5220), (-4995), (-4689), (-4302), (-3834), (-3285),
  (-2673), (-2052), (-1476), (-981), (-567), (-234), 18, 189, 279, 288, 216, 63, (-171), (-471), (-810), (-1161),
  (-1512), (-1863), (-2214), (-2565), (-2916), (-3267), (-3618), (-3969), (-4320), (-4659), (-4959), (-5193), (-5346), (-5418), (-5409), (-5319),
  (-5148), (-4896), (-4563), (-4149), (-3654), (-3078), (-2457), (-1845), (-1296), (-828), (-441), (-135), 90, 234, 297, 279,
  180
]

private def cLit_94_0 : List ℤ := [
  0, 232, 625, 1018, 1411, 1804, 1999, 1951, 1660, 1126, 496, 106, (-41), 55, 412, 805,
  1198, 1591, 1942, 2029, 1873, 1474, 838, 313, 31, (-8), 196, 589, 982, 1375, 1768, 1990,
  1969, 1705, 1198, 550, 133, (-41), 28, 365, 758, 1151, 1544, 1913, 2027, 1898, 1526, 911,
  359, 50, (-16), 161, 554, 947, 1340, 1733, 1988, 1994, 1757, 1277, 611, 167, (-34), 8,
  311, 704, 1097, 1490, 1877, 2018, 1916, 1571, 983, 404, 68, (-25), 125, 516, 909, 1302,
  1695, 1986, 2019, 1809, 1356, 684, 213, (-15), 0, 267, 660, 1053, 1446, 1839, 2007, 1932,
  1614, 1053, 447, 84, (-36), 87, 462, 855, 1248, 1641, 1968, 2028, 1845, 1419, 765, 267,
  12
]

private def cLit_94_1 : List ℤ := [
  0, 243, 636, 1029, 1422, 1815, 2001, 1944, 1644, 1101, 478, 97, (-41), 64, 427, 820,
  1213, 1606, 1951, 2029, 1864, 1456, 814, 298, 25, (-5), 208, 601, 994, 1387, 1780, 1993,
  1963, 1690, 1174, 532, 124, (-41), 37, 382, 775, 1168, 1561, 1924, 2029, 1891, 1510, 887,
  344, 44, (-13), 173, 566, 959, 1352, 1745, 1988, 1985, 1739, 1250, 590, 155, (-37), 14,
  329, 722, 1115, 1508, 1889, 2021, 1910, 1556, 959, 389, 62, (-22), 137, 530, 923, 1316,
  1709, 1988, 2012, 1793, 1331, 657, 195, (-24), 0, 279, 672, 1065, 1458, 1851, 2010, 1926,
  1599, 1029, 432, 78, (-33), 99, 480, 873, 1266, 1659, 1974, 2025, 1833, 1398, 738, 249,
  3
]

private def cLit_94_2 : List ℤ := [
  0, 255, 648, 1041, 1434, 1827, 2004, 1938, 1629, 1077, 462, 90, (-39), 75, 444, 837,
  1230, 1623, 1960, 2029, 1855, 1438, 790, 283, 19, (-2), 220, 613, 1006, 1399, 1792, 1996,
  1957, 1675, 1150, 514, 115, (-41), 46, 397, 790, 1183, 1576, 1933, 2029, 1882, 1492, 862,
  328, 37, (-11), 184, 577, 970, 1363, 1756, 1988, 1976, 1721, 1223, 569, 143, (-40), 20,
  347, 740, 1133, 1526, 1901, 2024, 1904, 1541, 935, 374, 56, (-19), 149, 542, 935, 1328,
  1721, 1988, 2003, 1775, 1304, 632, 179, (-31), 2, 293, 686, 1079, 1472, 1863, 2013, 1920,
  1584, 1005, 417, 72, (-30), 111, 498, 891, 1284, 1677, 1980, 2022, 1821, 1377, 711, 231,
  (-6)
]

set_option maxHeartbeats 800000 in
private lemma checkC_0x68 : checkCOnly f68 cLit_68 13 (-3488) 271 (-33) 3195 3521 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkR0_0x68 : checkPow2 (checkR0One f68 cLit_68 3 (-3488) 271 3521) 7 0 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkR1_0x68 : checkPow2 (checkR0One f68 cLit_68 3 (-3488) 271 3521) 7 128 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkR2_0x68 : checkPow2 (checkR0One f68 cLit_68 3 (-3488) 271 3521) 7 256 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkR3_0x68 : checkPow2 (checkR0One f68 cLit_68 3 (-3488) 271 3521) 7 384 = true := by decide

set_option maxHeartbeats 1200000 in
private lemma checkC_0x69 : checkCOnly f69 cLit_69 13 (-774) 5904 (-5436) 306 6210 = true := by decide
set_option maxHeartbeats 1200000 in
private lemma checkR0_0x69 : checkPow2 (checkR0One f69 cLit_69 3 (-774) 5904 6210) 7 0 = true := by decide
set_option maxHeartbeats 1200000 in
private lemma checkR1_0x69 : checkPow2 (checkR0One f69 cLit_69 3 (-774) 5904 6210) 7 128 = true := by decide
set_option maxHeartbeats 1200000 in
private lemma checkR2_0x69 : checkPow2 (checkR0One f69 cLit_69 3 (-774) 5904 6210) 7 256 = true := by decide
set_option maxHeartbeats 1200000 in
private lemma checkR3_0x69 : checkPow2 (checkR0One f69 cLit_69 3 (-774) 5904 6210) 7 384 = true := by decide

set_option maxHeartbeats 800000 in
private lemma checkC_0x94_0 : checkCOnly (fun m => fA (3 * m)) cLit_94_0 5 (-2029) 41 (-41) 2029 2070 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkR0_0x94_0 : checkPow2 (checkR0One (fun m => fA (3 * m)) cLit_94_0 1 (-2029) 41 2070) 7 0 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkR1_0x94_0 : checkPow2 (checkR0One (fun m => fA (3 * m)) cLit_94_0 1 (-2029) 41 2070) 7 128 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkR2_0x94_0 : checkPow2 (checkR0One (fun m => fA (3 * m)) cLit_94_0 1 (-2029) 41 2070) 7 256 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkR3_0x94_0 : checkPow2 (checkR0One (fun m => fA (3 * m)) cLit_94_0 1 (-2029) 41 2070) 7 384 = true := by decide

set_option maxHeartbeats 800000 in
private lemma checkC_0x94_1 : checkCOnly (fun m => fA (3 * m + 1)) cLit_94_1 5 (-2029) 41 (-41) 2029 2070 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkR0_0x94_1 : checkPow2 (checkR0One (fun m => fA (3 * m + 1)) cLit_94_1 1 (-2029) 41 2070) 7 0 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkR1_0x94_1 : checkPow2 (checkR0One (fun m => fA (3 * m + 1)) cLit_94_1 1 (-2029) 41 2070) 7 128 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkR2_0x94_1 : checkPow2 (checkR0One (fun m => fA (3 * m + 1)) cLit_94_1 1 (-2029) 41 2070) 7 256 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkR3_0x94_1 : checkPow2 (checkR0One (fun m => fA (3 * m + 1)) cLit_94_1 1 (-2029) 41 2070) 7 384 = true := by decide

set_option maxHeartbeats 800000 in
private lemma checkC_0x94_2 : checkCOnly (fun m => fA (3 * m + 2)) cLit_94_2 5 (-2029) 41 (-41) 2029 2070 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkR0_0x94_2 : checkPow2 (checkR0One (fun m => fA (3 * m + 2)) cLit_94_2 1 (-2029) 41 2070) 7 0 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkR1_0x94_2 : checkPow2 (checkR0One (fun m => fA (3 * m + 2)) cLit_94_2 1 (-2029) 41 2070) 7 128 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkR2_0x94_2 : checkPow2 (checkR0One (fun m => fA (3 * m + 2)) cLit_94_2 1 (-2029) 41 2070) 7 256 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkR3_0x94_2 : checkPow2 (checkR0One (fun m => fA (3 * m + 2)) cLit_94_2 1 (-2029) 41 2070) 7 384 = true := by decide

private lemma height_0x68 :
    height (Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ *
      Polynomial.cyclotomic 52093 ℤ) ≤ 3521 := by
  let P := Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ *
    Polynomial.cyclotomic 52093 ℤ
  have hrev : P.reverse = P := by
    dsimp only [P]
    rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_mul_of_domain,
      cyclotomic_reverse 339 (by norm_num), cyclotomic_reverse 1383 (by norm_num),
      cyclotomic_reverse 52093 (by norm_num)]
  have hdeg : P.natDegree ≤ 52664 := by
    dsimp only [P]
    have h1 := Polynomial.natDegree_mul_le (p := Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ)
      (q := Polynomial.cyclotomic 52093 ℤ)
    have h2 := Polynomial.natDegree_mul_le (p := Polynomial.cyclotomic 339 ℤ) (q := Polynomial.cyclotomic 1383 ℤ)
    have hd1 := deg_phi339
    have hd2 := deg_phi1383
    have hd3 := deg_phi52093
    omega
  have hrec : ∀ k < 52093,
      P.coeff k - (if 113 ≤ k then P.coeff (k - 113) else 0) -
      (if 461 ≤ k then P.coeff (k - 461) else 0) +
      (if 113 + 461 ≤ k then P.coeff (k - 113 - 461) else 0) = f68 k := by
    intro k hk
    rw [← coeff_mul_two_one_sub_xm]
    have hid : P * (1 - xm 113) * (1 - xm 461) =
        ((1 - X) * Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ) * (1 - xm 52093) := by
      dsimp only [P]
      calc (Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ * Polynomial.cyclotomic 52093 ℤ) *
            (1 - xm 113) * (1 - xm 461)
          = Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ *
              (Polynomial.cyclotomic 52093 ℤ * (1 - xm 113) * (1 - xm 461)) := by ac_rfl
        _ = Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ *
              ((1 - X) * (1 - xm 52093)) := by rw [id_phi52093]
        _ = _ := by ac_rfl
    rw [hid, coeff_mul_one_sub_xm, if_neg (not_le.mpr hk), sub_zero, coeff_g68]
  refine height_le_of_reverse P 3521 (Or.inl hrev) ?_
  intro k hk
  rw [seq_eq_hRec hrec k (by omega)]
  exact hRec_bound_of_chunks f68_zero_of_ge (by norm_num) checkC_0x68
    checkR0_0x68 checkR1_0x68 checkR2_0x68 checkR3_0x68 k

private lemma coeff_0x69_eq_hRec :
    ∀ k < 52093,
      (Polynomial.cyclotomic 1 ℤ * Polynomial.cyclotomic 339 ℤ *
        Polynomial.cyclotomic 1383 ℤ * Polynomial.cyclotomic 52093 ℤ).coeff k = hRec f69 k := by
  let P := Polynomial.cyclotomic 1 ℤ * Polynomial.cyclotomic 339 ℤ *
    Polynomial.cyclotomic 1383 ℤ * Polynomial.cyclotomic 52093 ℤ
  refine seq_eq_hRec (M := 52093) ?_
  intro k hk
  rw [← coeff_mul_two_one_sub_xm]
  have hid : P * (1 - xm 113) * (1 - xm 461) =
      ((X - 1) * ((1 - X) * Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ)) *
        (1 - xm 52093) := by
    dsimp only [P]
    rw [Polynomial.cyclotomic_one]
    calc ((X - 1) * Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ *
            Polynomial.cyclotomic 52093 ℤ) * (1 - xm 113) * (1 - xm 461)
        = (X - 1) * Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ *
            (Polynomial.cyclotomic 52093 ℤ * (1 - xm 113) * (1 - xm 461)) := by ac_rfl
      _ = (X - 1) * Polynomial.cyclotomic 339 ℤ * Polynomial.cyclotomic 1383 ℤ *
            ((1 - X) * (1 - xm 52093)) := by rw [id_phi52093]
      _ = _ := by simp only [mul_assoc, mul_left_comm]
  rw [hid, coeff_mul_one_sub_xm, if_neg (not_le.mpr hk), sub_zero, coeff_g69]

private lemma height_0x69 :
    height (Polynomial.cyclotomic 1 ℤ * Polynomial.cyclotomic 339 ℤ *
      Polynomial.cyclotomic 1383 ℤ * Polynomial.cyclotomic 52093 ℤ) ≤ 6210 := by
  let P := Polynomial.cyclotomic 1 ℤ * Polynomial.cyclotomic 339 ℤ *
    Polynomial.cyclotomic 1383 ℤ * Polynomial.cyclotomic 52093 ℤ
  have hrev : P.reverse = -P := by
    dsimp only [P]
    have h1rev : (Polynomial.cyclotomic 1 ℤ).reverse = -Polynomial.cyclotomic 1 ℤ := by
      rw [Polynomial.cyclotomic_one]; simpa using reverse_X_pow_sub_one (n := 1) Nat.one_pos
    rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_mul_of_domain,
      Polynomial.reverse_mul_of_domain, h1rev,
      cyclotomic_reverse 339 (by norm_num), cyclotomic_reverse 1383 (by norm_num),
      cyclotomic_reverse 52093 (by norm_num)]
    ring
  have hdeg : P.natDegree ≤ 52665 := by
    dsimp only [P]
    have h1 := Polynomial.natDegree_mul_le (p := Polynomial.cyclotomic 1 ℤ * Polynomial.cyclotomic 339 ℤ *
      Polynomial.cyclotomic 1383 ℤ) (q := Polynomial.cyclotomic 52093 ℤ)
    have h2 := Polynomial.natDegree_mul_le (p := Polynomial.cyclotomic 1 ℤ * Polynomial.cyclotomic 339 ℤ)
      (q := Polynomial.cyclotomic 1383 ℤ)
    have h3 := Polynomial.natDegree_mul_le (p := Polynomial.cyclotomic 1 ℤ) (q := Polynomial.cyclotomic 339 ℤ)
    have hd0 : (Polynomial.cyclotomic 1 ℤ).natDegree = 1 := by
      rw [Polynomial.natDegree_cyclotomic]; norm_num
    have hd1 := deg_phi339
    have hd2 := deg_phi1383
    have hd3 := deg_phi52093
    omega
  refine height_le_of_reverse P 6210 (Or.inr hrev) ?_
  intro k hk
  rw [coeff_0x69_eq_hRec k (by omega)]
  exact hRec_bound_of_chunks f69_zero_of_ge (by norm_num) checkC_0x69
    checkR0_0x69 checkR1_0x69 checkR2_0x69 checkR3_0x69 k

private lemma coeff_0x94_mod3 (r : ℕ) (hr : r < 3) :
    ∀ m < 17364,
      (Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ *
        Polynomial.cyclotomic 156279 ℤ).coeff (3 * m + r) =
      hRec (fun j => fA (3 * j + r)) m := by
  let P := Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ *
    Polynomial.cyclotomic 156279 ℤ
  refine seq_eq_hRec (M := 17364) ?_
  intro m hm
  have hklt : 3 * m + r < 52093 := by omega
  have hid : P * (1 - xm 339) * (1 - xm 1383) * (1 - xm 52093) =
      (Polynomial.cyclotomic 3 ℤ * (1 - xm 113) * (1 - xm 461) *
        Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ) * (1 - xm 156279) := by
    dsimp only [P]
    calc (Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ * Polynomial.cyclotomic 156279 ℤ) *
          (1 - xm 339) * (1 - xm 1383) * (1 - xm 52093)
        = Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ *
            (Polynomial.cyclotomic 156279 ℤ * (1 - xm 339) * (1 - xm 1383) * (1 - xm 52093)) := by ac_rfl
      _ = Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ *
            ((1 - xm 156279) * Polynomial.cyclotomic 3 ℤ * (1 - xm 113) * (1 - xm 461)) := by
          rw [id_phi156279]
      _ = _ := by ac_rfl
  have hc := congrArg (fun Q => Q.coeff (3 * m + r)) hid
  rw [coeff_mul_one_sub_xm _ 52093, if_neg (not_le.mpr hklt), sub_zero,
      coeff_mul_one_sub_xm _ 156279, if_neg (by omega), sub_zero,
      coeff_gA, coeff_mul_two_one_sub_xm] at hc
  have h1 : (if 339 ≤ 3 * m + r then P.coeff (3 * m + r - 339) else 0) =
      if 113 ≤ m then P.coeff (3 * (m - 113) + r) else 0 := by
    by_cases h : 113 ≤ m
    · rw [if_pos (by omega), if_pos h, show 3 * m + r - 339 = 3 * (m - 113) + r by omega]
    · rw [if_neg (by omega), if_neg h]
  have h2 : (if 1383 ≤ 3 * m + r then P.coeff (3 * m + r - 1383) else 0) =
      if 461 ≤ m then P.coeff (3 * (m - 461) + r) else 0 := by
    by_cases h : 461 ≤ m
    · rw [if_pos (by omega), if_pos h, show 3 * m + r - 1383 = 3 * (m - 461) + r by omega]
    · rw [if_neg (by omega), if_neg h]
  have h3 : (if 339 + 1383 ≤ 3 * m + r then P.coeff (3 * m + r - 339 - 1383) else 0) =
      if 113 + 461 ≤ m then P.coeff (3 * (m - 113 - 461) + r) else 0 := by
    by_cases h : 113 + 461 ≤ m
    · rw [if_pos (by omega), if_pos h, show 3 * m + r - 339 - 1383 = 3 * (m - 113 - 461) + r by omega]
    · rw [if_neg (by omega), if_neg h]
  rw [h1, h2, h3] at hc
  exact hc

private lemma height_0x94 :
    height (Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ *
      Polynomial.cyclotomic 156279 ℤ) ≤ 2070 := by
  let P := Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ *
    Polynomial.cyclotomic 156279 ℤ
  have hrev : P.reverse = P := by
    dsimp only [P]
    rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_mul_of_domain,
      cyclotomic_reverse 113 (by norm_num), cyclotomic_reverse 461 (by norm_num),
      cyclotomic_reverse 156279 (by norm_num)]
  have hdeg : P.natDegree ≤ 103612 := by
    dsimp only [P]
    have h1 := Polynomial.natDegree_mul_le (p := Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ)
      (q := Polynomial.cyclotomic 156279 ℤ)
    have h2 := Polynomial.natDegree_mul_le (p := Polynomial.cyclotomic 113 ℤ) (q := Polynomial.cyclotomic 461 ℤ)
    have hd1 := deg_phi113
    have hd2 := deg_phi461
    have hd3 := deg_phi156279
    omega
  refine height_le_of_reverse P 2070 (Or.inl hrev) ?_
  intro k hk
  have hm : k / 3 < 17364 := by omega
  have hkr : k = 3 * (k / 3) + k % 3 := by omega
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with hr | hr | hr
  · rw [hkr, hr, coeff_0x94_mod3 0 (by norm_num) (k / 3) hm]
    exact hRec_bound_of_chunks (fun m h => (fA_zero_of_ge m h).1) (by norm_num) checkC_0x94_0
      checkR0_0x94_0 checkR1_0x94_0 checkR2_0x94_0 checkR3_0x94_0 _
  · rw [hkr, hr, coeff_0x94_mod3 1 (by norm_num) (k / 3) hm]
    exact hRec_bound_of_chunks (fun m h => (fA_zero_of_ge m h).2.1) (by norm_num) checkC_0x94_1
      checkR0_0x94_1 checkR1_0x94_1 checkR2_0x94_1 checkR3_0x94_1 _
  · rw [hkr, hr, coeff_0x94_mod3 2 (by norm_num) (k / 3) hm]
    exact hRec_bound_of_chunks (fun m h => (fA_zero_of_ge m h).2.2) (by norm_num) checkC_0x94_2
      checkR0_0x94_2 checkR1_0x94_2 checkR2_0x94_2 checkR3_0x94_2 _

/-! ### Part 6: Witness lower bounds for `sB = {1, 339, 1383, 52093}` and `sA = {3, 113, 461, 156279}` -/

private lemma eval_hRec_witness {g : ℕ → ℤ} {cs : List ℤ} {K J : ℕ}
    {loA hiA loC hiC : ℤ} {B r0 k : ℕ} {v : ℤ}
    (hg : ∀ n, K * 461 ≤ n → g n = 0) (hJ : K * 461 ≤ 113 * J)
    (hC : checkCOnly g cs J loA hiA loC hiC B = true)
    (hr0 : r0 < 461) (hk : K ≤ k)
    (hval : (sumRange (fun t => uFast g (r0 + 461 * t)) K -
        cs.getD (((r0 * 88) % 113 + K) % 113) 0) +
        cs.getD (((r0 * 88) % 113 + k + 1) % 113) 0 = v) :
    hRec g (r0 + 461 * k) = v := by
  simp only [checkCOnly, Bool.and_eq_true, decide_eq_true_eq] at hC
  rcases hC with ⟨⟨⟨⟨hcstart, hcstep⟩, hczero⟩, _⟩, _⟩
  have hcs : ∀ j < 113, cs.getD j 0 = cSum g J j := cLit_eq_cSum hcstart hcstep
  have hc0 : cSum g J 113 = 0 := by
    have h1 := hcs 112 (by norm_num)
    rw [h1] at hczero
    exact hczero
  rw [hRec_periodic_formula hg hJ hc0 r0 k hr0 hk]
  have hT : sumRange (fun t => uRec g (r0 + 461 * t)) K =
      sumRange (fun t => uFast g (r0 + 461 * t)) K := by
    simp_rw [sumRange_eq_finset, uFast_eq_uRec]
  rw [hT, ← hcs _ (Nat.mod_lt _ (by norm_num)), ← hcs _ (Nat.mod_lt _ (by norm_num))]
  exact hval

private lemma witness_sB_coeff :
    (Polynomial.cyclotomic 1 ℤ * Polynomial.cyclotomic 339 ℤ *
      Polynomial.cyclotomic 1383 ℤ * Polynomial.cyclotomic 52093 ℤ).coeff 8329 = 6210 := by
  rw [coeff_0x69_eq_hRec 8329 (by norm_num)]
  change hRec f69 (31 + 461 * 18) = 6210
  exact eval_hRec_witness f69_zero_of_ge (by norm_num) checkC_0x69
    (by norm_num) (by norm_num) (by decide)

private lemma witness_sA_coeff :
    (Polynomial.cyclotomic 3 ℤ * Polynomial.cyclotomic 113 ℤ *
      Polynomial.cyclotomic 461 ℤ * Polynomial.cyclotomic 156279 ℤ).coeff 9300 = 6210 := by
  let P := Polynomial.cyclotomic 113 ℤ * Polynomial.cyclotomic 461 ℤ *
    Polynomial.cyclotomic 156279 ℤ
  have heq : Polynomial.cyclotomic 3 ℤ * Polynomial.cyclotomic 113 ℤ *
      Polynomial.cyclotomic 461 ℤ * Polynomial.cyclotomic 156279 ℤ = (1 + X + X ^ 2) * P := by
    have h3 : Polynomial.cyclotomic 3 ℤ = 1 + X + X ^ 2 := by
      rw [Polynomial.cyclotomic_three]; ring
    dsimp only [P]; rw [h3]; ring
  rw [heq, add_mul, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_add,
    show X * P = X ^ 1 * P by simp, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
  simp only [show 1 ≤ 9300 by norm_num, show 2 ≤ 9300 by norm_num, if_true]
  have h0 : P.coeff 9300 = 2070 := by
    change P.coeff (3 * 3100 + 0) = 2070
    rw [coeff_0x94_mod3 0 (by norm_num) 3100 (by norm_num)]
    change hRec (fun j => fA (3 * j + 0)) (334 + 461 * 6) = 2070
    exact eval_hRec_witness (fun m h => (fA_zero_of_ge m h).1) (by norm_num) checkC_0x94_0
      (by norm_num) (by norm_num) (by decide)
  have h1 : P.coeff 9299 = 2070 := by
    change P.coeff (3 * 3099 + 2) = 2070
    rw [coeff_0x94_mod3 2 (by norm_num) 3099 (by norm_num)]
    change hRec (fun j => fA (3 * j + 2)) (333 + 461 * 6) = 2070
    exact eval_hRec_witness (fun m h => (fA_zero_of_ge m h).2.2) (by norm_num) checkC_0x94_2
      (by norm_num) (by norm_num) (by decide)
  have h2 : P.coeff 9298 = 2070 := by
    change P.coeff (3 * 3099 + 1) = 2070
    rw [coeff_0x94_mod3 1 (by norm_num) 3099 (by norm_num)]
    change hRec (fun j => fA (3 * j + 1)) (333 + 461 * 6) = 2070
    exact eval_hRec_witness (fun m h => (fA_zero_of_ge m h).2.1) (by norm_num) checkC_0x94_1
      (by norm_num) (by norm_num) (by decide)
  rw [h0, h1, h2]
  norm_num

/-! ### Part 7: 256-mask certificate verifier and `OMA.disproof` -/

private def divAt : Fin 8 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 113
  | ⟨3, _⟩ => 339
  | ⟨4, _⟩ => 461
  | ⟨5, _⟩ => 1383
  | ⟨6, _⟩ => 52093
  | ⟨7, _⟩ => 156279

private def degAt : Fin 8 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 112
  | ⟨3, _⟩ => 224
  | ⟨4, _⟩ => 460
  | ⟨5, _⟩ => 920
  | ⟨6, _⟩ => 51520
  | ⟨7, _⟩ => 103040

private lemma natDegree_cyclotomic_divAt (i : Fin 8) :
    (Polynomial.cyclotomic (divAt i) ℤ).natDegree = degAt i := by
  fin_cases i
  · change (Polynomial.cyclotomic 1 ℤ).natDegree = 1
    rw [Polynomial.natDegree_cyclotomic]; norm_num
  · change (Polynomial.cyclotomic 3 ℤ).natDegree = 2
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime prime_3]
  · exact deg_phi113
  · exact deg_phi339
  · exact deg_phi461
  · exact deg_phi1383
  · exact deg_phi52093
  · exact deg_phi156279

private noncomputable def maskPoly (m : ℕ) : Polynomial ℤ :=
  ∏ i : Fin 8, if (m >>> i.val) % 2 = 1 then Polynomial.cyclotomic (divAt i) ℤ else 1

private def maskDeg (m : ℕ) : ℕ :=
  (if (m >>> 0) % 2 = 1 then 1 else 0) +
  (if (m >>> 1) % 2 = 1 then 2 else 0) +
  (if (m >>> 2) % 2 = 1 then 112 else 0) +
  (if (m >>> 3) % 2 = 1 then 224 else 0) +
  (if (m >>> 4) % 2 = 1 then 460 else 0) +
  (if (m >>> 5) % 2 = 1 then 920 else 0) +
  (if (m >>> 6) % 2 = 1 then 51520 else 0) +
  (if (m >>> 7) % 2 = 1 then 103040 else 0)

private lemma natDegree_maskPoly_le (m : ℕ) : (maskPoly m).natDegree ≤ maskDeg m := by
  unfold maskPoly maskDeg
  rw [Fin.prod_univ_eight]
  have hd : ∀ i : Fin 8, (if (m >>> i.val) % 2 = 1 then Polynomial.cyclotomic (divAt i) ℤ else 1).natDegree ≤
      if (m >>> i.val) % 2 = 1 then degAt i else 0 := by
    intro i
    split_ifs
    · rw [natDegree_cyclotomic_divAt]
    · simp
  have d0 := hd ⟨0, by norm_num⟩
  have d1 := hd ⟨1, by norm_num⟩
  have d2 := hd ⟨2, by norm_num⟩
  have d3 := hd ⟨3, by norm_num⟩
  have d4 := hd ⟨4, by norm_num⟩
  have d5 := hd ⟨5, by norm_num⟩
  have d6 := hd ⟨6, by norm_num⟩
  have d7 := hd ⟨7, by norm_num⟩
  dsimp only [degAt] at d0 d1 d2 d3 d4 d5 d6 d7
  calc _ ≤ _ := Polynomial.natDegree_mul_le
    _ ≤ _ := Nat.add_le_add Polynomial.natDegree_mul_le d7
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add Polynomial.natDegree_mul_le d6) le_rfl
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Polynomial.natDegree_mul_le d5) le_rfl) le_rfl
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Polynomial.natDegree_mul_le d4) le_rfl) le_rfl) le_rfl
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Polynomial.natDegree_mul_le d3) le_rfl) le_rfl) le_rfl) le_rfl
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Polynomial.natDegree_mul_le d2) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add d0 d1) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl

private lemma maskPoly_mul_of_disjoint {m1 m2 m : ℕ}
    (hbit : ∀ i : Fin 8,
      ((m1 >>> i.val) % 2 = 1 ∧ (m2 >>> i.val) % 2 = 0 ∧ (m >>> i.val) % 2 = 1) ∨
      ((m1 >>> i.val) % 2 = 0 ∧ (m2 >>> i.val) % 2 = 1 ∧ (m >>> i.val) % 2 = 1) ∨
      ((m1 >>> i.val) % 2 = 0 ∧ (m2 >>> i.val) % 2 = 0 ∧ (m >>> i.val) % 2 = 0)) :
    maskPoly m = maskPoly m1 * maskPoly m2 := by
  unfold maskPoly
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases hbit i with ⟨h1, h2, hm⟩ | ⟨h1, h2, hm⟩ | ⟨h1, h2, hm⟩ <;> simp [h1, h2, hm]

private def bitDisjointAt (m1 m2 m k : ℕ) : Bool :=
  let b1 := (m1 >>> k) % 2
  let b2 := (m2 >>> k) % 2
  let bm := (m >>> k) % 2
  (b1 == 1 && b2 == 0 && bm == 1) ||
  (b1 == 0 && b2 == 1 && bm == 1) ||
  (b1 == 0 && b2 == 0 && bm == 0)

private def bitsDisjointUnion (m1 m2 m : ℕ) : Bool :=
  bitDisjointAt m1 m2 m 0 && bitDisjointAt m1 m2 m 1 &&
  bitDisjointAt m1 m2 m 2 && bitDisjointAt m1 m2 m 3 &&
  bitDisjointAt m1 m2 m 4 && bitDisjointAt m1 m2 m 5 &&
  bitDisjointAt m1 m2 m 6 && bitDisjointAt m1 m2 m 7

private lemma bitDisjointAt_sound {m1 m2 m k : ℕ} (h : bitDisjointAt m1 m2 m k = true) :
    ((m1 >>> k) % 2 = 1 ∧ (m2 >>> k) % 2 = 0 ∧ (m >>> k) % 2 = 1) ∨
    ((m1 >>> k) % 2 = 0 ∧ (m2 >>> k) % 2 = 1 ∧ (m >>> k) % 2 = 1) ∨
    ((m1 >>> k) % 2 = 0 ∧ (m2 >>> k) % 2 = 0 ∧ (m >>> k) % 2 = 0) := by
  simp only [bitDisjointAt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (⟨⟨h1, h2⟩, hm⟩ | ⟨⟨h1, h2⟩, hm⟩) | ⟨⟨h1, h2⟩, hm⟩
  · exact Or.inl ⟨h1, h2, hm⟩
  · exact Or.inr (Or.inl ⟨h1, h2, hm⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, hm⟩)

private lemma maskPoly_mul_of_bitsDisjointUnion {m1 m2 m : ℕ}
    (h : bitsDisjointUnion m1 m2 m = true) :
    maskPoly m = maskPoly m1 * maskPoly m2 := by
  apply maskPoly_mul_of_disjoint
  simp only [bitsDisjointUnion, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  intro i
  fin_cases i
  · exact bitDisjointAt_sound h0
  · exact bitDisjointAt_sound h1
  · exact bitDisjointAt_sound h2
  · exact bitDisjointAt_sound h3
  · exact bitDisjointAt_sound h4
  · exact bitDisjointAt_sound h5
  · exact bitDisjointAt_sound h6
  · exact bitDisjointAt_sound h7

private def atomH : ℕ → ℕ
  | 0x00 => 1 | 0x01 => 1 | 0x02 => 1 | 0x04 => 1 | 0x08 => 1
  | 0x10 => 1 | 0x20 => 1 | 0x40 => 1 | 0x80 => 2
  | 0x11 => 1 | 0x22 => 1 | 0x0c => 1 | 0x30 => 1
  | 0x44 => 1 | 0x50 => 1 | 0xc0 => 1 | 0x88 => 1 | 0xa0 => 1
  | 0xd4 => 678 | 0xe8 => 1350 | 0x68 => 3521 | 0x69 => 6210 | 0x94 => 2070
  | _ => 0

private def atomL1 : ℕ → ℕ
  | 0x00 => 1 | 0x01 => 2 | 0x02 => 3 | 0x04 => 113 | 0x08 => 225
  | 0x10 => 461 | 0x20 => 921 | 0x11 => 2 | 0x22 => 3
  | 0x0c => 113 | 0x30 => 461 | 0x44 => 113 | 0x50 => 461
  | _ => 0

private def atomStride : ℕ → ℕ
  | 0x44 => 461 | 0x50 => 113 | 0x88 => 461 | 0xa0 => 113
  | _ => 0

private lemma maskPoly_eq_expand_0x22 :
    maskPoly 0x22 = Polynomial.expand ℤ 461 (Polynomial.cyclotomic 3 ℤ) := by
  have h := Polynomial.cyclotomic_expand_eq_cyclotomic_mul prime_461 (n := 3) (by norm_num) ℤ
  rw [show 3 * 461 = 1383 by norm_num] at h
  unfold maskPoly; rw [Fin.prod_univ_eight]; dsimp [divAt]
  rw [h]; ring

private lemma maskPoly_eq_expand_0x0c :
    maskPoly 0x0c = Polynomial.expand ℤ 3 (Polynomial.cyclotomic 113 ℤ) := by
  have h := Polynomial.cyclotomic_expand_eq_cyclotomic_mul prime_3 (n := 113) (by norm_num) ℤ
  rw [show 113 * 3 = 339 by norm_num] at h
  unfold maskPoly; rw [Fin.prod_univ_eight]; dsimp [divAt]
  rw [h]; ring

private lemma maskPoly_eq_expand_0x30 :
    maskPoly 0x30 = Polynomial.expand ℤ 3 (Polynomial.cyclotomic 461 ℤ) := by
  have h := Polynomial.cyclotomic_expand_eq_cyclotomic_mul prime_3 (n := 461) (by norm_num) ℤ
  rw [show 461 * 3 = 1383 by norm_num] at h
  unfold maskPoly; rw [Fin.prod_univ_eight]; dsimp [divAt]
  rw [h]; ring

private lemma maskPoly_eq_expand_0x44 :
    maskPoly 0x44 = Polynomial.expand ℤ 461 (Polynomial.cyclotomic 113 ℤ) := by
  have h := Polynomial.cyclotomic_expand_eq_cyclotomic_mul prime_461 (n := 113) (by norm_num) ℤ
  rw [show 113 * 461 = 52093 by norm_num] at h
  unfold maskPoly; rw [Fin.prod_univ_eight]; dsimp [divAt]
  rw [h]; ring

private lemma maskPoly_eq_expand_0x50 :
    maskPoly 0x50 = Polynomial.expand ℤ 113 (Polynomial.cyclotomic 461 ℤ) := by
  have h := Polynomial.cyclotomic_expand_eq_cyclotomic_mul prime_113 (n := 461) (by norm_num) ℤ
  rw [show 461 * 113 = 52093 by norm_num] at h
  unfold maskPoly; rw [Fin.prod_univ_eight]; dsimp [divAt]
  rw [h]; ring

private lemma maskPoly_eq_expand_0xc0 :
    maskPoly 0xc0 = Polynomial.expand ℤ 3 (Polynomial.cyclotomic 52093 ℤ) := by
  have h := Polynomial.cyclotomic_expand_eq_cyclotomic_mul prime_3 (n := 52093) (by norm_num) ℤ
  rw [show 52093 * 3 = 156279 by norm_num] at h
  unfold maskPoly; rw [Fin.prod_univ_eight]; dsimp [divAt]
  rw [h]; ring

private lemma maskPoly_eq_expand_0x88 :
    maskPoly 0x88 = Polynomial.expand ℤ 461 (Polynomial.cyclotomic 339 ℤ) := by
  have h := Polynomial.cyclotomic_expand_eq_cyclotomic_mul prime_461 (n := 339) (by norm_num) ℤ
  rw [show 339 * 461 = 156279 by norm_num] at h
  unfold maskPoly; rw [Fin.prod_univ_eight]; dsimp [divAt]
  rw [h]; ring

private lemma maskPoly_eq_expand_0xa0 :
    maskPoly 0xa0 = Polynomial.expand ℤ 113 (Polynomial.cyclotomic 1383 ℤ) := by
  have h := Polynomial.cyclotomic_expand_eq_cyclotomic_mul prime_113 (n := 1383) (by norm_num) ℤ
  rw [show 1383 * 113 = 156279 by norm_num] at h
  unfold maskPoly; rw [Fin.prod_univ_eight]; dsimp [divAt]
  rw [h]; ring

private lemma atomH_sound (m : ℕ) (h : atomH m ≠ 0) : height (maskPoly m) ≤ atomH m := by
  rcases (show m = 0x00 ∨ m = 0x01 ∨ m = 0x02 ∨ m = 0x04 ∨ m = 0x08 ∨
      m = 0x10 ∨ m = 0x20 ∨ m = 0x40 ∨ m = 0x80 ∨ m = 0x11 ∨ m = 0x22 ∨
      m = 0x0c ∨ m = 0x30 ∨ m = 0x44 ∨ m = 0x50 ∨ m = 0xc0 ∨ m = 0x88 ∨
      m = 0xa0 ∨ m = 0xd4 ∨ m = 0xe8 ∨ m = 0x68 ∨ m = 0x69 ∨ m = 0x94 by
    by_contra hnot
    push Not at hnot
    unfold atomH at h
    split at h <;> simp_all) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold maskPoly atomH; rw [Fin.prod_univ_eight]; simpa using height_one
  · unfold maskPoly atomH; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simp only [mul_one, Polynomial.cyclotomic_one]
    simpa using height_X_pow_sub_one (n := 1) Nat.one_pos
  · unfold maskPoly atomH; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simpa using height_cyclotomic_prime prime_3
  · unfold maskPoly atomH; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simpa using height_cyclotomic_prime prime_113
  · unfold maskPoly atomH; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simpa using height_phi339
  · unfold maskPoly atomH; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simpa using height_cyclotomic_prime prime_461
  · unfold maskPoly atomH; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simpa using height_phi1383
  · unfold maskPoly atomH; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simpa using height_phi52093
  · unfold maskPoly atomH; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simpa using height_phi156279
  · unfold maskPoly atomH; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simp only [mul_one, prod_X_pow_sub_461]
    exact height_xm_sub_one (by norm_num)
  · rw [maskPoly_eq_expand_0x22, height_expand _ (by norm_num)]
    exact height_cyclotomic_prime prime_3
  · rw [maskPoly_eq_expand_0x0c, height_expand _ (by norm_num)]
    exact height_cyclotomic_prime prime_113
  · rw [maskPoly_eq_expand_0x30, height_expand _ (by norm_num)]
    exact height_cyclotomic_prime prime_461
  · rw [maskPoly_eq_expand_0x44, height_expand _ (by norm_num)]
    exact height_cyclotomic_prime prime_113
  · rw [maskPoly_eq_expand_0x50, height_expand _ (by norm_num)]
    exact height_cyclotomic_prime prime_461
  · rw [maskPoly_eq_expand_0xc0, height_expand _ (by norm_num)]
    exact height_phi52093
  · rw [maskPoly_eq_expand_0x88, height_expand _ (by norm_num)]
    exact height_phi339
  · rw [maskPoly_eq_expand_0xa0, height_expand _ (by norm_num)]
    exact height_phi1383
  · unfold maskPoly atomH; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simpa [mul_assoc] using height_0xd4
  · unfold maskPoly atomH; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simpa [mul_assoc] using height_0xe8
  · unfold maskPoly atomH; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simpa [mul_assoc] using height_0x68
  · unfold maskPoly atomH; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simpa [mul_assoc] using height_0x69
  · unfold maskPoly atomH; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simpa [mul_assoc] using height_0x94

private lemma atomL1_sound (m : ℕ) (h : atomL1 m ≠ 0) : l1Norm (maskPoly m) ≤ atomL1 m := by
  rcases (show m = 0x00 ∨ m = 0x01 ∨ m = 0x02 ∨ m = 0x04 ∨ m = 0x08 ∨
      m = 0x10 ∨ m = 0x20 ∨ m = 0x11 ∨ m = 0x22 ∨ m = 0x0c ∨ m = 0x30 ∨
      m = 0x44 ∨ m = 0x50 by
    by_contra hnot
    push Not at hnot
    unfold atomL1 at h
    split at h <;> simp_all) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold maskPoly atomL1; rw [Fin.prod_univ_eight]; simpa using l1Norm_one
  · unfold maskPoly atomL1; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simp only [mul_one, Polynomial.cyclotomic_one]
    simpa using l1Norm_X_pow_sub_one (n := 1) Nat.one_pos
  · unfold maskPoly atomL1; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simpa using l1Norm_cyclotomic_prime prime_3
  · unfold maskPoly atomL1; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simpa using l1Norm_cyclotomic_prime prime_113
  · unfold maskPoly atomL1; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simp only [mul_one, one_mul]
    have h1 := l1Norm_le_mul_height (Polynomial.cyclotomic 339 ℤ)
    have h2 : (Polynomial.cyclotomic 339 ℤ).natDegree = 224 :=
      natDegree_cyclotomic_divAt ⟨3, by norm_num⟩
    have h3 := height_phi339
    nlinarith
  · unfold maskPoly atomL1; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simpa using l1Norm_cyclotomic_prime prime_461
  · unfold maskPoly atomL1; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simp only [mul_one, one_mul]
    have h1 := l1Norm_le_mul_height (Polynomial.cyclotomic 1383 ℤ)
    have h2 : (Polynomial.cyclotomic 1383 ℤ).natDegree = 920 :=
      natDegree_cyclotomic_divAt ⟨5, by norm_num⟩
    have h3 := height_phi1383
    nlinarith
  · unfold maskPoly atomL1; rw [Fin.prod_univ_eight]; dsimp [divAt]
    simp only [mul_one, prod_X_pow_sub_461]
    exact l1Norm_xm_sub_one (by norm_num)
  · rw [maskPoly_eq_expand_0x22, l1Norm_expand _ (by norm_num)]
    exact l1Norm_cyclotomic_prime prime_3
  · rw [maskPoly_eq_expand_0x0c, l1Norm_expand _ (by norm_num)]
    exact l1Norm_cyclotomic_prime prime_113
  · rw [maskPoly_eq_expand_0x30, l1Norm_expand _ (by norm_num)]
    exact l1Norm_cyclotomic_prime prime_461
  · rw [maskPoly_eq_expand_0x44, l1Norm_expand _ (by norm_num)]
    exact l1Norm_cyclotomic_prime prime_113
  · rw [maskPoly_eq_expand_0x50, l1Norm_expand _ (by norm_num)]
    exact l1Norm_cyclotomic_prime prime_461

private lemma atomStride_sound (m : ℕ) (h : atomStride m ≠ 0) :
    ∃ G : Polynomial ℤ, height G ≤ 1 ∧ maskPoly m = Polynomial.expand ℤ (atomStride m) G := by
  rcases (show m = 0x44 ∨ m = 0x50 ∨ m = 0x88 ∨ m = 0xa0 by
    by_contra hnot; push Not at hnot; unfold atomStride at h; split at h <;> simp_all) with
    rfl | rfl | rfl | rfl
  · exact ⟨Polynomial.cyclotomic 113 ℤ, height_cyclotomic_prime prime_113, maskPoly_eq_expand_0x44⟩
  · exact ⟨Polynomial.cyclotomic 461 ℤ, height_cyclotomic_prime prime_461, maskPoly_eq_expand_0x50⟩
  · exact ⟨Polynomial.cyclotomic 339 ℤ, height_phi339, maskPoly_eq_expand_0x88⟩
  · exact ⟨Polynomial.cyclotomic 1383 ℤ, height_phi1383, maskPoly_eq_expand_0xa0⟩

private def hBoundList : List ℕ := [
  1, 1, 1, 2, 1, 2, 3, 6, 1, 2, 3, 6, 1, 2, 3, 6,
  1, 1, 3, 2, 113, 2, 339, 6, 225, 2, 675, 6, 113, 2, 339, 6,
  1, 2, 1, 2, 113, 226, 3, 6, 225, 450, 3, 6, 113, 226, 3, 6,
  1, 2, 3, 2, 113, 226, 339, 6, 225, 450, 675, 6, 113, 226, 339, 6,
  1, 2, 3, 6, 1, 1, 1, 2, 225, 450, 675, 1350, 1, 2, 3, 6,
  1, 1, 1, 2, 1, 2, 3, 2, 2, 4, 6, 12, 3, 2, 9, 6,
  921, 1842, 3, 6, 2, 4, 3, 3, 3521, 6210, 675, 1350, 450, 900, 3, 6,
  9, 18, 3, 3, 3, 4, 3, 6, 1842, 3684, 6, 12, 461, 900, 9, 6,
  2, 4, 6, 12, 226, 452, 678, 1356, 1, 1, 1, 2, 1, 2, 3, 6,
  922, 4, 2766, 12, 2070, 452, 6210, 1356, 1, 2, 3, 2, 113, 2, 339, 6,
  1, 1, 1, 2, 1, 2, 3, 6, 2, 4, 3, 3, 3, 6, 3, 6,
  5, 2, 15, 2, 461, 2, 1383, 6, 3, 4, 3, 6, 339, 6, 339, 6,
  1, 2, 3, 6, 113, 226, 339, 678, 112, 224, 336, 672, 113, 113, 113, 226,
  461, 2, 1383, 6, 678, 226, 2034, 678, 113, 113, 113, 226, 113, 226, 339, 226,
  456, 912, 3, 6, 113, 113, 113, 226, 1350, 2700, 336, 672, 226, 452, 339, 339,
  461, 461, 461, 6, 461, 226, 1383, 226, 922, 1844, 339, 339, 339, 452, 339, 678
]

private def hCodeList : List ℕ := [
  0, 0, 0, 2, 0, 4, 4, 6, 0, 8, 8, 10, 0, 12, 12, 14,
  0, 0, 16, 2, 16, 4, 20, 21, 16, 8, 24, 25, 16, 12, 28, 29,
  0, 32, 0, 34, 32, 36, 4, 38, 32, 40, 8, 42, 32, 44, 12, 46,
  0, 48, 48, 34, 48, 52, 52, 38, 48, 56, 56, 42, 48, 60, 60, 46,
  0, 64, 64, 66, 0, 324, 324, 70, 64, 72, 72, 74, 324, 76, 76, 78,
  0, 336, 336, 82, 336, 84, 84, 70, 336, 88, 88, 90, 336, 76, 92, 93,
  64, 96, 64, 98, 324, 100, 68, 69, 0, 0, 98, 106, 100, 108, 76, 110,
  336, 112, 80, 81, 324, 100, 84, 118, 88, 120, 88, 122, 76, 117, 92, 110,
  0, 128, 128, 130, 128, 132, 132, 134, 0, 392, 392, 138, 392, 140, 140, 142,
  128, 128, 144, 145, 0, 145, 148, 149, 392, 152, 152, 138, 152, 140, 156, 157,
  0, 416, 416, 162, 416, 164, 164, 166, 416, 168, 136, 137, 416, 172, 140, 174,
  416, 160, 176, 162, 164, 164, 180, 181, 392, 168, 152, 186, 184, 172, 186, 174,
  0, 192, 192, 194, 192, 196, 196, 198, 392, 200, 200, 202, 192, 137, 138, 206,
  192, 192, 208, 209, 0, 209, 212, 213, 392, 392, 392, 218, 152, 220, 220, 206,
  416, 224, 192, 226, 160, 161, 162, 230, 0, 232, 200, 234, 168, 236, 226, 205,
  192, 161, 162, 226, 164, 228, 244, 230, 168, 248, 216, 217, 184, 236, 220, 254
]

private def checkMask (m : ℕ) : Bool :=
  let b := hBoundList.getD m 0
  let c := hCodeList.getD m 0
  decide (b ≤ 6210) &&
  if c == 0 then
    decide (atomH m ≠ 0 ∧ atomH m ≤ b)
  else if c < 256 then
    let m1 := c
    let m2 := m - m1
    decide (m1 < m) &&
    bitsDisjointUnion m1 m2 m &&
    decide (atomL1 m2 ≠ 0 ∧ hBoundList.getD m1 0 * atomL1 m2 ≤ b)
  else
    let m1 := c - 256
    let m2 := m - m1
    let st := atomStride m1
    decide (m1 < m ∧ m2 < m ∧ st ≠ 0) &&
    bitsDisjointUnion m1 m2 m &&
    decide (hBoundList.getD m2 0 * (maskDeg m2 / st + 1) ≤ b)

private lemma checkAllMasks_256 : checkPow2 checkMask 8 0 = true := by decide

private lemma checkAllMasks_sound : ∀ m < 256, checkMask m = true := by
  intro m hm
  have := checkPow2_sound checkMask 8 0 checkAllMasks_256 m hm
  simpa using this

private lemma height_maskPoly_le_hBound :
    ∀ m < 256, height (maskPoly m) ≤ hBoundList.getD m 0 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    have hchk := checkAllMasks_sound m hm
    unfold checkMask at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨_, hrule⟩
    split_ifs at hrule with hc0 hclt
    · simp only [decide_eq_true_eq] at hrule
      exact (atomH_sound m hrule.1).trans hrule.2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrule
      rcases hrule with ⟨⟨hm1lt, hdisj⟩, hl1ne, hmul⟩
      rw [maskPoly_mul_of_bitsDisjointUnion hdisj]
      calc height (maskPoly (hCodeList.getD m 0) * maskPoly (m - hCodeList.getD m 0))
          ≤ height (maskPoly (hCodeList.getD m 0)) * l1Norm (maskPoly (m - hCodeList.getD m 0)) :=
            height_mul_le_height_mul_l1Norm _ _
        _ ≤ hBoundList.getD (hCodeList.getD m 0) 0 * atomL1 (m - hCodeList.getD m 0) :=
            Nat.mul_le_mul (ih _ hm1lt (by omega)) (atomL1_sound _ hl1ne)
        _ ≤ hBoundList.getD m 0 := hmul
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrule
      rcases hrule with ⟨⟨⟨hm1lt, hm2lt, hstne⟩, hdisj⟩, hmul⟩
      let m1 := hCodeList.getD m 0 - 256
      let m2 := m - m1
      let st := atomStride m1
      rcases atomStride_sound m1 hstne with ⟨G, hG, hGeq⟩
      rw [maskPoly_mul_of_bitsDisjointUnion hdisj, hGeq]
      have hstpos : 0 < st := Nat.pos_of_ne_zero hstne
      calc height (Polynomial.expand ℤ st G * maskPoly m2)
          ≤ height G * height (maskPoly m2) * ((maskPoly m2).natDegree / st + 1) :=
            height_expand_mul_le G (maskPoly m2) hstpos
        _ ≤ 1 * hBoundList.getD m2 0 * (maskDeg m2 / st + 1) := by
            apply Nat.mul_le_mul
            · exact Nat.mul_le_mul hG (ih m2 hm2lt (by omega))
            · exact Nat.succ_le_succ (Nat.div_le_div_right (natDegree_maskPoly_le m2))
        _ = hBoundList.getD m2 0 * (maskDeg m2 / st + 1) := by ring
        _ ≤ hBoundList.getD m 0 := hmul

private lemma height_maskPoly_le_6210 (m : ℕ) (hm : m < 256) :
    height (maskPoly m) ≤ 6210 := by
  have hchk := checkAllMasks_sound m hm
  unfold checkMask at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact (height_maskPoly_le_hBound m hm).trans hchk.1

private lemma bit_test_8 (b0 b1 b2 b3 b4 b5 b6 b7 : ℕ)
    (h0 : b0 ≤ 1) (h1 : b1 ≤ 1) (h2 : b2 ≤ 1) (h3 : b3 ≤ 1)
    (h4 : b4 ≤ 1) (h5 : b5 ≤ 1) (h6 : b6 ≤ 1) (h7 : b7 ≤ 1) :
    let m := b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6 + 128 * b7
    m < 256 ∧
    (m >>> 0) % 2 = b0 ∧ (m >>> 1) % 2 = b1 ∧ (m >>> 2) % 2 = b2 ∧ (m >>> 3) % 2 = b3 ∧
    (m >>> 4) % 2 = b4 ∧ (m >>> 5) % 2 = b5 ∧ (m >>> 6) % 2 = b6 ∧ (m >>> 7) % 2 = b7 := by
  simp only [Nat.shiftRight_eq_div_pow]
  omega

private lemma divHeight_le_6210 (s : Finset ℕ) (hs : s ∈ (156279 : ℕ).divisors.powerset) :
    divHeight s ≤ 6210 := by
  rw [Finset.mem_powerset, divisors_156279] at hs
  let b : Fin 8 → ℕ := fun i => if divAt i ∈ s then 1 else 0
  have hb : ∀ i : Fin 8, b i ≤ 1 := fun i => by dsimp only [b]; split_ifs <;> omega
  let m : ℕ :=
    b ⟨0, by norm_num⟩ + 2 * b ⟨1, by norm_num⟩ + 4 * b ⟨2, by norm_num⟩ +
    8 * b ⟨3, by norm_num⟩ + 16 * b ⟨4, by norm_num⟩ + 32 * b ⟨5, by norm_num⟩ +
    64 * b ⟨6, by norm_num⟩ + 128 * b ⟨7, by norm_num⟩
  have hbt := bit_test_8 (b ⟨0, by norm_num⟩) (b ⟨1, by norm_num⟩) (b ⟨2, by norm_num⟩)
    (b ⟨3, by norm_num⟩) (b ⟨4, by norm_num⟩) (b ⟨5, by norm_num⟩) (b ⟨6, by norm_num⟩)
    (b ⟨7, by norm_num⟩) (hb ⟨0, by norm_num⟩) (hb ⟨1, by norm_num⟩) (hb ⟨2, by norm_num⟩)
    (hb ⟨3, by norm_num⟩) (hb ⟨4, by norm_num⟩) (hb ⟨5, by norm_num⟩) (hb ⟨6, by norm_num⟩)
    (hb ⟨7, by norm_num⟩)
  have hm : m < 256 := hbt.1
  have hbit : ∀ i : Fin 8, (m >>> i.val) % 2 = 1 ↔ divAt i ∈ s := by
    have hbi : ∀ i : Fin 8, b i = 1 ↔ divAt i ∈ s := fun i => by
      dsimp only [b]; split_ifs with h <;> simp [h]
    intro i
    fin_cases i
    · rw [show (m >>> 0) % 2 = b ⟨0, by norm_num⟩ from hbt.2.1]; exact hbi ⟨0, by norm_num⟩
    · rw [show (m >>> 1) % 2 = b ⟨1, by norm_num⟩ from hbt.2.2.1]; exact hbi ⟨1, by norm_num⟩
    · rw [show (m >>> 2) % 2 = b ⟨2, by norm_num⟩ from hbt.2.2.2.1]; exact hbi ⟨2, by norm_num⟩
    · rw [show (m >>> 3) % 2 = b ⟨3, by norm_num⟩ from hbt.2.2.2.2.1]; exact hbi ⟨3, by norm_num⟩
    · rw [show (m >>> 4) % 2 = b ⟨4, by norm_num⟩ from hbt.2.2.2.2.2.1]; exact hbi ⟨4, by norm_num⟩
    · rw [show (m >>> 5) % 2 = b ⟨5, by norm_num⟩ from hbt.2.2.2.2.2.2.1]; exact hbi ⟨5, by norm_num⟩
    · rw [show (m >>> 6) % 2 = b ⟨6, by norm_num⟩ from hbt.2.2.2.2.2.2.2.1]; exact hbi ⟨6, by norm_num⟩
    · rw [show (m >>> 7) % 2 = b ⟨7, by norm_num⟩ from hbt.2.2.2.2.2.2.2.2]; exact hbi ⟨7, by norm_num⟩
  have hprod : ∏ d ∈ s, Polynomial.cyclotomic d ℤ = maskPoly m := by
    unfold maskPoly
    have hbij : ∏ i : Fin 8, (if (m >>> i.val) % 2 = 1 then Polynomial.cyclotomic (divAt i) ℤ else 1) =
        ∏ i ∈ (Finset.univ : Finset (Fin 8)).filter (fun i => divAt i ∈ s),
          Polynomial.cyclotomic (divAt i) ℤ := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr (Finset.filter_congr fun i _ => hbit i) fun _ _ => rfl
    rw [hbij]
    symm
    have hinj : Set.InjOn divAt
        (((Finset.univ : Finset (Fin 8)).filter (fun i => divAt i ∈ s)) : Set (Fin 8)) := by
      intro i _ j _ hij
      fin_cases i <;> fin_cases j <;> simp [divAt] at hij ⊢
    rw [← Finset.prod_image (f := fun d => Polynomial.cyclotomic d ℤ) hinj]
    congr 1
    ext d
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hd
      have hmem := hs hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨0, by norm_num⟩, hd, rfl⟩
      · exact ⟨⟨1, by norm_num⟩, hd, rfl⟩
      · exact ⟨⟨2, by norm_num⟩, hd, rfl⟩
      · exact ⟨⟨3, by norm_num⟩, hd, rfl⟩
      · exact ⟨⟨4, by norm_num⟩, hd, rfl⟩
      · exact ⟨⟨5, by norm_num⟩, hd, rfl⟩
      · exact ⟨⟨6, by norm_num⟩, hd, rfl⟩
      · exact ⟨⟨7, by norm_num⟩, hd, rfl⟩
  unfold divHeight
  rw [hprod]
  exact height_maskPoly_le_6210 m hm

private lemma a_156279_ne_one : a 156279 ≠ 1 := by
  let sA : Finset ℕ := {3, 113, 461, 156279}
  let sB : Finset ℕ := {1, 339, 1383, 52093}
  have hsA_mem : sA ∈ (156279 : ℕ).divisors.powerset := by
    rw [Finset.mem_powerset, divisors_156279]; decide
  have hsB_mem : sB ∈ (156279 : ℕ).divisors.powerset := by
    rw [Finset.mem_powerset, divisors_156279]; decide
  have hsA_eq : ∏ d ∈ sA, Polynomial.cyclotomic d ℤ =
      Polynomial.cyclotomic 3 ℤ * Polynomial.cyclotomic 113 ℤ *
        Polynomial.cyclotomic 461 ℤ * Polynomial.cyclotomic 156279 ℤ := by
    dsimp only [sA]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true]
    ring
  have hsB_eq : ∏ d ∈ sB, Polynomial.cyclotomic d ℤ =
      Polynomial.cyclotomic 1 ℤ * Polynomial.cyclotomic 339 ℤ *
        Polynomial.cyclotomic 1383 ℤ * Polynomial.cyclotomic 52093 ℤ := by
    dsimp only [sB]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    ring
  have hgeA : 6210 ≤ divHeight sA := by
    unfold divHeight
    rw [hsA_eq]
    have h := coeff_natAbs_le_height (Polynomial.cyclotomic 3 ℤ * Polynomial.cyclotomic 113 ℤ *
        Polynomial.cyclotomic 461 ℤ * Polynomial.cyclotomic 156279 ℤ) 9300
    rw [witness_sA_coeff] at h
    simpa using h
  have hgeB : 6210 ≤ divHeight sB := by
    unfold divHeight
    rw [hsB_eq]
    have h := coeff_natAbs_le_height (Polynomial.cyclotomic 1 ℤ * Polynomial.cyclotomic 339 ℤ *
        Polynomial.cyclotomic 1383 ℤ * Polynomial.cyclotomic 52093 ℤ) 8329
    rw [witness_sB_coeff] at h
    simpa using h
  have hsup : (156279 : ℕ).divisors.powerset.sup divHeight = 6210 := by
    apply le_antisymm
    · exact Finset.sup_le fun s hs => divHeight_le_6210 s hs
    · exact hgeB.trans (Finset.le_sup (f := divHeight) hsB_mem)
  have hA_val : divHeight sA = 6210 := le_antisymm (divHeight_le_6210 sA hsA_mem) hgeA
  have hB_val : divHeight sB = 6210 := le_antisymm (divHeight_le_6210 sB hsB_mem) hgeB
  have hsub : ({sA, sB} : Finset (Finset ℕ)) ⊆
      (156279 : ℕ).divisors.powerset.filter (fun s => divHeight s = (156279 : ℕ).divisors.powerset.sup divHeight) := by
    intro s hs
    rw [Finset.mem_insert, Finset.mem_singleton] at hs
    rw [Finset.mem_filter, hsup]
    rcases hs with rfl | rfl
    · exact ⟨hsA_mem, hA_val⟩
    · exact ⟨hsB_mem, hB_val⟩
  have hne : sA ≠ sB := by decide
  have hcard : 2 ≤ a 156279 := by
    unfold a
    calc 2 = ({sA, sB} : Finset (Finset ℕ)).card := by rw [Finset.card_pair hne]
      _ ≤ _ := Finset.card_le_card hsub
  omega

end DisproofA117215

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a117215.main) := by
  intro h
  exact DisproofA117215.a_156279_ne_one
    (h 156279 DisproofA117215.odd_156279 DisproofA117215.squarefree_156279
      DisproofA117215.card_primeFactors_156279)
