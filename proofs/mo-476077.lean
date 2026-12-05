import OMAStatements.S_mo_476077

open Polynomial Finset BigOperators

namespace MO476077

noncomputable def eFinset {ι : Type*} (s : Finset ι) (y : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, y i

@[simp]
lemma eFinset_zero {ι : Type*} (s : Finset ι) (y : ι → ℝ) : eFinset s y 0 = 1 := by
  simp [eFinset]

lemma eFinset_one {ι : Type*} (s : Finset ι) (y : ι → ℝ) :
    eFinset s y 1 = ∑ i ∈ s, y i := by
  simp [eFinset, powersetCard_one]

lemma eFinset_eq_zero_of_card_lt {ι : Type*} (s : Finset ι) (y : ι → ℝ) {k : ℕ}
    (hk : s.card < k) : eFinset s y k = 0 := by
  simp [eFinset, powersetCard_eq_empty.mpr hk]

lemma eFinset_smul {ι : Type*} (s : Finset ι) (c : ℝ) (y : ι → ℝ) (k : ℕ) :
    eFinset s (fun i => c * y i) k = c ^ k * eFinset s y k := by
  simp only [eFinset, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp ht).2]

lemma eFinset_insert {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s)
    (y : ι → ℝ) (k : ℕ) :
    eFinset (insert a s) y (k + 1) = eFinset s y (k + 1) + y a * eFinset s y k := by
  simp only [eFinset, powersetCard_succ_insert ha]
  rw [sum_union]
  · congr 1
    rw [sum_image, mul_sum]
    · refine sum_congr rfl fun t ht => ?_
      have hat : a ∉ t := fun h => ha ((mem_powersetCard.mp ht).1 h)
      rw [prod_insert hat]
    · intro t₁ ht₁ t₂ ht₂ heq
      have ha1 : a ∉ t₁ := fun h => ha ((mem_powersetCard.mp ht₁).1 h)
      have ha2 : a ∉ t₂ := fun h => ha ((mem_powersetCard.mp ht₂).1 h)
      have h := congr_arg (fun u => u.erase a) heq
      simpa [erase_insert ha1, erase_insert ha2] using h
  · rw [disjoint_left]
    intro t ht1 ht2
    rw [mem_image] at ht2
    rcases ht2 with ⟨u, _, rfl⟩
    exact ha ((mem_powersetCard.mp ht1).1 (mem_insert_self a u))

lemma eFinset_erase_add {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∈ s)
    (y : ι → ℝ) (k : ℕ) :
    eFinset s y (k + 1) = eFinset (s.erase a) y (k + 1) + y a * eFinset (s.erase a) y k := by
  have hs : insert a (s.erase a) = s := insert_erase ha
  conv_lhs => rw [← hs]
  exact eFinset_insert (notMem_erase a s) y k

lemma eFinset_erase_zero_add {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∈ s)
    (y : ι → ℝ) : ∀ r : ℕ,
    eFinset s y r = eFinset (s.erase a) y r +
      (if r = 0 then 0 else y a * eFinset (s.erase a) y (r - 1))
  | 0 => by simp
  | k + 1 => by simpa using eFinset_erase_add ha y k

lemma eFinset_one_sq {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ) :
    (eFinset s y 1) ^ 2 = (∑ i ∈ s, (y i) ^ 2) + 2 * eFinset s y 2 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [eFinset_eq_zero_of_card_lt ∅ y (by simp), eFinset_eq_zero_of_card_lt ∅ y (by simp)]
    simp
  | @insert a s ha ih =>
    rw [eFinset_one, sum_insert ha, ← eFinset_one, sum_insert ha, eFinset_insert ha y 1,
      eFinset_one] at *
    linarith [ih]

noncomputable def polyOf {ι : Type*} (s : Finset ι) (y : ι → ℝ) : ℝ[X] :=
  ∏ i ∈ s, (X + C (y i))

lemma polyOf_monic {ι : Type*} (s : Finset ι) (y : ι → ℝ) : (polyOf s y).Monic :=
  monic_prod_of_monic s _ fun _ _ => monic_X_add_C _

lemma polyOf_ne_zero {ι : Type*} (s : Finset ι) (y : ι → ℝ) : polyOf s y ≠ 0 :=
  (polyOf_monic s y).ne_zero

lemma polyOf_natDegree {ι : Type*} (s : Finset ι) (y : ι → ℝ) :
    (polyOf s y).natDegree = s.card := by
  rw [polyOf, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp

lemma polyOf_splits {ι : Type*} (s : Finset ι) (y : ι → ℝ) : (polyOf s y).Splits :=
  Splits.prod fun _ _ => Splits.X_add_C _

lemma polyOf_roots {ι : Type*} (s : Finset ι) (y : ι → ℝ) :
    (polyOf s y).roots = s.val.map (fun i => -y i) := by
  have h : polyOf s y = ((s.val.map (fun i => -y i)).map (fun r => X - C r)).prod := by
    rw [Multiset.map_map, polyOf, Finset.prod_eq_multiset_prod]
    congr 1
    exact Multiset.map_congr rfl fun i _ => by simp [sub_eq_add_neg]
  rw [h, roots_multiset_prod_X_sub_C]

lemma coeff_polyOf {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ) :
    ∀ k : ℕ, k ≤ s.card → (polyOf s y).coeff (s.card - k) = eFinset s y k := by
  induction s using Finset.induction_on with
  | empty =>
    intro k hk
    have : k = 0 := Nat.le_zero.mp hk
    subst this
    simp [polyOf]
  | @insert a s ha ih =>
    intro k hk
    have hpoly : polyOf (insert a s) y = (X + C (y a)) * polyOf s y := by
      simp [polyOf, prod_insert ha]
    rw [card_insert_of_notMem ha, hpoly]
    cases k with
    | zero =>
      simp only [Nat.sub_zero, eFinset_zero]
      have hdeg : ((X + C (y a)) * polyOf s y).natDegree = s.card + 1 := by
        rw [← hpoly, ← card_insert_of_notMem ha, polyOf_natDegree, card_insert_of_notMem ha]
      rw [← hdeg]
      have hm := polyOf_monic (insert a s) y
      rw [hpoly] at hm
      exact hm.leadingCoeff
    | succ k' =>
      have hk' : k' ≤ s.card := Nat.le_of_succ_le_succ (by simpa [card_insert_of_notMem ha] using hk)
      rw [eFinset_insert ha]
      have hsub : s.card + 1 - (k' + 1) = s.card - k' := by omega
      rw [hsub, add_mul, coeff_add]
      by_cases hks : k' + 1 ≤ s.card
      · have hsub2 : s.card - k' = (s.card - (k' + 1)) + 1 := by omega
        conv_lhs => arg 1; rw [hsub2]
        rw [coeff_X_mul, coeff_C_mul, ih (k' + 1) hks, ih k' hk']
      · have hkeq : k' = s.card := by omega
        subst hkeq
        rw [Nat.sub_self, coeff_X_mul_zero, zero_add, coeff_C_mul]
        have h0 := ih s.card le_rfl
        rw [Nat.sub_self] at h0
        rw [h0, eFinset_eq_zero_of_card_lt s y (Nat.lt_succ_self s.card), zero_add, mul_comm]

lemma coeff_iterate_derivative_polyOf {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ)
    {m j : ℕ} (hm : m ≤ s.card) (hj : j ≤ m) :
    ((derivative^[s.card - m] (polyOf s y)).coeff (m - j)) =
      ((s.card - j).descFactorial (s.card - m) : ℝ) * eFinset s y j := by
  rw [coeff_iterate_derivative, nsmul_eq_mul]
  have h1 : m - j + (s.card - m) = s.card - j := by omega
  rw [h1, coeff_polyOf s y j (hj.trans hm)]

lemma splits_derivative_of_splits {p : ℝ[X]} (hp : p.Splits) : p.derivative.Splits := by
  by_cases hp0 : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hp0, derivative_C]
    exact Splits.zero
  rw [splits_iff_card_roots]
  have h1 : p.roots.card = p.natDegree := splits_iff_card_roots.mp hp
  have h2 : p.roots.card ≤ p.derivative.roots.card + 1 := card_roots_le_derivative p
  have h3 : p.derivative.roots.card ≤ p.derivative.natDegree := card_roots' p.derivative
  have h4 : p.derivative.natDegree = p.natDegree - 1 := natDegree_derivative p
  omega

lemma splits_iterate_derivative {p : ℝ[X]} (hp : p.Splits) (d : ℕ) :
    (derivative^[d] p).Splits := by
  induction d with
  | zero => simpa using hp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact splits_derivative_of_splits ih

lemma natDegree_iterate_derivative {R : Type*} [Field R] [CharZero R]
    {p : R[X]} (_hp : p ≠ 0) {d : ℕ} (hd : d ≤ p.natDegree) :
    (derivative^[d] p).natDegree = p.natDegree - d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd' : d ≤ p.natDegree := Nat.le_of_succ_le hd
    have h1 := ih hd'
    rw [Function.iterate_succ_apply', natDegree_derivative, h1]
    omega

lemma iterate_derivative_ne_zero {R : Type*} [Field R] [CharZero R]
    {p : R[X]} (hp : p ≠ 0) {d : ℕ} (hd : d ≤ p.natDegree) :
    derivative^[d] p ≠ 0 := by
  intro hz
  by_cases h0 : p.natDegree = d
  · subst h0
    have hl : (derivative^[p.natDegree] p).coeff 0 =
        (p.natDegree.factorial : R) * p.leadingCoeff := by
      rw [coeff_iterate_derivative, zero_add, nsmul_eq_mul, Nat.descFactorial_self, coeff_natDegree]
    rw [hz, coeff_zero] at hl
    have hfac : (p.natDegree.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rcases mul_eq_zero.mp hl.symm with hf | hl
    · exact hfac hf
    · exact hp (leadingCoeff_eq_zero.mp hl)
  · have hdeg := natDegree_iterate_derivative hp hd
    rw [hz, natDegree_zero] at hdeg
    omega

lemma leadingCoeff_iterate_derivative {R : Type*} [Field R] [CharZero R]
    {p : R[X]} (_hp : p ≠ 0) {d : ℕ} (hd : d ≤ p.natDegree) :
    (derivative^[d] p).leadingCoeff =
      ((p.natDegree).descFactorial d : R) * p.leadingCoeff := by
  have hdeg := natDegree_iterate_derivative _hp hd
  rw [← coeff_natDegree, hdeg, coeff_iterate_derivative, nsmul_eq_mul]
  have hadd : p.natDegree - d + d = p.natDegree := Nat.sub_add_cancel hd
  rw [hadd, coeff_natDegree]

lemma splits_reverse_of_splits {p : ℝ[X]} (hp : p.Splits) :
    p.reverse.Splits := by
  by_cases hpz : p = 0
  · subst hpz; simp [Splits.zero]
  have hprod := hp.eq_prod_roots
  have hrev_mul : p.reverse =
      C p.leadingCoeff * (p.roots.map fun r => (X - C r).reverse).prod := by
    conv_lhs => rw [hprod]
    rw [reverse_mul_of_domain, reverse_C]
    congr 1
    clear hprod hp hpz
    induction p.roots using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero]
      rw [show (1 : ℝ[X]) = C 1 from C_1.symm, reverse_C]
    | @cons r s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        reverse_mul_of_domain, ih]
  rw [hrev_mul]
  refine Splits.C_mul (Splits.multisetProd fun q hq => ?_) _
  rw [Multiset.mem_map] at hq
  rcases hq with ⟨r, _, rfl⟩
  exact Splits.of_natDegree_le_one (le_trans (reverse_natDegree_le _) (natDegree_X_sub_C _).le)

lemma natDegree_reverse_of_coeff_zero_ne {p : ℝ[X]} (hp0 : p.coeff 0 ≠ 0) :
    p.reverse.natDegree = p.natDegree := by
  rw [reverse_natDegree]
  have : p.natTrailingDegree = 0 := by
    rw [natTrailingDegree_eq_zero]
    right
    exact hp0
  omega

lemma quadratic_splits_disc {q : ℝ[X]} (hq : q.Splits) (hdeg : q.natDegree = 2) :
    4 * q.coeff 2 * q.coeff 0 ≤ (q.coeff 1) ^ 2 := by
  have hcard : q.roots.card = 2 := by rw [splits_iff_card_roots.mp hq, hdeg]
  rcases Multiset.card_eq_two.mp hcard with ⟨r₁, r₂, hr⟩
  have hqeq := hq.eq_prod_roots
  rw [hr] at hqeq
  have ha : q.leadingCoeff = q.coeff 2 := by rw [← coeff_natDegree, hdeg]
  have hq' : q = C (q.coeff 2 * (r₁ * r₂)) + C (q.coeff 2 * (-(r₁ + r₂))) * X +
      C (q.coeff 2) * X ^ 2 := by
    conv_lhs => rw [hqeq, ha]
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton]
    simp only [map_mul, map_add, map_neg]
    ring
  have hc0 : q.coeff 0 = q.coeff 2 * (r₁ * r₂) := by
    rw [hq']
    simp [coeff_C_mul, coeff_X_pow]
  have hc1 : q.coeff 1 = q.coeff 2 * (-(r₁ + r₂)) := by
    rw [hq']
    simp [coeff_C_mul, coeff_X_pow]
  rw [hc0, hc1]
  nlinarith [sq_nonneg (q.coeff 2 * (r₁ - r₂))]

lemma descFactorial_mul_factorial_nat (m : ℕ) :
    ∀ k ≤ m, m.descFactorial k * (m - k).factorial = m.factorial := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, mul_assoc]
    have hmul : (m - k) * (m - (k + 1)).factorial = (m - k).factorial := by
      have hpos : m - k = (m - (k + 1)) + 1 := by omega
      rw [hpos, Nat.factorial_succ]
    rw [mul_comm (m - k), mul_assoc, mul_comm _ (m - k), hmul]
    exact ih (Nat.le_of_succ_le hk)

lemma descFactorial_mul_factorial_eq {m k : ℕ} (hk : k ≤ m) :
    (m.descFactorial k : ℝ) * ((m - k).factorial : ℝ) = (m.factorial : ℝ) := by
  exact_mod_cast descFactorial_mul_factorial_nat m k hk

lemma newton_ineq {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j + 1 ≤ s.card) :
    (j + 1 : ℝ) * ((s.card - j + 1 : ℕ) : ℝ) * eFinset s y (j - 1) * eFinset s y (j + 1) ≤
      (j : ℝ) * ((s.card - j : ℕ) : ℝ) * (eFinset s y j) ^ 2 := by
  by_cases he : eFinset s y (j + 1) = 0
  · rw [he, mul_zero]
    positivity
  let N := s.card
  let d := N - (j + 1)
  let Q := derivative^[d] (polyOf s y)
  have hQ_splits : Q.Splits := splits_iterate_derivative (polyOf_splits s y) d
  have hd_le : d ≤ (polyOf s y).natDegree := by rw [polyOf_natDegree]; omega
  have hQ_deg : Q.natDegree = j + 1 := by
    rw [natDegree_iterate_derivative (polyOf_ne_zero s y) hd_le, polyOf_natDegree]
    omega
  have hQ_c0 : Q.coeff 0 = (d.factorial : ℝ) * eFinset s y (j + 1) := by
    have h := coeff_iterate_derivative_polyOf s y (m := j + 1) (j := j + 1) (by omega) le_rfl
    simp only [Nat.sub_self] at h
    simpa [Q, d, N, Nat.descFactorial_self] using h
  have hQ_c0_ne : Q.coeff 0 ≠ 0 := by
    rw [hQ_c0]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) he
  let Qr := Q.reverse
  have hQr_splits : Qr.Splits := splits_reverse_of_splits hQ_splits
  have hQr_deg : Qr.natDegree = j + 1 := by
    rw [natDegree_reverse_of_coeff_zero_ne hQ_c0_ne, hQ_deg]
  let R := derivative^[j - 1] Qr
  have hR_splits : R.Splits := splits_iterate_derivative hQr_splits (j - 1)
  have hj_le : j - 1 ≤ Qr.natDegree := by omega
  have hQr_ne : Qr ≠ 0 := reverse_eq_zero.not.mpr (iterate_derivative_ne_zero (polyOf_ne_zero s y) hd_le)
  have hR_deg : R.natDegree = 2 := by
    rw [natDegree_iterate_derivative hQr_ne hj_le, hQr_deg]
    omega
  have hdisc := quadratic_splits_disc hR_splits hR_deg
  have hR_coeff : ∀ r ≤ 2,
      R.coeff r = (((r + (j - 1)).descFactorial (j - 1) : ℕ) : ℝ) *
        (((N - (r + (j - 1))).descFactorial d : ℕ) : ℝ) * eFinset s y (r + (j - 1)) := by
    intro r hr
    rw [show R = derivative^[j - 1] Qr from rfl, coeff_iterate_derivative, nsmul_eq_mul]
    have hle : r + (j - 1) ≤ j + 1 := by omega
    rw [show Qr = Q.reverse from rfl, coeff_reverse, hQ_deg, revAt_le hle]
    have hc := coeff_iterate_derivative_polyOf s y (m := j + 1) (j := r + (j - 1)) (by omega) hle
    change Q.coeff (j + 1 - (r + (j - 1))) = _ at hc
    rw [hc]
    ring
  have hc0 := hR_coeff 0 (by omega)
  have hc1 := hR_coeff 1 (by omega)
  have hc2 := hR_coeff 2 (by omega)
  simp only [zero_add] at hc0
  rw [show 1 + (j - 1) = j by omega] at hc1
  rw [show 2 + (j - 1) = j + 1 by omega] at hc2
  set A : ℝ := ((j - 1).factorial : ℝ)
  set B : ℝ := (d.factorial : ℝ)
  have hA_pos : 0 < A := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hB_pos : 0 < B := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hdf1 : ((j - 1).descFactorial (j - 1) : ℝ) = A := by
    rw [Nat.descFactorial_self]
  have hdf2 : (j.descFactorial (j - 1) : ℝ) = (j : ℝ) * A := by
    have h := descFactorial_mul_factorial_eq (m := j) (k := j - 1) (by omega)
    rw [show j - (j - 1) = 1 by omega, Nat.factorial_one, Nat.cast_one, mul_one] at h
    rw [h]
    have hj_eq : j = (j - 1) + 1 := by omega
    conv_lhs => rw [hj_eq, Nat.factorial_succ, Nat.cast_mul, ← hj_eq]
  have hdf3 : 2 * ((j + 1).descFactorial (j - 1) : ℝ) = (j + 1 : ℝ) * (j : ℝ) * A := by
    have h := descFactorial_mul_factorial_eq (m := j + 1) (k := j - 1) (by omega)
    rw [show j + 1 - (j - 1) = 2 by omega, Nat.factorial_two] at h
    have hj_eq : j = (j - 1) + 1 := by omega
    have hfac : ((j + 1).factorial : ℝ) = (j + 1 : ℝ) * (j : ℝ) * A := by
      rw [Nat.factorial_succ]
      conv_lhs => rw [hj_eq, Nat.factorial_succ, ← hj_eq]
      push_cast
      ring
    rw [mul_comm, ← hfac, ← h]
    push_cast
    ring
  have hN0 : 2 * ((N - (j - 1)).descFactorial d : ℝ) =
      ((N - j + 1 : ℕ) : ℝ) * ((N - j : ℕ) : ℝ) * B := by
    have h := descFactorial_mul_factorial_eq (m := N - (j - 1)) (k := d) (by omega)
    rw [show N - (j - 1) - d = 2 by omega, Nat.factorial_two] at h
    have h1 : N - (j - 1) = (N - j) + 1 := by omega
    have h2 : N - j = d + 1 := by omega
    have hfac : ((N - (j - 1)).factorial : ℝ) = ((N - j + 1 : ℕ) : ℝ) * ((N - j : ℕ) : ℝ) * B := by
      rw [h1, Nat.factorial_succ]
      conv_lhs => rw [h2, Nat.factorial_succ, ← h2]
      simp only [Nat.cast_mul, Nat.cast_succ]
      dsimp [B]
      ring
    rw [mul_comm, ← hfac, ← h]
    push_cast
    ring
  have hN1 : ((N - j).descFactorial d : ℝ) = ((N - j : ℕ) : ℝ) * B := by
    have h := descFactorial_mul_factorial_eq (m := N - j) (k := d) (by omega)
    rw [show N - j - d = 1 by omega, Nat.factorial_one, Nat.cast_one, mul_one] at h
    rw [h]
    have h2 : N - j = d + 1 := by omega
    conv_lhs => rw [h2, Nat.factorial_succ, Nat.cast_mul, ← h2]
  have hN2 : ((N - (j + 1)).descFactorial d : ℝ) = B := by
    change (d.descFactorial d : ℝ) = B
    rw [Nat.descFactorial_self]
  have h4ac : 4 * R.coeff 2 * R.coeff 0 =
      (2 * ((j + 1).descFactorial (j - 1) : ℝ)) * (2 * ((N - (j - 1)).descFactorial d : ℝ)) *
        ((N - (j + 1)).descFactorial d : ℝ) * ((j - 1).descFactorial (j - 1) : ℝ) *
        eFinset s y (j - 1) * eFinset s y (j + 1) := by
    rw [hc2, hc0]
    ring
  rw [hdf3, hN0, hN2, hdf1] at h4ac
  have hb2 : (R.coeff 1) ^ 2 =
      ((j : ℝ) * A * ((N - j : ℕ) : ℝ) * B * eFinset s y j) ^ 2 := by
    rw [hc1, hdf2, hN1]
    ring
  have hmul : (j : ℝ) * ((N - j : ℕ) : ℝ) * A ^ 2 * B ^ 2 *
      ((j + 1 : ℝ) * ((N - j + 1 : ℕ) : ℝ) * eFinset s y (j - 1) * eFinset s y (j + 1)) ≤
      (j : ℝ) * ((N - j : ℕ) : ℝ) * A ^ 2 * B ^ 2 *
      ((j : ℝ) * ((N - j : ℕ) : ℝ) * (eFinset s y j) ^ 2) := by
    nlinarith [hdisc, h4ac, hb2]
  have hc_pos : 0 < (j : ℝ) * ((N - j : ℕ) : ℝ) * A ^ 2 * B ^ 2 := by
    have h1 : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
    have h2 : (0 : ℝ) < ((N - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  exact le_of_mul_le_mul_left hmul hc_pos

lemma roots_nonpos_of_coeffs_nonneg {p : ℝ[X]} (hp_pos : 0 < p.leadingCoeff)
    (hc : ∀ j, 0 ≤ p.coeff j) {r : ℝ} (hr : r ∈ p.roots) : r ≤ 0 := by
  by_contra hlt
  push Not at hlt
  have hev : p.eval r = 0 := isRoot_of_mem_roots hr
  have hsum : p.eval r = ∑ j ∈ range (p.natDegree + 1), p.coeff j * r ^ j := by
    rw [eval_eq_sum_range]
  have hterm : p.leadingCoeff * r ^ p.natDegree ≤ p.eval r := by
    rw [hsum, ← coeff_natDegree]
    refine single_le_sum (fun j _ => mul_nonneg (hc j) (pow_nonneg hlt.le j)) ?_
    simp
  have hpos : 0 < p.leadingCoeff * r ^ p.natDegree := mul_pos hp_pos (pow_pos hlt _)
  linarith

lemma multiset_prod_coeffs_nonneg (rs : Multiset ℝ) (hrs : ∀ r ∈ rs, r ≤ 0) :
    ∀ j, 0 ≤ (rs.map fun r => X - C r).prod.coeff j := by
  induction rs using Multiset.induction_on with
  | empty =>
    intro j
    simp [coeff_one]
    split_ifs <;> norm_num
  | @cons r rs ih =>
    intro j
    rw [Multiset.map_cons, Multiset.prod_cons]
    have hr : r ≤ 0 := hrs r (Multiset.mem_cons_self r rs)
    have ih' := ih fun x hx => hrs x (Multiset.mem_cons_of_mem hx)
    rw [sub_mul, coeff_sub]
    cases j with
    | zero =>
      rw [coeff_X_mul_zero, zero_sub, coeff_C_mul]
      nlinarith [ih' 0]
    | succ j =>
      rw [coeff_X_mul, coeff_C_mul]
      have h1 : 0 ≤ (rs.map fun r => X - C r).prod.coeff j := ih' j
      have h2 : 0 ≤ (-r) * (rs.map fun r => X - C r).prod.coeff (j + 1) :=
        mul_nonneg (neg_nonneg.mpr hr) (ih' (j + 1))
      linarith

lemma coeffs_nonneg_of_splits_roots_nonpos {p : ℝ[X]} (hp : p.Splits)
    (hp_lc : 0 ≤ p.leadingCoeff) (hr : ∀ r ∈ p.roots, r ≤ 0) : ∀ j, 0 ≤ p.coeff j := by
  intro j
  rw [hp.eq_prod_roots, coeff_C_mul]
  exact mul_nonneg hp_lc (multiset_prod_coeffs_nonneg p.roots hr j)

lemma multiset_prod_coeffs_pos (rs : Multiset ℝ) (hrs : ∀ r ∈ rs, r < 0) :
    ∀ j ≤ rs.card, 0 < (rs.map fun r => X - C r).prod.coeff j := by
  induction rs using Multiset.induction_on with
  | empty =>
    intro j hj
    have : j = 0 := Nat.le_zero.mp hj
    subst this
    simp
  | @cons r rs ih =>
    intro j hj
    rw [Multiset.map_cons, Multiset.prod_cons]
    have hr : r < 0 := hrs r (Multiset.mem_cons_self r rs)
    have ih' := ih fun x hx => hrs x (Multiset.mem_cons_of_mem hx)
    have hnn := multiset_prod_coeffs_nonneg rs (fun x hx => (hrs x (Multiset.mem_cons_of_mem hx)).le)
    rw [sub_mul, coeff_sub]
    cases j with
    | zero =>
      rw [coeff_X_mul_zero, zero_sub, coeff_C_mul]
      have h0 := ih' 0 (Nat.zero_le _)
      nlinarith
    | succ j =>
      rw [coeff_X_mul, coeff_C_mul]
      have hj' : j ≤ rs.card := Nat.le_of_succ_le_succ (by simpa using hj)
      have h1 : 0 < (rs.map fun r => X - C r).prod.coeff j := ih' j hj'
      have h2 : 0 ≤ (-r) * (rs.map fun r => X - C r).prod.coeff (j + 1) :=
        mul_nonneg (neg_nonneg.mpr hr.le) (hnn (j + 1))
      linarith

lemma coeffs_pos_of_splits_roots_neg {p : ℝ[X]} (hp : p.Splits)
    (hp_lc : 0 < p.leadingCoeff) (hr : ∀ r ∈ p.roots, r < 0) :
    ∀ j ≤ p.natDegree, 0 < p.coeff j := by
  intro j hj
  rw [hp.eq_prod_roots, coeff_C_mul]
  have hcard : j ≤ p.roots.card := by rw [splits_iff_card_roots.mp hp]; exact hj
  exact mul_pos hp_lc (multiset_prod_coeffs_pos p.roots hr j hcard)

lemma multiset_map_count_zero {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ) :
    (s.val.map (fun i => -y i)).count 0 = (s.filter (fun i => y i = 0)).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [insert_val_of_notMem ha, Multiset.map_cons, filter_insert]
    by_cases hy : y a = 0
    · have hna : a ∉ s.filter (fun i => y i = 0) := fun h => ha (mem_filter.mp h).1
      have h0 : -y a = 0 := by simp [hy]
      rw [h0, Multiset.count_cons_self, if_pos hy, card_insert_of_notMem hna, ih]
    · have hne : -y a ≠ 0 := neg_ne_zero.mpr hy
      rw [Multiset.count_cons_of_ne hne.symm, if_neg hy, ih]

lemma lemma1_zero_tail {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r < s.card)
    (hge : ∀ j ≤ r, 0 ≤ eFinset s y j) (hzero : eFinset s y r = 0)
    (hnext : 0 ≤ eFinset s y (r + 1)) :
    ∀ j, r ≤ j → eFinset s y j = 0 := by
  by_contra hbad
  push Not at hbad
  have hex : ∃ j, r < j ∧ j ≤ s.card ∧ eFinset s y j ≠ 0 := by
    rcases hbad with ⟨j, hjr, hjne⟩
    have hjle : j ≤ s.card := by
      by_contra hgt
      push Not at hgt
      exact hjne (eFinset_eq_zero_of_card_lt s y hgt)
    refine ⟨j, lt_of_le_of_ne hjr (fun h => hjne (h ▸ hzero)), hjle, hjne⟩
  classical
  let s0 := Nat.find hex
  have hs0_spec : r < s0 ∧ s0 ≤ s.card ∧ eFinset s y s0 ≠ 0 := Nat.find_spec hex
  have hs0_min : ∀ j < s0, ¬ (r < j ∧ j ≤ s.card ∧ eFinset s y j ≠ 0) :=
    fun j hj => Nat.find_min hex hj
  have hs0_ge : ∀ j, r ≤ j → j < s0 → eFinset s y j = 0 := by
    intro j hjr hjs
    by_cases hjeq : j = r
    · exact hjeq ▸ hzero
    · have := hs0_min j hjs
      push Not at this
      exact this (lt_of_le_of_ne hjr (Ne.symm hjeq)) (by omega)
  by_cases hs0_eq : s0 = r + 1
  · let d := s.card - (r + 1)
    let h := derivative^[d] (polyOf s y)
    have hh_splits : h.Splits := splits_iterate_derivative (polyOf_splits s y) d
    have hd_le : d ≤ (polyOf s y).natDegree := by rw [polyOf_natDegree]; omega
    have hh_deg : h.natDegree = r + 1 := by
      rw [natDegree_iterate_derivative (polyOf_ne_zero s y) hd_le, polyOf_natDegree]; omega
    have hh_lc : 0 < h.leadingCoeff := by
      rw [leadingCoeff_iterate_derivative (polyOf_ne_zero s y) hd_le, polyOf_natDegree,
        (polyOf_monic s y).leadingCoeff, mul_one]
      exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
    have hh_coeff : ∀ k ≤ r + 1,
        h.coeff (r + 1 - k) = ((s.card - k).descFactorial d : ℝ) * eFinset s y k :=
      fun k hk => coeff_iterate_derivative_polyOf s y (m := r + 1) (by omega) hk
    have hh_coeffs_nn : ∀ t, 0 ≤ h.coeff t := by
      intro t
      by_cases ht : t ≤ r + 1
      · have hk : r + 1 - t ≤ r + 1 := by omega
        have heq := hh_coeff (r + 1 - t) hk
        rw [show r + 1 - (r + 1 - t) = t by omega] at heq
        rw [heq]
        refine mul_nonneg (Nat.cast_nonneg _) ?_
        by_cases hkr : r + 1 - t ≤ r
        · exact hge _ hkr
        · have : r + 1 - t = r + 1 := by omega
          rw [this]; exact hnext
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    have hh_c0 : h.coeff 0 ≠ 0 := by
      have h0 := hh_coeff (r + 1) le_rfl
      rw [Nat.sub_self] at h0
      rw [h0]
      refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))) ?_
      rw [← hs0_eq]; exact hs0_spec.2.2
    have hh_c1 : h.coeff 1 = 0 := by
      have h1 := hh_coeff r (by omega)
      rw [show r + 1 - r = 1 by omega] at h1
      rw [h1, hzero, mul_zero]
    have hh_roots_neg : ∀ ρ ∈ h.roots, ρ < 0 := by
      intro ρ hρ
      have hle := roots_nonpos_of_coeffs_nonneg hh_lc hh_coeffs_nn hρ
      refine lt_of_le_of_ne hle ?_
      intro h0
      subst h0
      have := isRoot_of_mem_roots hρ
      rw [IsRoot, ← coeff_zero_eq_eval_zero] at this
      exact hh_c0 this
    have hev0 : h.eval 0 ≠ 0 := by rwa [← coeff_zero_eq_eval_zero]
    have hdiv := hh_splits.eval_derivative_div_eval_of_ne_zero hev0
    have hlhs : h.derivative.eval 0 / h.eval 0 = 0 := by
      rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_derivative]
      simp [hh_c1]
    rw [hlhs] at hdiv
    have hpos_sum : 0 < (h.roots.map fun z => 1 / (0 - z)).sum := by
      have hcard_pos : 0 < h.roots.card := by
        rw [splits_iff_card_roots.mp hh_splits, hh_deg]; omega
      rw [Multiset.card_pos] at hcard_pos
      rcases Multiset.exists_mem_of_ne_zero hcard_pos with ⟨z0, hz0⟩
      have hpos0 : 0 < 1 / (0 - z0) := by
        have := hh_roots_neg z0 hz0
        positivity
      have hnonneg : ∀ x ∈ h.roots.map (fun z => 1 / (0 - z)), 0 ≤ x := by
        intro x hx
        rw [Multiset.mem_map] at hx
        rcases hx with ⟨z, hz, rfl⟩
        have := hh_roots_neg z hz
        positivity
      have hmem : 1 / (0 - z0) ∈ h.roots.map (fun z => 1 / (0 - z)) :=
        Multiset.mem_map_of_mem _ hz0
      have hle := Multiset.single_le_sum hnonneg (1 / (0 - z0)) hmem
      linarith
    linarith
  · have hs0_ge2 : r + 2 ≤ s0 := by omega
    let d := s.card - s0
    let g := derivative^[d] (polyOf s y)
    have hg_splits : g.Splits := splits_iterate_derivative (polyOf_splits s y) d
    have hd_le : d ≤ (polyOf s y).natDegree := by rw [polyOf_natDegree]; omega
    have hg_ne : g ≠ 0 := iterate_derivative_ne_zero (polyOf_ne_zero s y) hd_le
    have hg_deg : g.natDegree = s0 := by
      rw [natDegree_iterate_derivative (polyOf_ne_zero s y) hd_le, polyOf_natDegree]; omega
    have hg_coeff : ∀ k ≤ s0,
        g.coeff (s0 - k) = ((s.card - k).descFactorial d : ℝ) * eFinset s y k :=
      fun k hk => coeff_iterate_derivative_polyOf s y (m := s0) hs0_spec.2.1 hk
    have hg_c0 : g.coeff 0 ≠ 0 := by
      have h0 := hg_coeff s0 le_rfl
      rw [Nat.sub_self] at h0
      rw [h0]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega))))
        hs0_spec.2.2
    have hg_c1 : g.coeff 1 = 0 := by
      have h1 := hg_coeff (s0 - 1) (by omega)
      rw [show s0 - (s0 - 1) = 1 by omega] at h1
      rw [h1, hs0_ge (s0 - 1) (by omega) (by omega), mul_zero]
    have hg_c2 : g.coeff 2 = 0 := by
      have h2 := hg_coeff (s0 - 2) (by omega)
      rw [show s0 - (s0 - 2) = 2 by omega] at h2
      rw [h2, hs0_ge (s0 - 2) (by omega) (by omega), mul_zero]
    let gr := g.reverse
    have hgr_splits : gr.Splits := splits_reverse_of_splits hg_splits
    have hgr_deg : gr.natDegree = s0 := by rw [natDegree_reverse_of_coeff_zero_ne hg_c0, hg_deg]
    have hgr_lc : gr.leadingCoeff = g.coeff 0 := by
      rw [reverse_leadingCoeff, trailingCoeff, show g.natTrailingDegree = 0 from
        natTrailingDegree_eq_zero.mpr (Or.inr hg_c0)]
    have hgr_lc_ne : gr.leadingCoeff ≠ 0 := by rw [hgr_lc]; exact hg_c0
    have hgr_c1 : gr.coeff (s0 - 1) = 0 := by
      rw [show gr = g.reverse from rfl, coeff_reverse, hg_deg, revAt_le (by omega),
        show s0 - (s0 - 1) = 1 by omega, hg_c1]
    have hgr_c2 : gr.coeff (s0 - 2) = 0 := by
      rw [show gr = g.reverse from rfl, coeff_reverse, hg_deg, revAt_le (by omega),
        show s0 - (s0 - 2) = 2 by omega, hg_c2]
    have hcard : gr.roots.card = s0 := by rw [splits_iff_card_roots.mp hgr_splits, hgr_deg]
    let L := gr.roots.toList
    have hL_len : L.length = s0 := by simp [L, hcard]
    let u : Fin s0 → ℝ := fun i => -L[i.1]'(by omega)
    have hgr_eq : gr = C gr.leadingCoeff * polyOf Finset.univ u := by
      have hp := hgr_splits.eq_prod_roots
      have hmap : gr.roots = (Finset.univ : Finset (Fin s0)).val.map (fun i => -u i) := by
        have hu : (fun i : Fin s0 => -u i) = fun i => L[i.1]'(by omega) := by
          ext i; simp [u]
        rw [hu]
        have hlist : (List.ofFn (fun i : Fin s0 => L[i.1]'(by omega))) = L := by
          refine List.ext_getElem (by simp [hL_len]) fun i h1 h2 => by simp
        change gr.roots = Multiset.map (fun i : Fin s0 => L[i.1]'(by omega))
          (Finset.univ : Finset (Fin s0)).val
        rw [show (Finset.univ : Finset (Fin s0)).val = ↑(List.finRange s0) from rfl]
        rw [Multiset.map_coe, ← List.ofFn_eq_map, hlist]
        exact (Multiset.coe_toList gr.roots).symm
      have hpoly_eq := (polyOf_splits (Finset.univ : Finset (Fin s0)) u).eq_prod_roots
      rw [(polyOf_monic _ _).leadingCoeff, C_1, one_mul, polyOf_roots] at hpoly_eq
      rw [← hmap] at hpoly_eq
      conv_lhs => rw [hp]
      exact congr_arg (C gr.leadingCoeff * ·) hpoly_eq.symm
    have he1 : eFinset Finset.univ u 1 = 0 := by
      have hc := coeff_polyOf (Finset.univ : Finset (Fin s0)) u 1 (by simp; omega)
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      have h1 : gr.coeff (s0 - 1) = gr.leadingCoeff * eFinset Finset.univ u 1 := by
        conv_lhs => rw [hgr_eq, coeff_C_mul, hc]
      rw [hgr_c1] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hgr_lc_ne
    have he2 : eFinset Finset.univ u 2 = 0 := by
      have hc := coeff_polyOf (Finset.univ : Finset (Fin s0)) u 2 (by simp; omega)
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      have h2 : gr.coeff (s0 - 2) = gr.leadingCoeff * eFinset Finset.univ u 2 := by
        conv_lhs => rw [hgr_eq, coeff_C_mul, hc]
      rw [hgr_c2] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_left hgr_lc_ne
    have hsq := eFinset_one_sq (Finset.univ : Finset (Fin s0)) u
    rw [he1, he2] at hsq
    have hsum0 : ∑ i : Fin s0, (u i) ^ 2 = 0 := by linarith
    have hu0 : ∀ i : Fin s0, u i = 0 := by
      intro i
      have hle : (u i) ^ 2 ≤ ∑ j : Fin s0, (u j) ^ 2 :=
        single_le_sum (fun j _ => sq_nonneg (u j)) (mem_univ i)
      have hsq0 : (u i) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have h0mem : (0 : ℝ) ∈ gr.roots := by
      have hi : (0 : ℕ) < s0 := by omega
      have hL0 : L[0] = 0 := by
        have := hu0 ⟨0, hi⟩
        simp only [u, neg_eq_zero] at this
        exact this
      rw [← hL0]
      exact Multiset.mem_toList.mp (List.getElem_mem _)
    have hgr_c0 : gr.coeff 0 = 0 := by
      have := isRoot_of_mem_roots h0mem
      rwa [IsRoot, ← coeff_zero_eq_eval_zero] at this
    rw [show gr = g.reverse from rfl, coeff_zero_reverse] at hgr_c0
    exact hg_ne (leadingCoeff_eq_zero.mp hgr_c0)

lemma lemma1_pos {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ) {m : ℕ}
    (hm2 : 2 ≤ m) (hms : m ≤ s.card)
    (hle1 : ∀ i ∈ s, y i ≤ 1) (he1 : eFinset s y 1 = (m : ℝ) - 1)
    (hge : ∀ j, 1 ≤ j → j ≤ m → 0 ≤ eFinset s y j) :
    ∀ r ≤ m - 1, 0 < eFinset s y r := by
  intro r hr
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · simp
  have hge0 : ∀ j ≤ r, 0 ≤ eFinset s y j := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp
    · exact hge j hj1 (by omega)
  rcases lt_or_eq_of_le (hge r hr1 (by omega)) with hpos | hz
  · exact hpos
  · exfalso
    have hall : ∀ j, r ≤ j → eFinset s y j = 0 :=
      lemma1_zero_tail s y hr1 (by omega) hge0 hz.symm (hge (r + 1) (by omega) (by omega))
    let k0 := s.card - (r - 1)
    have hk0_dvd : X ^ k0 ∣ polyOf s y := by
      rw [X_pow_dvd_iff]
      intro d hd
      have hsd : s.card - d ≥ r := by omega
      have hds : s.card - d ≤ s.card := by omega
      have hcoeff := coeff_polyOf s y (s.card - d) hds
      rw [show s.card - (s.card - d) = d by omega] at hcoeff
      rw [hcoeff, hall _ hsd]
    have hroots_le : Multiset.replicate k0 (0 : ℝ) ≤ (polyOf s y).roots := by
      rw [← Multiset.prod_X_sub_C_dvd_iff_le_roots (polyOf_ne_zero s y)]
      simpa [sub_zero, Multiset.map_replicate, Multiset.prod_replicate] using hk0_dvd
    have hcount : k0 ≤ (polyOf s y).roots.count 0 := by
      simpa using Multiset.count_le_of_le 0 hroots_le
    rw [polyOf_roots, multiset_map_count_zero] at hcount
    let Z := s.filter (fun i => y i = 0)
    have hZ_sub : Z ⊆ s := filter_subset _ _
    have hZ_le : Z.card ≤ s.card := card_le_card hZ_sub
    have hrs : r - 1 ≤ s.card := by omega
    have hcount' : s.card - (r - 1) ≤ Z.card := hcount
    have hcard_sdiff : (s \ Z).card ≤ r - 1 := by
      rw [card_sdiff_of_subset hZ_sub]
      omega
    have hsum_eq : eFinset s y 1 = ∑ i ∈ s \ Z, y i := by
      rw [eFinset_one, ← sum_sdiff hZ_sub]
      have hZ0 : ∑ i ∈ Z, y i = 0 := sum_eq_zero fun i hi => (mem_filter.mp hi).2
      rw [hZ0, add_zero]
    have hsum_le : ∑ i ∈ s \ Z, y i ≤ ((s \ Z).card : ℝ) := by
      calc ∑ i ∈ s \ Z, y i ≤ ∑ _i ∈ s \ Z, (1 : ℝ) :=
            sum_le_sum fun i hi => hle1 i (sdiff_subset hi)
        _ = ((s \ Z).card : ℝ) := by simp
    have hle_m : ((s \ Z).card : ℝ) ≤ (m : ℝ) - 2 := by
      have : (s \ Z).card ≤ m - 2 := by omega
      have hcast : ((s \ Z).card : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hm2] at hcast
      exact hcast
    linarith

-- Lemma 2: Strong Dropping Lemma via Gauss-Lucas in lower half plane
lemma complex_inv_im_neg {z : ℂ} (_hz : z ≠ 0) :
    (1 / z).im = -z.im / Complex.normSq z := by
  rw [one_div, Complex.inv_im]

lemma multiset_sum_im (m : Multiset ℂ) : (m.sum).im = (m.map Complex.im).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => simp [ih]

lemma gauss_lucas_im_le_zero {Q : ℂ[X]} (hQ : Q ≠ 0) (hroots : ∀ z ∈ Q.roots, z.im ≤ 0) :
    ∀ w ∈ Q.derivative.roots, w.im ≤ 0 := by
  intro w hw
  by_contra hlt
  push Not at hlt
  have hw_notin : w ∉ Q.roots := fun h => by linarith [hroots w h]
  have hQ_eval : Q.eval w ≠ 0 := by
    intro hev
    exact hw_notin ((mem_roots hQ).mpr hev)
  have hsplits : Q.Splits := IsAlgClosed.splits Q
  have hdiv := hsplits.eval_derivative_div_eval_of_ne_zero hQ_eval
  have hdne : Q.derivative ≠ 0 := ne_zero_of_mem_roots hw
  have hdw : Q.derivative.eval w = 0 := isRoot_of_mem_roots hw
  rw [hdw, zero_div] at hdiv
  have him : (0 : ℝ) = (Q.roots.map fun z => (1 / (w - z)).im).sum := by
    have h := congr_arg Complex.im hdiv.symm
    rw [Complex.zero_im, multiset_sum_im, Multiset.map_map] at h
    exact h.symm
  have hcard_pos : 0 < Q.roots.card := by
    have hd_pos : 0 < Q.derivative.roots.card :=
      Multiset.card_pos.mpr (fun h => by simp [h] at hw)
    have hle : Q.derivative.natDegree + 1 ≤ Q.natDegree := by
      rw [natDegree_derivative]
      have : 0 < Q.natDegree := by
        by_contra hz
        have h0 : Q.natDegree = 0 := by omega
        rw [eq_C_of_natDegree_eq_zero h0, derivative_C] at hdne
        exact hdne rfl
      omega
    have hrc := splits_iff_card_roots.mp hsplits
    have hdc := card_roots' Q.derivative
    omega
  rw [Multiset.card_pos] at hcard_pos
  rcases Multiset.exists_mem_of_ne_zero hcard_pos with ⟨z0, hz0⟩
  have hterm_neg : ∀ z ∈ Q.roots, (1 / (w - z)).im < 0 := by
    intro z hz
    have hne : w - z ≠ 0 := sub_ne_zero.mpr (fun heq => by rw [← heq] at hz; exact hw_notin hz)
    rw [complex_inv_im_neg hne, Complex.sub_im]
    have hns : 0 < Complex.normSq (w - z) := Complex.normSq_pos.mpr hne
    have hle0 := hroots z hz
    exact div_neg_of_neg_of_pos (by linarith) hns
  have hneg_sum : 0 < (Q.roots.map fun z => -(1 / (w - z)).im).sum := by
    have hnn : ∀ x ∈ Q.roots.map (fun z => -(1 / (w - z)).im), 0 ≤ x := by
      intro x hx
      rw [Multiset.mem_map] at hx
      rcases hx with ⟨z, hz, rfl⟩
      linarith [hterm_neg z hz]
    have hpos0 : 0 < -(1 / (w - z0)).im := by linarith [hterm_neg z0 hz0]
    have hle := Multiset.single_le_sum hnn (-(1 / (w - z0)).im) (Multiset.mem_map_of_mem _ hz0)
    linarith
  have hsum_neg : (Q.roots.map fun z => -(1 / (w - z)).im).sum =
      -(Q.roots.map fun z => (1 / (w - z)).im).sum := by
    induction Q.roots using Multiset.induction_on with
    | empty => simp
    | @cons z s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ih]
      ring
  linarith

lemma iterate_gauss_lucas_im_le_zero (Q : ℂ[X]) (d : ℕ)
    (hQ : Q ≠ 0) (hd : d ≤ Q.natDegree) (hroots : ∀ z ∈ Q.roots, z.im ≤ 0) :
    ∀ w ∈ (derivative^[d] Q).roots, w.im ≤ 0 := by
  induction d with
  | zero => simpa using hroots
  | succ d ih =>
    have hd' : d ≤ Q.natDegree := Nat.le_of_succ_le hd
    have hne : derivative^[d] Q ≠ 0 := iterate_derivative_ne_zero hQ hd'
    rw [Function.iterate_succ_apply']
    exact gauss_lucas_im_le_zero hne (ih hd')

lemma roots_drop_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ) {i : ι} (hi : i ∈ s)
    {m : ℕ} (hm1 : 1 ≤ m) (hms : m ≤ s.card) :
    let d := s.card - m
    let A := derivative^[d] (polyOf s y)
    let B := derivative^[d] (polyOf (s.erase i) y)
    ∀ r ∈ B.roots, (∃ u ∈ A.roots, r ≤ u) ∧ ((∀ v ∈ A.roots, v < 0) → r < 0) := by
  intro d A B r hr
  have hA_ne : A ≠ 0 := iterate_derivative_ne_zero (polyOf_ne_zero s y) (by rw [polyOf_natDegree]; omega)
  have hB_ne : B ≠ 0 := iterate_derivative_ne_zero (polyOf_ne_zero (s.erase i) y)
    (by rw [polyOf_natDegree, card_erase_of_mem hi]; omega)
  have hA_deg : A.natDegree = m := by
    rw [natDegree_iterate_derivative (polyOf_ne_zero s y) (by rw [polyOf_natDegree]; omega),
      polyOf_natDegree]; omega
  have hB_deg : B.natDegree = m - 1 := by
    rw [natDegree_iterate_derivative (polyOf_ne_zero (s.erase i) y)
      (by rw [polyOf_natDegree, card_erase_of_mem hi]; omega),
      polyOf_natDegree, card_erase_of_mem hi]; omega
  have hA_lc : 0 < A.leadingCoeff := by
    rw [leadingCoeff_iterate_derivative (polyOf_ne_zero s y) (by rw [polyOf_natDegree]; omega),
      polyOf_natDegree, (polyOf_monic s y).leadingCoeff, mul_one]
    exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hB_lc : 0 < B.leadingCoeff := by
    rw [leadingCoeff_iterate_derivative (polyOf_ne_zero (s.erase i) y)
      (by rw [polyOf_natDegree, card_erase_of_mem hi]; omega),
      polyOf_natDegree, card_erase_of_mem hi, (polyOf_monic _ _).leadingCoeff, mul_one]
    exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hA_splits : A.Splits := splits_iterate_derivative (polyOf_splits s y) d
  have hB_splits : B.Splits := splits_iterate_derivative (polyOf_splits (s.erase i) y) d
  let G := EuclideanDomain.gcd A B
  have hG_ne : G ≠ 0 := by
    intro hz
    have hGB := EuclideanDomain.gcd_dvd_right A B
    change G ∣ B at hGB
    rw [hz, zero_dvd_iff] at hGB
    exact hB_ne hGB
  have hG_lc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hG_ne
  let H := C (G.leadingCoeff⁻¹) * G
  have hH_lc : H.leadingCoeff = 1 := by
    rw [show H = C G.leadingCoeff⁻¹ * G from rfl, leadingCoeff_mul, leadingCoeff_C,
      inv_mul_cancel₀ hG_lc]
  have hH_ne : H ≠ 0 := leadingCoeff_ne_zero.mp (by rw [hH_lc]; norm_num)
  have hG_eq : G = H * C G.leadingCoeff := by
    dsimp [H]
    rw [mul_assoc, mul_comm G, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hG_lc, C_1, one_mul]
  have hHA : H ∣ A := by
    rcases EuclideanDomain.gcd_dvd_left A B with ⟨k, hk⟩
    change A = G * k at hk
    refine ⟨C G.leadingCoeff * k, ?_⟩
    conv_lhs => rw [hk, hG_eq]
    rw [mul_assoc]
  have hHB : H ∣ B := by
    rcases EuclideanDomain.gcd_dvd_right A B with ⟨k, hk⟩
    change B = G * k at hk
    refine ⟨C G.leadingCoeff * k, ?_⟩
    conv_lhs => rw [hk, hG_eq]
    rw [mul_assoc]
  rcases hHA with ⟨A₁, hA_eq⟩
  rcases hHB with ⟨B₁, hB_eq⟩
  have hA1_ne : A₁ ≠ 0 := fun hz => hA_ne (by rw [hA_eq, hz, mul_zero])
  have hB1_ne : B₁ ≠ 0 := fun hz => hB_ne (by rw [hB_eq, hz, mul_zero])
  have hA1_lc : 0 < A₁.leadingCoeff := by
    have := hA_lc
    rw [hA_eq, leadingCoeff_mul, hH_lc, one_mul] at this
    exact this
  have hB1_lc : 0 < B₁.leadingCoeff := by
    have := hB_lc
    rw [hB_eq, leadingCoeff_mul, hH_lc, one_mul] at this
    exact this
  have hA1_splits : A₁.Splits := hA_splits.of_dvd hA_ne ⟨H, by rw [hA_eq, mul_comm]⟩
  have hB1_splits : B₁.Splits := hB_splits.of_dvd hB_ne ⟨H, by rw [hB_eq, mul_comm]⟩
  have hA1_deg : A₁.natDegree = B₁.natDegree + 1 := by
    have h1 : A.natDegree = H.natDegree + A₁.natDegree := by rw [hA_eq, natDegree_mul hH_ne hA1_ne]
    have h2 : B.natDegree = H.natDegree + B₁.natDegree := by rw [hB_eq, natDegree_mul hH_ne hB1_ne]
    omega
  have hcop : ∀ t : ℝ, ¬ (A₁.eval t = 0 ∧ B₁.eval t = 0) := by
    intro t ⟨htA, htB⟩
    have hbez : G = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B :=
      EuclideanDomain.gcd_eq_gcd_ab A B
    have hmul : H * C G.leadingCoeff =
        H * (A₁ * EuclideanDomain.gcdA A B + B₁ * EuclideanDomain.gcdB A B) := by
      calc H * C G.leadingCoeff = G := hG_eq.symm
        _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := hbez
        _ = (H * A₁) * EuclideanDomain.gcdA A B + (H * B₁) * EuclideanDomain.gcdB A B := by
            rw [hA_eq, hB_eq]
        _ = H * (A₁ * EuclideanDomain.gcdA A B + B₁ * EuclideanDomain.gcdB A B) := by ring
    have hC := mul_left_cancel₀ hH_ne hmul
    have hev := congr_arg (Polynomial.eval t) hC
    rw [eval_C, eval_add, eval_mul, eval_mul, htA, htB, zero_mul, zero_mul, add_zero] at hev
    exact hG_lc hev
  by_cases hrH : H.eval r = 0
  · have hrA : r ∈ A.roots := by
      rw [mem_roots hA_ne, IsRoot, hA_eq, eval_mul, hrH, zero_mul]
    exact ⟨⟨r, hrA, le_rfl⟩, fun hlt => hlt r hrA⟩
  have hrB1 : r ∈ B₁.roots := by
    rw [mem_roots hB_ne, IsRoot, hB_eq, eval_mul] at hr
    have hB1r : B₁.eval r = 0 := (mul_eq_zero.mp hr).resolve_left hrH
    exact (mem_roots hB1_ne).mpr hB1r
  let φ := Complex.ofRealHom
  let P : ℂ[X] := A.map φ + C Complex.I * B.map φ
  let Q0 : ℂ[X] := (X + C ((y i : ℂ) + Complex.I)) * (polyOf (s.erase i) y).map φ
  have hQ0_ne : Q0 ≠ 0 := by
    refine mul_ne_zero (X_add_C_ne_zero _) ?_
    exact (Polynomial.map_ne_zero_iff φ.injective).mpr (polyOf_ne_zero _ _)
  have hQ0_deg : Q0.natDegree = s.card := by
    rw [show Q0 = (X + C ((y i : ℂ) + Complex.I)) * (polyOf (s.erase i) y).map φ from rfl,
      natDegree_mul (X_add_C_ne_zero _)
        ((Polynomial.map_ne_zero_iff φ.injective).mpr (polyOf_ne_zero _ _)),
      natDegree_X_add_C, natDegree_map_eq_of_injective φ.injective, polyOf_natDegree,
      card_erase_of_mem hi]
    omega
  have hQ0_roots : ∀ z ∈ Q0.roots, z.im ≤ 0 := by
    intro z hz
    rw [show Q0 = (X + C ((y i : ℂ) + Complex.I)) * (polyOf (s.erase i) y).map φ from rfl,
      roots_mul hQ0_ne, Multiset.mem_add] at hz
    rcases hz with hz1 | hz2
    · have : X + C ((y i : ℂ) + Complex.I) = X - C (-(y i : ℂ) - Complex.I) := by
        simp [sub_eq_add_neg]; ring
      rw [this, roots_X_sub_C, Multiset.mem_singleton] at hz1
      rw [hz1]
      simp
    · have hmap_roots : ((polyOf (s.erase i) y).map φ).roots =
          (polyOf (s.erase i) y).roots.map φ :=
        (polyOf_splits (s.erase i) y).roots_map φ
      rw [hmap_roots, Multiset.mem_map] at hz2
      rcases hz2 with ⟨u, _, rfl⟩
      simp [φ]
  have hP_eq : P = derivative^[d] Q0 := by
    have hpoly_s : polyOf s y = (X + C (y i)) * polyOf (s.erase i) y := by
      have hs : insert i (s.erase i) = s := insert_erase hi
      conv_lhs => rw [← hs]
      simp [polyOf, prod_insert (notMem_erase i s)]
    have hQ0_split : Q0 = (polyOf s y).map φ + C Complex.I * (polyOf (s.erase i) y).map φ := by
      rw [hpoly_s, Polynomial.map_mul, Polynomial.map_add, map_X, Polynomial.map_C]
      dsimp [Q0, φ]
      rw [map_add]
      ring
    rw [hQ0_split]
    have hder_map : ∀ (k : ℕ) (p : ℝ[X]), derivative^[k] (p.map φ) = (derivative^[k] p).map φ := by
      intro k p
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_map]
    have hder_add : ∀ (k : ℕ) (p q : ℂ[X]),
        derivative^[k] (p + C Complex.I * q) = derivative^[k] p + C Complex.I * derivative^[k] q := by
      intro k p q
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
          ih, derivative_add, derivative_C_mul]
    rw [hder_add, hder_map, hder_map]
  have hP_roots : ∀ z ∈ P.roots, z.im ≤ 0 := by
    rw [hP_eq]
    exact iterate_gauss_lucas_im_le_zero Q0 d hQ0_ne (by rw [hQ0_deg]; omega) hQ0_roots
  let P₁ : ℂ[X] := A₁.map φ + C Complex.I * B₁.map φ
  have hP_factor : P = H.map φ * P₁ := by
    simp only [P, P₁, hA_eq, hB_eq, Polynomial.map_mul]
    ring
  have hP₁_deg : P₁.natDegree = A₁.natDegree := by
    have hBdeg_lt : (C Complex.I * B₁.map φ).natDegree < (A₁.map φ).natDegree := by
      have h1 : (C Complex.I * B₁.map φ).natDegree ≤ B₁.natDegree := by
        calc (C Complex.I * B₁.map φ).natDegree ≤ (B₁.map φ).natDegree := natDegree_C_mul_le _ _
          _ ≤ B₁.natDegree := natDegree_map_le
      rw [natDegree_map_eq_of_injective φ.injective]
      omega
    rw [show P₁ = A₁.map φ + C Complex.I * B₁.map φ from rfl, natDegree_add_eq_left_of_natDegree_lt hBdeg_lt,
      natDegree_map_eq_of_injective φ.injective]
  have hP₁_ne : P₁ ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hP₁_deg
    omega
  have hP_ne : P ≠ 0 := by
    rw [hP_factor]
    exact mul_ne_zero ((Polynomial.map_ne_zero_iff φ.injective).mpr hH_ne) hP₁_ne
  have hmap_real_eval : ∀ (p : ℝ[X]) (x : ℝ), (p.map φ).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
    intro p x
    change (p.map φ).eval (φ x) = φ (p.eval x)
    rw [eval_map]
    exact (p.hom_eval₂ (RingHom.id ℝ) φ x).symm
  have hP₁_roots_neg : ∀ w ∈ P₁.roots, w.im < 0 := by
    intro w hw
    have hwP : w ∈ P.roots := by
      rw [hP_factor] at hP_ne ⊢
      rw [roots_mul hP_ne, Multiset.mem_add]
      exact Or.inr hw
    refine lt_of_le_of_ne (hP_roots w hwP) ?_
    intro him0
    have hw_real : w = (w.re : ℂ) := Complex.ext rfl (by simp [him0])
    have hev : P₁.eval (w.re : ℂ) = 0 := by
      rw [← hw_real]
      exact isRoot_of_mem_roots hw
    have hev' : ((A₁.eval w.re : ℝ) : ℂ) + Complex.I * ((B₁.eval w.re : ℝ) : ℂ) = 0 := by
      simpa [P₁, eval_add, eval_mul, eval_C, hmap_real_eval] using hev
    have hre := congr_arg Complex.re hev'
    have him := congr_arg Complex.im hev'
    simp at hre him
    exact hcop w.re ⟨hre, him⟩
  have hwronsk : ∀ t : ℝ, 0 < A₁.derivative.eval t * B₁.eval t - A₁.eval t * B₁.derivative.eval t := by
    intro t
    have hP1_ev : P₁.eval (t : ℂ) ≠ 0 := by
      intro hev
      have hmem : (t : ℂ) ∈ P₁.roots := (mem_roots hP₁_ne).mpr hev
      have := hP₁_roots_neg (t : ℂ) hmem
      simp at this
    have hsplits : P₁.Splits := IsAlgClosed.splits P₁
    have hdiv := hsplits.eval_derivative_div_eval_of_ne_zero hP1_ev
    have hcard_pos : 0 < P₁.roots.card := by
      rw [splits_iff_card_roots.mp hsplits, hP₁_deg]
      omega
    rw [Multiset.card_pos] at hcard_pos
    rcases Multiset.exists_mem_of_ne_zero hcard_pos with ⟨w0, hw0⟩
    have hrhs_neg : (P₁.roots.map fun w => (1 / ((t : ℂ) - w)).im).sum < 0 := by
      have hterm : ∀ w ∈ P₁.roots, (1 / ((t : ℂ) - w)).im < 0 := by
        intro w hw
        have hne : (t : ℂ) - w ≠ 0 := sub_ne_zero.mpr (fun heq => by
          have := hP₁_roots_neg w hw
          rw [← heq] at this
          simp at this)
        rw [complex_inv_im_neg hne, Complex.sub_im]
        have hns : 0 < Complex.normSq ((t : ℂ) - w) := Complex.normSq_pos.mpr hne
        have hlt0 := hP₁_roots_neg w hw
        exact div_neg_of_neg_of_pos (by simp; linarith) hns
      have hneg_sum : 0 < (P₁.roots.map fun w => -(1 / ((t : ℂ) - w)).im).sum := by
        have hnn : ∀ x ∈ P₁.roots.map (fun w => -(1 / ((t : ℂ) - w)).im), 0 ≤ x := by
          intro x hx
          rw [Multiset.mem_map] at hx
          rcases hx with ⟨w, hw, rfl⟩
          linarith [hterm w hw]
        have hpos0 : 0 < -(1 / ((t : ℂ) - w0)).im := by linarith [hterm w0 hw0]
        have hle := Multiset.single_le_sum hnn (-(1 / ((t : ℂ) - w0)).im) (Multiset.mem_map_of_mem _ hw0)
        linarith
      have hsum_neg : (P₁.roots.map fun w => -(1 / ((t : ℂ) - w)).im).sum =
          -(P₁.roots.map fun w => (1 / ((t : ℂ) - w)).im).sum := by
        induction P₁.roots using Multiset.induction_on with
        | empty => simp
        | @cons w s ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ih]
          ring
      linarith
    have him_eq : (P₁.derivative.eval (t : ℂ) / P₁.eval (t : ℂ)).im =
        (P₁.roots.map fun w => (1 / ((t : ℂ) - w)).im).sum := by
      have h := congr_arg Complex.im hdiv
      rw [multiset_sum_im, Multiset.map_map] at h
      exact h
    have hlhs_im : (P₁.derivative.eval (t : ℂ) / P₁.eval (t : ℂ)).im =
        (A₁.eval t * B₁.derivative.eval t - A₁.derivative.eval t * B₁.eval t) /
          (A₁.eval t ^ 2 + B₁.eval t ^ 2) := by
      have hder : P₁.derivative = A₁.derivative.map φ + C Complex.I * B₁.derivative.map φ := by
        dsimp [P₁]
        rw [derivative_add, derivative_C_mul, derivative_map, derivative_map]
      have hp_ev : P₁.eval (t : ℂ) = ((A₁.eval t : ℝ) : ℂ) + Complex.I * ((B₁.eval t : ℝ) : ℂ) := by
        simp [P₁, eval_add, eval_mul, eval_C, hmap_real_eval]
      have hd_ev : P₁.derivative.eval (t : ℂ) =
          ((A₁.derivative.eval t : ℝ) : ℂ) + Complex.I * ((B₁.derivative.eval t : ℝ) : ℂ) := by
        simp [hder, eval_add, eval_mul, eval_C, hmap_real_eval]
      rw [hd_ev, hp_ev, Complex.div_im]
      simp [Complex.normSq_apply]
      ring
    have hden : 0 < A₁.eval t ^ 2 + B₁.eval t ^ 2 := by
      rcases not_and_or.mp (hcop t) with hA0 | hB0 <;> positivity
    have hlt_div : (A₁.eval t * B₁.derivative.eval t - A₁.derivative.eval t * B₁.eval t) /
        (A₁.eval t ^ 2 + B₁.eval t ^ 2) < 0 := by linarith
    have hnum_neg : A₁.eval t * B₁.derivative.eval t - A₁.derivative.eval t * B₁.eval t < 0 := by
      by_contra hnn
      push Not at hnn
      have : 0 ≤ (A₁.eval t * B₁.derivative.eval t - A₁.derivative.eval t * B₁.eval t) /
          (A₁.eval t ^ 2 + B₁.eval t ^ 2) := div_nonneg hnn hden.le
      linarith
    linarith
  have hB1_ne_empty : B₁.roots.toFinset.Nonempty :=
    Multiset.toFinset_nonempty.mpr (fun h => by simp [h] at hrB1)
  let r_max := B₁.roots.toFinset.max' hB1_ne_empty
  have hr_max_mem : r_max ∈ B₁.roots := Multiset.mem_toFinset.mp (Finset.max'_mem _ hB1_ne_empty)
  have hr_le_max : r ≤ r_max := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hrB1)
  have hB1_le_max : ∀ v ∈ B₁.roots, v ≤ r_max :=
    fun v hv => Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hv)
  rcases dvd_iff_isRoot.mpr (isRoot_of_mem_roots hr_max_mem) with ⟨q, hB1q⟩
  have hq_ne : q ≠ 0 := fun hz => hB1_ne (by rw [hB1q, hz, mul_zero])
  have hq_splits : q.Splits := hB1_splits.of_dvd hB1_ne ⟨X - C r_max, by rw [hB1q, mul_comm]⟩
  have hq_lc : 0 < q.leadingCoeff := by
    have := hB1_lc
    rw [hB1q, leadingCoeff_mul, (monic_X_sub_C r_max).leadingCoeff, one_mul] at this
    exact this
  have hB1_roots_eq : B₁.roots = r_max ::ₘ q.roots := by
    rw [hB1q, roots_mul (by rw [← hB1q]; exact hB1_ne), roots_X_sub_C, Multiset.singleton_add]
  have hq_roots_le : ∀ v ∈ q.roots, v ≤ r_max := by
    intro v hv
    exact hB1_le_max v (by rw [hB1_roots_eq]; exact Multiset.mem_cons_of_mem hv)
  have hB1_deriv_nonneg : 0 ≤ B₁.derivative.eval r_max := by
    have hdev : B₁.derivative.eval r_max = q.eval r_max := by
      rw [hB1q, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
    rw [hdev, hq_splits.eval_eq_prod_roots]
    refine mul_nonneg hq_lc.le (Multiset.prod_nonneg fun x hx => ?_)
    rw [Multiset.mem_map] at hx
    rcases hx with ⟨v, hv, rfl⟩
    linarith [hq_roots_le v hv]
  have hB1_ev0 : B₁.eval r_max = 0 := isRoot_of_mem_roots hr_max_mem
  have hw := hwronsk r_max
  rw [hB1_ev0, mul_zero, zero_sub] at hw
  have hA1_neg : A₁.eval r_max < 0 := by nlinarith
  have hex_u : ∃ u ∈ A₁.roots, r_max < u := by
    by_contra hall
    push Not at hall
    have hnn : 0 ≤ A₁.eval r_max := by
      rw [hA1_splits.eval_eq_prod_roots]
      refine mul_nonneg hA1_lc.le (Multiset.prod_nonneg fun x hx => ?_)
      rw [Multiset.mem_map] at hx
      rcases hx with ⟨u, hu, rfl⟩
      linarith [hall u hu]
    linarith
  rcases hex_u with ⟨u, huA1, hu_gt⟩
  have huA : u ∈ A.roots := by
    rw [mem_roots hA_ne, IsRoot, hA_eq, eval_mul, isRoot_of_mem_roots huA1, mul_zero]
  exact ⟨⟨u, huA, hr_le_max.trans hu_gt.le⟩, fun hlt => (lt_of_le_of_lt hr_le_max hu_gt).trans (hlt u huA)⟩

lemma lemma2_dropping_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ) {i : ι}
    (hi : i ∈ s) {m : ℕ} (hm1 : 1 ≤ m) (hms : m ≤ s.card)
    (hge : ∀ j ≤ m, 0 ≤ eFinset s y j) :
    ∀ r ≤ m - 1, 0 ≤ eFinset (s.erase i) y r := by
  intro r hr
  let d := s.card - m
  let A := derivative^[d] (polyOf s y)
  let B := derivative^[d] (polyOf (s.erase i) y)
  have hA_ne : A ≠ 0 := iterate_derivative_ne_zero (polyOf_ne_zero s y) (by rw [polyOf_natDegree]; omega)
  have hA_lc : 0 < A.leadingCoeff := by
    rw [leadingCoeff_iterate_derivative (polyOf_ne_zero s y) (by rw [polyOf_natDegree]; omega),
      polyOf_natDegree, (polyOf_monic s y).leadingCoeff, mul_one]
    exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hA_nn : ∀ t, 0 ≤ A.coeff t := by
    intro t
    by_cases ht : t ≤ m
    · have hc := coeff_iterate_derivative_polyOf s y (m := m) hms (j := m - t) (by omega)
      rw [show m - (m - t) = t by omega] at hc
      rw [hc]
      exact mul_nonneg (Nat.cast_nonneg _) (hge _ (by omega))
    · have hA_deg : A.natDegree = m := by
        rw [natDegree_iterate_derivative (polyOf_ne_zero s y) (by rw [polyOf_natDegree]; omega),
          polyOf_natDegree]; omega
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  have hA_roots : ∀ u ∈ A.roots, u ≤ 0 := fun _ hu => roots_nonpos_of_coeffs_nonneg hA_lc hA_nn hu
  have hB_roots : ∀ v ∈ B.roots, v ≤ 0 := by
    intro v hv
    rcases (roots_drop_bound s y hi hm1 hms v hv).1 with ⟨u, huA, hvu⟩
    exact hvu.trans (hA_roots u huA)
  have hB_splits : B.Splits := splits_iterate_derivative (polyOf_splits (s.erase i) y) d
  have hB_lc : 0 < B.leadingCoeff := by
    rw [leadingCoeff_iterate_derivative (polyOf_ne_zero (s.erase i) y)
      (by rw [polyOf_natDegree, card_erase_of_mem hi]; omega),
      polyOf_natDegree, card_erase_of_mem hi, (polyOf_monic _ _).leadingCoeff, mul_one]
    exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hB_nn := coeffs_nonneg_of_splits_roots_nonpos hB_splits hB_lc.le hB_roots (m - 1 - r)
  have hc := coeff_iterate_derivative_polyOf (s.erase i) y (m := m - 1)
    (by rw [card_erase_of_mem hi]; omega) hr
  have hd_eq : (s.erase i).card - (m - 1) = d := by rw [card_erase_of_mem hi]; omega
  rw [hd_eq] at hc
  change B.coeff (m - 1 - r) = _ at hc
  rw [hc] at hB_nn
  have hfac : (0 : ℝ) < (((s.erase i).card - r).descFactorial d : ℝ) := by
    rw [card_erase_of_mem hi]
    exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  exact nonneg_of_mul_nonneg_right hB_nn hfac

lemma lemma2_dropping_pos {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ) {i : ι}
    (hi : i ∈ s) {m : ℕ} (hm1 : 1 ≤ m) (hms : m ≤ s.card)
    (hpos : ∀ j ≤ m, 0 < eFinset s y j) :
    ∀ r ≤ m - 1, 0 < eFinset (s.erase i) y r := by
  intro r hr
  let d := s.card - m
  let A := derivative^[d] (polyOf s y)
  let B := derivative^[d] (polyOf (s.erase i) y)
  have hA_lc : 0 < A.leadingCoeff := by
    rw [leadingCoeff_iterate_derivative (polyOf_ne_zero s y) (by rw [polyOf_natDegree]; omega),
      polyOf_natDegree, (polyOf_monic s y).leadingCoeff, mul_one]
    exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hA_deg : A.natDegree = m := by
    rw [natDegree_iterate_derivative (polyOf_ne_zero s y) (by rw [polyOf_natDegree]; omega),
      polyOf_natDegree]; omega
  have hA_nn : ∀ t, 0 ≤ A.coeff t := by
    intro t
    by_cases ht : t ≤ m
    · have hc := coeff_iterate_derivative_polyOf s y (m := m) hms (j := m - t) (by omega)
      rw [show m - (m - t) = t by omega] at hc
      rw [hc]
      exact mul_nonneg (Nat.cast_nonneg _) (hpos _ (by omega)).le
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  have hA_c0 : A.coeff 0 ≠ 0 := by
    have hc := coeff_iterate_derivative_polyOf s y (m := m) hms (j := m) le_rfl
    rw [Nat.sub_self] at hc
    change A.coeff 0 = _ at hc
    rw [hc]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega))))
      (hpos m le_rfl).ne'
  have hA_roots : ∀ u ∈ A.roots, u < 0 := by
    intro u hu
    refine lt_of_le_of_ne (roots_nonpos_of_coeffs_nonneg hA_lc hA_nn hu) ?_
    intro hz
    subst hz
    have := isRoot_of_mem_roots hu
    rw [IsRoot, ← coeff_zero_eq_eval_zero] at this
    exact hA_c0 this
  have hB_roots : ∀ v ∈ B.roots, v < 0 := by
    intro v hv
    exact (roots_drop_bound s y hi hm1 hms v hv).2 hA_roots
  have hB_splits : B.Splits := splits_iterate_derivative (polyOf_splits (s.erase i) y) d
  have hB_deg : B.natDegree = m - 1 := by
    rw [natDegree_iterate_derivative (polyOf_ne_zero (s.erase i) y)
      (by rw [polyOf_natDegree, card_erase_of_mem hi]; omega),
      polyOf_natDegree, card_erase_of_mem hi]; omega
  have hB_lc : 0 < B.leadingCoeff := by
    rw [leadingCoeff_iterate_derivative (polyOf_ne_zero (s.erase i) y)
      (by rw [polyOf_natDegree, card_erase_of_mem hi]; omega),
      polyOf_natDegree, card_erase_of_mem hi, (polyOf_monic _ _).leadingCoeff, mul_one]
    exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hB_pos := coeffs_pos_of_splits_roots_neg hB_splits hB_lc hB_roots (m - 1 - r) (by omega)
  have hc := coeff_iterate_derivative_polyOf (s.erase i) y (m := m - 1)
    (by rw [card_erase_of_mem hi]; omega) hr
  have hd_eq : (s.erase i).card - (m - 1) = d := by rw [card_erase_of_mem hi]; omega
  rw [hd_eq] at hc
  change B.coeff (m - 1 - r) = _ at hc
  rw [hc] at hB_pos
  have hfac : (0 : ℝ) < (((s.erase i).card - r).descFactorial d : ℝ) := by
    rw [card_erase_of_mem hi]
    exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  exact pos_of_mul_pos_right hB_pos hfac.le

lemma lemma2_dropping_neg {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ) {i : ι}
    (hi : i ∈ s) {m : ℕ} (hyi : y i < 0)
    (hpos : ∀ j ≤ m - 1, 0 < eFinset s y j) (hm : 0 ≤ eFinset s y m) :
    ∀ r ≤ m, 0 < eFinset (s.erase i) y r := by
  intro r hr
  induction r with
  | zero => simp
  | succ r ih =>
    have hr1 : r ≤ m - 1 := by omega
    have ih' := ih (by omega)
    have heq := eFinset_erase_add hi y r
    have hge : 0 ≤ eFinset s y (r + 1) := by
      by_cases hrm : r + 1 ≤ m - 1
      · exact (hpos _ hrm).le
      · have hrm_eq : r + 1 = m := by omega
        rwa [hrm_eq]
    nlinarith [mul_pos (neg_pos.mpr hyi) ih']


-- Part 2: Nonnegative case, cubic perturbations, compactness, and main induction

lemma eFinset_erase2 {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (k : ℕ) :
    let s' := (s.erase i).erase j
    eFinset s y (k + 2) = eFinset s' y (k + 2) +
      (y i + y j) * eFinset s' y (k + 1) + (y i * y j) * eFinset s' y k := by
  intro s'
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  rw [eFinset_erase_add hi y (k + 1), eFinset_erase_add hj' y (k + 1), eFinset_erase_add hj' y k]
  change eFinset s' y (k + 2) + y j * eFinset s' y (k + 1) +
      y i * (eFinset s' y (k + 1) + y j * eFinset s' y k) = _
  ring

lemma eFinset_congr_fun {ι : Type*} (s : Finset ι) {y z : ι → ℝ} (h : ∀ x ∈ s, y x = z x)
    (k : ℕ) : eFinset s y k = eFinset s z k := by
  simp only [eFinset]
  refine sum_congr rfl fun t ht => prod_congr rfl fun x hx => h x ((mem_powersetCard.mp ht).1 hx)

lemma eFinset_nonneg {ι : Type*} (s : Finset ι) {y : ι → ℝ} (hy : ∀ x ∈ s, 0 ≤ y x) (k : ℕ) :
    0 ≤ eFinset s y k :=
  sum_nonneg fun _ ht => prod_nonneg fun x hx => hy x ((mem_powersetCard.mp ht).1 hx)

lemma eFinset_pos_of_nonneg {ι : Type*} (s : Finset ι) {y : ι → ℝ} (hy : ∀ x ∈ s, 0 ≤ y x)
    {t : Finset ι} (hts : t ⊆ s) {k : ℕ} (htk : t.card = k) (htpos : ∀ x ∈ t, 0 < y x) :
    0 < eFinset s y k := by
  have htmem : t ∈ s.powersetCard k := mem_powersetCard.mpr ⟨hts, htk⟩
  have hprod : 0 < ∏ x ∈ t, y x := prod_pos fun x hx => htpos x hx
  have hle : ∏ x ∈ t, y x ≤ eFinset s y k :=
    single_le_sum (fun u hu => prod_nonneg fun x hx => hy x ((mem_powersetCard.mp hu).1 hx)) htmem
  linarith

lemma eFinset_zero_one {ι : Type*} [DecidableEq ι] (s : Finset ι) {y : ι → ℝ}
    (hy : ∀ x ∈ s, y x = 0 ∨ y x = 1) (k : ℕ) :
    eFinset s y k = (((s.filter (fun x => y x = 1)).card).choose k : ℝ) := by
  let T := s.filter (fun x => y x = 1)
  have hTs : T ⊆ s := filter_subset _ _
  have hsub : T.powersetCard k ⊆ s.powersetCard k := powersetCard_mono hTs
  rw [eFinset, ← sum_sdiff hsub]
  have hother : ∑ t ∈ s.powersetCard k \ T.powersetCard k, ∏ i ∈ t, y i = 0 := by
    refine sum_eq_zero fun t ht => ?_
    rw [mem_sdiff, mem_powersetCard, mem_powersetCard] at ht
    have hnot : ¬ t ⊆ T := fun hsub_t => ht.2 ⟨hsub_t, ht.1.2⟩
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨x, hxt, hxT⟩
    have hxs : x ∈ s := ht.1.1 hxt
    have hy0 : y x = 0 := by
      rcases hy x hxs with h0 | h1
      · exact h0
      · exact absurd (mem_filter.mpr ⟨hxs, h1⟩) hxT
    exact prod_eq_zero hxt hy0
  have hT : ∑ t ∈ T.powersetCard k, ∏ i ∈ t, y i = (T.card.choose k : ℝ) := by
    have h1 : ∑ t ∈ T.powersetCard k, ∏ i ∈ t, y i = ∑ _t ∈ T.powersetCard k, (1 : ℝ) := by
      refine sum_congr rfl fun t ht => prod_eq_one fun x hx => ?_
      exact (mem_filter.mp ((mem_powersetCard.mp ht).1 hx)).2
    rw [h1, sum_const, nsmul_eq_mul, mul_one, card_powersetCard]
  rw [hother, hT, zero_add]

lemma nonneg_two_frac {ι : Type*} [DecidableEq ι] (s : Finset ι) {y : ι → ℝ}
    (hy : ∀ x ∈ s, 0 ≤ y x ∧ y x ≤ 1) {m : ℕ} (he1 : eFinset s y 1 = (m : ℝ) - 1)
    {i : ι} (hi : i ∈ s) (hyi0 : 0 < y i) (hyi1 : y i < 1) :
    ∃ j ∈ s.erase i, 0 < y j ∧ y j < 1 := by
  by_contra hnone
  push Not at hnone
  have h01 : ∀ x ∈ s.erase i, y x = 0 ∨ y x = 1 := by
    intro x hx
    have hxs : x ∈ s := erase_subset _ _ hx
    rcases (hy x hxs).1.eq_or_lt with h0 | hpos
    · exact Or.inl h0.symm
    · exact Or.inr (le_antisymm (hy x hxs).2 (hnone x hx hpos))
  have hsum_int : eFinset (s.erase i) y 1 =
      (((s.erase i).filter (fun x => y x = 1)).card : ℝ) := by
    simpa using eFinset_zero_one (s.erase i) h01 1
  have heq : eFinset s y 1 = eFinset (s.erase i) y 1 + y i := by
    rw [eFinset_one, eFinset_one, ← add_sum_erase s y hi]
    ring
  set c : ℕ := ((s.erase i).filter (fun x => y x = 1)).card
  rw [he1, hsum_int] at heq
  have hdiff : y i = (m : ℝ) - 1 - (c : ℝ) := by linarith
  have hlt1_nat : c + 1 < m := by
    have : (c : ℝ) + 1 < (m : ℝ) := by linarith
    exact_mod_cast this
  have hlt2_nat : m < c + 2 := by
    have : (m : ℝ) < (c : ℝ) + 2 := by linarith
    exact_mod_cast this
  omega

lemma nonneg_push_pair {ι : Type*} [DecidableEq ι] (s : Finset ι) {y : ι → ℝ}
    (hy : ∀ x ∈ s, 0 ≤ y x ∧ y x ≤ 1) {m k : ℕ} (hk2 : 2 ≤ k)
    (he1 : eFinset s y 1 = (m : ℝ) - 1)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hyi0 : 0 < y i) (hyi1 : y i < 1) (hyj0 : 0 < y j) (hyj1 : y j < 1) (hle : y j ≤ y i) :
    ∃ z : ι → ℝ, (∀ x ∈ s, 0 ≤ z x ∧ z x ≤ 1) ∧ eFinset s z 1 = (m : ℝ) - 1 ∧
      (s.filter (fun x => 0 < z x ∧ z x < 1)).card < (s.filter (fun x => 0 < y x ∧ y x < 1)).card ∧
      eFinset s z k ≤ eFinset s y k ∧
      (0 < eFinset ((s.erase i).erase j) y (k - 2) → eFinset s z k < eFinset s y k) := by
  let ε := min (1 - y i) (y j)
  have hε_pos : 0 < ε := lt_min (by linarith) hyj0
  let z := Function.update (Function.update y i (y i + ε)) j (y j - ε)
  have hzi : z i = y i + ε := by dsimp [z]; rw [Function.update_of_ne hij, Function.update_self]
  have hzj : z j = y j - ε := by dsimp [z]; rw [Function.update_self]
  have hz_other : ∀ x, x ≠ i → x ≠ j → z x = y x := by
    intro x hxi hxj; dsimp [z]; rw [Function.update_of_ne hxj, Function.update_of_ne hxi]
  have hz_bounds : ∀ x ∈ s, 0 ≤ z x ∧ z x ≤ 1 := by
    intro x hx
    by_cases hxj : x = j
    · rw [hxj, hzj]
      exact ⟨by linarith [min_le_right (1 - y i) (y j)], by linarith⟩
    · by_cases hxi : x = i
      · rw [hxi, hzi]
        exact ⟨by linarith, by linarith [min_le_left (1 - y i) (y j)]⟩
      · rw [hz_other x hxi hxj]; exact hy x hx
  have hz_sum : eFinset s z 1 = (m : ℝ) - 1 := by
    rw [eFinset_one, ← he1, eFinset_one]
    have hjs' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
    have hs1 : ∑ x ∈ s, z x = z i + z j + ∑ x ∈ (s.erase i).erase j, z x := by
      rw [← add_sum_erase s z hi, ← add_sum_erase (s.erase i) z hjs']; ring
    have hs2 : ∑ x ∈ s, y x = y i + y j + ∑ x ∈ (s.erase i).erase j, y x := by
      rw [← add_sum_erase s y hi, ← add_sum_erase (s.erase i) y hjs']; ring
    have hcongr : ∑ x ∈ (s.erase i).erase j, z x = ∑ x ∈ (s.erase i).erase j, y x := by
      refine sum_congr rfl fun x hx => ?_
      rw [mem_erase, mem_erase] at hx
      exact hz_other x hx.2.1 hx.1
    rw [hs1, hs2, hzi, hzj, hcongr]; ring
  have hcard_lt : (s.filter (fun x => 0 < z x ∧ z x < 1)).card <
      (s.filter (fun x => 0 < y x ∧ y x < 1)).card := by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro x hx
      rw [mem_filter] at hx ⊢
      by_cases hxj : x = j
      · subst hxj; exact ⟨hj, hyj0, hyj1⟩
      · by_cases hxi : x = i
        · subst hxi; exact ⟨hi, hyi0, hyi1⟩
        · rw [hz_other x hxi hxj] at hx; exact hx
    · intro heq
      rcases min_cases (1 - y i) (y j) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · have hzi1 : z i = 1 := by simp only [hzi, ε, hmin]; ring
        have hmem : i ∈ s.filter (fun x => 0 < y x ∧ y x < 1) :=
          mem_filter.mpr ⟨hi, hyi0, hyi1⟩
        rw [← heq, mem_filter] at hmem
        linarith [hmem.2.2]
      · have hzj0 : z j = 0 := by simp only [hzj, ε, hmin]; ring
        have hmem : j ∈ s.filter (fun x => 0 < y x ∧ y x < 1) :=
          mem_filter.mpr ⟨hj, hyj0, hyj1⟩
        rw [← heq, mem_filter] at hmem
        linarith [hmem.2.1]
  let k2 := k - 2
  have hk_eq : k = k2 + 2 := by omega
  have heq_diff : eFinset s z k - eFinset s y k =
      ((y i + ε) * (y j - ε) - y i * y j) * eFinset ((s.erase i).erase j) y k2 := by
    rw [hk_eq, eFinset_erase2 s z hi hj hij k2, eFinset_erase2 s y hi hj hij k2]
    have hcongr1 : eFinset ((s.erase i).erase j) z (k2 + 2) =
        eFinset ((s.erase i).erase j) y (k2 + 2) :=
      eFinset_congr_fun _ (fun x hx => by
        rw [mem_erase, mem_erase] at hx; exact hz_other x hx.2.1 hx.1) _
    have hcongr2 : eFinset ((s.erase i).erase j) z (k2 + 1) =
        eFinset ((s.erase i).erase j) y (k2 + 1) :=
      eFinset_congr_fun _ (fun x hx => by
        rw [mem_erase, mem_erase] at hx; exact hz_other x hx.2.1 hx.1) _
    have hcongr3 : eFinset ((s.erase i).erase j) z k2 =
        eFinset ((s.erase i).erase j) y k2 :=
      eFinset_congr_fun _ (fun x hx => by
        rw [mem_erase, mem_erase] at hx; exact hz_other x hx.2.1 hx.1) _
    rw [hcongr1, hcongr2, hcongr3, hzi, hzj]
    ring
  have hprod_lt : (y i + ε) * (y j - ε) - y i * y j < 0 := by
    have : (y i + ε) * (y j - ε) - y i * y j = -(ε * (y i - y j + ε)) := by ring
    rw [this]
    nlinarith
  have hnn : 0 ≤ eFinset ((s.erase i).erase j) y k2 :=
    eFinset_nonneg _ (fun x hx => (hy x (erase_subset _ _ (erase_subset _ _ hx))).1) k2
  refine ⟨z, hz_bounds, hz_sum, hcard_lt, by nlinarith, fun hpos => by nlinarith⟩

lemma nonneg_case {ι : Type*} [DecidableEq ι] (s : Finset ι) {m k : ℕ} (hm : 2 ≤ m)
    (hk2 : 2 ≤ k) (_hkm : k < m) :
    ∀ N : ℕ, ∀ y : ι → ℝ,
      (s.filter (fun x => 0 < y x ∧ y x < 1)).card = N →
      (∀ x ∈ s, 0 ≤ y x ∧ y x ≤ 1) →
      eFinset s y 1 = (m : ℝ) - 1 →
      ((m - 1).choose k : ℝ) ≤ eFinset s y k := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro y hN hy he1
    by_cases hN0 : N = 0
    · subst hN0
      rw [card_eq_zero, filter_eq_empty_iff] at hN
      have h01 : ∀ x ∈ s, y x = 0 ∨ y x = 1 := by
        intro x hx
        have hnot := hN hx
        push Not at hnot
        rcases (hy x hx).1.eq_or_lt with h0 | hpos
        · exact Or.inl h0.symm
        · exact Or.inr (le_antisymm (hy x hx).2 (hnot hpos))
      rw [eFinset_zero_one s h01 k]
      have h1 := eFinset_zero_one s h01 1
      rw [he1, Nat.choose_one_right] at h1
      set c := (s.filter (fun x => y x = 1)).card
      have hc : c = m - 1 := by
        have h1' : ((c : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          exact h1.symm
        exact Nat.cast_injective h1'
      rw [hc]
    · have hne : (s.filter (fun x => 0 < y x ∧ y x < 1)).Nonempty :=
        card_pos.mp (by omega)
      rcases hne with ⟨i0, hi0⟩
      rw [mem_filter] at hi0
      rcases nonneg_two_frac s hy he1 hi0.1 hi0.2.1 hi0.2.2 with ⟨j0, hj0, hyj0, hyj1⟩
      have hj0s : j0 ∈ s := erase_subset _ _ hj0
      have hij0 : i0 ≠ j0 := (mem_erase.mp hj0).1.symm
      rcases le_total (y j0) (y i0) with hle | hle
      · obtain ⟨z, hz_bounds, hz_sum, hcard_lt, hek_le, _⟩ :=
          nonneg_push_pair s hy hk2 he1 hi0.1 hj0s hij0 hi0.2.1 hi0.2.2 hyj0 hyj1 hle
        rw [hN] at hcard_lt
        exact (ih _ hcard_lt z rfl hz_bounds hz_sum).trans hek_le
      · obtain ⟨z, hz_bounds, hz_sum, hcard_lt, hek_le, _⟩ :=
          nonneg_push_pair s hy hk2 he1 hj0s hi0.1 hij0.symm hyj0 hyj1 hi0.2.1 hi0.2.2 hle
        rw [hN] at hcard_lt
        exact (ih _ hcard_lt z rfl hz_bounds hz_sum).trans hek_le

lemma interior_nonneg_contradiction {ι : Type*} [DecidableEq ι] (s : Finset ι) {m k : ℕ}
    (hm : 3 ≤ m) (hk2 : 2 ≤ k) (hkm : k < m) {y : ι → ℝ}
    (hy : ∀ x ∈ s, 0 ≤ y x ∧ y x < 1) (he1 : eFinset s y 1 = (m : ℝ) - 1) :
    ∃ z : ι → ℝ, (∀ x ∈ s, 0 ≤ z x ∧ z x ≤ 1) ∧ eFinset s z 1 = (m : ℝ) - 1 ∧
      (∀ r, 0 ≤ eFinset s z r) ∧ eFinset s z k < eFinset s y k := by
  let P := s.filter (fun x => 0 < y x)
  have hP_sub : P ⊆ s := filter_subset _ _
  have hP_ne : P.Nonempty := by
    by_contra hPe
    rw [not_nonempty_iff_eq_empty] at hPe
    have h0 : ∀ x ∈ s, y x = 0 := by
      intro x hx
      by_contra hne
      have : x ∈ P := mem_filter.mpr ⟨hx, lt_of_le_of_ne (hy x hx).1 (Ne.symm hne)⟩
      rw [hPe] at this
      exact notMem_empty x this
    have hsum0 : eFinset s y 1 = 0 := by
      rw [eFinset_one]
      exact sum_eq_zero h0
    have hm1 : (2 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    linarith
  have hsum_lt : (m : ℝ) - 1 < (P.card : ℝ) := by
    have hsum_eq : eFinset s y 1 = ∑ x ∈ P, y x := by
      rw [eFinset_one, ← sum_sdiff hP_sub]
      have hother : ∑ x ∈ s \ P, y x = 0 := by
        refine sum_eq_zero fun x hx => ?_
        rw [mem_sdiff, mem_filter] at hx
        exact le_antisymm (not_lt.mp fun hlt => hx.2 ⟨hx.1, hlt⟩) (hy x hx.1).1
      rw [hother, zero_add]
    rw [← he1, hsum_eq]
    calc ∑ x ∈ P, y x < ∑ _x ∈ P, (1 : ℝ) :=
          sum_lt_sum (fun x hx => (hy x (hP_sub hx)).2.le)
            (let ⟨x0, hx0⟩ := hP_ne; ⟨x0, hx0, (hy x0 (hP_sub hx0)).2⟩)
      _ = (P.card : ℝ) := by simp
  have hm_le_P : m ≤ P.card := by
    have : (m : ℝ) < (P.card : ℝ) + 1 := by linarith
    have hnat : m < P.card + 1 := by exact_mod_cast this
    omega
  rcases hP_ne with ⟨i0, hi0⟩
  have hP_erase : 2 ≤ (P.erase i0).card := by rw [card_erase_of_mem hi0]; omega
  obtain ⟨j0, hj0⟩ := card_pos.mp (by omega : 0 < (P.erase i0).card)
  have hj0P : j0 ∈ P := erase_subset _ _ hj0
  have hij0 : i0 ≠ j0 := (mem_erase.mp hj0).1.symm
  have hi0s : i0 ∈ s := hP_sub hi0
  have hj0s : j0 ∈ s := hP_sub hj0P
  have hyi0 : 0 < y i0 := (mem_filter.mp hi0).2
  have hyj0 : 0 < y j0 := (mem_filter.mp hj0P).2
  have hy_le : ∀ x ∈ s, 0 ≤ y x ∧ y x ≤ 1 := fun x hx => ⟨(hy x hx).1, (hy x hx).2.le⟩
  let k2 := k - 2
  have hP2_card : k2 ≤ ((P.erase i0).erase j0).card := by
    rw [card_erase_of_mem hj0, card_erase_of_mem hi0]; omega
  obtain ⟨t, htsub, htcard⟩ := exists_subset_card_eq hP2_card
  have ht_pos_ij : 0 < eFinset ((s.erase i0).erase j0) y k2 := by
    refine eFinset_pos_of_nonneg _ (fun x hx => (hy x (erase_subset _ _ (erase_subset _ _ hx))).1)
      (htsub.trans (erase_subset_erase _ (erase_subset_erase _ hP_sub))) htcard ?_
    intro x hx
    exact (mem_filter.mp (erase_subset _ _ (erase_subset _ _ (htsub hx)))).2
  have ht_pos_ji : 0 < eFinset ((s.erase j0).erase i0) y k2 := by
    have heq : (s.erase j0).erase i0 = (s.erase i0).erase j0 := by
      ext x; simp only [mem_erase]; tauto
    rwa [heq]
  rcases le_total (y j0) (y i0) with hle | hle
  · obtain ⟨z, hz_bounds, hz_sum, _, _, hlt⟩ :=
      nonneg_push_pair s hy_le hk2 he1 hi0s hj0s hij0 hyi0 (hy i0 hi0s).2 hyj0 (hy j0 hj0s).2 hle
    exact ⟨z, hz_bounds, hz_sum, fun r => eFinset_nonneg s (fun x hx => (hz_bounds x hx).1) r,
      hlt ht_pos_ij⟩
  · obtain ⟨z, hz_bounds, hz_sum, _, _, hlt⟩ :=
      nonneg_push_pair s hy_le hk2 he1 hj0s hi0s hij0.symm hyj0 (hy j0 hj0s).2 hyi0 (hy i0 hi0s).2 hle
    exact ⟨z, hz_bounds, hz_sum, fun r => eFinset_nonneg s (fun x hx => (hz_bounds x hx).1) r,
      hlt ht_pos_ji⟩

-- 3-element perturbation identity
lemma eFinset_erase3 {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ)
    {i₁ i₂ i₃ : ι} (hi₁ : i₁ ∈ s) (hi₂ : i₂ ∈ s) (hi₃ : i₃ ∈ s)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    let s' := ((s.erase i₁).erase i₂).erase i₃
    let s₁ := y i₁ + y i₂ + y i₃
    let s₂ := y i₁ * y i₂ + y i₂ * y i₃ + y i₃ * y i₁
    let s₃ := y i₁ * y i₂ * y i₃
    ∀ j : ℕ, eFinset s y j = eFinset s' y j +
      s₁ * (if j = 0 then 0 else eFinset s' y (j - 1)) +
      s₂ * (if j < 2 then 0 else eFinset s' y (j - 2)) +
      s₃ * (if j < 3 then 0 else eFinset s' y (j - 3)) := by
  intro s' s₁ s₂ s₃ j
  have hi₂' : i₂ ∈ s.erase i₁ := mem_erase.mpr ⟨h12.symm, hi₂⟩
  have hi₃' : i₃ ∈ (s.erase i₁).erase i₂ := mem_erase.mpr ⟨h23.symm, mem_erase.mpr ⟨h13.symm, hi₃⟩⟩
  rcases j with _ | _ | _ | k
  · simp
  · change eFinset s y 1 = _
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [if_pos (by omega), if_pos (by omega)]
    rw [eFinset_erase_add hi₁ y 0, eFinset_erase_add hi₂' y 0, eFinset_erase_add hi₃' y 0,
      eFinset_zero, eFinset_zero, eFinset_zero]
    dsimp [s', s₁]; ring
  · change eFinset s y 2 = _
    simp only [show ¬(2 = 0) by omega, show ¬(2 < 2) by omega, ite_false]
    rw [if_pos (by omega), show (2 : ℕ) - 1 = 1 by omega, show (2 : ℕ) - 2 = 0 by omega]
    rw [eFinset_erase_add hi₁ y 1, eFinset_erase_add hi₂' y 1, eFinset_erase_add hi₂' y 0,
      eFinset_erase_add hi₃' y 1, eFinset_erase_add hi₃' y 0]
    simp only [eFinset_zero, Nat.zero_add, Nat.reduceAdd]
    dsimp [s', s₁, s₂]; ring
  · change eFinset s y (k + 3) = _
    simp only [show ¬(k + 3 = 0) by omega, show ¬(k + 3 < 2) by omega, show ¬(k + 3 < 3) by omega,
      ite_false, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
      show k + 3 - 3 = k by omega]
    rw [eFinset_erase_add hi₁ y (k + 2),
      eFinset_erase_add hi₂' y (k + 2), eFinset_erase_add hi₂' y (k + 1),
      eFinset_erase_add hi₃' y (k + 2), eFinset_erase_add hi₃' y (k + 1), eFinset_erase_add hi₃' y k]
    dsimp [s', s₁, s₂, s₃]; ring

-- Cubic polynomial helper for clean coefficient extraction
noncomputable def cubicPoly (a b c : ℝ) : ℝ[X] :=
  X ^ 3 + C a * X ^ 2 + C b * X + C c

lemma cubicPoly_coeff0 (a b c : ℝ) : (cubicPoly a b c).coeff 0 = c := by
  simp [cubicPoly, coeff_X_pow]

lemma cubicPoly_coeff1 (a b c : ℝ) : (cubicPoly a b c).coeff 1 = b := by
  simp [cubicPoly, coeff_X_pow]

lemma cubicPoly_coeff2 (a b c : ℝ) : (cubicPoly a b c).coeff 2 = a := by
  simp [cubicPoly, coeff_X_pow]

lemma cubicPoly_natDegree (a b c : ℝ) : (cubicPoly a b c).natDegree = 3 := by
  have hle : (cubicPoly a b c).natDegree ≤ 3 := by
    dsimp [cubicPoly]
    compute_degree!
  refine natDegree_eq_of_le_of_coeff_ne_zero hle ?_
  simp [cubicPoly, coeff_X_pow]

lemma cubicPoly_monic (a b c : ℝ) : (cubicPoly a b c).Monic := by
  refine monic_of_natDegree_le_of_coeff_eq_one 3 (by dsimp [cubicPoly]; compute_degree!) ?_
  simp [cubicPoly, coeff_X_pow]

lemma monic_cubic_roots_and_coeffs {a b c : ℝ}
    {r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hr₁ : (cubicPoly a b c).eval r₁ = 0)
    (hr₂ : (cubicPoly a b c).eval r₂ = 0)
    (hr₃ : (cubicPoly a b c).eval r₃ = 0) :
    r₁ + r₂ + r₃ = -a ∧ r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = b ∧ r₁ * r₂ * r₃ = -c := by
  let P := cubicPoly a b c
  have hmon : P.Monic := cubicPoly_monic a b c
  have hdeg : P.natDegree = 3 := cubicPoly_natDegree a b c
  have hP0 : P ≠ 0 := hmon.ne_zero
  have hm₁ : r₁ ∈ P.roots := (mem_roots hP0).mpr hr₁
  have hm₂ : r₂ ∈ P.roots := (mem_roots hP0).mpr hr₂
  have hm₃ : r₃ ∈ P.roots := (mem_roots hP0).mpr hr₃
  have hle : ({r₁, r₂, r₃} : Multiset ℝ) ≤ P.roots := by
    rw [Multiset.le_iff_count]
    intro x
    change Multiset.count x (r₁ ::ₘ r₂ ::ₘ r₃ ::ₘ 0) ≤ Multiset.count x P.roots
    have hne12 : r₁ ≠ r₂ := h12.ne
    have hne13 : r₁ ≠ r₃ := (h12.trans h23).ne
    have hne23 : r₂ ≠ r₃ := h23.ne
    rcases eq_or_ne x r₁ with rfl | h1
    · rw [Multiset.count_cons_self, Multiset.count_cons_of_ne hne12,
        Multiset.count_cons_of_ne hne13, Multiset.count_zero]
      exact Multiset.count_pos.mpr hm₁
    · rcases eq_or_ne x r₂ with rfl | h2
      · rw [Multiset.count_cons_of_ne h1, Multiset.count_cons_self,
          Multiset.count_cons_of_ne hne23, Multiset.count_zero]
        exact Multiset.count_pos.mpr hm₂
      · rcases eq_or_ne x r₃ with rfl | h3
        · rw [Multiset.count_cons_of_ne h1, Multiset.count_cons_of_ne h2,
            Multiset.count_cons_self, Multiset.count_zero]
          exact Multiset.count_pos.mpr hm₃
        · rw [Multiset.count_cons_of_ne h1, Multiset.count_cons_of_ne h2,
            Multiset.count_cons_of_ne h3, Multiset.count_zero]
          exact Nat.zero_le _
  have hcard_le : 3 ≤ P.roots.card := by simpa using Multiset.card_le_card hle
  have hcard_ge : P.roots.card ≤ 3 := by rw [← hdeg]; exact card_roots' P
  have hcard_eq : P.roots.card = 3 := le_antisymm hcard_ge hcard_le
  have hsplits : P.Splits := splits_iff_card_roots.mpr (by rw [hcard_eq, hdeg])
  have hroots_eq : P.roots = {r₁, r₂, r₃} :=
    (Multiset.eq_of_le_of_card_le hle (by simp [hcard_eq])).symm
  have hP_eq : P = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
    have hp := hsplits.eq_prod_roots
    change P.roots = r₁ ::ₘ r₂ ::ₘ r₃ ::ₘ 0 at hroots_eq
    rw [hmon.leadingCoeff, C_1, one_mul, hroots_eq,
      Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero,
      Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_zero] at hp
    rw [hp]; ring
  have hP_exp : cubicPoly a b c =
      cubicPoly (-(r₁ + r₂ + r₃)) (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) (-(r₁ * r₂ * r₃)) := by
    change P = _
    rw [hP_eq]
    dsimp [cubicPoly]
    simp only [map_neg, map_add, map_mul]
    ring
  have hc2 : a = -(r₁ + r₂ + r₃) := by
    have h := congr_arg (fun q : ℝ[X] => q.coeff 2) hP_exp
    simpa [cubicPoly_coeff2] using h
  have hc1 : b = r₁ * r₂ + r₂ * r₃ + r₃ * r₁ := by
    have h := congr_arg (fun q : ℝ[X] => q.coeff 1) hP_exp
    simpa [cubicPoly_coeff1] using h
  have hc0 : c = -(r₁ * r₂ * r₃) := by
    have h := congr_arg (fun q : ℝ[X] => q.coeff 0) hP_exp
    simpa [cubicPoly_coeff0] using h
  exact ⟨by linarith, hc1.symm, by linarith⟩

lemma cubic_perturb_distinct {a₁ a₂ a₃ : ℝ} (h12 : a₁ < a₂) (h23 : a₂ < a₃) (h31 : a₃ < 1)
    (c₂ c₃ : ℝ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < 1 ∧
        r₁ + r₂ + r₃ = a₁ + a₂ + a₃ ∧
        r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) + ε * c₂ ∧
        r₁ * r₂ * r₃ = a₁ * a₂ * a₃ - ε * c₃ := by
  let g : ℝ[X] := (X - C a₁) * (X - C a₂) * (X - C a₃)
  let L : ℝ[X] := C c₂ * X + C c₃
  let p₀ := a₁ - 1
  let p₁ := (a₁ + a₂) / 2
  let p₂ := (a₂ + a₃) / 2
  let p₃ := (a₃ + 1) / 2
  have hp01 : p₀ < p₁ := by dsimp [p₀, p₁]; linarith
  have hp12 : p₁ < p₂ := by dsimp [p₁, p₂]; linarith
  have hp23 : p₂ < p₃ := by dsimp [p₂, p₃]; linarith
  have hp3_lt : p₃ < 1 := by dsimp [p₃]; linarith
  have hg0 : g.eval p₀ < 0 := by
    have : g.eval p₀ = (p₀ - a₁) * (p₀ - a₂) * (p₀ - a₃) := by simp [g]
    rw [this]
    have h1 : p₀ - a₁ < 0 := by dsimp [p₀]; linarith
    have h2 : p₀ - a₂ < 0 := by dsimp [p₀]; linarith
    have h3 : p₀ - a₃ < 0 := by dsimp [p₀]; linarith
    nlinarith [mul_pos_of_neg_of_neg h1 h2]
  have hg1 : 0 < g.eval p₁ := by
    have : g.eval p₁ = (p₁ - a₁) * (p₁ - a₂) * (p₁ - a₃) := by simp [g]
    rw [this]
    have h1 : 0 < p₁ - a₁ := by dsimp [p₁]; linarith
    have h2 : p₁ - a₂ < 0 := by dsimp [p₁]; linarith
    have h3 : p₁ - a₃ < 0 := by dsimp [p₁]; linarith
    nlinarith [mul_pos_of_neg_of_neg h2 h3]
  have hg2 : g.eval p₂ < 0 := by
    have : g.eval p₂ = (p₂ - a₁) * (p₂ - a₂) * (p₂ - a₃) := by simp [g]
    rw [this]
    have h1 : 0 < p₂ - a₁ := by dsimp [p₂]; linarith
    have h2 : 0 < p₂ - a₂ := by dsimp [p₂]; linarith
    have h3 : p₂ - a₃ < 0 := by dsimp [p₂]; linarith
    nlinarith [mul_pos h1 h2]
  have hg3 : 0 < g.eval p₃ := by
    have : g.eval p₃ = (p₃ - a₁) * (p₃ - a₂) * (p₃ - a₃) := by simp [g]
    rw [this]
    have h1 : 0 < p₃ - a₁ := by dsimp [p₃]; linarith
    have h2 : 0 < p₃ - a₂ := by dsimp [p₃]; linarith
    have h3 : 0 < p₃ - a₃ := by dsimp [p₃]; linarith
    nlinarith [mul_pos h1 h2]
  let M := max (max |L.eval p₀| |L.eval p₁|) (max |L.eval p₂| |L.eval p₃|) + 1
  have hM_pos : 0 < M := by positivity
  let m0 := min (min (-g.eval p₀) (g.eval p₁)) (min (-g.eval p₂) (g.eval p₃))
  have hm0_pos : 0 < m0 := lt_min (lt_min (by linarith) hg1) (lt_min (by linarith) hg3)
  refine ⟨m0 / M, div_pos hm0_pos hM_pos, fun ε hε0 hεM => ?_⟩
  have hεL : ∀ p, |L.eval p| ≤ M - 1 → ε * |L.eval p| < m0 := by
    intro p hp
    have hlt : ε * M < m0 := (lt_div_iff₀ hM_pos).mp hεM
    have h1 : ε * |L.eval p| ≤ ε * M := mul_le_mul_of_nonneg_left (by linarith) hε0.le
    linarith
  let P := g + C ε * L
  have hP0 : P.eval p₀ < 0 := by
    have h := hεL p₀ (by dsimp [M]; rw [add_sub_cancel_right]; exact le_trans (le_max_left _ _) (le_max_left _ _))
    have hm : m0 ≤ -g.eval p₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hev : P.eval p₀ = g.eval p₀ + ε * L.eval p₀ := by simp [P]
    linarith [le_abs_self (L.eval p₀), mul_le_mul_of_nonneg_left (le_abs_self (L.eval p₀)) hε0.le]
  have hP1 : 0 < P.eval p₁ := by
    have h := hεL p₁ (by dsimp [M]; rw [add_sub_cancel_right]; exact le_trans (le_max_right _ _) (le_max_left _ _))
    have hm : m0 ≤ g.eval p₁ := (min_le_left _ _).trans (min_le_right _ _)
    have hev : P.eval p₁ = g.eval p₁ + ε * L.eval p₁ := by simp [P]
    linarith [neg_abs_le (L.eval p₁), mul_le_mul_of_nonneg_left (neg_abs_le (L.eval p₁)) hε0.le]
  have hP2 : P.eval p₂ < 0 := by
    have h := hεL p₂ (by dsimp [M]; rw [add_sub_cancel_right]; exact le_trans (le_max_left _ _) (le_max_right _ _))
    have hm : m0 ≤ -g.eval p₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hev : P.eval p₂ = g.eval p₂ + ε * L.eval p₂ := by simp [P]
    linarith [le_abs_self (L.eval p₂), mul_le_mul_of_nonneg_left (le_abs_self (L.eval p₂)) hε0.le]
  have hP3 : 0 < P.eval p₃ := by
    have h := hεL p₃ (by dsimp [M]; rw [add_sub_cancel_right]; exact le_trans (le_max_right _ _) (le_max_right _ _))
    have hm : m0 ≤ g.eval p₃ := (min_le_right _ _).trans (min_le_right _ _)
    have hev : P.eval p₃ = g.eval p₃ + ε * L.eval p₃ := by simp [P]
    linarith [neg_abs_le (L.eval p₃), mul_le_mul_of_nonneg_left (neg_abs_le (L.eval p₃)) hε0.le]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (P.eval p₀) (P.eval p₁) := ⟨hP0.le, hP1.le⟩
  obtain ⟨r₁, hr₁_mem, hr₁_ev⟩ := intermediate_value_Icc hp01.le P.continuousOn h0_mem
  have h1_mem : (0 : ℝ) ∈ Set.Icc (P.eval p₂) (P.eval p₁) := ⟨hP2.le, hP1.le⟩
  obtain ⟨r₂, hr₂_mem, hr₂_ev⟩ := intermediate_value_Icc' hp12.le P.continuousOn h1_mem
  have h2_mem : (0 : ℝ) ∈ Set.Icc (P.eval p₂) (P.eval p₃) := ⟨hP2.le, hP3.le⟩
  obtain ⟨r₃, hr₃_mem, hr₃_ev⟩ := intermediate_value_Icc hp23.le P.continuousOn h2_mem
  have hr₁_lt : r₁ < p₁ := lt_of_le_of_ne hr₁_mem.2 (fun h => by rw [h] at hr₁_ev; linarith)
  have hp₁_lt_r₂ : p₁ < r₂ := lt_of_le_of_ne hr₂_mem.1 (fun h => by rw [← h] at hr₂_ev; linarith)
  have hr₂_lt : r₂ < p₂ := lt_of_le_of_ne hr₂_mem.2 (fun h => by rw [h] at hr₂_ev; linarith)
  have hp₂_lt_r₃ : p₂ < r₃ := lt_of_le_of_ne hr₃_mem.1 (fun h => by rw [← h] at hr₃_ev; linarith)
  have hP_eq : P = cubicPoly (-(a₁ + a₂ + a₃)) (a₁ * a₂ + a₂ * a₃ + a₃ * a₁ + ε * c₂)
      (-(a₁ * a₂ * a₃ - ε * c₃)) := by
    dsimp [P, g, L, cubicPoly]
    simp only [map_neg, map_add, map_mul, map_sub]
    ring
  rw [hP_eq] at hr₁_ev hr₂_ev hr₃_ev
  have hcoeffs := monic_cubic_roots_and_coeffs (hr₁_lt.trans hp₁_lt_r₂)
    (hr₂_lt.trans hp₂_lt_r₃) hr₁_ev hr₂_ev hr₃_ev
  refine ⟨r₁, r₂, r₃, hr₁_lt.trans hp₁_lt_r₂, hr₂_lt.trans hp₂_lt_r₃,
    hr₃_mem.2.trans_lt hp3_lt, ?_, hcoeffs.2.1, ?_⟩
  · linarith [hcoeffs.1]
  · linarith [hcoeffs.2.2]

lemma cubic_perturb_double {a b : ℝ} (hba : b < a) (ha1 : a < 1) {α : ℝ} (ha_pos : 0 < a + α) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < 1 ∧
        r₁ + r₂ + r₃ = a + a + b ∧
        r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = (a * a + a * b + b * a) - ε ∧
        r₁ * r₂ * r₃ = a * a * b + ε * α := by
  let g : ℝ[X] := (X - C a) ^ 2 * (X - C b)
  let L : ℝ[X] := -(X + C α)
  let δ := min ((a - b) / 2) ((1 - a) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  let p₀ := b - 1
  let p₁ := a - δ
  let p₂ := a
  let p₃ := a + δ
  have hp01 : p₀ < p₁ := by dsimp [p₀, p₁]; linarith [min_le_left ((a - b) / 2) ((1 - a) / 2)]
  have hp12 : p₁ < p₂ := by dsimp [p₁, p₂]; linarith
  have hp23 : p₂ < p₃ := by dsimp [p₂, p₃]; linarith
  have hp3_lt : p₃ < 1 := by dsimp [p₃]; linarith [min_le_right ((a - b) / 2) ((1 - a) / 2)]
  have hg0 : g.eval p₀ < 0 := by
    have : g.eval p₀ = (p₀ - a) ^ 2 * (p₀ - b) := by simp [g]
    rw [this]
    have h1 : 0 < (p₀ - a) ^ 2 := sq_pos_of_ne_zero (by dsimp [p₀]; linarith)
    have h2 : p₀ - b < 0 := by dsimp [p₀]; linarith
    nlinarith
  have hg1 : 0 < g.eval p₁ := by
    have : g.eval p₁ = (p₁ - a) ^ 2 * (p₁ - b) := by simp [g]
    rw [this]
    have h1 : 0 < (p₁ - a) ^ 2 := sq_pos_of_ne_zero (by dsimp [p₁]; linarith)
    have h2 : 0 < p₁ - b := by dsimp [p₁]; linarith [min_le_left ((a - b) / 2) ((1 - a) / 2)]
    positivity
  have hg3 : 0 < g.eval p₃ := by
    have : g.eval p₃ = (p₃ - a) ^ 2 * (p₃ - b) := by simp [g]
    rw [this]
    have h1 : 0 < (p₃ - a) ^ 2 := sq_pos_of_ne_zero (by dsimp [p₃]; linarith)
    have h2 : 0 < p₃ - b := by dsimp [p₃]; linarith
    positivity
  let M := max (max |L.eval p₀| |L.eval p₁|) |L.eval p₃| + 1
  have hM_pos : 0 < M := by positivity
  let m0 := min (min (-g.eval p₀) (g.eval p₁)) (g.eval p₃)
  have hm0_pos : 0 < m0 := lt_min (lt_min (by linarith) hg1) hg3
  refine ⟨m0 / M, div_pos hm0_pos hM_pos, fun ε hε0 hεM => ?_⟩
  have hεL : ∀ p, |L.eval p| ≤ M - 1 → ε * |L.eval p| < m0 := by
    intro p hp
    have hlt : ε * M < m0 := (lt_div_iff₀ hM_pos).mp hεM
    have h1 : ε * |L.eval p| ≤ ε * M := mul_le_mul_of_nonneg_left (by linarith) hε0.le
    linarith
  let P := g + C ε * L
  have hP0 : P.eval p₀ < 0 := by
    have h := hεL p₀ (by dsimp [M]; rw [add_sub_cancel_right]; exact le_trans (le_max_left _ _) (le_max_left _ _))
    have hm : m0 ≤ -g.eval p₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hev : P.eval p₀ = g.eval p₀ + ε * L.eval p₀ := by simp [P]
    linarith [le_abs_self (L.eval p₀), mul_le_mul_of_nonneg_left (le_abs_self (L.eval p₀)) hε0.le]
  have hP1 : 0 < P.eval p₁ := by
    have h := hεL p₁ (by dsimp [M]; rw [add_sub_cancel_right]; exact le_trans (le_max_right _ _) (le_max_left _ _))
    have hm : m0 ≤ g.eval p₁ := (min_le_left _ _).trans (min_le_right _ _)
    have hev : P.eval p₁ = g.eval p₁ + ε * L.eval p₁ := by simp [P]
    linarith [neg_abs_le (L.eval p₁), mul_le_mul_of_nonneg_left (neg_abs_le (L.eval p₁)) hε0.le]
  have hP2 : P.eval p₂ < 0 := by
    have : P.eval p₂ = -ε * (a + α) := by simp [P, g, L, p₂]; ring
    rw [this]; nlinarith
  have hP3 : 0 < P.eval p₃ := by
    have h := hεL p₃ (by dsimp [M]; rw [add_sub_cancel_right]; exact le_max_right _ _)
    have hm : m0 ≤ g.eval p₃ := min_le_right _ _
    have hev : P.eval p₃ = g.eval p₃ + ε * L.eval p₃ := by simp [P]
    linarith [neg_abs_le (L.eval p₃), mul_le_mul_of_nonneg_left (neg_abs_le (L.eval p₃)) hε0.le]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (P.eval p₀) (P.eval p₁) := ⟨hP0.le, hP1.le⟩
  obtain ⟨r₁, hr₁_mem, hr₁_ev⟩ := intermediate_value_Icc hp01.le P.continuousOn h0_mem
  have h1_mem : (0 : ℝ) ∈ Set.Icc (P.eval p₂) (P.eval p₁) := ⟨hP2.le, hP1.le⟩
  obtain ⟨r₂, hr₂_mem, hr₂_ev⟩ := intermediate_value_Icc' hp12.le P.continuousOn h1_mem
  have h2_mem : (0 : ℝ) ∈ Set.Icc (P.eval p₂) (P.eval p₃) := ⟨hP2.le, hP3.le⟩
  obtain ⟨r₃, hr₃_mem, hr₃_ev⟩ := intermediate_value_Icc hp23.le P.continuousOn h2_mem
  have hr₁_lt : r₁ < p₁ := lt_of_le_of_ne hr₁_mem.2 (fun h => by rw [h] at hr₁_ev; linarith)
  have hp₁_lt_r₂ : p₁ < r₂ := lt_of_le_of_ne hr₂_mem.1 (fun h => by rw [← h] at hr₂_ev; linarith)
  have hr₂_lt : r₂ < p₂ := lt_of_le_of_ne hr₂_mem.2 (fun h => by rw [h] at hr₂_ev; linarith)
  have hp₂_lt_r₃ : p₂ < r₃ := lt_of_le_of_ne hr₃_mem.1 (fun h => by rw [← h] at hr₃_ev; linarith)
  have hP_eq : P = cubicPoly (-(a + a + b)) (a * a + a * b + b * a - ε)
      (-(a * a * b + ε * α)) := by
    dsimp [P, g, L, cubicPoly]
    simp only [map_neg, map_add, map_mul, map_sub]
    ring
  rw [hP_eq] at hr₁_ev hr₂_ev hr₃_ev
  have hcoeffs := monic_cubic_roots_and_coeffs (hr₁_lt.trans hp₁_lt_r₂)
    (hr₂_lt.trans hp₂_lt_r₃) hr₁_ev hr₂_ev hr₃_ev
  refine ⟨r₁, r₂, r₃, hr₁_lt.trans hp₁_lt_r₂, hr₂_lt.trans hp₂_lt_r₃,
    hr₃_mem.2.trans_lt hp3_lt, ?_, hcoeffs.2.1, ?_⟩
  · linarith [hcoeffs.1]
  · linarith [hcoeffs.2.2]

-- Strict Newton chaining for Case 1a and Case 2
lemma newton_chain {ι : Type*} [DecidableEq ι] (s' : Finset ι) (y : ι → ℝ) {m k : ℕ}
    (hm : 3 ≤ m) (hk2 : 2 ≤ k) (hkm : k < m)
    (hpos : ∀ r ≤ m - 3, 0 < eFinset s' y r) :
    0 < eFinset s' y (k - 2) * eFinset s' y (m - 3) -
      (if k < 3 then 0 else eFinset s' y (k - 3)) * eFinset s' y (m - 2) := by
  by_cases hk3 : k < 3
  · rw [if_pos hk3, zero_mul, sub_zero]
    have hk_eq : k = 2 := by omega
    rw [hk_eq, Nat.sub_self, eFinset_zero, one_mul]
    exact hpos _ le_rfl
  · rw [if_neg hk3]
    have hk_ge3 : 3 ≤ k := by omega
    by_cases hm2 : eFinset s' y (m - 2) ≤ 0
    · have ha : 0 < eFinset s' y (k - 2) := hpos _ (by omega)
      have hb : 0 < eFinset s' y (m - 3) := hpos _ le_rfl
      have hc : 0 < eFinset s' y (k - 3) := hpos _ (by omega)
      nlinarith
    · push Not at hm2
      have hcard : m - 2 ≤ s'.card := by
        by_contra hlt
        push Not at hlt
        rw [eFinset_eq_zero_of_card_lt s' y hlt] at hm2
        linarith
      have hpos2 : ∀ r ≤ m - 2, 0 < eFinset s' y r := fun r hr => by
        by_cases hrm : r ≤ m - 3
        · exact hpos r hrm
        · have : r = m - 2 := by omega
          rwa [this]
      have hstrict : ∀ j, 1 ≤ j → j + 1 ≤ m - 2 →
          eFinset s' y (j - 1) * eFinset s' y (j + 1) < (eFinset s' y j) ^ 2 := by
        intro j hj1 hj2
        have hnew := newton_ineq s' y hj1 (hj2.trans hcard)
        have ha : 0 < eFinset s' y (j - 1) := hpos2 _ (by omega)
        have hb : 0 < eFinset s' y (j + 1) := hpos2 _ (by omega)
        have hc1 : (j : ℝ) * ((s'.card - j : ℕ) : ℝ) < (j + 1 : ℝ) * ((s'.card - j + 1 : ℕ) : ℝ) := by
          have h1 : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
          have h2 : (0 : ℝ) < ((s'.card - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [Nat.cast_succ]
          nlinarith
        have hc_pos : 0 < (j : ℝ) * ((s'.card - j : ℕ) : ℝ) := by
          have h1 : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
          have h2 : (0 : ℝ) < ((s'.card - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        have hlt_mul : (j : ℝ) * ((s'.card - j : ℕ) : ℝ) * (eFinset s' y (j - 1) * eFinset s' y (j + 1)) <
            (j : ℝ) * ((s'.card - j : ℕ) : ℝ) * (eFinset s' y j) ^ 2 := by
          have hprod_pos : 0 < eFinset s' y (j - 1) * eFinset s' y (j + 1) := mul_pos ha hb
          nlinarith
        exact lt_of_mul_lt_mul_left hlt_mul hc_pos.le
      have hchain : ∀ t, k - 2 ≤ t → t ≤ m - 3 →
          eFinset s' y (k - 3) * eFinset s' y (t + 1) <
            eFinset s' y (k - 2) * eFinset s' y t := by
        intro t ht_lo ht_hi
        induction t with
        | zero => omega
        | succ t ih =>
          by_cases hbase : t + 1 = k - 2
          · rw [hbase]
            have hst := hstrict (k - 2) (by omega) (by omega)
            rw [show k - 2 - 1 = k - 3 by omega, show k - 2 + 1 = k - 1 by omega] at hst
            rw [show (k - 2) + 1 = k - 1 by omega]
            nlinarith [hst]
          · have ih' := ih (by omega) (by omega)
            have hst := hstrict (t + 1) (by omega) (by omega)
            rw [show t + 1 - 1 = t by omega, show t + 1 + 1 = t + 2 by omega] at hst
            rw [show t + 1 + 1 = t + 2 by omega]
            have hpt : 0 < eFinset s' y t := hpos2 t (by omega)
            have hpt1 : 0 < eFinset s' y (t + 1) := hpos2 (t + 1) (by omega)
            have h1 : eFinset s' y (k - 3) * eFinset s' y (t + 1) <
                eFinset s' y (k - 2) * eFinset s' y t := ih'
            have h2 : eFinset s' y t * eFinset s' y (t + 2) <
                eFinset s' y (t + 1) * eFinset s' y (t + 1) := by linarith [sq (eFinset s' y (t + 1))]
            have hprod_lt : (eFinset s' y (k - 3) * eFinset s' y (t + 1)) *
                (eFinset s' y t * eFinset s' y (t + 2)) <
                (eFinset s' y (k - 2) * eFinset s' y t) *
                (eFinset s' y (t + 1) * eFinset s' y (t + 1)) := by
              exact mul_lt_mul'' h1 h2 (mul_pos (hpos2 _ (by omega)) hpt1).le
                (mul_pos hpt (hpos2 _ (by omega))).le
            have hmul : (eFinset s' y t * eFinset s' y (t + 1)) *
                (eFinset s' y (k - 3) * eFinset s' y (t + 2)) <
                (eFinset s' y t * eFinset s' y (t + 1)) *
                (eFinset s' y (k - 2) * eFinset s' y (t + 1)) := by linarith
            exact lt_of_mul_lt_mul_left hmul (mul_pos hpt hpt1).le
      have hres := hchain (m - 3) (by omega) le_rfl
      rw [show m - 3 + 1 = m - 2 by omega] at hres
      linarith

-- Feasible set F m n and compactness
def FSet (m n : ℕ) : Set (Fin n → ℝ) :=
  {y | (∀ i, y i ≤ 1) ∧ eFinset Finset.univ y 1 = (m : ℝ) - 1 ∧
    ∀ j, 1 ≤ j → j ≤ m → 0 ≤ eFinset Finset.univ y j}

lemma eFinset_continuous {n : ℕ} (k : ℕ) :
    Continuous (fun y : Fin n → ℝ => eFinset Finset.univ y k) := by
  simp only [eFinset]
  refine continuous_finsetSum _ fun t _ => ?_
  exact continuous_finsetProd _ fun i _ => continuous_apply i

lemma FSet_isCompact (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) : IsCompact (FSet m n) := by
  let box : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc ((m : ℝ) - n) 1)
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : FSet m n ⊆ box := by
    intro y hy i _
    refine ⟨?_, hy.1 i⟩
    have hsum : ∑ j ∈ Finset.univ.erase i, y j ≤ ((n - 1 : ℕ) : ℝ) := by
      calc ∑ j ∈ Finset.univ.erase i, y j ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
            sum_le_sum fun j _ => hy.1 j
        _ = ((n - 1 : ℕ) : ℝ) := by simp [card_erase_of_mem (mem_univ i)]
    have he1 : y i + ∑ j ∈ Finset.univ.erase i, y j = (m : ℝ) - 1 := by
      rw [← hy.2.1, eFinset_one, ← add_sum_erase Finset.univ y (mem_univ i)]
    have h1n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hclosed : IsClosed (FSet m n) := by
    have h1 : IsClosed {y : Fin n → ℝ | ∀ i, y i ≤ 1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const
    have h2 : IsClosed {y : Fin n → ℝ | eFinset Finset.univ y 1 = (m : ℝ) - 1} :=
      isClosed_eq (eFinset_continuous 1) continuous_const
    have h3 : IsClosed {y : Fin n → ℝ | ∀ j, 1 ≤ j → j ≤ m → 0 ≤ eFinset Finset.univ y j} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (eFinset_continuous j)
    exact h1.inter (h2.inter h3)
  exact hbox.of_isClosed_subset hclosed hsub

lemma FSet_nonempty (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) : (FSet m n).Nonempty := by
  let y₀ : Fin n → ℝ := fun i => if i.1 < m - 1 then 1 else 0
  refine ⟨y₀, fun i => by dsimp [y₀]; split_ifs <;> norm_num, ?_, ?_⟩
  · have h01 : ∀ i ∈ (Finset.univ : Finset (Fin n)), y₀ i = 0 ∨ y₀ i = 1 := fun i _ => by
      dsimp [y₀]; split_ifs <;> simp
    rw [eFinset_zero_one Finset.univ h01 1, Nat.choose_one_right]
    have hfilt : (Finset.univ.filter (fun i : Fin n => y₀ i = 1)).card = m - 1 := by
      have heq : Finset.univ.filter (fun i : Fin n => y₀ i = 1) =
          Finset.univ.filter (fun i : Fin n => i.1 < m - 1) := by
        ext i; simp only [mem_filter, mem_univ, true_and]; dsimp [y₀]
        by_cases h : i.1 < m - 1 <;> simp [h]
      rw [heq]
      have hinj : Finset.univ.filter (fun i : Fin n => i.1 < m - 1) =
          (Finset.range (m - 1)).attach.map
            ⟨fun k => ⟨k.1, lt_of_lt_of_le (mem_range.mp k.2) (by omega)⟩,
              fun a b h => Subtype.ext (Fin.mk.inj h)⟩ := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_map, mem_attach,
          Fin.ext_iff, Subtype.exists, mem_range]
        constructor
        · intro hi; exact ⟨i.1, hi, rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact ha
      rw [hinj, card_map, card_attach, card_range]
    rw [hfilt, Nat.cast_sub hm, Nat.cast_one]
  · intro j _ _
    exact eFinset_nonneg _ (fun i _ => by dsimp [y₀]; split_ifs <;> norm_num) j

lemma eFinset_succAbove {n : ℕ} (i : Fin (n + 1)) (y : Fin (n + 1) → ℝ) (k : ℕ) :
    eFinset Finset.univ (y ∘ i.succAbove) k = eFinset (Finset.univ.erase i) y k := by
  simp only [eFinset]
  refine Finset.sum_bij (fun t _ => t.map ⟨i.succAbove, i.succAbove_right_injective⟩) ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_powersetCard] at ht ⊢
    refine ⟨fun x hx => ?_, by rw [card_map, ht.2]⟩
    rw [mem_map] at hx
    rcases hx with ⟨a, _, rfl⟩
    exact mem_erase.mpr ⟨i.succAbove_ne a, mem_univ _⟩
  · intro t₁ _ t₂ _ h
    exact Finset.map_injective ⟨i.succAbove, i.succAbove_right_injective⟩ h
  · intro u hu
    rw [mem_powersetCard] at hu
    have hu_sub : ∀ x ∈ u, x ≠ i := fun x hx => (mem_erase.mp (hu.1 hx)).1
    have hpre : ∃ t : Finset (Fin n), t.map ⟨i.succAbove, i.succAbove_right_injective⟩ = u := by
      refine ⟨u.preimage i.succAbove (fun a _ b _ h => i.succAbove_right_injective h), ?_⟩
      ext x
      simp only [mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact Finset.mem_preimage.mp ha
      · intro hxu
        rcases Fin.exists_succAbove_eq (hu_sub x hxu) with ⟨a, rfl⟩
        exact ⟨a, mem_preimage.mpr hxu, rfl⟩
    rcases hpre with ⟨t, rfl⟩
    refine ⟨t, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, rfl⟩
    rw [card_map] at hu
    exact hu.2
  · intro t _
    rw [Finset.prod_map]
    rfl

lemma exists_three_ordered_of_card_ge_three {n : ℕ} (y : Fin n → ℝ)
    (hcard : 3 ≤ (Finset.univ.image y).card) :
    ∃ i₁ i₂ i₃ : Fin n, y i₁ < y i₂ ∧ y i₂ < y i₃ := by
  let S := Finset.univ.image y
  have hS_card : 3 ≤ S.card := hcard
  have hS_ne : S.Nonempty := card_pos.mp (by omega)
  let v₁ := S.min' hS_ne
  let v₃ := S.max' hS_ne
  have hv₁_mem : v₁ ∈ S := min'_mem S hS_ne
  have hv₃_mem : v₃ ∈ S := max'_mem S hS_ne
  have hv13 : v₁ ≠ v₃ := by
    intro heq
    have h1 : ∀ v ∈ S, v = v₁ := fun v hv =>
      le_antisymm (le_trans (le_max' S v hv) heq.symm.le) (min'_le S v hv)
    have hsub1 : S ⊆ {v₁} := fun v hv => mem_singleton.mpr (h1 v hv)
    have : S.card ≤ 1 := (card_le_card hsub1).trans (by simp)
    omega
  have hv₃' : v₃ ∈ S.erase v₁ := mem_erase.mpr ⟨hv13.symm, hv₃_mem⟩
  have hS_sub : ((S.erase v₁).erase v₃).Nonempty := by
    rw [← card_pos, card_erase_of_mem hv₃', card_erase_of_mem hv₁_mem]
    omega
  rcases hS_sub with ⟨v₂, hv₂⟩
  have hv₂S : v₂ ∈ S := erase_subset _ _ (erase_subset _ _ hv₂)
  have h12 : v₁ < v₂ := lt_of_le_of_ne (min'_le S v₂ hv₂S)
    (Ne.symm (mem_erase.mp (erase_subset _ _ hv₂)).1)
  have h23 : v₂ < v₃ := lt_of_le_of_ne (le_max' S v₂ hv₂S) (mem_erase.mp hv₂).1
  rcases mem_image.mp hv₁_mem with ⟨i₁, _, hi₁⟩
  rcases mem_image.mp hv₂S with ⟨i₂, _, hi₂⟩
  rcases mem_image.mp hv₃_mem with ⟨i₃, _, hi₃⟩
  exact ⟨i₁, i₂, i₃, by rw [hi₁, hi₂]; exact h12, by rw [hi₂, hi₃]; exact h23⟩

lemma erase3_perm {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b c : ι) :
    ((s.erase c).erase a).erase b = ((s.erase a).erase b).erase c := by
  ext x; simp only [mem_erase]; tauto

lemma exists_small_eps (m : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (c D : ℕ → ℝ) (hc : ∀ j, 1 ≤ j → j ≤ m → 0 < c j) :
    ∀ M, M ≤ m → ∃ ε > 0, ε < ε₀ ∧ ∀ j, 1 ≤ j → j ≤ M → 0 < c j + ε * D j := by
  intro M
  induction M with
  | zero =>
    intro _
    exact ⟨ε₀ / 2, by linarith, by linarith, fun j hj1 hj0 => by omega⟩
  | succ M ih =>
    intro hMm
    obtain ⟨ε₁, hε₁0, hε₁_lt, hih⟩ := ih (by omega)
    have hcM := hc (M + 1) (by omega) hMm
    let δ := c (M + 1) / (|D (M + 1)| + 1)
    have hδ0 : 0 < δ := div_pos hcM (by positivity)
    let ε := min ε₁ δ
    have hε0 : 0 < ε := lt_min hε₁0 hδ0
    refine ⟨ε, hε0, lt_of_le_of_lt (min_le_left _ _) hε₁_lt, fun j hj1 hjM => ?_⟩
    rcases eq_or_lt_of_le hjM with rfl | hjlt
    · have hle : ε ≤ δ := min_le_right _ _
      have h1 : ε * |D (M + 1)| < c (M + 1) := by
        have hlt : δ * (|D (M + 1)| + 1) = c (M + 1) := div_mul_cancel₀ _ (by positivity)
        have h2 : ε * (|D (M + 1)| + 1) ≤ c (M + 1) := by nlinarith
        nlinarith [abs_nonneg (D (M + 1))]
      linarith [neg_abs_le (D (M + 1)), mul_le_mul_of_nonneg_left (neg_abs_le (D (M + 1))) hε0.le]
    · have h0 := hih j hj1 (by omega)
      have hle : ε ≤ ε₁ := min_le_left _ _
      by_cases hD : 0 ≤ D j
      · have hcj := hc j hj1 (by omega)
        nlinarith
      · have hD' : D j < 0 := lt_of_not_ge hD
        nlinarith

theorem main_scaled :
    ∀ m : ℕ, 2 ≤ m → ∀ n : ℕ, m ≤ n → ∀ y : Fin n → ℝ, y ∈ FSet m n →
      ∀ k : ℕ, 1 ≤ k → k < m → ((m - 1).choose k : ℝ) ≤ eFinset Finset.univ y k := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro hm n hmn y hy k hk1 hkm
    by_cases hm1 : m = 1
    · subst hm1
      have hk_eq : k = 1 := by omega
      subst hk_eq
      simp only [Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one]
      have he1 := hy.2.1
      norm_num at he1
      exact he1.symm.le
    have hm_ge2 : 2 ≤ m := by omega
    have hm1_ge3 : 3 ≤ m + 1 := by omega
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      simp only [Nat.add_sub_cancel, Nat.choose_one_right, hy.2.1]
      rw [Nat.cast_add, Nat.cast_one]
      ring_nf; rfl
    have hk_ge2 : 2 ≤ k := by omega
    by_cases hnm : n = m + 1
    · subst hnm
      have hy_nn : ∀ i : Fin (m + 1), 0 ≤ y i := by
        intro i
        have hsum : ∑ j ∈ Finset.univ.erase i, y j ≤ (m : ℝ) := by
          calc ∑ j ∈ Finset.univ.erase i, y j ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
                sum_le_sum fun j _ => hy.1 j
            _ = (m : ℝ) := by simp [card_erase_of_mem (mem_univ i)]
        have he1 := hy.2.1
        rw [eFinset_one, ← add_sum_erase Finset.univ y (mem_univ i), Nat.cast_add, Nat.cast_one] at he1
        linarith
      simpa using nonneg_case Finset.univ (by omega) hk_ge2 hkm _ y rfl
        (fun i _ => ⟨hy_nn i, hy.1 i⟩) hy.2.1
    have hmn_strict : m + 2 ≤ n := by omega
    obtain ⟨ystar, hystar_mem, hystar_min⟩ :=
      (FSet_isCompact (m + 1) n (by omega) hmn).exists_isMinOn
        (FSet_nonempty (m + 1) n (by omega) hmn) (eFinset_continuous k).continuousOn
    suffices hgoal : ((m + 1 - 1).choose k : ℝ) ≤ eFinset Finset.univ ystar k from
      hgoal.trans (hystar_min hy)
    by_cases hbd : ∃ i : Fin n, ystar i = 1
    · rcases hbd with ⟨i0, hi0⟩
      obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      subst hn'
      let y' : Fin n' → ℝ := ystar ∘ i0.succAbove
      have hdrop : ∀ r ≤ m, 0 ≤ eFinset (Finset.univ.erase i0) ystar r := by
        refine lemma2_dropping_nonneg Finset.univ ystar (mem_univ i0) (m := m + 1)
          (by omega) (by rw [card_univ, Fintype.card_fin]; exact hmn) (fun j hj => ?_)
        rcases Nat.eq_zero_or_pos j with rfl | hj1
        · simp
        · exact hystar_mem.2.2 j hj1 hj
      have hy'_mem : y' ∈ FSet m n' := by
        refine ⟨fun j => hystar_mem.1 (i0.succAbove j), ?_, ?_⟩
        · rw [eFinset_succAbove i0 ystar 1]
          have h1 := eFinset_erase_add (mem_univ i0) ystar 0
          rw [eFinset_zero, hi0, mul_one, hystar_mem.2.1] at h1
          have hmcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
          rw [hmcast] at h1
          linarith
        · intro j hj1 hjm
          rw [eFinset_succAbove i0 ystar j]
          exact hdrop j hjm
      have h_ih1 : ((m - 1).choose (k - 1) : ℝ) ≤ eFinset Finset.univ y' (k - 1) :=
        ih hm_ge2 n' (by omega) y' hy'_mem (k - 1) (by omega) (by omega)
      have h_ih2 : ((m - 1).choose k : ℝ) ≤ eFinset Finset.univ y' k := by
        by_cases hkm' : k < m
        · exact ih hm_ge2 n' (by omega) y' hy'_mem k hk1 hkm'
        · have hkeq : k = m := by omega
          rw [hkeq, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, eFinset_succAbove i0 ystar m]
          exact hdrop m le_rfl
      rw [eFinset_succAbove i0 ystar k] at h_ih2
      rw [eFinset_succAbove i0 ystar (k - 1)] at h_ih1
      have hsplit : eFinset Finset.univ ystar k =
          eFinset (Finset.univ.erase i0) ystar k + eFinset (Finset.univ.erase i0) ystar (k - 1) := by
        have hk_succ : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk_succ, eFinset_erase_add (mem_univ i0) ystar (k - 1)]
        rw [hi0, one_mul, ← hk_succ]
      have hpascal : ((m + 1 - 1).choose k : ℝ) =
          ((m - 1).choose k : ℝ) + ((m - 1).choose (k - 1) : ℝ) := by
        have hm' : m = (m - 1) + 1 := by omega
        have hk' : k = (k - 1) + 1 := by omega
        have hc : m.choose k = (m - 1).choose k + (m - 1).choose (k - 1) := by
          conv_lhs => rw [hm', hk', Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hk']
          rw [add_comm]
        rw [Nat.add_sub_cancel, hc, Nat.cast_add]
      rw [hsplit, hpascal]
      linarith
    · push Not at hbd
      have hbd_lt : ∀ i : Fin n, ystar i < 1 := fun i => lt_of_le_of_ne (hystar_mem.1 i) (hbd i)
      by_cases hnn : ∀ i : Fin n, 0 ≤ ystar i
      · exfalso
        obtain ⟨z, hz_bounds, hz_sum, hz_nn, hz_lt⟩ :=
          interior_nonneg_contradiction Finset.univ hm1_ge3 hk_ge2 hkm
            (fun i _ => ⟨hnn i, hbd_lt i⟩) hystar_mem.2.1
        have hz_mem : z ∈ FSet (m + 1) n := ⟨fun i => (hz_bounds i (mem_univ i)).2, hz_sum,
          fun j _ _ => hz_nn j⟩
        have hmin := hystar_min hz_mem
        rw [Set.mem_ofPred_eq] at hmin
        linarith
      · exfalso
        rw [not_forall] at hnn
        simp only [not_le] at hnn
        rcases hnn with ⟨i_neg, hy_neg⟩
        have hy_pos_all : ∀ r ≤ m, 0 < eFinset Finset.univ ystar r := by
          refine lemma1_pos Finset.univ ystar (m := m + 1) (by omega)
            (by rw [card_univ, Fintype.card_fin]; exact hmn)
            (fun i _ => hystar_mem.1 i) hystar_mem.2.1 (fun j hj1 hjm => hystar_mem.2.2 j hj1 hjm)
        have hperturb_contra : ∀ (i₁ i₂ i₃ : Fin n) (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃),
            ∀ (ds₂ ds₃ : ℝ), ∀ (r₁ r₂ r₃ : ℝ), r₁ < 1 → r₂ < 1 → r₃ < 1 →
              r₁ + r₂ + r₃ = ystar i₁ + ystar i₂ + ystar i₃ →
              r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = (ystar i₁ * ystar i₂ + ystar i₂ * ystar i₃ + ystar i₃ * ystar i₁) + ds₂ →
              r₁ * r₂ * r₃ = ystar i₁ * ystar i₂ * ystar i₃ + ds₃ →
              (∀ j, 1 ≤ j → j ≤ m →
                0 < eFinset Finset.univ ystar j +
                  ds₂ * (if j < 2 then 0 else eFinset (((Finset.univ.erase i₁).erase i₂).erase i₃) ystar (j - 2)) +
                  ds₃ * (if j < 3 then 0 else eFinset (((Finset.univ.erase i₁).erase i₂).erase i₃) ystar (j - 3))) →
              0 ≤ eFinset Finset.univ ystar (m + 1) +
                  ds₂ * (if m + 1 < 2 then 0 else eFinset (((Finset.univ.erase i₁).erase i₂).erase i₃) ystar (m + 1 - 2)) +
                  ds₃ * (if m + 1 < 3 then 0 else eFinset (((Finset.univ.erase i₁).erase i₂).erase i₃) ystar (m + 1 - 3)) →
              ds₂ * (if k < 2 then 0 else eFinset (((Finset.univ.erase i₁).erase i₂).erase i₃) ystar (k - 2)) +
                ds₃ * (if k < 3 then 0 else eFinset (((Finset.univ.erase i₁).erase i₂).erase i₃) ystar (k - 3)) < 0 →
              False := by
          intro i₁ i₂ i₃ h12 h13 h23 ds₂ ds₃ r₁ r₂ r₃ hr1 hr2 hr3 hs1 hs2 hs3 hpos_j hnonneg_m hlt_k
          let z := Function.update (Function.update (Function.update ystar i₁ r₁) i₂ r₂) i₃ r₃
          have hzi1 : z i₁ = r₁ := by
            dsimp [z]; rw [Function.update_of_ne h13, Function.update_of_ne h12, Function.update_self]
          have hzi2 : z i₂ = r₂ := by
            dsimp [z]; rw [Function.update_of_ne h23, Function.update_self]
          have hzi3 : z i₃ = r₃ := by
            dsimp [z]; rw [Function.update_self]
          have hz_other : ∀ x, x ≠ i₁ → x ≠ i₂ → x ≠ i₃ → z x = ystar x := by
            intro x h1 h2 h3
            dsimp [z]; rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
          let s' := ((Finset.univ.erase i₁).erase i₂).erase i₃
          have hs'_congr : ∀ r, eFinset s' z r = eFinset s' ystar r := fun r =>
            eFinset_congr_fun s' (fun x hx => by
              rw [mem_erase, mem_erase, mem_erase] at hx
              exact hz_other x hx.2.2.1 hx.2.1 hx.1) r
          have hdiff : ∀ j, eFinset Finset.univ z j = eFinset Finset.univ ystar j +
              ds₂ * (if j < 2 then 0 else eFinset s' ystar (j - 2)) +
              ds₃ * (if j < 3 then 0 else eFinset s' ystar (j - 3)) := by
            intro j
            rw [eFinset_erase3 Finset.univ z (mem_univ i₁) (mem_univ i₂) (mem_univ i₃) h12 h13 h23 j,
              eFinset_erase3 Finset.univ ystar (mem_univ i₁) (mem_univ i₂) (mem_univ i₃) h12 h13 h23 j]
            dsimp only [s'] at hs'_congr
            simp only [hs'_congr, hzi1, hzi2, hzi3, hs1, hs2, hs3]
            dsimp only [s']
            ring
          have hz_mem : z ∈ FSet (m + 1) n := by
            refine ⟨fun x => ?_, ?_, ?_⟩
            · by_cases hx3 : x = i₃
              · subst hx3; rw [hzi3]; exact hr3.le
              · by_cases hx2 : x = i₂
                · subst hx2; rw [hzi2]; exact hr2.le
                · by_cases hx1 : x = i₁
                  · subst hx1; rw [hzi1]; exact hr1.le
                  · rw [hz_other x hx1 hx2 hx3]; exact hystar_mem.1 x
            · rw [hdiff 1]
              simp [hystar_mem.2.1]
            · intro j hj1 hjm
              rw [hdiff j]
              by_cases hj_le : j ≤ m
              · exact (hpos_j j hj1 hj_le).le
              · have hjm1 : j = m + 1 := by omega
                rwa [hjm1]
          have hmin := hystar_min hz_mem
          rw [Set.mem_ofPred_eq] at hmin
          have hlt_z : eFinset Finset.univ z k < eFinset Finset.univ ystar k := by
            rw [hdiff k]; linarith
          linarith
        by_cases h3vals : 3 ≤ (Finset.univ.image ystar).card
        · obtain ⟨i₁, i₂, i₃, h12v, h23v⟩ := exists_three_ordered_of_card_ge_three ystar h3vals
          have h12 : i₁ ≠ i₂ := fun h => by rw [h] at h12v; linarith
          have h13 : i₁ ≠ i₃ := fun h => by rw [h] at h12v; linarith
          have h23 : i₂ ≠ i₃ := fun h => by rw [h] at h23v; linarith
          let s₁' := Finset.univ.erase i₁
          let s₂' := s₁'.erase i₂
          let s' := s₂'.erase i₃
          have hi₂' : i₂ ∈ s₁' := mem_erase.mpr ⟨h12.symm, mem_univ i₂⟩
          have hi₃' : i₃ ∈ s₂' := mem_erase.mpr ⟨h23.symm, mem_erase.mpr ⟨h13.symm, mem_univ i₃⟩⟩
          have hs1'_card : m ≤ s₁'.card := by
            rw [card_erase_of_mem (mem_univ i₁), card_univ, Fintype.card_fin]; omega
          have hs2'_card : m - 1 ≤ s₂'.card := by
            rw [card_erase_of_mem hi₂']; omega
          have hdrop1 : ∀ r ≤ m, 0 ≤ eFinset s₁' ystar r :=
            lemma2_dropping_nonneg Finset.univ ystar (mem_univ i₁) (m := m + 1)
              (by omega) (by rw [card_univ, Fintype.card_fin]; exact hmn) (fun j hj => by
                rcases Nat.eq_zero_or_pos j with rfl | hj1
                · simp
                · exact hystar_mem.2.2 j hj1 hj)
          have hdrop1_pos : ∀ r ≤ m - 1, 0 < eFinset s₁' ystar r :=
            lemma2_dropping_pos Finset.univ ystar (mem_univ i₁) (m := m)
              (by omega) (by rw [card_univ, Fintype.card_fin]; omega) (fun j hj => hy_pos_all j hj)
          have hdrop2 : ∀ r ≤ m - 1, 0 ≤ eFinset s₂' ystar r :=
            lemma2_dropping_nonneg s₁' ystar hi₂' (m := m) (by omega) hs1'_card
              (fun j hj => hdrop1 j hj)
          have hdrop2_pos : ∀ r ≤ m - 2, 0 < eFinset s₂' ystar r :=
            lemma2_dropping_pos s₁' ystar hi₂' (m := m - 1) (by omega) (by omega)
              (fun j hj => hdrop1_pos j hj)
          have hdrop3 : ∀ r ≤ m - 2, 0 ≤ eFinset s' ystar r :=
            lemma2_dropping_nonneg s₂' ystar hi₃' (m := m - 1) (by omega) hs2'_card
              (fun j hj => hdrop2 j hj)
          have hdrop3_pos_cond : ∀ (_hm3 : 3 ≤ m), ∀ r ≤ m - 3, 0 < eFinset s' ystar r :=
            fun _hm3 => lemma2_dropping_pos s₂' ystar hi₃' (m := m - 2) (by omega) (by omega)
              (fun j hj => hdrop2_pos j hj)
          by_cases hm2_pos : 0 < eFinset s' ystar (m - 2)
          · let α := eFinset s' ystar (m - 1) / eFinset s' ystar (m - 2)
            obtain ⟨ε₀, hε₀, hcubic⟩ := cubic_perturb_distinct h12v h23v (hbd_lt i₃) (-1) (-α)
            obtain ⟨ε, hε0, hε_lt, hpos_j_raw⟩ := exists_small_eps m ε₀ hε₀
              (fun j => eFinset Finset.univ ystar j)
              (fun j => -(if j < 2 then 0 else eFinset s' ystar (j - 2)) +
                α * (if j < 3 then 0 else eFinset s' ystar (j - 3)))
              (fun j _ hjm => hy_pos_all j hjm) m le_rfl
            have hpos_j : ∀ j, 1 ≤ j → j ≤ m →
                0 < eFinset Finset.univ ystar j +
                  (-ε) * (if j < 2 then 0 else eFinset s' ystar (j - 2)) +
                  (ε * α) * (if j < 3 then 0 else eFinset s' ystar (j - 3)) := by
              intro j hj1 hjm
              have h0 := hpos_j_raw j hj1 hjm
              linarith
            obtain ⟨r₁, r₂, r₃, hr12, hr23, hr3, hs1, hs2, hs3⟩ := hcubic ε hε0 hε_lt
            have hr1 : r₁ < 1 := hr12.trans (hr23.trans hr3)
            have hr2 : r₂ < 1 := hr23.trans hr3
            have hnonneg_m : 0 ≤ eFinset Finset.univ ystar (m + 1) +
                (-ε) * (if m + 1 < 2 then 0 else eFinset s' ystar (m + 1 - 2)) +
                (ε * α) * (if m + 1 < 3 then 0 else eFinset s' ystar (m + 1 - 3)) := by
              rw [if_neg (by omega), if_neg (by omega), show m + 1 - 2 = m - 1 by omega,
                show m + 1 - 3 = m - 2 by omega]
              have hα : α * eFinset s' ystar (m - 2) = eFinset s' ystar (m - 1) :=
                div_mul_cancel₀ _ hm2_pos.ne'
              have hcalc : (-ε) * eFinset s' ystar (m - 1) + (ε * α) * eFinset s' ystar (m - 2) = 0 := by
                calc (-ε) * eFinset s' ystar (m - 1) + (ε * α) * eFinset s' ystar (m - 2)
                    = (-ε) * eFinset s' ystar (m - 1) + ε * (α * eFinset s' ystar (m - 2)) := by ring
                  _ = 0 := by rw [hα]; ring
              linarith [hystar_mem.2.2 (m + 1) (by omega) le_rfl]
            have hlt_k : (-ε) * (if k < 2 then 0 else eFinset s' ystar (k - 2)) +
                (ε * α) * (if k < 3 then 0 else eFinset s' ystar (k - 3)) < 0 := by
              rw [if_neg (by omega)]
              have hpos_chain : ∀ r ≤ m + 1 - 3, 0 < eFinset s' ystar r := by
                intro r hr
                by_cases hm3 : 3 ≤ m
                · by_cases hrm : r ≤ m - 3
                  · exact hdrop3_pos_cond hm3 r hrm
                  · have hreq : r = m - 2 := by omega
                    rwa [hreq]
                · have hreq : r = 0 := by omega
                  rw [hreq, eFinset_zero]; exact zero_lt_one
              have hchain := newton_chain s' ystar (m := m + 1) (k := k) hm1_ge3 hk_ge2 hkm
                hpos_chain
              rw [show m + 1 - 3 = m - 2 by omega, show m + 1 - 2 = m - 1 by omega] at hchain
              have hlt_div : -(eFinset s' ystar (k - 2)) +
                  α * (if k < 3 then 0 else eFinset s' ystar (k - 3)) < 0 := by
                have h2 : α * (if k < 3 then 0 else eFinset s' ystar (k - 3)) < eFinset s' ystar (k - 2) := by
                  dsimp [α]
                  rw [div_mul_eq_mul_div, div_lt_iff₀ hm2_pos]
                  linarith
                linarith
              nlinarith
            exact hperturb_contra i₁ i₂ i₃ h12 h13 h23 (-ε) (ε * α) r₁ r₂ r₃ hr1 hr2 hr3
              hs1 (by rw [hs2]; ring) (by rw [hs3]; ring)
              hpos_j hnonneg_m hlt_k
          · have hm2_zero : eFinset s' ystar (m - 2) = 0 :=
              le_antisymm (not_lt.mp hm2_pos) (hdrop3 (m - 2) le_rfl)
            have hm4_ge : 4 ≤ m + 1 := by
              by_contra hlt
              have hm_eq : m = 2 := by omega
              rw [hm_eq, Nat.sub_self, eFinset_zero] at hm2_zero
              norm_num at hm2_zero
            have hm_ge3 : 3 ≤ m := by omega
            have hdrop3_pos : ∀ r ≤ m - 3, 0 < eFinset s' ystar r := hdrop3_pos_cond hm_ge3
            have hs'_card : m - 1 ≤ s'.card := by
              rw [card_erase_of_mem hi₃', card_erase_of_mem hi₂', card_erase_of_mem (mem_univ i₁),
                card_univ, Fintype.card_fin]
              omega
            have hnew_m2 := newton_ineq s' ystar (j := m - 2) (by omega) (by omega : m - 2 + 1 ≤ s'.card)
            rw [hm2_zero, sq, zero_mul, mul_zero] at hnew_m2
            have hm3_pos : 0 < eFinset s' ystar (m - 3) := hdrop3_pos (m - 3) (by omega)
            have hm1_nonpos : eFinset s' ystar (m - 1) ≤ 0 := by
              by_contra hpos_m1
              rw [not_le] at hpos_m1
              have h_eq : m - 2 - 1 = m - 3 := by omega
              have h_eq2 : m - 2 + 1 = m - 1 := by omega
              rw [h_eq, h_eq2] at hnew_m2
              have hfac1 : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) + 1 := by positivity
              have hfac2 : (0 : ℝ) < ((s'.card - (m - 2) + 1 : ℕ) : ℝ) := by positivity
              have hprod : 0 < (((m - 2 : ℕ) : ℝ) + 1) * ((s'.card - (m - 2) + 1 : ℕ) : ℝ) *
                  eFinset s' ystar (m - 3) * eFinset s' ystar (m - 1) := by positivity
              linarith
            by_cases hk_lt_m : k ≤ m - 1
            · obtain ⟨ε₀, hε₀, hcubic⟩ := cubic_perturb_distinct h12v h23v (hbd_lt i₃) (-1) 0
              obtain ⟨ε, hε0, hε_lt, hpos_j_raw⟩ := exists_small_eps m ε₀ hε₀
                (fun j => eFinset Finset.univ ystar j)
                (fun j => -(if j < 2 then 0 else eFinset s' ystar (j - 2)))
                (fun j _ hjm => hy_pos_all j hjm) m le_rfl
              have hpos_j : ∀ j, 1 ≤ j → j ≤ m →
                  0 < eFinset Finset.univ ystar j +
                    (-ε) * (if j < 2 then 0 else eFinset s' ystar (j - 2)) +
                    0 * (if j < 3 then 0 else eFinset s' ystar (j - 3)) := by
                intro j hj1 hjm
                have h0 := hpos_j_raw j hj1 hjm
                linarith
              obtain ⟨r₁, r₂, r₃, hr12, hr23, hr3, hs1, hs2, hs3⟩ := hcubic ε hε0 hε_lt
              have hr1 : r₁ < 1 := hr12.trans (hr23.trans hr3)
              have hr2 : r₂ < 1 := hr23.trans hr3
              have hnonneg_m : 0 ≤ eFinset Finset.univ ystar (m + 1) +
                  (-ε) * (if m + 1 < 2 then 0 else eFinset s' ystar (m + 1 - 2)) +
                  0 * (if m + 1 < 3 then 0 else eFinset s' ystar (m + 1 - 3)) := by
                rw [if_neg (by omega), if_neg (by omega), show m + 1 - 2 = m - 1 by omega, zero_mul, add_zero]
                nlinarith [hystar_mem.2.2 (m + 1) (by omega) le_rfl]
              have hlt_k : (-ε) * (if k < 2 then 0 else eFinset s' ystar (k - 2)) +
                  0 * (if k < 3 then 0 else eFinset s' ystar (k - 3)) < 0 := by
                rw [if_neg (by omega), zero_mul, add_zero]
                have hk2_pos : 0 < eFinset s' ystar (k - 2) := hdrop3_pos (k - 2) (by omega)
                nlinarith
              exact hperturb_contra i₁ i₂ i₃ h12 h13 h23 (-ε) 0 r₁ r₂ r₃ hr1 hr2 hr3
                hs1 (by rw [hs2]; ring) (by rw [hs3]; ring) hpos_j hnonneg_m hlt_k
            · have hk_eq_m : k = m := by omega
              obtain ⟨ε₀, hε₀, hcubic⟩ := cubic_perturb_distinct h12v h23v (hbd_lt i₃) 0 1
              obtain ⟨ε, hε0, hε_lt, hpos_j_raw⟩ := exists_small_eps m ε₀ hε₀
                (fun j => eFinset Finset.univ ystar j)
                (fun j => -(if j < 3 then 0 else eFinset s' ystar (j - 3)))
                (fun j _ hjm => hy_pos_all j hjm) m le_rfl
              have hpos_j : ∀ j, 1 ≤ j → j ≤ m →
                  0 < eFinset Finset.univ ystar j +
                    0 * (if j < 2 then 0 else eFinset s' ystar (j - 2)) +
                    (-ε) * (if j < 3 then 0 else eFinset s' ystar (j - 3)) := by
                intro j hj1 hjm
                have h0 := hpos_j_raw j hj1 hjm
                linarith
              obtain ⟨r₁, r₂, r₃, hr12, hr23, hr3, hs1, hs2, hs3⟩ := hcubic ε hε0 hε_lt
              have hr1 : r₁ < 1 := hr12.trans (hr23.trans hr3)
              have hr2 : r₂ < 1 := hr23.trans hr3
              have hnonneg_m : 0 ≤ eFinset Finset.univ ystar (m + 1) +
                  0 * (if m + 1 < 2 then 0 else eFinset s' ystar (m + 1 - 2)) +
                  (-ε) * (if m + 1 < 3 then 0 else eFinset s' ystar (m + 1 - 3)) := by
                rw [if_neg (by omega), if_neg (by omega), show m + 1 - 3 = m - 2 by omega,
                  hm2_zero, mul_zero, zero_mul, add_zero, add_zero]
                exact hystar_mem.2.2 (m + 1) (by omega) le_rfl
              have hlt_k : 0 * (if k < 2 then 0 else eFinset s' ystar (k - 2)) +
                  (-ε) * (if k < 3 then 0 else eFinset s' ystar (k - 3)) < 0 := by
                rw [hk_eq_m, if_neg (by omega), if_neg (by omega), zero_mul, zero_add]
                exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε0) hm3_pos
              exact hperturb_contra i₁ i₂ i₃ h12 h13 h23 0 (-ε) r₁ r₂ r₃ hr1 hr2 hr3
                hs1 (by rw [hs2]; ring) (by rw [hs3]; ring) hpos_j hnonneg_m hlt_k
        · push Not at h3vals
          let b := ystar i_neg
          have hb_neg : b < 0 := hy_neg
          have hex_pos : ∃ i_pos : Fin n, 0 < ystar i_pos := by
            by_contra hall
            push Not at hall
            have hle0 : eFinset Finset.univ ystar 1 ≤ 0 := by
              rw [eFinset_one]
              exact sum_nonpos fun i _ => hall i
            have he1_eq := hystar_mem.2.1
            rw [Nat.cast_add, Nat.cast_one] at he1_eq
            have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
            linarith
          rcases hex_pos with ⟨i_pos, ha_pos⟩
          let a := ystar i_pos
          have ha1 : a < 1 := hbd_lt i_pos
          have hba : b < a := hb_neg.trans ha_pos
          have hab_only : ∀ i : Fin n, ystar i = a ∨ ystar i = b := by
            intro i
            by_contra hnot
            push Not at hnot
            have hsub : {ystar i, a, b} ⊆ Finset.univ.image ystar := by
              intro v hv
              simp only [mem_insert, mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)
            have h3 : ({ystar i, a, b} : Finset ℝ).card = 3 := by
              rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
              · exact mem_singleton.not.mpr hba.ne'
              · simp [hnot.1, hnot.2]
            have := card_le_card hsub
            omega
          let P := Finset.univ.filter (fun i : Fin n => ystar i = a)
          let Q := Finset.univ.filter (fun i : Fin n => ystar i = b)
          have hPQ_disj : Disjoint P Q := by
            rw [disjoint_left]
            intro i hiP hiQ
            have h1 := (mem_filter.mp hiP).2
            have h2 := (mem_filter.mp hiQ).2
            linarith
          have hPQ_union : P ∪ Q = Finset.univ := by
            ext i
            rw [mem_union, mem_filter, mem_filter]
            simp only [mem_univ, true_and, iff_true]
            exact hab_only i
          have hsum_ab : (P.card : ℝ) * a + (Q.card : ℝ) * b = (m : ℝ) := by
            have he1 := hystar_mem.2.1
            rw [eFinset_one, ← hPQ_union, sum_union hPQ_disj, Nat.cast_add, Nat.cast_one] at he1
            have hP_sum : ∑ i ∈ P, ystar i = (P.card : ℝ) * a := by
              calc ∑ i ∈ P, ystar i = ∑ _i ∈ P, a := sum_congr rfl fun i hi => (mem_filter.mp hi).2
                _ = (P.card : ℝ) * a := by simp
            have hQ_sum : ∑ i ∈ Q, ystar i = (Q.card : ℝ) * b := by
              calc ∑ i ∈ Q, ystar i = ∑ _i ∈ Q, b := sum_congr rfl fun i hi => (mem_filter.mp hi).2
                _ = (Q.card : ℝ) * b := by simp
            rw [hP_sum, hQ_sum] at he1
            linarith
          have hQ_pos : 1 ≤ Q.card := card_pos.mpr ⟨i_neg, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
          have hP_ge : m + 1 ≤ P.card := by
            have hQb_neg : (Q.card : ℝ) * b < 0 := by
              have : (0 : ℝ) < Q.card := Nat.cast_pos.mpr hQ_pos
              nlinarith
            have hPa : (m : ℝ) < (P.card : ℝ) * a := by linarith
            have hP_gt : (m : ℝ) < (P.card : ℝ) := by nlinarith
            have : m < P.card := by exact_mod_cast hP_gt
            omega
          obtain ⟨i₁, hi₁P⟩ := card_pos.mp (by omega : 0 < P.card)
          have hP_erase : 2 ≤ (P.erase i₁).card := by rw [card_erase_of_mem hi₁P]; omega
          obtain ⟨i₂, hi₂P'⟩ := card_pos.mp (by omega : 0 < (P.erase i₁).card)
          have hi₂P : i₂ ∈ P := erase_subset _ _ hi₂P'
          have h12 : i₁ ≠ i₂ := (mem_erase.mp hi₂P').1.symm
          let i₃ := i_neg
          have hi₃Q : i₃ ∈ Q := mem_filter.mpr ⟨mem_univ _, rfl⟩
          have h13 : i₁ ≠ i₃ := fun h => by rw [h] at hi₁P; exact disjoint_left.mp hPQ_disj hi₁P hi₃Q
          have h23 : i₂ ≠ i₃ := fun h => by rw [h] at hi₂P; exact disjoint_left.mp hPQ_disj hi₂P hi₃Q
          let s₁' := Finset.univ.erase i₃
          let s₂' := s₁'.erase i₁
          let s' := s₂'.erase i₂
          have hi₁' : i₁ ∈ s₁' := mem_erase.mpr ⟨h13, mem_univ i₁⟩
          have hi₂'' : i₂ ∈ s₂' := mem_erase.mpr ⟨h12.symm, mem_erase.mpr ⟨h23, mem_univ i₂⟩⟩
          have hs1'_card : m + 1 ≤ s₁'.card := by
            rw [card_erase_of_mem (mem_univ i₃), card_univ, Fintype.card_fin]; omega
          have hs2'_card : m ≤ s₂'.card := by
            rw [card_erase_of_mem hi₁']; omega
          have hdrop1_pos : ∀ r ≤ m + 1, 0 < eFinset s₁' ystar r :=
            lemma2_dropping_neg Finset.univ ystar (mem_univ i₃) hy_neg
              (fun j hj => hy_pos_all j (by omega)) (hystar_mem.2.2 (m + 1) (by omega) le_rfl)
          have hdrop2_pos : ∀ r ≤ m, 0 < eFinset s₂' ystar r :=
            lemma2_dropping_pos s₁' ystar hi₁' (m := m + 1) (by omega) hs1'_card
              (fun j hj => hdrop1_pos j hj)
          have hdrop3_pos : ∀ r ≤ m - 1, 0 < eFinset s' ystar r :=
            lemma2_dropping_pos s₂' ystar hi₂'' (m := m) (by omega) hs2'_card
              (fun j hj => hdrop2_pos j hj)
          have hm2_pos : 0 < eFinset s' ystar (m - 2) := hdrop3_pos (m - 2) (by omega)
          have hm1_pos : 0 < eFinset s' ystar (m - 1) := hdrop3_pos (m - 1) le_rfl
          let α := eFinset s' ystar (m - 1) / eFinset s' ystar (m - 2)
          have hα_pos : 0 < α := div_pos hm1_pos hm2_pos
          have haα_pos : 0 < a + α := by linarith
          obtain ⟨ε₀, hε₀, hcubic⟩ := cubic_perturb_double hba ha1 haα_pos
          obtain ⟨ε, hε0, hε_lt, hpos_j_raw⟩ := exists_small_eps m ε₀ hε₀
            (fun j => eFinset Finset.univ ystar j)
            (fun j => -(if j < 2 then 0 else eFinset s' ystar (j - 2)) +
              α * (if j < 3 then 0 else eFinset s' ystar (j - 3)))
            (fun j _ hjm => hy_pos_all j hjm) m le_rfl
          obtain ⟨r₁, r₂, r₃, hr12, hr23, hr3, hs1, hs2, hs3⟩ := hcubic ε hε0 hε_lt
          have hr1 : r₁ < 1 := hr12.trans (hr23.trans hr3)
          have hr2 : r₂ < 1 := hr23.trans hr3
          let s'' := ((Finset.univ.erase i₁).erase i₂).erase i₃
          have hs'_eq : s' = s'' := erase3_perm Finset.univ i₁ i₂ i₃
          have hpos_j : ∀ j, 1 ≤ j → j ≤ m →
              0 < eFinset Finset.univ ystar j +
                (-ε) * (if j < 2 then 0 else eFinset s'' ystar (j - 2)) +
                (ε * α) * (if j < 3 then 0 else eFinset s'' ystar (j - 3)) := by
            intro j hj1 hjm
            rw [← hs'_eq]
            have h0 := hpos_j_raw j hj1 hjm
            linarith
          have hnonneg_m : 0 ≤ eFinset Finset.univ ystar (m + 1) +
              (-ε) * (if m + 1 < 2 then 0 else eFinset s'' ystar (m + 1 - 2)) +
              (ε * α) * (if m + 1 < 3 then 0 else eFinset s'' ystar (m + 1 - 3)) := by
            rw [← hs'_eq, if_neg (by omega), if_neg (by omega),
              show m + 1 - 2 = m - 1 by omega, show m + 1 - 3 = m - 2 by omega]
            have hα : α * eFinset s' ystar (m - 2) = eFinset s' ystar (m - 1) :=
              div_mul_cancel₀ _ hm2_pos.ne'
            have hcalc : (-ε) * eFinset s' ystar (m - 1) + (ε * α) * eFinset s' ystar (m - 2) = 0 := by
              calc (-ε) * eFinset s' ystar (m - 1) + (ε * α) * eFinset s' ystar (m - 2)
                  = (-ε) * eFinset s' ystar (m - 1) + ε * (α * eFinset s' ystar (m - 2)) := by ring
                _ = 0 := by rw [hα]; ring
            linarith [hystar_mem.2.2 (m + 1) (by omega) le_rfl]
          have hlt_k : (-ε) * (if k < 2 then 0 else eFinset s'' ystar (k - 2)) +
              (ε * α) * (if k < 3 then 0 else eFinset s'' ystar (k - 3)) < 0 := by
            rw [← hs'_eq, if_neg (by omega)]
            have hchain := newton_chain s' ystar (m := m + 1) (k := k) hm1_ge3 hk_ge2 hkm
              (fun r hr => hdrop3_pos r (by omega))
            rw [show m + 1 - 3 = m - 2 by omega, show m + 1 - 2 = m - 1 by omega] at hchain
            have hlt_div : -(eFinset s' ystar (k - 2)) +
                α * (if k < 3 then 0 else eFinset s' ystar (k - 3)) < 0 := by
              have h2 : α * (if k < 3 then 0 else eFinset s' ystar (k - 3)) < eFinset s' ystar (k - 2) := by
                dsimp [α]; rw [div_mul_eq_mul_div, div_lt_iff₀ hm2_pos]; linarith
              linarith
            nlinarith
          have hyi1_eq : ystar i₁ = a := (mem_filter.mp hi₁P).2
          have hyi2_eq : ystar i₂ = a := (mem_filter.mp hi₂P).2
          have hyi3_eq : ystar i₃ = b := rfl
          exact hperturb_contra i₁ i₂ i₃ h12 h13 h23 (-ε) (ε * α) r₁ r₂ r₃ hr1 hr2 hr3
            (by rw [hyi1_eq, hyi2_eq, hyi3_eq]; exact hs1)
            (by rw [hyi1_eq, hyi2_eq, hyi3_eq, hs2]; ring)
            (by rw [hyi1_eq, hyi2_eq, hyi3_eq, hs3])
            hpos_j hnonneg_m hlt_k

end MO476077

theorem OMA.solution : type_of% @OMA.S_mo_476077.main := by
  intro m n x hm hmn hle he1 hge k hk1 hkm
  change MO476077.eFinset Finset.univ x 1 = 1 at he1
  change ∀ k, 1 ≤ k → k ≤ m → 0 ≤ MO476077.eFinset Finset.univ x k at hge
  change ((m - 1).choose k : ℝ) / ((m : ℝ) - 1) ^ k ≤ MO476077.eFinset Finset.univ x k
  have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let y : Fin n → ℝ := fun j => ((m : ℝ) - 1) * x j
  have hy_mem : y ∈ MO476077.FSet m n := by
    refine ⟨fun j => ?_, ?_, ?_⟩
    · dsimp [y]
      have := mul_le_mul_of_nonneg_left (hle j) hm_sub_pos.le
      rwa [mul_one_div_cancel hm_sub_pos.ne'] at this
    · rw [MO476077.eFinset_smul, pow_one, he1, mul_one]
    · intro j hj1 hjm
      rw [MO476077.eFinset_smul]
      exact mul_nonneg (pow_nonneg hm_sub_pos.le j) (hge j hj1 hjm)
  have hscaled := MO476077.main_scaled m hm n hmn y hy_mem k hk1 hkm
  rw [MO476077.eFinset_smul] at hscaled
  rw [div_le_iff₀ (pow_pos hm_sub_pos k)]
  linarith
