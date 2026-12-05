import OMAStatements.S_mo_302318

open Finset OMA.S_mo_302318
namespace Mo302318

def sign (b : Bool) : ℤ := if b then -1 else 1

def rowSign {n : ℕ} (a : Slot n → Bool) (m : Row n) : ℤ :=
  ∏ u ∈ support m, sign (a u)

lemma rowSign_parts {n : ℕ} (a : Slot n → Bool) (m : Row n) :
    rowSign a m = ∏ i : Fin n, if m i = 0 then 1 else sign (a (i, m i)) := by
  classical
  unfold rowSign OMA.S_mo_302318.support
  rw [prod_image, prod_filter]
  · apply prod_congr rfl
    intro i _
    by_cases h : m i = 0 <;> simp [h]
  · intro i _ j _ hij
    exact congrArg Prod.fst hij

def restrictSigns (n : ℕ) (e : ℕ → ℕ → Bool) (u : Slot n) : Bool :=
  e (u.1.val + 1) u.2.val

def extendSigns {n : ℕ} (a : Slot n → Bool) (k j : ℕ) : Bool :=
  if hk : k - 1 < n then
    if hj : j < n + 1 then a (⟨k - 1, hk⟩, ⟨j, hj⟩) else false
  else false

lemma restrict_extend {n : ℕ} (a : Slot n → Bool) :
    restrictSigns n (extendSigns a) = a := by
  funext ⟨i, j⟩
  simp [restrictSigns, extendSigns, i.isLt, j.isLt]

lemma factor_at_multiple (e : ℕ → ℕ → Bool) {k : ℕ} (hk : 0 < k) (j : ℕ) :
    PowerSeries.coeff (k * j) (signedFactor e k) = if j = 0 then 1 else sign (e k j) := by
  rw [signedFactor, PowerSeries.coeff_mk]
  by_cases hj : j = 0
  · simp [hj]
  · simp [hj, hk.ne', Nat.mul_div_cancel_left _ hk, sign]

lemma coeff_stable (e : ℕ → ℕ → Bool) {n N : ℕ} (h : n ≤ N) :
    coefficient N n e = coefficient n n e := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N h ih =>
    rw [← ih]
    unfold coefficient
    rw [Fin.prod_univ_castSucc, PowerSeries.coeff_mul]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_eq_single_of_mem (n, 0) (by simp)]
    · simp [signedFactor]
    · intro p hp hne
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hp0 : 0 < p.2 := by
        by_contra! hh
        have h0 : p.2 = 0 := by omega
        exact hne (Prod.ext (by omega) h0)
      have hnd : ¬ N + 1 ∣ p.2 := fun hd => by
        have := Nat.le_of_dvd hp0 hd
        omega
      simp [signedFactor, hp0.ne', hnd]

-- Divisible exponent vectors correspond bijectively to multiplicity rows.
lemma coeff_rows (n : ℕ) (e : ℕ → ℕ → Bool) :
    coefficient n n e = ∑ m ∈ partitions n, rowSign (restrictSigns n e) m := by
  classical
  unfold coefficient
  rw [PowerSeries.coeff_prod]
  let t := finsuppAntidiag (univ : Finset (Fin n)) n
  let ok (d : Fin n →₀ ℕ) := ∀ i : Fin n, i.val + 1 ∣ d i
  let F (d : Fin n →₀ ℕ) : ℤ :=
    ∏ i : Fin n, PowerSeries.coeff (d i) (signedFactor e (i.val + 1))
  change ∑ d ∈ t, F d = _
  rw [← sum_filter_of_ne (p := ok)]
  · symm
    let exps (m : Row n) : Fin n →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun i => (i.val + 1) * (m i).val
    have he (m : Row n) (i : Fin n) : exps m i = (i.val + 1) * (m i).val := by
      simp [exps]
    refine sum_bij (fun m _ => exps m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [partitions, mem_filter, mem_univ, true_and] at hm
      simp [t, ok, he, hm]
    · intro m _ m' _ h
      funext i
      have hi := DFunLike.congr_fun h i
      rw [he, he] at hi
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) hi)
    · intro d hd
      have hsum : ∑ i : Fin n, d i = n := (mem_finsuppAntidiag.mp (mem_filter.mp hd).1).1
      have hdvd := (mem_filter.mp hd).2
      have hlt (i : Fin n) : d i / (i.val + 1) < n + 1 := by
        have hle : d i ≤ n := calc
          d i ≤ ∑ j : Fin n, d j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
          _ = n := hsum
        exact Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans hle)
      let m : Row n := fun i => ⟨d i / (i.val + 1), hlt i⟩
      have hm (i : Fin n) : (i.val + 1) * (m i).val = d i := by
        exact Nat.mul_div_cancel' (hdvd i)
      refine ⟨m, ?_, ?_⟩
      · simpa [partitions, hm] using hsum
      · ext i
        rw [he, hm]
    · intro m _
      rw [rowSign_parts]
      apply prod_congr rfl
      intro i _
      change (if m i = 0 then 1 else sign (e (i.val + 1) (m i).val)) =
        PowerSeries.coeff (exps m i) (signedFactor e (i.val + 1))
      rw [he, factor_at_multiple e (Nat.succ_pos _)]
      simp only [Fin.val_eq_zero_iff]
  · intro d _ hF i
    by_contra hn
    have h0 : d i ≠ 0 := fun hh => hn (hh ▸ dvd_zero _)
    apply hF
    exact prod_eq_zero (mem_univ i) (by simp [signedFactor, h0, hn])

open Polynomial

lemma rowSign_cases {n : ℕ} (a : Slot n → Bool) (m : Row n) :
    rowSign a m = 1 ∨ rowSign a m = -1 := by
  unfold rowSign
  apply Finset.prod_induction (p := fun z : ℤ => z = 1 ∨ z = -1)
  · intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
  · exact Or.inl rfl
  · intro u _
    cases a u <;> simp [sign]

def negCount {n : ℕ} (a : Slot n → Bool) : ℕ :=
  ((partitions n).filter fun m => rowSign a m = -1).card

lemma sum_rowSign {n : ℕ} (a : Slot n → Bool) :
    (∑ m ∈ partitions n, rowSign a m) = ((partitions n).card : ℤ) - 2 * (negCount a : ℤ) := by
  have h (m : Row n) : rowSign a m = 1 - 2 * (if rowSign a m = -1 then 1 else 0) := by
    rcases rowSign_cases a m with hh | hh <;> norm_num [hh]
  calc
    _ = ∑ m ∈ partitions n, (1 - 2 * (if rowSign a m = -1 then 1 else 0)) :=
      sum_congr rfl fun m _ => h m
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one, negCount]

lemma swap_sign_products {n : ℕ} (a : Slot n → Bool) (t : Finset (Row n)) :
    (∏ m ∈ t, rowSign a m) =
      ∏ u : Slot n, sign (a u) ^ (t.filter fun m => u ∈ OMA.S_mo_302318.support m).card := by
  classical
  calc
    _ = ∏ m ∈ t, ∏ u : Slot n, if u ∈ OMA.S_mo_302318.support m then sign (a u) else 1 := by
      apply prod_congr rfl
      intro m _
      rw [rowSign, ← prod_filter]
      simp
    _ = _ := by
      rw [Finset.prod_comm]
      refine prod_congr rfl fun u _ => ?_
      rw [← prod_filter, prod_const]

lemma sum_bool_sign_pow (k : ℕ) :
    (∑ b : Bool, sign b ^ k) = if Even k then (2 : ℤ) else 0 := by
  have h : (univ : Finset Bool) = {false, true} := by ext b; cases b <;> simp
  rw [h, sum_insert (by simp), sum_singleton]
  simp only [sign, Bool.false_eq_true, if_false, one_pow, if_true]
  by_cases he : Even k
  · norm_num [he, he.neg_one_pow]
  · norm_num [he, (Nat.not_even_iff_odd.mp he).neg_one_pow]

-- At each slot, summing the two signs keeps exactly the even occurrences.
open scoped Classical in
lemma orthogonal {n : ℕ} (t : Finset (Row n)) :
    (∑ a : Slot n → Bool, ∏ m ∈ t, rowSign a m) =
      if balanced t then (2 : ℤ) ^ Fintype.card (Slot n) else 0 := by
  classical
  simp_rw [swap_sign_products]
  rw [← Fintype.prod_sum (fun (u : Slot n) (b : Bool) =>
    sign b ^ (t.filter fun m => u ∈ OMA.S_mo_302318.support m).card)]
  simp_rw [sum_bool_sign_pow]
  by_cases h : balanced t
  · rw [if_pos h]
    calc
      _ = ∏ _ : Slot n, (2 : ℤ) := prod_congr rfl fun u _ => if_pos (h u)
      _ = _ := by simp
  · rw [if_neg h]
    obtain ⟨u, hu⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ u) (if_neg hu)

lemma row_polynomial {n : ℕ} (a : Slot n → Bool) (m : Row n) :
    (1 + X) + C (rowSign a m) * (1 - X) =
      C (2 : ℤ) * X ^ (if rowSign a m = -1 then 1 else 0) := by
  rcases rowSign_cases a m with h | h <;> norm_num [h] <;> ring

-- Each factor contributes a power of X exactly when the row has negative sign.
lemma distribution (n : ℕ) :
    (∑ a : Slot n → Bool, C ((2 : ℤ) ^ (partitions n).card) * X ^ negCount a) =
      C ((2 : ℤ) ^ Fintype.card (Slot n)) * enumerator n := by
  classical
  let p := partitions n
  let P : ℤ[X] := 1 + X
  let Q : ℤ[X] := 1 - X
  have h (a : Slot n → Bool) :
      (∏ m ∈ p, (P + C (rowSign a m) * Q)) = C ((2 : ℤ) ^ p.card) * X ^ negCount a := by
    dsimp only [P, Q]
    simp_rw [row_polynomial]
    rw [prod_mul_distrib, prod_const, ← map_pow, prod_pow_eq_pow_sum, sum_boole]
    rfl
  calc
    _ = ∑ a : Slot n → Bool, ∏ m ∈ p, (P + C (rowSign a m) * Q) :=
      sum_congr rfl fun a _ => (h a).symm
    _ = ∑ t ∈ p.powerset, ∑ a : Slot n → Bool,
        C (∏ m ∈ t, rowSign a m) * (Q ^ t.card * P ^ (p \ t).card) := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      calc
        _ = ∏ m ∈ p, (C (rowSign a m) * Q + P) := by simp only [add_comm P]
        _ = _ := by
          simpa only [prod_mul_distrib, prod_const, ← map_prod, mul_assoc] using
            (Finset.prod_add (fun m => C (rowSign a m) * Q) (fun _ => P) p)
    _ = _ := by
      unfold enumerator
      rw [mul_sum]
      refine sum_congr rfl fun t hm => ?_
      rw [card_sdiff_of_subset (mem_powerset.mp hm), ← sum_mul, ← map_sum, orthogonal]
      by_cases hb : balanced t <;> simp [hb, P, Q, mul_comm]

lemma maximum_degree (n : ℕ) :
    ∃ a : Slot n → Bool, negCount a = (enumerator n).natDegree ∧
      ∀ b : Slot n → Bool, negCount b ≤ (enumerator n).natDegree := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (univ : Finset (Slot n → Bool)) negCount univ_nonempty
  have ham (b : Slot n → Bool) : negCount b ≤ negCount a := ha b (mem_univ b)
  let c := (2 : ℤ) ^ (partitions n).card
  let d := (2 : ℤ) ^ Fintype.card (Slot n)
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hcoeff (k : ℕ) : d * (enumerator n).coeff k =
      ∑ b : Slot n → Bool, if k = negCount b then c else 0 := by
    have h := congrArg (fun p : ℤ[X] => p.coeff k) (distribution n)
    rw [coeff_C_mul] at h
    rw [finsetSum_coeff] at h
    simp only [coeff_C_mul_X_pow] at h
    exact h.symm
  have hdeg : (enumerator n).natDegree = negCount a := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      have h := hcoeff k
      have hz : (∑ b : Slot n → Bool, if k = negCount b then c else 0) = 0 := by
        apply sum_eq_zero
        intro b _
        exact if_neg (by have := ham b; omega)
      exact (mul_eq_zero.mp (h.trans hz)).resolve_left hd
    · intro hz
      have hpos : 0 < ∑ b : Slot n → Bool, if negCount a = negCount b then c else 0 := by
        apply lt_of_lt_of_le hc
        simpa using (single_le_sum
          (f := fun b : Slot n → Bool => if negCount a = negCount b then c else 0)
          (fun b _ => by split <;> omega) (mem_univ a))
      have hz' := hcoeff (negCount a)
      rw [hz, mul_zero] at hz'
      omega
  exact ⟨a, hdeg.symm, fun b => hdeg.symm ▸ ham b⟩

lemma minimum_isLeast (n N : ℕ) (hN : n ≤ N) :
    IsLeast {z : ℤ | ∃ e : ℕ → ℕ → Bool, coefficient N n e = z} (minimumFormula n) := by
  obtain ⟨a, ha, hamax⟩ := maximum_degree n
  constructor
  · refine ⟨extendSigns a, ?_⟩
    rw [coeff_stable _ hN, coeff_rows, restrict_extend, sum_rowSign, ha, minimumFormula]
  · intro z hz
    obtain ⟨e, rfl⟩ := hz
    rw [coeff_stable _ hN, coeff_rows, sum_rowSign, minimumFormula]
    have h := hamax (restrictSigns n e)
    omega

lemma rowSign_odd {n : ℕ} (hn : Odd n) (m : Row n) (hm : m ∈ partitions n) :
    rowSign (fun u => decide (Odd ((u.1.val + 1) * u.2.val))) m = -1 := by
  have hs : (∑ i : Fin n, (i.val + 1) * (m i).val) = n := by
    simpa [partitions] using hm
  rw [rowSign_parts]
  calc
    _ = ∏ i : Fin n, (-1 : ℤ) ^ ((i.val + 1) * (m i).val) := by
      apply prod_congr rfl
      intro i _
      by_cases h : m i = 0
      · simp [h]
      · rw [if_neg h]
        simp only [sign, decide_eq_true_eq, neg_one_pow_eq_ite]
        by_cases he : Even ((i.val + 1) * (m i).val)
        · simp [he, Nat.not_odd_iff_even.mpr he]
        · simp [he, Nat.not_even_iff_odd.mp he]
    _ = (-1 : ℤ) ^ n := by rw [prod_pow_eq_pow_sum, hs]
    _ = -1 := hn.neg_one_pow

end Mo302318

open Mo302318

theorem OMA.solution : type_of% @OMA.S_mo_302318.main := by
  intro n
  refine ⟨minimum_isLeast n, ?_⟩
  intro hn
  let a : Slot n → Bool := fun u => decide (Odd ((u.1.val + 1) * u.2.val))
  have ha (m : Row n) (hm : m ∈ partitions n) : rowSign a m = -1 := rowSign_odd hn m hm
  have hncount : negCount a = (partitions n).card := by
    unfold negCount
    rw [filter_true_of_mem ha]
  obtain ⟨b, hb, hmax⟩ := maximum_degree n
  have hupper : negCount b ≤ (partitions n).card := card_filter_le _ _
  have hlower := hmax a
  rw [hncount] at hlower
  have heq : (enumerator n).natDegree = (partitions n).card := le_antisymm (hb ▸ hupper) hlower
  rw [minimumFormula, heq]
  ring
