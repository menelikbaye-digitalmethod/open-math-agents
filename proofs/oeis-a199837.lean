import OMAStatements.S_oeis_a199837

namespace OMA.S_oeis_a199837

open PowerSeries

section ZeroSum

open PowerSeries

/-! ### Weighted chains -/

/-- Continuations of v of length L with R between consecutive entries, each entry u weighted by
f u. -/
def wch {α M : Type*} [CommSemiring M] (s : Finset α) (R : α → α → Prop) [DecidableRel R]
    (f : α → M) : ℕ → α → M
  | 0, _ => 1
  | L + 1, v => ∑ u ∈ s.filter (R v ·), f u * wch s R f L u

lemma sum_piFinset_cons {α M : Type*} [DecidableEq α] [AddCommMonoid M] (s : Finset α) {L : ℕ}
    (P : (Fin (L + 1) → α) → Prop) [DecidablePred P] (F : (Fin (L + 1) → α) → M) :
    ∑ x ∈ (Fintype.piFinset fun _ : Fin (L + 1) => s).filter P, F x =
      ∑ v ∈ s, ∑ y ∈ (Fintype.piFinset fun _ : Fin L => s).filter (fun y => P (Fin.cons v y)),
        F (Fin.cons v y) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin (L + 1) → α => x 0) (t := s)
    (fun x hx => by
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at hx
      exact hx.1 0)]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  symm
  apply Finset.sum_nbij' (fun y => (Fin.cons v y : Fin (L + 1) → α)) (fun x => Fin.tail x)
  · intro y hy
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hy ⊢
    refine ⟨⟨fun i => ?_, hy.2⟩, by simp⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hv
    · simpa using hy.1 j
  · intro x hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hx ⊢
    obtain ⟨⟨hmem, hp⟩, h0⟩ := hx
    refine ⟨fun i => hmem i.succ, ?_⟩
    rw [← h0, Fin.cons_self_tail]
    exact hp
  · intro y _
    simp
  · intro x hx
    simp only [Finset.mem_filter] at hx
    show Fin.cons v (Fin.tail x) = x
    rw [← hx.2, Fin.cons_self_tail]
  · intro y _
    rfl

lemma chain_cons' {α : Type*} (R : α → α → Prop) {L : ℕ} (v : α) (y : Fin (L + 1) → α) :
    (∀ i : Fin (L + 1), R ((Fin.cons v y : Fin (L + 2) → α) i.castSucc)
      ((Fin.cons v y : Fin (L + 2) → α) i.succ)) ↔
      R v (y 0) ∧ ∀ i : Fin L, R (y i.castSucc) (y i.succ) := by
  rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one,
    Fin.castSucc_succ, Fin.cons_succ]

lemma prod_cons {α M : Type*} [CommMonoid M] (f : α → M) {L : ℕ} (v : α) (y : Fin L → α) :
    ∏ i, f ((Fin.cons v y : Fin (L + 1) → α) i) = f v * ∏ i, f (y i) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma wsum_from {α M : Type*} [DecidableEq α] [CommSemiring M] (s : Finset α)
    (R : α → α → Prop) [DecidableRel R] (f : α → M) :
    ∀ (L : ℕ) (v : α), ∑ y ∈ (Fintype.piFinset fun _ : Fin L => s).filter
      (fun y => ∀ i : Fin L, R ((Fin.cons v y : Fin (L + 1) → α) i.castSucc)
        ((Fin.cons v y : Fin (L + 1) → α) i.succ)), ∏ i, f (y i) = wch s R f L v
  | 0, v => by
    rw [wch]
    have hu : (Fintype.piFinset fun _ : Fin 0 => s) = {Fin.elim0} := by
      ext g
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [hu, Finset.filter_singleton]
    simp
  | L + 1, v => by
    conv_rhs => rw [wch, Finset.sum_filter]
    rw [sum_piFinset_cons]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.filter_congr (fun z _ => chain_cons' R v (Fin.cons w z))]
    simp only [Fin.cons_zero]
    rw [Finset.sum_congr rfl (fun z _ => prod_cons f w z)]
    by_cases hw : R v w
    · rw [if_pos hw, ← wsum_from s R f L w, Finset.mul_sum]
      refine Finset.sum_congr ?_ (fun z _ => rfl)
      ext z
      simp only [Finset.mem_filter, hw, true_and]
    · rw [if_neg hw]
      exact Finset.sum_eq_zero (fun z hz => by
        simp only [Finset.mem_filter] at hz
        exact absurd hz.2.1 hw)

/-- Weighted arrays with R between consecutive entries, through wch. -/
theorem wsum_chain {α M : Type*} [DecidableEq α] [CommSemiring M] (s : Finset α)
    (R : α → α → Prop) [DecidableRel R] (f : α → M) (L : ℕ) :
    ∑ x ∈ (Fintype.piFinset fun _ : Fin (L + 1) => s).filter
      (fun x => ∀ i : Fin L, R (x i.castSucc) (x i.succ)), ∏ i, f (x i) =
        ∑ v ∈ s, f v * wch s R f L v := by
  rw [sum_piFinset_cons]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.sum_congr rfl (fun y _ => prod_cons f v y), ← Finset.mul_sum, wsum_from]

/-! ### Classes: zero, positive, negative -/

/-! ### Counts as coefficients -/

lemma card_coeff {ι : Type*} [Fintype ι] (S : Finset (ι → ℤ)) (w : ℤ → ℕ) (m : ℕ) :
    ((S.filter (fun x => ∑ i, w (x i) = m)).card : ℤ) =
      coeff m (∑ x ∈ S, ∏ i, (X : ℤ⟦X⟧) ^ w (x i)) := by
  rw [Finset.card_filter, map_sum]
  push_cast
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.prod_pow_eq_pow_sum, coeff_X_pow]
  exact if_congr eq_comm rfl rfl

lemma zsum_iff {K n : ℕ} (x : Fin K → ℤ) (hx : ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n) :
    ∑ i, x i = 0 ↔ ∑ i, (x i + n).toNat = K * n := by
  have h : ((∑ i, (x i + n).toNat : ℕ) : ℤ) = ∑ i, x i + K * n := by
    push_cast
    rw [Finset.sum_congr rfl (fun i _ => Int.toNat_of_nonneg (by linarith [(hx i).1])),
      Finset.sum_add_distrib]
    simp
  omega

/-- The generating polynomial of 0..n-1. -/
noncomputable def Pn (n : ℕ) : ℤ⟦X⟧ := ∑ j ∈ Finset.range n, X ^ j

/-! ### The coefficients -/

lemma coeff_Pn_pow (d n S : ℕ) :
    coeff S (Pn n ^ (d + 1)) = ∑ t ∈ Finset.range (d + 1 + 1), (-1) ^ t * ((d + 1).choose t : ℤ) *
      (if t * n ≤ S then ((d + (S - t * n)).choose d : ℤ) else 0) := by
  have hP : (1 - X) * Pn n = 1 - X ^ n := by
    unfold Pn
    exact mul_neg_geom_sum X n
  have hG := mk_add_choose_mul_one_sub_pow_eq_one ℤ d
  have key : Pn n ^ (d + 1) =
      (mk fun k => ((d + k).choose d : ℤ)) * (1 - X ^ n) ^ (d + 1) := by
    rw [← hP, mul_pow, ← mul_assoc, hG, one_mul]
  have hb : (1 - X ^ n : ℤ⟦X⟧) ^ (d + 1) =
      ∑ t ∈ Finset.range (d + 1 + 1), C ((-1) ^ t * ((d + 1).choose t : ℤ)) * X ^ (t * n) := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [one_pow, mul_one, neg_pow, ← pow_mul, mul_comm n t, map_mul, map_pow, map_neg, map_one,
      map_natCast]
    ring
  rw [key, hb, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [show (mk fun k => ((d + k).choose d : ℤ)) * (C ((-1) ^ t * ((d + 1).choose t : ℤ)) *
      X ^ (t * n)) = C ((-1) ^ t * ((d + 1).choose t : ℤ)) *
        (X ^ (t * n) * mk fun k => ((d + k).choose d : ℤ)) by ring,
    coeff_C_mul, coeff_X_pow_mul', coeff_mk]

lemma choose_mul_factorial (N : ℕ) : ∀ k : ℕ,
    (N.choose k : ℚ) * k.factorial = ∏ i ∈ Finset.range k, ((N : ℚ) - i)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.prod_range_succ, ← choose_mul_factorial N k, Nat.factorial_succ]
    rcases Nat.lt_or_ge N k with hk | hk
    · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · have h := Nat.choose_succ_right_eq N k
      have h' : (N.choose (k + 1) : ℚ) * (k + 1) = (N.choose k : ℚ) * ((N : ℚ) - k) := by
        rw [← Nat.cast_sub hk]
        exact_mod_cast h
      push_cast
      linear_combination (k.factorial : ℚ) * h'

lemma choose_div (N k : ℕ) :
    (N.choose k : ℚ) = (∏ i ∈ Finset.range k, ((N : ℚ) - i)) / k.factorial := by
  rw [eq_div_iff (by positivity), choose_mul_factorial]

/-! ### Conditions on the whole class pattern -/

/-! ### No two neighbors summing to zero -/

/-- The constant part of the continuations of length L: alf 0 = 1, alf 1 = S, and
alf (L + 2) = alf (L + 1) S - alf L (m - 1) Y. -/
def alf {M : Type*} [CommRing M] (S Y m : M) : ℕ → M
  | 0 => 1
  | 1 => S
  | L + 2 => alf S Y m (L + 1) * S - alf S Y m L * (m - 1) * Y

/-- The coefficient of X^(n - v) in the continuations of length L from v. -/
def bet {M : Type*} [CommRing M] (S Y m : M) : ℕ → M
  | 0 => 0
  | L + 1 => -alf S Y m L

lemma alf_succ {M : Type*} [CommRing M] (S Y m : M) (L : ℕ) :
    alf S Y m (L + 1) = alf S Y m L * S + bet S Y m L * (m - 1) * Y := by
  cases L with
  | zero => simp [alf, bet]
  | succ L => rw [alf, bet]; ring

lemma sum_shift_Icc (n : ℕ) :
    ∑ u ∈ Finset.Icc (-(n : ℤ)) n, (X : ℤ⟦X⟧) ^ (u + n).toNat = Pn (2 * n + 1) := by
  rw [Pn]
  apply Finset.sum_nbij' (fun u : ℤ => (u + n).toNat) (fun j : ℕ => (j : ℤ) - n)
  · intro u hu
    simp only [Finset.mem_Icc] at hu
    simp only [Finset.mem_range]
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro u hu
    simp only [Finset.mem_Icc] at hu
    omega
  · intro j _
    simp
  · intro u _
    rfl

lemma pair_pow (n : ℕ) (u : ℤ) (hu : u ∈ Finset.Icc (-(n : ℤ)) n) :
    (X : ℤ⟦X⟧) ^ (u + n).toNat * X ^ (-u + n).toNat = X ^ (2 * n) := by
  rw [← pow_add]
  congr 1
  simp only [Finset.mem_Icc] at hu
  omega

/-- The continuations of length L from v with no two neighbors summing to zero. -/
lemma wch_ns (n : ℕ) : ∀ (L : ℕ) (v : ℤ), v ∈ Finset.Icc (-(n : ℤ)) n →
    wch (Finset.Icc (-(n : ℤ)) n) (fun v u => v + u ≠ 0) (fun u => (X : ℤ⟦X⟧) ^ (u + n).toNat) L v =
      alf (Pn (2 * n + 1)) (X ^ (2 * n)) ((2 * n + 1 : ℕ) : ℤ⟦X⟧) L +
        bet (Pn (2 * n + 1)) (X ^ (2 * n)) ((2 * n + 1 : ℕ) : ℤ⟦X⟧) L * X ^ (-v + n).toNat
  | 0, v, _ => by simp [wch, alf, bet]
  | L + 1, v, hv => by
    set S := Pn (2 * n + 1)
    set Y : ℤ⟦X⟧ := X ^ (2 * n)
    set m : ℤ⟦X⟧ := ((2 * n + 1 : ℕ) : ℤ⟦X⟧)
    have hmem : -v ∈ Finset.Icc (-(n : ℤ)) n := by
      simp only [Finset.mem_Icc] at hv ⊢
      omega
    have hfilter : (Finset.Icc (-(n : ℤ)) n).filter (fun u => v + u ≠ 0) =
        (Finset.Icc (-(n : ℤ)) n).erase (-v) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h2 (by omega), h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun h => h1 (by omega)⟩
    rw [wch, hfilter, Finset.sum_erase_eq_sub hmem]
    rw [Finset.sum_congr rfl (fun u hu => by rw [wch_ns n L u hu]), wch_ns n L (-v) hmem]
    have hS : ∑ u ∈ Finset.Icc (-(n : ℤ)) n, (X : ℤ⟦X⟧) ^ (u + n).toNat = S := sum_shift_Icc n
    have hP : ∑ u ∈ Finset.Icc (-(n : ℤ)) n, (X : ℤ⟦X⟧) ^ (u + n).toNat * X ^ (-u + n).toNat =
        m * Y := by
      rw [Finset.sum_congr rfl (fun u hu => pair_pow n u hu), Finset.sum_const, Int.card_Icc,
        nsmul_eq_mul]
      congr 1
      congr 1
      omega
    have hv2 : (X : ℤ⟦X⟧) ^ (-v + n).toNat * X ^ (- -v + n).toNat = Y := by
      rw [neg_neg, mul_comm]
      exact pair_pow n v hv
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hS, show ∑ u ∈ Finset.Icc (-(n : ℤ)) n,
        (X : ℤ⟦X⟧) ^ (u + n).toNat * (bet S Y m L * X ^ (-u + n).toNat) =
          bet S Y m L * (m * Y) by
      rw [← hP, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => by ring)]
    rw [alf_succ, bet]
    linear_combination -(bet S Y m L) * hv2

/-- The zero-sum arrays in -n..n with no two neighbors summing to zero, as a coefficient. -/
theorem count_ns (K n : ℕ) :
    ((((Fintype.piFinset fun _ : Fin (K + 1) => Finset.Icc (-(n : ℤ)) n).filter
      (fun x => ∀ i : Fin K, x i.castSucc + x i.succ ≠ 0)).filter
        (fun x => ∑ i, (x i + (n : ℤ)).toNat = (K + 1) * n)).card : ℤ) =
      coeff ((K + 1) * n)
        (alf (Pn (2 * n + 1)) (X ^ (2 * n)) ((2 * n + 1 : ℕ) : ℤ⟦X⟧) K * Pn (2 * n + 1) +
          bet (Pn (2 * n + 1)) (X ^ (2 * n)) ((2 * n + 1 : ℕ) : ℤ⟦X⟧) K *
            ((2 * n + 1 : ℕ) : ℤ⟦X⟧) * X ^ (2 * n)) := by
  rw [card_coeff _ (fun u : ℤ => (u + n).toNat),
    wsum_chain (Finset.Icc (-(n : ℤ)) n) (fun v u => v + u ≠ 0)
      (fun u => (X : ℤ⟦X⟧) ^ (u + n).toNat) K]
  rw [Finset.sum_congr rfl (fun v hv => by rw [wch_ns n K v hv])]
  congr 1
  have h2 : ∑ u ∈ Finset.Icc (-(n : ℤ)) n, (X : ℤ⟦X⟧) ^ (u + n).toNat *
      (bet (Pn (2 * n + 1)) (X ^ (2 * n)) ((2 * n + 1 : ℕ) : ℤ⟦X⟧) K * X ^ (-u + n).toNat) =
        bet (Pn (2 * n + 1)) (X ^ (2 * n)) ((2 * n + 1 : ℕ) : ℤ⟦X⟧) K *
          ((2 * n + 1 : ℕ) : ℤ⟦X⟧) * X ^ (2 * n) := by
    rw [Finset.sum_congr rfl (fun u hu => by rw [mul_left_comm, pair_pow n u hu]),
      Finset.sum_const, Int.card_Icc, nsmul_eq_mul,
      show ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 by omega]
    ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, sum_shift_Icc, h2]
  ring

lemma coeff_ns_mono (a b K n : ℕ) (h : a + 2 * b = K) :
    coeff (K * n) (Pn (2 * n + 1) ^ a * (X ^ (2 * n)) ^ b) = coeff (a * n) (Pn (2 * n + 1) ^ a) := by
  rw [← pow_mul, mul_comm (Pn (2 * n + 1) ^ a), coeff_X_pow_mul', if_pos (by rw [← h]; nlinarith)]
  rw [show K * n - 2 * n * b = a * n by
    rw [← h]
    obtain ⟨A, hA⟩ : ∃ A, a * n = A := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, 2 * n * b = B := ⟨_, rfl⟩
    rw [show (a + 2 * b) * n = A + B by rw [← hA, ← hB]; ring, hA, hB]
    omega]

lemma coeff_intCast_mul (k : ℕ) (c : ℤ) (F : ℤ⟦X⟧) :
    coeff k ((c : ℤ⟦X⟧) * F) = c * coeff k F := by
  rw [← map_intCast (C (R := ℤ)) c, coeff_C_mul, Int.cast_id]

lemma coeff_natCast_pow_mul (k N j : ℕ) (F : ℤ⟦X⟧) :
    coeff k ((N : ℤ⟦X⟧) ^ j * F) = (N : ℤ) ^ j * coeff k F := by
  rw [← map_natCast (C (R := ℤ)) N, ← map_pow, coeff_C_mul]

/-- The zero-sum a-tuples in -n..n, by inclusion-exclusion. -/
lemma Nz_closed (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    ((coeff (a * n) (Pn (2 * n + 1) ^ a) : ℤ) : ℚ) = ∑ t ∈ Finset.range ((a + 1) / 2),
      (-1) ^ t * (a.choose t : ℚ) * (((a - 2 * t) * n + (a - 1 - t)).choose (a - 1) : ℚ) := by
  obtain ⟨d, rfl⟩ : ∃ d, a = d + 1 := ⟨a - 1, by omega⟩
  rw [coeff_Pn_pow d (2 * n + 1) _]
  have hsplit : Finset.range (d + 1 + 1) =
      Finset.range ((d + 1 + 1) / 2) ∪ Finset.Ico ((d + 1 + 1) / 2) (d + 1 + 1) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)]
  have hdisj : Disjoint (Finset.range ((d + 1 + 1) / 2)) (Finset.Ico ((d + 1 + 1) / 2) (d + 1 + 1)) := by
    rw [Finset.range_eq_Ico]
    exact Finset.Ico_disjoint_Ico_consecutive 0 _ _
  rw [hsplit, Finset.sum_union hdisj]
  rw [Finset.sum_eq_zero (s := Finset.Ico ((d + 1 + 1) / 2) (d + 1 + 1)) (fun t ht => by
    rw [Finset.mem_Ico] at ht
    have h1 : (d + 1) * n ≤ 2 * t * n := Nat.mul_le_mul_right n (by omega)
    rw [if_neg (by nlinarith), mul_zero])]
  push_cast
  rw [add_zero]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [Finset.mem_range] at ht
  have e1 : (d + 1 - 2 * t) * n = (d + 1) * n - 2 * t * n := Nat.sub_mul _ _ _
  have e2 : 2 * t * n ≤ (d + 1) * n := Nat.mul_le_mul_right n (by omega)
  have e3 : t * (2 * n + 1) = 2 * t * n + t := by ring
  by_cases h : t * (2 * n + 1) ≤ (d + 1) * n
  · rw [if_pos h, show d + ((d + 1) * n - t * (2 * n + 1)) = (d + 1 - 2 * t) * n + (d + 1 - 1 - t) by
      omega, show d + 1 - 1 = d by omega]
  · have hz : ((d + 1 - 2 * t) * n + (d - t)).choose d = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    rw [if_neg h, hz]
    push_cast
    ring

end ZeroSum

/-- The count as a coefficient: S = 1 + X + ... + X^(2n), Y = X^(2n), m = 2n + 1. -/
theorem a_coeff (n : ℕ) :
    (a n : ℤ) = coeff ((7 + 1) * n) (alf (Pn (2 * n + 1)) (X ^ (2 * n)) ((2 * n + 1 : ℕ) : ℤ⟦X⟧) 7 * Pn (2 * n + 1) +
      bet (Pn (2 * n + 1)) (X ^ (2 * n)) ((2 * n + 1 : ℕ) : ℤ⟦X⟧) 7 * ((2 * n + 1 : ℕ) : ℤ⟦X⟧) * X ^ (2 * n)) := by
  rw [← count_ns 7 n]
  unfold a arrays
  congr 2
  ext x
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨hx, hs, hc⟩
    exact ⟨⟨hx, hc⟩, (zsum_iff x hx).1 hs⟩
  · rintro ⟨⟨hx, hc⟩, hs⟩
    exact ⟨hx, (zsum_iff x hx).2 hs, hc⟩

/-- The generating function as a polynomial in S, Y and m. -/
lemma pattern {M : Type*} [CommRing M] (S Y m : M) : alf S Y m 7 * S
    + bet S Y m 7 * m * Y = ((-1 : ℤ) : M) * (m ^ 1 * (S ^ 0 * Y ^ 4))
    + ((3 : ℤ) : M) * (m ^ 2 * (S ^ 0 * Y ^ 4)) + ((-3 : ℤ) : M) * (m ^ 3 * (S ^ 0 * Y ^ 4))
    + ((1 : ℤ) : M) * (m ^ 4 * (S ^ 0 * Y ^ 4)) + ((4 : ℤ) : M) * (m ^ 0 * (S ^ 2 * Y ^ 3))
    + ((-18 : ℤ) : M) * (m ^ 1 * (S ^ 2 * Y ^ 3)) + ((24 : ℤ) : M) * (m ^ 2 * (S ^ 2 * Y ^ 3))
    + ((-10 : ℤ) : M) * (m ^ 3 * (S ^ 2 * Y ^ 3)) + ((10 : ℤ) : M) * (m ^ 0 * (S ^ 4 * Y ^ 2))
    + ((-25 : ℤ) : M) * (m ^ 1 * (S ^ 4 * Y ^ 2)) + ((15 : ℤ) : M) * (m ^ 2 * (S ^ 4 * Y ^ 2))
    + ((6 : ℤ) : M) * (m ^ 0 * (S ^ 6 * Y ^ 1)) + ((-7 : ℤ) : M) * (m ^ 1 * (S ^ 6 * Y ^ 1))
    + ((1 : ℤ) : M) * (m ^ 0 * (S ^ 8 * Y ^ 0)) := by
  simp only [alf, bet]
  ring

lemma N_2 (n : ℕ) (hn : 1 ≤ n) :
    ((coeff (2 * n) (Pn (2 * n + 1) ^ 2) : ℤ) : ℚ) = 2 * (n : ℚ) + 1 := by
  rw [Nz_closed 2 n (by norm_num) hn]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, choose_div,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
  push_cast
  ring

lemma N_4 (n : ℕ) (hn : 1 ≤ n) :
    ((coeff (4 * n) (Pn (2 * n + 1) ^ 4) : ℤ) : ℚ) = 16 / 3 * (n : ℚ) ^ 3 + 8 * (n : ℚ) ^ 2
      + 14 / 3 * (n : ℚ) + 1 := by
  rw [Nz_closed 4 n (by norm_num) hn]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, choose_div,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
  push_cast
  ring

lemma N_6 (n : ℕ) (hn : 1 ≤ n) :
    ((coeff (6 * n) (Pn (2 * n + 1) ^ 6) : ℤ) : ℚ) = 88 / 5 * (n : ℚ) ^ 5 + 44 * (n : ℚ) ^ 4
      + 46 * (n : ℚ) ^ 3 + 25 * (n : ℚ) ^ 2 + 37 / 5 * (n : ℚ) + 1 := by
  rw [Nz_closed 6 n (by norm_num) hn]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, choose_div,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
  push_cast
  ring

lemma N_8 (n : ℕ) (hn : 1 ≤ n) :
    ((coeff (8 * n) (Pn (2 * n + 1) ^ 8) : ℤ) : ℚ) = 19328 / 315 * (n : ℚ) ^ 7
      + 9664 / 45 * (n : ℚ) ^ 6 + 14816 / 45 * (n : ℚ) ^ 5 + 2576 / 9 * (n : ℚ) ^ 4
      + 6896 / 45 * (n : ℚ) ^ 3 + 2296 / 45 * (n : ℚ) ^ 2 + 1066 / 105 * (n : ℚ) + 1 := by
  rw [Nz_closed 8 n (by norm_num) hn]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, choose_div,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
  push_cast
  ring

/-- Hardin's polynomial, for n ≥ 1. -/
theorem poly (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = 19328 / 315 * (n : ℚ) ^ 7
    - 1424 / 45 * (n : ℚ) ^ 6 + 704 / 45 * (n : ℚ) ^ 5 - 112 / 9 * (n : ℚ) ^ 4
    - 124 / 45 * (n : ℚ) ^ 3 + 229 / 45 * (n : ℚ) ^ 2 - 131 / 105 * (n : ℚ) := by
  have h := a_coeff n
  rw [pattern] at h
  simp only [map_add, coeff_intCast_mul, coeff_natCast_pow_mul] at h
  rw [coeff_ns_mono 0 4 (7 + 1) n (by norm_num),
    coeff_ns_mono 2 3 (7 + 1) n (by norm_num),
    coeff_ns_mono 4 2 (7 + 1) n (by norm_num),
    coeff_ns_mono 6 1 (7 + 1) n (by norm_num), coeff_ns_mono 8 0 (7 + 1) n (by norm_num)] at h
  simp only [zero_mul, pow_zero, coeff_one, if_true] at h
  have hq : (a n : ℚ) = ((a n : ℤ) : ℚ) := by norm_cast
  rw [hq, h]
  push_cast
  rw [N_2 n hn, N_4 n hn, N_6 n hn, N_8 n hn]
  ring

lemma val (n v : ℕ) (hn : 1 ≤ n) (h : 19328 / 315 * (n : ℚ) ^ 7 - 1424 / 45 * (n : ℚ) ^ 6
    + 704 / 45 * (n : ℚ) ^ 5 - 112 / 9 * (n : ℚ) ^ 4 - 124 / 45 * (n : ℚ) ^ 3
    + 229 / 45 * (n : ℚ) ^ 2 - 131 / 105 * (n : ℚ) = v) : a n = v := by
  have e := poly n hn
  rw [h] at e
  exact_mod_cast e

/-- The values a(1..8). -/
theorem small : a 1 = 34 ∧ a 2 = 6126 ∧ a 3 = 113884 ∧ a 4 = 888420 ∧ a 5 = 4340094 ∧
    a 6 = 15805218 ∧ a 7 = 47040968 ∧ a 8 = 120843752 :=
  ⟨val 1 34 (by norm_num) (by norm_num), val 2 6126 (by norm_num) (by norm_num),
    val 3 113884 (by norm_num) (by norm_num), val 4 888420 (by norm_num) (by norm_num),
    val 5 4340094 (by norm_num) (by norm_num), val 6 15805218 (by norm_num) (by norm_num),
    val 7 47040968 (by norm_num) (by norm_num), val 8 120843752 (by norm_num) (by norm_num)⟩

/-- Barker's recurrence, for n > 8. -/
theorem recurrence (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 9 := ⟨n - 9, by omega⟩
  simp only [show q + 9 - 1 = q + 8 by omega, show q + 9 - 2 = q + 7 by omega, show q + 9 - 3 = q
    + 6 by omega, show q + 9 - 4 = q + 5 by omega, show q + 9 - 5 = q + 4 by omega, show q + 9
    - 6 = q + 3 by omega, show q + 9 - 7 = q + 2 by omega, show q + 9 - 8 = q + 1 by omega]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [poly (q + 9) (by omega), poly (q + 8) (by omega), poly (q + 7) (by omega),
    poly (q + 6) (by omega), poly (q + 5) (by omega), poly (q + 4) (by omega),
    poly (q + 3) (by omega), poly (q + 2) (by omega), poly (q + 1) (by omega)]
  push_cast
  ring

/-- Barker's g.f., as A(x) (1 - x)^8 = N(x) in Z[[x]]. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 8 =
    2 * X * (17 + 2927 * X + 32914 * X ^ 2 + 73486 * X ^ 3 + 40405 * X ^ 4 + 4819 * X ^ 5 + 56 * X ^ 6) := by
  set A : ℤ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) with hA
  have e1 : A * (1 - X) ^ 8 =
      A - C 8 * (A * X ^ 1) + C 28 * (A * X ^ 2) - C 56 * (A * X ^ 3) + C 70 * (A * X ^ 4)
        - C 56 * (A * X ^ 5) + C 28 * (A * X ^ 6) - C 8 * (A * X ^ 7) + A * X ^ 8 := by
    simp only [map_ofNat]; ring
  have e2 : (2 * X * (17 + 2927 * X + 32914 * X ^ 2 + 73486 * X ^ 3 + 40405 * X ^ 4 + 4819 * X ^ 5 + 56 * X ^ 6) : ℤ⟦X⟧) =
      X ^ 1 * C 34 + X ^ 2 * C 5854 + X ^ 3 * C 65828 + X ^ 4 * C 146972 + X ^ 5 * C 80810
        + X ^ 6 * C 9638 + X ^ 7 * C 112 := by
    simp only [map_ofNat]; ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = if k = 0 then (0 : ℤ) else a k := fun k => by rw [hA, coeff_mk]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  have v := small
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp_all
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 9 := ⟨n - 9, by omega⟩
    have h := recurrence (q + 9) (by omega)
    simp only [show q + 9 - 1 = q + 8 by omega, show q + 9 - 2 = q + 7 by omega, show q + 9
      - 3 = q + 6 by omega, show q + 9 - 4 = q + 5 by omega, show q + 9 - 5 = q + 4 by omega,
      show q + 9 - 6 = q + 3 by omega, show q + 9 - 7 = q + 2 by omega, show q + 9 - 8 = q
      + 1 by omega] at h ⊢
    simp only [show ¬ q + 9 = 0 by omega, show ¬ q + 8 = 0 by omega, show ¬ q + 7 = 0 by omega,
      show ¬ q + 6 = 0 by omega, show ¬ q + 5 = 0 by omega, show ¬ q + 4 = 0 by omega, show ¬ q
      + 3 = 0 by omega, show ¬ q + 2 = 0 by omega, show ¬ q + 1 = 0 by omega, show 1 ≤ q
      + 9 by omega, show 2 ≤ q + 9 by omega, show 3 ≤ q + 9 by omega, show 4 ≤ q + 9 by omega,
      show 5 ≤ q + 9 by omega, show 6 ≤ q + 9 by omega, show 7 ≤ q + 9 by omega, show 8 ≤ q
      + 9 by omega, show ¬ q + 9 = 1 by omega, show ¬ q + 9 = 2 by omega, show ¬ q
      + 9 = 3 by omega, show ¬ q + 9 = 4 by omega, show ¬ q + 9 = 5 by omega, show ¬ q
      + 9 = 6 by omega, show ¬ q + 9 = 7 by omega, if_true, if_false]
    rw [h]
    ring

/-- Both of Barker's conjectures. -/
theorem conjecture :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 8 =
      2 * X * (17 + 2927 * X + 32914 * X ^ 2 + 73486 * X ^ 3 + 40405 * X ^ 4 + 4819 * X ^ 5 + 56 * X ^ 6) ∧
    (∀ n : ℕ, 8 < n →
      (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8)) :=
  ⟨gf, recurrence⟩

end OMA.S_oeis_a199837

theorem OMA.solution : type_of% @OMA.S_oeis_a199837.main :=
  OMA.S_oeis_a199837.conjecture
