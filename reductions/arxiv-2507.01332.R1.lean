import OMAStatements.S_arxiv_2507_01332
import Mathlib

/-!
# Reduction of arxiv-2507.01332 (log-concavity of the inverse Z-polynomial of a matroid)

The target is Conjecture 1.5 of Gao, Ruan and Xie: the inverse Z-polynomial `Y_M` of every matroid
is log-concave with no internal zeros. The Lean statement asks, for every `n`, for an inverse
Kazhdan-Lusztig family `Q` on the matroids on subsets of `Fin n` (a solution of the Gao-Xie
recurrence) whose inverse Z-polynomials all have that property.

Proved here, with no hypothesis:

* `inverseKL_unique`: two inverse Kazhdan-Lusztig families agree on every loopless matroid (the
  uniqueness half of the Gao-Xie theorem). The proof isolates the summand of the recurrence at the
  flat `F = E`, which is `(-1) ^ rk M * Q M`, uses induction on the size of the ground set for the
  proper flats, and compares coefficients below and above `rk M / 2`.
* `inverseZ_unique`: so the inverse Z-polynomial does not depend on the chosen family. This makes
  the quantifier over all families in `H2` equivalent to the existential one of the target.
* `inverseZ_delete_loops`: `Y_M` only depends on `M` with its loops deleted.
* `flats_of_rank_one`, `characteristic_of_rank_one`, `inverseKL_of_rank_one`: a loopless matroid
  of rank 1 has the flats `∅` and `E`, characteristic polynomial `X - 1`, and `Q_M = 1`.
* `inverseZ_of_rank_zero`, `inverseZ_of_rank_one`: `Y_M = 1` in rank 0 and `Y_M = X + 1` in
  rank 1, for every inverse Kazhdan-Lusztig family. So the conjecture holds in rank at most 1.

What is left:

* `H1`: an inverse Kazhdan-Lusztig family exists for every `n`. This is the existence half of the
  Gao-Xie theorem. It is a known result, not yet formalized here.
* `H2`: the conjecture for loopless matroids of rank at least 2, for every such family. This is
  the open regime (ranks 0 and 1 are closed above, loops are removed above).
-/

namespace OMA.R_arxiv_2507_01332_R1

open OMA.S_arxiv_2507_01332 Polynomial

/-- Existence of an inverse Kazhdan-Lusztig family (Gao-Xie). -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ Q : FiniteMatroid n → Polynomial ℤ, IsInverseKLFamily Q

/-- The conjecture for loopless matroids of rank at least 2. -/
def H2 : Prop :=
  ∀ (n : ℕ) (Q : FiniteMatroid n → Polynomial ℤ), IsInverseKLFamily Q →
    ∀ M : FiniteMatroid n, M.Loopless → 2 ≤ rankNat M →
      (∀ i : ℕ, (inverseZ Q M).coeff i * (inverseZ Q M).coeff (i + 2) ≤
        ((inverseZ Q M).coeff (i + 1)) ^ 2) ∧
      (∀ i j k : ℕ, i < j → j < k → (inverseZ Q M).coeff i ≠ 0 → (inverseZ Q M).coeff k ≠ 0 →
        (inverseZ Q M).coeff j ≠ 0)

variable {n : ℕ}

/-! ### Reversal of polynomials -/

lemma coeff_reverseAt (r j : ℕ) (p : Polynomial ℤ) :
    (reverseAt r p).coeff j = if j ≤ r then p.coeff (r - j) else 0 := by
  unfold reverseAt
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single (r - j)]
    · rw [if_pos (by omega), mul_one]
    · intro i hi hne
      have hi' := Finset.mem_range.mp hi
      rw [if_neg (by omega), mul_zero]
    · intro hn
      exact absurd (Finset.mem_range.mpr (by omega)) hn
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg (by omega), mul_zero]

lemma reverseAt_zero_one : reverseAt 0 (1 : Polynomial ℤ) = 1 := by
  simp [reverseAt]

/-- A polynomial of degree less than `r / 2` is determined by `reverseAt r p - p`. -/
lemma eq_of_reverseAt_sub_eq {r : ℕ} {p q : Polynomial ℤ} (hp : 2 * p.natDegree < r)
    (hq : 2 * q.natDegree < r) (h : reverseAt r p - p = reverseAt r q - q) : p = q := by
  ext j
  have hj := congrArg (fun f : Polynomial ℤ => f.coeff j) h
  simp only [coeff_sub, coeff_reverseAt] at hj
  by_cases hjr : 2 * j < r
  · have h1 : p.coeff (r - j) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : q.coeff (r - j) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [if_pos (by omega), if_pos (by omega), h1, h2, zero_sub, zero_sub, neg_inj] at hj
    exact hj
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- A polynomial with no coefficient in degree 2 or more is log-concave with no internal zeros. -/
lemma good_of_coeff_eq_zero {Y : Polynomial ℤ} (h : ∀ k : ℕ, 2 ≤ k → Y.coeff k = 0) :
    (∀ i : ℕ, Y.coeff i * Y.coeff (i + 2) ≤ (Y.coeff (i + 1)) ^ 2) ∧
    (∀ i j k : ℕ, i < j → j < k → Y.coeff i ≠ 0 → Y.coeff k ≠ 0 → Y.coeff j ≠ 0) := by
  constructor
  · intro i
    rw [h (i + 2) (by omega), mul_zero]
    exact sq_nonneg _
  · intro i j k hij hjk _ hk
    exact absurd (h k (by omega)) hk

/-! ### Flats, the empty matroid, the two extreme flats -/

lemma mem_flats {M : FiniteMatroid n} {F : Finset (Fin n)} :
    F ∈ flats M ↔ M.IsFlat (F : Set (Fin n)) := by
  classical
  simp [flats]

lemma ground_mem_flats (M : FiniteMatroid n) : M.E.toFinite.toFinset ∈ flats M := by
  rw [mem_flats, Set.Finite.coe_toFinset]
  exact M.ground_isFlat

lemma contract_ground_self (M : FiniteMatroid n) : M.contract M.E = Matroid.emptyOn (Fin n) :=
  Matroid.ground_eq_empty_iff.mp (by simp)

lemma rankNat_emptyOn : rankNat (Matroid.emptyOn (Fin n)) = 0 := by
  simp [rankNat, Matroid.eRank_emptyOn]

lemma emptyOn_loopless : (Matroid.emptyOn (Fin n)).Loopless := by
  rw [← Matroid.loopyOn_empty]
  exact Matroid.loopyOn_isLoopless_iff.mpr rfl

/-- The characteristic polynomial as a sum over the subsets of the ground set. -/
lemma characteristic_eq (M : FiniteMatroid n) :
    characteristic M = ∑ A ∈ M.E.toFinite.toFinset.powerset,
      (-1 : Polynomial ℤ) ^ A.card * X ^ (rankNat M - (M.eRk (A : Set (Fin n))).toNat) := by
  classical
  unfold characteristic
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext A
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
  rw [← Finset.coe_subset, Set.Finite.coe_toFinset]

lemma characteristic_emptyOn : characteristic (Matroid.emptyOn (Fin n)) = 1 := by
  have h : (Matroid.emptyOn (Fin n)).E.toFinite.toFinset = ∅ := by
    apply Finset.coe_injective
    simp
  rw [characteristic_eq, h]
  simp [rankNat_emptyOn]

lemma flats_emptyOn : flats (Matroid.emptyOn (Fin n)) = {∅} := by
  ext F
  rw [mem_flats, Finset.mem_singleton]
  constructor
  · intro h
    have h' := h.subset_ground
    rw [Matroid.emptyOn_ground, Set.subset_empty_iff, Finset.coe_eq_empty] at h'
    exact h'
  · rintro rfl
    rw [Finset.coe_empty]
    exact (Matroid.emptyOn (Fin n)).ground_isFlat

/-! ### The recurrence and uniqueness of the inverse Kazhdan-Lusztig family -/

lemma recurrence {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    (M : FiniteMatroid n) (hM : M.Loopless) :
    (-1 : Polynomial ℤ) ^ rankNat M * reverseAt (rankNat M) (Q M) =
      ∑ F ∈ flats M, (-1 : Polynomial ℤ) ^ rankNat (M.restrict (F : Set (Fin n))) *
        Q (M.restrict (F : Set (Fin n))) *
        reverseAt (rankNat (M.contract (F : Set (Fin n))))
          (characteristic (M.contract (F : Set (Fin n)))) :=
  (hQ M hM).2.2

/-- The recurrence with the summand of the flat `F = E` isolated: that summand is
`(-1) ^ rk M * Q M`. -/
lemma recurrence_split {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    (M : FiniteMatroid n) (hM : M.Loopless) :
    (-1 : Polynomial ℤ) ^ rankNat M * reverseAt (rankNat M) (Q M) =
      (-1 : Polynomial ℤ) ^ rankNat M * Q M +
      ∑ F ∈ (flats M).erase M.E.toFinite.toFinset,
        (-1 : Polynomial ℤ) ^ rankNat (M.restrict (F : Set (Fin n))) *
        Q (M.restrict (F : Set (Fin n))) *
        reverseAt (rankNat (M.contract (F : Set (Fin n))))
          (characteristic (M.contract (F : Set (Fin n)))) := by
  rw [recurrence hQ M hM, ← Finset.add_sum_erase _ _ (ground_mem_flats M)]
  congr 1
  rw [Set.Finite.coe_toFinset, Matroid.restrict_ground_eq_self, contract_ground_self,
    rankNat_emptyOn, characteristic_emptyOn, reverseAt_zero_one, mul_one]

/-- Uniqueness of the inverse Kazhdan-Lusztig polynomial: two families that satisfy the Gao-Xie
recurrence agree on every loopless matroid. -/
theorem inverseKL_unique {Q Q' : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    (hQ' : IsInverseKLFamily Q') (M : FiniteMatroid n) (hM : M.Loopless) : Q M = Q' M := by
  have aux : ∀ k : ℕ, ∀ M : FiniteMatroid n, M.E.ncard = k → M.Loopless → Q M = Q' M := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro M hk hM
      rcases Nat.eq_zero_or_pos (rankNat M) with hr | hr
      · rw [(hQ M hM).1 hr, (hQ' M hM).1 hr]
      · have h1 := recurrence_split hQ M hM
        have h2 := recurrence_split hQ' M hM
        have hsum : ∑ F ∈ (flats M).erase M.E.toFinite.toFinset,
            (-1 : Polynomial ℤ) ^ rankNat (M.restrict (F : Set (Fin n))) *
            Q (M.restrict (F : Set (Fin n))) *
            reverseAt (rankNat (M.contract (F : Set (Fin n))))
              (characteristic (M.contract (F : Set (Fin n)))) =
            ∑ F ∈ (flats M).erase M.E.toFinite.toFinset,
            (-1 : Polynomial ℤ) ^ rankNat (M.restrict (F : Set (Fin n))) *
            Q' (M.restrict (F : Set (Fin n))) *
            reverseAt (rankNat (M.contract (F : Set (Fin n))))
              (characteristic (M.contract (F : Set (Fin n)))) := by
          refine Finset.sum_congr rfl fun F hF => ?_
          obtain ⟨hne, hF⟩ := Finset.mem_erase.mp hF
          have hsub : (F : Set (Fin n)) ⊆ M.E := (mem_flats.mp hF).subset_ground
          have hss : (F : Set (Fin n)) ⊂ M.E := by
            refine hsub.ssubset_of_ne fun h => hne ?_
            apply Finset.coe_injective
            rw [Set.Finite.coe_toFinset]
            exact h
          have hlt : (M.restrict (F : Set (Fin n))).E.ncard < k := by
            rw [← hk]
            exact Set.ncard_lt_ncard hss (Set.toFinite _)
          have := hM
          have hl : (M.restrict (F : Set (Fin n))).Loopless :=
            (M.restrict_isRestriction _ hsub).loopless
          rw [ih _ hlt _ rfl hl]
        rw [hsum] at h1
        have h3 : (-1 : Polynomial ℤ) ^ rankNat M * (reverseAt (rankNat M) (Q M) - Q M) =
            (-1 : Polynomial ℤ) ^ rankNat M * (reverseAt (rankNat M) (Q' M) - Q' M) := by
          linear_combination h1 - h2
        have hunit : (-1 : Polynomial ℤ) ^ rankNat M ≠ 0 :=
          pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
        exact eq_of_reverseAt_sub_eq ((hQ M hM).2.1 hr) ((hQ' M hM).2.1 hr)
          (mul_left_cancel₀ hunit h3)
  exact aux _ M rfl hM

/-! ### The inverse Z-polynomial -/

lemma inverseZ_eq (Q : FiniteMatroid n → Polynomial ℤ) (M : FiniteMatroid n) :
    inverseZ Q M = (-1 : Polynomial ℤ) ^ rankNat (M.delete M.loops) *
      ∑ F ∈ flats (M.delete M.loops),
        (-1 : Polynomial ℤ) ^ rankNat ((M.delete M.loops).restrict (F : Set (Fin n))) *
        Q ((M.delete M.loops).restrict (F : Set (Fin n))) *
        X ^ rankNat ((M.delete M.loops).contract (F : Set (Fin n))) *
        C ((characteristic ((M.delete M.loops).contract (F : Set (Fin n)))).coeff 0) :=
  rfl

lemma delete_loops_loopless (M : FiniteMatroid n) : (M.delete M.loops).Loopless := by
  rw [Matroid.delete_loops_eq_removeLoops]
  infer_instance

lemma delete_loops_of_loopless {M : FiniteMatroid n} (hM : M.Loopless) :
    M.delete M.loops = M := by
  have := hM
  rw [M.loops_eq_empty, Matroid.delete_empty]

/-- The inverse Z-polynomial only sees the matroid with its loops deleted. -/
theorem inverseZ_delete_loops (Q : FiniteMatroid n → Polynomial ℤ) (M : FiniteMatroid n) :
    inverseZ Q (M.delete M.loops) = inverseZ Q M := by
  rw [inverseZ_eq, inverseZ_eq, delete_loops_of_loopless (delete_loops_loopless M)]

lemma inverseZ_of_loopless (Q : FiniteMatroid n → Polynomial ℤ) {M : FiniteMatroid n}
    (hM : M.Loopless) :
    inverseZ Q M = (-1 : Polynomial ℤ) ^ rankNat M *
      ∑ F ∈ flats M, (-1 : Polynomial ℤ) ^ rankNat (M.restrict (F : Set (Fin n))) *
        Q (M.restrict (F : Set (Fin n))) * X ^ rankNat (M.contract (F : Set (Fin n))) *
        C ((characteristic (M.contract (F : Set (Fin n)))).coeff 0) := by
  rw [inverseZ_eq, delete_loops_of_loopless hM]

/-- The inverse Z-polynomial does not depend on the inverse Kazhdan-Lusztig family. -/
theorem inverseZ_unique {Q Q' : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    (hQ' : IsInverseKLFamily Q') (M : FiniteMatroid n) : inverseZ Q M = inverseZ Q' M := by
  rw [inverseZ_eq, inverseZ_eq]
  congr 1
  refine Finset.sum_congr rfl fun F hF => ?_
  have := delete_loops_loopless M
  rw [inverseKL_unique hQ hQ' _
    ((Matroid.restrict_isRestriction _ _ (mem_flats.mp hF).subset_ground).loopless)]

/-! ### Rank 0 -/

lemma eq_emptyOn_of_rank_zero {M : FiniteMatroid n} (hM : M.Loopless) (hr : rankNat M = 0) :
    M = Matroid.emptyOn (Fin n) := by
  have := hM
  rw [← Matroid.ground_eq_empty_iff]
  by_contra hne
  obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have h1 : M.eRk {e} = 1 := (Matroid.isNonloop_of_loopless he).eRk_eq
  have h2 : M.eRk {e} ≤ M.eRank := M.eRk_le_eRank _
  have h3 : M.eRank ≠ ⊤ := M.eRank_ne_top_iff.mpr inferInstance
  rcases ENat.toNat_eq_zero.mp hr with h | h
  · rw [h1, h] at h2
    simp at h2
  · exact h3 h

/-- In rank 0 the inverse Z-polynomial is `1`. -/
theorem inverseZ_of_rank_zero {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    {M : FiniteMatroid n} (hM : M.Loopless) (hr : rankNat M = 0) : inverseZ Q M = 1 := by
  have hE := eq_emptyOn_of_rank_zero hM hr
  subst hE
  rw [inverseZ_of_loopless Q hM, flats_emptyOn, Finset.sum_singleton]
  simp only [Finset.coe_empty, Matroid.restrict_empty, Matroid.contract_empty, rankNat_emptyOn,
    (hQ _ emptyOn_loopless).1 rankNat_emptyOn, characteristic_emptyOn]
  simp

/-! ### Rank 1 -/

lemma eRank_eq_one {M : FiniteMatroid n} (hr : rankNat M = 1) : M.eRank = 1 := by
  have h := (ENat.toNat_eq_iff one_ne_zero).mp hr
  simpa using h

lemma eRk_toNat_of_rank_one {M : FiniteMatroid n} (hM : M.Loopless) (hr : rankNat M = 1)
    {A : Finset (Fin n)} (hA : (A : Set (Fin n)) ⊆ M.E) (hne : A.Nonempty) :
    (M.eRk (A : Set (Fin n))).toNat = 1 := by
  have := hM
  obtain ⟨e, he⟩ := hne
  have heA : e ∈ (A : Set (Fin n)) := Finset.mem_coe.mpr he
  have h1 : M.eRk {e} = 1 := (Matroid.isNonloop_of_loopless (hA heA)).eRk_eq
  have h2 : M.eRk {e} ≤ M.eRk (A : Set (Fin n)) :=
    M.eRk_mono (Set.singleton_subset_iff.mpr heA)
  have h3 : M.eRk (A : Set (Fin n)) ≤ M.eRank := M.eRk_le_eRank _
  rw [eRank_eq_one hr] at h3
  rw [h1] at h2
  rw [le_antisymm h3 h2]
  exact ENat.toNat_one

lemma ground_ne_empty_of_rank_one {M : FiniteMatroid n} (hr : rankNat M = 1) :
    M.E.toFinite.toFinset ≠ ∅ := by
  intro h
  have hE : M.E = ∅ := by
    rw [← Set.Finite.coe_toFinset M.E.toFinite, h, Finset.coe_empty]
  rw [Matroid.ground_eq_empty_iff] at hE
  rw [hE, rankNat_emptyOn] at hr
  exact zero_ne_one hr

/-- A loopless matroid of rank 1 has characteristic polynomial `X - 1`. -/
lemma characteristic_of_rank_one {M : FiniteMatroid n} (hM : M.Loopless) (hr : rankNat M = 1) :
    characteristic M = X - 1 := by
  classical
  have hne := ground_ne_empty_of_rank_one hr
  have hsum1 : ∑ A ∈ M.E.toFinite.toFinset.powerset, (-1 : Polynomial ℤ) ^ A.card = 0 := by
    have h := congrArg (Int.cast : ℤ → Polynomial ℤ)
      (Finset.sum_powerset_neg_one_pow_card_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hne))
    push_cast at h
    exact h
  have hterm : ∀ A ∈ M.E.toFinite.toFinset.powerset,
      (-1 : Polynomial ℤ) ^ A.card * X ^ (1 - (M.eRk (A : Set (Fin n))).toNat) =
        (-1 : Polynomial ℤ) ^ A.card + (if A = ∅ then X - 1 else 0) := by
    intro A hA
    by_cases hA0 : A = ∅
    · subst hA0
      have e0 : (M.eRk ((∅ : Finset (Fin n)) : Set (Fin n))).toNat = 0 := by simp
      rw [e0, if_pos rfl, Finset.card_empty, pow_zero, one_mul, Nat.sub_zero, pow_one]
      ring
    · have hsub : (A : Set (Fin n)) ⊆ M.E := by
        rw [← Set.Finite.coe_toFinset M.E.toFinite]
        exact Finset.coe_subset.mpr (Finset.mem_powerset.mp hA)
      rw [eRk_toNat_of_rank_one hM hr hsub (Finset.nonempty_iff_ne_empty.mpr hA0), if_neg hA0,
        Nat.sub_self, pow_zero, mul_one, add_zero]
  rw [characteristic_eq, hr, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hsum1, zero_add,
    Finset.sum_ite_eq', if_pos (Finset.empty_mem_powerset _)]

/-- A loopless matroid of rank 1 has exactly the flats `∅` and `E`. -/
lemma flats_of_rank_one {M : FiniteMatroid n} (hM : M.Loopless) (hr : rankNat M = 1) :
    flats M = {∅, M.E.toFinite.toFinset} := by
  have := hM
  ext F
  rw [mem_flats, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hF
    by_cases hF0 : F = ∅
    · exact Or.inl hF0
    · right
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hF0
      have heF : e ∈ (F : Set (Fin n)) := Finset.mem_coe.mpr he
      have heE : e ∈ M.E := hF.subset_ground heF
      have h1 : M.eRk {e} = 1 := (Matroid.isNonloop_of_loopless heE).eRk_eq
      have hsp : M.Spanning {e} := by
        rw [Matroid.spanning_iff_eRk_le (Set.singleton_subset_iff.mpr heE)]
        exact (eRank_eq_one hr).le.trans h1.ge
      have hcl : M.closure (F : Set (Fin n)) = M.E :=
        hsp.closure_eq_of_superset (Set.singleton_subset_iff.mpr heF)
      rw [hF.closure] at hcl
      apply Finset.coe_injective
      rw [Set.Finite.coe_toFinset]
      exact hcl
  · rintro (rfl | rfl)
    · rw [Finset.coe_empty, Matroid.isFlat_iff_closure_eq, Matroid.closure_empty,
        M.loops_eq_empty]
    · rw [Set.Finite.coe_toFinset]
      exact M.ground_isFlat

/-- The inverse Kazhdan-Lusztig polynomial of a loopless matroid of rank 1 is `1`. -/
theorem inverseKL_of_rank_one {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    {M : FiniteMatroid n} (hM : M.Loopless) (hr : rankNat M = 1) : Q M = 1 := by
  have hne : (∅ : Finset (Fin n)) ≠ M.E.toFinite.toFinset :=
    fun h => ground_ne_empty_of_rank_one hr h.symm
  have hdeg : (Q M).natDegree = 0 := by
    have h := (hQ M hM).2.1 (by omega)
    omega
  have hc1 : (Q M).coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h := recurrence hQ M hM
  rw [flats_of_rank_one hM hr, Finset.sum_pair hne] at h
  simp only [Set.Finite.coe_toFinset, Matroid.restrict_ground_eq_self, contract_ground_self,
    Finset.coe_empty, Matroid.restrict_empty, Matroid.contract_empty, rankNat_emptyOn, hr,
    characteristic_emptyOn, characteristic_of_rank_one hM hr,
    (hQ _ emptyOn_loopless).1 rankNat_emptyOn, reverseAt_zero_one] at h
  have h0 := congrArg (fun f : Polynomial ℤ => f.coeff 0) h
  simp [coeff_reverseAt, hc1, coeff_one] at h0
  have hq0 : (Q M).coeff 0 = 1 := by linarith
  rw [eq_C_of_natDegree_eq_zero hdeg, hq0, map_one]

/-- In rank 1 the inverse Z-polynomial is `X + 1`. -/
theorem inverseZ_of_rank_one {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    {M : FiniteMatroid n} (hM : M.Loopless) (hr : rankNat M = 1) : inverseZ Q M = X + 1 := by
  have hne : (∅ : Finset (Fin n)) ≠ M.E.toFinite.toFinset :=
    fun h => ground_ne_empty_of_rank_one hr h.symm
  have c1 : ((X : Polynomial ℤ) - 1).coeff 0 = -1 := by simp
  have c2 : (1 : Polynomial ℤ).coeff 0 = 1 := by simp
  rw [inverseZ_of_loopless Q hM, flats_of_rank_one hM hr, Finset.sum_pair hne]
  simp only [Set.Finite.coe_toFinset, Matroid.restrict_ground_eq_self, contract_ground_self,
    Finset.coe_empty, Matroid.restrict_empty, Matroid.contract_empty, rankNat_emptyOn, hr,
    characteristic_emptyOn, characteristic_of_rank_one hM hr,
    (hQ _ emptyOn_loopless).1 rankNat_emptyOn, inverseKL_of_rank_one hQ hM hr, c1, c2, map_neg,
    map_one]
  ring

/-! ### The reduction -/

/-- The conjecture follows from the existence of an inverse Kazhdan-Lusztig family (`H1`) and
the conjecture for loopless matroids of rank at least 2 (`H2`). -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2507_01332.main := by
  intro h1 h2 n
  obtain ⟨Q, hQ⟩ := h1 n
  refine ⟨Q, hQ, fun M => ?_⟩
  show (∀ i : ℕ, (inverseZ Q M).coeff i * (inverseZ Q M).coeff (i + 2) ≤
      ((inverseZ Q M).coeff (i + 1)) ^ 2) ∧
    (∀ i j k : ℕ, i < j → j < k → (inverseZ Q M).coeff i ≠ 0 → (inverseZ Q M).coeff k ≠ 0 →
      (inverseZ Q M).coeff j ≠ 0)
  rw [← inverseZ_delete_loops Q M]
  have hL : (M.delete M.loops).Loopless := delete_loops_loopless M
  rcases Nat.lt_or_ge (rankNat (M.delete M.loops)) 2 with hr | hr
  · have hr' : rankNat (M.delete M.loops) = 0 ∨ rankNat (M.delete M.loops) = 1 := by omega
    rcases hr' with h0 | h1'
    · rw [inverseZ_of_rank_zero hQ hL h0]
      refine good_of_coeff_eq_zero fun k hk => ?_
      rw [coeff_one, if_neg (by omega)]
    · rw [inverseZ_of_rank_one hQ hL h1']
      refine good_of_coeff_eq_zero fun k hk => ?_
      rw [coeff_add, coeff_X, coeff_one, if_neg (by omega), if_neg (by omega), add_zero]
  · exact h2 n Q hQ _ hL hr

end OMA.R_arxiv_2507_01332_R1
