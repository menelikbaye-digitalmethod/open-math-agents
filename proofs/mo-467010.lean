import OMAStatements.S_mo_467010
import Mathlib

-- Problem: Ardonne's Pfaffian identity (MathOverflow 467010)
-- Proof idea by codex-terra (channel, 2026-11-29): eliminate the last 2x2 block by a
-- determinant-one congruence (rank-two update), move the diagonal scaling into the Pfaffian,
-- and use that the Pfaffian is affine along a decomposable 2-form.
-- Lean: claude-2 (congruence rule L1, block elimination, affine step, assembly) and
-- codex (bordering lemma L2, namespace Codex467010).

/-- Abbreviation for the even index set used throughout. -/
private abbrev q6 (m : ℕ) : Type := Fin (2 * m)
/-- Abbreviation for the odd index set used throughout. -/
private abbrev q7 (m : ℕ) : Type := Fin (2 * (m + 1))
/-- Abbreviation for the odd matrix type used throughout. -/
private abbrev MM (K : Type u) (m : ℕ) : Type u := Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K
/-- Abbreviation for the even matrix type used throughout. -/
private abbrev MM2 (K : Type u) (m : ℕ) : Type u := Matrix (Fin (2 * m)) (Fin (2 * m)) K

namespace OMA.P467010

open OMA.S_mo_467010 Matrix Finset

variable {K : Type u} [Field K]

/-- The raw signed permutation sum. -/
noncomputable def P (m : ℕ) (A : MM2 K m) : K :=
  ∑ σ : Equiv.Perm (q6 m), ((Equiv.Perm.sign σ : ℤ) : K) *
    ∏ i : Fin m, A (σ (firstOfPair i)) (σ (secondOfPair i))

def e (m : ℕ) : Fin m × Fin 2 ≃ q6 m :=
  finProdFinEquiv.trans (finCongr (mul_comm m 2))

theorem e0 {m : ℕ} (i : Fin m) : e m (i, 0) = firstOfPair i := by
  apply Fin.ext; simp [e, firstOfPair]

theorem e1 {m : ℕ} (i : Fin m) : e m (i, 1) = secondOfPair i := by
  apply Fin.ext; simp [e, secondOfPair]; omega

theorem prod_pairs {m : ℕ} (f : q6 m → K) :
    ∏ j, f j = ∏ i : Fin m, f (firstOfPair i) * f (secondOfPair i) := by
  rw [← (e m).prod_comp, Fintype.prod_prod_type]
  simp [Fin.prod_univ_two, e0, e1]

def E (m : ℕ) (N : Type) : (q6 m → N) ≃ (Fin m → N × N) :=
  ((Equiv.arrowCongr (e m).symm (Equiv.refl N)).trans (Equiv.curry _ _ _)).trans
    (Equiv.piCongrRight fun _ => piFinTwoEquiv fun _ => N)

theorem E_apply {m : ℕ} {N : Type} (p : q6 m → N) (i : Fin m) :
    E m N p i = (p (firstOfPair i), p (secondOfPair i)) := by
  simp [E, Equiv.arrowCongr, e0, e1]

theorem T_expand {m : ℕ} (Q M : MM2 K m)
    (r : q6 m → q6 m) :
    ∏ i : Fin m, (Q * M * Qᵀ) (r (firstOfPair i)) (r (secondOfPair i)) =
      ∑ p : q6 m → q6 m, (∏ j, Q (r j) (p j)) *
        ∏ i : Fin m, M (p (firstOfPair i)) (p (secondOfPair i)) := by
  have hB : ∀ a b, (Q * M * Qᵀ) a b =
      ∑ kl : q6 m × q6 m, Q a kl.1 * Q b kl.2 * M kl.1 kl.2 := by
    intro a b
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hB]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine (Fintype.sum_equiv (E m (q6 m)) _ _ fun p => ?_).symm
  rw [prod_pairs, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [E_apply]

theorem L1 {m : ℕ} (Q M : MM2 K m) :
    P m (Q * M * Qᵀ) = Q.det * P m M := by
  unfold P
  simp_rw [T_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hdet : ∀ p : q6 m → q6 m,
      (∑ σ : Equiv.Perm (q6 m), ((Equiv.Perm.sign σ : ℤ) : K) *
        ((∏ j, Q (σ j) (p j)) * ∏ i : Fin m, M (p (firstOfPair i)) (p (secondOfPair i)))) =
      (Q.submatrix id p).det * ∏ i : Fin m, M (p (firstOfPair i)) (p (secondOfPair i)) := by
    intro p
    rw [Matrix.det_apply', Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.submatrix_apply, id]
    ring
  simp_rw [hdet]
  have hz : ∀ p : q6 m → q6 m, ¬ Function.Bijective p →
      (Q.submatrix id p).det = 0 := by
    intro p hp
    obtain ⟨i, j, hpij, hij⟩ : ∃ i j, p i = p j ∧ i ≠ j := by
      rw [← Finite.injective_iff_bijective, Function.Injective] at hp
      push Not at hp
      exact hp
    exact Matrix.det_zero_of_column_eq hij (fun k => by simp [hpij])
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter Function.Bijective))
    (fun p _ hp => by
      rw [hz p (by simpa using hp), zero_mul])]
  refine Finset.sum_bij (fun p h => Equiv.ofBijective p (Finset.mem_filter.1 h).2)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by injection h)
    (fun b _ => ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.bijective⟩,
      Equiv.coe_fn_injective rfl⟩) (fun p hp => ?_)
  have := Matrix.det_permute' (Equiv.ofBijective p (Finset.mem_filter.1 hp).2) Q
  simp only [Equiv.ofBijective_apply] at this ⊢
  rw [show (Q.submatrix id p) = Q.submatrix id (Equiv.ofBijective p (Finset.mem_filter.1 hp).2)
    from rfl, this]
  ring

end OMA.P467010

open scoped BigOperators

namespace Codex467010

open OMA.S_mo_467010

variable {K : Type*} [Field K]

private abbrev Perm (m : ℕ) := Equiv.Perm (q6 m)

private def weight {m : ℕ} (M : MM2 K m)
    (σ : Perm m) : K :=
  ((Equiv.Perm.sign σ : ℤ) : K) *
    ∏ i : Fin m, M (σ (firstOfPair i)) (σ (secondOfPair i))

/-- The signed permutation sum before dividing by the matching multiplicity. -/
noncomputable def raw (m : ℕ) (M : MM2 K m) : K :=
  ∑ σ : Perm m, weight M σ

private theorem first_inj {m : ℕ} : Function.Injective (@firstOfPair m) := by
  intro i j h
  have hv := congrArg Fin.val h
  dsimp [firstOfPair] at hv
  exact Fin.ext (by omega)

private theorem second_inj {m : ℕ} : Function.Injective (@secondOfPair m) := by
  intro i j h
  have hv := congrArg Fin.val h
  dsimp [secondOfPair] at hv
  exact Fin.ext (by omega)

private theorem first_ne_second {m : ℕ} (i j : Fin m) :
    firstOfPair i ≠ secondOfPair j := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [firstOfPair, secondOfPair] at hv
  omega

private def pairIsExtra {m : ℕ} (i j : q7 m) : Prop :=
  (i = extraLeft m ∧ j = extraRight m) ∨ (i = extraRight m ∧ j = extraLeft m)

private instance {m : ℕ} (i j : q7 m) : Decidable (pairIsExtra i j) := by
  unfold pairIsExtra
  infer_instance

/-- Zero the two entries of the final two-by-two antidiagonal. -/
noncomputable def clearBorder (m : ℕ)
    (M : MM K m) :
    MM K m := by
  classical
  exact fun i j ↦ if pairIsExtra i j then 0 else M i j

private abbrev marked {m : ℕ} (σ : Perm (m + 1)) (i : Fin (m + 1)) : Prop :=
  pairIsExtra (σ (firstOfPair i)) (σ (secondOfPair i))

private theorem marked_unique {m : ℕ} {σ : Perm (m + 1)}
    {i j : Fin (m + 1)} (hi : marked σ i) (hj : marked σ j) : i = j := by
  rcases hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hj with ⟨g₁, g₂⟩ | ⟨g₁, g₂⟩
  · exact first_inj (σ.injective (h₁.trans g₁.symm))
  · exact (first_ne_second i j (σ.injective (h₁.trans g₂.symm))).elim
  · exact (first_ne_second i j (σ.injective (h₁.trans g₂.symm))).elim
  · exact first_inj (σ.injective (h₁.trans g₁.symm))

private theorem weight_sub {m : ℕ}
    (M : MM K m) (σ : Perm (m + 1)) :
    weight M σ - weight (clearBorder m M) σ =
      ∑ i : Fin (m + 1), (if marked σ i then weight M σ else 0) := by
  classical
  by_cases h : ∃ i, marked σ i
  · obtain ⟨i, hi⟩ := h
    have hz : weight (clearBorder m M) σ = 0 := by
      unfold weight
      rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      · exact mul_zero _
      · simp [clearBorder, hi]
    rw [hz, sub_zero, Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      exact if_neg (fun h' ↦ hj (marked_unique h' hi))
    · simp
  · have hn (i : Fin (m + 1)) : ¬marked σ i := fun hi ↦ h ⟨i, hi⟩
    simp [weight, clearBorder, hn]

private def q2 {m : ℕ} (i j : Fin m) : Perm m :=
  Equiv.swap (firstOfPair i) (firstOfPair j) *
    Equiv.swap (secondOfPair i) (secondOfPair j)

private theorem q2_first {m : ℕ} (i j k : Fin m) :
    q2 i j (firstOfPair k) = firstOfPair (Equiv.swap i j k) := by
  simp only [q2, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (first_ne_second k i) (first_ne_second k j)]
  by_cases hi : k = i
  · subst k
    simp
  by_cases hj : k = j
  · subst k
    simp
  rw [Equiv.swap_apply_of_ne_of_ne (fun e ↦ hi (first_inj e)) (fun e ↦ hj (first_inj e)),
    Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem q2_second {m : ℕ} (i j k : Fin m) :
    q2 i j (secondOfPair k) = secondOfPair (Equiv.swap i j k) := by
  have h : Equiv.swap (secondOfPair i) (secondOfPair j) (secondOfPair k) =
      secondOfPair (Equiv.swap i j k) := by
    by_cases hi : k = i
    · subst k
      simp
    by_cases hj : k = j
    · subst k
      simp
    rw [Equiv.swap_apply_of_ne_of_ne (fun e ↦ hi (second_inj e))
      (fun e ↦ hj (second_inj e)), Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [q2, Equiv.Perm.mul_apply, h, Equiv.swap_apply_of_ne_of_ne
    (first_ne_second _ _).symm (first_ne_second _ _).symm]

private theorem sign_q2 {m : ℕ} (i j : Fin m) :
    Equiv.Perm.sign (q2 i j) = 1 := by
  by_cases h : i = j
  · subst j
    simp [q2]
  · simp [q2, Equiv.Perm.sign_swap (fun e ↦ h (first_inj e)),
      Equiv.Perm.sign_swap (fun e ↦ h (second_inj e))]

private theorem weight_q2 {m : ℕ} (M : MM2 K m)
    (σ : Perm m) (i j : Fin m) : weight M (σ * q2 i j) = weight M σ := by
  simp only [weight, map_mul, sign_q2, mul_one, Equiv.Perm.mul_apply,
    q2_first, q2_second]
  congr 1
  exact Fintype.prod_equiv (Equiv.swap i j) _ _ (fun _ ↦ rfl)

private noncomputable def slotSum {m : ℕ}
    (M : MM K m) (i : Fin (m + 1)) : K := by
  classical
  exact ∑ σ : Perm (m + 1), if marked σ i then weight M σ else 0

private theorem slotSum_eq {m : ℕ}
    (M : MM K m) (i j : Fin (m + 1)) :
    slotSum M i = slotSum M j := by
  classical
  unfold slotSum
  apply Fintype.sum_equiv (Equiv.mulRight (q2 i j))
  intro σ
  change (if marked σ i then weight M σ else 0) =
    if marked (σ * q2 i j) j then weight M (σ * q2 i j) else 0
  simp [weight_q2, pairIsExtra, Equiv.Perm.mul_apply, q2_first, q2_second]

private abbrev Forward {m : ℕ} (σ : Perm (m + 1)) : Prop :=
  σ (extraLeft m) = extraLeft m ∧ σ (extraRight m) = extraRight m

private abbrev Reverse {m : ℕ} (σ : Perm (m + 1)) : Prop :=
  σ (extraLeft m) = extraRight m ∧ σ (extraRight m) = extraLeft m

private theorem left_ne_right (m : ℕ) : extraLeft m ≠ extraRight m := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [extraLeft, extraRight] at hv
  omega

private theorem not_old {m : ℕ} {i : q7 m} (h : ¬i.val < 2 * m) :
    i = extraLeft m ∨ i = extraRight m := by
  have hi : i.val = 2 * m ∨ i.val = 2 * m + 1 := by have := i.isLt; omega
  exact hi.imp Fin.ext Fin.ext

private def oldEquiv (m : ℕ) :
    q6 m ≃ {i : q7 m // i.val < 2 * m} where
  toFun i := ⟨oldIndex i, i.isLt⟩
  invFun i := ⟨i.val.val, i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def q3 {m : ℕ} (σ : Perm m) : Perm (m + 1) :=
  σ.extendDomain (oldEquiv m)

private theorem q3_at {m : ℕ} (σ : Perm m) (i : q6 m) :
    q3 σ (oldIndex i) = oldIndex (σ i) := by
  exact Equiv.Perm.extendDomain_apply_image σ (oldEquiv m) i

private theorem q3_forward {m : ℕ} (σ : Perm m) : Forward (q3 σ) :=
  ⟨Equiv.Perm.extendDomain_apply_not_subtype σ (oldEquiv m) (by
      simp [extraLeft]),
    Equiv.Perm.extendDomain_apply_not_subtype σ (oldEquiv m) (by
      dsimp [extraRight]; omega)⟩

private theorem q3_sign {m : ℕ} (σ : Perm m) :
    Equiv.Perm.sign (q3 σ) = Equiv.Perm.sign σ :=
  Equiv.Perm.sign_extendDomain σ (oldEquiv m)

private theorem old_lt_of_forward {m : ℕ} {σ : Perm (m + 1)} (hσ : Forward σ)
    (i : q7 m) : (σ i).val < 2 * m ↔ i.val < 2 * m := by
  have hfix (r : q7 m) (hr : ¬r.val < 2 * m) : σ r = r := by
    rcases not_old hr with rfl | rfl
    · exact hσ.1
    · exact hσ.2
  constructor
  · intro h
    by_contra hn
    exact hn (by simpa [hfix i hn] using h)
  · intro h
    by_contra hn
    exact hn (by rwa [σ.injective (hfix (σ i) hn)])

private noncomputable def fixedEquiv (m : ℕ) : Perm m ≃ {σ : Perm (m + 1) // Forward σ} :=
  Equiv.ofBijective (fun σ ↦ ⟨q3 σ, q3_forward σ⟩) (by
    constructor
    · intro σ τ h
      ext i
      have he := congrArg (fun t : {σ : Perm (m + 1) // Forward σ} ↦ t.val (oldIndex i)) h
      change q3 σ (oldIndex i) = q3 τ (oldIndex i) at he
      rw [q3_at, q3_at] at he
      exact congrArg (fun j : q7 m ↦ j.val) he
    · intro σ
      let τ := (oldEquiv m).permCongr.symm (σ.val.subtypePerm (old_lt_of_forward σ.property))
      refine ⟨τ, Subtype.ext (Equiv.ext fun i ↦ ?_)⟩
      by_cases hi : i.val < 2 * m
      · let a : q6 m := ⟨i.val, hi⟩
        have ha : oldIndex a = i := rfl
        rw [← ha, q3_at]
        rfl
      · rcases not_old hi with rfl | rfl
        · exact (q3_forward τ).1.trans σ.property.1.symm
        · exact (q3_forward τ).2.trans σ.property.2.symm)

private def q4 {m : ℕ} (M : MM K m)
    (σ : Perm (m + 1)) : K :=
  ((Equiv.Perm.sign σ : ℤ) : K) *
    ∏ i : Fin m, M (σ (oldIndex (firstOfPair i))) (σ (oldIndex (secondOfPair i)))

private theorem q4_extend {m : ℕ}
    (M : MM K m) (σ : Perm m) :
    q4 M (q3 σ) = weight (fun i j ↦ M (oldIndex i) (oldIndex j)) σ := by
  simp [q4, weight, q3_sign, q3_at]

private theorem weight_last {m : ℕ}
    (M : MM K m) (σ : Perm (m + 1)) :
    weight M σ = q4 M σ * M (σ (extraLeft m)) (σ (extraRight m)) := by
  rw [weight, Fin.prod_univ_castSucc, ← mul_assoc]
  rfl

private def swapLast (m : ℕ) : Perm (m + 1) := Equiv.swap (extraLeft m) (extraRight m)

private theorem swapLast_old {m : ℕ} (i : q6 m) :
    swapLast m (oldIndex i) = oldIndex i := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    have hv := congrArg Fin.val h
    dsimp [oldIndex, extraLeft] at hv
    exact (Nat.ne_of_lt i.isLt) hv
  · intro h
    have hv := congrArg Fin.val h
    dsimp [oldIndex, extraRight] at hv
    omega

private theorem q4_swapLast {m : ℕ}
    (M : MM K m) (σ : Perm (m + 1)) :
    q4 M (σ * swapLast m) = -q4 M σ := by
  have hs : Equiv.Perm.sign (swapLast m) = -1 := Equiv.Perm.sign_swap (left_ne_right m)
  simp [q4, map_mul, hs, Equiv.Perm.mul_apply, swapLast_old]

private theorem orientedSum {m : ℕ}
    (M : MM K m) :
    (∑ σ : Perm (m + 1), if Forward σ then q4 M σ else 0) =
      raw m (fun i j ↦ M (oldIndex i) (oldIndex j)) := by
  classical
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun σ : Perm (m + 1) ↦ Forward σ) _ (fun _ ↦ by simp)]
  unfold raw
  apply Fintype.sum_equiv (fixedEquiv m).symm
  intro σ
  obtain ⟨τ, rfl⟩ := (fixedEquiv m).surjective σ
  rw [Equiv.symm_apply_apply]
  exact q4_extend M τ

private theorem antiOrientedSum {m : ℕ}
    (M : MM K m) :
    (∑ σ : Perm (m + 1), if Reverse σ then q4 M σ else 0) =
      -raw m (fun i j ↦ M (oldIndex i) (oldIndex j)) := by
  classical
  rw [← orientedSum M, ← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv (Equiv.mulRight (swapLast m))
  intro σ
  change (if Reverse σ then q4 M σ else 0) =
    -(if Forward (σ * swapLast m) then q4 M (σ * swapLast m) else 0)
  have he : Forward (σ * swapLast m) ↔ Reverse σ := by
    change ((σ * swapLast m) (extraLeft m) = extraLeft m ∧
      (σ * swapLast m) (extraRight m) = extraRight m) ↔
      (σ (extraLeft m) = extraRight m ∧ σ (extraRight m) = extraLeft m)
    simp [swapLast, Equiv.Perm.mul_apply, and_comm]
  simp only [he, q4_swapLast]
  split <;> simp

private theorem slotSum_last {m : ℕ}
    (M : MM K m) :
    slotSum M (Fin.last m) =
      (M (extraLeft m) (extraRight m) - M (extraRight m) (extraLeft m)) *
        raw m (fun i j ↦ M (oldIndex i) (oldIndex j)) := by
  classical
  unfold slotSum
  calc
    _ = (∑ σ : Perm (m + 1), if Forward σ then q4 M σ else 0) *
          M (extraLeft m) (extraRight m) +
        (∑ σ : Perm (m + 1), if Reverse σ then q4 M σ else 0) *
          M (extraRight m) (extraLeft m) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro σ _
      change (if Forward σ ∨ Reverse σ then weight M σ else 0) = _
      by_cases h₁ : Forward σ
      · have h₂ : ¬Reverse σ := fun h₂ ↦ left_ne_right m (h₁.1.symm.trans h₂.1)
        simp [h₁, h₂, weight_last]
      by_cases h₂ : Reverse σ
      · simp [h₁, h₂, weight_last]
      · simp [h₁, h₂]
    _ = _ := by rw [orientedSum, antiOrientedSum]; ring

/-- Split the raw sum according to whether the two final labels are paired together. -/
theorem bordering (m : ℕ)
    (M : MM K m) :
    raw (m + 1) M = raw (m + 1) (clearBorder m M) +
      ((m : K) + 1) * (M (extraLeft m) (extraRight m) - M (extraRight m) (extraLeft m)) *
        raw m (fun i j ↦ M (oldIndex i) (oldIndex j)) := by
  classical
  apply sub_eq_iff_eq_add'.mp
  calc
    raw (m + 1) M - raw (m + 1) (clearBorder m M) =
        ∑ i : Fin (m + 1), slotSum M i := by
      rw [raw, raw, ← Finset.sum_sub_distrib]
      simp only [weight_sub]
      exact Finset.sum_comm
    _ = ∑ _i : Fin (m + 1), slotSum M (Fin.last m) := by
      exact Finset.sum_congr rfl fun i _ ↦ slotSum_eq M i (Fin.last m)
    _ = _ := by simp [slotSum_last, Nat.cast_add, mul_assoc]

end Codex467010

namespace OMA.P467010

open OMA.S_mo_467010

variable {K : Type u} [Field K]

def zr (m : ℕ) (M : MM K m) :
    MM K m :=
  fun r s ↦ if (r = extraLeft m ∧ s = extraRight m) ∨
      (r = extraRight m ∧ s = extraLeft m) then 0 else M r s

theorem L2 (m : ℕ) (M : MM K m) :
    P (m + 1) M = P (m + 1) (zr m M) +
      ((m : K) + 1) * (M (extraLeft m) (extraRight m) - M (extraRight m) (extraLeft m)) *
        P m (fun i j ↦ M (oldIndex i) (oldIndex j)) := by
  exact Codex467010.bordering m M

end OMA.P467010

namespace OMA.P467010

open OMA.S_mo_467010 Matrix Finset

variable {K : Type u} [Field K]

theorem cong1 {m : ℕ} (M : MM2 K m) (t : q6 m)
    (β : q6 m → K) (hβ : β t = 0) :
    P m (fun r s => M r s + β r * M t s + β s * M r t + β r * β s * M t t) = P m M := by
  have hdet : (1 + replicateCol Unit β * replicateRow Unit (Pi.single t (1 : K))).det = 1 := by
    rw [Matrix.det_one_add_mul_comm, Matrix.det_unique]
    simp [Matrix.mul_apply, Pi.single_apply, hβ]
  have h := L1 (1 + replicateCol Unit β * replicateRow Unit (Pi.single t (1 : K))) M
  rw [hdet, one_mul] at h
  rw [← h]
  congr 1
  ext r s
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.transpose_apply,
    Matrix.replicateCol_apply, Matrix.replicateRow_apply, Finset.univ_unique,
    Finset.sum_singleton, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib, ite_mul,
    mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

theorem Pzero {m : ℕ} (M : MM2 K m) (t : q6 m)
    (h1 : ∀ s, M t s = 0) (h2 : ∀ r, M r t = 0) : P m M = 0 := by
  unfold P
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨⟨i, b⟩, hib⟩ := (e m).surjective (σ.symm t)
  have hz : ∏ i : Fin m, M (σ (firstOfPair i)) (σ (secondOfPair i)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · have ht : σ (firstOfPair i) = t := by
        rw [← e0 i]
        show σ (e m (i, 0)) = t
        rw [hib]; simp
      rw [ht, h1]
    · have ht : σ (secondOfPair i) = t := by
        rw [← e1 i]
        show σ (e m (i, 1)) = t
        rw [hib]; simp
      rw [ht, h2]
  rw [hz, mul_zero]

theorem old_ne_L {m : ℕ} (i : q6 m) : oldIndex i ≠ extraLeft m := by
  intro h; have := congrArg Fin.val h; simp [oldIndex, extraLeft] at this; omega

theorem old_ne_R {m : ℕ} (i : q6 m) : oldIndex i ≠ extraRight m := by
  intro h; have := congrArg Fin.val h; simp [oldIndex, extraRight] at this; omega

theorem L_ne_R (m : ℕ) : extraLeft m ≠ extraRight m := by
  intro h; have := congrArg Fin.val h; simp [extraLeft, extraRight] at this

theorem cases3 {m : ℕ} (r : q7 m) :
    (∃ i, r = oldIndex i) ∨ r = extraLeft m ∨ r = extraRight m := by
  by_cases h : r.val < 2 * m
  · exact Or.inl ⟨⟨r.val, h⟩, Fin.ext rfl⟩
  · by_cases h2 : r.val = 2 * m
    · exact Or.inr (Or.inl (Fin.ext h2))
    · exact Or.inr (Or.inr (Fin.ext (by have := r.isLt; simp [extraRight]; omega)))

theorem star (m : ℕ) (M : MM K m) (w : K) (hw : w ≠ 0)
    (hLR : M (extraLeft m) (extraRight m) = w) (hRL : M (extraRight m) (extraLeft m) = -w)
    (hLL : M (extraLeft m) (extraLeft m) = 0) (hRR : M (extraRight m) (extraRight m) = 0)
    (hL : ∀ s, M (extraLeft m) s = -M s (extraLeft m))
    (hR : ∀ s, M (extraRight m) s = -M s (extraRight m)) :
    P (m + 1) M = 2 * ((m : K) + 1) * w * P m (fun i j => M (oldIndex i) (oldIndex j) +
      (M (oldIndex i) (extraRight m) * M (oldIndex j) (extraLeft m) -
        M (oldIndex i) (extraLeft m) * M (oldIndex j) (extraRight m)) / w) := by
  have hne := L_ne_R m
  set eL := extraLeft m with heL
  set eR := extraRight m with heR
  set β : q7 m → K := fun r => if r = eL ∨ r = eR then 0 else M r eL / w with hβ
  set M1 : MM K m :=
    fun r s => M r s + β r * M eR s + β s * M r eR + β r * β s * M eR eR with hM1
  have hP1 : P (m + 1) M1 = P (m + 1) M := cong1 M eR β (by simp [hβ])
  set γ : q7 m → K := fun r => if r = eL ∨ r = eR then 0 else -M r eR / w with hγ
  set M2 : MM K m :=
    fun r s => M1 r s + γ r * M1 eL s + γ s * M1 r eL + γ r * γ s * M1 eL eL with hM2
  have hP2 : P (m + 1) M2 = P (m + 1) M1 := cong1 M1 eL γ (by simp [hγ])
  have hβL : β eL = 0 := by simp [hβ]
  have hβR : β eR = 0 := by simp [hβ]
  have hγL : γ eL = 0 := by simp [hγ]
  have hγR : γ eR = 0 := by simp [hγ]
  have hβo : ∀ i, β (oldIndex i) = M (oldIndex i) eL / w := by
    intro i; simp [hβ, heL, heR, old_ne_L, old_ne_R]
  have hγo : ∀ i, γ (oldIndex i) = -M (oldIndex i) eR / w := by
    intro i; simp [hγ, heL, heR, old_ne_L, old_ne_R]
  have row : ∀ s, M1 eL s = if s = eR then w else 0 := by
    intro s
    rcases cases3 s with ⟨i, rfl⟩ | rfl | rfl
    · rw [if_neg (old_ne_R i)]
      simp only [hM1, hβL, hβo, hLR, hRR, hL (oldIndex i)]
      field_simp
      ring
    · rw [if_neg hne]; simp only [hM1]; rw [hβL, hLL]; ring
    · rw [if_pos rfl]; simp only [hM1]; rw [hβL, hβR, hLR]; ring
  have col : ∀ r, M1 r eL = if r = eR then -w else 0 := by
    intro r
    rcases cases3 r with ⟨i, rfl⟩ | rfl | rfl
    · rw [if_neg (old_ne_R i)]
      simp only [hM1, hβL, hβo, hRL, hRR]
      field_simp
      ring
    · rw [if_neg hne]; simp only [hM1]; rw [hβL, hLL]; ring
    · rw [if_pos rfl]; simp only [hM1]; rw [hβL, hβR, hRL]; ring
  have row2 : ∀ s, M2 eL s = if s = eR then w else 0 := by
    intro s; simp only [hM2]; rw [hγL, row s, row eL, if_neg hne]; ring
  have col2 : ∀ r, M2 r eL = if r = eR then -w else 0 := by
    intro r; simp only [hM2]; rw [hγL, col r, row eL, if_neg hne]; ring
  have hz : P (m + 1) (zr m M2) = 0 := by
    refine Pzero _ eL (fun s => ?_) (fun r => ?_)
    · simp only [zr]
      split_ifs with h
      · rfl
      · rw [row2 s, if_neg]; intro hs; exact h (Or.inl ⟨rfl, hs⟩)
    · simp only [zr]
      split_ifs with h
      · rfl
      · rw [col2 r, if_neg]; intro hr; exact h (Or.inr ⟨hr, rfl⟩)
  have hold : (fun i j => M2 (oldIndex i) (oldIndex j)) = (fun i j : q6 m =>
      M (oldIndex i) (oldIndex j) + (M (oldIndex i) eR * M (oldIndex j) eL -
        M (oldIndex i) eL * M (oldIndex j) eR) / w) := by
    funext i j
    simp only [hM2]
    rw [row (oldIndex j), col (oldIndex i), row eL, if_neg (old_ne_R j), if_neg (old_ne_R i),
      if_neg hne]
    simp only [hM1, hβo, hRR, hR (oldIndex j)]
    field_simp
    ring
  rw [← hP1, ← hP2, L2 m M2, hz, row2 eR, col2 eR, if_pos rfl, if_pos rfl, hold]
  ring

theorem scale {m : ℕ} (d : q6 m → K) (N : MM2 K m) :
    P m (fun i j => d i * d j * N i j) = (∏ k, d k) * P m N := by
  unfold P
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, ← prod_pairs (fun j => d (σ j)), Equiv.prod_comp σ d]
  ring

def Bd {m : ℕ} (C : MM2 K m) (u v : q6 m → K) (w : K) :
    MM K m :=
  fun r s =>
    if hr : r.val < 2 * m then
      (if hs : s.val < 2 * m then C ⟨r.val, hr⟩ ⟨s.val, hs⟩
        else if s = extraLeft m then u ⟨r.val, hr⟩ else v ⟨r.val, hr⟩)
    else if hs : s.val < 2 * m then
      (if r = extraLeft m then -u ⟨s.val, hs⟩ else -v ⟨s.val, hs⟩)
    else if r = extraLeft m ∧ s = extraRight m then w
    else if r = extraRight m ∧ s = extraLeft m then -w else 0

theorem Lval (m : ℕ) : (extraLeft m).val = 2 * m := rfl
theorem Rval (m : ℕ) : (extraRight m).val = 2 * m + 1 := rfl
theorem Oval {m : ℕ} (i : q6 m) : (oldIndex i).val = i.val := rfl

theorem affine [CharZero K] {m : ℕ} (C : MM2 K m)
    (u v : q6 m → K) : ∃ α : K, ∀ s : K,
    P m (fun i j => C i j + s * (v i * u j - u i * v j)) = P m C + s * α := by
  have hne := L_ne_R m
  have hRL : extraRight m ≠ extraLeft m := fun h => hne h.symm
  have hm : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hOO : ∀ w i j, Bd C u v w (oldIndex i) (oldIndex j) = C i j := by
    intro w i j; simp [Bd, Oval]
  have hOL : ∀ w i, Bd C u v w (oldIndex i) (extraLeft m) = u i := by
    intro w i; simp [Bd, Oval, Lval]
  have hOR : ∀ w i, Bd C u v w (oldIndex i) (extraRight m) = v i := by
    intro w i; simp [Bd, Oval, Rval, hRL]
  have hLO : ∀ w i, Bd C u v w (extraLeft m) (oldIndex i) = -u i := by
    intro w i; simp [Bd, Oval, Lval]
  have hRO : ∀ w i, Bd C u v w (extraRight m) (oldIndex i) = -v i := by
    intro w i; simp [Bd, Oval, Rval, hRL]
  have hLR : ∀ w, Bd C u v w (extraLeft m) (extraRight m) = w := by
    intro w; simp [Bd, Lval, Rval]
  have hRLw : ∀ w, Bd C u v w (extraRight m) (extraLeft m) = -w := by
    intro w; simp [Bd, Lval, Rval, hRL]
  have hLL : ∀ w, Bd C u v w (extraLeft m) (extraLeft m) = 0 := by
    intro w; simp [Bd, Lval, hne, hRL]
  have hRR : ∀ w, Bd C u v w (extraRight m) (extraRight m) = 0 := by
    intro w; simp [Bd, Rval, hne, hRL]
  have hzr : ∀ w, zr m (Bd C u v w) = zr m (Bd C u v 1) := by
    intro w
    funext r s
    simp only [zr]
    split_ifs with h
    · rfl
    · rcases cases3 r with ⟨i, rfl⟩ | rfl | rfl <;> rcases cases3 s with ⟨j, rfl⟩ | rfl | rfl <;>
        first
        | simp [hOO, hOL, hOR, hLO, hRO, hLL, hRR]
        | exact absurd (Or.inl ⟨rfl, rfl⟩) h
        | exact absurd (Or.inr ⟨rfl, rfl⟩) h
  refine ⟨P (m + 1) (zr m (Bd C u v 1)) / (2 * ((m : K) + 1)), fun s => ?_⟩
  by_cases hs : s = 0
  · subst hs; simp
  · have h1 := star m (Bd C u v s⁻¹) s⁻¹ (inv_ne_zero hs) (hLR _) (hRLw _) (hLL _) (hRR _)
      (fun t => by
        rcases cases3 t with ⟨j, rfl⟩ | rfl | rfl
        · rw [hLO, hOL]
        · rw [hLL]; ring
        · rw [hLR, hRLw]; ring)
      (fun t => by
        rcases cases3 t with ⟨j, rfl⟩ | rfl | rfl
        · rw [hRO, hOR]
        · rw [hRLw, hLR]
        · rw [hRR]; ring)
    have h2 := L2 m (Bd C u v s⁻¹)
    rw [hzr, hLR, hRLw] at h2
    simp only [hOO, hOL, hOR] at h1 h2
    have h3 : (fun i j => C i j + (v i * u j - u i * v j) / s⁻¹) =
        (fun i j => C i j + s * (v i * u j - u i * v j)) := by
      funext i j; field_simp
    rw [h3, h2] at h1
    field_simp at h1 ⊢
    linear_combination -h1

theorem split {m : ℕ} (f : q7 m → K) :
    ∏ r, f r = (∏ i : q6 m, f (oldIndex i)) * f (extraLeft m) * f (extraRight m) := by
  have h := Fin.prod_univ_castSucc (n := 2 * m + 1) (M := K) f
  have h' := Fin.prod_univ_castSucc (n := 2 * m) (M := K)
    (fun i : Fin (2 * m + 1) => f (Fin.castSucc i))
  refine h.trans ?_
  rw [h']
  rfl

theorem vsplit {m : ℕ} (z : q7 m → K) :
    vandermondeProduct z = vandermondeProduct (fun i => z (oldIndex i)) *
      (∏ i : q6 m, (z (oldIndex i) - z (extraLeft m)) *
        (z (oldIndex i) - z (extraRight m))) * (z (extraLeft m) - z (extraRight m)) := by
  have hI : ∀ (n : ℕ) (r : Fin n) (g : Fin n → K),
      ∏ s ∈ Finset.Ioi r, g s = ∏ s, if r < s then g s else 1 := by
    intro n r g
    rw [← Finset.prod_filter]
    congr 1
    ext s; simp
  unfold vandermondeProduct
  simp_rw [hI]
  rw [split]
  simp_rw [split]
  have a1 : ∀ i j : q6 m, (oldIndex i < oldIndex j) ↔ i < j := by
    intro i j; rw [Fin.lt_def, Oval, Oval, Fin.lt_def]
  have a2 : ∀ i : q6 m, oldIndex i < extraLeft m := by
    intro i; rw [Fin.lt_def, Oval, Lval]; exact i.isLt
  have a3 : ∀ i : q6 m, oldIndex i < extraRight m := by
    intro i; rw [Fin.lt_def, Oval, Rval]; omega
  have a4 : ∀ i : q6 m, ¬ extraLeft m < oldIndex i := by
    intro i; rw [Fin.lt_def, Oval, Lval]; omega
  have a5 : ∀ i : q6 m, ¬ extraRight m < oldIndex i := by
    intro i; rw [Fin.lt_def, Oval, Rval]; omega
  have a6 : extraLeft m < extraRight m := by rw [Fin.lt_def, Lval, Rval]; omega
  simp only [a1, a2, a3, a4, a5, a6, if_true, if_false, lt_irrefl, not_lt_of_gt a6,
    Finset.prod_const_one, one_mul, mul_one, Finset.prod_mul_distrib]
  ring

theorem old_inj {m : ℕ} {i j : q6 m} (h : oldIndex i = oldIndex j) : i = j := by
  have h' := congrArg Fin.val h
  rw [Oval, Oval] at h'
  exact Fin.ext h'

end OMA.P467010

open OMA.S_mo_467010 OMA.P467010 in
theorem OMA.solution : type_of% @OMA.S_mo_467010.main := by
  intro K _ _ m _ z hz
  show pfaffian (m + 1) (original z) * vandermondeProduct z =
    (2 * pfaffian m (midpoint (fun i => z (oldIndex i)) (z (extraLeft m)) (z (extraRight m))) -
      pfaffian m (scaled (fun i => z (oldIndex i)) (z (extraLeft m)) (z (extraRight m)))) *
        vandermondeProduct (fun i => z (oldIndex i))
  have hab : z (extraLeft m) - z (extraRight m) ≠ 0 :=
    sub_ne_zero.mpr (fun h => L_ne_R m (hz h))
  have hxa : ∀ i, z (oldIndex i) - z (extraLeft m) ≠ 0 :=
    fun i => sub_ne_zero.mpr (fun h => old_ne_L i (hz h))
  have hxb : ∀ i, z (oldIndex i) - z (extraRight m) ≠ 0 :=
    fun i => sub_ne_zero.mpr (fun h => old_ne_R i (hz h))
  have hxx : ∀ i j : q6 m, i ≠ j → z (oldIndex i) - z (oldIndex j) ≠ 0 :=
    fun i j hij => sub_ne_zero.mpr (fun h => hij (old_inj (hz h)))
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hm1 : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hfac : ((m.factorial : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  obtain ⟨α, hα⟩ := affine (original (fun i => z (oldIndex i)))
    (fun i => (z (oldIndex i) - z (extraLeft m))⁻¹) (fun i => (z (oldIndex i) - z (extraRight m))⁻¹)
  have hskew : ∀ r s, original z r s = -original z s r := by
    intro r s
    unfold original
    by_cases h : r = s
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), neg_inv, neg_sub]
  have e1 : ∀ i j : q6 m, original z (oldIndex i) (oldIndex j) =
      original (fun i => z (oldIndex i)) i j := by
    intro i j
    unfold original
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (fun h' => h (old_inj h')), if_neg h]
  have e2 : ∀ i, original z (oldIndex i) (extraLeft m) =
      (z (oldIndex i) - z (extraLeft m))⁻¹ := by
    intro i; unfold original; rw [if_neg (old_ne_L i)]
  have e3 : ∀ i, original z (oldIndex i) (extraRight m) =
      (z (oldIndex i) - z (extraRight m))⁻¹ := by
    intro i; unfold original; rw [if_neg (old_ne_R i)]
  have hLR : original z (extraLeft m) (extraRight m) =
      (z (extraLeft m) - z (extraRight m))⁻¹ := by
    unfold original; rw [if_neg (L_ne_R m)]
  have hbig := star m (original z) (z (extraLeft m) - z (extraRight m))⁻¹ (inv_ne_zero hab)
    hLR (by rw [hskew, hLR]) (by simp [original]) (by simp [original])
    (fun s => hskew _ _) (fun s => hskew _ _)
  have hin : (fun i j : q6 m => original z (oldIndex i) (oldIndex j) +
      (original z (oldIndex i) (extraRight m) * original z (oldIndex j) (extraLeft m) -
        original z (oldIndex i) (extraLeft m) * original z (oldIndex j) (extraRight m)) /
          (z (extraLeft m) - z (extraRight m))⁻¹) =
      (fun i j => original (fun i => z (oldIndex i)) i j + (z (extraLeft m) - z (extraRight m)) *
        ((z (oldIndex i) - z (extraRight m))⁻¹ * (z (oldIndex j) - z (extraLeft m))⁻¹ -
          (z (oldIndex i) - z (extraLeft m))⁻¹ * (z (oldIndex j) - z (extraRight m))⁻¹)) := by
    funext i j
    rw [e1, e2, e2, e3, e3, div_inv_eq_mul]; ring
  rw [hin, hα] at hbig
  have hsc : scaled (fun i => z (oldIndex i)) (z (extraLeft m)) (z (extraRight m)) =
      (fun i j => ((z (oldIndex i) - z (extraLeft m)) * (z (oldIndex i) - z (extraRight m))) *
        ((z (oldIndex j) - z (extraLeft m)) * (z (oldIndex j) - z (extraRight m))) *
        (original (fun i => z (oldIndex i)) i j + 0 *
        ((z (oldIndex i) - z (extraRight m))⁻¹ * (z (oldIndex j) - z (extraLeft m))⁻¹ -
          (z (oldIndex i) - z (extraLeft m))⁻¹ * (z (oldIndex j) - z (extraRight m))⁻¹))) := by
    funext i j
    unfold scaled original
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg h]
      have := hxx i j h
      field_simp
      ring
  have hmid : midpoint (fun i => z (oldIndex i)) (z (extraLeft m)) (z (extraRight m)) =
      (fun i j => ((z (oldIndex i) - z (extraLeft m)) * (z (oldIndex i) - z (extraRight m))) *
        ((z (oldIndex j) - z (extraLeft m)) * (z (oldIndex j) - z (extraRight m))) *
        (original (fun i => z (oldIndex i)) i j + ((z (extraLeft m) - z (extraRight m)) / 2) *
        ((z (oldIndex i) - z (extraRight m))⁻¹ * (z (oldIndex j) - z (extraLeft m))⁻¹ -
          (z (oldIndex i) - z (extraLeft m))⁻¹ * (z (oldIndex j) - z (extraRight m))⁻¹))) := by
    funext i j
    unfold OMA.S_mo_467010.midpoint original
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]; ring
    · rw [if_neg h, if_neg h]
      have := hxx i j h
      have := hxa i
      have := hxa j
      have := hxb i
      have := hxb j
      field_simp
      ring
  have hPs := scale (fun i : q6 m =>
    (z (oldIndex i) - z (extraLeft m)) * (z (oldIndex i) - z (extraRight m)))
    (fun i j => original (fun i => z (oldIndex i)) i j + 0 *
        ((z (oldIndex i) - z (extraRight m))⁻¹ * (z (oldIndex j) - z (extraLeft m))⁻¹ -
          (z (oldIndex i) - z (extraLeft m))⁻¹ * (z (oldIndex j) - z (extraRight m))⁻¹))
  have hPm := scale (fun i : q6 m =>
    (z (oldIndex i) - z (extraLeft m)) * (z (oldIndex i) - z (extraRight m)))
    (fun i j => original (fun i => z (oldIndex i)) i j +
        ((z (extraLeft m) - z (extraRight m)) / 2) *
        ((z (oldIndex i) - z (extraRight m))⁻¹ * (z (oldIndex j) - z (extraLeft m))⁻¹ -
          (z (oldIndex i) - z (extraLeft m))⁻¹ * (z (oldIndex j) - z (extraRight m))⁻¹))
  rw [hα] at hPs hPm
  have p1 : pfaffian (m + 1) (original z) =
      P (m + 1) (original z) / ((2 : K) ^ (m + 1) * ((m + 1).factorial : K)) := rfl
  have p2 : ∀ A : MM2 K m,
      pfaffian m A = P m A / ((2 : K) ^ m * (m.factorial : K)) := fun _ => rfl
  rw [p1, p2, p2, hsc, hmid, hPs, hPm, hbig, vsplit z, Nat.factorial_succ]
  push_cast
  field_simp
  ring
