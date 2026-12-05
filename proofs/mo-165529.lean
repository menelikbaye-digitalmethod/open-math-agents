import OMAStatements.S_mo_165529

namespace OMA_mo_165529

open Finset Filter OMA.S_mo_165529
open scoped Topology ENNReal

/-! ### Part 1: Unshifted reciprocal has infinite mean -/

lemma q9 (n : ℕ) : inversions (1 : Perm n) = 0 := by
  unfold inversions
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with h
  · exact absurd h.2 (not_lt_of_gt h.1)
  · rfl

lemma q6 (n : ℕ) : unshifted n = ⊤ := by
  unfold unshifted
  have hsum : (∑ σ : Perm n, ((inversions σ : ℝ≥0∞))⁻¹) = ⊤ := by
    rw [eq_top_iff]
    calc
      (⊤ : ℝ≥0∞) = ((inversions (1 : Perm n) : ℝ≥0∞))⁻¹ := by
        simp [q9]
      _ ≤ ∑ σ : Perm n, ((inversions σ : ℝ≥0∞))⁻¹ :=
        Finset.single_le_sum (f := fun σ : Perm n => ((inversions σ : ℝ≥0∞))⁻¹)
          (fun _ _ => bot_le) (Finset.mem_univ (1 : Perm n))
  rw [hsum]
  exact ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)

/-! ### Part 2: Inversion-digit bijection `Fin (n + 1) × Perm n ≃ Perm (n + 1)` -/

def q37 {n : ℕ} (p : Fin (n + 1)) (τ : Perm n) : Perm (n + 1) :=
  (finSuccEquiv' (0 : Fin (n + 1))).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' p).symm)

lemma q11 {n : ℕ} (p : Fin (n + 1)) (τ : Perm n) :
    q37 p τ 0 = p := by
  simp [q37]

lemma q12 {n : ℕ} (p : Fin (n + 1)) (τ : Perm n) (i : Fin n) :
    q37 p τ i.succ = p.succAbove (τ i) := by
  have h0 : (0 : Fin (n + 1)).succAbove i = i.succ := congrFun Fin.succAbove_zero i
  have hf : finSuccEquiv' (0 : Fin (n + 1)) i.succ = some i := by
    rw [← h0]
    exact finSuccEquiv'_succAbove (0 : Fin (n + 1)) i
  simp only [q37, Equiv.trans_apply, hf, Equiv.optionCongr_apply, Option.map_some,
    finSuccEquiv'_symm_some]

lemma q3 (n : ℕ) :
    Function.Bijective (fun q : Fin (n + 1) × Perm n => q37 q.1 q.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨p₁, τ₁⟩ ⟨p₂, τ₂⟩ h
    have hp : p₁ = p₂ := by
      have h0 := congrArg (fun σ => σ 0) h
      simpa [q11] using h0
    subst hp
    ext : 1
    · rfl
    · ext i
      have hi := congrArg (fun σ => σ i.succ) h
      simp only [q12] at hi
      exact congrArg Fin.val (Fin.succAbove_right_injective hi)
  · simp [Perm, Fintype.card_perm, Nat.factorial_succ]

noncomputable def q13 (n : ℕ) : Fin (n + 1) × Perm n ≃ Perm (n + 1) :=
  Equiv.ofBijective _ (q3 n)

lemma q27 (n : ℕ) : ∀ k ≤ n, (∑ x : Fin n, if x.val < k then (1 : ℕ) else 0) = k := by
  induction n with
  | zero =>
    intro k hk
    simp
    omega
  | succ n ih =>
    intro k hk
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hkn : k ≤ n
    · have hlast : ¬(n < k) := by omega
      rw [if_neg hlast, add_zero]
      exact ih k hkn
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      have hall : ∀ x : Fin n, x.val < n + 1 := fun x => by omega
      simp [hall]

lemma q1 {n : ℕ} (p : Fin (n + 1)) (x : Fin n) :
    p.succAbove x < p ↔ x.val < p.val := by
  unfold Fin.succAbove
  split_ifs with h
  · constructor
    · intro _; exact h
    · intro _; exact h
  · constructor
    · intro hlt
      exact absurd (lt_of_le_of_lt (not_lt.mp h) Fin.castSucc_lt_succ) (not_lt.mpr (le_of_lt hlt))
    · intro hlt
      exact absurd hlt h

lemma q2 {n : ℕ} (p : Fin (n + 1)) (τ : Perm n) :
    inversions (q37 p τ) = p.val + inversions τ := by
  unfold inversions
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    have h0 : ¬((0 : Fin (n + 1)) < 0 ∧ q37 p τ 0 < q37 p τ 0) := by simp
    simp only [h0, ↓reduceIte, zero_add]
    have hpos : ∀ j : Fin n, (0 : Fin (n + 1)) < j.succ := fun j => Fin.succ_pos j
    simp only [hpos, true_and, q11, q12]
    rw [Equiv.sum_comp τ (fun x : Fin n => if p.succAbove x < p then (1 : ℕ) else 0)]
    simp_rw [q1]
    exact q27 n p.val (Nat.le_of_lt_succ p.isLt)
  · apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_succ]
    have h0 : ¬(i.succ < 0 ∧ q37 p τ 0 < q37 p τ i.succ) := by simp
    simp only [h0, ↓reduceIte, zero_add]
    apply Finset.sum_congr rfl
    intro j _
    simp only [q12, Fin.succ_lt_succ_iff, Fin.succAbove_lt_succAbove_iff]

lemma q19 (n : ℕ) (g : ℕ → ℝ) :
    average (n + 1) (fun σ => g (inversions σ)) =
      (∑ p : Fin (n + 1), average n (fun τ => g (p.val + inversions τ))) / ((n + 1 : ℕ) : ℝ) := by
  unfold average
  rw [← Equiv.sum_comp (q13 n)]
  simp only [q13, Equiv.ofBijective_apply, q2]
  rw [Fintype.sum_prod_type]
  rw [← Finset.sum_div]
  rw [div_div, Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℝ)]

/-! ### Part 3: Power sums and digit moments -/

lemma q28 (n : ℕ) : (∑ p : Fin (n + 1), (p.val : ℝ) ^ 0) = (n : ℝ) + 1 := by
  simp

lemma q29 (n : ℕ) :
    (∑ p : Fin (n + 1), (p.val : ℝ) ^ 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma q30 (n : ℕ) :
    (∑ p : Fin (n + 1), (p.val : ℝ) ^ 2) = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma q31 (n : ℕ) :
    (∑ p : Fin (n + 1), (p.val : ℝ) ^ 3) = (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma q32 (n : ℕ) :
    (∑ p : Fin (n + 1), (p.val : ℝ) ^ 4) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (3 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) / 30 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma q33 (n : ℕ) :
    (∑ p : Fin (n + 1), (p.val : ℝ) ^ 5) =
      (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) - 1) / 12 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma q34 (n : ℕ) :
    (∑ p : Fin (n + 1), (p.val : ℝ) ^ 6) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) *
        (3 * (n : ℝ) ^ 4 + 6 * (n : ℝ) ^ 3 - 3 * (n : ℝ) + 1) / 42 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma q35 (n : ℕ) :
    (∑ p : Fin (n + 1), (p.val : ℝ) ^ 7) =
      (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 *
        (3 * (n : ℝ) ^ 4 + 6 * (n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 4 * (n : ℝ) + 2) / 24 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma q36 (n : ℕ) :
    (∑ p : Fin (n + 1), (p.val : ℝ) ^ 8) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) *
        (5 * (n : ℝ) ^ 6 + 15 * (n : ℝ) ^ 5 + 5 * (n : ℝ) ^ 4 - 15 * (n : ℝ) ^ 3 -
          (n : ℝ) ^ 2 + 9 * (n : ℝ) - 3) / 90 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

noncomputable def q23 (k n : ℕ) : ℝ :=
  (∑ p : Fin (n + 1), ((p.val : ℝ) - (n : ℝ) / 2) ^ k) / ((n + 1 : ℕ) : ℝ)

lemma q7 (n : ℕ) : q23 0 n = 1 := by
  unfold q23
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [hne]

lemma q8 (r n : ℕ) : q23 (2 * r + 1) n = 0 := by
  unfold q23
  have hsum : (∑ p : Fin (n + 1), ((p.val : ℝ) - (n : ℝ) / 2) ^ (2 * r + 1)) = 0 := by
    have hrev :
        (∑ p : Fin (n + 1), ((p.val : ℝ) - (n : ℝ) / 2) ^ (2 * r + 1)) =
        -(∑ p : Fin (n + 1), ((p.val : ℝ) - (n : ℝ) / 2) ^ (2 * r + 1)) := by
      rw [← Finset.sum_neg_distrib]
      rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (n + 1)))]
      apply Finset.sum_congr rfl
      intro p _
      have hval : ((Fin.rev p).val : ℝ) = (n : ℝ) - (p.val : ℝ) := by
        have hle : p.val ≤ n := Nat.le_of_lt_succ p.isLt
        have hv : (Fin.rev p).val = n - p.val := by simp [Fin.val_rev]
        rw [hv, Nat.cast_sub hle]
      simp only [Fin.revPerm_apply, hval]
      have hneg : ((n : ℝ) - (p.val : ℝ) - (n : ℝ) / 2) = -((p.val : ℝ) - (n : ℝ) / 2) := by ring
      rw [hneg, Odd.neg_pow ⟨r, rfl⟩]
    linarith
  simp [hsum]

lemma q14 (n : ℕ) : q23 2 n = (n : ℝ) * ((n : ℝ) + 2) / 12 := by
  unfold q23
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hexp : ∀ p : Fin (n + 1), ((p.val : ℝ) - (n : ℝ) / 2) ^ 2 =
      (p.val : ℝ) ^ 2 - (n : ℝ) * (p.val : ℝ) ^ 1 + ((n : ℝ) ^ 2 / 4) * (p.val : ℝ) ^ 0 :=
    fun p => by ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    q28, q29, q30]
  push_cast
  field_simp
  ring

lemma q15 (n : ℕ) :
    q23 4 n = (n : ℝ) * ((n : ℝ) + 2) * (3 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 4) / 240 := by
  unfold q23
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hexp : ∀ p : Fin (n + 1), ((p.val : ℝ) - (n : ℝ) / 2) ^ 4 =
      (p.val : ℝ) ^ 4
      - (2 * (n : ℝ)) * (p.val : ℝ) ^ 3
      + (3 / 2 * (n : ℝ) ^ 2) * (p.val : ℝ) ^ 2
      - ((n : ℝ) ^ 3 / 2) * (p.val : ℝ) ^ 1
      + ((n : ℝ) ^ 4 / 16) * (p.val : ℝ) ^ 0 :=
    fun p => by ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    q28, q29, q30, q31, q32]
  push_cast
  field_simp
  ring

lemma q16 (n : ℕ) :
    q23 6 n =
      (n : ℝ) * ((n : ℝ) + 2) *
        (3 * (n : ℝ) ^ 4 + 12 * (n : ℝ) ^ 3 - 24 * (n : ℝ) + 16) / 1344 := by
  unfold q23
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hexp : ∀ p : Fin (n + 1), ((p.val : ℝ) - (n : ℝ) / 2) ^ 6 =
      (p.val : ℝ) ^ 6
      - (3 * (n : ℝ)) * (p.val : ℝ) ^ 5
      + (15 / 4 * (n : ℝ) ^ 2) * (p.val : ℝ) ^ 4
      - (5 / 2 * (n : ℝ) ^ 3) * (p.val : ℝ) ^ 3
      + (15 / 16 * (n : ℝ) ^ 4) * (p.val : ℝ) ^ 2
      - (3 / 16 * (n : ℝ) ^ 5) * (p.val : ℝ) ^ 1
      + ((n : ℝ) ^ 6 / 64) * (p.val : ℝ) ^ 0 :=
    fun p => by ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    q28, q29, q30, q31, q32, q33, q34]
  push_cast
  field_simp
  ring

lemma q17 (n : ℕ) :
    q23 8 n =
      (n : ℝ) * ((n : ℝ) + 2) *
        (5 * (n : ℝ) ^ 6 + 30 * (n : ℝ) ^ 5 + 20 * (n : ℝ) ^ 4 - 120 * (n : ℝ) ^ 3 -
          16 * (n : ℝ) ^ 2 + 288 * (n : ℝ) - 192) / 11520 := by
  unfold q23
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hexp : ∀ p : Fin (n + 1), ((p.val : ℝ) - (n : ℝ) / 2) ^ 8 =
      (p.val : ℝ) ^ 8
      - (4 * (n : ℝ)) * (p.val : ℝ) ^ 7
      + (7 * (n : ℝ) ^ 2) * (p.val : ℝ) ^ 6
      - (7 * (n : ℝ) ^ 3) * (p.val : ℝ) ^ 5
      + (35 / 8 * (n : ℝ) ^ 4) * (p.val : ℝ) ^ 4
      - (7 / 4 * (n : ℝ) ^ 5) * (p.val : ℝ) ^ 3
      + (7 / 16 * (n : ℝ) ^ 6) * (p.val : ℝ) ^ 2
      - ((n : ℝ) ^ 7 / 16) * (p.val : ℝ) ^ 1
      + ((n : ℝ) ^ 8 / 256) * (p.val : ℝ) ^ 0 :=
    fun p => by ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    q28, q29, q30, q31, q32, q33, q34,
    q35, q36]
  push_cast
  field_simp
  ring

/-! ### Part 4: Centered moments `M k n` of the inversion count -/

noncomputable def M (k n : ℕ) : ℝ :=
  average n (fun σ => ((inversions σ : ℝ) - (n : ℝ) * ((n : ℝ) - 1) / 4) ^ k)

lemma q24 (n : ℕ) (f g : Perm n → ℝ) :
    average n (fun σ => f σ + g σ) = average n f + average n g := by
  simp [average, Finset.sum_add_distrib, add_div]

lemma q25 (n : ℕ) (f g : Perm n → ℝ) :
    average n (fun σ => f σ - g σ) = average n f - average n g := by
  simp [average, Finset.sum_sub_distrib, sub_div]

lemma q18 (n : ℕ) (c : ℝ) : average n (fun _ => c) = c := by
  unfold average
  have hne : (n.factorial : ℝ) ≠ 0 := by positivity
  simp [Perm, Fintype.card_perm, hne]

lemma q4 (n : ℕ) (f : Perm n → ℝ) (c : ℝ) :
    average n (fun σ => f σ * c) = average n f * c := by
  simp [average, ← Finset.sum_mul, div_mul_eq_mul_div]

lemma q26 {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → Perm n → ℝ) :
    average n (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, average n (f i) := by
  unfold average
  rw [Finset.sum_comm, Finset.sum_div]

lemma q20 {n : ℕ} {f g : Perm n → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    average n f ≤ average n g := by
  unfold average
  apply div_le_div_of_nonneg_right
  · exact Finset.sum_le_sum (fun σ _ => h σ)
  · positivity

lemma q38 (k : ℕ) (hk : 0 < k) : M k 0 = 0 := by
  unfold M average
  have hinv : ∀ σ : Perm 0, inversions σ = 0 := fun σ => by
    simp [inversions]
  simp [hinv, zero_pow (Nat.ne_of_gt hk)]

lemma q39 (n : ℕ) : M 0 n = 1 := by
  simpa [M] using q18 n 1

lemma q40 (k n : ℕ) :
    M k (n + 1) =
      ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * M r n * q23 (k - r) n := by
  unfold M
  rw [q19 n (fun m => ((m : ℝ) - ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 4) ^ k)]
  have hstep : ∀ (p : Fin (n + 1)) (τ : Perm n),
      (((p.val + inversions τ : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 4) ^ k =
      ∑ r ∈ Finset.range (k + 1),
        (((inversions τ : ℝ) - (n : ℝ) * ((n : ℝ) - 1) / 4) ^ r) *
        (((p.val : ℝ) - (n : ℝ) / 2) ^ (k - r) * (k.choose r : ℝ)) := by
    intro p τ
    have hsplit :
        (((p.val + inversions τ : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 4) =
        ((inversions τ : ℝ) - (n : ℝ) * ((n : ℝ) - 1) / 4) + ((p.val : ℝ) - (n : ℝ) / 2) := by
      push_cast
      ring
    rw [hsplit, add_pow]
    apply Finset.sum_congr rfl
    intro r _
    ring
  simp_rw [hstep, q26, q4]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  have hfac : ∀ p : Fin (n + 1),
      M r n * (((p.val : ℝ) - (n : ℝ) / 2) ^ (k - r) * (k.choose r : ℝ)) =
      ((k.choose r : ℝ) * M r n) * ((p.val : ℝ) - (n : ℝ) / 2) ^ (k - r) :=
    fun p => by ring
  change (∑ p : Fin (n + 1),
      M r n * (((p.val : ℝ) - (n : ℝ) / 2) ^ (k - r) * (k.choose r : ℝ))) / ((n + 1 : ℕ) : ℝ) = _
  simp_rw [hfac, ← Finset.mul_sum]
  rw [mul_div_assoc]
  rfl

lemma M_1 (n : ℕ) : M 1 n = 0 := by
  induction n with
  | zero => exact q38 1 (by omega)
  | succ n ih =>
    rw [q40]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h1 : q23 1 n = 0 := q8 0 n
    simp [q39, ih, h1]

lemma M_2 (n : ℕ) : M 2 n = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) + 5) / 72 := by
  induction n with
  | zero => simp [q38 2 (by omega)]
  | succ n ih =>
    rw [q40]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    have h1 : q23 1 n = 0 := q8 0 n
    rw [q39, M_1, q7, q14, h1, ih]
    ring

lemma M_3 (n : ℕ) : M 3 n = 0 := by
  induction n with
  | zero => exact q38 3 (by omega)
  | succ n ih =>
    rw [q40]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h1 : q23 1 n = 0 := q8 0 n
    have h3 : q23 3 n = 0 := q8 1 n
    simp [q39, M_1, ih, h1, h3]

lemma M_4 (n : ℕ) :
    M 4 n =
      (n : ℝ) * ((n : ℝ) - 1) *
        (100 * (n : ℝ) ^ 4 + 328 * (n : ℝ) ^ 3 - 127 * (n : ℝ) ^ 2 - 997 * (n : ℝ) - 372) /
        43200 := by
  induction n with
  | zero => simp [q38 4 (by omega)]
  | succ n ih =>
    rw [q40]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose]
    have h1 : q23 1 n = 0 := q8 0 n
    have h3 : q23 3 n = 0 := q8 1 n
    rw [q39, M_1, M_2, M_3, q7, q14, q15, h1, h3, ih]
    ring

lemma M_5 (n : ℕ) : M 5 n = 0 := by
  induction n with
  | zero => exact q38 5 (by omega)
  | succ n ih =>
    rw [q40]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h1 : q23 1 n = 0 := q8 0 n
    have h3 : q23 3 n = 0 := q8 1 n
    have h5 : q23 5 n = 0 := q8 2 n
    simp [q39, M_1, M_3, ih, h1, h3, h5]

lemma M_6 (n : ℕ) :
    M 6 n =
      (n : ℝ) * ((n : ℝ) - 1) *
        (9800 * (n : ℝ) ^ 7 + 32732 * (n : ℝ) ^ 6 - 42010 * (n : ℝ) ^ 5 -
          230695 * (n : ℝ) ^ 4 - 72460 * (n : ℝ) ^ 3 + 400733 * (n : ℝ) ^ 2 +
          391500 * (n : ℝ) + 118080) / 30481920 := by
  induction n with
  | zero => simp [q38 6 (by omega)]
  | succ n ih =>
    rw [q40]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose]
    have h1 : q23 1 n = 0 := q8 0 n
    have h3 : q23 3 n = 0 := q8 1 n
    have h5 : q23 5 n = 0 := q8 2 n
    rw [q39, M_1, M_2, M_3, M_4, M_5, q7, q14, q15,
      q16, h1, h3, h5, ih]
    ring

lemma M_7 (n : ℕ) : M 7 n = 0 := by
  induction n with
  | zero => exact q38 7 (by omega)
  | succ n ih =>
    rw [q40]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h1 : q23 1 n = 0 := q8 0 n
    have h3 : q23 3 n = 0 := q8 1 n
    have h5 : q23 5 n = 0 := q8 2 n
    have h7 : q23 7 n = 0 := q8 3 n
    simp [q39, M_1, M_3, M_5, ih, h1, h3, h5, h7]

lemma M_8 (n : ℕ) :
    M 8 n =
      (n : ℝ) * ((n : ℝ) - 1) *
        (490000 * (n : ℝ) ^ 10 + 1313200 * (n : ℝ) ^ 9 - 4396152 * (n : ℝ) ^ 8 -
          15952512 * (n : ℝ) ^ 7 + 4246473 * (n : ℝ) ^ 6 + 62414373 * (n : ℝ) ^ 5 +
          59298827 * (n : ℝ) ^ 4 - 49258153 * (n : ℝ) ^ 3 - 138803688 * (n : ℝ) ^ 2 -
          113130288 * (n : ℝ) - 33747840) / 7838208000 := by
  induction n with
  | zero => simp [q38 8 (by omega)]
  | succ n ih =>
    rw [q40]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose]
    have h1 : q23 1 n = 0 := q8 0 n
    have h3 : q23 3 n = 0 := q8 1 n
    have h5 : q23 5 n = 0 := q8 2 n
    have h7 : q23 7 n = 0 := q8 3 n
    rw [q39, M_1, M_2, M_3, M_4, M_5, M_6, M_7, q7, q14,
      q15, q16, q17, h1, h3, h5, h7, ih]
    ring

/-! ### Part 5: 8th-order expansion and uniform bound for all `n ≥ 2` -/

lemma q21 {μ x : ℝ} (hμ : μ ≠ 0) (hμx : μ + x ≠ 0) :
    (μ + x)⁻¹ =
      μ⁻¹ - x ^ 1 / μ ^ 2 + x ^ 2 / μ ^ 3 - x ^ 3 / μ ^ 4 + x ^ 4 / μ ^ 5 - x ^ 5 / μ ^ 6 +
        x ^ 6 / μ ^ 7 - x ^ 7 / μ ^ 8 + x ^ 8 / (μ ^ 8 * (μ + x)) := by
  field_simp
  ring

lemma q5 (n : ℕ) (hn : 2 ≤ n) :
    let μ : ℝ := (n : ℝ) * ((n : ℝ) - 1) / 4 + 1
    let trunc : ℝ := μ⁻¹ + M 2 n / μ ^ 3 + M 4 n / μ ^ 5 + M 6 n / μ ^ 7
    trunc ≤ reciprocal n ∧ reciprocal n ≤ trunc + M 8 n / μ ^ 8 := by
  dsimp only
  let μ : ℝ := (n : ℝ) * ((n : ℝ) - 1) / 4 + 1
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hμ_pos : 0 < μ := by
    have : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    show 0 < (n : ℝ) * ((n : ℝ) - 1) / 4 + 1
    linarith
  have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
  let x : Perm n → ℝ := fun σ => (inversions σ : ℝ) - (n : ℝ) * ((n : ℝ) - 1) / 4
  have hMpow : ∀ k : ℕ, average n (fun σ => x σ ^ k) = M k n := fun _ => rfl
  have hμx : ∀ σ : Perm n, μ + x σ = (inversions σ : ℝ) + 1 := fun σ => by
    show ((n : ℝ) * ((n : ℝ) - 1) / 4 + 1) + ((inversions σ : ℝ) - (n : ℝ) * ((n : ℝ) - 1) / 4) = _
    ring
  have hμx_ge1 : ∀ σ : Perm n, (1 : ℝ) ≤ μ + x σ := fun σ => by
    rw [hμx σ]
    have : (0 : ℝ) ≤ (inversions σ : ℝ) := Nat.cast_nonneg _
    linarith
  have hμx_pos : ∀ σ : Perm n, 0 < μ + x σ := fun σ => lt_of_lt_of_le zero_lt_one (hμx_ge1 σ)
  have hrec_eq :
      reciprocal n =
        (μ⁻¹ + M 2 n / μ ^ 3 + M 4 n / μ ^ 5 + M 6 n / μ ^ 7) +
        average n (fun σ => x σ ^ 8 / (μ ^ 8 * (μ + x σ))) := by
    have hpt : ∀ σ : Perm n, ((inversions σ : ℝ) + 1)⁻¹ =
        (μ⁻¹ - x σ ^ 1 / μ ^ 2 + x σ ^ 2 / μ ^ 3 - x σ ^ 3 / μ ^ 4 +
          x σ ^ 4 / μ ^ 5 - x σ ^ 5 / μ ^ 6 + x σ ^ 6 / μ ^ 7 - x σ ^ 7 / μ ^ 8) +
        x σ ^ 8 / (μ ^ 8 * (μ + x σ)) := fun σ => by
      rw [← hμx σ]
      exact q21 hμ_ne (ne_of_gt (hμx_pos σ))
    unfold reciprocal
    simp_rw [hpt]
    rw [q24]
    congr 1
    simp only [div_eq_mul_inv]
    rw [q25, q24, q25, q24, q25, q24, q25,
      q18]
    simp only [q4, hMpow, M_1, M_3, M_5, M_7]
    ring
  rw [hrec_eq]
  constructor
  · have hrem_nonneg : 0 ≤ average n (fun σ => x σ ^ 8 / (μ ^ 8 * (μ + x σ))) := by
      have h0 : (0 : ℝ) = average n (fun _ => 0) := (q18 n 0).symm
      rw [h0]
      apply q20
      intro σ
      have h1 : 0 ≤ x σ ^ 8 := by positivity
      have h2 : 0 < μ ^ 8 * (μ + x σ) := mul_pos (pow_pos hμ_pos 8) (hμx_pos σ)
      exact div_nonneg h1 (le_of_lt h2)
    linarith
  · have hrem_le : average n (fun σ => x σ ^ 8 / (μ ^ 8 * (μ + x σ))) ≤ M 8 n / μ ^ 8 := by
      have hM8 : M 8 n / μ ^ 8 = average n (fun σ => x σ ^ 8 / μ ^ 8) := by
        simp only [div_eq_mul_inv, q4, hMpow]
      rw [hM8]
      apply q20
      intro σ
      have hnum : 0 ≤ x σ ^ 8 := by positivity
      have hden1 : 0 < μ ^ 8 := pow_pos hμ_pos 8
      have hden2 : μ ^ 8 ≤ μ ^ 8 * (μ + x σ) :=
        le_mul_of_one_le_right (le_of_lt hden1) (hμx_ge1 σ)
      exact div_le_div_of_nonneg_left hnum hden1 hden2
    linarith

lemma q22 (n : ℕ) (hn : 2 ≤ n) :
    |reciprocal n - (4 / (n : ℝ) ^ 2 + 52 / (9 * (n : ℝ) ^ 3))| ≤ 100 / (n : ℝ) ^ 4 := by
  obtain ⟨hlow, hhigh⟩ := q5 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  set x : ℝ := (m : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg m
  have hn_eq : ((2 + m : ℕ) : ℝ) = x + 2 := by push_cast; ring
  have hD_pos : 0 < x ^ 2 + 3 * x + 6 := by positivity
  have hnx_pos : 0 < x + 2 := by positivity
  rw [abs_le]
  constructor
  · have hstep :
        -(100 / ((2 + m : ℕ) : ℝ) ^ 4) ≤
          (((((2 + m : ℕ) : ℝ) * (((2 + m : ℕ) : ℝ) - 1) / 4 + 1)⁻¹ +
            M 2 (2 + m) / (((2 + m : ℕ) : ℝ) * (((2 + m : ℕ) : ℝ) - 1) / 4 + 1) ^ 3 +
            M 4 (2 + m) / (((2 + m : ℕ) : ℝ) * (((2 + m : ℕ) : ℝ) - 1) / 4 + 1) ^ 5 +
            M 6 (2 + m) / (((2 + m : ℕ) : ℝ) * (((2 + m : ℕ) : ℝ) - 1) / 4 + 1) ^ 7) -
          (4 / ((2 + m : ℕ) : ℝ) ^ 2 + 52 / (9 * ((2 + m : ℕ) : ℝ) ^ 3))) := by
      rw [M_2, M_4, M_6, hn_eq]
      rw [← sub_nonneg]
      have hden_pos : 0 < 297675 * (x + 2) ^ 4 * (x ^ 2 + 3 * x + 6) ^ 7 := by positivity
      rw [← mul_nonneg_iff_of_pos_right hden_pos]
      have hid :
          (((((x + 2) * (x + 2 - 1) / 4 + 1)⁻¹ +
            (x + 2) * (x + 2 - 1) * (2 * (x + 2) + 5) / 72 / ((x + 2) * (x + 2 - 1) / 4 + 1) ^ 3 +
            (x + 2) * (x + 2 - 1) *
              (100 * (x + 2) ^ 4 + 328 * (x + 2) ^ 3 - 127 * (x + 2) ^ 2 - 997 * (x + 2) - 372) /
              43200 / ((x + 2) * (x + 2 - 1) / 4 + 1) ^ 5 +
            (x + 2) * (x + 2 - 1) *
              (9800 * (x + 2) ^ 7 + 32732 * (x + 2) ^ 6 - 42010 * (x + 2) ^ 5 -
                230695 * (x + 2) ^ 4 - 72460 * (x + 2) ^ 3 + 400733 * (x + 2) ^ 2 +
                391500 * (x + 2) + 118080) / 30481920 /
              ((x + 2) * (x + 2 - 1) / 4 + 1) ^ 7) -
            (4 / (x + 2) ^ 2 + 52 / (9 * (x + 2) ^ 3))) -
            -(100 / (x + 2) ^ 4)) * (297675 * (x + 2) ^ 4 * (x ^ 2 + 3 * x + 6) ^ 7) =
          29282400 * x ^ 14 + 611183468 * x ^ 13 + 6686105272 * x ^ 12 +
            48904086444 * x ^ 11 + 263830028920 * x ^ 10 + 1100556830900 * x ^ 9 +
            3645335549448 * x ^ 8 + 9720648142372 * x ^ 7 + 20991144227144 * x ^ 6 +
            36624608078160 * x ^ 5 + 51066339881120 * x ^ 4 + 55494283612864 * x ^ 3 +
            44852808410496 * x ^ 2 + 24428259816192 * x + 7036598822400 := by
        have hμeq : (x + 2) * (x + 2 - 1) / 4 + 1 = (x ^ 2 + 3 * x + 6) / 4 := by ring
        rw [hμeq]
        field_simp
        ring
      rw [hid]
      positivity
    linarith
  · have hstep :
        (((((2 + m : ℕ) : ℝ) * (((2 + m : ℕ) : ℝ) - 1) / 4 + 1)⁻¹ +
            M 2 (2 + m) / (((2 + m : ℕ) : ℝ) * (((2 + m : ℕ) : ℝ) - 1) / 4 + 1) ^ 3 +
            M 4 (2 + m) / (((2 + m : ℕ) : ℝ) * (((2 + m : ℕ) : ℝ) - 1) / 4 + 1) ^ 5 +
            M 6 (2 + m) / (((2 + m : ℕ) : ℝ) * (((2 + m : ℕ) : ℝ) - 1) / 4 + 1) ^ 7 +
            M 8 (2 + m) / (((2 + m : ℕ) : ℝ) * (((2 + m : ℕ) : ℝ) - 1) / 4 + 1) ^ 8) -
          (4 / ((2 + m : ℕ) : ℝ) ^ 2 + 52 / (9 * ((2 + m : ℕ) : ℝ) ^ 3))) ≤
          100 / ((2 + m : ℕ) : ℝ) ^ 4 := by
      rw [M_2, M_4, M_6, M_8, hn_eq]
      rw [← sub_nonneg]
      have hden_pos : 0 < 13395375 * (x + 2) ^ 4 * (x ^ 2 + 3 * x + 6) ^ 8 := by positivity
      rw [← mul_nonneg_iff_of_pos_right hden_pos]
      have hid :
          (100 / (x + 2) ^ 4 -
            (((((x + 2) * (x + 2 - 1) / 4 + 1)⁻¹ +
              (x + 2) * (x + 2 - 1) * (2 * (x + 2) + 5) / 72 / ((x + 2) * (x + 2 - 1) / 4 + 1) ^ 3 +
              (x + 2) * (x + 2 - 1) *
                (100 * (x + 2) ^ 4 + 328 * (x + 2) ^ 3 - 127 * (x + 2) ^ 2 - 997 * (x + 2) - 372) /
                43200 / ((x + 2) * (x + 2 - 1) / 4 + 1) ^ 5 +
              (x + 2) * (x + 2 - 1) *
                (9800 * (x + 2) ^ 7 + 32732 * (x + 2) ^ 6 - 42010 * (x + 2) ^ 5 -
                  230695 * (x + 2) ^ 4 - 72460 * (x + 2) ^ 3 + 400733 * (x + 2) ^ 2 +
                  391500 * (x + 2) + 118080) / 30481920 /
                ((x + 2) * (x + 2 - 1) / 4 + 1) ^ 7 +
              (x + 2) * (x + 2 - 1) *
                (490000 * (x + 2) ^ 10 + 1313200 * (x + 2) ^ 9 - 4396152 * (x + 2) ^ 8 -
                  15952512 * (x + 2) ^ 7 + 4246473 * (x + 2) ^ 6 + 62414373 * (x + 2) ^ 5 +
                  59298827 * (x + 2) ^ 4 - 49258153 * (x + 2) ^ 3 - 138803688 * (x + 2) ^ 2 -
                  113130288 * (x + 2) - 33747840) / 7838208000 /
                ((x + 2) * (x + 2 - 1) / 4 + 1) ^ 8) -
              (4 / (x + 2) ^ 2 + 52 / (9 * (x + 2) ^ 3))))) *
            (13395375 * (x + 2) ^ 4 * (x ^ 2 + 3 * x + 6) ^ 8) =
          1306487000 * x ^ 16 + 30993061540 * x ^ 15 + 383962842004 * x ^ 14 +
            3217554474132 * x ^ 13 + 20246220775556 * x ^ 12 + 100763183495468 * x ^ 11 +
            407855042566556 * x ^ 10 + 1361243980924316 * x ^ 9 + 3766602061659188 * x ^ 8 +
            8638516253378304 * x ^ 7 + 16344215779218496 * x ^ 6 + 25260273525619072 * x ^ 5 +
            31351382085136256 * x ^ 4 + 30347668661234688 * x ^ 3 + 21768954569938944 * x ^ 2 +
            10452313803156480 * x + 2599880685696000 := by
        have hμeq : (x + 2) * (x + 2 - 1) / 4 + 1 = (x ^ 2 + 3 * x + 6) / 4 := by ring
        rw [hμeq]
        field_simp
        ring
      rw [hid]
      positivity
    linarith

/-! ### Part 6: Limit clause -/

lemma q10 :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * (reciprocal n - 4 / (n : ℝ) ^ 2)) atTop (𝓝 (52 / 9 : ℝ)) := by
  have hzero : Tendsto (fun n : ℕ => (100 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 100
  rw [Metric.tendsto_atTop] at hzero ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hzero ε hε
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hdist : dist ((100 : ℝ) / (n : ℝ)) 0 < ε := hN n hnN
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (by norm_num) hn_pos)] at hdist
  rw [Real.dist_eq]
  have hb := q22 n hn2
  have hmul :
      |(n : ℝ) ^ 3 * (reciprocal n - 4 / (n : ℝ) ^ 2) - 52 / 9| ≤ 100 / (n : ℝ) := by
    have heq :
        (n : ℝ) ^ 3 * (reciprocal n - 4 / (n : ℝ) ^ 2) - 52 / 9 =
        (n : ℝ) ^ 3 * (reciprocal n - (4 / (n : ℝ) ^ 2 + 52 / (9 * (n : ℝ) ^ 3))) := by
      field_simp
      ring
    rw [heq, abs_mul, abs_of_pos (pow_pos hn_pos 3)]
    calc
      (n : ℝ) ^ 3 * |reciprocal n - (4 / (n : ℝ) ^ 2 + 52 / (9 * (n : ℝ) ^ 3))|
          ≤ (n : ℝ) ^ 3 * (100 / (n : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hb (le_of_lt (pow_pos hn_pos 3))
      _ = 100 / (n : ℝ) := by field_simp
  exact lt_of_le_of_lt hmul hdist

theorem main_proof :
    (∀ n : ℕ, unshifted n = ⊤) ∧
    (∀ n : ℕ, 2 ≤ n → |reciprocal n - (4 / (n : ℝ) ^ 2 + 52 / (9 * (n : ℝ) ^ 3))| ≤ 100 / (n : ℝ) ^ 4) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * (reciprocal n - 4 / (n : ℝ) ^ 2)) atTop (𝓝 (52 / 9 : ℝ)) :=
  ⟨q6, q22, q10⟩

end OMA_mo_165529

theorem OMA.solution : type_of% @OMA.S_mo_165529.main := OMA_mo_165529.main_proof
