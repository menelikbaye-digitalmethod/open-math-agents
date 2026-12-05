import OMAStatements.S_oeis_a182319
import Mathlib.Tactic

namespace OMA.P_oeis_a182319

open OMA.S_oeis_a182319

private def rowWeight {m : ℕ} (r : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun b : Fin m => r b = true)).card

private def totOnes {m : ℕ} (M : Fin m → Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun p : Fin m × Fin m => M p.1 p.2 = true)).card

private def diagOnes {m : ℕ} (M : Fin m → Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => M i i = true)).card

private def ValidMat (m : ℕ) : Finset (Fin m → Fin m → Bool) :=
  Finset.univ.filter (fun M =>
    (∀ i j, M i j = true → i ≤ j) ∧ (∀ i, ∃ j, M i j = true))

private noncomputable def matGF (m : ℕ) : PowerSeries (Polynomial ℚ) :=
  ∑ M ∈ ValidMat m, PowerSeries.X ^ totOnes M * t ^ diagOnes M

private lemma diagOnes_le_totOnes {m : ℕ} (M : Fin m → Fin m → Bool) :
    diagOnes M ≤ totOnes M := by
  unfold diagOnes totOnes
  refine Finset.card_le_card_of_injOn (fun i => (i, i)) ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i _ j _ hij
    exact (Prod.mk.inj hij).1

private lemma coeff_zero_factor (i : ℕ) :
    PowerSeries.coeff 0 ((1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t) - 1) = 0 := by
  simp

private lemma coeff_prod_lt_zero {ι : Type*} (s : Finset ι)
    (f : ι → PowerSeries (Polynomial ℚ))
    (hf : ∀ i ∈ s, PowerSeries.coeff 0 (f i) = 0) :
    ∀ k < s.card, PowerSeries.coeff k (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro k hk
    simp at hk
  | @insert a s ha ih =>
    intro k hk
    rw [Finset.card_insert_of_notMem ha] at hk
    rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    replace hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
    · rw [h0, hf a (Finset.mem_insert_self a s), zero_mul]
    · have hp2 : p.2 < s.card := by omega
      rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) p.2 hp2, mul_zero]

private lemma coeff_term_eq_zero_of_le {n j : ℕ} (hn : 1 ≤ n) (hj : n ≤ j) :
    PowerSeries.coeff n (PowerSeries.X * t * (-1 : PowerSeries (Polynomial ℚ)) ^ j *
      ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t))) = 0 := by
  have h1 : PowerSeries.X * t * (-1 : PowerSeries (Polynomial ℚ)) ^ j *
      ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t)) =
      PowerSeries.X * (t * ((-1 : PowerSeries (Polynomial ℚ)) ^ j *
      ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t)))) := by
    ring
  rw [h1]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [PowerSeries.coeff_succ_X_mul]
  have hf : ∀ i ∈ Finset.Icc 1 j,
      PowerSeries.coeff 0 (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t)) = 0 := by
    intro i _
    simp
  have h0 : PowerSeries.coeff m (∏ i ∈ Finset.Icc 1 j,
      (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t))) = 0 := by
    apply coeff_prod_lt_zero _ _ hf
    simp only [Nat.card_Icc]
    omega
  have ht : t * ((-1 : PowerSeries (Polynomial ℚ)) ^ j *
      ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t))) =
      PowerSeries.C (Polynomial.X * (-1 : Polynomial ℚ) ^ j) *
      ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t)) := by
    simp only [t, map_mul, map_pow, map_neg, map_one]
    ring
  rw [ht, PowerSeries.coeff_C_mul, h0, mul_zero]

private lemma term_neg_pull (j : ℕ) :
    (-1 : PowerSeries (Polynomial ℚ)) ^ j *
      ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t)) =
      ∏ i ∈ Finset.Icc 1 j, ((1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t) - 1) := by
  have hc : (-1 : PowerSeries (Polynomial ℚ)) ^ j =
      ∏ _i ∈ Finset.Icc 1 j, (-1 : PowerSeries (Polynomial ℚ)) := by
    rw [Finset.prod_const, Nat.card_Icc]
    simp
  rw [hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  ring

private lemma rowWeight_succ {m : ℕ} (r : Fin (m + 1) → Bool) :
    rowWeight r = (if r 0 = true then 1 else 0) + rowWeight (fun i : Fin m => r i.succ) := by
  unfold rowWeight
  have hdisj :
      (0 : Fin (m + 1)) ∉ (Finset.univ.filter (fun i : Fin m => r i.succ = true)).image Fin.succ := by
    simp [Fin.succ_ne_zero]
  have hB : ((Finset.univ.filter (fun i : Fin m => r i.succ = true)).image Fin.succ).card =
      (Finset.univ.filter (fun i : Fin m => r i.succ = true)).card :=
    Finset.card_image_of_injective _ (Fin.succ_injective _)
  by_cases hr0 : r 0 = true
  · have hA : Finset.univ.filter (fun b : Fin (m + 1) => r b = true) =
        insert 0 ((Finset.univ.filter (fun i : Fin m => r i.succ = true)).image Fin.succ) := by
      ext b
      cases b using Fin.cases with
      | zero => simp [hr0, Fin.succ_ne_zero]
      | succ i => simp [Fin.succ_ne_zero]
    rw [hA, Finset.card_insert_of_notMem hdisj, hB, if_pos hr0]
    dsimp only
    omega
  · have hA : Finset.univ.filter (fun b : Fin (m + 1) => r b = true) =
        (Finset.univ.filter (fun i : Fin m => r i.succ = true)).image Fin.succ := by
      ext b
      cases b using Fin.cases with
      | zero => simp [hr0, Fin.succ_ne_zero]
      | succ i => simp
    rw [hA, hB, if_neg hr0, zero_add]

private lemma prod_one_add_X_eq (m : ℕ) :
    (∑ s : Fin m → Bool, (PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ rowWeight s) =
      (1 + PowerSeries.X) ^ m := by
  induction m with
  | zero =>
    simp [rowWeight, Finset.univ_unique]
  | succ m ih =>
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun s => (s 0, fun i => s i.succ)
        invFun := fun p => Fin.cases p.1 p.2
        left_inv := fun s => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun p => by ext <;> rfl }
    calc (∑ s : Fin (m + 1) → Bool, (PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ rowWeight s)
        = ∑ p : Bool × (Fin m → Bool),
            (PowerSeries.X : PowerSeries (Polynomial ℚ)) ^
              ((if p.1 = true then 1 else 0) + rowWeight p.2) := by
          refine Fintype.sum_equiv e _ _ (fun s => ?_)
          simp only [e, Equiv.coe_fn_mk, rowWeight_succ s]
      _ = ∑ b : Bool, ∑ r : Fin m → Bool,
            (PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ (if b = true then 1 else 0) *
              (PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ rowWeight r := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => ?_
          rw [pow_add]
      _ = (∑ b : Bool, (PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ (if b = true then 1 else 0)) *
            (∑ r : Fin m → Bool, (PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ rowWeight r) := by
          rw [Finset.sum_mul_sum]
      _ = (1 + (PowerSeries.X : PowerSeries (Polynomial ℚ))) * (1 + PowerSeries.X) ^ m := by
          rw [ih, Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true]
          simp only [pow_one, pow_zero]
          ring
      _ = (1 + (PowerSeries.X : PowerSeries (Polynomial ℚ))) ^ (m + 1) :=
          (pow_succ' _ m).symm

private lemma rowVec_gf (j : ℕ) :
    (∑ r ∈ (Finset.univ : Finset (Fin (j + 2) → Bool)).filter (fun r => ∃ b, r b = true),
      PowerSeries.X ^ rowWeight r * t ^ (if r 0 = true then 1 else 0)) =
      (1 + PowerSeries.X) ^ (j + 1) * (1 + PowerSeries.X * t) - 1 := by
  let e : (Fin (j + 2) → Bool) ≃ Bool × (Fin (j + 1) → Bool) :=
    { toFun := fun r => (r 0, fun i => r i.succ)
      invFun := fun p => Fin.cases p.1 p.2
      left_inv := fun r => by ext i; cases i using Fin.cases <;> rfl
      right_inv := fun p => by ext <;> rfl }
  have hall : (∑ r : Fin (j + 2) → Bool,
      PowerSeries.X ^ rowWeight r * t ^ (if r 0 = true then 1 else 0)) =
      (1 + PowerSeries.X) ^ (j + 1) * (1 + PowerSeries.X * t) := by
    calc (∑ r : Fin (j + 2) → Bool,
          PowerSeries.X ^ rowWeight r * t ^ (if r 0 = true then 1 else 0))
        = ∑ p : Bool × (Fin (j + 1) → Bool),
            (PowerSeries.X ^ (if p.1 = true then 1 else 0) * t ^ (if p.1 = true then 1 else 0)) *
              PowerSeries.X ^ rowWeight p.2 := by
          refine Fintype.sum_equiv e _ _ (fun r => ?_)
          simp only [e, Equiv.coe_fn_mk, rowWeight_succ r, pow_add]
          ring
      _ = (∑ b : Bool, PowerSeries.X ^ (if b = true then 1 else 0) * t ^ (if b = true then 1 else 0)) *
            (∑ s : Fin (j + 1) → Bool, PowerSeries.X ^ rowWeight s) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      _ = (1 + PowerSeries.X * t) * (1 + PowerSeries.X) ^ (j + 1) := by
          rw [prod_one_add_X_eq (j + 1), Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true]
          simp only [pow_one, pow_zero]
          ring
      _ = (1 + PowerSeries.X) ^ (j + 1) * (1 + PowerSeries.X * t) := mul_comm _ _
  let r0 : Fin (j + 2) → Bool := fun _ => false
  have hzero_val : PowerSeries.X ^ rowWeight r0 * t ^ (if r0 0 = true then 1 else 0) = 1 := by
    have hrw0 : rowWeight r0 = 0 := by simp [rowWeight, r0]
    simp [r0, hrw0]
  have hpart : Finset.univ = insert r0
      ((Finset.univ : Finset (Fin (j + 2) → Bool)).filter (fun r => ∃ b, r b = true)) := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases hex : ∃ b, r b = true
    · exact Or.inr hex
    · left
      ext b
      have hb := not_exists.mp hex b
      cases hrb : r b <;> simp_all [r0]
  have hnotmem : r0 ∉ (Finset.univ : Finset (Fin (j + 2) → Bool)).filter (fun r => ∃ b, r b = true) := by
    simp [r0]
  have hsum_split : (∑ r : Fin (j + 2) → Bool,
      PowerSeries.X ^ rowWeight r * t ^ (if r 0 = true then 1 else 0)) =
      1 + ∑ r ∈ (Finset.univ : Finset (Fin (j + 2) → Bool)).filter (fun r => ∃ b, r b = true),
        PowerSeries.X ^ rowWeight r * t ^ (if r 0 = true then 1 else 0) := by
    calc (∑ r : Fin (j + 2) → Bool,
          PowerSeries.X ^ rowWeight r * t ^ (if r 0 = true then 1 else 0))
        = ∑ r ∈ insert r0
            ((Finset.univ : Finset (Fin (j + 2) → Bool)).filter (fun r => ∃ b, r b = true)),
            PowerSeries.X ^ rowWeight r * t ^ (if r 0 = true then 1 else 0) := by
          rw [← hpart]
      _ = 1 + _ := by
          rw [Finset.sum_insert hnotmem, hzero_val]
  rw [hall] at hsum_split
  exact eq_sub_of_add_eq' hsum_split.symm

private lemma matGF_eq (j : ℕ) :
    matGF (j + 1) = PowerSeries.X * t *
      ∏ i ∈ Finset.Icc 1 j, ((1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t) - 1) := by
  induction j with
  | zero =>
    let M₁ : Fin 1 → Fin 1 → Bool := fun _ _ => true
    have hV : ValidMat 1 = {M₁} := by
      ext M
      simp only [ValidMat, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hrow⟩
        obtain ⟨b, hb⟩ := hrow 0
        ext i j
        have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        have hb0 : b = 0 := Subsingleton.elim b 0
        subst hi hj hb0
        exact hb
      · rintro rfl
        exact ⟨fun i j _ => by rw [Subsingleton.elim i j], fun i => ⟨i, rfl⟩⟩
    have ht1 : totOnes M₁ = 1 := by
      simp [totOnes, M₁]
    have hd1 : diagOnes M₁ = 1 := by
      simp [diagOnes, M₁]
    simp [matGF, hV, ht1, hd1]
  | succ j ih =>
    let RowVec := (Finset.univ : Finset (Fin (j + 2) → Bool)).filter (fun r => ∃ b, r b = true)
    let combine (r : Fin (j + 2) → Bool) (M' : Fin (j + 1) → Fin (j + 1) → Bool) :
        Fin (j + 2) → Fin (j + 2) → Bool :=
      Fin.cases r (fun a' => Fin.cases false (fun b' => M' a' b'))
    have hcomb_inj : ∀ p₁ ∈ RowVec ×ˢ ValidMat (j + 1), ∀ p₂ ∈ RowVec ×ˢ ValidMat (j + 1),
        combine p₁.1 p₁.2 = combine p₂.1 p₂.2 → p₁ = p₂ := by
      intro ⟨r₁, M₁⟩ _ ⟨r₂, M₂⟩ _ heq
      have hr : r₁ = r₂ := by
        ext b
        have := congrFun (congrFun heq 0) b
        simpa [combine] using this
      have hM : M₁ = M₂ := by
        ext a b
        have := congrFun (congrFun heq a.succ) b.succ
        simpa [combine] using this
      rw [hr, hM]
    have hbij : ValidMat (j + 2) = (RowVec ×ˢ ValidMat (j + 1)).image (fun p => combine p.1 p.2) := by
      ext M
      simp only [Finset.mem_image, Finset.mem_product, Prod.exists, ValidMat, Finset.mem_filter,
        Finset.mem_univ, true_and, RowVec]
      constructor
      · rintro ⟨hup, hrow⟩
        let r : Fin (j + 2) → Bool := M 0
        let M' : Fin (j + 1) → Fin (j + 1) → Bool := fun a b => M a.succ b.succ
        refine ⟨r, M', ⟨hrow 0, ?_, ?_⟩, ?_⟩
        · intro a b hab
          exact Fin.succ_le_succ_iff.mp (hup a.succ b.succ hab)
        · intro a
          obtain ⟨b, hb⟩ := hrow a.succ
          cases b using Fin.cases with
          | zero =>
            have := hup a.succ 0 hb
            exact absurd this (by simp)
          | succ b' => exact ⟨b', hb⟩
        · ext a b
          cases a using Fin.cases with
          | zero => rfl
          | succ a' =>
            cases b using Fin.cases with
            | zero =>
              simp only [combine, Fin.cases_succ, Fin.cases_zero]
              cases h0 : M a'.succ 0
              · rfl
              · exact absurd (hup a'.succ 0 h0) (by simp)
            | succ b' => rfl
      · rintro ⟨r, M', ⟨hr, hup', hrow'⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · intro a b hab
          cases a using Fin.cases with
          | zero => exact Fin.zero_le b
          | succ a' =>
            cases b using Fin.cases with
            | zero => simp [combine] at hab
            | succ b' => exact Fin.succ_le_succ_iff.mpr (hup' a' b' (by simpa [combine] using hab))
        · intro a
          cases a using Fin.cases with
          | zero => exact hr
          | succ a' =>
            obtain ⟨b', hb'⟩ := hrow' a'
            exact ⟨b'.succ, by simpa [combine] using hb'⟩
    have htot : ∀ r M', totOnes (combine r M') = rowWeight r + totOnes M' := by
      intro r M'
      unfold totOnes rowWeight
      let S_all := Finset.univ.filter (fun p : Fin (j + 2) × Fin (j + 2) => combine r M' p.1 p.2 = true)
      let S_top := (Finset.univ.filter (fun b : Fin (j + 2) => r b = true)).image
        (fun b => ((0 : Fin (j + 2)), b))
      let S_sub := (Finset.univ.filter (fun p : Fin (j + 1) × Fin (j + 1) => M' p.1 p.2 = true)).image
        (fun p => (p.1.succ, p.2.succ))
      have hdisj : Disjoint S_top S_sub := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [S_top, S_sub, Finset.mem_image] at hx1 hx2
        obtain ⟨b, _, rfl⟩ := hx1
        obtain ⟨p, _, hp⟩ := hx2
        exact Fin.succ_ne_zero p.1 (congrArg Prod.fst hp)
      have hunion : S_all = S_top ∪ S_sub := by
        ext ⟨a, b⟩
        simp only [S_all, S_top, S_sub, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_image, Prod.exists]
        cases a using Fin.cases with
        | zero =>
          constructor
          · intro h
            exact Or.inl ⟨b, by simpa [combine] using h, rfl⟩
          · rintro (⟨b', hb', hmk⟩ | ⟨a', b', _, hmk⟩)
            · have hb : b' = b := (Prod.mk.inj hmk).2
              subst hb
              simpa [combine] using hb'
            · exact absurd (congrArg Prod.fst hmk) (Fin.succ_ne_zero a')
        | succ a' =>
          cases b using Fin.cases with
          | zero =>
            constructor
            · intro h; simp [combine] at h
            · rintro (⟨_, _, hmk⟩ | ⟨a'', b'', _, hmk⟩)
              · exact absurd (congrArg Prod.fst hmk).symm (Fin.succ_ne_zero a')
              · exact absurd (congrArg Prod.snd hmk) (Fin.succ_ne_zero b'')
          | succ b' =>
            constructor
            · intro h
              exact Or.inr ⟨a', b', by simpa [combine] using h, rfl⟩
            · rintro (⟨_, _, hmk⟩ | ⟨a'', b'', hp, hmk⟩)
              · exact absurd (congrArg Prod.fst hmk).symm (Fin.succ_ne_zero a')
              · have ha : a'' = a' := Fin.succ_injective _ (Prod.mk.inj hmk).1
                have hb : b'' = b' := Fin.succ_injective _ (Prod.mk.inj hmk).2
                subst ha hb
                simpa [combine] using hp
      change S_all.card = (Finset.univ.filter (fun b : Fin (j + 2) => r b = true)).card +
        (Finset.univ.filter (fun p : Fin (j + 1) × Fin (j + 1) => M' p.1 p.2 = true)).card
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
      rw [Finset.card_image_of_injective _ (fun p q h =>
        Prod.ext (Fin.succ_injective _ (Prod.mk.inj h).1)
          (Fin.succ_injective _ (Prod.mk.inj h).2))]
    have hdiag : ∀ r M', diagOnes (combine r M') = (if r 0 = true then 1 else 0) + diagOnes M' := by
      intro r M'
      unfold diagOnes
      let D_all := Finset.univ.filter (fun i : Fin (j + 2) => combine r M' i i = true)
      let D_sub := (Finset.univ.filter (fun i : Fin (j + 1) => M' i i = true)).image Fin.succ
      have hdisj : (0 : Fin (j + 2)) ∉ D_sub := by simp [D_sub, Fin.succ_ne_zero]
      have hcard_sub : D_sub.card = (Finset.univ.filter (fun i : Fin (j + 1) => M' i i = true)).card :=
        Finset.card_image_of_injective _ (Fin.succ_injective _)
      by_cases hr0 : r 0 = true
      · have hD : D_all = insert 0 D_sub := by
          ext i
          cases i using Fin.cases with
          | zero => simp [D_all, D_sub, combine, hr0]
          | succ i' => simp [D_all, D_sub, combine]
        change D_all.card = (if r 0 = true then 1 else 0) +
          (Finset.univ.filter (fun i : Fin (j + 1) => M' i i = true)).card
        rw [hD, Finset.card_insert_of_notMem hdisj, hcard_sub, if_pos hr0]
        omega
      · have hD : D_all = D_sub := by
          ext i
          cases i using Fin.cases with
          | zero => simp [D_all, D_sub, combine, hr0]
          | succ i' => simp [D_all, D_sub, combine]
        change D_all.card = (if r 0 = true then 1 else 0) +
          (Finset.univ.filter (fun i : Fin (j + 1) => M' i i = true)).card
        rw [hD, hcard_sub, if_neg hr0, zero_add]
    have hgf_step : matGF (j + 2) =
        (∑ r ∈ RowVec, PowerSeries.X ^ rowWeight r * t ^ (if r 0 = true then 1 else 0)) *
          matGF (j + 1) := by
      unfold matGF
      rw [hbij, Finset.sum_image hcomb_inj, Finset.sum_product]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun M' _ => ?_
      rw [htot r M', hdiag r M', pow_add, pow_add]
      ring
    rw [hgf_step, rowVec_gf j, ih]
    have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : j + 1 ∉ Finset.Icc 1 j := by simp
    rw [hIcc, Finset.prod_insert hnot]
    ring

private lemma coeff_matGF (n m : ℕ) :
    PowerSeries.coeff n (matGF m) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (((ValidMat m).filter (fun M => totOnes M = n ∧ diagOnes M = k)).card : ℚ) *
          Polynomial.X ^ k := by
  unfold matGF
  rw [map_sum]
  have hterm : ∀ M : Fin m → Fin m → Bool,
      PowerSeries.coeff n (PowerSeries.X ^ totOnes M * t ^ diagOnes M) =
        if totOnes M = n then Polynomial.X ^ diagOnes M else 0 := by
    intro M
    have ht : t ^ diagOnes M = PowerSeries.C (Polynomial.X ^ diagOnes M) := by
      simp [t]
    rw [ht, mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases h : totOnes M = n
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hterm, ← Finset.sum_filter]
  have hpartition : (ValidMat m).filter (fun M => totOnes M = n) =
      ((Finset.range (n + 1)).biUnion fun k =>
        (ValidMat m).filter (fun M => totOnes M = n ∧ diagOnes M = k)) := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hM, htot⟩
      refine ⟨diagOnes M, ?_, hM, htot, rfl⟩
      have := diagOnes_le_totOnes M
      omega
    · rintro ⟨k, _, hM, htot, _⟩
      exact ⟨hM, htot⟩
  rw [hpartition, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hconst : ∀ M ∈ (ValidMat m).filter (fun M => totOnes M = n ∧ diagOnes M = k),
        Polynomial.X ^ diagOnes M = (Polynomial.X ^ k : Polynomial ℚ) := by
      intro M hM
      rw [(Finset.mem_filter.mp hM).2.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      ← map_natCast (Polynomial.C : ℚ →+* Polynomial ℚ)]
  · intro k₁ _ k₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro M hM₁ hM₂
    have hk₁ := (Finset.mem_filter.mp hM₁).2.2
    have hk₂ := (Finset.mem_filter.mp hM₂).2.2
    exact hne (hk₁.symm.trans hk₂)

end OMA.P_oeis_a182319

open OMA.S_oeis_a182319 OMA.P_oeis_a182319 in
theorem OMA.solution : type_of% @OMA.S_oeis_a182319.main := by
  intro n hn J hJ
  have hG_split : G J =
      (∑ j ∈ Finset.range n, PowerSeries.X * t * (-1 : PowerSeries (Polynomial ℚ)) ^ j *
        ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t))) +
      (∑ j ∈ Finset.Ico n J, PowerSeries.X * t * (-1 : PowerSeries (Polynomial ℚ)) ^ j *
        ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t))) := by
    unfold G
    rw [Finset.mul_sum]
    have hr : Finset.range J = Finset.range n ∪ Finset.Ico n J := by
      ext j
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hr, Finset.sum_union]
    · simp_rw [mul_assoc]
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
      omega
  rw [hG_split, map_add, map_sum, map_sum]
  have htail : ∑ j ∈ Finset.Ico n J,
      PowerSeries.coeff n (PowerSeries.X * t * (-1 : PowerSeries (Polynomial ℚ)) ^ j *
        ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact coeff_term_eq_zero_of_le hn (Finset.mem_Ico.mp hj).1
  rw [htail, add_zero]
  have hhead : ∀ j : ℕ,
      PowerSeries.X * t * (-1 : PowerSeries (Polynomial ℚ)) ^ j *
        ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t)) =
      matGF (j + 1) := by
    intro j
    rw [mul_assoc, term_neg_pull j, ← matGF_eq j]
  simp_rw [hhead, coeff_matGF]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrange : Finset.range (n + 1) = insert 0 ((Finset.range n).image (· + 1)) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hm
      cases m with
      | zero => exact Or.inl rfl
      | succ m' => exact Or.inr ⟨m', by omega, rfl⟩
    · rintro (rfl | ⟨a, ha, rfl⟩) <;> omega
  have h0not : 0 ∉ (Finset.range n).image (· + 1) := by simp
  have hT_eq : T n k = ∑ j ∈ Finset.range n,
      ((ValidMat (j + 1)).filter (fun M => totOnes M = n ∧ diagOnes M = k)).card := by
    unfold T
    rw [hrange, Finset.sum_insert h0not, Finset.sum_image (fun a _ b _ h => by omega)]
    have hm0 : ((Finset.univ : Finset (Fin 0 → Fin 0 → Bool)).filter (fun M =>
        (∀ i j, M i j = true → i ≤ j) ∧ (∀ i, ∃ j, M i j = true) ∧
        (Finset.univ.filter (fun p : Fin 0 × Fin 0 => M p.1 p.2 = true)).card = n ∧
        (Finset.univ.filter (fun i => M i i = true)).card = k)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro M _ ⟨_, _, htot, _⟩
      simp at htot
      omega
    rw [hm0, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ValidMat, Finset.filter_filter]
    simp only [totOnes, diagOnes, and_assoc]
  rw [hT_eq, Nat.cast_sum, map_sum, Finset.sum_mul]
