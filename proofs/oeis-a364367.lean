import OMAStatements.S_oeis_a364367


namespace PartMotzkin

def IsTopsidePeaklessMotzkin (n : ℕ) (w : Fin n → ℤ) : Prop :=
  (∀ j : Fin n, w j = 1 ∨ w j = 0 ∨ w j = -1) ∧
    (∀ i : ℕ, i ≤ n → 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i), w j) ∧
    ∑ j, w j = 0 ∧
    ∀ j k : Fin n, k.val = j.val + 1 → ¬ (w j = 1 ∧ w k = -1)

noncomputable def A004148 (n : ℕ) : ℕ :=
  Set.ncard {w : Fin n → ℤ | IsTopsidePeaklessMotzkin n w}

private abbrev Motzkin (n : ℕ) := {w : Fin n → ℤ // IsTopsidePeaklessMotzkin n w}

private instance instFiniteMotzkin (n : ℕ) : Finite (Motzkin n) := by
  refine Finite.of_injective
    (fun (w : Motzkin n) (j : Fin n) =>
      (⟨w.1 j, by
        rcases w.2.1 j with h | h | h <;> simp [h]⟩ : ({1, 0, -1} : Finset ℤ))) ?_
  intro a b hab
  ext j
  exact congrArg Subtype.val (congrFun hab j)

private lemma card_motzkin (k : ℕ) : A004148 k = Nat.card (Motzkin k) := by
  rw [A004148, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))

private def pref {n : ℕ} (w : Fin n → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i), w j

private lemma pref_zero {n : ℕ} (w : Fin n → ℤ) : pref w 0 = 0 := by
  simp [pref]

private lemma pref_eq_sum {n : ℕ} (w : Fin n → ℤ) : pref w n = ∑ j, w j := by
  simp [pref]

private lemma pref_succ {n : ℕ} (w : Fin n → ℤ) {i : ℕ} (hi : i < n) :
    pref w (i + 1) = pref w i + w ⟨i, hi⟩ := by
  have hfilt : Finset.univ.filter (fun j : Fin n => j.val < i + 1) =
      insert ⟨i, hi⟩ (Finset.univ.filter (fun j : Fin n => j.val < i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [pref, hfilt, Finset.sum_insert]
  · rw [add_comm]; rfl
  · simp

private lemma pref_self_sub_one {j : ℕ} (hj : 0 < j) (w : Fin j → ℤ) :
    pref w j = pref w (j - 1) + w ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ := by
  have hfilt : Finset.univ.filter (fun i : Fin j => i.val < j) =
      insert ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩
        (Finset.univ.filter (fun i : Fin j => i.val < j - 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [pref, hfilt, Finset.sum_insert]
  · rw [add_comm]; rfl
  · simp

private lemma pref_congr {n m : ℕ} (w : Fin n → ℤ) (u : Fin m → ℤ) :
    ∀ i, i ≤ n → i ≤ m →
      (∀ k (hk1 : k < n) (hk2 : k < m), k < i → w ⟨k, hk1⟩ = u ⟨k, hk2⟩) →
      pref w i = pref u i
  | 0, _, _, _ => by simp [pref_zero]
  | i + 1, hn, hm, h => by
      rw [pref_succ w hn, pref_succ u hm]
      have ih := pref_congr w u i (by omega) (by omega)
        (fun k hk1 hk2 hk => h k hk1 hk2 (by omega))
      rw [ih, h i hn hm (Nat.lt_succ_self i)]

private lemma pref_shift {n m : ℕ} (w : Fin n → ℤ) (u : Fin m → ℤ) (a : ℕ) :
    ∀ r, a + r ≤ n → r ≤ m →
      (∀ k (hk1 : a + k < n) (hk2 : k < m), k < r → w ⟨a + k, hk1⟩ = u ⟨k, hk2⟩) →
      pref w (a + r) = pref w a + pref u r
  | 0, _, _, _ => by simp [pref_zero]
  | r + 1, hn, hm, h => by
      have h1 : a + (r + 1) = (a + r) + 1 := by omega
      rw [h1, pref_succ w (by omega), pref_succ u (by omega)]
      have ih := pref_shift w u a r (by omega) (by omega)
        (fun k hk1 hk2 hk => h k hk1 hk2 (by omega))
      rw [ih, h r (by omega) (by omega) (Nat.lt_succ_self r)]
      ring

private lemma motzkin_last_ne_one {n : ℕ} (w : Motzkin (n + 1)) :
    w.1 ⟨n, Nat.lt_succ_self n⟩ ≠ 1 := by
  intro h1
  have hsum : pref w.1 (n + 1) = 0 := by rw [pref_eq_sum]; exact w.2.2.2.1
  rw [pref_succ w.1 (Nat.lt_succ_self n), h1] at hsum
  have hnn := w.2.2.1 n (Nat.le_succ n)
  change 0 ≤ pref w.1 n at hnn
  omega

private lemma motzkin_first_ne_neg_one {j : ℕ} (hj : 0 < j) (u : Motzkin j) :
    u.1 ⟨0, hj⟩ ≠ -1 := by
  have hnn := u.2.2.1 1 hj
  change 0 ≤ pref u.1 1 at hnn
  rw [pref_succ u.1 hj, pref_zero] at hnn
  omega

private lemma motzkin_last_ne_one_pos {j : ℕ} (hj : 0 < j) (u : Motzkin j) :
    u.1 ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ ≠ 1 := by
  intro h1
  have hsum : pref u.1 j = 0 := by rw [pref_eq_sum]; exact u.2.2.2.1
  rw [pref_self_sub_one hj u.1, h1] at hsum
  have hnn := u.2.2.1 (j - 1) (Nat.sub_le j 1)
  change 0 ≤ pref u.1 (j - 1) at hnn
  omega

private def snocZero {n : ℕ} (u : Motzkin n) : Motzkin (n + 1) :=
  ⟨fun i => if h : i.val < n then u.1 ⟨i.val, h⟩ else 0, by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs with h
      · exact u.2.1 ⟨i.val, h⟩
      · right; left; rfl
    · intro i hi
      change 0 ≤ pref _ i
      rcases Nat.eq_or_lt_of_le hi with rfl | hi_lt
      · rw [pref_succ _ (Nat.lt_succ_self n)]
        have hcongr : pref (fun i : Fin (n + 1) => if h : i.val < n then u.1 ⟨i.val, h⟩ else 0) n =
            pref u.1 n :=
          pref_congr _ u.1 n (Nat.le_succ n) le_rfl (fun k hk1 _ hk => by simp [hk])
        rw [hcongr, pref_eq_sum, u.2.2.2.1]
        simp
      · have hle : i ≤ n := Nat.lt_succ_iff.mp hi_lt
        have hcongr : pref (fun i : Fin (n + 1) => if h : i.val < n then u.1 ⟨i.val, h⟩ else 0) i =
            pref u.1 i :=
          pref_congr _ u.1 i hi hle (fun k hk1 _ hk => by simp [Nat.lt_of_lt_of_le hk hle])
        rw [hcongr]
        exact u.2.2.1 i hle
    · rw [← pref_eq_sum, pref_succ _ (Nat.lt_succ_self n)]
      have hcongr : pref (fun i : Fin (n + 1) => if h : i.val < n then u.1 ⟨i.val, h⟩ else 0) n =
          pref u.1 n :=
        pref_congr _ u.1 n (Nat.le_succ n) le_rfl (fun k hk1 _ hk => by simp [hk])
      rw [hcongr, pref_eq_sum, u.2.2.2.1]
      simp
    · intro j k hjk
      dsimp only
      split_ifs with hj hk
      · exact u.2.2.2.2 ⟨j.val, hj⟩ ⟨k.val, hk⟩ hjk
      · simp
      · exfalso; omega
      · simp⟩

private def dropLast {n : ℕ} (w : Motzkin (n + 1)) (hw : w.1 ⟨n, Nat.lt_succ_self n⟩ = 0) :
    Motzkin n :=
  ⟨fun i => w.1 ⟨i.val, Nat.lt_succ_of_lt i.2⟩, by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      exact w.2.1 ⟨j.val, Nat.lt_succ_of_lt j.2⟩
    · intro i hi
      change 0 ≤ pref _ i
      have hcongr : pref (fun i : Fin n => w.1 ⟨i.val, Nat.lt_succ_of_lt i.2⟩) i = pref w.1 i :=
        pref_congr _ w.1 i hi (Nat.le_succ_of_le hi) (fun _ _ _ _ => rfl)
      rw [hcongr]
      exact w.2.2.1 i (Nat.le_succ_of_le hi)
    · rw [← pref_eq_sum]
      have hcongr : pref (fun i : Fin n => w.1 ⟨i.val, Nat.lt_succ_of_lt i.2⟩) n = pref w.1 n :=
        pref_congr _ w.1 n le_rfl (Nat.le_succ n) (fun _ _ _ _ => rfl)
      have hsum : pref w.1 (n + 1) = 0 := by rw [pref_eq_sum]; exact w.2.2.2.1
      rw [pref_succ w.1 (Nat.lt_succ_self n), hw, add_zero] at hsum
      rw [hcongr, hsum]
    · intro j k hjk
      exact w.2.2.2.2 ⟨j.val, Nat.lt_succ_of_lt j.2⟩ ⟨k.val, Nat.lt_succ_of_lt k.2⟩ hjk⟩

private def zeroSet {n : ℕ} (w : Fin (n + 1) → ℤ) : Finset ℕ :=
  (Finset.range n).filter (fun i => pref w i = 0)

private lemma zeroSet_nonempty {n : ℕ} (w : Motzkin (n + 1))
    (hw : w.1 ⟨n, Nat.lt_succ_self n⟩ = -1) : (zeroSet w.1).Nonempty := by
  have hn : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    have hsum : pref w.1 1 = 0 := by rw [pref_eq_sum]; exact w.2.2.2.1
    rw [pref_succ w.1 (Nat.lt_succ_self 0), pref_zero, hw] at hsum
    omega
  refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, pref_zero w.1⟩⟩

private noncomputable def lastZero {n : ℕ} (w : Motzkin (n + 1))
    (hw : w.1 ⟨n, Nat.lt_succ_self n⟩ = -1) : ℕ :=
  (zeroSet w.1).max' (zeroSet_nonempty w hw)

private lemma lastZero_lt {n : ℕ} (w : Motzkin (n + 1))
    (hw : w.1 ⟨n, Nat.lt_succ_self n⟩ = -1) : lastZero w hw < n := by
  have hmem := Finset.max'_mem (zeroSet w.1) (zeroSet_nonempty w hw)
  exact Finset.mem_range.mp (Finset.mem_filter.mp hmem).1

private lemma pref_lastZero {n : ℕ} (w : Motzkin (n + 1))
    (hw : w.1 ⟨n, Nat.lt_succ_self n⟩ = -1) : pref w.1 (lastZero w hw) = 0 := by
  have hmem := Finset.max'_mem (zeroSet w.1) (zeroSet_nonempty w hw)
  exact (Finset.mem_filter.mp hmem).2

private lemma pref_gt_lastZero {n : ℕ} (w : Motzkin (n + 1))
    (hw : w.1 ⟨n, Nat.lt_succ_self n⟩ = -1) {i : ℕ}
    (hi1 : lastZero w hw < i) (hi2 : i ≤ n) : 1 ≤ pref w.1 i := by
  rcases Nat.eq_or_lt_of_le hi2 with hi_eq | hi_lt
  · have hsum : pref w.1 (n + 1) = 0 := by rw [pref_eq_sum]; exact w.2.2.2.1
    rw [pref_succ w.1 (Nat.lt_succ_self n), hw] at hsum
    rw [hi_eq]
    omega
  · have hnot : i ∉ zeroSet w.1 := fun hmem =>
      Nat.not_le_of_gt hi1 (Finset.le_max' (zeroSet w.1) i hmem)
    have hne : pref w.1 i ≠ 0 := fun h0 =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, h0⟩)
    have hnn := w.2.2.1 i (Nat.le_succ_of_le hi2)
    change 0 ≤ pref w.1 i at hnn
    omega

private lemma val_at_lastZero {n : ℕ} (w : Motzkin (n + 1))
    (hw : w.1 ⟨n, Nat.lt_succ_self n⟩ = -1) :
    w.1 ⟨lastZero w hw, Nat.lt_succ_of_lt (lastZero_lt w hw)⟩ = 1 := by
  have hlt := lastZero_lt w hw
  have hge := pref_gt_lastZero w hw (Nat.lt_succ_self _) hlt
  rw [pref_succ w.1 (Nat.lt_succ_of_lt hlt), pref_lastZero w hw, zero_add] at hge
  rcases w.2.1 ⟨lastZero w hw, Nat.lt_succ_of_lt hlt⟩ with h | h | h
  · exact h
  · omega
  · omega

private lemma lastZero_add_one_lt {n : ℕ} (w : Motzkin (n + 1))
    (hw : w.1 ⟨n, Nat.lt_succ_self n⟩ = -1) : lastZero w hw + 1 < n := by
  have hlt := lastZero_lt w hw
  by_contra hge
  have heq : n = lastZero w hw + 1 := by omega
  have hpeak := w.2.2.2.2 ⟨lastZero w hw, Nat.lt_succ_of_lt hlt⟩ ⟨n, Nat.lt_succ_self n⟩ heq
  exact hpeak ⟨val_at_lastZero w hw, hw⟩

private def castMotzkin {a b : ℕ} (h : a = b) (u : Motzkin a) : Motzkin b :=
  ⟨fun i => u.1 ⟨i.val, h ▸ i.2⟩, by subst h; exact u.2⟩

private noncomputable def leftPart {n : ℕ} (w : Motzkin (n + 1))
    (hw : w.1 ⟨n, Nat.lt_succ_self n⟩ = -1) : Motzkin (lastZero w hw) :=
  ⟨fun i => w.1 ⟨i.val, by have := lastZero_lt w hw; omega⟩, by
    have hm := lastZero_lt w hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      exact w.2.1 ⟨j.val, by omega⟩
    · intro i hi
      change 0 ≤ pref _ i
      have hcongr : pref (fun i : Fin (lastZero w hw) => w.1 ⟨i.val, by omega⟩) i = pref w.1 i :=
        pref_congr _ w.1 i hi (by omega) (fun _ _ _ _ => rfl)
      rw [hcongr]
      exact w.2.2.1 i (by omega)
    · rw [← pref_eq_sum]
      have hcongr : pref (fun i : Fin (lastZero w hw) => w.1 ⟨i.val, by omega⟩) (lastZero w hw) =
          pref w.1 (lastZero w hw) :=
        pref_congr _ w.1 (lastZero w hw) le_rfl (by omega) (fun _ _ _ _ => rfl)
      rw [hcongr, pref_lastZero w hw]
    · intro j k hjk
      exact w.2.2.2.2 ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ hjk⟩

private noncomputable def midPart {n : ℕ} (w : Motzkin (n + 1))
    (hw : w.1 ⟨n, Nat.lt_succ_self n⟩ = -1) : Motzkin (n - 1 - lastZero w hw) :=
  ⟨fun i => w.1 ⟨lastZero w hw + 1 + i.val, by have := lastZero_lt w hw; omega⟩, by
    have hm := lastZero_lt w hw
    have hm1 := lastZero_add_one_lt w hw
    let u : Fin (n - 1 - lastZero w hw) → ℤ :=
      fun i => w.1 ⟨lastZero w hw + 1 + i.val, by omega⟩
    have hm_succ : pref w.1 (lastZero w hw + 1) = 1 := by
      rw [pref_succ w.1 (Nat.lt_succ_of_lt hm), pref_lastZero w hw, zero_add, val_at_lastZero w hw]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      exact w.2.1 ⟨lastZero w hw + 1 + j.val, by omega⟩
    · intro r hr
      change 0 ≤ pref u r
      have hshift : pref w.1 (lastZero w hw + 1 + r) = pref w.1 (lastZero w hw + 1) + pref u r :=
        pref_shift w.1 u (lastZero w hw + 1) r (by omega) hr (fun _ _ _ _ => rfl)
      have hge := pref_gt_lastZero w hw (by omega) (by omega : lastZero w hw + 1 + r ≤ n)
      rw [hshift, hm_succ] at hge
      omega
    · rw [← pref_eq_sum]
      have hshift : pref w.1 (lastZero w hw + 1 + (n - 1 - lastZero w hw)) =
          pref w.1 (lastZero w hw + 1) + pref u (n - 1 - lastZero w hw) :=
        pref_shift w.1 u (lastZero w hw + 1) (n - 1 - lastZero w hw) (by omega) le_rfl
          (fun _ _ _ _ => rfl)
      have hmn : lastZero w hw + 1 + (n - 1 - lastZero w hw) = n := by omega
      have hsum : pref w.1 (n + 1) = 0 := by rw [pref_eq_sum]; exact w.2.2.2.1
      rw [pref_succ w.1 (Nat.lt_succ_self n), hw] at hsum
      rw [hmn, hm_succ] at hshift
      change pref u (n - 1 - lastZero w hw) = 0
      omega
    · intro a b hab
      exact w.2.2.2.2 ⟨lastZero w hw + 1 + a.val, by omega⟩
        ⟨lastZero w hw + 1 + b.val, by omega⟩ (by dsimp; omega)⟩

private def assembleFun (n j : ℕ) (hj : j ∈ Finset.Ico 1 n) (u₂ : Fin j → ℤ)
    (u₁ : Fin (n - 1 - j) → ℤ) (k : Fin (n + 1)) : ℤ :=
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hj2 : j < n := (Finset.mem_Ico.mp hj).2
  if h1 : k.val < n - 1 - j then u₁ ⟨k.val, h1⟩
  else if h2 : k.val = n - 1 - j then 1
  else if h3 : k.val < n then u₂ ⟨k.val - (n - j), by omega⟩
  else -1

private lemma assembleFun_lt {n j : ℕ} (hj : j ∈ Finset.Ico 1 n) (u₂ : Fin j → ℤ)
    (u₁ : Fin (n - 1 - j) → ℤ) {k : Fin (n + 1)} (hk : k.val < n - 1 - j) :
    assembleFun n j hj u₂ u₁ k = u₁ ⟨k.val, hk⟩ := by
  simp only [assembleFun, dif_pos hk]

private lemma assembleFun_eq {n j : ℕ} (hj : j ∈ Finset.Ico 1 n) (u₂ : Fin j → ℤ)
    (u₁ : Fin (n - 1 - j) → ℤ) {k : Fin (n + 1)} (hk : k.val = n - 1 - j) :
    assembleFun n j hj u₂ u₁ k = 1 := by
  simp only [assembleFun, dif_neg (show ¬ k.val < n - 1 - j by omega), dif_pos hk]

private lemma assembleFun_mid {n j : ℕ} (hj : j ∈ Finset.Ico 1 n) (u₂ : Fin j → ℤ)
    (u₁ : Fin (n - 1 - j) → ℤ) {k : Fin (n + 1)}
    (hk1 : n - 1 - j < k.val) (hk2 : k.val < n) :
    assembleFun n j hj u₂ u₁ k =
      u₂ ⟨k.val - (n - j), by
        have h1 := (Finset.mem_Ico.mp hj).1
        have h2 := (Finset.mem_Ico.mp hj).2
        omega⟩ := by
  simp only [assembleFun, dif_neg (show ¬ k.val < n - 1 - j by omega),
    dif_neg (show k.val ≠ n - 1 - j by omega), dif_pos hk2]

private lemma assembleFun_last {n j : ℕ} (hj : j ∈ Finset.Ico 1 n) (u₂ : Fin j → ℤ)
    (u₁ : Fin (n - 1 - j) → ℤ) :
    assembleFun n j hj u₂ u₁ ⟨n, Nat.lt_succ_self n⟩ = -1 := by
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hj2 : j < n := (Finset.mem_Ico.mp hj).2
  simp only [assembleFun, dif_neg (show ¬ n < n - 1 - j by omega),
    dif_neg (show n ≠ n - 1 - j by omega), dif_neg (lt_irrefl n)]

private lemma pref_assemble_le {n j : ℕ} (hj : j ∈ Finset.Ico 1 n) (u₂ : Fin j → ℤ)
    (u₁ : Fin (n - 1 - j) → ℤ) {i : ℕ} (hi : i ≤ n - 1 - j) :
    pref (assembleFun n j hj u₂ u₁) i = pref u₁ i := by
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hj2 : j < n := (Finset.mem_Ico.mp hj).2
  refine pref_congr _ u₁ i (by omega) hi ?_
  intro k hk1 hk2 hk
  exact assembleFun_lt hj u₂ u₁ (Nat.lt_of_lt_of_le hk hi)

private lemma pref_assemble_mid {n j : ℕ} (hj : j ∈ Finset.Ico 1 n) (u₂ : Motzkin j)
    (u₁ : Motzkin (n - 1 - j)) {r : ℕ} (hr : r ≤ j) :
    pref (assembleFun n j hj u₂.1 u₁.1) (n - 1 - j + 1 + r) = 1 + pref u₂.1 r := by
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hj2 : j < n := (Finset.mem_Ico.mp hj).2
  have hm_succ : pref (assembleFun n j hj u₂.1 u₁.1) (n - 1 - j + 1) = 1 := by
    rw [pref_succ _ (by omega), pref_assemble_le hj u₂.1 u₁.1 le_rfl]
    rw [pref_eq_sum, u₁.2.2.2.1, zero_add]
    exact assembleFun_eq hj u₂.1 u₁.1 rfl
  have hshift : pref (assembleFun n j hj u₂.1 u₁.1) (n - 1 - j + 1 + r) =
      pref (assembleFun n j hj u₂.1 u₁.1) (n - 1 - j + 1) + pref u₂.1 r := by
    refine pref_shift _ u₂.1 (n - 1 - j + 1) r (by omega) hr ?_
    intro k hk1 hk2 hk
    rw [assembleFun_mid hj u₂.1 u₁.1 (by dsimp; omega) (by dsimp; omega)]
    exact congrArg u₂.1 (Fin.ext (by dsimp; omega))
  rw [hshift, hm_succ]

private def assemble {n j : ℕ} (hj : j ∈ Finset.Ico 1 n) (u₂ : Motzkin j)
    (u₁ : Motzkin (n - 1 - j)) : Motzkin (n + 1) :=
  ⟨assembleFun n j hj u₂.1 u₁.1, by
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hj2 : j < n := (Finset.mem_Ico.mp hj).2
    have hn_eq : n - 1 - j + 1 + j = n := by omega
    have hpn : pref (assembleFun n j hj u₂.1 u₁.1) n = 1 := by
      have hmid := pref_assemble_mid hj u₂ u₁ le_rfl
      rw [hn_eq, pref_eq_sum, u₂.2.2.2.1, add_zero] at hmid
      exact hmid
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      dsimp only [assembleFun]
      split_ifs with h1 h2 h3
      · exact u₁.2.1 ⟨k.val, h1⟩
      · left; rfl
      · exact u₂.2.1 ⟨k.val - (n - j), by omega⟩
      · right; right; rfl
    · intro i hi
      change 0 ≤ pref _ i
      by_cases him : i ≤ n - 1 - j
      · rw [pref_assemble_le hj u₂.1 u₁.1 him]
        exact u₁.2.2.1 i him
      · by_cases hin : i ≤ n
        · have hir : i = n - 1 - j + 1 + (i - (n - 1 - j + 1)) := by omega
          rw [hir, pref_assemble_mid hj u₂ u₁ (by omega)]
          have hnn := u₂.2.2.1 (i - (n - 1 - j + 1)) (by omega)
          change 0 ≤ pref u₂.1 (i - (n - 1 - j + 1)) at hnn
          omega
        · have hi_eq : i = n + 1 := by omega
          subst hi_eq
          rw [pref_succ _ (Nat.lt_succ_self n), hpn, assembleFun_last hj u₂.1 u₁.1]
          norm_num
    · rw [← pref_eq_sum, pref_succ _ (Nat.lt_succ_self n), hpn, assembleFun_last hj u₂.1 u₁.1]
      ring
    · intro a b hab ⟨ha1, hb1⟩
      by_cases hbm : b.val < n - 1 - j
      · have ham : a.val < n - 1 - j := by omega
        rw [assembleFun_lt hj u₂.1 u₁.1 ham] at ha1
        rw [assembleFun_lt hj u₂.1 u₁.1 hbm] at hb1
        exact u₁.2.2.2.2 ⟨a.val, ham⟩ ⟨b.val, hbm⟩ hab ⟨ha1, hb1⟩
      · by_cases hbm_eq : b.val = n - 1 - j
        · rw [assembleFun_eq hj u₂.1 u₁.1 hbm_eq] at hb1
          omega
        · by_cases ham_eq : a.val = n - 1 - j
          · have hbn : b.val < n := by omega
            rw [assembleFun_mid hj u₂.1 u₁.1 (by omega) hbn] at hb1
            have hb0 : (⟨b.val - (n - j), by omega⟩ : Fin j) = ⟨0, hj1⟩ := Fin.ext (by dsimp; omega)
            rw [hb0] at hb1
            exact motzkin_first_ne_neg_one hj1 u₂ hb1
          · by_cases hbn : b.val < n
            · have ham_gt : n - 1 - j < a.val := by omega
              have hbm_gt : n - 1 - j < b.val := by omega
              have han : a.val < n := by omega
              rw [assembleFun_mid hj u₂.1 u₁.1 ham_gt han] at ha1
              rw [assembleFun_mid hj u₂.1 u₁.1 hbm_gt hbn] at hb1
              exact u₂.2.2.2.2 ⟨a.val - (n - j), by omega⟩ ⟨b.val - (n - j), by omega⟩
                (by dsimp; omega) ⟨ha1, hb1⟩
            · have ham_gt : n - 1 - j < a.val := by omega
              have han : a.val < n := by omega
              rw [assembleFun_mid hj u₂.1 u₁.1 ham_gt han] at ha1
              have ha_last : (⟨a.val - (n - j), by omega⟩ : Fin j) =
                  ⟨j - 1, Nat.sub_lt hj1 Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
              rw [ha_last] at ha1
              exact motzkin_last_ne_one_pos hj1 u₂ ha1⟩

private lemma heq_motzkin_prod {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ = b₁) (h₂ : a₂ = b₂)
    (f : Motzkin a₁ × Motzkin a₂) (g : Motzkin b₁ × Motzkin b₂)
    (hf1 : ∀ i (ha : i < a₁) (hb : i < b₁), f.1.1 ⟨i, ha⟩ = g.1.1 ⟨i, hb⟩)
    (hf2 : ∀ i (ha : i < a₂) (hb : i < b₂), f.2.1 ⟨i, ha⟩ = g.2.1 ⟨i, hb⟩) : HEq f g := by
  subst h₁ h₂
  exact heq_of_eq (Prod.ext (Subtype.ext (funext fun ⟨i, hi⟩ => hf1 i hi hi))
                            (Subtype.ext (funext fun ⟨i, hi⟩ => hf2 i hi hi)))

private noncomputable def motzkinEquiv (n : ℕ) :
    Motzkin (n + 1) ≃
      Motzkin n ⊕ Σ j : Finset.Ico 1 n, Motzkin j.1 × Motzkin (n - 1 - j.1) where
  toFun w :=
    if hw0 : w.1 ⟨n, Nat.lt_succ_self n⟩ = 0 then
      Sum.inl (dropLast w hw0)
    else
      have hw1 : w.1 ⟨n, Nat.lt_succ_self n⟩ = -1 := by
        have hne := motzkin_last_ne_one w
        rcases w.2.1 ⟨n, Nat.lt_succ_self n⟩ with h | h | h
        · exact absurd h hne
        · exact absurd h hw0
        · exact h
      have hm1 : lastZero w hw1 + 1 < n := lastZero_add_one_lt w hw1
      let j := n - 1 - lastZero w hw1
      have hj : j ∈ Finset.Ico 1 n := by
        simp only [Finset.mem_Ico]
        omega
      Sum.inr ⟨⟨j, hj⟩, midPart w hw1,
        castMotzkin (by dsimp [j]; omega) (leftPart w hw1)⟩
  invFun
    | Sum.inl u => snocZero u
    | Sum.inr ⟨⟨_, hj⟩, u₂, u₁⟩ => assemble hj u₂ u₁
  left_inv w := by
    dsimp only
    split_ifs with hw0
    · ext ⟨i, hi⟩
      by_cases hin : i < n
      · simp [snocZero, dropLast, hin]
      · have hieq : i = n := by omega
        subst hieq
        simp [snocZero, hw0]
    · have hw1 : w.1 ⟨n, Nat.lt_succ_self n⟩ = -1 := by
        have hne := motzkin_last_ne_one w
        rcases w.2.1 ⟨n, Nat.lt_succ_self n⟩ with h | h | h
        · exact absurd h hne
        · exact absurd h hw0
        · exact h
      have hlt := lastZero_lt w hw1
      have hm1 := lastZero_add_one_lt w hw1
      have hm_eq : n - 1 - (n - 1 - lastZero w hw1) = lastZero w hw1 := by omega
      ext ⟨i, hi⟩
      dsimp only [assemble]
      by_cases h1 : i < n - 1 - (n - 1 - lastZero w hw1)
      · rw [assembleFun_lt _ _ _ h1]
        rfl
      · by_cases h2 : i = n - 1 - (n - 1 - lastZero w hw1)
        · rw [assembleFun_eq _ _ _ h2]
          have him : i = lastZero w hw1 := by omega
          subst him
          exact (val_at_lastZero w hw1).symm
        · by_cases h3 : i < n
          · rw [assembleFun_mid _ _ _ (by dsimp; omega) h3]
            dsimp only [midPart]
            exact congrArg w.1 (Fin.ext (by dsimp; omega))
          · have hin : i = n := by omega
            subst hin
            rw [assembleFun_last]
            exact hw1.symm
  right_inv
    | Sum.inl u => by
        have hlast : (snocZero u).1 ⟨n, Nat.lt_succ_self n⟩ = 0 := by simp [snocZero]
        simp only [dif_pos hlast]
        refine congrArg Sum.inl ?_
        ext ⟨i, hi⟩
        simp [dropLast, snocZero]
    | Sum.inr ⟨⟨j, hj⟩, u₂, u₁⟩ => by
        dsimp only at u₂ u₁ ⊢
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hj2 : j < n := (Finset.mem_Ico.mp hj).2
        let w := assemble hj u₂ u₁
        have hlast : w.1 ⟨n, Nat.lt_succ_self n⟩ = -1 := assembleFun_last hj u₂.1 u₁.1
        have hne0 : (assemble hj u₂ u₁).1 ⟨n, Nat.lt_succ_self n⟩ ≠ 0 := by
          change w.1 ⟨n, Nat.lt_succ_self n⟩ ≠ 0
          rw [hlast]; omega
        rw [dif_neg hne0]
        have hzm : lastZero w hlast = n - 1 - j := by
          apply le_antisymm
          · by_contra hgt
            have hlt : n - 1 - j < lastZero w hlast := by omega
            have hlt_n := lastZero_lt w hlast
            have hpref0 := pref_lastZero w hlast
            have hmid : pref w.1 (lastZero w hlast) =
                1 + pref u₂.1 (lastZero w hlast - (n - 1 - j + 1)) := by
              have hle : lastZero w hlast - (n - 1 - j + 1) ≤ j := by omega
              have heq : n - 1 - j + 1 + (lastZero w hlast - (n - 1 - j + 1)) =
                  lastZero w hlast := by omega
              have hpm := pref_assemble_mid hj u₂ u₁ hle
              rw [heq] at hpm
              exact hpm
            have hnn := u₂.2.2.1 (lastZero w hlast - (n - 1 - j + 1)) (by omega)
            change 0 ≤ pref u₂.1 _ at hnn
            omega
          · apply Finset.le_max'
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            change pref (assembleFun n j hj u₂.1 u₁.1) (n - 1 - j) = 0
            rw [pref_assemble_le hj u₂.1 u₁.1 le_rfl, pref_eq_sum, u₁.2.2.2.1]
        have hj_eq : n - 1 - lastZero w hlast = j := by omega
        have hz : ∀ hp, lastZero (assemble hj u₂ u₁) hp = n - 1 - j := fun _ => hzm
        refine congrArg Sum.inr (Sigma.ext (Subtype.ext hj_eq) ?_)
        refine heq_motzkin_prod hj_eq ?_ _ _ ?_ ?_
        · dsimp only
          rw [hz]
          omega
        · intro i ha hb
          dsimp only [midPart]
          trans (assemble hj u₂ u₁).1 ⟨n - 1 - j + 1 + i, by omega⟩
          · refine congrArg (assemble hj u₂ u₁).1 (Fin.ext ?_)
            dsimp only
            exact congrArg (· + 1 + i) hzm
          · dsimp only [assemble]
            rw [assembleFun_mid hj u₂.1 u₁.1 (by dsimp; omega) (by dsimp; omega)]
            exact congrArg u₂.1 (Fin.ext (by dsimp; omega))
        · intro i ha hb
          dsimp only [castMotzkin, leftPart, assemble]
          rw [assembleFun_lt hj u₂.1 u₁.1 (by dsimp; omega)]

theorem A004148_zero : A004148 0 = 1 := by
  rw [card_motzkin]
  let _ : Unique (Motzkin 0) :=
    { default := ⟨Fin.elim0, by
        refine ⟨fun j => j.elim0, ?_, ?_, fun j => j.elim0⟩
        · intro i hi
          have hi0 : i = 0 := Nat.le_zero.mp hi
          subst hi0
          simp
        · simp⟩
      uniq := fun w => Subtype.ext (funext fun j => j.elim0) }
  exact Nat.card_unique

theorem A004148_succ (n : ℕ) :
    A004148 (n + 1) = A004148 n + ∑ j ∈ Finset.Ico 1 n, A004148 j * A004148 (n - 1 - j) := by
  simp only [card_motzkin]
  rw [Nat.card_congr (motzkinEquiv n), Nat.card_sum, Nat.card_sigma]
  congr 1
  rw [← Finset.sum_coe_sort (Finset.Ico 1 n)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Nat.card_prod _ _

end PartMotzkin


namespace PartRibbon

def delta (p : Bool) (v : Fin 3) (i : Fin 2) : ℤ :=
  match p, v, i with
  | false, 0, 0 => 1
  | false, 0, 1 => 0
  | false, 1, 0 => -1
  | false, 1, 1 => 1
  | false, 2, 0 => 0
  | false, 2, 1 => -1
  | true,  0, 0 => 0
  | true,  0, 1 => 1
  | true,  1, 0 => 1
  | true,  1, 1 => -1
  | true,  2, 0 => -1
  | true,  2, 1 => 0

lemma delta_not (p : Bool) (v : Fin 3) (i : Fin 2) :
    delta (!p) v i = delta p v (1 - i) := by
  fin_cases p <;> fin_cases v <;> fin_cases i <;> rfl

lemma delta_abs_le_one (p : Bool) (v : Fin 3) (i : Fin 2) :
    |delta p v i| ≤ 1 := by
  fin_cases p <;> fin_cases v <;> fin_cases i <;> decide

def No123 {n : ℕ} (r : Fin n → Fin 3) : Prop :=
  ∀ k : Fin n, if hk : k.val + 1 < n then ¬ (r k = 0 ∧ r ⟨k.val + 1, hk⟩ = 2) else True

instance {n : ℕ} (r : Fin n → Fin 3) : Decidable (No123 r) := by
  unfold No123
  infer_instance

def colPar (p₀ : Bool) (k : ℕ) : Bool :=
  xor p₀ (decide (Odd k))

def colVal {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (k : ℕ) (i : Fin 2) : ℤ :=
  if h : k < n then delta (colPar p₀ k) (r ⟨k, h⟩) i else 0

def sumRange {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (a b : ℕ) (i : Fin 2) : ℤ :=
  ∑ k ∈ Finset.Ico a b, colVal p₀ r k i

def IsBallot {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) : Prop :=
  No123 r ∧ ∀ q : Fin (n + 1), ∀ i : Fin 2, 0 ≤ sumRange p₀ r 0 q.val i

instance {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) : Decidable (IsBallot p₀ r) := by
  unfold IsBallot
  infer_instance

lemma isBallot_dual {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) :
    IsBallot (!p₀) r ↔ IsBallot p₀ r := by
  have hpar : ∀ k, colPar (!p₀) k = !(colPar p₀ k) := by
    intro k
    simp [colPar]
  have hcol : ∀ k i, colVal (!p₀) r k i = colVal p₀ r k (1 - i) := by
    intro k i
    unfold colVal
    split_ifs with h
    · rw [hpar, delta_not]
    · rfl
  have hsum : ∀ a b i, sumRange (!p₀) r a b i = sumRange p₀ r a b (1 - i) := by
    intro a b i
    unfold sumRange
    refine Finset.sum_congr rfl fun k _ => hcol k i
  simp only [IsBallot, hsum]
  constructor
  · rintro ⟨hno, hball⟩
    refine ⟨hno, fun q i => ?_⟩
    have := hball q (1 - i)
    fin_cases i <;> simpa using this
  · rintro ⟨hno, hball⟩
    exact ⟨hno, fun q i => hball q (1 - i)⟩

def IsFibonaccian (m n : ℕ) (S : Fin n → ℕ) : Prop :=
  (∀ j : Fin n, j.val * m + 1 ≤ S j ∧ S j ≤ (j.val + 1) * m) ∧ ∀ i j : Fin n, S i + 1 ≠ S j

def entry {n : ℕ} (S : Fin n → ℕ) (k : ℕ) : ℕ :=
  if h : k - 1 < n then S ⟨k - 1, h⟩ else 0

def iv (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

def ballotSum (m n : ℕ) (S : Fin n → ℕ) (q r : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc (n + 1 - q) n,
    (iv (Odd (n + 1 - k)) * (iv (r + (k - 1) * m = entry S k) - iv (r + (k - 1) * m + 1 = entry S k)) +
      iv (Even (n + 1 - k)) * (iv (k * m - r = entry S k) - iv (k * m + 1 - r = entry S k)))

def IsBallotAdmissible (m n : ℕ) (S : Fin n → ℕ) : Prop :=
  ∀ q ∈ Finset.Icc 1 n, ∀ r ∈ Finset.Icc 1 (m - 1), 0 ≤ ballotSum m n S q r

private def toRibbonVal {n : ℕ} (S : Fin n → ℕ)
    (hbound : ∀ j : Fin n, j.val * 3 + 1 ≤ S j ∧ S j ≤ (j.val + 1) * 3) (c : Fin n) : Fin 3 :=
  let j : Fin n := ⟨n - 1 - c.val, by omega⟩
  ⟨S j - (j.val * 3 + 1), by
    have hj := hbound j
    omega⟩

private lemma toRibbonVal_val {n : ℕ} (S : Fin n → ℕ)
    (hbound : ∀ j : Fin n, j.val * 3 + 1 ≤ S j ∧ S j ≤ (j.val + 1) * 3) (c : Fin n) :
    (toRibbonVal S hbound c).val =
      S ⟨n - 1 - c.val, by omega⟩ - ((n - 1 - c.val) * 3 + 1) := rfl

lemma no123_iff_no_consec {n : ℕ} (S : Fin n → ℕ)
    (hbound : ∀ j : Fin n, j.val * 3 + 1 ≤ S j ∧ S j ≤ (j.val + 1) * 3) :
    (∀ i j : Fin n, S i + 1 ≠ S j) ↔ No123 (toRibbonVal S hbound) := by
  constructor
  · intro hno k
    by_cases hk : k.val + 1 < n
    · simp only [hk, ↓reduceDIte]
      rintro ⟨h0, h2⟩
      have h0' := congrArg Fin.val h0
      have h2' := congrArg Fin.val h2
      rw [toRibbonVal_val] at h0' h2'
      dsimp only at h0' h2'
      have hb1 := hbound ⟨n - 1 - k.val, by omega⟩
      have hb2 := hbound ⟨n - 1 - (k.val + 1), by omega⟩
      dsimp only at hb1 hb2
      exact hno ⟨n - 1 - (k.val + 1), by omega⟩ ⟨n - 1 - k.val, by omega⟩ (by omega)
    · simp only [hk, ↓reduceDIte]
  · intro hno i j hij
    by_cases heq : i = j
    · subst heq; omega
    have hi := hbound i
    have hj := hbound j
    have hij_val : i.val + 1 = j.val := by omega
    let k : Fin n := ⟨n - 1 - j.val, by omega⟩
    have hk : k.val + 1 < n := by dsimp [k]; omega
    have hno_k := hno k
    simp only [hk, ↓reduceDIte] at hno_k
    apply hno_k
    have hjk : (⟨n - 1 - k.val, by omega⟩ : Fin n) = j := by ext; dsimp [k]; omega
    have hik : (⟨n - 1 - (⟨k.val + 1, hk⟩ : Fin n).val, by omega⟩ : Fin n) = i := by
      ext; dsimp [k]; omega
    constructor
    · rw [Fin.ext_iff, toRibbonVal_val, hjk]
      dsimp only [Fin.val_zero, k]
      omega
    · rw [Fin.ext_iff, toRibbonVal_val, hik]
      dsimp only [k]
      omega

lemma ballotSum_eq_sumRange {n : ℕ} (S : Fin n → ℕ)
    (hbound : ∀ j : Fin n, j.val * 3 + 1 ≤ S j ∧ S j ≤ (j.val + 1) * 3)
    (q : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n) (i : Fin 2) :
    ballotSum 3 n S q (i.val + 1) = sumRange false (toRibbonVal S hbound) 0 q i := by
  unfold ballotSum sumRange
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_Ico]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro c hc
    simp only [Finset.mem_Ico] at hc
    refine ⟨n - c, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    have hkn : k - 1 < n := by omega
    have hck : n - k < n := by omega
    have hidx : (⟨n - 1 - (n - k), by omega⟩ : Fin n) = ⟨k - 1, hkn⟩ := by
      rw [Fin.ext_iff]; dsimp only; omega
    have hent : entry S k = S ⟨k - 1, hkn⟩ := by simp [entry, hkn]
    have hSk := hbound ⟨k - 1, hkn⟩
    have hSk' : (k - 1) * 3 + 1 ≤ S ⟨k - 1, hkn⟩ ∧ S ⟨k - 1, hkn⟩ ≤ ((k - 1) + 1) * 3 := hSk
    have hcolPar : colPar false (n - k) = decide (Odd (n - k)) := by simp [colPar]
    have hOdd_iff : Odd (n + 1 - k) ↔ ¬ Odd (n - k) := by
      rw [show n + 1 - k = (n - k) + 1 by omega, Nat.odd_add_one]
    have hEven_iff : Even (n + 1 - k) ↔ Odd (n - k) := by
      rw [show n + 1 - k = (n - k) + 1 by omega, Nat.even_add_one]
      exact Nat.not_even_iff_odd
    simp only [colVal, hck, ↓reduceDIte, hcolPar, iv]
    have hcase : S ⟨k - 1, hkn⟩ = (k - 1) * 3 + 1 ∨
        S ⟨k - 1, hkn⟩ = (k - 1) * 3 + 2 ∨
        S ⟨k - 1, hkn⟩ = (k - 1) * 3 + 3 := by omega
    have hr_val : (toRibbonVal S hbound ⟨n - k, hck⟩).val =
        S ⟨k - 1, hkn⟩ - ((k - 1) * 3 + 1) := by
      rw [toRibbonVal_val, hidx]
      dsimp only
      omega
    have hk3 : k * 3 = (k - 1) * 3 + 3 := by omega
    fin_cases i <;> rcases hcase with hS | hS | hS <;>
    · have hr012 : toRibbonVal S hbound ⟨n - k, hck⟩ =
          if S ⟨k - 1, hkn⟩ = (k - 1) * 3 + 1 then 0
          else if S ⟨k - 1, hkn⟩ = (k - 1) * 3 + 2 then 1 else 2 := by
        rw [Fin.ext_iff, hr_val]
        rcases eq_or_ne (S ⟨k - 1, hkn⟩) ((k - 1) * 3 + 1) with h1 | h1
        · simp [h1]
        · rcases eq_or_ne (S ⟨k - 1, hkn⟩) ((k - 1) * 3 + 2) with h2 | h2
          · simp [h2]
          · have h3 : S ⟨k - 1, hkn⟩ = (k - 1) * 3 + 3 := by omega
            simp [h3]
      rw [hr012]
      by_cases hodd : Odd (n - k)
      · have ho1 : ¬ Odd (n + 1 - k) := by rw [hOdd_iff]; exact not_not.mpr hodd
        have he1 : Even (n + 1 - k) := hEven_iff.mpr hodd
        simp only [hent, hS, hodd, ho1, he1, ↓reduceIte, decide_true, hk3]
        repeat' split_ifs <;> simp only [delta] at * <;> omega
      · have ho1 : Odd (n + 1 - k) := hOdd_iff.mpr hodd
        have he1 : ¬ Even (n + 1 - k) := fun hh => hodd (hEven_iff.mp hh)
        simp only [hent, hS, hodd, ho1, he1, ↓reduceIte, decide_false, hk3]
        repeat' split_ifs <;> simp only [delta] at * <;> omega

noncomputable def fibBallotEquiv (n : ℕ) :
    { S : Fin n → ℕ // IsFibonaccian 3 n S ∧ IsBallotAdmissible 3 n S } ≃
      { r : Fin n → Fin 3 // IsBallot false r } := by
  refine
    { toFun := fun S => ⟨toRibbonVal S.1 S.2.1.1, ?_⟩
      invFun := fun r =>
        ⟨fun j => (j.val * 3 + 1) + (r.1 ⟨n - 1 - j.val, by omega⟩).val, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · refine ⟨(no123_iff_no_consec S.1 S.2.1.1).mp S.2.1.2, fun q i => ?_⟩
    rcases Nat.eq_zero_or_pos q.val with hq0 | hq1
    · simp [sumRange, hq0]
    · rw [← ballotSum_eq_sumRange S.1 S.2.1.1 q.val hq1 (Nat.lt_succ_iff.mp q.isLt) i]
      exact S.2.2 q.val (Finset.mem_Icc.mpr ⟨hq1, Nat.lt_succ_iff.mp q.isLt⟩) (i.val + 1)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · have hbound : ∀ j : Fin n,
        j.val * 3 + 1 ≤ j.val * 3 + 1 + (r.1 ⟨n - 1 - j.val, by omega⟩).val ∧
        j.val * 3 + 1 + (r.1 ⟨n - 1 - j.val, by omega⟩).val ≤ (j.val + 1) * 3 := by
      intro j
      have := (r.1 ⟨n - 1 - j.val, by omega⟩).isLt
      omega
    have hreq : toRibbonVal (fun j : Fin n => (j.val * 3 + 1) + (r.1 ⟨n - 1 - j.val, by omega⟩).val)
        hbound = r.1 := by
      ext c
      dsimp [toRibbonVal]
      have hidx : (⟨n - 1 - (⟨n - 1 - c.val, by omega⟩ : Fin n).val, by omega⟩ : Fin n) = c := by
        ext; dsimp; omega
      rw [hidx]
      have h1 : (⟨n - 1 - c.val, by omega⟩ : Fin n).val = n - 1 - c.val := rfl
      omega
    have hconsec : ∀ i j : Fin n,
        (i.val * 3 + 1 + (r.1 ⟨n - 1 - i.val, by omega⟩).val) + 1 ≠
          j.val * 3 + 1 + (r.1 ⟨n - 1 - j.val, by omega⟩).val := by
      rw [no123_iff_no_consec _ hbound, hreq]
      exact r.2.1
    refine ⟨⟨hbound, hconsec⟩, fun q hq rr hrr => ?_⟩
    simp only [Finset.mem_Icc] at hq hrr
    let i : Fin 2 := ⟨rr - 1, by omega⟩
    have hir : i.val + 1 = rr := by simp [i]; omega
    rw [← hir, ballotSum_eq_sumRange _ hbound q hq.1 hq.2 i, hreq]
    exact r.2.2 ⟨q, Nat.lt_succ_of_le hq.2⟩ i
  · intro S
    ext j
    dsimp [toRibbonVal]
    have hidx : (⟨n - 1 - (⟨n - 1 - j.val, by omega⟩ : Fin n).val, by omega⟩ : Fin n) = j := by
      ext; dsimp; omega
    rw [hidx]
    have hb := S.2.1.1 j
    have h1 : (⟨n - 1 - j.val, by omega⟩ : Fin n).val = n - 1 - j.val := rfl
    omega
  · intro r
    ext c
    dsimp [toRibbonVal]
    have hidx : (⟨n - 1 - (⟨n - 1 - c.val, by omega⟩ : Fin n).val, by omega⟩ : Fin n) = c := by
      ext; dsimp; omega
    rw [hidx]
    have h1 : (⟨n - 1 - c.val, by omega⟩ : Fin n).val = n - 1 - c.val := rfl
    omega

lemma colVal_abs_le_one {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (k : ℕ) (i : Fin 2) :
    |colVal p₀ r k i| ≤ 1 := by
  unfold colVal
  split_ifs
  · exact delta_abs_le_one _ _ _
  · norm_num

lemma sumRange_empty {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) {a b : ℕ} (hab : b ≤ a) (i : Fin 2) :
    sumRange p₀ r a b i = 0 := by
  unfold sumRange
  rw [Finset.Ico_eq_empty_of_le hab, Finset.sum_empty]

lemma sumRange_succ {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) {a b : ℕ} (hab : a ≤ b) (i : Fin 2) :
    sumRange p₀ r a (b + 1) i = sumRange p₀ r a b i + colVal p₀ r b i := by
  unfold sumRange
  rw [Finset.sum_Ico_succ_top hab]

lemma sumRange_succ_left {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) {a b : ℕ} (hab : a < b) (i : Fin 2) :
    sumRange p₀ r a b i = colVal p₀ r a i + sumRange p₀ r (a + 1) b i := by
  unfold sumRange
  rw [Finset.sum_eq_sum_Ico_succ_bot hab]

lemma sumRange_add {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (i : Fin 2) :
    sumRange p₀ r a b i + sumRange p₀ r b c i = sumRange p₀ r a c i := by
  unfold sumRange
  exact Finset.sum_Ico_consecutive _ hab hbc

lemma discrete_ivt (f : ℕ → ℤ) (hf : ∀ k, |f (k + 1) - f k| ≤ 1) :
    ∀ d a b : ℕ, b - a = d → a ≤ b → 0 ≤ f a → f b ≤ 0 →
      ∃ e, a ≤ e ∧ e ≤ b ∧ f e = 0 := by
  intro d
  induction d with
  | zero =>
    intro a b hba hab hfa hfb
    have : a = b := by omega
    subst this
    exact ⟨a, le_rfl, le_rfl, le_antisymm hfb hfa⟩
  | succ d ih =>
    intro a b hba hab hfa hfb
    by_cases h0 : f a = 0
    · exact ⟨a, le_rfl, hab, h0⟩
    · have ha1 : a + 1 ≤ b := by omega
      have hdiff := hf a
      have hfa1 : 0 ≤ f (a + 1) := by
        have := abs_le.mp hdiff
        omega
      obtain ⟨e, he1, he2, he3⟩ := ih (a + 1) b (by omega) ha1 hfa1 hfb
      exact ⟨e, by omega, he2, he3⟩

lemma discrete_ivt_down (f : ℕ → ℤ) (hf : ∀ k, |f (k + 1) - f k| ≤ 1) :
    ∀ d a b : ℕ, b - a = d → a ≤ b → f a ≤ 0 → 0 ≤ f b →
      ∃ e, a ≤ e ∧ e ≤ b ∧ f e = 0 := by
  intro d
  induction d with
  | zero =>
    intro a b hba hab hfa hfb
    have : a = b := by omega
    subst this
    exact ⟨a, le_rfl, le_rfl, le_antisymm hfa hfb⟩
  | succ d ih =>
    intro a b hba hab hfa hfb
    by_cases h0 : f a = 0
    · exact ⟨a, le_rfl, hab, h0⟩
    · have ha1 : a + 1 ≤ b := by omega
      have hdiff := hf a
      have hfa1 : f (a + 1) ≤ 0 := by
        have := abs_le.mp hdiff
        omega
      obtain ⟨e, he1, he2, he3⟩ := ih (a + 1) b (by omega) ha1 hfa1 hfb
      exact ⟨e, by omega, he2, he3⟩

def isCand {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (k : ℕ) (i : Fin 2) : Prop :=
  colVal p₀ r k i = 1

def isRecv {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (k : ℕ) (i : Fin 2) : Prop :=
  colVal p₀ r k i = -1

lemma isCand_unique_i {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) {k : ℕ} {i₁ i₂ : Fin 2}
    (h₁ : isCand p₀ r k i₁) (h₂ : isCand p₀ r k i₂) : i₁ = i₂ := by
  unfold isCand colVal at h₁ h₂
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte] at h₁ h₂
    generalize r ⟨k, hk⟩ = x at h₁ h₂
    generalize colPar p₀ k = b at h₁ h₂
    fin_cases b <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases x <;> simp_all [delta]
  · simp [hk] at h₁

lemma isRecv_unique_i {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) {k : ℕ} {i₁ i₂ : Fin 2}
    (h₁ : isRecv p₀ r k i₁) (h₂ : isRecv p₀ r k i₂) : i₁ = i₂ := by
  unfold isRecv colVal at h₁ h₂
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte] at h₁ h₂
    generalize r ⟨k, hk⟩ = x at h₁ h₂
    generalize colPar p₀ k = b at h₁ h₂
    fin_cases b <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases x <;> simp_all [delta]
  · simp [hk] at h₁

lemma not_cand_and_recv {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (k : ℕ) (i : Fin 2) :
    ¬ (isCand p₀ r k i ∧ isRecv p₀ r k i) := by
  rintro ⟨h1, h2⟩
  unfold isCand at h1
  unfold isRecv at h2
  omega

lemma cand_ne_val_two {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) {k : ℕ} (hk : k < n) {i : Fin 2}
    (hc : isCand p₀ r k i) : r ⟨k, hk⟩ ≠ 2 := by
  unfold isCand colVal at hc
  simp only [hk, ↓reduceDIte] at hc
  intro h2
  rw [h2] at hc
  generalize colPar p₀ k = b at hc
  fin_cases b <;> fin_cases i <;> simp_all [delta]

lemma recv_ne_val_zero {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) {k : ℕ} (hk : k < n) {i : Fin 2}
    (hr : isRecv p₀ r k i) : r ⟨k, hk⟩ ≠ 0 := by
  unfold isRecv colVal at hr
  simp only [hk, ↓reduceDIte] at hr
  intro h0
  rw [h0] at hr
  generalize colPar p₀ k = b at hr
  fin_cases b <;> fin_cases i <;> simp_all [delta]

def BondedAt {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (c d : ℕ) (i : Fin 2) : Prop :=
  c < d ∧ d < n ∧ isCand p₀ r c i ∧ isRecv p₀ r d i ∧
    sumRange p₀ r c (d + 1) i = 0 ∧
    ∀ e, c < e → e ≤ d → sumRange p₀ r e (d + 1) i ≠ 0

lemma bondedAt_iff_min_right {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (c d : ℕ) (i : Fin 2) :
    BondedAt p₀ r c d i ↔
      c < d ∧ d < n ∧ isCand p₀ r c i ∧ isRecv p₀ r d i ∧
      sumRange p₀ r c (d + 1) i = 0 ∧
      ∀ e, c ≤ e → e < d → sumRange p₀ r c (e + 1) i ≠ 0 := by
  unfold BondedAt
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun hsum => ?_
  constructor
  · intro h e hce hed he0
    apply h (e + 1) (by omega) hed
    have := sumRange_add p₀ r (by omega : c ≤ e + 1) (by omega : e + 1 ≤ d + 1) i
    omega
  · intro h e hce hed he0
    apply h (e - 1) (by omega) (by omega)
    rw [show (e - 1) + 1 = e by omega]
    have := sumRange_add p₀ r (by omega : c ≤ e) (by omega : e ≤ d + 1) i
    omega

lemma bondedAt_unique_left {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3)
    {c₁ c₂ d : ℕ} {i₁ i₂ : Fin 2}
    (h₁ : BondedAt p₀ r c₁ d i₁) (h₂ : BondedAt p₀ r c₂ d i₂) : c₁ = c₂ ∧ i₁ = i₂ := by
  have hi : i₁ = i₂ := isRecv_unique_i p₀ r h₁.2.2.2.1 h₂.2.2.2.1
  subst hi
  refine ⟨?_, rfl⟩
  rcases lt_trichotomy c₁ c₂ with hlt | heq | hgt
  · exfalso; exact h₁.2.2.2.2.2 c₂ hlt h₂.1.le h₂.2.2.2.2.1
  · exact heq
  · exfalso; exact h₂.2.2.2.2.2 c₁ hgt h₁.1.le h₁.2.2.2.2.1

lemma bondedAt_unique_right {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3)
    {c d₁ d₂ : ℕ} {i₁ i₂ : Fin 2}
    (h₁ : BondedAt p₀ r c d₁ i₁) (h₂ : BondedAt p₀ r c d₂ i₂) : d₁ = d₂ ∧ i₁ = i₂ := by
  have hi : i₁ = i₂ := isCand_unique_i p₀ r h₁.2.2.1 h₂.2.2.1
  subst hi
  refine ⟨?_, rfl⟩
  rw [bondedAt_iff_min_right] at h₁ h₂
  rcases lt_trichotomy d₁ d₂ with hlt | heq | hgt
  · exfalso; exact h₂.2.2.2.2.2 d₁ h₁.1.le hlt h₁.2.2.2.2.1
  · exact heq
  · exfalso; exact h₁.2.2.2.2.2 d₂ h₂.1.le hgt h₂.2.2.2.2.1

lemma bondedAt_pos_prefix {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3)
    {c d : ℕ} {i : Fin 2} (hb : BondedAt p₀ r c d i)
    {e : ℕ} (hce : c ≤ e) (hed : e < d) :
    0 < sumRange p₀ r c (e + 1) i := by
  have hb' := (bondedAt_iff_min_right p₀ r c d i).mp hb
  have hne : ∀ k, c ≤ k → k < d → sumRange p₀ r c (k + 1) i ≠ 0 := hb'.2.2.2.2.2
  by_contra hle
  have hle0 : sumRange p₀ r c (e + 1) i ≤ 0 := not_lt.mp hle
  have hc0 : 0 ≤ sumRange p₀ r c (c + 1) i := by
    rw [sumRange_succ _ _ le_rfl, sumRange_empty _ _ le_rfl, zero_add]
    have : colVal p₀ r c i = 1 := hb.2.2.1
    omega
  obtain ⟨k, hck, hke, hk0⟩ := discrete_ivt
    (fun m => sumRange p₀ r c (m + 1) i)
    (fun m => by
      have hm := colVal_abs_le_one p₀ r (m + 1) i
      by_cases hcm : c ≤ m + 1
      · rw [sumRange_succ _ _ (by omega : c ≤ m + 1)]
        simpa using hm
      · rw [sumRange_empty _ _ (by omega), sumRange_empty _ _ (by omega)]
        norm_num)
    (e - c) c e rfl hce hc0 hle0
  exact hne k hck (lt_of_le_of_lt hke hed) hk0

lemma bondedAt_neg_suffix {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3)
    {c d : ℕ} {i : Fin 2} (hb : BondedAt p₀ r c d i)
    {e : ℕ} (hce : c < e) (hed : e ≤ d) :
    sumRange p₀ r e (d + 1) i < 0 := by
  have hpos := bondedAt_pos_prefix p₀ r hb (by omega : c ≤ e - 1) (by omega : e - 1 < d)
  have hadd := sumRange_add p₀ r (by omega : c ≤ e) (by omega : e ≤ d + 1) i
  rw [show (e - 1) + 1 = e by omega] at hpos
  rw [hb.2.2.2.2.1] at hadd
  omega

lemma exists_bonded_right_of_sum_le {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3)
    {c d : ℕ} {i : Fin 2} (hcd : c ≤ d) (hdn : d < n) (hc : isCand p₀ r c i)
    (hle : sumRange p₀ r c (d + 1) i ≤ 0) :
    ∃ e, c < e ∧ e ≤ d ∧ BondedAt p₀ r c e i := by
  have hc0 : 0 ≤ sumRange p₀ r c (c + 1) i := by
    rw [sumRange_succ _ _ le_rfl, sumRange_empty _ _ le_rfl, zero_add]
    have : colVal p₀ r c i = 1 := hc
    omega
  obtain ⟨e₀, hce₀, he₀d, he₀⟩ := discrete_ivt
    (fun m => sumRange p₀ r c (m + 1) i)
    (fun m => by
      have hm := colVal_abs_le_one p₀ r (m + 1) i
      by_cases hcm : c ≤ m + 1
      · rw [sumRange_succ _ _ hcm]
        simpa using hm
      · rw [sumRange_empty _ _ (by omega), sumRange_empty _ _ (by omega)]
        norm_num)
    (d - c) c d rfl hcd hc0 hle
  let S : Finset ℕ := (Finset.Icc c d).filter (fun e => sumRange p₀ r c (e + 1) i = 0)
  have hS_ne : S.Nonempty := ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hce₀, he₀d⟩, he₀⟩⟩
  let e := S.min' hS_ne
  have he_mem := Finset.min'_mem S hS_ne
  have he_icc := (Finset.mem_filter.mp he_mem).1
  have he_sum := (Finset.mem_filter.mp he_mem).2
  have he_bounds := Finset.mem_Icc.mp he_icc
  have he_gt_c : c < e := by
    by_contra hle_c
    have hec : e = c := by omega
    dsimp only [e] at hec
    rw [hec] at he_sum
    rw [sumRange_succ _ _ le_rfl, sumRange_empty _ _ le_rfl, zero_add] at he_sum
    have : colVal p₀ r c i = 1 := hc
    omega
  have he_min : ∀ k, c ≤ k → k < e → sumRange p₀ r c (k + 1) i ≠ 0 := by
    intro k hck hke hk0
    have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hck, hke.le.trans he_bounds.2⟩, hk0⟩
    exact absurd (Finset.min'_le S k hk_mem) (not_le.mpr hke)
  have he_recv : isRecv p₀ r e i := by
    have hprev_pos : 0 < sumRange p₀ r c e i := by
      have hne := he_min (e - 1) (by omega) (by omega)
      rw [show (e - 1) + 1 = e by omega] at hne
      by_contra hle_p
      have hle_p0 : sumRange p₀ r c e i ≤ 0 := not_lt.mp hle_p
      obtain ⟨k, hck, hke1, hk0⟩ := discrete_ivt
        (fun m => sumRange p₀ r c (m + 1) i)
        (fun m => by
          have hm := colVal_abs_le_one p₀ r (m + 1) i
          by_cases hcm : c ≤ m + 1
          · rw [sumRange_succ _ _ hcm]
            simpa using hm
          · rw [sumRange_empty _ _ (by omega), sumRange_empty _ _ (by omega)]
            norm_num)
        ((e - 1) - c) c (e - 1) rfl (by omega) hc0 (by rw [show (e - 1) + 1 = e by omega]; exact hle_p0)
      exact he_min k hck (by omega) hk0
    have hstep := sumRange_succ p₀ r (by omega : c ≤ e) i
    rw [he_sum] at hstep
    have hbd := abs_le.mp (colVal_abs_le_one p₀ r e i)
    unfold isRecv
    omega
  refine ⟨e, he_gt_c, he_bounds.2, ?_⟩
  rw [bondedAt_iff_min_right]
  exact ⟨he_gt_c, lt_of_le_of_lt he_bounds.2 hdn, hc, he_recv, he_sum, he_min⟩

lemma ballot_iff_all_recv_bonded {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) :
    IsBallot p₀ r ↔
      No123 r ∧ ∀ d : ℕ, d < n → ∀ i : Fin 2, isRecv p₀ r d i → ∃ c, BondedAt p₀ r c d i := by
  constructor
  · rintro ⟨hno, hball⟩
    refine ⟨hno, fun d hdn i hd => ?_⟩
    have h0 : 0 ≤ sumRange p₀ r 0 (d + 1) i := hball ⟨d + 1, by omega⟩ i
    have hd_sum : sumRange p₀ r d (d + 1) i = -1 := by
      rw [sumRange_succ _ _ le_rfl, sumRange_empty _ _ le_rfl, zero_add]
      exact hd
    let f : ℕ → ℤ := fun k => sumRange p₀ r (d - k) (d + 1) i
    have hf_step : ∀ k, |f (k + 1) - f k| ≤ 1 := by
      intro k
      by_cases hkd : k + 1 ≤ d
      · have hsub : sumRange p₀ r (d - (k + 1)) (d + 1) i =
            colVal p₀ r (d - (k + 1)) i + sumRange p₀ r (d - k) (d + 1) i := by
          have := sumRange_succ_left p₀ r (by omega : d - (k + 1) < d + 1) i
          rwa [show d - (k + 1) + 1 = d - k by omega] at this
        have habs := colVal_abs_le_one p₀ r (d - (k + 1)) i
        dsimp [f]
        rw [hsub]
        simpa [add_sub_cancel_right] using habs
      · have heq1 : d - (k + 1) = 0 := by omega
        have heq2 : d - k = 0 := by omega
        dsimp [f]
        rw [heq1, heq2, sub_self, abs_zero]
        norm_num
    obtain ⟨k₀, _, hk₀d, hk₀⟩ := discrete_ivt_down f hf_step d 0 d rfl (Nat.zero_le d)
      (by simp [f, hd_sum]) (by simpa [f] using h0)
    let S : Finset ℕ := (Finset.range (d + 1)).filter (fun k => f k = 0)
    have hS_ne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk₀⟩⟩
    let k := S.min' hS_ne
    have hk_mem := Finset.min'_mem S hS_ne
    have hk_lt : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
    have hk_sum : f k = 0 := (Finset.mem_filter.mp hk_mem).2
    have hk_pos : 0 < k := by
      by_contra h0k
      have hk0' : k = 0 := by omega
      rw [hk0'] at hk_sum
      simp [f, hd_sum] at hk_sum
    let c := d - k
    have hc_lt : c < d := by omega
    have hk_min : ∀ e, c < e → e ≤ d → sumRange p₀ r e (d + 1) i ≠ 0 := by
      intro e hce hed he0
      have hk' : d - e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
        simpa [f, show d - (d - e) = e by omega] using he0⟩
      have hle := Finset.min'_le S (d - e) hk'
      omega
    have hc_cand : isCand p₀ r c i := by
      have hprev_neg : f (k - 1) < 0 := by
        have hne := hk_min (d - (k - 1)) (by omega) (by omega)
        by_contra hge
        have hge0 : 0 ≤ f (k - 1) := not_lt.mp hge
        obtain ⟨k₁, _, hk₁, hk₁0⟩ := discrete_ivt_down f hf_step (k - 1) 0 (k - 1) rfl
          (Nat.zero_le _) (by simp [f, hd_sum]) hge0
        have hk₁_mem : k₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk₁0⟩
        exact absurd (Finset.min'_le S k₁ hk₁_mem) (not_le.mpr (by omega))
      have hsub : sumRange p₀ r c (d + 1) i =
          colVal p₀ r c i + sumRange p₀ r (d - (k - 1)) (d + 1) i := by
        have := sumRange_succ_left p₀ r (by omega : c < d + 1) i
        rwa [show c + 1 = d - (k - 1) by omega] at this
      have hk_sum' : sumRange p₀ r c (d + 1) i = 0 := hk_sum
      have hprev' : sumRange p₀ r (d - (k - 1)) (d + 1) i < 0 := hprev_neg
      have hbd := abs_le.mp (colVal_abs_le_one p₀ r c i)
      unfold isCand
      omega
    exact ⟨c, hc_lt, hdn, hc_cand, hd, hk_sum, hk_min⟩
  · rintro ⟨hno, hrecv⟩
    refine ⟨hno, fun q i => ?_⟩
    by_contra hneg
    have hlt0 : sumRange p₀ r 0 q.val i < 0 := not_le.mp hneg
    let S : Finset ℕ := (Finset.Icc 0 q.val).filter (fun m => sumRange p₀ r 0 m i < 0)
    have hS_ne : S.Nonempty := ⟨q.val, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, hlt0⟩⟩
    let m := S.min' hS_ne
    have hm_mem := Finset.min'_mem S hS_ne
    have hm_le : m ≤ q.val := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).2
    have hm_lt0 : sumRange p₀ r 0 m i < 0 := (Finset.mem_filter.mp hm_mem).2
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0' : m = 0 := by omega
      rw [hm0'] at hm_lt0
      simp [sumRange] at hm_lt0
    let d := m - 1
    have hdn : d < n := by have := q.isLt; dsimp only [d]; omega
    have hd_ge0 : 0 ≤ sumRange p₀ r 0 d i := by
      by_contra hlt_d
      have hd_mem : d ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, not_le.mp hlt_d⟩
      exact absurd (Finset.min'_le S d hd_mem) (not_le.mpr (by omega : d < m))
    have hstep := sumRange_succ p₀ r (Nat.zero_le d) i
    rw [show d + 1 = m by omega] at hstep
    have hbd := abs_le.mp (colVal_abs_le_one p₀ r d i)
    have hd_recv : isRecv p₀ r d i := by
      unfold isRecv
      omega
    obtain ⟨c, hc_lt, _, _, _, hc_sum, _⟩ := hrecv d hdn i hd_recv
    have hadd := sumRange_add p₀ r (Nat.zero_le c) (by omega : c ≤ d + 1) i
    rw [hc_sum, add_zero, show d + 1 = m by omega] at hadd
    have hc_ge0 : 0 ≤ sumRange p₀ r 0 c i := by
      by_contra hlt_c
      have hc_mem : c ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, not_le.mp hlt_c⟩
      exact absurd (Finset.min'_le S c hc_mem) (not_le.mpr (by omega : c < m))
    omega

lemma natural_match_noncrossing {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3)
    {c₀ d₀ c₁ d₁ : ℕ} {i : Fin 2}
    (hb₀ : BondedAt p₀ r c₀ d₀ i) (hb₁ : BondedAt p₀ r c₁ d₁ i)
    (hd : d₀ < d₁) : c₁ < c₀ ∨ d₀ < c₁ := by
  by_contra hbad
  have hc_range : c₀ ≤ c₁ ∧ c₁ ≤ d₀ := by omega
  have hne_c : c₀ ≠ c₁ := fun h => by
    subst h
    exact hd.ne (bondedAt_unique_right p₀ r hb₀ hb₁).1
  have hlt_c : c₀ < c₁ := lt_of_le_of_ne hc_range.1 hne_c
  have hd0_ne_c1 : c₁ ≠ d₀ := fun h => by
    subst h
    exact not_cand_and_recv p₀ r c₁ i ⟨hb₁.2.2.1, hb₀.2.2.2.1⟩
  have hc1_lt_d0 : c₁ < d₀ := lt_of_le_of_ne hc_range.2 hd0_ne_c1
  have hpos1 : 0 < sumRange p₀ r c₁ (d₀ + 1) i :=
    bondedAt_pos_prefix p₀ r hb₁ hc_range.2 hd
  have hneg2 : sumRange p₀ r c₁ (d₀ + 1) i < 0 :=
    bondedAt_neg_suffix p₀ r hb₀ hlt_c hc_range.2
  omega

lemma natural_match_nested_cand {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3)
    {c₀ d₀ c₁ : ℕ} {i : Fin 2}
    (hb₀ : BondedAt p₀ r c₀ d₀ i) (hc₁0 : c₀ ≤ c₁) (hc₁d : c₁ ≤ d₀)
    (hc₁ : isCand p₀ r c₁ i) :
    ∃ d₁, c₁ < d₁ ∧ d₁ ≤ d₀ ∧ BondedAt p₀ r c₁ d₁ i := by
  by_cases heq : c₁ = c₀
  · subst heq; exact ⟨d₀, hb₀.1, le_rfl, hb₀⟩
  · have hlt : c₀ < c₁ := lt_of_le_of_ne hc₁0 (Ne.symm heq)
    have hneg : sumRange p₀ r c₁ (d₀ + 1) i < 0 := bondedAt_neg_suffix p₀ r hb₀ hlt hc₁d
    exact exists_bonded_right_of_sum_le p₀ r hc₁d hb₀.2.1 hc₁ hneg.le

lemma bondedAt_change_left {n : ℕ} (p₀ : Bool) (r₀ r₁ : Fin n → Fin 3)
    {c' c d : ℕ} {i : Fin 2}
    (hagree : ∀ k : Fin n, k.val ≠ c' → r₁ k = r₀ k)
    (hcd : d < c') (hb : BondedAt p₀ r₀ c d i) : BondedAt p₀ r₁ c d i := by
  have hlt_cd : c < d := hb.1
  have hcol : ∀ k, k < c' → colVal p₀ r₁ k i = colVal p₀ r₀ k i := by
    intro k hk
    unfold colVal
    split_ifs with hkn
    · rw [hagree ⟨k, hkn⟩ (by dsimp only; omega)]
    · rfl
  have hsum : ∀ a b, a ≤ b → b ≤ c' → sumRange p₀ r₁ a b i = sumRange p₀ r₀ a b i := by
    intro a b hab hbc
    unfold sumRange
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    exact hcol k (by omega)
  refine ⟨hb.1, hb.2.1, ?_, ?_, ?_, ?_⟩
  · unfold isCand; rw [hcol c (by omega)]; exact hb.2.2.1
  · unfold isRecv; rw [hcol d hcd]; exact hb.2.2.2.1
  · rw [hsum c (d + 1) (by omega) (by omega)]; exact hb.2.2.2.2.1
  · intro e hce hed
    rw [hsum e (d + 1) (by omega) (by omega)]
    exact hb.2.2.2.2.2 e hce hed

lemma bondedAt_change_right {n : ℕ} (p₀ : Bool) (r₀ r₁ : Fin n → Fin 3)
    {c' c d : ℕ} {i : Fin 2}
    (hagree : ∀ k : Fin n, k.val ≠ c' → r₁ k = r₀ k)
    (hcc : c' < c) (hb : BondedAt p₀ r₀ c d i) : BondedAt p₀ r₁ c d i := by
  have hlt_cd : c < d := hb.1
  have hcol : ∀ k, c' < k → colVal p₀ r₁ k i = colVal p₀ r₀ k i := by
    intro k hk
    unfold colVal
    split_ifs with hkn
    · rw [hagree ⟨k, hkn⟩ (by dsimp only; omega)]
    · rfl
  have hsum : ∀ a b, c' < a → sumRange p₀ r₁ a b i = sumRange p₀ r₀ a b i := by
    intro a b ha
    unfold sumRange
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    exact hcol k (by omega)
  refine ⟨hb.1, hb.2.1, ?_, ?_, ?_, ?_⟩
  · unfold isCand; rw [hcol c hcc]; exact hb.2.2.1
  · unfold isRecv; rw [hcol d (by omega)]; exact hb.2.2.2.1
  · rw [hsum c (d + 1) hcc]; exact hb.2.2.2.2.1
  · intro e hce hed
    rw [hsum e (d + 1) (by omega)]
    exact hb.2.2.2.2.2 e hce hed

def IsBallotFrom {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (s : ℕ) : Prop :=
  No123 r ∧ ∀ q, s ≤ q → q ≤ n → ∀ i : Fin 2, 0 ≤ sumRange p₀ r s q i

def IsAtomic {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) : Prop :=
  0 < n ∧ IsBallot p₀ r ∧ ∀ s, 1 ≤ s → s < n → ¬ IsBallotFrom p₀ r s

lemma isBallotFrom_zero {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) :
    IsBallotFrom p₀ r 0 ↔ IsBallot p₀ r := by
  unfold IsBallotFrom IsBallot
  constructor
  · rintro ⟨hno, h⟩
    exact ⟨hno, fun q i => h q.val (Nat.zero_le _) (Nat.lt_succ_iff.mp q.isLt) i⟩
  · rintro ⟨hno, h⟩
    exact ⟨hno, fun q _ hqn i => h ⟨q, Nat.lt_succ_of_le hqn⟩ i⟩

lemma isBallotFrom_iff_suffix_recv {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3)
    (hb : IsBallot p₀ r) {s : ℕ} (hsn : s ≤ n) :
    IsBallotFrom p₀ r s ↔ ∀ d : ℕ, s ≤ d → d < n → ∀ i : Fin 2, isRecv p₀ r d i →
      ∃ c, s ≤ c ∧ BondedAt p₀ r c d i := by
  let pₛ := xor p₀ (decide (Odd s))
  let m := n - s
  let r' : Fin m → Fin 3 := fun k => r ⟨s + k.val, by omega⟩
  have hpar' : ∀ k, colPar pₛ k = colPar p₀ (s + k) := by
    intro k
    unfold colPar pₛ
    rw [Bool.xor_assoc]
    congr 1
    by_cases hs : Odd s <;> by_cases hk : Odd k <;>
      simp [hs, hk, Nat.odd_add, ← Nat.not_odd_iff_even]
  have hcol' : ∀ k i, k < m → colVal pₛ r' k i = colVal p₀ r (s + k) i := by
    intro k i hkm
    unfold colVal
    have hsk : s + k < n := by omega
    simp only [hkm, hsk, ↓reduceDIte, r', hpar']
  have hsum' : ∀ a b i, a ≤ b → b ≤ m → sumRange pₛ r' a b i = sumRange p₀ r (s + a) (s + b) i := by
    intro a b i hab hbm
    unfold sumRange
    refine Finset.sum_bij (fun k _ => s + k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ _ k₂ _ heq; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk; exact ⟨k - s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; simp only [Finset.mem_Ico] at hk; exact hcol' k i (by omega)
  have hno' : No123 r' := by
    intro k
    by_cases hkm : k.val + 1 < m
    · simp only [hkm, ↓reduceDIte]
      have h1 := hb.1 ⟨s + k.val, by omega⟩
      have hsk : (⟨s + k.val, by omega⟩ : Fin n).val + 1 < n := by dsimp; omega
      simp only [hsk, ↓reduceDIte] at h1
      exact h1
    · simp only [hkm, ↓reduceDIte]
  have hball' : IsBallotFrom p₀ r s ↔ IsBallot pₛ r' := by
    unfold IsBallotFrom IsBallot
    constructor
    · rintro ⟨_, h⟩
      refine ⟨hno', fun q i => ?_⟩
      rw [hsum' 0 q.val i (Nat.zero_le _) (Nat.lt_succ_iff.mp q.isLt), add_zero]
      exact h (s + q.val) (by omega) (by omega) i
    · rintro ⟨_, h⟩
      refine ⟨hb.1, fun q hsq hqn i => ?_⟩
      have hqs : q - s ≤ m := by omega
      have := h ⟨q - s, Nat.lt_succ_of_le hqs⟩ i
      rw [hsum' 0 (q - s) i (Nat.zero_le _) hqs, add_zero, show s + (q - s) = q by omega] at this
      exact this
  rw [hball', ballot_iff_all_recv_bonded]
  constructor
  · rintro ⟨_, hrec⟩ d hsd hdn i hd_recv
    have hdm : d - s < m := by omega
    have hd_recv' : isRecv pₛ r' (d - s) i := by
      unfold isRecv at hd_recv ⊢
      rw [hcol' (d - s) i hdm, show s + (d - s) = d by omega]
      exact hd_recv
    obtain ⟨c', hc'lt, _, hc'_cand, _, hc'_sum, hc'_min⟩ := hrec (d - s) hdm i hd_recv'
    refine ⟨s + c', by omega, ?_⟩
    have hb_eq : BondedAt p₀ r (s + c') d i := by
      refine ⟨by omega, hdn, ?_, hd_recv, ?_, ?_⟩
      · unfold isCand
        rw [← hcol' c' i (by omega)]
        exact hc'_cand
      · rw [show d + 1 = s + ((d - s) + 1) by omega, ← hsum' c' ((d - s) + 1) i (by omega) (by omega)]
        exact hc'_sum
      · intro e hce hed
        rw [show e = s + (e - s) by omega, show d + 1 = s + ((d - s) + 1) by omega,
          ← hsum' (e - s) ((d - s) + 1) i (by omega) (by omega)]
        exact hc'_min (e - s) (by omega) (by omega)
    exact hb_eq
  · intro hrec
    refine ⟨hno', fun d' hd'm i hd' => ?_⟩
    have hsd : s ≤ s + d' := by omega
    have hdn : s + d' < n := by omega
    have hd_recv : isRecv p₀ r (s + d') i := by
      unfold isRecv at hd' ⊢
      rw [← hcol' d' i hd'm]
      exact hd'
    obtain ⟨c, hsc, hbc⟩ := hrec (s + d') hsd hdn i hd_recv
    have hlt_cd' : c < s + d' := hbc.1
    have hdn_sd' : s + d' < n := hbc.2.1
    refine ⟨c - s, by omega, hd'm, ?_, hd', ?_, ?_⟩
    · unfold isCand
      rw [hcol' (c - s) i (by omega), show s + (c - s) = c by omega]
      exact hbc.2.2.1
    · rw [hsum' (c - s) (d' + 1) i (by omega) (by omega),
        show s + (c - s) = c by omega, show s + (d' + 1) = s + d' + 1 by omega]
      exact hbc.2.2.2.2.1
    · intro e' he'c he'd
      rw [hsum' e' (d' + 1) i (by omega) (by omega), show s + (d' + 1) = s + d' + 1 by omega]
      exact hbc.2.2.2.2.2 (s + e') (by omega) (by omega)

lemma atomic_crit {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (hn : 0 < n) (hb : IsBallot p₀ r) :
    IsAtomic p₀ r ↔ ∀ c : ℕ, 1 ≤ c → c < n → ∃ a b i, a < c ∧ c ≤ b ∧ BondedAt p₀ r a b i := by
  unfold IsAtomic
  simp only [hn, hb, true_and]
  constructor
  · intro hat c hc1 hcn
    have hnot := hat c hc1 hcn
    rw [isBallotFrom_iff_suffix_recv p₀ r hb hcn.le] at hnot
    push Not at hnot
    obtain ⟨d, hcd, hdn, i, hd_recv, hno_c⟩ := hnot
    obtain ⟨a, ha⟩ := (ballot_iff_all_recv_bonded p₀ r).mp hb |>.2 d hdn i hd_recv
    have hac : a < c := by
      by_contra hca
      exact hno_c a (not_lt.mp hca) ha
    exact ⟨a, d, i, hac, hcd, ha⟩
  · intro hcov s hs1 hsn hfrom
    rw [isBallotFrom_iff_suffix_recv p₀ r hb hsn.le] at hfrom
    obtain ⟨a, b, i, has, hsb, hab⟩ := hcov s hs1 hsn
    obtain ⟨c, hsc, hcb⟩ := hfrom b hsb hab.2.1 i hab.2.2.2.1
    have hac := (bondedAt_unique_left p₀ r hab hcb).1
    omega

lemma no_atomic_two (p₀ : Bool) (r : Fin 2 → Fin 3) : ¬ IsAtomic p₀ r := by
  intro hat
  have h1 := (atomic_crit p₀ r (by omega) hat.2.1).mp hat 1 le_rfl (by omega)
  obtain ⟨a, b, i, ha1, h1b, hab⟩ := h1
  have ha0 : a = 0 := by omega
  have hb1 : b = 1 := by have := hab.2.1; omega
  subst ha0 hb1
  have hno := hat.2.1.1 ⟨0, by omega⟩
  have hk : (⟨0, by omega⟩ : Fin 2).val + 1 < 2 := by decide
  simp only [hk, ↓reduceDIte] at hno
  have hq0 := hat.2.1.2 ⟨1, by omega⟩ 0
  have hq1 := hat.2.1.2 ⟨1, by omega⟩ 1
  simp only [sumRange, colVal] at hq0 hq1
  rw [Finset.sum_Ico_succ_top (by omega), Finset.Ico_self, Finset.sum_empty, zero_add] at hq0 hq1
  have hlt02 : (0 : ℕ) < 2 := by decide
  simp only [hlt02, ↓reduceDIte] at hq0 hq1
  have hc := hab.2.2.1
  have hr := hab.2.2.2.1
  have hs := hab.2.2.2.2.1
  simp only [isCand, isRecv, sumRange, colVal] at hc hr hs
  have hsum : ∑ k ∈ Finset.Ico 0 (1 + 1), (if h : k < 2 then delta (colPar p₀ k) (r ⟨k, h⟩) i else 0) =
      delta (colPar p₀ 0) (r ⟨0, by omega⟩) i + delta (colPar p₀ 1) (r ⟨1, by omega⟩) i := by
    rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
      Finset.Ico_self, Finset.sum_empty, zero_add]
    simp
  rw [hsum] at hs
  generalize r ⟨0, by omega⟩ = r0 at hc hr hs hno hq0 hq1
  generalize r ⟨1, by omega⟩ = r1 at hc hr hs hno hq0 hq1
  fin_cases p₀ <;> fin_cases i <;> fin_cases r0 <;> fin_cases r1 <;>
    simp_all [colPar, delta]

noncomputable section
open Classical

lemma isAtomic_dual {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) :
    IsAtomic (!p₀) r ↔ IsAtomic p₀ r := by
  have hsum : ∀ a b i, sumRange (!p₀) r a b i = sumRange p₀ r a b (1 - i) := by
    intro a b i
    unfold sumRange
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold colVal
    split_ifs
    · simp only [colPar, Bool.not_xor, delta_not]
    · rfl
  have hfrom : ∀ s, IsBallotFrom (!p₀) r s ↔ IsBallotFrom p₀ r s := by
    intro s
    simp only [IsBallotFrom, hsum]
    constructor
    · rintro ⟨hno, h⟩
      refine ⟨hno, fun q hsq hqn i => ?_⟩
      simpa using h q hsq hqn (1 - i)
    · rintro ⟨hno, h⟩
      exact ⟨hno, fun q hsq hqn i => h q hsq hqn (1 - i)⟩
  simp only [IsAtomic, isBallot_dual, hfrom]

lemma delta_succ_cand {p : Bool} {v : Fin 3} {i : Fin 2} (h : delta p v i = 1) :
    v.val < 2 := by
  fin_cases p <;> fin_cases v <;> fin_cases i <;> simp_all [delta]

lemma delta_succ_val {p : Bool} {v : Fin 3} {i : Fin 2} (h : delta p v i = 1)
    (hv : v.val + 1 < 3) :
    delta p ⟨v.val + 1, hv⟩ i = -1 ∧
      delta p ⟨v.val + 1, hv⟩ (1 - i) = delta p v (1 - i) + 1 := by
  fin_cases p <;> fin_cases v <;> fin_cases i <;> simp_all [delta]

lemma delta_pred_recv {p : Bool} {v : Fin 3} {j : Fin 2} (h : delta p v j = -1) :
    0 < v.val := by
  fin_cases p <;> fin_cases v <;> fin_cases j <;> simp_all [delta]

lemma delta_pred_val {p : Bool} {v : Fin 3} {j : Fin 2} (h : delta p v j = -1) :
    delta p ⟨v.val - 1, by omega⟩ j = 1 ∧
      delta p ⟨v.val - 1, by omega⟩ (1 - j) = delta p v (1 - j) - 1 := by
  fin_cases p <;> fin_cases v <;> fin_cases j <;> simp_all [delta]

lemma fin2_ne_eq {i j : Fin 2} (h : j ≠ i) : j = 1 - i := by
  fin_cases i <;> fin_cases j <;> simp_all

lemma fin2_ne_one_sub {i j : Fin 2} (h : j ≠ 1 - i) : j = i := by
  fin_cases i <;> fin_cases j <;> simp_all

lemma fin2_ne_self_sub (i : Fin 2) : i ≠ 1 - i := by
  fin_cases i <;> decide

lemma isCand_of_eq {n : ℕ} (p₀ : Bool) (r₀ r₁ : Fin n → Fin 3) {k : ℕ} (hk : k < n) {i : Fin 2}
    (heq : r₁ ⟨k, hk⟩ = r₀ ⟨k, hk⟩) (h : isCand p₀ r₁ k i) : isCand p₀ r₀ k i := by
  unfold isCand colVal at h ⊢
  simp only [hk, ↓reduceDIte] at h ⊢
  rwa [heq] at h

lemma isRecv_of_eq {n : ℕ} (p₀ : Bool) (r₀ r₁ : Fin n → Fin 3) {k : ℕ} (hk : k < n) {i : Fin 2}
    (heq : r₁ ⟨k, hk⟩ = r₀ ⟨k, hk⟩) (h : isRecv p₀ r₁ k i) : isRecv p₀ r₀ k i := by
  unfold isRecv colVal at h ⊢
  simp only [hk, ↓reduceDIte] at h ⊢
  rwa [heq] at h

lemma recv_unique_val (p : Bool) (i : Fin 2) {v₁ v₂ : Fin 3}
    (h₁ : delta p v₁ i = -1) (h₂ : delta p v₂ i = -1) : v₁ = v₂ := by
  fin_cases p <;> fin_cases i <;> fin_cases v₁ <;> fin_cases v₂ <;> simp_all [delta]

lemma isBallot_first_zero {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3)
    (hb : IsBallot p₀ r) (hn : 0 < n) : r ⟨0, hn⟩ = 0 := by
  have h0 := hb.2 ⟨1, by omega⟩ 0
  have h1 := hb.2 ⟨1, by omega⟩ 1
  simp only [sumRange, colVal] at h0 h1
  rw [Finset.sum_Ico_succ_top (by omega), Finset.Ico_self, Finset.sum_empty, zero_add] at h0 h1
  simp only [hn, ↓reduceDIte, colPar] at h0 h1
  generalize r ⟨0, hn⟩ = x at h0 h1
  fin_cases p₀ <;> fin_cases x <;> simp_all [delta]

lemma no123_adj_cand_of_zero_one {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3)
    {k : ℕ} (hk1 : k + 1 < n) (h0 : r ⟨k, by omega⟩ = 0) (h1 : r ⟨k + 1, hk1⟩ = 1) :
    ∃ i : Fin 2, isCand p₀ r k i ∧ isCand p₀ r (k + 1) i := by
  unfold isCand colVal
  have hk : k < n := by omega
  simp only [hk, hk1, ↓reduceDIte, h0, h1]
  have hpar : colPar p₀ (k + 1) = !(colPar p₀ k) := by
    unfold colPar
    by_cases hk' : Odd k <;> simp [hk', Nat.odd_add, ← Nat.not_odd_iff_even]
  rw [hpar]
  generalize colPar p₀ k = b
  cases b
  · exact ⟨0, by simp [delta], by simp [delta]⟩
  · exact ⟨1, by simp [delta], by simp [delta]⟩

lemma gstep_adj_recv_of_one_two {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3)
    {k : ℕ} (hk1 : k + 1 < n) {j : Fin 2}
    (hrk : isRecv p₀ r k j) (h1 : r ⟨k, by omega⟩ = 1) (h2 : r ⟨k + 1, hk1⟩ = 2) :
    isRecv p₀ r (k + 1) j := by
  unfold isRecv colVal at hrk ⊢
  have hk : k < n := by omega
  simp only [hk, hk1, ↓reduceDIte, h1, h2] at hrk ⊢
  have hpar : colPar p₀ (k + 1) = !(colPar p₀ k) := by
    unfold colPar
    by_cases hk' : Odd k <;> simp [hk', Nat.odd_add, ← Nat.not_odd_iff_even]
  rw [hpar]
  generalize colPar p₀ k = b at hrk ⊢
  cases b <;> fin_cases j <;> simp_all [delta]

def IsBondedRight {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (c : ℕ) : Prop :=
  ∃ d i, BondedAt p₀ r c d i

def IsBondedLeft {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (d : ℕ) : Prop :=
  ∃ c i, BondedAt p₀ r c d i

def IsUnbondedI {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (c : ℕ) (i : Fin 2) : Prop :=
  isCand p₀ r c i ∧ ¬ IsBondedRight p₀ r c

def IsUnbonded {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (c : ℕ) : Prop :=
  ∃ i, IsUnbondedI p₀ r c i

lemma isUnbondedI_unique_i {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) {c : ℕ} {i₁ i₂ : Fin 2}
    (h₁ : IsUnbondedI p₀ r c i₁) (h₂ : IsUnbondedI p₀ r c i₂) : i₁ = i₂ :=
  isCand_unique_i p₀ r h₁.1 h₂.1

lemma isUnbonded_lt {n : ℕ} {p₀ : Bool} {r : Fin n → Fin 3} {c : ℕ}
    (hu : IsUnbonded p₀ r c) : c < n := by
  obtain ⟨i, hi⟩ := hu
  have hc := hi.1
  unfold isCand colVal at hc
  split_ifs at hc with hcn
  · exact hcn
  · simp at hc

lemma isUnbondedI_iff_gt_sum {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (_hb : IsBallot p₀ r)
    {c : ℕ} (hc : c < n) {i : Fin 2} (hci : isCand p₀ r c i) :
    IsUnbondedI p₀ r c i ↔ ∀ b, c < b → b ≤ n → 0 < sumRange p₀ r c b i := by
  constructor
  · intro hu b hcb hbn
    by_contra hle
    have hle0 : sumRange p₀ r c b i ≤ 0 := not_lt.mp hle
    have hbm1 : c ≤ b - 1 := by omega
    have hbn1 : b - 1 < n := by omega
    have hle1 : sumRange p₀ r c ((b - 1) + 1) i ≤ 0 := by rwa [show b - 1 + 1 = b by omega]
    obtain ⟨d, _, _, hbd⟩ := exists_bonded_right_of_sum_le p₀ r hbm1 hbn1 hci hle1
    exact hu.2 ⟨d, i, hbd⟩
  · intro hgt
    refine ⟨hci, ?_⟩
    rintro ⟨d, i', hbd⟩
    have hi_eq : i' = i := isCand_unique_i p₀ r hbd.2.2.1 hci
    subst hi_eq
    have h0 := hgt (d + 1) (by have := hbd.1; omega) (by have := hbd.2.1; omega)
    have hsum0 := hbd.2.2.2.2.1
    omega

lemma bondedAt_change_crit {n : ℕ} (p₀ : Bool) (r₀ r₁ : Fin n → Fin 3)
    {c' c d : ℕ} {i : Fin 2}
    (hagree : ∀ k : Fin n, k.val ≠ c' → r₁ k = r₀ k)
    (hb0 : BondedAt p₀ r₀ c d i) (hnb1 : ¬ BondedAt p₀ r₁ c d i) :
    c ≤ c' ∧ c' ≤ d := by
  by_contra hnot
  have hcases : d < c' ∨ c' < c := by omega
  rcases hcases with hdc | hcc
  · exact hnb1 (bondedAt_change_left p₀ r₀ r₁ hagree hdc hb0)
  · exact hnb1 (bondedAt_change_right p₀ r₀ r₁ hagree hcc hb0)

lemma bonded_to_unbonded_interval {n : ℕ} (p₀ : Bool) (r₀ r₁ : Fin n → Fin 3)
    {c' c d : ℕ} {i : Fin 2}
    (hagree : ∀ k : Fin n, k.val ≠ c' → r₁ k = r₀ k)
    (hb0 : BondedAt p₀ r₀ c d i) (hu1 : IsUnbonded p₀ r₁ c) :
    c ≤ c' ∧ c' ≤ d := by
  apply bondedAt_change_crit p₀ r₀ r₁ hagree hb0
  intro hb1
  obtain ⟨_, hno⟩ := hu1
  exact hno.2 ⟨d, i, hb1⟩

lemma unbonded_to_bonded_interval {n : ℕ} (p₀ : Bool) (r₀ r₁ : Fin n → Fin 3)
    {c' c d : ℕ} {i : Fin 2}
    (hagree : ∀ k : Fin n, k.val ≠ c' → r₁ k = r₀ k)
    (hu0 : IsUnbonded p₀ r₀ c) (hb1 : BondedAt p₀ r₁ c d i) :
    c ≤ c' ∧ c' ≤ d := by
  apply bondedAt_change_crit p₀ r₁ r₀ (fun k hk => (hagree k hk).symm) hb1
  intro hb0
  obtain ⟨_, hno⟩ := hu0
  exact hno.2 ⟨d, i, hb0⟩

lemma sumRange_update_eq_of_ne {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3)
    {c' : ℕ} (hc' : c' < n) (v : Fin 3) {a b : ℕ} (i : Fin 2)
    (hnotin : ¬ (a ≤ c' ∧ c' < b)) :
    sumRange p₀ (Function.update r ⟨c', hc'⟩ v) a b i = sumRange p₀ r a b i := by
  unfold sumRange
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_Ico] at hk
  unfold colVal
  split_ifs with hkn
  · have hne : (⟨k, hkn⟩ : Fin n) ≠ ⟨c', hc'⟩ := by
      intro heq
      have : k = c' := congrArg Fin.val heq
      omega
    rw [Function.update_of_ne hne]
  · rfl

lemma sumRange_update_mem {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3)
    {c' : ℕ} (hc' : c' < n) (v : Fin 3) {a b : ℕ} (i : Fin 2)
    (ha : a ≤ c') (hb : c' < b) :
    sumRange p₀ (Function.update r ⟨c', hc'⟩ v) a b i =
      sumRange p₀ r a b i + (delta (colPar p₀ c') v i - delta (colPar p₀ c') (r ⟨c', hc'⟩) i) := by
  have h1 := sumRange_add p₀ (Function.update r ⟨c', hc'⟩ v) ha (by omega : c' ≤ b) i
  have h2 := sumRange_add p₀ r ha (by omega : c' ≤ b) i
  have h3 := sumRange_succ_left p₀ (Function.update r ⟨c', hc'⟩ v) hb i
  have h4 := sumRange_succ_left p₀ r hb i
  have hL : sumRange p₀ (Function.update r ⟨c', hc'⟩ v) a c' i = sumRange p₀ r a c' i :=
    sumRange_update_eq_of_ne p₀ r hc' v i (by omega)
  have hR : sumRange p₀ (Function.update r ⟨c', hc'⟩ v) (c' + 1) b i = sumRange p₀ r (c' + 1) b i :=
    sumRange_update_eq_of_ne p₀ r hc' v i (by omega)
  have hcol : colVal p₀ (Function.update r ⟨c', hc'⟩ v) c' i = delta (colPar p₀ c') v i := by
    unfold colVal
    simp only [hc', ↓reduceDIte, Function.update_self]
  have hcol0 : colVal p₀ r c' i = delta (colPar p₀ c') (r ⟨c', hc'⟩) i := by
    unfold colVal
    simp only [hc', ↓reduceDIte]
  omega

def HasNextUnbonded {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (c : ℕ) : Prop :=
  ∃ i c', IsUnbondedI p₀ r c i ∧ c < c' ∧ c' < n ∧ IsUnbondedI p₀ r c' i

def fTarget {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (c : ℕ) : ℕ :=
  if h : HasNextUnbonded p₀ r c then
    let i := Classical.choose h
    let S := (Finset.Ioo c n).filter (fun c' => IsUnbondedI p₀ r c' i)
    have hS : S.Nonempty := by
      obtain ⟨c', _, hcc', hc'n, hcu⟩ := Classical.choose_spec h
      exact ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hcc', hc'n⟩, hcu⟩⟩
    S.min' hS
  else c

def fNext {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (c : ℕ) : (Fin n → Fin 3) × ℕ :=
  if h : HasNextUnbonded p₀ r c then
    let i := Classical.choose h
    let hc := Classical.choose_spec h
    let S := (Finset.Ioo c n).filter (fun c' => IsUnbondedI p₀ r c' i)
    have hS : S.Nonempty := by
      obtain ⟨c', _, hcc', hc'n, hcu⟩ := hc
      exact ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hcc', hc'n⟩, hcu⟩⟩
    let c' := S.min' hS
    have hc'_mem := Finset.min'_mem S hS
    have hc'_bounds := Finset.mem_Ioo.mp (Finset.mem_filter.mp hc'_mem).1
    have hc'_u : IsUnbondedI p₀ r c' i := (Finset.mem_filter.mp hc'_mem).2
    have hc'_lt : c' < n := hc'_bounds.2
    have hc'_cand : delta (colPar p₀ c') (r ⟨c', hc'_lt⟩) i = 1 := by
      have := hc'_u.1
      unfold isCand colVal at this
      simpa only [hc'_lt, ↓reduceDIte] using this
    have hv_lt : (r ⟨c', hc'_lt⟩).val + 1 < 3 := by
      have := delta_succ_cand hc'_cand
      omega
    let r₁ := Function.update r ⟨c', hc'_lt⟩ ⟨(r ⟨c', hc'_lt⟩).val + 1, hv_lt⟩
    let T := (Finset.range c').filter (fun k => IsBondedRight p₀ r k ∧ IsUnbonded p₀ r₁ k)
    let c₁ := if IsUnbonded p₀ r₁ c' then c' else if hT : T.Nonempty then T.max' hT else c'
    (r₁, c₁)
  else (r, c)

lemma fTarget_spec {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) {c : ℕ} {i : Fin 2}
    (h : HasNextUnbonded p₀ r c) (hci : IsUnbondedI p₀ r c i) :
    c < fTarget p₀ r c ∧ fTarget p₀ r c < n ∧ IsUnbondedI p₀ r (fTarget p₀ r c) i ∧
      ∀ d, c < d → d < fTarget p₀ r c → ¬ IsUnbondedI p₀ r d i := by
  unfold fTarget
  simp only [h, ↓reduceDIte]
  set i₀ := Classical.choose h
  have hi₀ : i₀ = i := by
    obtain ⟨_, hcu, _, _, _⟩ := Classical.choose_spec h
    exact isUnbondedI_unique_i p₀ r hcu hci
  set S := (Finset.Ioo c n).filter (fun c' => IsUnbondedI p₀ r c' i₀)
  have hS : S.Nonempty := by
    obtain ⟨c', _, hcc', hc'n, hcu⟩ := Classical.choose_spec h
    exact ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hcc', hc'n⟩, hcu⟩⟩
  have hmem := Finset.min'_mem S hS
  have hbounds := Finset.mem_Ioo.mp (Finset.mem_filter.mp hmem).1
  have hu : IsUnbondedI p₀ r (S.min' hS) i := by
    rw [← hi₀]
    exact (Finset.mem_filter.mp hmem).2
  refine ⟨hbounds.1, hbounds.2, hu, fun d hcd hds hdu => ?_⟩
  have hd_mem : d ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Ioo.mpr ⟨hcd, lt_trans hds hbounds.2⟩, hi₀ ▸ hdu⟩
  exact absurd (Finset.min'_le S d hd_mem) (not_le.mpr hds)

lemma fNext_spec {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) {c : ℕ} {i : Fin 2}
    (h : HasNextUnbonded p₀ r c) (hci : IsUnbondedI p₀ r c i)
    (hc' : fTarget p₀ r c < n) :
    ∃ hv : (r ⟨fTarget p₀ r c, hc'⟩).val + 1 < 3,
      let c' := fTarget p₀ r c
      let r₁ := Function.update r ⟨c', hc'⟩ ⟨(r ⟨c', hc'⟩).val + 1, hv⟩
      let T := (Finset.range c').filter (fun k => IsBondedRight p₀ r k ∧ IsUnbonded p₀ r₁ k)
      (fNext p₀ r c).1 = r₁ ∧
      (fNext p₀ r c).2 = (if IsUnbonded p₀ r₁ c' then c' else if hT : T.Nonempty then T.max' hT else c') := by
  have hts := fTarget_spec p₀ r h hci
  refine ⟨?_, ?_, ?_⟩
  · have := hts.2.2.1.1
    unfold isCand colVal at this
    simp only [hc', ↓reduceDIte] at this
    have := delta_succ_cand this
    omega
  · unfold fNext fTarget
    simp only [h, ↓reduceDIte]
  · unfold fNext fTarget
    simp only [h, ↓reduceDIte]

lemma fNext_agree {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) {c : ℕ}
    (h : HasNextUnbonded p₀ r c) :
    ∀ k : Fin n, k.val ≠ fTarget p₀ r c → (fNext p₀ r c).1 k = r k := by
  have ⟨i, _, hci, _, _, _⟩ := h
  have hc' := (fTarget_spec p₀ r h hci).2.1
  obtain ⟨hv, h1, _⟩ := fNext_spec p₀ r h hci hc'
  intro k hk
  rw [h1, Function.update_of_ne]
  intro heq
  exact hk (congrArg Fin.val heq)

lemma fNext_sumVals {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) {c : ℕ}
    (h : HasNextUnbonded p₀ r c) :
    (∑ k : Fin n, ((fNext p₀ r c).1 k).val) = (∑ k : Fin n, (r k).val) + 1 := by
  have ⟨i, _, hci, _, _, _⟩ := h
  have hc' := (fTarget_spec p₀ r h hci).2.1
  obtain ⟨hv, h1, _⟩ := fNext_spec p₀ r h hci hc'
  rw [h1]
  let idx : Fin n := ⟨fTarget p₀ r c, hc'⟩
  have hsum1 : (∑ k : Fin n, (Function.update r idx ⟨(r idx).val + 1, hv⟩ k).val) =
      (Function.update r idx ⟨(r idx).val + 1, hv⟩ idx).val +
        ∑ k ∈ Finset.univ.erase idx, (Function.update r idx ⟨(r idx).val + 1, hv⟩ k).val :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)).symm
  have hsum2 : (∑ k : Fin n, (r k).val) =
      (r idx).val + ∑ k ∈ Finset.univ.erase idx, (r k).val :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)).symm
  rw [hsum1, hsum2, Function.update_self]
  have hcongr : ∑ k ∈ Finset.univ.erase idx, (Function.update r idx ⟨(r idx).val + 1, hv⟩ k).val =
      ∑ k ∈ Finset.univ.erase idx, (r k).val := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hcongr]
  dsimp
  omega

def IsPrefixUnbonded {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (q k : ℕ) (j : Fin 2) : Prop :=
  k < q ∧ isCand p₀ r k j ∧ ∀ b, k < b → b ≤ q → 0 < sumRange p₀ r k b j

lemma card_prefixUnbonded_eq_sumRange {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3)
    (hb : IsBallot p₀ r) (j : Fin 2) :
    ∀ q, q ≤ n →
      (((Finset.range q).filter (fun k => IsPrefixUnbonded p₀ r q k j)).card : ℤ) =
        sumRange p₀ r 0 q j := by
  intro q hqn
  induction q with
  | zero =>
    simp [IsPrefixUnbonded, sumRange]
  | succ q ih =>
    have ih' := ih (by omega)
    have hq_lt : q < n := by omega
    have hstep := sumRange_succ p₀ r (Nat.zero_le q) j
    have hbd := colVal_abs_le_one p₀ r q j
    have hcases : colVal p₀ r q j = 0 ∨ colVal p₀ r q j = 1 ∨ colVal p₀ r q j = -1 := by
      have := abs_le.mp hbd
      omega
    rcases hcases with h0 | h1 | hm1
    · have hfilt : (Finset.range (q + 1)).filter (fun k => IsPrefixUnbonded p₀ r (q + 1) k j) =
          (Finset.range q).filter (fun k => IsPrefixUnbonded p₀ r q k j) := by
        rw [Finset.ext_iff]
        intro k
        simp only [Finset.mem_filter, Finset.mem_range]
        simp only [IsPrefixUnbonded]
        constructor
        · rintro ⟨_, hk1, hkc, hkb⟩
          have hne : k ≠ q := by
            intro heq; subst heq
            have : colVal p₀ r k j = 1 := hkc
            omega
          refine ⟨by omega, by omega, hkc, fun b hkb' hbq => hkb b hkb' (by omega)⟩
        · rintro ⟨hkq, _, hkc, hkb⟩
          refine ⟨by omega, by omega, hkc, fun b hkb' hbq1 => ?_⟩
          by_cases hbq : b ≤ q
          · exact hkb b hkb' hbq
          · have hbq' : b = q + 1 := by omega
            subst hbq'
            rw [sumRange_succ _ _ (by omega : k ≤ q), h0, add_zero]
            exact hkb q (by omega) le_rfl
      rw [hfilt, ih', hstep, h0, add_zero]
    · have hq_not : q ∉ (Finset.range q).filter (fun k => IsPrefixUnbonded p₀ r q k j) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      have hfilt : (Finset.range (q + 1)).filter (fun k => IsPrefixUnbonded p₀ r (q + 1) k j) =
          insert q ((Finset.range q).filter (fun k => IsPrefixUnbonded p₀ r q k j)) := by
        rw [Finset.ext_iff]
        intro k
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
        simp only [IsPrefixUnbonded]
        constructor
        · rintro ⟨_, hk1, hkc, hkb⟩
          by_cases heq : k = q
          · left; exact heq
          · right
            refine ⟨by omega, by omega, hkc, fun b hkb' hbq => hkb b hkb' (by omega)⟩
        · rintro (heq | ⟨hkq, _, hkc, hkb⟩)
          · rw [heq]
            refine ⟨by omega, by omega, h1, fun b hkb hbq => ?_⟩
            have hbq' : b = q + 1 := by omega
            subst hbq'
            rw [sumRange_succ _ _ le_rfl, sumRange_empty _ _ le_rfl, zero_add, h1]
            norm_num
          · refine ⟨by omega, by omega, hkc, fun b hkb' hbq1 => ?_⟩
            by_cases hbq : b ≤ q
            · exact hkb b hkb' hbq
            · have hbq' : b = q + 1 := by omega
              subst hbq'
              rw [sumRange_succ _ _ (by omega : k ≤ q), h1]
              have := hkb q (by omega) le_rfl
              omega
      rw [hfilt, Finset.card_insert_of_notMem hq_not, Nat.cast_add, Nat.cast_one, ih', hstep, h1]
    · have hrecv : isRecv p₀ r q j := hm1
      obtain ⟨c, hbond⟩ := ((ballot_iff_all_recv_bonded p₀ r).mp hb).2 q hq_lt j hrecv
      have hcq := hbond.1
      have hc_in : c ∈ (Finset.range q).filter (fun k => IsPrefixUnbonded p₀ r q k j) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        simp only [IsPrefixUnbonded]
        refine ⟨hcq, hcq, hbond.2.2.1, fun b hcb hbq => ?_⟩
        by_cases hbq_lt : b < q + 1
        · exact by
            have := bondedAt_pos_prefix p₀ r hbond (by omega : c ≤ b - 1) (by omega : b - 1 < q)
            rwa [show b - 1 + 1 = b by omega] at this
        · omega
      have hfilt : (Finset.range q).filter (fun k => IsPrefixUnbonded p₀ r q k j) =
          insert c ((Finset.range (q + 1)).filter (fun k => IsPrefixUnbonded p₀ r (q + 1) k j)) := by
        rw [Finset.ext_iff]
        intro k
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
        simp only [IsPrefixUnbonded]
        constructor
        · rintro ⟨hkq, _, hkc, hkb⟩
          by_cases heq : k = c
          · left; exact heq
          · right
            refine ⟨by omega, by omega, hkc, fun b hkb' hbq1 => ?_⟩
            by_cases hbq : b ≤ q
            · exact hkb b hkb' hbq
            · have hbq' : b = q + 1 := by omega
              subst hbq'
              by_cases hkc_lt : k < c
              · have hpos := hkb c hkc_lt hcq.le
                have hadd := sumRange_add p₀ r hkc_lt.le (by omega : c ≤ q + 1) j
                rw [hbond.2.2.2.2.1, add_zero] at hadd
                omega
              · have hck : c < k := by omega
                have hneg := bondedAt_neg_suffix p₀ r hbond hck hkq.le
                have hstepk := sumRange_succ p₀ r hkq.le j
                have hpos := hkb q hkq le_rfl
                have : colVal p₀ r q j = -1 := hm1
                omega
        · rintro (rfl | ⟨hk1, _, hkc, hkb⟩)
          · exact Finset.mem_filter.mp hc_in |>.1 |> fun h =>
              ⟨Finset.mem_range.mp h, (Finset.mem_filter.mp hc_in).2⟩
          · have hkq : k < q := by
              by_contra hge
              have heq : k = q := by omega
              subst heq
              have : colVal p₀ r k j = 1 := hkc
              omega
            exact ⟨hkq, hkq, hkc, fun b hkb' hbq => hkb b hkb' (by omega)⟩
      have hc_not : c ∉ (Finset.range (q + 1)).filter (fun k => IsPrefixUnbonded p₀ r (q + 1) k j) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        simp only [IsPrefixUnbonded]
        rintro ⟨_, _, _, hkb⟩
        have := hkb (q + 1) (by omega) le_rfl
        have := hbond.2.2.2.2.1
        omega
      rw [hfilt, Finset.card_insert_of_notMem hc_not, Nat.cast_add, Nat.cast_one] at ih'
      rw [hstep, hm1]
      omega

lemma card_unbondedI_eq_sumRange {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3)
    (hb : IsBallot p₀ r) (j : Fin 2) :
    (((Finset.range n).filter (fun k => IsUnbondedI p₀ r k j)).card : ℤ) =
      sumRange p₀ r 0 n j := by
  have h1 := card_prefixUnbonded_eq_sumRange p₀ r hb j n le_rfl
  convert h1 using 2
  congr 1
  rw [Finset.ext_iff]
  intro k
  simp only [Finset.mem_filter, Finset.mem_range]
  simp only [IsPrefixUnbonded]
  constructor
  · rintro ⟨hkn, hku⟩
    exact ⟨hkn, hkn, hku.1, (isUnbondedI_iff_gt_sum p₀ r hb hkn hku.1).mp hku⟩
  · rintro ⟨hkn, _, hkc, hkb⟩
    exact ⟨hkn, (isUnbondedI_iff_gt_sum p₀ r hb hkn hkc).mpr hkb⟩

lemma exists_new_unbonded_of_sum_gt {n : ℕ} (p₀ : Bool) (r₀ r₁ : Fin n → Fin 3)
    (hb0 : IsBallot p₀ r₀) (hb1 : IsBallot p₀ r₁) (j : Fin 2)
    (hlt : sumRange p₀ r₀ 0 n j < sumRange p₀ r₁ 0 n j) :
    ∃ k < n, IsUnbondedI p₀ r₁ k j ∧ ¬ IsUnbondedI p₀ r₀ k j := by
  let S0 := (Finset.range n).filter (fun k => IsUnbondedI p₀ r₀ k j)
  let S1 := (Finset.range n).filter (fun k => IsUnbondedI p₀ r₁ k j)
  have hc0 : (S0.card : ℤ) = sumRange p₀ r₀ 0 n j := card_unbondedI_eq_sumRange p₀ r₀ hb0 j
  have hc1 : (S1.card : ℤ) = sumRange p₀ r₁ 0 n j := card_unbondedI_eq_sumRange p₀ r₁ hb1 j
  have hcard : S0.card < S1.card := by omega
  by_contra hsub
  push Not at hsub
  have hle : S1 ⊆ S0 := by
    intro k hk
    simp only [S1, S0, Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨hk.1, hsub k hk.1 hk.2⟩
  exact absurd (Finset.card_le_card hle) (not_le.mpr hcard)

lemma f_welldefined {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (hb : IsBallot p₀ r)
    {c : ℕ} {i : Fin 2} (h : HasNextUnbonded p₀ r c) (hci : IsUnbondedI p₀ r c i)
    (hno_bad : ¬ (∃ hc' : fTarget p₀ r c < n, 0 < fTarget p₀ r c ∧
      r ⟨fTarget p₀ r c - 1, by omega⟩ = 0 ∧ r ⟨fTarget p₀ r c, hc'⟩ = 1)) :
    let (r₁, c₁) := fNext p₀ r c
    IsBallot p₀ r₁ ∧
    (¬ IsUnbonded p₀ r₁ (fTarget p₀ r c) →
      ∃ k, k < fTarget p₀ r c ∧ IsBondedRight p₀ r k ∧ IsUnbonded p₀ r₁ k) ∧
    IsUnbondedI p₀ r₁ c₁ (1 - i) ∧ c₁ < n := by
  obtain ⟨hcc', hc'n, hc'u, hmin⟩ := fTarget_spec p₀ r h hci
  obtain ⟨hv, hr1_eq, hc1_eq⟩ := fNext_spec p₀ r h hci hc'n
  set c' := fTarget p₀ r c
  set r₁ := (fNext p₀ r c).1
  set c₁ := (fNext p₀ r c).2
  have hc'cand : delta (colPar p₀ c') (r ⟨c', hc'n⟩) i = 1 := by
    have := hc'u.1
    unfold isCand colVal at this
    simpa only [hc'n, ↓reduceDIte] using this
  have hdv := delta_succ_val hc'cand hv
  have hagree : ∀ k : Fin n, k.val ≠ c' → r₁ k = r k := fNext_agree p₀ r h
  have hr1_no123 : No123 r₁ := by
    intro k
    by_cases hk : k.val + 1 < n
    · simp only [hk, ↓reduceDIte]
      rintro ⟨h0, h2⟩
      by_cases hkc' : k.val = c'
      · rw [hr1_eq] at h0
        have hk_eq : k = ⟨c', hc'n⟩ := Fin.ext hkc'
        rw [hk_eq, Function.update_self] at h0
        have hval := congrArg Fin.val h0
        simp at hval
      · by_cases hk1c' : k.val + 1 = c'
        · have hk_val : r ⟨k.val, k.isLt⟩ = 0 := by
            rw [← hagree k hkc']
            simpa using h0
          have hc'_val : (r ⟨c', hc'n⟩).val = 1 := by
            rw [hr1_eq] at h2
            have heq : (⟨k.val + 1, hk⟩ : Fin n) = ⟨c', hc'n⟩ := Fin.ext hk1c'
            rw [heq, Function.update_self] at h2
            have hval : (r ⟨c', hc'n⟩).val + 1 = 2 := by simpa using congrArg Fin.val h2
            omega
          have hc'_fin : r ⟨c', hc'n⟩ = 1 := Fin.ext hc'_val
          have hc'k : c' = k.val + 1 := hk1c'.symm
          have hc'_pos : 0 < c' := by rw [hc'k]; exact Nat.succ_pos _
          exact hno_bad ⟨hc'n, hc'_pos, by
            have heq : (⟨c' - 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
            rw [heq]; exact hk_val, hc'_fin⟩
        · have hno := hb.1 k
          simp only [hk, ↓reduceDIte] at hno
          rw [hagree k hkc'] at h0
          rw [hagree ⟨k.val + 1, hk⟩ hk1c'] at h2
          exact hno ⟨h0, h2⟩
    · simp only [hk, ↓reduceDIte]
  have hsum_eq : ∀ q : Fin (n + 1), ∀ j : Fin 2,
      sumRange p₀ r₁ 0 q.val j =
        if q.val ≤ c' then sumRange p₀ r 0 q.val j
        else sumRange p₀ r 0 q.val j +
          (delta (colPar p₀ c') ⟨(r ⟨c', hc'n⟩).val + 1, hv⟩ j - delta (colPar p₀ c') (r ⟨c', hc'n⟩) j) := by
    intro q j
    rw [hr1_eq]
    split_ifs with hqc
    · exact sumRange_update_eq_of_ne p₀ r hc'n _ j (by omega)
    · exact sumRange_update_mem p₀ r hc'n _ j (Nat.zero_le c') (by omega)
  have hr1_ballot : IsBallot p₀ r₁ := by
    refine ⟨hr1_no123, fun q j => ?_⟩
    rw [hsum_eq q j]
    split_ifs with hqc
    · exact hb.2 q j
    · by_cases hj : j = i
      · have hdiff : delta (colPar p₀ c') ⟨(r ⟨c', hc'n⟩).val + 1, hv⟩ j -
            delta (colPar p₀ c') (r ⟨c', hc'n⟩) j = -2 := by
          rw [hj, hdv.1, hc'cand]
          norm_num
        rw [hdiff]
        have hc_lt : c < n := isUnbonded_lt ⟨i, hci⟩
        have hpos1 : 0 < sumRange p₀ r c c' i :=
          (isUnbondedI_iff_gt_sum p₀ r hb hc_lt hci.1).mp hci c' hcc' hc'n.le
        have hpos2 : 0 < sumRange p₀ r c' q.val i :=
          (isUnbondedI_iff_gt_sum p₀ r hb hc'n hc'u.1).mp hc'u q.val (by omega) (Nat.lt_succ_iff.mp q.isLt)
        have h0c : 0 ≤ sumRange p₀ r 0 c i := hb.2 ⟨c, by omega⟩ i
        have hadd1 := sumRange_add p₀ r (Nat.zero_le c) hcc'.le i
        have hadd2 := sumRange_add p₀ r (Nat.zero_le c') (by omega : c' ≤ q.val) i
        rw [hj]
        omega
      · have hj' : j = 1 - i := fin2_ne_eq hj
        have hdiff : delta (colPar p₀ c') ⟨(r ⟨c', hc'n⟩).val + 1, hv⟩ j -
            delta (colPar p₀ c') (r ⟨c', hc'n⟩) j = 1 := by
          rw [hj', hdv.2]
          ring
        rw [hdiff]
        have := hb.2 q j
        omega
  have hex_unb : ¬ IsUnbonded p₀ r₁ c' →
      ∃ k, k < c' ∧ IsBondedRight p₀ r k ∧ IsUnbonded p₀ r₁ k := by
    intro hnu
    let j := 1 - i
    have hdiff_n : sumRange p₀ r 0 n j < sumRange p₀ r₁ 0 n j := by
      have := hsum_eq ⟨n, Nat.lt_succ_self n⟩ j
      have hnle : ¬ n ≤ c' := by omega
      simp only [hnle, ↓reduceIte] at this
      have hdv2 : delta (colPar p₀ c') ⟨(r ⟨c', hc'n⟩).val + 1, hv⟩ j =
          delta (colPar p₀ c') (r ⟨c', hc'n⟩) j + 1 := hdv.2
      rw [this, hdv2]
      omega
    obtain ⟨k, hkn, hku, hnu0⟩ := exists_new_unbonded_of_sum_gt p₀ r r₁ hb hr1_ballot j hdiff_n
    have hkne : k ≠ c' := fun h => hnu (h ▸ ⟨j, hku⟩)
    have hkc0 : isCand p₀ r k j := by
      have := hku.1
      unfold isCand colVal at this ⊢
      simp only [hkn, ↓reduceDIte] at this ⊢
      rwa [hagree ⟨k, hkn⟩ hkne] at this
    have hkbond0 : IsBondedRight p₀ r k := by
      by_contra hnub
      exact hnu0 ⟨hkc0, hnub⟩
    obtain ⟨d, i', hbd⟩ := hkbond0
    have hkc' : k < c' := by
      have hint := bonded_to_unbonded_interval p₀ r r₁ hagree hbd ⟨j, hku⟩
      omega
    exact ⟨k, hkc', ⟨d, i', hbd⟩, ⟨j, hku⟩⟩
  have hdiff_other : ∀ {k}, IsUnbonded p₀ r₁ k → k ≠ c' → IsBondedRight p₀ r k →
      IsUnbondedI p₀ r₁ k (1 - i) := by
    intro k hku1 hkne hkbond0
    obtain ⟨j', hkj'⟩ := hku1
    obtain ⟨d, i', hbd⟩ := hkbond0
    have hint := bonded_to_unbonded_interval p₀ r r₁ hagree hbd ⟨j', hkj'⟩
    have hkc' : k < c' := by omega
    have hj_cand : isCand p₀ r k j' := by
      have hkn : k < n := by omega
      have := hkj'.1
      unfold isCand colVal at this ⊢
      simp only [hkn, ↓reduceDIte] at this ⊢
      rwa [hagree ⟨k, hkn⟩ hkne] at this
    have hi'_eq : i' = j' := isCand_unique_i p₀ r hbd.2.2.1 hj_cand
    have hbd' : BondedAt p₀ r k d j' := hi'_eq ▸ hbd
    have heq_sum0 : sumRange p₀ r k (d + 1) j' = 0 := hbd'.2.2.2.2.1
    have hlt_sum1 : 0 < sumRange p₀ r₁ k (d + 1) j' :=
      (isUnbondedI_iff_gt_sum p₀ r₁ hr1_ballot (by omega) hkj'.1).mp hkj' (d + 1) (by omega) (by have := hbd'.2.1; omega)
    have hsum_upd : sumRange p₀ r₁ k (d + 1) j' =
        sumRange p₀ r k (d + 1) j' +
          (delta (colPar p₀ c') ⟨(r ⟨c', hc'n⟩).val + 1, hv⟩ j' - delta (colPar p₀ c') (r ⟨c', hc'n⟩) j') := by
      rw [hr1_eq]
      exact sumRange_update_mem p₀ r hc'n _ j' hkc'.le (by omega)
    have hj_ne : j' ≠ i := by
      intro heq
      rw [heq] at heq_sum0 hlt_sum1 hsum_upd
      rw [hdv.1, hc'cand] at hsum_upd
      omega
    have hj_eq : j' = 1 - i := fin2_ne_eq hj_ne
    exact hj_eq ▸ hkj'
  refine ⟨hr1_ballot, hex_unb, ?_⟩
  change IsUnbondedI p₀ r₁ c₁ (1 - i) ∧ c₁ < n
  rw [hc1_eq]
  have hr1_upd : Function.update r ⟨fTarget p₀ r c, hc'n⟩ ⟨(r ⟨fTarget p₀ r c, hc'n⟩).val + 1, hv⟩ = r₁ := hr1_eq.symm
  rw [hr1_upd]
  by_cases huc' : IsUnbonded p₀ r₁ c'
  · have hc'u_j : IsUnbondedI p₀ r₁ c' (1 - i) := by
      obtain ⟨j', hcj'⟩ := huc'
      have hj_ne : j' ≠ i := by
        intro heq
        have hc1 := hcj'.1
        unfold isCand colVal at hc1
        have hr1_at : r₁ ⟨c', hc'n⟩ = ⟨(r ⟨c', hc'n⟩).val + 1, hv⟩ := by
          rw [hr1_eq]; dsimp only [c']; exact Function.update_self _ _ _
        simp only [hc'n, ↓reduceDIte, hr1_at] at hc1
        rw [heq, hdv.1] at hc1
        omega
      have hj_eq : j' = 1 - i := fin2_ne_eq hj_ne
      exact hj_eq ▸ hcj'
    simp only [show IsUnbonded p₀ r₁ (fTarget p₀ r c) from huc', ↓reduceIte]
    exact ⟨hc'u_j, hc'n⟩
  · simp only [show ¬ IsUnbonded p₀ r₁ (fTarget p₀ r c) from huc', ↓reduceIte]
    obtain ⟨k, hkc', hkb0, hku1⟩ := hex_unb huc'
    let T := (Finset.range c').filter (fun k => IsBondedRight p₀ r k ∧ IsUnbonded p₀ r₁ k)
    have hT : T.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkc', hkb0, hku1⟩⟩
    have hT' : ({k ∈ Finset.range (fTarget p₀ r c) | IsBondedRight p₀ r k ∧ IsUnbonded p₀ r₁ k} : Finset ℕ).Nonempty := hT
    simp only [hT', ↓reduceDIte]
    have hm := Finset.mem_filter.mp (Finset.max'_mem T hT)
    have hm_lt : T.max' hT < c' := Finset.mem_range.mp hm.1
    exact ⟨hdiff_other hm.2.2 hm_lt.ne hm.2.1, lt_trans hm_lt hc'n⟩

lemma f_removedbond {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (hb : IsBallot p₀ r)
    {c : ℕ} {i : Fin 2} (h : HasNextUnbonded p₀ r c) (hci : IsUnbondedI p₀ r c i)
    (hno_bad : ¬ (∃ hc' : fTarget p₀ r c < n, 0 < fTarget p₀ r c ∧
      r ⟨fTarget p₀ r c - 1, by omega⟩ = 0 ∧ r ⟨fTarget p₀ r c, hc'⟩ = 1))
    {k : ℕ} (hkb : IsBondedRight p₀ r k) (hku : IsUnbonded p₀ (fNext p₀ r c).1 k) :
    k = (fNext p₀ r c).2 := by
  obtain ⟨hcc', hc'n, hc'u, _⟩ := fTarget_spec p₀ r h hci
  obtain ⟨hv, hr1_eq, hc1_eq⟩ := fNext_spec p₀ r h hci hc'n
  set c' := fTarget p₀ r c
  set r₁ := (fNext p₀ r c).1
  set c₁ := (fNext p₀ r c).2
  have hagree : ∀ m : Fin n, m.val ≠ c' → r₁ m = r m := fNext_agree p₀ r h
  obtain ⟨hr1_ballot, hex_unb, hc1_u, _⟩ := f_welldefined p₀ r hb h hci hno_bad
  have hkne : k ≠ c' := by
    intro heq
    subst heq
    obtain ⟨d, i', hbd⟩ := hkb
    have hi'_eq : i' = i := isCand_unique_i p₀ r hbd.2.2.1 hc'u.1
    exact hc'u.2 ⟨d, i', hbd⟩
  obtain ⟨d, i', hbd⟩ := hkb
  have hint := bonded_to_unbonded_interval p₀ r r₁ hagree hbd hku
  have hkc' : k < c' := by omega
  obtain ⟨j, hkj⟩ := hku
  have hkc_cand : isCand p₀ r k j := by
    have hkn : k < n := by omega
    have := hkj.1
    unfold isCand colVal at this ⊢
    simp only [hkn, ↓reduceDIte] at this ⊢
    rwa [hagree ⟨k, hkn⟩ hkne] at this
  have hi'_eq : i' = j := isCand_unique_i p₀ r hbd.2.2.1 hkc_cand
  have hbd' : BondedAt p₀ r k d j := hi'_eq ▸ hbd
  have hc'cand : delta (colPar p₀ c') (r ⟨c', hc'n⟩) i = 1 := by
    have := hc'u.1
    unfold isCand colVal at this
    simpa only [hc'n, ↓reduceDIte] using this
  have hdv := delta_succ_val hc'cand hv
  have hsum_upd : sumRange p₀ r₁ k (d + 1) j =
      sumRange p₀ r k (d + 1) j +
        (delta (colPar p₀ c') ⟨(r ⟨c', hc'n⟩).val + 1, hv⟩ j - delta (colPar p₀ c') (r ⟨c', hc'n⟩) j) := by
    rw [hr1_eq]
    exact sumRange_update_mem p₀ r hc'n _ j hkc'.le (by omega)
  have hgt_sum1 : 0 < sumRange p₀ r₁ k (d + 1) j :=
    (isUnbondedI_iff_gt_sum p₀ r₁ hr1_ballot (by omega) hkj.1).mp hkj (d + 1) (by omega) (by have := hbd'.2.1; omega)
  have hj_ne : j ≠ i := by
    intro heq
    have hsum0 := hbd'.2.2.2.2.1
    rw [heq] at hsum_upd hgt_sum1 hsum0
    rw [hdv.1, hc'cand, hsum0] at hsum_upd
    omega
  have hj_eq : j = 1 - i := fin2_ne_eq hj_ne
  have hbdj : BondedAt p₀ r k d (1 - i) := hj_eq ▸ hbd'
  have hkjj : IsUnbondedI p₀ r₁ k (1 - i) := hj_eq ▸ hkj
  have hsum_upd' : sumRange p₀ r₁ k (d + 1) (1 - i) =
      sumRange p₀ r k (d + 1) (1 - i) +
        (delta (colPar p₀ c') ⟨(r ⟨c', hc'n⟩).val + 1, hv⟩ (1 - i) - delta (colPar p₀ c') (r ⟨c', hc'n⟩) (1 - i)) :=
    hj_eq ▸ hsum_upd
  have hc1_ne : c₁ ≠ c' := by
    intro heq
    have hc'u1 : IsUnbondedI p₀ r₁ c' (1 - i) := heq ▸ hc1_u
    have hpos1 : 0 < sumRange p₀ r₁ c' (d + 1) (1 - i) :=
      (isUnbondedI_iff_gt_sum p₀ r₁ hr1_ballot hc'n hc'u1.1).mp hc'u1 (d + 1) (by omega) (by have := hbdj.2.1; omega)
    have hpos2 : 0 < sumRange p₀ r₁ k c' (1 - i) :=
      (isUnbondedI_iff_gt_sum p₀ r₁ hr1_ballot (by omega) hkjj.1).mp hkjj c' hkc' hc'n.le
    have hadd := sumRange_add p₀ r₁ hkc'.le (by omega : c' ≤ d + 1) (1 - i)
    rw [hbdj.2.2.2.2.1, hdv.2] at hsum_upd'
    omega
  have hnu_c' : ¬ IsUnbonded p₀ r₁ c' := by
    intro huc'
    have hc1_eq' : c₁ = c' := by
      have hr1_upd : Function.update r ⟨fTarget p₀ r c, hc'n⟩ ⟨(r ⟨fTarget p₀ r c, hc'n⟩).val + 1, hv⟩ = r₁ := hr1_eq.symm
      rw [hc1_eq, hr1_upd]
      simp only [show IsUnbonded p₀ r₁ (fTarget p₀ r c) from huc', ↓reduceIte]
      rfl
    exact hc1_ne hc1_eq'
  have hc1_le : k ≤ c₁ := by
    have hr1_upd : Function.update r ⟨fTarget p₀ r c, hc'n⟩ ⟨(r ⟨fTarget p₀ r c, hc'n⟩).val + 1, hv⟩ = r₁ := hr1_eq.symm
    change k ≤ c₁
    rw [hc1_eq, hr1_upd]
    simp only [show ¬ IsUnbonded p₀ r₁ (fTarget p₀ r c) from hnu_c', ↓reduceIte]
    let T := (Finset.range c').filter (fun m => IsBondedRight p₀ r m ∧ IsUnbonded p₀ r₁ m)
    have hkT : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkc', ⟨d, i', hbd⟩, ⟨j, hkj⟩⟩
    have hT : T.Nonempty := ⟨k, hkT⟩
    have hT' : ({m ∈ Finset.range (fTarget p₀ r c) | IsBondedRight p₀ r m ∧ IsUnbonded p₀ r₁ m} : Finset ℕ).Nonempty := hT
    simp only [hT', ↓reduceDIte]
    exact Finset.le_max' T k hkT
  have hc1_lt : c₁ < c' := by
    have hr1_upd : Function.update r ⟨fTarget p₀ r c, hc'n⟩ ⟨(r ⟨fTarget p₀ r c, hc'n⟩).val + 1, hv⟩ = r₁ := hr1_eq.symm
    rw [hc1_eq, hr1_upd]
    simp only [show ¬ IsUnbonded p₀ r₁ (fTarget p₀ r c) from hnu_c', ↓reduceIte]
    obtain ⟨m, hmc', hmb, hmu⟩ := hex_unb hnu_c'
    let T := (Finset.range c').filter (fun m => IsBondedRight p₀ r m ∧ IsUnbonded p₀ r₁ m)
    have hT : T.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmc', hmb, hmu⟩⟩
    have hT' : ({m ∈ Finset.range (fTarget p₀ r c) | IsBondedRight p₀ r m ∧ IsUnbonded p₀ r₁ m} : Finset ℕ).Nonempty := hT
    simp only [hT', ↓reduceDIte]
    exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem T hT)).1
  by_contra hkne_c1
  have hkc1 : k < c₁ := lt_of_le_of_ne hc1_le hkne_c1
  have hc1_in : c₁ ∈ (Finset.range c').filter (fun m => IsBondedRight p₀ r m ∧ IsUnbonded p₀ r₁ m) := by
    have hr1_upd : Function.update r ⟨fTarget p₀ r c, hc'n⟩ ⟨(r ⟨fTarget p₀ r c, hc'n⟩).val + 1, hv⟩ = r₁ := hr1_eq.symm
    have : c₁ = _ := hc1_eq
    rw [hr1_upd] at this
    simp only [show ¬ IsUnbonded p₀ r₁ (fTarget p₀ r c) from hnu_c', ↓reduceIte] at this
    obtain ⟨m, hmc', hmb, hmu⟩ := hex_unb hnu_c'
    let T := (Finset.range c').filter (fun m => IsBondedRight p₀ r m ∧ IsUnbonded p₀ r₁ m)
    have hT : T.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmc', hmb, hmu⟩⟩
    have hT' : ({m ∈ Finset.range (fTarget p₀ r c) | IsBondedRight p₀ r m ∧ IsUnbonded p₀ r₁ m} : Finset ℕ).Nonempty := hT
    simp only [hT', ↓reduceDIte] at this
    rw [this]
    exact Finset.max'_mem T hT
  have hc1_bond0 := (Finset.mem_filter.mp hc1_in).2.1
  obtain ⟨d1, i1, hbd1⟩ := hc1_bond0
  have hint1 := bonded_to_unbonded_interval p₀ r r₁ hagree hbd1 ⟨1 - i, hc1_u⟩
  have hsum_k : sumRange p₀ r₁ k (d + 1) (1 - i) = 1 := by
    rw [hbdj.2.2.2.2.1, hdv.2] at hsum_upd'
    omega
  have hadd_k := sumRange_add p₀ r₁ hkc1.le (by omega : c₁ ≤ d + 1) (1 - i)
  have hpos_kc1 : 0 < sumRange p₀ r₁ k c₁ (1 - i) :=
    (isUnbondedI_iff_gt_sum p₀ r₁ hr1_ballot (by omega) hkjj.1).mp hkjj c₁ hkc1 (hc1_lt.le.trans hc'n.le)
  have hpos_c1d : 0 < sumRange p₀ r₁ c₁ (d + 1) (1 - i) :=
    (isUnbondedI_iff_gt_sum p₀ r₁ hr1_ballot (hc1_lt.trans hc'n) hc1_u.1).mp hc1_u (d + 1) (by omega) (by have := hbdj.2.1; omega)
  omega

lemma f_addedbond {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (hb : IsBallot p₀ r)
    {c : ℕ} {i : Fin 2} (h : HasNextUnbonded p₀ r c) (hci : IsUnbondedI p₀ r c i)
    (hno_bad : ¬ (∃ hc' : fTarget p₀ r c < n, 0 < fTarget p₀ r c ∧
      r ⟨fTarget p₀ r c - 1, by omega⟩ = 0 ∧ r ⟨fTarget p₀ r c, hc'⟩ = 1)) :
    let c' := fTarget p₀ r c
    let r₁ := (fNext p₀ r c).1
    BondedAt p₀ r₁ c c' i ∧
      ∀ k, k ≠ c' → IsUnbonded p₀ r k → IsBondedRight p₀ r₁ k → k = c := by
  obtain ⟨hcc', hc'n, hc'u, hmin⟩ := fTarget_spec p₀ r h hci
  obtain ⟨hv, hr1_eq, _⟩ := fNext_spec p₀ r h hci hc'n
  set c' := fTarget p₀ r c
  set r₁ := (fNext p₀ r c).1
  have hagree : ∀ m : Fin n, m.val ≠ c' → r₁ m = r m := fNext_agree p₀ r h
  obtain ⟨hr1_ballot, _, _, _⟩ := f_welldefined p₀ r hb h hci hno_bad
  have hc'cand : delta (colPar p₀ c') (r ⟨c', hc'n⟩) i = 1 := by
    have := hc'u.1
    unfold isCand colVal at this
    simpa only [hc'n, ↓reduceDIte] using this
  have hdv := delta_succ_val hc'cand hv
  have hc'_recv : isRecv p₀ r₁ c' i := by
    unfold isRecv colVal
    have hr1_at : r₁ ⟨c', hc'n⟩ = ⟨(r ⟨c', hc'n⟩).val + 1, hv⟩ := by
      rw [hr1_eq]; dsimp only [c']; exact Function.update_self _ _ _
    simp only [hc'n, ↓reduceDIte, hr1_at]
    exact hdv.1
  obtain ⟨d, hbd⟩ := ((ballot_iff_all_recv_bonded p₀ r₁).mp hr1_ballot).2 c' hc'n i hc'_recv
  have hdc' : d < c' := hbd.1
  have hdc_eq : d = c := by
    rcases lt_trichotomy d c with hlt | heq | hgt
    · have hc_cand1 : isCand p₀ r₁ c i := by
        have hcn : c < n := isUnbonded_lt ⟨i, hci⟩
        have := hci.1
        unfold isCand colVal at this ⊢
        simp only [hcn, ↓reduceDIte] at this ⊢
        rwa [hagree ⟨c, hcn⟩ hcc'.ne]
      obtain ⟨e, hce, hec', hbe⟩ := natural_match_nested_cand p₀ r₁ hbd hlt.le hcc'.le hc_cand1
      have he_ne_c' : e ≠ c' := fun he => hlt.ne (bondedAt_unique_left p₀ r₁ hbd (he ▸ hbe)).1
      have := bondedAt_change_left p₀ r₁ r (fun k hk => (hagree k hk).symm) (lt_of_le_of_ne hec' he_ne_c') hbe
      exfalso
      exact hci.2 ⟨e, i, this⟩
    · exact heq
    · have hd_cand0 : isCand p₀ r d i := by
        have := hbd.2.2.1
        unfold isCand colVal at this ⊢
        simp only [lt_trans hdc' hc'n, ↓reduceDIte] at this ⊢
        rwa [hagree ⟨d, lt_trans hdc' hc'n⟩ hdc'.ne] at this
      have hnb_d : ¬ IsUnbondedI p₀ r d i := hmin d hgt hdc'
      have hd_bond0 : IsBondedRight p₀ r d := by
        by_contra hn
        exact hnb_d ⟨hd_cand0, hn⟩
      obtain ⟨e, i', hbe⟩ := hd_bond0
      have hi'_eq : i' = i := isCand_unique_i p₀ r hbe.2.2.1 hd_cand0
      have hbe' : BondedAt p₀ r d e i := hi'_eq ▸ hbe
      have he_lt_c' : e < c' := by
        by_contra hge
        have hc'e : c' ≤ e := not_lt.mp hge
        obtain ⟨d1, _, _, hbd1⟩ := natural_match_nested_cand p₀ r hbe' hdc'.le hc'e hc'u.1
        exact hc'u.2 ⟨d1, i, hbd1⟩
      have hbe1 := bondedAt_change_left p₀ r r₁ hagree he_lt_c' hbe'
      have := (bondedAt_unique_right p₀ r₁ hbd hbe1).1
      omega
  have hbc : BondedAt p₀ r₁ c c' i := hdc_eq ▸ hbd
  refine ⟨hbc, fun k hkc' hku hkb => ?_⟩
  obtain ⟨e, i', hbe⟩ := hkb
  have hint := unbonded_to_bonded_interval p₀ r r₁ hagree hku hbe
  have hkc'_lt : k < c' := lt_of_le_of_ne hint.1 hkc'
  obtain ⟨j, hkj⟩ := hku
  have hkj_cand1 : isCand p₀ r₁ k j := by
    have hkn : k < n := by omega
    have := hkj.1
    unfold isCand colVal at this ⊢
    simp only [hkn, ↓reduceDIte] at this ⊢
    rwa [hagree ⟨k, hkn⟩ hkc']
  have hi'_eq : i' = j := isCand_unique_i p₀ r₁ hbe.2.2.1 hkj_cand1
  have hbe' : BondedAt p₀ r₁ k e j := hi'_eq ▸ hbe
  have hj_eq : j = i := by
    have hsum0 : sumRange p₀ r₁ k (e + 1) j = 0 := hbe'.2.2.2.2.1
    have hpos0 : 0 < sumRange p₀ r k (e + 1) j :=
      (isUnbondedI_iff_gt_sum p₀ r hb (by omega) hkj.1).mp hkj (e + 1) (by omega) (by have := hbe'.2.1; omega)
    have hupd : sumRange p₀ r₁ k (e + 1) j =
        sumRange p₀ r k (e + 1) j +
          (delta (colPar p₀ c') ⟨(r ⟨c', hc'n⟩).val + 1, hv⟩ j - delta (colPar p₀ c') (r ⟨c', hc'n⟩) j) := by
      rw [hr1_eq]
      exact sumRange_update_mem p₀ r hc'n _ j hkc'_lt.le (by omega)
    by_contra hjne
    have hj1 : j = 1 - i := fin2_ne_eq hjne
    rw [hj1] at hsum0 hpos0 hupd
    rw [hdv.2] at hupd
    omega
  have hbe'' : BondedAt p₀ r₁ k e i := hj_eq ▸ hbe'
  by_contra hkne_c
  have hene_c' : e ≠ c' := fun h => hkne_c (bondedAt_unique_left p₀ r₁ hbe'' (h ▸ hbc)).1
  have hc'lt_e : c' < e := lt_of_le_of_ne hint.2 hene_c'.symm
  rcases lt_trichotomy k c with hlt | heq | hgt
  · exfalso
    have he_recv0 : isRecv p₀ r e i := by
      have := hbe''.2.2.2.1
      unfold isRecv colVal at this ⊢
      simp only [hbe''.2.1, ↓reduceDIte] at this ⊢
      rwa [hagree ⟨e, hbe''.2.1⟩ hene_c'] at this
    obtain ⟨f, hbf⟩ := ((ballot_iff_all_recv_bonded p₀ r).mp hb).2 e hbe''.2.1 i he_recv0
    have hflt : c' < f := by
      by_contra hfle
      have hfc' : f ≤ c' := not_lt.mp hfle
      obtain ⟨d1, _, _, hbd1⟩ := natural_match_nested_cand p₀ r hbf hfc' hc'lt_e.le hc'u.1
      exact hc'u.2 ⟨d1, i, hbd1⟩
    have hbf1 := bondedAt_change_right p₀ r r₁ hagree hflt hbf
    have hkf : k = f := (bondedAt_unique_left p₀ r₁ hbe'' hbf1).1
    omega
  · exact hkne_c heq
  · have hnc := natural_match_noncrossing p₀ r₁ hbc hbe'' hc'lt_e
    omega

lemma fNext_snd_cases {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (hb : IsBallot p₀ r)
    {c : ℕ} {i : Fin 2} (h : HasNextUnbonded p₀ r c) (hci : IsUnbondedI p₀ r c i)
    (hno_bad : ¬ (∃ hc' : fTarget p₀ r c < n, 0 < fTarget p₀ r c ∧
      r ⟨fTarget p₀ r c - 1, by omega⟩ = 0 ∧ r ⟨fTarget p₀ r c, hc'⟩ = 1)) :
    (fNext p₀ r c).2 = fTarget p₀ r c ∨
      ((fNext p₀ r c).2 < fTarget p₀ r c ∧ IsBondedRight p₀ r (fNext p₀ r c).2) := by
  have hc'n := (fTarget_spec p₀ r h hci).2.1
  obtain ⟨hv, hr1_eq, hc1_def⟩ := fNext_spec p₀ r h hci hc'n
  obtain ⟨_, hex_unb, _, _⟩ := f_welldefined p₀ r hb h hci hno_bad
  have hr1_upd : Function.update r ⟨fTarget p₀ r c, hc'n⟩ ⟨(r ⟨fTarget p₀ r c, hc'n⟩).val + 1, hv⟩ =
      (fNext p₀ r c).1 := hr1_eq.symm
  rw [hc1_def, hr1_upd]
  by_cases huc' : IsUnbonded p₀ (fNext p₀ r c).1 (fTarget p₀ r c)
  · left; simp [huc']
  · right
    simp only [huc', ↓reduceIte]
    obtain ⟨k, hkc', hkb, hku⟩ := hex_unb huc'
    let T := (Finset.range (fTarget p₀ r c)).filter
      (fun m => IsBondedRight p₀ r m ∧ IsUnbonded p₀ (fNext p₀ r c).1 m)
    have hT : T.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkc', hkb, hku⟩⟩
    have hT' : ({m ∈ Finset.range (fTarget p₀ r c) |
        IsBondedRight p₀ r m ∧ IsUnbonded p₀ (fNext p₀ r c).1 m} : Finset ℕ).Nonempty := hT
    simp only [hT', ↓reduceDIte]
    have hm := Finset.mem_filter.mp (Finset.max'_mem T hT)
    exact ⟨Finset.mem_range.mp hm.1, hm.2.1⟩

lemma f_terminate {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (hb : IsBallot p₀ r)
    {c : ℕ} {i : Fin 2} (h : HasNextUnbonded p₀ r c) (hci : IsUnbondedI p₀ r c i)
    (hno_bad : ¬ (∃ hc' : fTarget p₀ r c < n, 0 < fTarget p₀ r c ∧
      r ⟨fTarget p₀ r c - 1, by omega⟩ = 0 ∧ r ⟨fTarget p₀ r c, hc'⟩ = 1))
    (h1 : HasNextUnbonded p₀ (fNext p₀ r c).1 (fNext p₀ r c).2) :
    fTarget p₀ r c < fTarget p₀ (fNext p₀ r c).1 (fNext p₀ r c).2 := by
  obtain ⟨_, hc'n, hc'u, _⟩ := fTarget_spec p₀ r h hci
  set c' := fTarget p₀ r c
  set r₁ := (fNext p₀ r c).1
  set c₁ := (fNext p₀ r c).2
  have hagree : ∀ m : Fin n, m.val ≠ c' → r₁ m = r m := fNext_agree p₀ r h
  obtain ⟨hr1_ballot, _, hc1_u, _⟩ := f_welldefined p₀ r hb h hci hno_bad
  obtain ⟨hc1_c', hc'1_n, hc'1_u, _⟩ := fTarget_spec p₀ r₁ h1 hc1_u
  set c'₁ := fTarget p₀ r₁ c₁
  rcases fNext_snd_cases p₀ r hb h hci hno_bad with hc1_eq | ⟨hc1_lt_c', hc1_bond0⟩
  · omega
  · obtain ⟨d, i', hbd⟩ := hc1_bond0
    have hint := bonded_to_unbonded_interval p₀ r r₁ hagree hbd ⟨1 - i, hc1_u⟩
    have hc1_cand0 : isCand p₀ r c₁ (1 - i) :=
      isCand_of_eq p₀ r r₁ (lt_trans hc1_lt_c' hc'n)
        (hagree ⟨c₁, lt_trans hc1_lt_c' hc'n⟩ hc1_lt_c'.ne) hc1_u.1
    have hi'_eq : i' = 1 - i := isCand_unique_i p₀ r hbd.2.2.1 hc1_cand0
    have hbd' : BondedAt p₀ r c₁ d (1 - i) := hi'_eq ▸ hbd
    by_contra hle
    have hc'1_le : c'₁ ≤ c' := not_lt.mp hle
    have hc'1_ne : c'₁ ≠ c' := by
      intro heq
      have hu_c' : IsUnbonded p₀ r₁ c' := ⟨1 - i, heq ▸ hc'1_u⟩
      obtain ⟨_, hr1_eq, hc1_eq_def⟩ := fNext_spec p₀ r h hci hc'n
      have hc1_eq_c' : c₁ = c' := by
        dsimp only [c₁]
        rw [hc1_eq_def, ← hr1_eq]
        exact if_pos hu_c'
      exact hc1_lt_c'.ne hc1_eq_c'
    have hc'1_lt : c'₁ < c' := lt_of_le_of_ne hc'1_le hc'1_ne
    have hc'1_not_u0 : ¬ IsUnbonded p₀ r c'₁ := by
      intro hu0
      have hc'1_cand0 : isCand p₀ r c'₁ (1 - i) :=
        isCand_of_eq p₀ r r₁ hc'1_n (hagree ⟨c'₁, hc'1_n⟩ hc'1_ne) hc'1_u.1
      obtain ⟨j0, hj0⟩ := hu0
      have hj0_eq : j0 = 1 - i := isCand_unique_i p₀ r hj0.1 hc'1_cand0
      have hj0' : IsUnbondedI p₀ r c'₁ (1 - i) := hj0_eq ▸ hj0
      have hc'1_lt_d : c'₁ ≤ d := by omega
      obtain ⟨e, _, _, _⟩ := natural_match_nested_cand p₀ r hbd' hc1_c'.le hc'1_lt_d hc'1_cand0
      exact hj0'.2 ⟨e, 1 - i, ‹_›⟩
    have hc'1_bond0 : IsBondedRight p₀ r c'₁ := by
      by_contra hnb
      have hc'1_cand0 : isCand p₀ r c'₁ (1 - i) :=
        isCand_of_eq p₀ r r₁ hc'1_n (hagree ⟨c'₁, hc'1_n⟩ hc'1_ne) hc'1_u.1
      exact hc'1_not_u0 ⟨1 - i, hc'1_cand0, hnb⟩
    have := f_removedbond p₀ r hb h hci hno_bad hc'1_bond0 ⟨1 - i, hc'1_u⟩
    omega

lemma f_useful {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (hb : IsBallot p₀ r)
    {c : ℕ} {i : Fin 2} (h : HasNextUnbonded p₀ r c) (hci : IsUnbondedI p₀ r c i)
    (hno_bad : ¬ (∃ hc' : fTarget p₀ r c < n, 0 < fTarget p₀ r c ∧
      r ⟨fTarget p₀ r c - 1, by omega⟩ = 0 ∧ r ⟨fTarget p₀ r c, hc'⟩ = 1))
    {k d : ℕ} {i' : Fin 2}
    (hkc1 : k < (fNext p₀ r c).2) (hdc' : fTarget p₀ r c < d)
    (hbk : BondedAt p₀ (fNext p₀ r c).1 k d i') : k < c := by
  obtain ⟨hcc', hc'n, _, _⟩ := fTarget_spec p₀ r h hci
  set c' := fTarget p₀ r c
  set r₁ := (fNext p₀ r c).1
  set c₁ := (fNext p₀ r c).2
  have hagree : ∀ m : Fin n, m.val ≠ c' → r₁ m = r m := fNext_agree p₀ r h
  obtain ⟨_, _, hc1_u, hc1_n⟩ := f_welldefined p₀ r hb h hci hno_bad
  have hbc : BondedAt p₀ r₁ c c' i := (f_addedbond p₀ r hb h hci hno_bad).1
  have hi'_eq : i' = i := by
    by_contra hne
    have hi1 : i' = 1 - i := fin2_ne_eq hne
    have hbk' : BondedAt p₀ r₁ k d (1 - i) := hi1 ▸ hbk
    obtain ⟨e, _, _, _⟩ := natural_match_nested_cand p₀ r₁ hbk' hkc1.le (le_trans (by
      rcases fNext_snd_cases p₀ r hb h hci hno_bad with heq | ⟨hlt, _⟩ <;> omega) hdc'.le) hc1_u.1
    exact hc1_u.2 ⟨e, 1 - i, ‹_›⟩
  have hbk' : BondedAt p₀ r₁ k d i := hi'_eq ▸ hbk
  have hnc := natural_match_noncrossing p₀ r₁ hbc hbk' hdc'
  rcases hnc with hlt | hgt
  · exact hlt
  · exfalso
    rcases fNext_snd_cases p₀ r hb h hci hno_bad with heq | ⟨hlt, _⟩ <;> omega

lemma f_preservation {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (hb : IsBallot p₀ r)
    {c : ℕ} {i : Fin 2} (h : HasNextUnbonded p₀ r c) (hci : IsUnbondedI p₀ r c i)
    (hno_bad : ¬ (∃ hc' : fTarget p₀ r c < n, 0 < fTarget p₀ r c ∧
      r ⟨fTarget p₀ r c - 1, by omega⟩ = 0 ∧ r ⟨fTarget p₀ r c, hc'⟩ = 1))
    {k d : ℕ} {i' : Fin 2}
    (hkc : k < c) (hdc' : fTarget p₀ r c < d)
    (hbk : BondedAt p₀ (fNext p₀ r c).1 k d i') :
    ∃ d₀, fTarget p₀ r c ≤ d₀ ∧ BondedAt p₀ r k d₀ i' := by
  obtain ⟨hcc', hc'n, _, _⟩ := fTarget_spec p₀ r h hci
  set c' := fTarget p₀ r c
  set r₁ := (fNext p₀ r c).1
  have hagree : ∀ m : Fin n, m.val ≠ c' → r₁ m = r m := fNext_agree p₀ r h
  have hkc' : k < c' := lt_trans hkc hcc'
  have hk_cand0 : isCand p₀ r k i' := by
    have := hbk.2.2.1
    unfold isCand colVal at this ⊢
    simp only [lt_trans hkc' hc'n, ↓reduceDIte] at this ⊢
    rwa [hagree ⟨k, lt_trans hkc' hc'n⟩ hkc'.ne] at this
  have hkbond0 : IsBondedRight p₀ r k := by
    by_contra hnu
    have hk_u0 : IsUnbonded p₀ r k := ⟨i', hk_cand0, hnu⟩
    have := (f_addedbond p₀ r hb h hci hno_bad).2 k hkc'.ne hk_u0 ⟨d, i', hbk⟩
    omega
  obtain ⟨d₀, j₀, hbd0⟩ := hkbond0
  have hj0_eq : j₀ = i' := isCand_unique_i p₀ r hbd0.2.2.1 hk_cand0
  have hbd0' : BondedAt p₀ r k d₀ i' := hj0_eq ▸ hbd0
  refine ⟨d₀, ?_, hbd0'⟩
  by_contra hlt
  have hd0_lt : d₀ < c' := not_le.mp hlt
  have hbd1 := bondedAt_change_left p₀ r r₁ hagree hd0_lt hbd0'
  have := (bondedAt_unique_right p₀ r₁ hbk hbd1).1
  omega

lemma f_double {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (hb : IsBallot p₀ r)
    {c : ℕ} {i : Fin 2} (h : HasNextUnbonded p₀ r c) (hci : IsUnbondedI p₀ r c i)
    (hno_bad : ¬ (∃ hc' : fTarget p₀ r c < n, 0 < fTarget p₀ r c ∧
      r ⟨fTarget p₀ r c - 1, by omega⟩ = 0 ∧ r ⟨fTarget p₀ r c, hc'⟩ = 1))
    (h1 : HasNextUnbonded p₀ (fNext p₀ r c).1 (fNext p₀ r c).2) :
    ¬ (∃ hc'₁ : fTarget p₀ (fNext p₀ r c).1 (fNext p₀ r c).2 < n,
      0 < fTarget p₀ (fNext p₀ r c).1 (fNext p₀ r c).2 ∧
      (fNext p₀ r c).1 ⟨fTarget p₀ (fNext p₀ r c).1 (fNext p₀ r c).2 - 1, by omega⟩ = 0 ∧
      (fNext p₀ r c).1 ⟨fTarget p₀ (fNext p₀ r c).1 (fNext p₀ r c).2, hc'₁⟩ = 1) := by
  rintro ⟨hc'1_n, hc'1_pos, h0, h1v⟩
  obtain ⟨_, hc'n, hc'u, _⟩ := fTarget_spec p₀ r h hci
  set c' := fTarget p₀ r c
  set r₁ := (fNext p₀ r c).1
  set c₁ := (fNext p₀ r c).2
  have hagree : ∀ m : Fin n, m.val ≠ c' → r₁ m = r m := fNext_agree p₀ r h
  obtain ⟨hr1_ballot, _, hc1_u, hc1_n⟩ := f_welldefined p₀ r hb h hci hno_bad
  obtain ⟨hc1_lt_c'1, hc'1_n', hc'1_u, _⟩ := fTarget_spec p₀ r₁ h1 hc1_u
  set c'₁ := fTarget p₀ r₁ c₁
  have hc'1_pos' : 0 < c'₁ := hc'1_pos
  have hc'lt_c'1 : c' < c'₁ := f_terminate p₀ r hb h hci hno_bad h1
  have hc'1_m1_gt : c' ≤ c'₁ - 1 := by omega
  have hc'1_m1_lt : c'₁ - 1 + 1 < n := by rw [show c'₁ - 1 + 1 = c'₁ by omega]; exact hc'1_n
  have h0' : r₁ ⟨c'₁ - 1, by omega⟩ = 0 := h0
  have h1v' : r₁ ⟨c'₁ - 1 + 1, hc'1_m1_lt⟩ = 1 := by
    convert h1v using 2
    exact Fin.ext (by dsimp only [c'₁, r₁, c₁] at hc'1_pos' ⊢; omega)
  obtain ⟨j', hj'_m1, hj'_c1⟩ := no123_adj_cand_of_zero_one p₀ r₁ hc'1_m1_lt h0' h1v'
  have hj'_c1' : isCand p₀ r₁ c'₁ j' := by
    convert hj'_c1 using 2
    omega
  have hj'_eq : j' = 1 - i := isCand_unique_i p₀ r₁ hj'_c1' hc'1_u.1
  have hm1_cand : isCand p₀ r₁ (c'₁ - 1) (1 - i) := hj'_eq ▸ hj'_m1
  by_cases hc1_adj : c₁ < c'₁ - 1
  · have hm1_not_u : ¬ IsUnbondedI p₀ r₁ (c'₁ - 1) (1 - i) :=
      (fTarget_spec p₀ r₁ h1 hc1_u).2.2.2 (c'₁ - 1) hc1_adj (by omega)
    have hm1_bond : IsBondedRight p₀ r₁ (c'₁ - 1) := by
      by_contra hnb
      exact hm1_not_u ⟨hm1_cand, hnb⟩
    obtain ⟨d, i', hbd⟩ := hm1_bond
    have hi'_eq : i' = 1 - i := isCand_unique_i p₀ r₁ hbd.2.2.1 hm1_cand
    have hbd' : BondedAt p₀ r₁ (c'₁ - 1) d (1 - i) := hi'_eq ▸ hbd
    have hdc'1 : c'₁ ≤ d := by have := hbd'.1; omega
    obtain ⟨e, _, _, _⟩ := natural_match_nested_cand p₀ r₁ hbd' (by omega : c'₁ - 1 ≤ c'₁) hdc'1 hc'1_u.1
    exact hc'1_u.2 ⟨e, 1 - i, ‹_›⟩
  · have hc'1_eq_c1_succ : c'₁ = c₁ + 1 := by omega
    have hm1_eq_c1 : c'₁ - 1 = c₁ := by omega
    have hr1_c1_0 : r₁ ⟨c₁, hc1_n⟩ = 0 := by
      convert h0' using 2
      exact Fin.ext (by dsimp; omega)
    rcases fNext_snd_cases p₀ r hb h hci hno_bad with hc1_eq | ⟨hc1_lt_c', _⟩
    · obtain ⟨hv, hr1_eq, _⟩ := fNext_spec p₀ r h hci hc'n
      have hr1_at : r₁ ⟨c', hc'n⟩ = ⟨(r ⟨c', hc'n⟩).val + 1, hv⟩ := by
        change (fNext p₀ r c).1 ⟨fTarget p₀ r c, hc'n⟩ = _
        rw [hr1_eq]
        exact Function.update_self _ _ _
      have hr1_c'_0 : r₁ ⟨c', hc'n⟩ = 0 := by
        convert hr1_c1_0 using 2
        exact Fin.ext (by dsimp [c₁, c']; exact hc1_eq.symm)
      rw [hr1_at] at hr1_c'_0
      have hval := congrArg Fin.val hr1_c'_0
      simp at hval
    · change (fNext p₀ r c).2 < fTarget p₀ r c at hc1_lt_c'
      have hc'lt : c' < c₁ + 1 := by rw [← hc'1_eq_c1_succ]; exact hc'lt_c'1
      dsimp only [c', c₁] at hc1_lt_c' hc'lt
      omega

def HasPrevBond {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (c : ℕ) : Prop :=
  ∃ a d i, a < c ∧ c ≤ d ∧ BondedAt p₀ r a d i

def gTarget {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (c : ℕ) : ℕ :=
  if h : HasPrevBond p₀ r c then
    let S := (Finset.Ico c n).filter (fun d => ∃ a i, a < c ∧ BondedAt p₀ r a d i)
    have hS : S.Nonempty := by
      obtain ⟨a, d, i, hac, hcd, hbd⟩ := h
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hcd, hbd.2.1⟩, a, i, hac, hbd⟩⟩
    S.max' hS
  else c

def gNext {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (c : ℕ) : (Fin n → Fin 3) × ℕ :=
  if h : HasPrevBond p₀ r c then
    let S := (Finset.Ico c n).filter (fun d => ∃ a i, a < c ∧ BondedAt p₀ r a d i)
    have hS : S.Nonempty := by
      obtain ⟨a, d, i, hac, hcd, hbd⟩ := h
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hcd, hbd.2.1⟩, a, i, hac, hbd⟩⟩
    let c' := S.max' hS
    have hc'_mem := Finset.max'_mem S hS
    have hc'_bounds := Finset.mem_Ico.mp (Finset.mem_filter.mp hc'_mem).1
    have hc'_b : ∃ a i, a < c ∧ BondedAt p₀ r a c' i := (Finset.mem_filter.mp hc'_mem).2
    have hc'_lt : c' < n := hc'_bounds.2
    have hv_pos : 0 < (r ⟨c', hc'_lt⟩).val := by
      obtain ⟨a, j, _, hbd⟩ := hc'_b
      have hrv := hbd.2.2.2.1
      unfold isRecv colVal at hrv
      simp only [hc'_lt, ↓reduceDIte] at hrv
      exact delta_pred_recv hrv
    let r₁ := Function.update r ⟨c', hc'_lt⟩ ⟨(r ⟨c', hc'_lt⟩).val - 1, by omega⟩
    let T := (Finset.range c').filter (fun k => IsBondedRight p₀ r k ∧ IsUnbonded p₀ r₁ k)
    let c₁ := if hT : T.Nonempty then T.max' hT else c'
    (r₁, c₁)
  else (r, c)

lemma gTarget_spec {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (hb : IsBallot p₀ r)
    {c : ℕ} {i : Fin 2} (h : HasPrevBond p₀ r c) (hci : IsUnbondedI p₀ r c i) :
    c ≤ gTarget p₀ r c ∧ gTarget p₀ r c < n ∧
      (∃ a, a < c ∧ BondedAt p₀ r a (gTarget p₀ r c) (1 - i)) ∧
      (∀ a d j, a < c → c ≤ d → BondedAt p₀ r a d j → d ≤ gTarget p₀ r c) := by
  unfold gTarget
  simp only [h, ↓reduceDIte]
  set S := (Finset.Ico c n).filter (fun d => ∃ a j, a < c ∧ BondedAt p₀ r a d j)
  have hS : S.Nonempty := by
    obtain ⟨a, d, j, hac, hcd, hbd⟩ := h
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hcd, hbd.2.1⟩, a, j, hac, hbd⟩⟩
  have hmem := Finset.max'_mem S hS
  have hbounds := Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1
  obtain ⟨a, j, hac, hbd⟩ := (Finset.mem_filter.mp hmem).2
  have hj_ne : j ≠ i := by
    intro heq
    have hbd' : BondedAt p₀ r a (S.max' hS) i := heq ▸ hbd
    rcases eq_or_lt_of_le hbounds.1 with heqc | hltc
    · exact not_cand_and_recv p₀ r c i ⟨hci.1, heqc ▸ hbd'.2.2.2.1⟩
    · have hneg := bondedAt_neg_suffix p₀ r hbd' hac (le_of_lt hltc)
      have hpos := (isUnbondedI_iff_gt_sum p₀ r hb (isUnbonded_lt ⟨i, hci⟩) hci.1).mp hci
        (S.max' hS + 1) (by omega) (by omega)
      omega
  have hj_eq : j = 1 - i := fin2_ne_eq hj_ne
  refine ⟨hbounds.1, hbounds.2, ⟨a, hac, hj_eq ▸ hbd⟩, fun a' d' j' ha' hd' hbd' => ?_⟩
  exact Finset.le_max' S d' (Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hd', hbd'.2.1⟩, a', j', ha', hbd'⟩)

lemma gNext_spec {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3)
    (h : HasPrevBond p₀ r c) (hc' : gTarget p₀ r c < n) :
    ∃ hv : 0 < (r ⟨gTarget p₀ r c, hc'⟩).val,
      let c' := gTarget p₀ r c
      let r₁ := Function.update r ⟨c', hc'⟩ ⟨(r ⟨c', hc'⟩).val - 1, by omega⟩
      let T := (Finset.range c').filter (fun k => IsBondedRight p₀ r k ∧ IsUnbonded p₀ r₁ k)
      (gNext p₀ r c).1 = r₁ ∧
      (gNext p₀ r c).2 = (if hT : T.Nonempty then T.max' hT else c') := by
  have hv : 0 < (r ⟨gTarget p₀ r c, hc'⟩).val := by
    unfold gTarget at hc' ⊢
    simp only [h, ↓reduceDIte] at hc' ⊢
    set S := (Finset.Ico c n).filter (fun d => ∃ a j, a < c ∧ BondedAt p₀ r a d j)
    have hS : S.Nonempty := by
      obtain ⟨a, d, j, hac, hcd, hbd⟩ := h
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hcd, hbd.2.1⟩, a, j, hac, hbd⟩⟩
    obtain ⟨a, j, _, hbd⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hrv := hbd.2.2.2.1
    unfold isRecv colVal at hrv
    have hlt_max : S.max' hS < n := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem S hS)).1).2
    simp only [hlt_max, ↓reduceDIte] at hrv
    have : (⟨S.max' hS, hlt_max⟩ : Fin n) = ⟨S.max' hS, hc'⟩ := rfl
    rw [this] at hrv
    exact delta_pred_recv hrv
  refine ⟨hv, ?_, ?_⟩
  · unfold gNext gTarget; simp only [h, ↓reduceDIte]
  · unfold gNext gTarget; simp only [h, ↓reduceDIte]

lemma gNext_snd_eq_max {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) {c : ℕ}
    (h : HasPrevBond p₀ r c) (hc' : gTarget p₀ r c < n)
    (hT : ((Finset.range (gTarget p₀ r c)).filter
      (fun k => IsBondedRight p₀ r k ∧ IsUnbonded p₀ (gNext p₀ r c).1 k)).Nonempty) :
    (gNext p₀ r c).2 = ((Finset.range (gTarget p₀ r c)).filter
      (fun k => IsBondedRight p₀ r k ∧ IsUnbonded p₀ (gNext p₀ r c).1 k)).max' hT := by
  obtain ⟨hv, hr1_eq, hc1_def⟩ := gNext_spec p₀ r h hc'
  have hr1_upd : Function.update r ⟨gTarget p₀ r c, hc'⟩ ⟨(r ⟨gTarget p₀ r c, hc'⟩).val - 1, by omega⟩ =
      (gNext p₀ r c).1 := hr1_eq.symm
  rw [hc1_def]
  simp only [hr1_upd, hT, ↓reduceDIte]

lemma gNext_at_target {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) {c : ℕ}
    (h : HasPrevBond p₀ r c) (hc' : gTarget p₀ r c < n) :
    (gNext p₀ r c).1 ⟨gTarget p₀ r c, hc'⟩ =
      ⟨(r ⟨gTarget p₀ r c, hc'⟩).val - 1, by omega⟩ := by
  obtain ⟨_, hr1_eq, _⟩ := gNext_spec p₀ r h hc'
  rw [hr1_eq]
  exact Function.update_self _ _ _

lemma gNext_agree {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) {c : ℕ}
    (h : HasPrevBond p₀ r c) :
    ∀ k : Fin n, k.val ≠ gTarget p₀ r c → (gNext p₀ r c).1 k = r k := by
  have hc' : gTarget p₀ r c < n := by
    unfold gTarget; simp only [h, ↓reduceDIte]
    set S := (Finset.Ico c n).filter (fun d => ∃ a j, a < c ∧ BondedAt p₀ r a d j)
    have hS : S.Nonempty := by
      obtain ⟨a, d, j, hac, hcd, hbd⟩ := h
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hcd, hbd.2.1⟩, a, j, hac, hbd⟩⟩
    exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem S hS)).1).2
  obtain ⟨_, h1, _⟩ := gNext_spec p₀ r h hc'
  intro k hk
  rw [h1, Function.update_of_ne]
  intro heq
  exact hk (congrArg Fin.val heq)

lemma gNext_sumVals {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) {c : ℕ}
    (h : HasPrevBond p₀ r c) (hc' : gTarget p₀ r c < n) :
    (∑ k : Fin n, ((gNext p₀ r c).1 k).val) + 1 = (∑ k : Fin n, (r k).val) := by
  obtain ⟨hv, h1, _⟩ := gNext_spec p₀ r h hc'
  rw [h1]
  let idx : Fin n := ⟨gTarget p₀ r c, hc'⟩
  have hsum1 : (∑ k : Fin n, (Function.update r idx ⟨(r idx).val - 1, by omega⟩ k).val) =
      (Function.update r idx ⟨(r idx).val - 1, by omega⟩ idx).val +
        ∑ k ∈ Finset.univ.erase idx, (Function.update r idx ⟨(r idx).val - 1, by omega⟩ k).val :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)).symm
  have hsum2 : (∑ k : Fin n, (r k).val) =
      (r idx).val + ∑ k ∈ Finset.univ.erase idx, (r k).val :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)).symm
  rw [hsum1, hsum2, Function.update_self]
  have hcongr : ∑ k ∈ Finset.univ.erase idx, (Function.update r idx ⟨(r idx).val - 1, by omega⟩ k).val =
      ∑ k ∈ Finset.univ.erase idx, (r k).val := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hcongr]
  have hval_pos : 0 < (r idx).val := hv
  dsimp
  omega

lemma g_welldefined {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (hb : IsBallot p₀ r)
    {c : ℕ} {i : Fin 2} (h : HasPrevBond p₀ r c) (hci : IsUnbondedI p₀ r c i) :
    let (r₁, c₁) := gNext p₀ r c
    let c' := gTarget p₀ r c
    IsBallot p₀ r₁ ∧
    IsUnbondedI p₀ r₁ c' (1 - i) ∧
    (∀ k, k ≠ c' → IsBondedRight p₀ r k → IsUnbonded p₀ r₁ k → k = c₁) ∧
    IsUnbondedI p₀ r₁ c₁ (1 - i) ∧ c₁ < c' := by
  obtain ⟨hc_c', hc'n, ⟨a, hac, hba⟩, hc'_max⟩ := gTarget_spec p₀ r hb h hci
  obtain ⟨hv, hr1_eq, hc1_eq⟩ := gNext_spec p₀ r h hc'n
  set c' := gTarget p₀ r c
  set r₁ := (gNext p₀ r c).1
  set c₁ := (gNext p₀ r c).2
  have hc'recv : delta (colPar p₀ c') (r ⟨c', hc'n⟩) (1 - i) = -1 := by
    have := hba.2.2.2.1
    unfold isRecv colVal at this
    simpa only [hc'n, ↓reduceDIte] using this
  have hdv := delta_pred_val hc'recv
  have h1i : 1 - (1 - i) = i := by fin_cases i <;> rfl
  have hdv_i : delta (colPar p₀ c') ⟨(r ⟨c', hc'n⟩).val - 1, by omega⟩ i =
      delta (colPar p₀ c') (r ⟨c', hc'n⟩) i - 1 := by
    simpa only [h1i] using hdv.2
  have hagree : ∀ m : Fin n, m.val ≠ c' → r₁ m = r m := gNext_agree p₀ r h
  have hr1_at : r₁ ⟨c', hc'n⟩ = ⟨(r ⟨c', hc'n⟩).val - 1, by omega⟩ := by
    rw [hr1_eq]; dsimp only [c']; exact Function.update_self _ _ _
  have hr1_no123 : No123 r₁ := by
    intro k
    by_cases hk : k.val + 1 < n
    · simp only [hk, ↓reduceDIte]
      rintro ⟨h0, h2⟩
      by_cases hkc' : k.val = c'
      · have h0' : r₁ ⟨c', hc'n⟩ = 0 := by
          convert h0 using 2
          exact Fin.ext hkc'.symm
        rw [hr1_at] at h0'
        have hval0 : (r ⟨c', hc'n⟩).val = 1 := by
          have hval_pos : 0 < (r ⟨c', hc'n⟩).val := hv
          have := congrArg Fin.val h0'
          dsimp at this
          omega
        have hc'_1 : r ⟨c', hc'n⟩ = 1 := Fin.ext hval0
        have hc'1_lt : c' + 1 < n := by omega
        have hc'1_2 : r ⟨c' + 1, hc'1_lt⟩ = 2 := by
          have hne : (⟨k.val + 1, hk⟩ : Fin n).val ≠ c' := by dsimp; omega
          have h2_eq : (⟨k.val + 1, hk⟩ : Fin n) = ⟨c' + 1, hc'1_lt⟩ := Fin.ext (by dsimp; omega)
          rw [hagree ⟨k.val + 1, hk⟩ hne, h2_eq] at h2
          exact h2
        have hrecv_c'1 := gstep_adj_recv_of_one_two p₀ r hc'1_lt hba.2.2.2.1 hc'_1 hc'1_2
        obtain ⟨e, hbe⟩ := ((ballot_iff_all_recv_bonded p₀ r).mp hb).2 (c' + 1) hc'1_lt (1 - i) hrecv_c'1
        have he_ne_c' : e ≠ c' := fun he => not_cand_and_recv p₀ r c' (1 - i) ⟨he ▸ hbe.2.2.1, hba.2.2.2.1⟩
        have he_lt_c' : e < c' := lt_of_le_of_ne (by have := hbe.1; omega) he_ne_c'
        have hnc := natural_match_noncrossing p₀ r hba hbe (by omega : c' < c' + 1)
        rcases hnc with he_lt_a | hgt
        · have he_lt_c : e < c := lt_trans he_lt_a hac
          have hc_le_c'1 : c ≤ c' + 1 := by omega
          have := hc'_max e (c' + 1) (1 - i) he_lt_c hc_le_c'1 hbe
          omega
        · omega
      · by_cases hk1c' : k.val + 1 = c'
        · have h2' : r₁ ⟨c', hc'n⟩ = 2 := by
            convert h2 using 2
            exact Fin.ext hk1c'.symm
          rw [hr1_at] at h2'
          have := congrArg Fin.val h2'
          dsimp at this
          have := (r ⟨c', hc'n⟩).isLt
          omega
        · have hno := hb.1 k
          simp only [hk, ↓reduceDIte] at hno
          rw [hagree k hkc'] at h0
          rw [hagree ⟨k.val + 1, hk⟩ hk1c'] at h2
          exact hno ⟨h0, h2⟩
    · simp only [hk, ↓reduceDIte]
  have hsum_eq : ∀ q : Fin (n + 1), ∀ j : Fin 2,
      sumRange p₀ r₁ 0 q.val j =
        if q.val ≤ c' then sumRange p₀ r 0 q.val j
        else sumRange p₀ r 0 q.val j +
          (delta (colPar p₀ c') ⟨(r ⟨c', hc'n⟩).val - 1, by omega⟩ j - delta (colPar p₀ c') (r ⟨c', hc'n⟩) j) := by
    intro q j
    rw [hr1_eq]
    split_ifs with hqc
    · exact sumRange_update_eq_of_ne p₀ r hc'n _ j (by omega)
    · exact sumRange_update_mem p₀ r hc'n _ j (Nat.zero_le c') (by omega)
  have hr1_ballot : IsBallot p₀ r₁ := by
    refine ⟨hr1_no123, fun q j => ?_⟩
    rw [hsum_eq q j]
    split_ifs with hqc
    · exact hb.2 q j
    · by_cases hj : j = i
      · have hdiff : delta (colPar p₀ c') ⟨(r ⟨c', hc'n⟩).val - 1, by omega⟩ j -
            delta (colPar p₀ c') (r ⟨c', hc'n⟩) j = -1 := by
          rw [hj, hdv_i]
          ring
        rw [hdiff]
        have hc_lt : c < n := isUnbonded_lt ⟨i, hci⟩
        have hpos : 0 < sumRange p₀ r c q.val i :=
          (isUnbondedI_iff_gt_sum p₀ r hb hc_lt hci.1).mp hci q.val (by omega) (Nat.lt_succ_iff.mp q.isLt)
        have h0c : 0 ≤ sumRange p₀ r 0 c i := hb.2 ⟨c, by omega⟩ i
        have hadd := sumRange_add p₀ r (Nat.zero_le c) (by omega : c ≤ q.val) i
        rw [hj]
        omega
      · have hj' : j = 1 - i := fin2_ne_eq hj
        have hdiff : delta (colPar p₀ c') ⟨(r ⟨c', hc'n⟩).val - 1, by omega⟩ j -
            delta (colPar p₀ c') (r ⟨c', hc'n⟩) j = 2 := by
          rw [hj', hdv.1, hc'recv]
          norm_num
        rw [hdiff]
        have := hb.2 q j
        omega
  have hc'_cand1 : isCand p₀ r₁ c' (1 - i) := by
    unfold isCand colVal
    simp only [hc'n, ↓reduceDIte, hr1_at]
    exact hdv.1
  have hc'_unb1 : IsUnbondedI p₀ r₁ c' (1 - i) := by
    refine ⟨hc'_cand1, ?_⟩
    rintro ⟨d, i', hbd⟩
    have hi'_eq : i' = 1 - i := isCand_unique_i p₀ r₁ hbd.2.2.1 hc'_cand1
    have hbd' : BondedAt p₀ r₁ c' d (1 - i) := hi'_eq ▸ hbd
    have hcd : c' < d := hbd'.1
    have hd_recv0 : isRecv p₀ r d (1 - i) := by
      have := hbd'.2.2.2.1
      unfold isRecv colVal at this ⊢
      simp only [hbd'.2.1, ↓reduceDIte] at this ⊢
      rwa [hagree ⟨d, hbd'.2.1⟩ hcd.ne.symm] at this
    obtain ⟨e, hbe⟩ := ((ballot_iff_all_recv_bonded p₀ r).mp hb).2 d hbd'.2.1 (1 - i) hd_recv0
    have he_ne_c' : e ≠ c' := fun he => not_cand_and_recv p₀ r c' (1 - i) ⟨he ▸ hbe.2.2.1, hba.2.2.2.1⟩
    have he_lt_c' : e < c' := by
      by_contra hge
      have hc'_lt_e : c' < e := lt_of_le_of_ne (not_lt.mp hge) he_ne_c'.symm
      have hbe1 := bondedAt_change_right p₀ r r₁ hagree hc'_lt_e hbe
      have := (bondedAt_unique_left p₀ r₁ hbd' hbe1).1
      omega
    have hnc := natural_match_noncrossing p₀ r hba hbe hcd
    rcases hnc with he_lt_a | hgt
    · have := hc'_max e d (1 - i) (lt_trans he_lt_a hac) (le_trans hc_c' hcd.le) hbe
      omega
    · omega
  have huniq : ∀ k, k ≠ c' → IsBondedRight p₀ r k → IsUnbonded p₀ r₁ k → k = c₁ := by
    intro k hkne hkb hku
    obtain ⟨d, i', hbd⟩ := hkb
    have hint := bonded_to_unbonded_interval p₀ r r₁ hagree hbd hku
    have hkc' : k < c' := lt_of_le_of_ne hint.1 hkne
    obtain ⟨j, hkj⟩ := hku
    have hk_cand0 : isCand p₀ r k j := by
      have hkn : k < n := lt_trans hkc' hc'n
      have := hkj.1
      unfold isCand colVal at this ⊢
      simp only [hkn, ↓reduceDIte] at this ⊢
      rwa [hagree ⟨k, hkn⟩ hkc'.ne] at this
    have hi'_eq : i' = j := isCand_unique_i p₀ r hbd.2.2.1 hk_cand0
    have hbd' : BondedAt p₀ r k d j := hi'_eq ▸ hbd
    have hgt1 : 0 < sumRange p₀ r₁ k (d + 1) j :=
      (isUnbondedI_iff_gt_sum p₀ r₁ hr1_ballot (lt_trans hkc' hc'n) hkj.1).mp hkj (d + 1) (by omega) (by have := hbd'.2.1; omega)
    have hupd : sumRange p₀ r₁ k (d + 1) j =
        sumRange p₀ r k (d + 1) j +
          (delta (colPar p₀ c') ⟨(r ⟨c', hc'n⟩).val - 1, by omega⟩ j - delta (colPar p₀ c') (r ⟨c', hc'n⟩) j) := by
      rw [hr1_eq]
      exact sumRange_update_mem p₀ r hc'n _ j hkc'.le (by omega)
    have hj_eq : j = 1 - i := by
      by_contra hjne
      have hj_i : j = i := fin2_ne_one_sub hjne
      have hsum0 := hbd'.2.2.2.2.1
      rw [hj_i] at hsum0 hupd hgt1
      rw [hsum0, hdv_i] at hupd
      omega
    have hbdj : BondedAt p₀ r k d (1 - i) := hj_eq ▸ hbd'
    have hkj' : IsUnbondedI p₀ r₁ k (1 - i) := hj_eq ▸ hkj
    let T := (Finset.range c').filter (fun m => IsBondedRight p₀ r m ∧ IsUnbonded p₀ r₁ m)
    have hkT : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkc', ⟨d, i', hbd⟩, ⟨j, hkj⟩⟩
    have hT : T.Nonempty := ⟨k, hkT⟩
    have hc1_def : c₁ = T.max' hT := by
      have hres := gNext_snd_eq_max p₀ r h hc'n hT
      exact hres
    have hc1_le : k ≤ c₁ := by rw [hc1_def]; exact Finset.le_max' T k hkT
    have hc1_mem := Finset.mem_filter.mp (Finset.max'_mem T hT)
    have hc1_lt : c₁ < c' := by rw [hc1_def]; exact Finset.mem_range.mp hc1_mem.1
    by_contra hkne_c1
    have hkc1 : k < c₁ := lt_of_le_of_ne hc1_le hkne_c1
    rw [← hc1_def] at hc1_mem
    obtain ⟨d1, i1, hbd1⟩ := hc1_mem.2.1
    have hc1_u : IsUnbonded p₀ r₁ c₁ := hc1_mem.2.2
    obtain ⟨j1, hj1⟩ := hc1_u
    have hc1_cand0 : isCand p₀ r c₁ j1 :=
      isCand_of_eq p₀ r r₁ (lt_trans hc1_lt hc'n) (hagree ⟨c₁, lt_trans hc1_lt hc'n⟩ hc1_lt.ne) hj1.1
    have hi1_eq : i1 = j1 := isCand_unique_i p₀ r hbd1.2.2.1 hc1_cand0
    have hbd1' : BondedAt p₀ r c₁ d1 j1 := hi1_eq ▸ hbd1
    have hc1_hint := bonded_to_unbonded_interval p₀ r r₁ hagree hbd1' ⟨j1, hj1⟩
    have hpos_d1 : 0 < sumRange p₀ r₁ c₁ (d1 + 1) j1 :=
      (isUnbondedI_iff_gt_sum p₀ r₁ hr1_ballot (lt_trans hc1_lt hc'n) hj1.1).mp hj1
        (d1 + 1) (by omega) (by have := hbd1'.2.1; omega)
    have hupd1 : sumRange p₀ r₁ c₁ (d1 + 1) j1 =
        sumRange p₀ r c₁ (d1 + 1) j1 +
          (delta (colPar p₀ c') ⟨(r ⟨c', hc'n⟩).val - 1, by omega⟩ j1 - delta (colPar p₀ c') (r ⟨c', hc'n⟩) j1) := by
      rw [hr1_eq]
      exact sumRange_update_mem p₀ r hc'n _ j1 hc1_lt.le (by omega)
    have hj1_eq : j1 = 1 - i := by
      by_contra hjne
      have hj_i : j1 = i := fin2_ne_one_sub hjne
      have hsum0 := hbd1'.2.2.2.2.1
      rw [hj_i] at hsum0 hupd1 hpos_d1
      rw [hsum0, hdv_i] at hupd1
      omega
    have hj1' : IsUnbondedI p₀ r₁ c₁ (1 - i) := hj1_eq ▸ hj1
    have hsum_k : sumRange p₀ r₁ k (d + 1) (1 - i) = 2 := by
      have hupd' : sumRange p₀ r₁ k (d + 1) (1 - i) =
          sumRange p₀ r k (d + 1) (1 - i) +
            (delta (colPar p₀ c') ⟨(r ⟨c', hc'n⟩).val - 1, by omega⟩ (1 - i) - delta (colPar p₀ c') (r ⟨c', hc'n⟩) (1 - i)) :=
        hj_eq ▸ hupd
      rw [hbdj.2.2.2.2.1, hdv.1, hc'recv] at hupd'
      omega
    have hadd1 := sumRange_add p₀ r₁ hkc1.le (by omega : c₁ ≤ c') (1 - i)
    have hadd2 := sumRange_add p₀ r₁ hkc'.le (by omega : c' ≤ d + 1) (1 - i)
    have hpos1 : 0 < sumRange p₀ r₁ k c₁ (1 - i) :=
      (isUnbondedI_iff_gt_sum p₀ r₁ hr1_ballot (lt_trans hkc' hc'n) hkj'.1).mp hkj' c₁ hkc1 (hc1_lt.le.trans hc'n.le)
    have hpos2 : 0 < sumRange p₀ r₁ c₁ c' (1 - i) :=
      (isUnbondedI_iff_gt_sum p₀ r₁ hr1_ballot (lt_trans hc1_lt hc'n) hj1'.1).mp hj1' c' hc1_lt hc'n.le
    have hpos3 : 0 < sumRange p₀ r₁ c' (d + 1) (1 - i) :=
      (isUnbondedI_iff_gt_sum p₀ r₁ hr1_ballot hc'n hc'_cand1).mp hc'_unb1 (d + 1) (by omega) (by have := hbdj.2.1; omega)
    omega
  have hex_k : ∃ k, k < c' ∧ IsBondedRight p₀ r k ∧ IsUnbonded p₀ r₁ k := by
    let S0 := (Finset.range n).filter (fun k => IsUnbondedI p₀ r k (1 - i))
    let S1 := (Finset.range n).filter (fun k => IsUnbondedI p₀ r₁ k (1 - i))
    have hc0 : (S0.card : ℤ) = sumRange p₀ r 0 n (1 - i) := card_unbondedI_eq_sumRange p₀ r hb (1 - i)
    have hc1s : (S1.card : ℤ) = sumRange p₀ r₁ 0 n (1 - i) := card_unbondedI_eq_sumRange p₀ r₁ hr1_ballot (1 - i)
    have hdiff_n : sumRange p₀ r₁ 0 n (1 - i) = sumRange p₀ r 0 n (1 - i) + 2 := by
      have := hsum_eq ⟨n, Nat.lt_succ_self n⟩ (1 - i)
      have hnle : ¬ n ≤ c' := by omega
      simp only [hnle, ↓reduceIte] at this
      rw [this, hdv.1, hc'recv]
      norm_num
    have hc_card : S0.card + 2 = S1.card := by omega
    have hsub_ne : ¬ ((S1.erase c') ⊆ S0) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      have := Finset.pred_card_le_card_erase (s := S1) (a := c')
      omega
    rw [Finset.not_subset] at hsub_ne
    obtain ⟨k, hk_erase, hk_not0⟩ := hsub_ne
    obtain ⟨hkne, hk1⟩ := Finset.mem_erase.mp hk_erase
    have hkn : k < n := (Finset.mem_filter.mp hk1).1 |> Finset.mem_range.mp
    have hku1 : IsUnbondedI p₀ r₁ k (1 - i) := (Finset.mem_filter.mp hk1).2
    have hk_cand0 : isCand p₀ r k (1 - i) := by
      have := hku1.1
      unfold isCand colVal at this ⊢
      simp only [hkn, ↓reduceDIte] at this ⊢
      rwa [hagree ⟨k, hkn⟩ hkne] at this
    have hkb0 : IsBondedRight p₀ r k := by
      by_contra hnb
      exact hk_not0 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn, hk_cand0, hnb⟩)
    obtain ⟨d, i', hbd⟩ := hkb0
    have hint := bonded_to_unbonded_interval p₀ r r₁ hagree hbd ⟨1 - i, hku1⟩
    exact ⟨k, lt_of_le_of_ne hint.1 hkne, ⟨d, i', hbd⟩, ⟨1 - i, hku1⟩⟩
  refine ⟨hr1_ballot, hc'_unb1, huniq, ?_⟩
  obtain ⟨k, hkc', hkb0, hku1⟩ := hex_k
  let T := (Finset.range c').filter (fun m => IsBondedRight p₀ r m ∧ IsUnbonded p₀ r₁ m)
  have hT : T.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkc', hkb0, hku1⟩⟩
  have hT' : ({m ∈ Finset.range (gTarget p₀ r c) | IsBondedRight p₀ r m ∧ IsUnbonded p₀ r₁ m} : Finset ℕ).Nonempty := hT
  have hr1_upd : Function.update r ⟨gTarget p₀ r c, hc'n⟩ ⟨(r ⟨gTarget p₀ r c, hc'n⟩).val - 1, by omega⟩ = r₁ := hr1_eq.symm
  have hc1_def : c₁ = T.max' hT := gNext_snd_eq_max p₀ r h hc'n hT
  have hm := Finset.mem_filter.mp (Finset.max'_mem T hT)
  have hc1_lt : c₁ < c' := by rw [hc1_def]; exact Finset.mem_range.mp hm.1
  have hc1_u : IsUnbonded p₀ r₁ c₁ := by rw [hc1_def]; exact hm.2.2
  have hc1_b0 : IsBondedRight p₀ r c₁ := by rw [hc1_def]; exact hm.2.1
  obtain ⟨j1, hj1⟩ := hc1_u
  obtain ⟨d1, i1, hbd1⟩ := hc1_b0
  have hc1_cand0 : isCand p₀ r c₁ j1 :=
    isCand_of_eq p₀ r r₁ (lt_trans hc1_lt hc'n) (hagree ⟨c₁, lt_trans hc1_lt hc'n⟩ hc1_lt.ne) hj1.1
  have hi1_eq : i1 = j1 := isCand_unique_i p₀ r hbd1.2.2.1 hc1_cand0
  have hbd1' : BondedAt p₀ r c₁ d1 j1 := hi1_eq ▸ hbd1
  have hc1_hint := bonded_to_unbonded_interval p₀ r r₁ hagree hbd1' ⟨j1, hj1⟩
  have hpos1 : 0 < sumRange p₀ r₁ c₁ (d1 + 1) j1 :=
    (isUnbondedI_iff_gt_sum p₀ r₁ hr1_ballot (lt_trans hc1_lt hc'n) hj1.1).mp hj1 (d1 + 1) (by omega) (by have := hbd1'.2.1; omega)
  have hupd1 : sumRange p₀ r₁ c₁ (d1 + 1) j1 =
      sumRange p₀ r c₁ (d1 + 1) j1 +
        (delta (colPar p₀ c') ⟨(r ⟨c', hc'n⟩).val - 1, by omega⟩ j1 - delta (colPar p₀ c') (r ⟨c', hc'n⟩) j1) := by
    rw [hr1_eq]
    exact sumRange_update_mem p₀ r hc'n _ j1 hc1_lt.le (by omega)
  have hj1_eq : j1 = 1 - i := by
    by_contra hjne
    have hj_i : j1 = i := fin2_ne_one_sub hjne
    have hsum0 := hbd1'.2.2.2.2.1
    rw [hj_i] at hsum0 hupd1 hpos1
    rw [hsum0, hdv_i] at hupd1
    omega
  exact ⟨hj1_eq ▸ hj1, hc1_lt⟩

lemma sumRange_le_zero_of_all_cand_bonded_inside {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3)
    (i : Fin 2) :
    ∀ L a b : ℕ, b - a = L → a ≤ b → b ≤ n →
      (∀ x, a ≤ x → x < b → isCand p₀ r x i → ∃ d, x < d ∧ d < b ∧ BondedAt p₀ r x d i) →
      sumRange p₀ r a b i ≤ 0 := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro a b hL hab hbn hcand
    by_cases heq : a = b
    · subst heq; simp [sumRange]
    · have halt : a < b := lt_of_le_of_ne hab heq
      by_cases ha_cand : isCand p₀ r a i
      · obtain ⟨d, had, hdb, hbd⟩ := hcand a le_rfl halt ha_cand
        have hsub : sumRange p₀ r (d + 1) b i ≤ 0 := by
          refine ih (b - (d + 1)) (by omega) (d + 1) b rfl (by omega) hbn ?_
          intro x hdx hxb hx_cand
          exact hcand x (by omega) hxb hx_cand
        have hadd := sumRange_add p₀ r (by omega : a ≤ d + 1) (by omega : d + 1 ≤ b) i
        have h0 := hbd.2.2.2.2.1
        omega
      · have hsub : sumRange p₀ r (a + 1) b i ≤ 0 := by
          refine ih (b - (a + 1)) (by omega) (a + 1) b rfl (by omega) hbn ?_
          intro x hax hxb hx_cand
          exact hcand x (by omega) hxb hx_cand
        have hstep := sumRange_succ_left p₀ r halt i
        have hcol : colVal p₀ r a i ≤ 0 := by
          have hbd := abs_le.mp (colVal_abs_le_one p₀ r a i)
          have hne1 : colVal p₀ r a i ≠ 1 := ha_cand
          omega
        omega

lemma g_addedbond {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (hb : IsBallot p₀ r)
    {c : ℕ} {i : Fin 2} (h : HasPrevBond p₀ r c) (hci : IsUnbondedI p₀ r c i)
    (hlt : c < gTarget p₀ r c)
    (hnone : ∀ d, c < d → d ≤ gTarget p₀ r c → ¬ IsUnbondedI p₀ r d i) :
    IsBondedRight p₀ (gNext p₀ r c).1 c := by
  obtain ⟨_, hc'n, ⟨a, hac, hba⟩, _⟩ := gTarget_spec p₀ r hb h hci
  obtain ⟨_, hr1_eq, _⟩ := gNext_spec p₀ r h hc'n
  set c' := gTarget p₀ r c
  set r₁ := (gNext p₀ r c).1
  have hc'recv : delta (colPar p₀ c') (r ⟨c', hc'n⟩) (1 - i) = -1 := by
    have := hba.2.2.2.1
    unfold isRecv colVal at this
    simpa only [hc'n, ↓reduceDIte] using this
  have hdv := delta_pred_val hc'recv
  have h1i : 1 - (1 - i) = i := by fin_cases i <;> rfl
  have hdv_i : delta (colPar p₀ c') ⟨(r ⟨c', hc'n⟩).val - 1, by omega⟩ i =
      delta (colPar p₀ c') (r ⟨c', hc'n⟩) i - 1 := by
    simpa only [h1i] using hdv.2
  have hagree : ∀ m : Fin n, m.val ≠ c' → r₁ m = r m := gNext_agree p₀ r h
  have hc_lt : c < n := isUnbonded_lt ⟨i, hci⟩
  have hc_cand1 : isCand p₀ r₁ c i := by
    have := hci.1
    unfold isCand colVal at this ⊢
    simp only [hc_lt, ↓reduceDIte] at this ⊢
    rwa [hagree ⟨c, hc_lt⟩ hlt.ne]
  have hc'_not_recv_i : ¬ isRecv p₀ r c' i := by
    intro hr
    have heq := isRecv_unique_i p₀ r hr hba.2.2.2.1
    exact absurd heq (fin2_ne_self_sub i)
  have h_bonded_in : ∀ x, c < x → x ≤ c' → isCand p₀ r x i →
      ∃ d, x < d ∧ d < n ∧ BondedAt p₀ r x d i := by
    intro x hcx hxc' hx_cand
    by_contra hnb
    have : ¬ IsBondedRight p₀ r x := by
      rintro ⟨d, i', hbd⟩
      have hi'_eq := isCand_unique_i p₀ r hbd.2.2.1 hx_cand
      exact hnb ⟨d, hbd.1, hbd.2.1, hi'_eq ▸ hbd⟩
    exact hnone x hcx hxc' ⟨hx_cand, this⟩
  let T := (Finset.range n).filter (fun d => ∃ e, c < e ∧ e ≤ c' ∧ c' < d ∧ BondedAt p₀ r e d i)
  have h_sum_suf : ∃ d₀, c' ≤ d₀ ∧ d₀ < n ∧ sumRange p₀ r (c + 1) (d₀ + 1) i ≤ 0 := by
    by_cases hT : T.Nonempty
    · let d₀ := T.max' hT
      have hd0_mem := Finset.mem_filter.mp (Finset.max'_mem T hT)
      have hd0_n : d₀ < n := Finset.mem_range.mp hd0_mem.1
      obtain ⟨e, hce, hec', hc'd0, hbe⟩ := hd0_mem.2
      refine ⟨d₀, hc'd0.le, hd0_n, ?_⟩
      have hleft : sumRange p₀ r (c + 1) e i ≤ 0 := by
        refine sumRange_le_zero_of_all_cand_bonded_inside p₀ r i (e - (c + 1)) (c + 1) e rfl
          (by omega) (le_trans hec' hc'n.le) ?_
        intro x hcx hxe hx_cand
        obtain ⟨dx, hxdx, hdxn, hbx⟩ := h_bonded_in x (by omega) (by omega) hx_cand
        refine ⟨dx, hxdx, ?_, hbx⟩
        by_contra hge
        have he_dx : e ≤ dx := not_lt.mp hge
        rcases lt_trichotomy dx d₀ with hlt_d | heq_d | hgt_d
        · have hnc := natural_match_noncrossing p₀ r hbx hbe hlt_d
          omega
        · subst heq_d
          have := (bondedAt_unique_left p₀ r hbx hbe).1
          omega
        · have hdx_mem : dx ∈ T := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hdxn, x, by omega, by omega, lt_trans hc'd0 hgt_d, hbx⟩
          have := Finset.le_max' T dx hdx_mem
          omega
      have hadd := sumRange_add p₀ r (by omega : c + 1 ≤ e) (by omega : e ≤ d₀ + 1) i
      have h0 := hbe.2.2.2.2.1
      dsimp only [d₀] at hadd h0 ⊢
      omega
    · refine ⟨c', le_rfl, hc'n, ?_⟩
      refine sumRange_le_zero_of_all_cand_bonded_inside p₀ r i ((c' + 1) - (c + 1)) (c + 1) (c' + 1)
        rfl (by omega) hc'n ?_
      intro x hcx hxc'1 hx_cand
      obtain ⟨dx, hxdx, hdxn, hbx⟩ := h_bonded_in x (by omega) (by omega) hx_cand
      refine ⟨dx, hxdx, ?_, hbx⟩
      by_contra hge
      have hc'1_dx : c' + 1 ≤ dx := not_lt.mp hge
      rcases eq_or_lt_of_le (by omega : c' ≤ dx) with rfl | hgt
      · exact hc'_not_recv_i hbx.2.2.2.1
      · exact hT ⟨dx, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hdxn, x, by omega, by omega, hgt, hbx⟩⟩
  obtain ⟨d₀, hc'd0, hd0n, hle⟩ := h_sum_suf
  have hc_sum1 : sumRange p₀ r c (d₀ + 1) i ≤ 1 := by
    have hstep := sumRange_succ_left p₀ r (by omega : c < d₀ + 1) i
    have : colVal p₀ r c i = 1 := hci.1
    omega
  have hc_sum_upd : sumRange p₀ r₁ c (d₀ + 1) i ≤ 0 := by
    have hupd : sumRange p₀ r₁ c (d₀ + 1) i =
        sumRange p₀ r c (d₀ + 1) i +
          (delta (colPar p₀ c') ⟨(r ⟨c', hc'n⟩).val - 1, by omega⟩ i - delta (colPar p₀ c') (r ⟨c', hc'n⟩) i) := by
      rw [hr1_eq]
      exact sumRange_update_mem p₀ r hc'n _ i hlt.le (by omega)
    rw [hdv_i] at hupd
    omega
  obtain ⟨d, _, _, hbd⟩ := exists_bonded_right_of_sum_le p₀ r₁ (by omega : c ≤ d₀) hd0n hc_cand1 hc_sum_upd
  exact ⟨d, i, hbd⟩

lemma g_terminate {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (hb : IsBallot p₀ r)
    {c : ℕ} {i : Fin 2} (h : HasPrevBond p₀ r c) (hci : IsUnbondedI p₀ r c i) :
    (gNext p₀ r c).2 < c := by
  obtain ⟨hc_c', hc'n, ⟨a, hac, hba⟩, _⟩ := gTarget_spec p₀ r hb h hci
  set c' := gTarget p₀ r c
  set r₁ := (gNext p₀ r c).1
  set c₁ := (gNext p₀ r c).2
  have hagree : ∀ m : Fin n, m.val ≠ c' → r₁ m = r m := gNext_agree p₀ r h
  obtain ⟨_, _, _, hc1_u, hc1_lt⟩ := g_welldefined p₀ r hb h hci
  have hc1_cand0 : isCand p₀ r c₁ (1 - i) :=
    isCand_of_eq p₀ r r₁ (lt_trans hc1_lt hc'n) (hagree ⟨c₁, lt_trans hc1_lt hc'n⟩ hc1_lt.ne) hc1_u.1
  by_contra hc_le
  have hcc1 : c ≤ c₁ := not_lt.mp hc_le
  obtain ⟨d, _, hd_le, hbd⟩ := natural_match_nested_cand p₀ r hba (by omega : a ≤ c₁) hc1_lt.le hc1_cand0
  have hd_ne : d ≠ c' := fun heq => by
    have ha_eq : a = c₁ := (bondedAt_unique_left p₀ r hba (heq ▸ hbd)).1
    omega
  exact hc1_u.2 ⟨d, 1 - i, bondedAt_change_left p₀ r r₁ hagree (lt_of_le_of_ne hd_le hd_ne) hbd⟩

lemma gNext_snd_mem {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (hb : IsBallot p₀ r)
    {c : ℕ} {i : Fin 2} (h : HasPrevBond p₀ r c) (hci : IsUnbondedI p₀ r c i) :
    (gNext p₀ r c).2 ∈ (Finset.range (gTarget p₀ r c)).filter
      (fun m => IsBondedRight p₀ r m ∧ IsUnbonded p₀ (gNext p₀ r c).1 m) := by
  have hc'n := (gTarget_spec p₀ r hb h hci).2.1
  have hc1_lt := (g_welldefined p₀ r hb h hci).2.2.2.2
  obtain ⟨_, _, hc1_def⟩ := gNext_spec p₀ r h hc'n
  by_cases hT : ((Finset.range (gTarget p₀ r c)).filter
      (fun m => IsBondedRight p₀ r m ∧ IsUnbonded p₀ (gNext p₀ r c).1 m)).Nonempty
  · rw [gNext_snd_eq_max p₀ r h hc'n hT]
    exact Finset.max'_mem _ hT
  · exfalso
    have heq : (gNext p₀ r c).2 = gTarget p₀ r c := by
      obtain ⟨_, hr1_eq, hc1_d⟩ := gNext_spec p₀ r h hc'n
      rw [hc1_d]
      simp [← hr1_eq, hT]
    exact absurd heq hc1_lt.ne

lemma g_inverse {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (hb : IsBallot p₀ r)
    {c : ℕ} {i : Fin 2} (h : HasPrevBond p₀ r c) (hci : IsUnbondedI p₀ r c i)
    (hinv : IsBondedRight p₀ (gNext p₀ r c).1 c ∨ c = gTarget p₀ r c) :
    HasNextUnbonded p₀ (gNext p₀ r c).1 (gNext p₀ r c).2 ∧
      fTarget p₀ (gNext p₀ r c).1 (gNext p₀ r c).2 = gTarget p₀ r c ∧
      (¬ (∃ hc' : fTarget p₀ (gNext p₀ r c).1 (gNext p₀ r c).2 < n,
        0 < fTarget p₀ (gNext p₀ r c).1 (gNext p₀ r c).2 ∧
        (gNext p₀ r c).1 ⟨fTarget p₀ (gNext p₀ r c).1 (gNext p₀ r c).2 - 1, by omega⟩ = 0 ∧
        (gNext p₀ r c).1 ⟨fTarget p₀ (gNext p₀ r c).1 (gNext p₀ r c).2, hc'⟩ = 1)) ∧
      fNext p₀ (gNext p₀ r c).1 (gNext p₀ r c).2 = (r, c) := by
  obtain ⟨hc_c', hc'n, ⟨a, hac, hba⟩, _⟩ := gTarget_spec p₀ r hb h hci
  obtain ⟨hv, hr1_eq, _⟩ := gNext_spec p₀ r h hc'n
  set c' := gTarget p₀ r c
  set r₁ := (gNext p₀ r c).1
  set c₁ := (gNext p₀ r c).2
  have hagree : ∀ m : Fin n, m.val ≠ c' → r₁ m = r m := gNext_agree p₀ r h
  obtain ⟨hr1_ballot, hc'_u, huniq, hc1_u, hc1_lt⟩ := g_welldefined p₀ r hb h hci
  have hnext : HasNextUnbonded p₀ r₁ c₁ := ⟨1 - i, c', hc1_u, hc1_lt, hc'n, hc'_u⟩
  have hft : fTarget p₀ r₁ c₁ = c' := by
    have hts := fTarget_spec p₀ r₁ hnext hc1_u
    rcases lt_trichotomy (fTarget p₀ r₁ c₁) c' with hlt | heq | hgt
    · exfalso
      have hd_n := hts.2.1
      have hd_u1 := hts.2.2.1
      have hd_cand0 : isCand p₀ r (fTarget p₀ r₁ c₁) (1 - i) :=
        isCand_of_eq p₀ r r₁ hd_n (hagree ⟨fTarget p₀ r₁ c₁, hd_n⟩ hlt.ne) hd_u1.1
      have hd_bond0 : IsBondedRight p₀ r (fTarget p₀ r₁ c₁) := by
        by_contra hnb
        have hc1_mem := gNext_snd_mem p₀ r hb h hci
        obtain ⟨e, i', hbe⟩ := (Finset.mem_filter.mp hc1_mem).2.1
        have hint := bonded_to_unbonded_interval p₀ r r₁ hagree hbe ⟨1 - i, hc1_u⟩
        have hc1_cand0 : isCand p₀ r c₁ (1 - i) :=
          isCand_of_eq p₀ r r₁ (lt_trans hc1_lt hc'n) (hagree ⟨c₁, lt_trans hc1_lt hc'n⟩ hc1_lt.ne) hc1_u.1
        have hi'_eq := isCand_unique_i p₀ r hbe.2.2.1 hc1_cand0
        have hbe' : BondedAt p₀ r c₁ e (1 - i) := hi'_eq ▸ hbe
        obtain ⟨d1, _, _, hbd1⟩ := natural_match_nested_cand p₀ r hbe' hts.1.le (le_trans hlt.le hint.2) hd_cand0
        exact hnb ⟨d1, 1 - i, hbd1⟩
      have heq_c1 := huniq (fTarget p₀ r₁ c₁) hlt.ne hd_bond0 ⟨1 - i, hd_u1⟩
      have hts1 := hts.1
      change fTarget p₀ r₁ c₁ = c₁ at heq_c1
      exact absurd heq_c1 hts1.ne'
    · exact heq
    · exfalso
      exact (fTarget_spec p₀ r₁ hnext hc1_u).2.2.2 c' hc1_lt hgt hc'_u
  have hno_bad : ¬ (∃ hc' : fTarget p₀ r₁ c₁ < n, 0 < fTarget p₀ r₁ c₁ ∧
      r₁ ⟨fTarget p₀ r₁ c₁ - 1, by omega⟩ = 0 ∧ r₁ ⟨fTarget p₀ r₁ c₁, hc'⟩ = 1) := by
    rintro ⟨hc'1_n, hc'1_pos, h0, h1v⟩
    have hc'pos : 0 < c' := hft ▸ hc'1_pos
    have h0' : r ⟨c' - 1, by omega⟩ = 0 := by
      have hne : (⟨c' - 1, by omega⟩ : Fin n).val ≠ c' := by dsimp; omega
      rw [← hagree ⟨c' - 1, by omega⟩ hne]
      convert h0 using 2
      exact Fin.ext (by dsimp [hft]; omega)
    have hr1_at : r₁ ⟨c', hc'n⟩ = ⟨(r ⟨c', hc'n⟩).val - 1, by omega⟩ := gNext_at_target p₀ r h hc'n
    have h1v' : r₁ ⟨c', hc'n⟩ = 1 := by
      convert h1v using 2
      exact Fin.ext (by dsimp [hft]; omega)
    rw [hr1_at] at h1v'
    have hval : (r ⟨c', hc'n⟩).val - 1 = 1 := by simpa using congrArg Fin.val h1v'
    have hc'_2 : r ⟨c', hc'n⟩ = 2 := Fin.ext (by omega)
    have hno := hb.1 ⟨c' - 1, by omega⟩
    have hk1 : (⟨c' - 1, by omega⟩ : Fin n).val + 1 < n := by dsimp; omega
    simp only [hk1, ↓reduceDIte] at hno
    have h2' : r ⟨(⟨c' - 1, by omega⟩ : Fin n).val + 1, hk1⟩ = 2 := by
      convert hc'_2 using 2
      exact Fin.ext (by dsimp; omega)
    exact hno ⟨h0', h2'⟩
  have hr2_eq : (fNext p₀ r₁ c₁).1 = r := by
    have hc'1_n : fTarget p₀ r₁ c₁ < n := hft ▸ hc'n
    obtain ⟨hv2, hr2_def, _⟩ := fNext_spec p₀ r₁ hnext hc1_u hc'1_n
    rw [hr2_def]
    have hft_idx : (⟨fTarget p₀ r₁ c₁, hc'1_n⟩ : Fin n) = ⟨c', hc'n⟩ := Fin.ext hft
    ext k
    by_cases hkc' : k.val = c'
    · have hk_eq : k = ⟨c', hc'n⟩ := Fin.ext hkc'
      rw [hk_eq]
      have hupd_at : Function.update r₁ ⟨fTarget p₀ r₁ c₁, hc'1_n⟩
          ⟨(r₁ ⟨fTarget p₀ r₁ c₁, hc'1_n⟩).val + 1, hv2⟩ ⟨c', hc'n⟩ =
          ⟨(r₁ ⟨fTarget p₀ r₁ c₁, hc'1_n⟩).val + 1, hv2⟩ := by
        rw [← hft_idx]; exact Function.update_self _ _ _
      have hkr1 : r₁ ⟨fTarget p₀ r₁ c₁, hc'1_n⟩ = ⟨(r ⟨c', hc'n⟩).val - 1, by omega⟩ := by
        rw [hft_idx]
        exact gNext_at_target p₀ r h hc'n
      have hkr1_val : (r₁ ⟨fTarget p₀ r₁ c₁, hc'1_n⟩).val = (r ⟨c', hc'n⟩).val - 1 := by
        simpa using congrArg Fin.val hkr1
      have hv_pos : 0 < (r ⟨c', hc'n⟩).val := hv
      rw [hupd_at]
      simp only [hkr1_val]
      omega
    · have hne1 : k ≠ ⟨fTarget p₀ r₁ c₁, hc'1_n⟩ := fun heq => hkc' (by rw [← hft]; exact congrArg Fin.val heq)
      rw [Function.update_of_ne hne1, hagree k hkc']
  have hc2_eq : (fNext p₀ r₁ c₁).2 = c := by
    rcases hinv with hcbond1 | hceq
    · have hc_u0 : IsUnbonded p₀ (fNext p₀ r₁ c₁).1 c := hr2_eq ▸ ⟨i, hci⟩
      exact (f_removedbond p₀ r₁ hr1_ballot hnext hc1_u hno_bad hcbond1 hc_u0).symm
    · have hc'1_n : fTarget p₀ r₁ c₁ < n := hft ▸ hc'n
      obtain ⟨hv2, hr2_def, hc2_def⟩ := fNext_spec p₀ r₁ hnext hc1_u hc'1_n
      have hr2_upd : Function.update r₁ ⟨fTarget p₀ r₁ c₁, hc'1_n⟩
          ⟨(r₁ ⟨fTarget p₀ r₁ c₁, hc'1_n⟩).val + 1, hv2⟩ = r := by
        rw [← hr2_def]; exact hr2_eq
      rw [hc2_def, hr2_upd]
      have huc : IsUnbonded p₀ r (fTarget p₀ r₁ c₁) := by rw [hft, ← hceq]; exact ⟨i, hci⟩
      simp only [huc, ↓reduceIte]
      rw [hft, ← hceq]
  refine ⟨hnext, hft, hno_bad, Prod.ext hr2_eq hc2_eq⟩

lemma g_preservation {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (hb : IsBallot p₀ r)
    {c : ℕ} {i : Fin 2} (h : HasPrevBond p₀ r c) (hci : IsUnbondedI p₀ r c i)
    {k d : ℕ} {i' : Fin 2}
    (hkc1 : k < (gNext p₀ r c).2) (hbk : BondedAt p₀ r k d i') :
    BondedAt p₀ (gNext p₀ r c).1 k d i' := by
  obtain ⟨_, hc'n, _, hc'_max⟩ := gTarget_spec p₀ r hb h hci
  set c' := gTarget p₀ r c
  set r₁ := (gNext p₀ r c).1
  set c₁ := (gNext p₀ r c).2
  have hagree : ∀ m : Fin n, m.val ≠ c' → r₁ m = r m := gNext_agree p₀ r h
  obtain ⟨_, _, _, hc1_u, hc1_lt⟩ := g_welldefined p₀ r hb h hci
  have hc1_lt_c : c₁ < c := g_terminate p₀ r hb h hci
  have hkc : k < c := lt_trans hkc1 hc1_lt_c
  have hdc' : d ≤ c' := by
    by_cases hcd : c ≤ d
    · exact hc'_max k d i' hkc hcd hbk
    · have := (gTarget_spec p₀ r hb h hci).1; omega
  have hd_ne : d ≠ c' := by
    intro heq
    have hbk' : BondedAt p₀ r k c' i' := heq ▸ hbk
    have hc1_cand0 : isCand p₀ r c₁ (1 - i) :=
      isCand_of_eq p₀ r r₁ (lt_trans hc1_lt hc'n) (hagree ⟨c₁, lt_trans hc1_lt hc'n⟩ hc1_lt.ne) hc1_u.1
    have hi'_eq : i' = 1 - i := by
      by_contra hne
      have hi_eq : i' = i := fin2_ne_one_sub hne
      have hbk_i : BondedAt p₀ r k c' i := hi_eq ▸ hbk'
      have hneg := bondedAt_neg_suffix p₀ r hbk_i hkc (gTarget_spec p₀ r hb h hci).1
      have hpos := (isUnbondedI_iff_gt_sum p₀ r hb (isUnbonded_lt ⟨i, hci⟩) hci.1).mp hci (c' + 1) (by omega) (by omega)
      omega
    have hbk_1i : BondedAt p₀ r k c' (1 - i) := hi'_eq ▸ hbk'
    obtain ⟨e, _, he_le, hbe⟩ := natural_match_nested_cand p₀ r hbk_1i hkc1.le hc1_lt.le hc1_cand0
    have he_lt : e < c' := lt_of_le_of_ne he_le fun hee => hkc1.ne (bondedAt_unique_left p₀ r hbk_1i (hee ▸ hbe)).1
    exact hc1_u.2 ⟨e, 1 - i, bondedAt_change_left p₀ r r₁ hagree he_lt hbe⟩
  exact bondedAt_change_left p₀ r r₁ hagree (lt_of_le_of_ne hdc' hd_ne) hbk

lemma g_double {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (hb : IsBallot p₀ r)
    {c : ℕ} {i : Fin 2} (h : HasPrevBond p₀ r c) (hci : IsUnbondedI p₀ r c i)
    (hinv : IsBondedRight p₀ (gNext p₀ r c).1 c ∨ c = gTarget p₀ r c)
    (h1 : HasPrevBond p₀ (gNext p₀ r c).1 (gNext p₀ r c).2) :
    let (r₁, c₁) := gNext p₀ r c
    (IsBondedRight p₀ (gNext p₀ r₁ c₁).1 c₁ ∨ c₁ = gTarget p₀ r₁ c₁) ∧
      ∀ d, c₁ < d → d ≤ gTarget p₀ r₁ c₁ → ¬ IsUnbondedI p₀ r₁ d (1 - i) := by
  obtain ⟨hc_c', hc'n, _, _⟩ := gTarget_spec p₀ r hb h hci
  set c' := gTarget p₀ r c
  set r₁ := (gNext p₀ r c).1
  set c₁ := (gNext p₀ r c).2
  have hagree : ∀ m : Fin n, m.val ≠ c' → r₁ m = r m := gNext_agree p₀ r h
  obtain ⟨hr1_ballot, hc'_u, huniq, hc1_u, hc1_lt⟩ := g_welldefined p₀ r hb h hci
  have hc1_lt_c : c₁ < c := g_terminate p₀ r hb h hci
  obtain ⟨hc1_c'1, hc'1_n, ⟨d, hdc1, hbd1⟩, _⟩ := gTarget_spec p₀ r₁ hr1_ballot h1 hc1_u
  have h1i : 1 - (1 - i) = i := by fin_cases i <;> rfl
  have hbd1' : BondedAt p₀ r₁ d (gTarget p₀ r₁ c₁) i := h1i ▸ hbd1
  set c'₁ := gTarget p₀ r₁ c₁
  have hc'1_lt_c : c'₁ < c := by
    have hdc : d < c := lt_trans hdc1 hc1_lt_c
    have hdn : d < n := lt_trans hdc (isUnbonded_lt ⟨i, hci⟩)
    have hdc_ne_c' : d ≠ c' := (lt_of_lt_of_le hdc hc_c').ne
    have hd_cand0 : isCand p₀ r d i :=
      isCand_of_eq p₀ r r₁ hdn (hagree ⟨d, hdn⟩ hdc_ne_c') hbd1'.2.2.1
    have hd_bond0 : IsBondedRight p₀ r d := by
      by_contra hnb
      have hd_u0 : IsUnbonded p₀ r d := ⟨i, hd_cand0, hnb⟩
      obtain ⟨hnext, hft, hno_bad, hfn⟩ := g_inverse p₀ r hb h hci hinv
      have hd_u2 : IsUnbonded p₀ (fNext p₀ r₁ c₁).1 d := (congrArg Prod.fst hfn) ▸ hd_u0
      have hd_b1 : IsBondedRight p₀ r₁ d := ⟨c'₁, i, hbd1'⟩
      have heq_dc := f_removedbond p₀ r₁ hr1_ballot hnext hc1_u hno_bad hd_b1 hd_u2
      have hce : (fNext p₀ r₁ c₁).2 = c := congrArg Prod.snd hfn
      dsimp only [r₁, c₁] at heq_dc hce hdc
      omega
    obtain ⟨e, j', hbe⟩ := hd_bond0
    have hj'_eq : j' = i := isCand_unique_i p₀ r hbe.2.2.1 hd_cand0
    have hbe' : BondedAt p₀ r d e i := hj'_eq ▸ hbe
    have he_lt_c : e < c := by
      by_contra hge
      have hce : c ≤ e := not_lt.mp hge
      rcases eq_or_lt_of_le hce with heqc | hlt
      · exact not_cand_and_recv p₀ r e i ⟨heqc ▸ hci.1, hbe'.2.2.2.1⟩
      · obtain ⟨d2, _, _, hbd2⟩ := natural_match_nested_cand p₀ r hbe' hdc.le hce hci.1
        exact hci.2 ⟨d2, i, hbd2⟩
    have he_lt_c' : e < c' := lt_of_lt_of_le he_lt_c hc_c'
    have hbe1 := bondedAt_change_left p₀ r r₁ hagree he_lt_c' hbe'
    have hc'1_eq : c'₁ = e := (bondedAt_unique_right p₀ r₁ hbd1' hbe1).1
    omega
  have hnone : ∀ x, c₁ < x → x ≤ c'₁ → ¬ IsUnbondedI p₀ r₁ x (1 - i) := by
    intro x hc1x hxc'1 hxu1
    have hxc : x < c := lt_of_le_of_lt hxc'1 hc'1_lt_c
    have hxc' : x < c' := lt_of_lt_of_le hxc hc_c'
    have hxn : x < n := lt_trans hxc' hc'n
    have hx_not_u0 : ¬ IsUnbondedI p₀ r x (1 - i) := by
      intro hxu0
      have hc1_mem := gNext_snd_mem p₀ r hb h hci
      obtain ⟨e, i', hbe⟩ := (Finset.mem_filter.mp hc1_mem).2.1
      have hint := bonded_to_unbonded_interval p₀ r r₁ hagree hbe ⟨1 - i, hc1_u⟩
      have hc1_cand0 : isCand p₀ r c₁ (1 - i) :=
        isCand_of_eq p₀ r r₁ (lt_trans hc1_lt hc'n) (hagree ⟨c₁, lt_trans hc1_lt hc'n⟩ hc1_lt.ne) hc1_u.1
      have hi'_eq := isCand_unique_i p₀ r hbe.2.2.1 hc1_cand0
      have hbe' : BondedAt p₀ r c₁ e (1 - i) := hi'_eq ▸ hbe
      obtain ⟨d2, _, _, hbd2⟩ := natural_match_nested_cand p₀ r hbe' hc1x.le (le_trans hxc'.le hint.2) hxu0.1
      exact hxu0.2 ⟨d2, 1 - i, hbd2⟩
    have hx_cand0 : isCand p₀ r x (1 - i) :=
      isCand_of_eq p₀ r r₁ hxn (hagree ⟨x, hxn⟩ hxc'.ne) hxu1.1
    have hx_bond0 : IsBondedRight p₀ r x := by
      by_contra hnb
      exact hx_not_u0 ⟨hx_cand0, hnb⟩
    have hx_eq := huniq x hxc'.ne hx_bond0 ⟨1 - i, hxu1⟩
    change x = c₁ at hx_eq
    omega
  refine ⟨?_, hnone⟩
  by_cases heq : c₁ = c'₁
  · right; exact heq
  · left
    exact g_addedbond p₀ r₁ hr1_ballot h1 hc1_u (lt_of_le_of_ne hc1_c'1 heq) hnone


/-! ### Stage 3b: Prefix/Suffix Ribbon Constructors, Iteration & Atomic Bijection -/

lemma sumRange_agree_prefix {n : ℕ} (p₀ : Bool) (r₀ : Fin n → Fin 3) (r₁ : Fin (n + 1) → Fin 3)
    (hagree : ∀ k : Fin n, r₁ k.castSucc = r₀ k) {a b : ℕ} (hb : b ≤ n) (i : Fin 2) :
    sumRange p₀ r₁ a b i = sumRange p₀ r₀ a b i := by
  unfold sumRange
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkb : k < b := (Finset.mem_Ico.mp hk).2
  have hkn : k < n := lt_of_lt_of_le hkb hb
  have hkn1 : k < n + 1 := Nat.lt_succ_of_lt hkn
  unfold colVal
  simp only [hkn, hkn1, ↓reduceDIte]
  have heq : r₁ ⟨k, hkn1⟩ = r₀ ⟨k, hkn⟩ := hagree ⟨k, hkn⟩
  rw [heq]

lemma isCand_agree_prefix {n : ℕ} (p₀ : Bool) (r₀ : Fin n → Fin 3) (r₁ : Fin (n + 1) → Fin 3)
    (hagree : ∀ k : Fin n, r₁ k.castSucc = r₀ k) {k : ℕ} (hk : k < n) (i : Fin 2) :
    isCand p₀ r₁ k i ↔ isCand p₀ r₀ k i := by
  unfold isCand colVal
  have hk1 : k < n + 1 := Nat.lt_succ_of_lt hk
  have heq : r₁ ⟨k, hk1⟩ = r₀ ⟨k, hk⟩ := hagree ⟨k, hk⟩
  simp only [hk, hk1, ↓reduceDIte, heq]

lemma isRecv_agree_prefix {n : ℕ} (p₀ : Bool) (r₀ : Fin n → Fin 3) (r₁ : Fin (n + 1) → Fin 3)
    (hagree : ∀ k : Fin n, r₁ k.castSucc = r₀ k) {k : ℕ} (hk : k < n) (i : Fin 2) :
    isRecv p₀ r₁ k i ↔ isRecv p₀ r₀ k i := by
  unfold isRecv colVal
  have hk1 : k < n + 1 := Nat.lt_succ_of_lt hk
  have heq : r₁ ⟨k, hk1⟩ = r₀ ⟨k, hk⟩ := hagree ⟨k, hk⟩
  simp only [hk, hk1, ↓reduceDIte, heq]

lemma bondedAt_agree_prefix {n : ℕ} (p₀ : Bool) (r₀ : Fin n → Fin 3) (r₁ : Fin (n + 1) → Fin 3)
    (hagree : ∀ k : Fin n, r₁ k.castSucc = r₀ k) {c d : ℕ} (hd : d < n) (i : Fin 2) :
    BondedAt p₀ r₁ c d i ↔ BondedAt p₀ r₀ c d i := by
  have hc_iff : ∀ k, k < n → (isCand p₀ r₁ k i ↔ isCand p₀ r₀ k i) :=
    fun k hk => isCand_agree_prefix p₀ r₀ r₁ hagree hk i
  have hr_iff : ∀ k, k < n → (isRecv p₀ r₁ k i ↔ isRecv p₀ r₀ k i) :=
    fun k hk => isRecv_agree_prefix p₀ r₀ r₁ hagree hk i
  constructor
  · rintro ⟨hcd, _, hcand, hrecv, hzero, hmin⟩
    refine ⟨hcd, hd, (hc_iff c (lt_trans hcd hd)).mp hcand, (hr_iff d hd).mp hrecv, ?_, ?_⟩
    · rwa [← sumRange_agree_prefix p₀ r₀ r₁ hagree (Nat.succ_le_of_lt hd) i]
    · intro e hce hed
      rw [← sumRange_agree_prefix p₀ r₀ r₁ hagree (Nat.succ_le_of_lt hd) i]
      exact hmin e hce hed
  · rintro ⟨hcd, _, hcand, hrecv, hzero, hmin⟩
    refine ⟨hcd, Nat.lt_succ_of_lt hd, (hc_iff c (lt_trans hcd hd)).mpr hcand, (hr_iff d hd).mpr hrecv, ?_, ?_⟩
    · rwa [sumRange_agree_prefix p₀ r₀ r₁ hagree (Nat.succ_le_of_lt hd) i]
    · intro e hce hed
      rw [sumRange_agree_prefix p₀ r₀ r₁ hagree (Nat.succ_le_of_lt hd) i]
      exact hmin e hce hed

lemma no123_agree_prefix {n : ℕ} (r₀ : Fin n → Fin 3) (r₁ : Fin (n + 1) → Fin 3)
    (hagree : ∀ k : Fin n, r₁ k.castSucc = r₀ k) (hno : No123 r₁) : No123 r₀ := by
  intro k
  by_cases hk : k.val + 1 < n
  · simp only [hk, ↓reduceDIte]
    have hno' := hno k.castSucc
    have hk1 : k.castSucc.val + 1 < n + 1 := by dsimp; omega
    simp only [hk1, ↓reduceDIte] at hno'
    rw [hagree k] at hno'
    have hsucc : (⟨k.castSucc.val + 1, hk1⟩ : Fin (n + 1)) = (⟨k.val + 1, hk⟩ : Fin n).castSucc :=
      Fin.ext rfl
    rw [hsucc, hagree ⟨k.val + 1, hk⟩] at hno'
    exact hno'
  · simp only [hk, ↓reduceDIte]

lemma isBallot_agree_prefix {n : ℕ} (p₀ : Bool) (r₀ : Fin n → Fin 3) (r₁ : Fin (n + 1) → Fin 3)
    (hagree : ∀ k : Fin n, r₁ k.castSucc = r₀ k) (hb : IsBallot p₀ r₁) : IsBallot p₀ r₀ := by
  refine ⟨no123_agree_prefix r₀ r₁ hagree hb.1, fun q i => ?_⟩
  have hqb : q.val ≤ n := Nat.lt_succ_iff.mp q.isLt
  rw [← sumRange_agree_prefix p₀ r₀ r₁ hagree hqb i]
  exact hb.2 ⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_le hqb)⟩ i

def cons0 {n : ℕ} (u : Fin n → Fin 3) : Fin (n + 1) → Fin 3 :=
  fun k => if hk : k.val = 0 then 0 else u ⟨k.val - 1, by omega⟩

def tail {n : ℕ} (r : Fin (n + 1) → Fin 3) : Fin n → Fin 3 :=
  fun k => r k.succ

def snoc {n : ℕ} (r : Fin n → Fin 3) (v : Fin 3) : Fin (n + 1) → Fin 3 :=
  fun k => if hk : k.val < n then r ⟨k.val, hk⟩ else v

def init {n : ℕ} (r : Fin (n + 1) → Fin 3) : Fin n → Fin 3 :=
  fun k => r k.castSucc

@[simp] lemma cons0_zero {n : ℕ} (u : Fin n → Fin 3) : cons0 u 0 = 0 := rfl

lemma cons0_succ {n : ℕ} (u : Fin n → Fin 3) (k : Fin n) : cons0 u k.succ = u k := by
  unfold cons0
  simp [Fin.succ]

lemma tail_cons0 {n : ℕ} (u : Fin n → Fin 3) : tail (cons0 u) = u := by
  funext k
  exact cons0_succ u k

lemma cons0_tail {n : ℕ} {r : Fin (n + 1) → Fin 3} (h0 : r 0 = 0) : cons0 (tail r) = r := by
  funext k
  unfold cons0 tail
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceDIte]
    have hk0 : k = 0 := Fin.ext hk
    rw [hk0, h0]
  · simp only [hk, ↓reduceDIte]
    exact congrArg r (Fin.ext (by dsimp; omega))

lemma snoc_agree {n : ℕ} (r : Fin n → Fin 3) (v : Fin 3) (k : Fin n) :
    snoc r v k.castSucc = r k := by
  unfold snoc
  simp [k.isLt]

@[simp] lemma snoc_last {n : ℕ} (r : Fin n → Fin 3) (v : Fin 3) :
    snoc r v ⟨n, Nat.lt_succ_self n⟩ = v := by
  unfold snoc
  simp

lemma init_agree {n : ℕ} (r : Fin (n + 1) → Fin 3) (k : Fin n) :
    r k.castSucc = init r k := rfl

lemma init_snoc {n : ℕ} (r : Fin n → Fin 3) (v : Fin 3) : init (snoc r v) = r := by
  funext k
  exact snoc_agree r v k

lemma snoc_init {n : ℕ} (r : Fin (n + 1) → Fin 3) :
    snoc (init r) (r ⟨n, Nat.lt_succ_self n⟩) = r := by
  funext k
  unfold snoc init
  by_cases hk : k.val < n
  · simp only [hk, ↓reduceDIte]
    rfl
  · simp only [hk, ↓reduceDIte]
    have hkn : k.val = n := by have := k.isLt; omega
    exact congrArg r (Fin.ext hkn.symm)

lemma colPar_succ (p₀ : Bool) (k : ℕ) : colPar p₀ (k + 1) = colPar (!p₀) k := by
  unfold colPar
  by_cases hk : Odd k
  · have hk1 : ¬ Odd (k + 1) := by rw [Nat.odd_add_one]; exact not_not.mpr hk
    simp only [hk, hk1, decide_true, decide_false]
    cases p₀ <;> rfl
  · have hk1 : Odd (k + 1) := Nat.odd_add_one.mpr hk
    simp only [hk, hk1, decide_true, decide_false]
    cases p₀ <;> rfl

lemma colVal_cons0 {n : ℕ} (p₀ : Bool) (u : Fin n → Fin 3) (k : ℕ) (i : Fin 2) :
    colVal p₀ (cons0 u) (k + 1) i = colVal (!p₀) u k i := by
  unfold colVal
  by_cases hk : k < n
  · have hk1 : k + 1 < n + 1 := Nat.succ_lt_succ hk
    simp only [hk, hk1, ↓reduceDIte]
    rw [colPar_succ]
    have hval : cons0 u ⟨k + 1, hk1⟩ = u ⟨k, hk⟩ := cons0_succ u ⟨k, hk⟩
    rw [hval]
  · have hk1 : ¬ (k + 1 < n + 1) := by omega
    simp only [hk, hk1, ↓reduceDIte]

lemma sumRange_cons0 {n : ℕ} (p₀ : Bool) (u : Fin n → Fin 3) (a b : ℕ)
    (ha : 1 ≤ a) (hab : a ≤ b) (i : Fin 2) :
    sumRange p₀ (cons0 u) a b i = sumRange (!p₀) u (a - 1) (b - 1) i := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hba : a ≤ b
    · have hb1 : b = (b - 1) + 1 := by omega
      have hb_eq : b + 1 - 1 = (b - 1) + 1 := by omega
      rw [sumRange_succ p₀ (cons0 u) hba i, ih hba, hb_eq,
        sumRange_succ (!p₀) u (by omega : a - 1 ≤ b - 1) i]
      congr 1
      conv_lhs => rw [hb1]
      exact colVal_cons0 p₀ u (b - 1) i
    · have heq : a = b + 1 := by omega
      subst heq
      rw [sumRange_empty p₀ (cons0 u) le_rfl i,
        sumRange_empty (!p₀) u le_rfl i]

lemma cons0_ballot_unbonded {m : ℕ} (u : Fin m → Fin 3) (hu : IsBallot false u) :
    IsBallot true (cons0 u) ∧ IsUnbondedI true (cons0 u) 0 1 := by
  have hno : No123 (cons0 u) := by
    intro k
    by_cases hk : k.val + 1 < m + 1
    · simp only [hk, ↓reduceDIte]
      by_cases hk0 : k.val = 0
      · have hck : cons0 u k = 0 := by
          have hk_eq : k = 0 := Fin.ext hk0
          rw [hk_eq, cons0_zero]
        have hm0 : 0 < m := by omega
        have hu0 : u ⟨0, hm0⟩ = 0 := isBallot_first_zero false u hu hm0
        have hck1 : cons0 u ⟨k.val + 1, hk⟩ = 0 := by
          have : (⟨k.val + 1, hk⟩ : Fin (m + 1)) = (⟨0, hm0⟩ : Fin m).succ := Fin.ext (by dsimp; omega)
          rw [this, cons0_succ, hu0]
        rw [hck, hck1]
        decide
      · have hkm : k.val - 1 + 1 < m := by omega
        have hno_u := hu.1 ⟨k.val - 1, by omega⟩
        simp only [hkm, ↓reduceDIte] at hno_u
        have hck : cons0 u k = u ⟨k.val - 1, by omega⟩ := by
          unfold cons0
          simp only [hk0, ↓reduceDIte]
        have hck1 : cons0 u ⟨k.val + 1, hk⟩ = u ⟨(⟨k.val - 1, by omega⟩ : Fin m).val + 1, hkm⟩ := by
          have : (⟨k.val + 1, hk⟩ : Fin (m + 1)) =
              (⟨(⟨k.val - 1, by omega⟩ : Fin m).val + 1, hkm⟩ : Fin m).succ :=
            Fin.ext (by dsimp; omega)
          rw [this, cons0_succ]
        rw [hck, hck1]
        exact hno_u
    · simp only [hk, ↓reduceDIte]
  have hcol0 : colVal true (cons0 u) 0 0 = 0 := by
    unfold colVal
    simp [colPar, delta]
  have hcol1 : colVal true (cons0 u) 0 1 = 1 := by
    unfold colVal
    simp [colPar, delta]
  have hsum_pos : ∀ q : ℕ, 0 < q → q ≤ m + 1 → 0 < sumRange true (cons0 u) 0 q 1 := by
    intro q hq0 hqm
    rw [sumRange_succ_left true (cons0 u) hq0 1, hcol1,
      sumRange_cons0 true u 1 q le_rfl hq0 1]
    simp only [Bool.not_true, Nat.sub_self]
    have := hu.2 ⟨q - 1, by omega⟩ 1
    dsimp at this
    omega
  have hballot : IsBallot true (cons0 u) := by
    refine ⟨hno, fun q i => ?_⟩
    by_cases hq0 : q.val = 0
    · rw [hq0, sumRange_empty true (cons0 u) le_rfl i]
    · have hqpos : 0 < q.val := Nat.pos_of_ne_zero hq0
      have hqm : q.val ≤ m + 1 := Nat.lt_succ_iff.mp q.isLt
      fin_cases i
      · dsimp
        rw [sumRange_succ_left true (cons0 u) hqpos 0, hcol0, zero_add,
          sumRange_cons0 true u 1 q.val le_rfl hqpos 0]
        simp only [Bool.not_true, Nat.sub_self]
        exact hu.2 ⟨q.val - 1, by omega⟩ 0
      · dsimp
        exact le_of_lt (hsum_pos q.val hqpos hqm)
  have hcand0 : isCand true (cons0 u) 0 1 := hcol1
  have hunb0 : IsUnbondedI true (cons0 u) 0 1 :=
    (isUnbondedI_iff_gt_sum true (cons0 u) hballot (Nat.zero_lt_succ m) hcand0).mpr hsum_pos
  exact ⟨hballot, hunb0⟩

lemma cons0_no_bad {m : ℕ} (hm : 0 < m) (u : Fin m → Fin 3) (hu : IsBallot false u)
    (hnext : HasNextUnbonded true (cons0 u) 0) :
    ¬ (∃ hc' : fTarget true (cons0 u) 0 < m + 1,
      0 < fTarget true (cons0 u) 0 ∧
      cons0 u ⟨fTarget true (cons0 u) 0 - 1, by omega⟩ = 0 ∧
      cons0 u ⟨fTarget true (cons0 u) 0, hc'⟩ = 1) := by
  rintro ⟨hc'n, hc'pos, h0, h1v⟩
  set r₀ := cons0 u
  set c' := fTarget true r₀ 0
  have hc0_u := (cons0_ballot_unbonded u hu).2
  have hts := fTarget_spec true r₀ hnext hc0_u
  have hc'u : IsUnbondedI true r₀ c' 1 := hts.2.2.1
  have hc'pos' : 0 < c' := hc'pos
  have hc'n' : c' < m + 1 := hc'n
  have hc'm1_lt : c' - 1 + 1 < m + 1 := by rw [show c' - 1 + 1 = c' by omega]; exact hc'n'
  have h1v' : r₀ ⟨c' - 1 + 1, hc'm1_lt⟩ = 1 := by
    convert h1v using 2
    exact Fin.ext (by dsimp only [c', r₀] at hc'pos' ⊢; omega)
  obtain ⟨j', hj'_m1, hj'_c'⟩ := no123_adj_cand_of_zero_one true r₀ hc'm1_lt h0 h1v'
  have hj'_c'' : isCand true r₀ c' j' := by convert hj'_c' using 2; omega
  have hj'_eq : j' = 1 := isCand_unique_i true r₀ hj'_c'' hc'u.1
  have hm1_cand : isCand true r₀ (c' - 1) 1 := hj'_eq ▸ hj'_m1
  have hm1_ne_0 : c' - 1 ≠ 0 := by
    intro heq
    have hc'1 : c' = 1 := by omega
    have hu0 : u ⟨0, hm⟩ = 0 := isBallot_first_zero false u hu hm
    have hr0_1 : r₀ ⟨1, Nat.succ_lt_succ hm⟩ = 0 := by
      have : (⟨1, Nat.succ_lt_succ hm⟩ : Fin (m + 1)) = (⟨0, hm⟩ : Fin m).succ := Fin.ext rfl
      rw [this]
      exact (cons0_succ u ⟨0, hm⟩).trans hu0
    have h1v'' : r₀ ⟨1, Nat.succ_lt_succ hm⟩ = 1 := by
      convert h1v using 2
      exact Fin.ext (by dsimp only [c'] at hc'1; exact hc'1.symm)
    rw [hr0_1] at h1v''
    exact absurd h1v'' (by decide)
  have hm1_not_u : ¬ IsUnbondedI true r₀ (c' - 1) 1 :=
    hts.2.2.2 (c' - 1) (by omega) (by omega)
  have hm1_bond : IsBondedRight true r₀ (c' - 1) := by
    by_contra hnb
    exact hm1_not_u ⟨hm1_cand, hnb⟩
  obtain ⟨e, j0, hbe⟩ := hm1_bond
  have hj0_eq : j0 = 1 := isCand_unique_i true r₀ hbe.2.2.1 hm1_cand
  have hbe' : BondedAt true r₀ (c' - 1) e 1 := hj0_eq ▸ hbe
  have he_ne : e ≠ c' := fun hee => not_cand_and_recv true r₀ c' 1 ⟨hc'u.1, hee ▸ hbe'.2.2.2.1⟩
  have he_gt : c' ≤ e := by have := hbe'.1; omega
  obtain ⟨d0, _, _, hbd0⟩ := natural_match_nested_cand true r₀ hbe' (by omega : c' - 1 ≤ c') he_gt hc'u.1
  exact hc'u.2 ⟨d0, 1, hbd0⟩

lemma tail_ballot_of_unbonded_zero {m : ℕ} (r : Fin (m + 1) → Fin 3)
    (hb : IsBallot true r) (h0 : IsUnbondedI true r 0 1) :
    IsBallot false (tail r) := by
  have hr0 : r 0 = 0 := isBallot_first_zero true r hb (Nat.zero_lt_succ m)
  have hreq : cons0 (tail r) = r := cons0_tail hr0
  have hno : No123 (tail r) := by
    intro k
    by_cases hk : k.val + 1 < m
    · simp only [hk, ↓reduceDIte]
      have hno_r := hb.1 k.succ
      have hk1 : k.succ.val + 1 < m + 1 := by dsimp; omega
      simp only [hk1, ↓reduceDIte] at hno_r
      have hsucc : (⟨k.succ.val + 1, hk1⟩ : Fin (m + 1)) = (⟨k.val + 1, hk⟩ : Fin m).succ :=
        Fin.ext rfl
      rw [hsucc] at hno_r
      exact hno_r
    · simp only [hk, ↓reduceDIte]
  refine ⟨hno, fun q i => ?_⟩
  have hqb : q.val ≤ m := Nat.lt_succ_iff.mp q.isLt
  have hsum := sumRange_cons0 true (tail r) 1 (q.val + 1) le_rfl (by omega) i
  rw [hreq, show q.val + 1 - 1 = q.val by omega, show (1 : ℕ) - 1 = 0 by rfl] at hsum
  simp only [Bool.not_true] at hsum
  rw [← hsum]
  fin_cases i
  · dsimp
    have hcol0 : colVal true r 0 0 = 0 := by
      unfold colVal
      simp [Nat.zero_lt_succ m, hr0, colPar, delta]
    have hadd := sumRange_succ_left true r (Nat.zero_lt_succ q.val) 0
    rw [hcol0, zero_add] at hadd
    rw [← hadd]
    exact hb.2 ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩ 0
  · dsimp
    have hcol1 : colVal true r 0 1 = 1 := by
      unfold colVal
      simp [Nat.zero_lt_succ m, hr0, colPar, delta]
    have hpos : 0 < sumRange true r 0 (q.val + 1) 1 :=
      (isUnbondedI_iff_gt_sum true r hb (Nat.zero_lt_succ m) h0.1).mp h0
        (q.val + 1) (Nat.zero_lt_succ q.val) (Nat.succ_le_succ hqb)
    rw [sumRange_succ_left true r (Nat.zero_lt_succ q.val) 1, hcol1] at hpos
    simp only [Nat.zero_add, Nat.succ_eq_add_one] at hpos
    omega

def sumVals {n : ℕ} (r : Fin n → Fin 3) : ℕ :=
  ∑ k : Fin n, (r k).val

lemma sumVals_le {n : ℕ} (r : Fin n → Fin 3) : sumVals r ≤ 2 * n := by
  unfold sumVals
  have hle : ∀ k : Fin n, (r k).val ≤ 2 := fun k => Nat.lt_succ_iff.mp (r k).isLt
  calc (∑ k : Fin n, (r k).val)
      ≤ ∑ _k : Fin n, 2 := Finset.sum_le_sum fun k _ => hle k
    _ = 2 * n := by simp [Nat.mul_comm]

structure FState {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (c bound : ℕ) : Prop where
  ballot : IsBallot p₀ r
  unb : IsUnbonded p₀ r c
  noBad : HasNextUnbonded p₀ r c →
    ¬ (∃ hc' : fTarget p₀ r c < n, 0 < fTarget p₀ r c ∧
      r ⟨fTarget p₀ r c - 1, by omega⟩ = 0 ∧ r ⟨fTarget p₀ r c, hc'⟩ = 1)
  disallowed : ∀ a d j, a < c → BondedAt p₀ r a d j → d ≤ bound
  lt_target : HasNextUnbonded p₀ r c → bound < fTarget p₀ r c
  cover : ∀ x : ℕ, 0 < x → x ≤ c →
    ∃ a d j, a < x ∧ x ≤ d ∧ d ≤ bound ∧ BondedAt p₀ r a d j

lemma FState_init {m : ℕ} (hm : 0 < m) (u : Fin m → Fin 3) (hu : IsBallot false u) :
    FState true (cons0 u) 0 0 where
  ballot := (cons0_ballot_unbonded u hu).1
  unb := ⟨1, (cons0_ballot_unbonded u hu).2⟩
  noBad := fun hnext => cons0_no_bad hm u hu hnext
  disallowed := fun _ _ _ ha => absurd ha (Nat.not_lt_zero _)
  lt_target := fun hnext =>
    (fTarget_spec true (cons0 u) hnext (cons0_ballot_unbonded u hu).2).1
  cover := fun _ hx0 hxle => absurd (lt_of_lt_of_le hx0 hxle) (Nat.lt_irrefl 0)

lemma FState_c_lt {n : ℕ} {p₀ : Bool} {r : Fin n → Fin 3} {c bound : ℕ}
    (hs : FState p₀ r c bound) (hnext : HasNextUnbonded p₀ r c) :
    c < (fNext p₀ r c).2 := by
  obtain ⟨i, hci⟩ := hs.unb
  have hnb := hs.noBad hnext
  rcases fNext_snd_cases p₀ r hs.ballot hnext hci hnb with heq | ⟨hc1_lt, hc1_bond⟩
  · rw [heq]
    exact (fTarget_spec p₀ r hnext hci).1
  · have hagree := fNext_agree p₀ r hnext
    obtain ⟨_, _, hc1_u, _⟩ := f_welldefined p₀ r hs.ballot hnext hci hnb
    set r₁ := (fNext p₀ r c).1
    set c₁ := (fNext p₀ r c).2
    have hc1_u' : IsUnbondedI p₀ r₁ c₁ (1 - i) := hc1_u
    have hc1_ne : c₁ ≠ c := by
      intro hce
      have hbc : BondedAt p₀ r₁ c (fTarget p₀ r c) i := (f_addedbond p₀ r hs.ballot hnext hci hnb).1
      rw [hce] at hc1_u'
      exact hc1_u'.2 ⟨fTarget p₀ r c, i, hbc⟩
    by_contra hle
    have hc1_lt_c : (fNext p₀ r c).2 < c := lt_of_le_of_ne (not_lt.mp hle) hc1_ne
    obtain ⟨d, j, hbd⟩ := hc1_bond
    have hint := bonded_to_unbonded_interval p₀ r (fNext p₀ r c).1 hagree hbd ⟨1 - i, hc1_u⟩
    have hd_le := hs.disallowed (fNext p₀ r c).2 d j hc1_lt_c hbd
    have hbd_lt := hs.lt_target hnext
    omega

lemma FState_step {n : ℕ} {p₀ : Bool} {r : Fin n → Fin 3} {c bound : ℕ}
    (hs : FState p₀ r c bound) (hnext : HasNextUnbonded p₀ r c) :
    FState p₀ (fNext p₀ r c).1 (fNext p₀ r c).2 (fTarget p₀ r c) := by
  obtain ⟨i, hci⟩ := hs.unb
  have hnb := hs.noBad hnext
  obtain ⟨hr1_ballot, _, hc1_u, hc1_n⟩ := f_welldefined p₀ r hs.ballot hnext hci hnb
  have hagree := fNext_agree p₀ r hnext
  have hbc := (f_addedbond p₀ r hs.ballot hnext hci hnb).1
  have hc1_le : (fNext p₀ r c).2 ≤ fTarget p₀ r c := by
    rcases fNext_snd_cases p₀ r hs.ballot hnext hci hnb with heq | ⟨hlt, _⟩
    · exact heq.le
    · exact hlt.le
  refine ⟨hr1_ballot, ⟨1 - i, hc1_u⟩, ?_, ?_, ?_, ?_⟩
  · intro h1
    exact f_double p₀ r hs.ballot hnext hci hnb h1
  · intro a d j hac1 hba
    by_contra hgt
    have hdc' : fTarget p₀ r c < d := not_le.mp hgt
    have hac : a < c := f_useful p₀ r hs.ballot hnext hci hnb hac1 hdc' hba
    obtain ⟨d0, hc'd0, hbd0⟩ := f_preservation p₀ r hs.ballot hnext hci hnb hac hdc' hba
    have hd0_le := hs.disallowed a d0 j hac hbd0
    have hlt := hs.lt_target hnext
    omega
  · intro h1
    exact f_terminate p₀ r hs.ballot hnext hci hnb h1
  · intro x hx0 hxc1
    by_cases hxc : x ≤ c
    · obtain ⟨a, d, j, hax, hxd, hd_le, hbad⟩ := hs.cover x hx0 hxc
      have hlt_c' : d < fTarget p₀ r c := lt_of_le_of_lt hd_le (hs.lt_target hnext)
      exact ⟨a, d, j, hax, hxd, hlt_c'.le, bondedAt_change_left p₀ r (fNext p₀ r c).1 hagree hlt_c' hbad⟩
    · have hcx : c < x := not_le.mp hxc
      exact ⟨c, fTarget p₀ r c, i, hcx, le_trans hxc1 hc1_le, le_rfl, hbc⟩

lemma f_inverse_of_FState {n : ℕ} {p₀ : Bool} {r : Fin n → Fin 3} {c bound : ℕ}
    (hs : FState p₀ r c bound) (hnext : HasNextUnbonded p₀ r c) :
    HasPrevBond p₀ (fNext p₀ r c).1 (fNext p₀ r c).2 ∧
      gTarget p₀ (fNext p₀ r c).1 (fNext p₀ r c).2 = fTarget p₀ r c ∧
      gNext p₀ (fNext p₀ r c).1 (fNext p₀ r c).2 = (r, c) := by
  obtain ⟨i, hci⟩ := hs.unb
  have hnb := hs.noBad hnext
  have hs1 := FState_step hs hnext
  have hcc1 : c < (fNext p₀ r c).2 := FState_c_lt hs hnext
  set r₁ := (fNext p₀ r c).1
  set c₁ := (fNext p₀ r c).2
  set c' := fTarget p₀ r c
  obtain ⟨_, hc'n, hc'u, _⟩ := fTarget_spec p₀ r hnext hci
  obtain ⟨hr1_ballot, _, hc1_u, hc1_n⟩ := f_welldefined p₀ r hs.ballot hnext hci hnb
  have hbc : BondedAt p₀ r₁ c c' i := (f_addedbond p₀ r hs.ballot hnext hci hnb).1
  have hc1_le_c' : c₁ ≤ c' := by
    rcases fNext_snd_cases p₀ r hs.ballot hnext hci hnb with heq | ⟨hlt, _⟩
    · exact heq.le
    · exact hlt.le
  have hprev : HasPrevBond p₀ r₁ c₁ := ⟨c, c', i, hcc1, hc1_le_c', hbc⟩
  have hgt_eq : gTarget p₀ r₁ c₁ = c' := by
    obtain ⟨_, _, ⟨a, hac1, hba⟩, hc'_max⟩ := gTarget_spec p₀ r₁ hr1_ballot hprev hc1_u
    dsimp only [r₁, c₁] at hac1 hba
    exact le_antisymm (hs1.disallowed a (gTarget p₀ (fNext p₀ r c).1 (fNext p₀ r c).2) (1 - (1 - i)) hac1 hba)
      (hc'_max c c' i hcc1 hc1_le_c' hbc)
  have hr2_eq : (gNext p₀ r₁ c₁).1 = r := by
    have hc'1_n : gTarget p₀ r₁ c₁ < n := hgt_eq ▸ hc'n
    obtain ⟨hv_pos, hr2_def, _⟩ := gNext_spec p₀ r₁ hprev hc'1_n
    have hagree := fNext_agree p₀ r hnext
    have hgt_idx : (⟨gTarget p₀ r₁ c₁, hc'1_n⟩ : Fin n) = ⟨c', hc'n⟩ := Fin.ext hgt_eq
    funext k
    by_cases hkc' : k.val = c'
    · have hk_eq : k = ⟨c', hc'n⟩ := Fin.ext hkc'
      rw [hr2_def, hk_eq]
      have hupd_at : Function.update r₁ ⟨gTarget p₀ r₁ c₁, hc'1_n⟩
          ⟨(r₁ ⟨gTarget p₀ r₁ c₁, hc'1_n⟩).val - 1, by omega⟩ ⟨c', hc'n⟩ =
          ⟨(r₁ ⟨gTarget p₀ r₁ c₁, hc'1_n⟩).val - 1, by omega⟩ := by
        rw [← hgt_idx]
        exact Function.update_self _ _ _
      obtain ⟨hv_lt, hr1_def, _⟩ := fNext_spec p₀ r hnext hci hc'n
      have hr1_at : r₁ ⟨gTarget p₀ r₁ c₁, hc'1_n⟩ = ⟨(r ⟨c', hc'n⟩).val + 1, hv_lt⟩ := by
        rw [hgt_idx]
        change (fNext p₀ r c).1 ⟨c', hc'n⟩ = _
        rw [hr1_def]
        exact Function.update_self _ _ _
      rw [hupd_at]
      apply Fin.ext
      have hr1_val : (r₁ ⟨gTarget p₀ r₁ c₁, hc'1_n⟩).val = (r ⟨c', hc'n⟩).val + 1 := by
        simpa using congrArg Fin.val hr1_at
      dsimp
      rw [hr1_val]
      omega
    · have hne : k ≠ ⟨gTarget p₀ r₁ c₁, hc'1_n⟩ := fun heq => hkc' (by rw [← hgt_eq]; exact congrArg Fin.val heq)
      rw [hr2_def, Function.update_of_ne hne]
      exact hagree k hkc'
  have hc2_eq : (gNext p₀ r₁ c₁).2 = c := by
    have hc'1_n : gTarget p₀ r₁ c₁ < n := hgt_eq ▸ hc'n
    let T := (Finset.range (gTarget p₀ r₁ c₁)).filter
      (fun m => IsBondedRight p₀ r₁ m ∧ IsUnbonded p₀ (gNext p₀ r₁ c₁).1 m)
    have hcT : c ∈ T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨c', i, hbc⟩, ?_⟩
      · rw [hgt_eq]; exact (fTarget_spec p₀ r hnext hci).1
      · rw [hr2_eq]; exact hs.unb
    have hT : T.Nonempty := ⟨c, hcT⟩
    rw [gNext_snd_eq_max p₀ r₁ hprev hc'1_n hT]
    refine le_antisymm ?_ (Finset.le_max' T c hcT)
    have hmax := Finset.mem_filter.mp (Finset.max'_mem T hT)
    have hm_lt : T.max' hT < c' := hgt_eq ▸ Finset.mem_range.mp hmax.1
    have hm_unb : IsUnbonded p₀ r (T.max' hT) := hr2_eq ▸ hmax.2.2
    exact le_of_eq ((f_addedbond p₀ r hs.ballot hnext hci hnb).2 (T.max' hT) hm_lt.ne hm_unb hmax.2.1)
  exact ⟨hprev, hgt_eq, Prod.ext hr2_eq hc2_eq⟩

noncomputable def runF {n : ℕ} (p₀ : Bool) : ℕ → (Fin n → Fin 3) → ℕ → (Fin n → Fin 3) × ℕ
  | 0, r, c => (r, c)
  | fuel + 1, r, c =>
    if HasNextUnbonded p₀ r c then
      let p := fNext p₀ r c
      runF p₀ fuel p.1 p.2
    else (r, c)

noncomputable def runG {n : ℕ} (p₀ : Bool) : ℕ → (Fin n → Fin 3) → ℕ → (Fin n → Fin 3) × ℕ
  | 0, r, c => (r, c)
  | fuel + 1, r, c =>
    if 0 < c ∧ HasPrevBond p₀ r c then
      let p := gNext p₀ r c
      runG p₀ fuel p.1 p.2
    else (r, c)

lemma runG_zero_c {n : ℕ} (p₀ : Bool) (fuel : ℕ) (r : Fin n → Fin 3) :
    runG p₀ fuel r 0 = (r, 0) := by
  cases fuel <;> simp [runG]

lemma runF_noNext {n : ℕ} (p₀ : Bool) (fuel : ℕ) (r : Fin n → Fin 3) (c : ℕ)
    (h : ¬ HasNextUnbonded p₀ r c) :
    runF p₀ fuel r c = (r, c) := by
  cases fuel <;> simp [runF, h]

lemma runF_spec {n : ℕ} (p₀ : Bool) :
    ∀ (k : ℕ) (r : Fin n → Fin 3) (c bound : ℕ),
      FState p₀ r c bound → 2 * n - sumVals r ≤ k →
      ∃ bound', FState p₀ (runF p₀ k r c).1 (runF p₀ k r c).2 bound' ∧
        ¬ HasNextUnbonded p₀ (runF p₀ k r c).1 (runF p₀ k r c).2 := by
  intro k
  induction k with
  | zero =>
    intro r c bound hs hfuel
    simp only [runF]
    refine ⟨bound, hs, ?_⟩
    intro hnext
    have hsum := fNext_sumVals p₀ r hnext
    have hle1 := sumVals_le r
    have hle2 := sumVals_le (fNext p₀ r c).1
    change sumVals (fNext p₀ r c).1 = sumVals r + 1 at hsum
    omega
  | succ k ih =>
    intro r c bound hs hfuel
    by_cases hnext : HasNextUnbonded p₀ r c
    · have hrun : runF p₀ (k + 1) r c = runF p₀ k (fNext p₀ r c).1 (fNext p₀ r c).2 := by
        simp [runF, hnext]
      rw [hrun]
      have hsum := fNext_sumVals p₀ r hnext
      change sumVals (fNext p₀ r c).1 = sumVals r + 1 at hsum
      exact ih (fNext p₀ r c).1 (fNext p₀ r c).2 (fTarget p₀ r c) (FState_step hs hnext) (by omega)
    · rw [runF_noNext p₀ (k + 1) r c hnext]
      exact ⟨bound, hs, hnext⟩

lemma runG_runF_eq {n : ℕ} (p₀ : Bool) :
    ∀ (k : ℕ) (r : Fin n → Fin 3) (c bound : ℕ),
      FState p₀ r c bound →
      ∃ m ≤ k, ∀ F, m ≤ F →
        runG p₀ F (runF p₀ k r c).1 (runF p₀ k r c).2 = runG p₀ (F - m) r c := by
  intro k
  induction k with
  | zero =>
    intro r c bound _
    exact ⟨0, le_rfl, fun F _ => rfl⟩
  | succ k ih =>
    intro r c bound hs
    by_cases hnext : HasNextUnbonded p₀ r c
    · have hrun : runF p₀ (k + 1) r c = runF p₀ k (fNext p₀ r c).1 (fNext p₀ r c).2 := by
        simp [runF, hnext]
      obtain ⟨m1, hm1_le, hih⟩ := ih (fNext p₀ r c).1 (fNext p₀ r c).2 (fTarget p₀ r c) (FState_step hs hnext)
      refine ⟨m1 + 1, Nat.succ_le_succ hm1_le, fun F hF => ?_⟩
      rw [hrun, hih F (by omega)]
      have hF1 : F - m1 = (F - (m1 + 1)) + 1 := by omega
      rw [hF1]
      have hc_lt := FState_c_lt hs hnext
      obtain ⟨hprev, _, hginv⟩ := f_inverse_of_FState hs hnext
      have hpos : 0 < (fNext p₀ r c).2 := by omega
      simp only [runG, hpos, hprev, and_self, ↓reduceIte, hginv]
    · rw [runF_noNext p₀ (k + 1) r c hnext]
      exact ⟨0, Nat.zero_le _, fun F _ => rfl⟩

structure GState {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3) (c : ℕ) : Prop where
  ballot : IsBallot p₀ r
  unb : IsUnbonded p₀ r c
  cover : ∀ x : ℕ, 0 < x → x ≤ c → ∃ a d j, a < x ∧ x ≤ d ∧ BondedAt p₀ r a d j
  g_inv : (h : HasPrevBond p₀ r c) → IsBondedRight p₀ (gNext p₀ r c).1 c ∨ c = gTarget p₀ r c
  no_unb_between : ∀ y j, IsUnbondedI p₀ r c j → (h : HasPrevBond p₀ r c) →
    c < y → y ≤ gTarget p₀ r c → ¬ IsUnbondedI p₀ r y j

lemma GState_step {n : ℕ} {p₀ : Bool} {r : Fin n → Fin 3} {c : ℕ}
    (hs : GState p₀ r c) (h : HasPrevBond p₀ r c) :
    GState p₀ (gNext p₀ r c).1 (gNext p₀ r c).2 := by
  obtain ⟨i, hci⟩ := hs.unb
  obtain ⟨hr1_ballot, _, _, hc1_u, _⟩ := g_welldefined p₀ r hs.ballot h hci
  have hc1_lt_c := g_terminate p₀ r hs.ballot h hci
  have hinv := hs.g_inv h
  refine ⟨hr1_ballot, ⟨1 - i, hc1_u⟩, ?_, ?_, ?_⟩
  · intro x hx0 hxc1
    have hxc : x ≤ c := le_trans hxc1 hc1_lt_c.le
    obtain ⟨a, d, j, hax, hxd, hbad⟩ := hs.cover x hx0 hxc
    have hac1 : a < (gNext p₀ r c).2 := lt_of_lt_of_le hax hxc1
    exact ⟨a, d, j, hax, hxd, g_preservation p₀ r hs.ballot h hci hac1 hbad⟩
  · intro h1
    exact (g_double p₀ r hs.ballot h hci hinv h1).1
  · intro y j hyj h1 hcy hygt
    have hj_eq : j = 1 - i := isUnbondedI_unique_i p₀ (gNext p₀ r c).1 hyj hc1_u
    rw [hj_eq]
    exact (g_double p₀ r hs.ballot h hci hinv h1).2 y hcy hygt

lemma runG_spec {n : ℕ} (p₀ : Bool) :
    ∀ (k : ℕ) (r : Fin n → Fin 3) (c : ℕ),
      GState p₀ r c → c ≤ k →
      GState p₀ (runG p₀ k r c).1 (runG p₀ k r c).2 ∧
        (runG p₀ k r c).2 = 0 := by
  intro k
  induction k with
  | zero =>
    intro r c hs hck
    have hc0 : c = 0 := Nat.le_zero.mp hck
    subst hc0
    simpa [runG] using hs
  | succ k ih =>
    intro r c hs hck
    by_cases hc0 : 0 < c
    · have hprev : HasPrevBond p₀ r c := by
        obtain ⟨a, d, j, hac, hcd, hbad⟩ := hs.cover c hc0 le_rfl
        exact ⟨a, d, j, hac, hcd, hbad⟩
      have hrun : runG p₀ (k + 1) r c = runG p₀ k (gNext p₀ r c).1 (gNext p₀ r c).2 := by
        simp [runG, hc0, hprev]
      rw [hrun]
      obtain ⟨i, hci⟩ := hs.unb
      have hterm := g_terminate p₀ r hs.ballot hprev hci
      exact ih (gNext p₀ r c).1 (gNext p₀ r c).2 (GState_step hs hprev) (by omega)
    · have hc_eq : c = 0 := by omega
      subst hc_eq
      rw [runG_zero_c]
      exact ⟨hs, rfl⟩

lemma runF_runG_eq {n : ℕ} (p₀ : Bool) :
    ∀ (k : ℕ) (r : Fin n → Fin 3) (c : ℕ),
      GState p₀ r c →
      ∃ m ≤ k, ∀ F, m ≤ F →
        runF p₀ F (runG p₀ k r c).1 (runG p₀ k r c).2 = runF p₀ (F - m) r c := by
  intro k
  induction k with
  | zero =>
    intro r c _
    exact ⟨0, le_rfl, fun F _ => rfl⟩
  | succ k ih =>
    intro r c hs
    by_cases hcond : 0 < c ∧ HasPrevBond p₀ r c
    · obtain ⟨hc0, hprev⟩ := hcond
      have hrun : runG p₀ (k + 1) r c = runG p₀ k (gNext p₀ r c).1 (gNext p₀ r c).2 := by
        simp [runG, hc0, hprev]
      obtain ⟨m1, hm1_le, hih⟩ := ih (gNext p₀ r c).1 (gNext p₀ r c).2 (GState_step hs hprev)
      refine ⟨m1 + 1, Nat.succ_le_succ hm1_le, fun F hF => ?_⟩
      rw [hrun, hih F (by omega)]
      have hF1 : F - m1 = (F - (m1 + 1)) + 1 := by omega
      rw [hF1]
      obtain ⟨i, hci⟩ := hs.unb
      obtain ⟨hnext, _, _, hginv⟩ := g_inverse p₀ r hs.ballot hprev hci (hs.g_inv hprev)
      simp only [runF, hnext, ↓reduceIte, hginv]
    · have hrun : runG p₀ (k + 1) r c = (r, c) := by
        simp [runG, hcond]
      rw [hrun]
      exact ⟨0, Nat.zero_le _, fun F _ => rfl⟩

lemma sumRange_tail_of_max_unbonded {n : ℕ} (p₀ : Bool) (r : Fin n → Fin 3)
    (hb : IsBallot p₀ r) {c : ℕ} {a : Fin 2} (hc : IsUnbondedI p₀ r c a)
    (hno : ¬ HasNextUnbonded p₀ r c) :
    sumRange p₀ r c n a = 1 := by
  have hcn : c < n := isUnbonded_lt ⟨a, hc⟩
  have hgt : 0 < sumRange p₀ r c n a :=
    (isUnbondedI_iff_gt_sum p₀ r hb hcn hc.1).mp hc n hcn le_rfl
  have hsplit : sumRange p₀ r c n a = colVal p₀ r c a + sumRange p₀ r (c + 1) n a :=
    sumRange_succ_left p₀ r hcn a
  have hcol : colVal p₀ r c a = 1 := hc.1
  have hge0 : 0 ≤ sumRange p₀ r (c + 1) n a := by omega
  by_contra hne1
  have hpos : 0 < sumRange p₀ r (c + 1) n a := by omega
  have hc1n : c + 1 < n := by
    by_contra hle
    have heq : c + 1 = n := by omega
    rw [heq, sumRange_empty p₀ r le_rfl a] at hpos
    omega
  let S := (Finset.Ico (c + 1) n).filter (fun y => sumRange p₀ r (c + 1) y a ≤ 0)
  have hS : S.Nonempty := ⟨c + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hc1n⟩, by
    rw [sumRange_empty p₀ r le_rfl a]⟩⟩
  let y := S.max' hS
  have hy_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
  have hy_bounds := Finset.mem_Ico.mp hy_mem.1
  have hy_le0 : sumRange p₀ r (c + 1) y a ≤ 0 := hy_mem.2
  have hgt_above : ∀ z, y < z → z ≤ n → 0 < sumRange p₀ r (c + 1) z a := by
    intro z hyz hzn
    by_cases hzn_lt : z < n
    · by_contra hle0
      have hzS : z ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, hzn_lt⟩, not_lt.mp hle0⟩
      have := Finset.le_max' S z hzS
      omega
    · have hze : z = n := by omega
      rwa [hze]
  have hy1_pos : 0 < sumRange p₀ r (c + 1) (y + 1) a := hgt_above (y + 1) (Nat.lt_succ_self y) hy_bounds.2
  have hy1_eq : sumRange p₀ r (c + 1) (y + 1) a = sumRange p₀ r (c + 1) y a + colVal p₀ r y a :=
    sumRange_succ p₀ r hy_bounds.1 a
  have hcol_y_le := (abs_le.mp (colVal_abs_le_one p₀ r y a)).2
  have hy_eq0 : sumRange p₀ r (c + 1) y a = 0 := by omega
  have hy_cand : isCand p₀ r y a := by unfold isCand; omega
  have hy_unb : IsUnbondedI p₀ r y a := by
    refine (isUnbondedI_iff_gt_sum p₀ r hb hy_bounds.2 hy_cand).mpr fun z hyz hzn => ?_
    have hz_pos := hgt_above z hyz hzn
    have hadd := sumRange_add p₀ r hy_bounds.1 hyz.le a
    omega
  exact hno ⟨a, y, hc, by omega, hy_bounds.2, hy_unb⟩

def endVal (p : Bool) (a : Fin 2) : Fin 3 :=
  if p then (if a = 0 then 2 else 1) else (if a = 1 then 2 else 1)

lemma endVal_delta (p : Bool) (a : Fin 2) :
    delta p (endVal p a) a = -1 ∧ 0 ≤ delta p (endVal p a) (1 - a) := by
  fin_cases p <;> fin_cases a <;> decide

noncomputable def psi1 {m : ℕ} (hm : 0 < m) (u : Fin m → Fin 3) (hu : IsBallot false u) :
    Fin (m + 2) → Fin 3 :=
  let r₀ := cons0 u
  let res := runF true (2 * (m + 1) + 1) r₀ 0
  let r_end := res.1
  have h_spec := runF_spec true (2 * (m + 1) + 1) r₀ 0 0 (FState_init hm u hu) (by omega)
  let a := Classical.choose (Classical.choose_spec h_spec).1.unb
  snoc r_end (endVal (colPar true (m + 1)) a)

lemma FState_if_end_last_nz {m : ℕ} :
    ∀ (k : ℕ) (r : Fin (m + 1) → Fin 3) (c bound : ℕ),
      FState true r c bound →
      (c = m → r ⟨m, Nat.lt_succ_self m⟩ ≠ 0) →
      (runF true k r c).2 = m → (runF true k r c).1 ⟨m, Nat.lt_succ_self m⟩ ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro r c bound _ hnz hcm
    simp only [runF] at hcm ⊢
    exact hnz hcm
  | succ k ih =>
    intro r c bound hs hnz hcm
    by_cases hnext : HasNextUnbonded true r c
    · have hrun : runF true (k + 1) r c = runF true k (fNext true r c).1 (fNext true r c).2 := by
        simp [runF, hnext]
      rw [hrun] at hcm ⊢
      obtain ⟨i, hci⟩ := hs.unb
      have hnb := hs.noBad hnext
      have hc'n := (fTarget_spec true r hnext hci).2.1
      have hnz1 : (fNext true r c).2 = m → (fNext true r c).1 ⟨m, Nat.lt_succ_self m⟩ ≠ 0 := by
        intro hc1m
        rcases fNext_snd_cases true r hs.ballot hnext hci hnb with heq | ⟨hlt, _⟩
        · have hc'm : fTarget true r c = m := heq.symm.trans hc1m
          obtain ⟨hv, hr1_def, _⟩ := fNext_spec true r hnext hci hc'n
          have hidx : (⟨fTarget true r c, hc'n⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hc'm
          have hupd : Function.update r ⟨fTarget true r c, hc'n⟩
              ⟨(r ⟨fTarget true r c, hc'n⟩).val + 1, hv⟩ ⟨m, Nat.lt_succ_self m⟩ =
              ⟨(r ⟨fTarget true r c, hc'n⟩).val + 1, hv⟩ := by
            rw [← hidx]
            exact Function.update_self _ _ _
          rw [hr1_def, hupd]
          intro hzero
          have hval := congrArg Fin.val hzero
          dsimp at hval
          omega
        · exfalso
          omega
      exact ih (fNext true r c).1 (fNext true r c).2 (fTarget true r c) (FState_step hs hnext) hnz1 hcm
    · rw [runF_noNext true (k + 1) r c hnext] at hcm ⊢
      exact hnz hcm

lemma psi1_spec {m : ℕ} (hm : 0 < m) (u : Fin m → Fin 3) (hu : IsBallot false u) :
    IsAtomic true (psi1 hm u hu) ∧
      let res := runF true (2 * (m + 1) + 1) (cons0 u) 0
      let r_end := res.1
      let c_end := res.2
      ∃ a : Fin 2, IsUnbondedI true r_end c_end a ∧
        BondedAt true (psi1 hm u hu) c_end (m + 1) a := by
  unfold psi1
  dsimp only
  set r₀ := cons0 u
  set k := 2 * (m + 1) + 1
  set res := runF true k r₀ 0
  set r_end := res.1
  set c_end := res.2
  have h_spec := runF_spec true k r₀ 0 0 (FState_init hm u hu) (by omega)
  obtain ⟨bound', hs_end, hno_next⟩ := h_spec
  let a := Classical.choose hs_end.unb
  have ha_unb : IsUnbondedI true r_end c_end a := Classical.choose_spec hs_end.unb
  set v_end := endVal (colPar true (m + 1)) a
  set R := snoc r_end v_end
  have hc_lt : c_end < m + 1 := isUnbonded_lt ⟨a, ha_unb⟩
  have hno_R : No123 R := by
    intro idx
    by_cases hidx : idx.val + 1 < m + 2
    · simp only [hidx, ↓reduceDIte]
      by_cases hlt_m : idx.val + 1 < m + 1
      · have hno_end := hs_end.ballot.1 ⟨idx.val, by omega⟩
        simp only [hlt_m, ↓reduceDIte] at hno_end
        have hid0 : R idx = r_end ⟨idx.val, by omega⟩ :=
          (congrArg R (Fin.ext rfl : idx = (⟨idx.val, by omega⟩ : Fin (m + 1)).castSucc)).trans
            (snoc_agree r_end v_end _)
        have hid1 : R ⟨idx.val + 1, hidx⟩ = r_end ⟨idx.val + 1, hlt_m⟩ :=
          (congrArg R (Fin.ext rfl : (⟨idx.val + 1, hidx⟩ : Fin (m + 2)) =
            (⟨idx.val + 1, hlt_m⟩ : Fin (m + 1)).castSucc)).trans (snoc_agree r_end v_end _)
        rw [hid0, hid1]
        exact hno_end
      · have hidx_eq : idx.val = m := by omega
        have hid0 : R idx = r_end ⟨m, Nat.lt_succ_self m⟩ :=
          (congrArg R (Fin.ext hidx_eq : idx = (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).castSucc)).trans
            (snoc_agree r_end v_end _)
        have hid1 : R ⟨idx.val + 1, hidx⟩ = v_end :=
          (congrArg R (Fin.ext (by dsimp; omega) :
            (⟨idx.val + 1, hidx⟩ : Fin (m + 2)) = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)).trans
            (snoc_last r_end v_end)
        rw [hid0, hid1]
        rintro ⟨hm0, hv2⟩
        have hcand_m : isCand true r_end m a := by
          unfold isCand colVal
          simp only [Nat.lt_succ_self m, ↓reduceDIte, hm0]
          have hd_end : delta (colPar true (m + 1)) v_end a = -1 := (endVal_delta (colPar true (m + 1)) a).1
          rw [hv2, colPar_succ] at hd_end
          cases hpm : colPar (!true) m
          · rw [hpm] at hd_end
            have hpm2 : colPar true m = true := by simp [colPar] at hpm ⊢; exact hpm
            rw [hpm2]
            generalize a = a' at hd_end ⊢
            fin_cases a' <;> simp_all [delta]
          · rw [hpm] at hd_end
            have hpm2 : colPar true m = false := by simp [colPar] at hpm ⊢; exact hpm
            rw [hpm2]
            generalize a = a' at hd_end ⊢
            fin_cases a' <;> simp_all [delta]
        have hm_unb : IsUnbondedI true r_end m a := by
          refine ⟨hcand_m, ?_⟩
          rintro ⟨d, i', hbd⟩
          have := hbd.1; have := hbd.2.1; omega
        have hc_eq_m : c_end = m := by
          by_contra hne
          exact hno_next ⟨a, m, ha_unb, lt_of_le_of_ne (Nat.lt_succ_iff.mp hc_lt) hne,
            Nat.lt_succ_self m, hm_unb⟩
        have hnz0 : (0 : ℕ) = m → r₀ ⟨m, Nat.lt_succ_self m⟩ ≠ 0 := fun heq => by omega
        exact FState_if_end_last_nz k r₀ 0 0 (FState_init hm u hu) hnz0 hc_eq_m hm0
    · simp only [hidx, ↓reduceDIte]
  have hsum_end := sumRange_tail_of_max_unbonded true r_end hs_end.ballot ha_unb hno_next
  have hR_last : R ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = v_end := snoc_last r_end v_end
  have hcol_last_a : colVal true R (m + 1) a = -1 := by
    unfold colVal
    simp only [Nat.lt_succ_self (m + 1), ↓reduceDIte]
    rw [hR_last]
    exact (endVal_delta (colPar true (m + 1)) a).1
  have hcol_last_other : 0 ≤ colVal true R (m + 1) (1 - a) := by
    unfold colVal
    simp only [Nat.lt_succ_self (m + 1), ↓reduceDIte]
    rw [hR_last]
    exact (endVal_delta (colPar true (m + 1)) a).2
  have hR_ballot : IsBallot true R := by
    refine ⟨hno_R, fun q j => ?_⟩
    by_cases hq_le : q.val ≤ m + 1
    · rw [sumRange_agree_prefix true r_end R (snoc_agree r_end v_end) hq_le j]
      exact hs_end.ballot.2 ⟨q.val, Nat.lt_succ_of_le hq_le⟩ j
    · have hq_eq : q.val = m + 2 := by have := q.isLt; omega
      rw [hq_eq, sumRange_succ true R (Nat.zero_le (m + 1)) j,
        sumRange_agree_prefix true r_end R (snoc_agree r_end v_end) le_rfl j]
      by_cases hja : j = a
      · rw [hja, hcol_last_a]
        have hadd := sumRange_add true r_end (Nat.zero_le c_end) hc_lt.le a
        have h0c := hs_end.ballot.2 ⟨c_end, Nat.lt_succ_of_lt hc_lt⟩ a
        dsimp only [r_end, c_end, res] at h0c hadd hsum_end ⊢
        rw [hsum_end] at hadd
        omega
      · have hj1 : j = 1 - a := fin2_ne_eq hja
        rw [hj1]
        have h0n := hs_end.ballot.2 ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ (1 - a)
        dsimp only [r_end, c_end, res] at h0n hcol_last_other ⊢
        omega
  have hR_bond : BondedAt true R c_end (m + 1) a := by
    refine ⟨hc_lt, Nat.lt_succ_self (m + 1),
      (isCand_agree_prefix true r_end R (snoc_agree r_end v_end) hc_lt a).mpr ha_unb.1, ?_, ?_, ?_⟩
    · unfold isRecv
      exact hcol_last_a
    · rw [sumRange_succ true R hc_lt.le a,
        sumRange_agree_prefix true r_end R (snoc_agree r_end v_end) le_rfl a,
        hsum_end, hcol_last_a]
      ring
    · intro e hce he_lt
      have he_le : e ≤ m + 1 := by omega
      rw [sumRange_succ true R he_le a,
        sumRange_agree_prefix true r_end R (snoc_agree r_end v_end) le_rfl a,
        hcol_last_a]
      have hadd := sumRange_add true r_end hce.le he_le a
      have hpos : 0 < sumRange true r_end c_end e a :=
        (isUnbondedI_iff_gt_sum true r_end hs_end.ballot hc_lt ha_unb.1).mp ha_unb
          e hce he_le
      omega
  have hR_atomic : IsAtomic true R := by
    rw [atomic_crit true R (Nat.zero_lt_succ (m + 1)) hR_ballot]
    intro x hx1 hx_lt
    by_cases hxc : x ≤ c_end
    · obtain ⟨a0, d0, j0, hax, hxd, _, hbad⟩ := hs_end.cover x hx1 hxc
      exact ⟨a0, d0, j0, hax, hxd,
        (bondedAt_agree_prefix true r_end R (snoc_agree r_end v_end) hbad.2.1 j0).mpr hbad⟩
    · have hcx : c_end < x := not_le.mp hxc
      exact ⟨c_end, m + 1, a, hcx, Nat.lt_succ_iff.mp hx_lt, hR_bond⟩
  exact ⟨hR_atomic, a, ha_unb, hR_bond⟩

lemma psi2_target {m : ℕ} (r : Fin (m + 2) → Fin 3) (hr : IsAtomic true r) :
    ∃ c₀ j₀, c₀ < m + 1 ∧ BondedAt true r c₀ (m + 1) j₀ := by
  have hcov := (atomic_crit true r (Nat.zero_lt_succ (m + 1)) hr.2.1).mp hr (m + 1)
    (by omega) (Nat.lt_succ_self (m + 1))
  obtain ⟨c₀, b, j₀, hc0_lt, hmb, hbc0⟩ := hcov
  have hb_eq : b = m + 1 := by have := hbc0.2.1; omega
  subst hb_eq
  exact ⟨c₀, j₀, hc0_lt, hbc0⟩

noncomputable def psi2 {m : ℕ} (r : Fin (m + 2) → Fin 3) (hr : IsAtomic true r) :
    Fin m → Fin 3 :=
  let r_init := init r
  let c₀ := Classical.choose (psi2_target r hr)
  let res := runG true (2 * (m + 1) + 1) r_init c₀
  tail res.1

lemma GState_init {m : ℕ} (r : Fin (m + 2) → Fin 3) (hr : IsAtomic true r) :
    let c₀ := Classical.choose (psi2_target r hr)
    GState true (init r) c₀ ∧ ¬ HasNextUnbonded true (init r) c₀ := by
  set r_init := init r
  have hspec := Classical.choose_spec (psi2_target r hr)
  set c₀ := Classical.choose (psi2_target r hr)
  obtain ⟨j₀, hc0_lt, hbc0⟩ := hspec
  have hballot : IsBallot true r_init := isBallot_agree_prefix true r_init r (init_agree r) hr.2.1
  have hcand0 : isCand true r_init c₀ j₀ :=
    (isCand_agree_prefix true r_init r (init_agree r) hc0_lt j₀).mp hbc0.2.2.1
  have hc0_unb : IsUnbondedI true r_init c₀ j₀ := by
    refine ⟨hcand0, ?_⟩
    rintro ⟨d, i', hbd⟩
    have hbd_r := (bondedAt_agree_prefix true r_init r (init_agree r) hbd.2.1 i').mpr hbd
    have heq_d := (bondedAt_unique_right true r hbc0 hbd_r).1
    have := hbd.2.1
    omega
  have hno_above : ∀ y, c₀ < y → y < m + 1 → ¬ IsUnbondedI true r_init y j₀ := by
    intro y hcy hym1 hy_unb
    have hy_cand_r : isCand true r y j₀ :=
      (isCand_agree_prefix true r_init r (init_agree r) hym1 j₀).mpr hy_unb.1
    obtain ⟨d, _, hd_le, hbd_r⟩ :=
      natural_match_nested_cand true r hbc0 hcy.le (le_of_lt hym1) hy_cand_r
    have hd_ne : d ≠ m + 1 := by
      intro hde
      have hbd_r' : BondedAt true r y (m + 1) j₀ := hde ▸ hbd_r
      have := (bondedAt_unique_left true r hbc0 hbd_r').1
      omega
    have hd_lt : d < m + 1 := lt_of_le_of_ne hd_le hd_ne
    exact hy_unb.2 ⟨d, j₀, (bondedAt_agree_prefix true r_init r (init_agree r) hd_lt j₀).mp hbd_r⟩
  have hcover : ∀ x, 0 < x → x ≤ c₀ → ∃ a d j, a < x ∧ x ≤ d ∧ BondedAt true r_init a d j := by
    intro x hx0 hxc0
    have hxm : x < m + 2 := by omega
    obtain ⟨a, d, j, hax, hxd, hbad⟩ :=
      (atomic_crit true r (Nat.zero_lt_succ (m + 1)) hr.2.1).mp hr x hx0 hxm
    have hd_ne : d ≠ m + 1 := by
      intro hde
      have hbad' : BondedAt true r a (m + 1) j := hde ▸ hbad
      have := (bondedAt_unique_left true r hbc0 hbad').1
      omega
    have hd_lt : d < m + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp hbad.2.1) hd_ne
    exact ⟨a, d, j, hax, hxd, (bondedAt_agree_prefix true r_init r (init_agree r) hd_lt j).mp hbad⟩
  have hno_between : ∀ y j, IsUnbondedI true r_init c₀ j → (h : HasPrevBond true r_init c₀) →
      c₀ < y → y ≤ gTarget true r_init c₀ → ¬ IsUnbondedI true r_init y j := by
    intro y j hyj hprev hcy hygt
    have hj_eq : j = j₀ := isUnbondedI_unique_i true r_init hyj hc0_unb
    have hym1 : y < m + 1 := lt_of_le_of_lt hygt (gTarget_spec true r_init hballot hprev hc0_unb).2.1
    rw [hj_eq]
    exact hno_above y hcy hym1
  have hg_inv : (h : HasPrevBond true r_init c₀) →
      IsBondedRight true (gNext true r_init c₀).1 c₀ ∨ c₀ = gTarget true r_init c₀ := by
    intro hprev
    by_cases heq : c₀ = gTarget true r_init c₀
    · right; exact heq
    · left
      refine g_addedbond true r_init hballot hprev hc0_unb
        (lt_of_le_of_ne (gTarget_spec true r_init hballot hprev hc0_unb).1 heq) ?_
      intro d hcd hdgt
      exact hno_between d j₀ hc0_unb hprev hcd hdgt
  have hno_next : ¬ HasNextUnbonded true r_init c₀ := by
    rintro ⟨j', y, hcj', hcy, hym1, hyu⟩
    have hj_eq : j' = j₀ := isUnbondedI_unique_i true r_init hcj' hc0_unb
    exact hno_above y hcy hym1 (hj_eq ▸ hyu)
  exact ⟨⟨hballot, ⟨j₀, hc0_unb⟩, hcover, hg_inv, hno_between⟩, hno_next⟩

lemma psi2_spec {m : ℕ} (r : Fin (m + 2) → Fin 3) (hr : IsAtomic true r) :
    IsBallot false (psi2 r hr) := by
  unfold psi2
  dsimp only
  set r_init := init r
  set c₀ := Classical.choose (psi2_target r hr)
  have hc0_le : c₀ ≤ 2 * (m + 1) + 1 := by
    obtain ⟨_, hc0_lt, _⟩ := Classical.choose_spec (psi2_target r hr)
    omega
  obtain ⟨hs_fin, hc_fin⟩ := runG_spec true (2 * (m + 1) + 1) r_init c₀ (GState_init r hr).1 hc0_le
  set r_fin := (runG true (2 * (m + 1) + 1) r_init c₀).1
  have hr0 : r_fin 0 = 0 := isBallot_first_zero true r_fin hs_fin.ballot (Nat.zero_lt_succ m)
  obtain ⟨j, hj⟩ := hs_fin.unb
  rw [hc_fin] at hj
  have hj1 : j = 1 := by
    have hcand := hj.1
    unfold isCand colVal at hcand
    simp only [Nat.zero_lt_succ m, ↓reduceDIte] at hcand
    have hr0' : r_fin ⟨0, Nat.zero_lt_succ m⟩ = 0 := hr0
    rw [hr0'] at hcand
    fin_cases j
    · dsimp at hcand; simp [colPar, delta] at hcand
    · rfl
  exact tail_ballot_of_unbonded_zero r_fin hs_fin.ballot (hj1 ▸ hj)

lemma psi2_psi1 {m : ℕ} (hm : 0 < m) (u : Fin m → Fin 3) (hu : IsBallot false u) :
    psi2 (psi1 hm u hu) (psi1_spec hm u hu).1 = u := by
  unfold psi2
  dsimp only
  set R := psi1 hm u hu
  set hR := (psi1_spec hm u hu).1
  obtain ⟨a, ha_unb, hR_bond⟩ := (psi1_spec hm u hu).2
  have hc0_eq : Classical.choose (psi2_target R hR) =
      (runF true (2 * (m + 1) + 1) (cons0 u) 0).2 := by
    obtain ⟨j₀, _, hbc0⟩ := Classical.choose_spec (psi2_target R hR)
    exact (bondedAt_unique_left true R hbc0 hR_bond).1
  have hinit_eq : init R = (runF true (2 * (m + 1) + 1) (cons0 u) 0).1 := by
    unfold R psi1
    dsimp only
    exact init_snoc _ _
  rw [hc0_eq, hinit_eq]
  obtain ⟨k, _, hrun_eq⟩ := runG_runF_eq true (2 * (m + 1) + 1) (cons0 u) 0 0 (FState_init hm u hu)
  rw [hrun_eq (2 * (m + 1) + 1) (by omega), runG_zero_c]
  exact tail_cons0 u

lemma psi1_psi2 {m : ℕ} (hm : 0 < m) (r : Fin (m + 2) → Fin 3) (hr : IsAtomic true r) :
    psi1 hm (psi2 r hr) (psi2_spec r hr) = r := by
  set u := psi2 r hr
  set hu := psi2_spec r hr
  set r_init := init r
  set c₀ := Classical.choose (psi2_target r hr)
  have hc0_spec := Classical.choose_spec (psi2_target r hr)
  have hc0_le : c₀ ≤ 2 * (m + 1) + 1 := by
    obtain ⟨_, hc0_lt, _⟩ := hc0_spec
    omega
  obtain ⟨hs_init, hno_next⟩ := GState_init r hr
  obtain ⟨hs_fin, hc_fin⟩ := runG_spec true (2 * (m + 1) + 1) r_init c₀ hs_init hc0_le
  set r_fin := (runG true (2 * (m + 1) + 1) r_init c₀).1
  have hr0 : r_fin 0 = 0 := isBallot_first_zero true r_fin hs_fin.ballot (Nat.zero_lt_succ m)
  have hcons_eq : cons0 u = r_fin := cons0_tail hr0
  obtain ⟨k, _, hrun_eq⟩ := runF_runG_eq true (2 * (m + 1) + 1) r_init c₀ hs_init
  have hrf_eq : runF true (2 * (m + 1) + 1) (cons0 u) 0 = (r_init, c₀) := by
    rw [hcons_eq, ← hc_fin]
    exact (hrun_eq (2 * (m + 1) + 1) (by omega)).trans (runF_noNext true _ r_init c₀ hno_next)
  unfold psi1
  dsimp only
  have h_spec := runF_spec true (2 * (m + 1) + 1) (cons0 u) 0 0 (FState_init hm u hu) (by omega)
  let a := Classical.choose (Classical.choose_spec h_spec).1.unb
  have ha_unb : IsUnbondedI true (runF true (2 * (m + 1) + 1) (cons0 u) 0).1
      (runF true (2 * (m + 1) + 1) (cons0 u) 0).2 a :=
    Classical.choose_spec (Classical.choose_spec h_spec).1.unb
  rw [hrf_eq] at ha_unb
  obtain ⟨j₀, hc0_lt, hbc0⟩ := hc0_spec
  have hcand0 : isCand true r_init c₀ j₀ :=
    (isCand_agree_prefix true r_init r (init_agree r) hc0_lt j₀).mp hbc0.2.2.1
  have ha_eq : a = j₀ := isCand_unique_i true r_init ha_unb.1 hcand0
  have hv_eq : endVal (colPar true (m + 1)) a = r ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
    apply recv_unique_val (colPar true (m + 1)) a
    · exact (endVal_delta (colPar true (m + 1)) a).1
    · rw [ha_eq]
      have hrecv := hbc0.2.2.2.1
      unfold isRecv colVal at hrecv
      simp only [Nat.lt_succ_self (m + 1), ↓reduceDIte] at hrecv
      exact hrecv
  change snoc (runF true (2 * (m + 1) + 1) (cons0 u) 0).1 (endVal (colPar true (m + 1)) a) = r
  rw [hrf_eq, hv_eq]
  exact snoc_init r

noncomputable def atomicEquivBallot (p₀ : Bool) {m : ℕ} (hm : 0 < m) :
    {r : Fin (m + 2) → Fin 3 // IsAtomic p₀ r} ≃ {u : Fin m → Fin 3 // IsBallot false u} :=
  match p₀ with
  | true =>
    { toFun := fun r => ⟨psi2 r.1 r.2, psi2_spec r.1 r.2⟩
      invFun := fun u => ⟨psi1 hm u.1 u.2, (psi1_spec hm u.1 u.2).1⟩
      left_inv := fun r => Subtype.ext (psi1_psi2 hm r.1 r.2)
      right_inv := fun u => Subtype.ext (psi2_psi1 hm u.1 u.2) }
  | false =>
    (Equiv.subtypeEquivRight fun r => isAtomic_dual true r).trans
      { toFun := fun r => ⟨psi2 r.1 r.2, psi2_spec r.1 r.2⟩
        invFun := fun u => ⟨psi1 hm u.1 u.2, (psi1_spec hm u.1 u.2).1⟩
        left_inv := fun r => Subtype.ext (psi1_psi2 hm r.1 r.2)
        right_inv := fun u => Subtype.ext (psi2_psi1 hm u.1 u.2) }


/-! ### Stage 3c: Atomic Splitting Bijection & Ballot Recurrence -/

noncomputable def ballotCount (n : ℕ) : ℕ :=
  Fintype.card {r : Fin n → Fin 3 // IsBallot false r}

noncomputable def atomicCount (p₀ : Bool) (n : ℕ) : ℕ :=
  Fintype.card {r : Fin n → Fin 3 // IsAtomic p₀ r}

lemma colPar_add (p₀ : Bool) (s k : ℕ) : colPar (colPar p₀ s) k = colPar p₀ (s + k) := by
  unfold colPar
  simp only [Nat.odd_iff]
  rcases Nat.mod_two_eq_zero_or_one s with hs | hs <;>
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
    simp [hs, hk, Nat.add_mod]

lemma sumRange_shift {n s : ℕ} (hs : s ≤ n) (p₀ : Bool) (r : Fin n → Fin 3)
    (v : Fin (n - s) → Fin 3) (hv : ∀ k : Fin (n - s), v k = r ⟨s + k.val, by omega⟩)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n - s) (i : Fin 2) :
    sumRange (colPar p₀ s) v a b i = sumRange p₀ r (s + a) (s + b) i := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    rw [sumRange_empty (colPar p₀ s) v le_rfl i, sumRange_empty p₀ r le_rfl i]
  | succ b ih =>
    by_cases hba : a ≤ b
    · rw [sumRange_succ (colPar p₀ s) v hba i, ih hba (by omega),
        show s + (b + 1) = (s + b) + 1 by omega,
        sumRange_succ p₀ r (by omega : s + a ≤ s + b) i]
      congr 1
      have hb_lt : b < n - s := by omega
      have hsb_lt : s + b < n := by omega
      unfold colVal
      simp only [hb_lt, hsb_lt, ↓reduceDIte, colPar_add, hv ⟨b, hb_lt⟩]
    · have heq : a = b + 1 := by omega
      subst heq
      rw [sumRange_empty (colPar p₀ s) v le_rfl i, sumRange_empty p₀ r le_rfl i]

lemma isBallotFrom_iff_suffix_ballot {n s : ℕ} (hs : s ≤ n) (p₀ : Bool) (r : Fin n → Fin 3)
    (hno_r : No123 r) (v : Fin (n - s) → Fin 3)
    (hv : ∀ k : Fin (n - s), v k = r ⟨s + k.val, by omega⟩) :
    IsBallotFrom p₀ r s ↔ IsBallot (colPar p₀ s) v := by
  have hno_v : No123 v := by
    intro k
    by_cases hk : k.val + 1 < n - s
    · simp only [hk, ↓reduceDIte]
      have hk1 : s + k.val + 1 < n := by omega
      have hno' := hno_r ⟨s + k.val, by omega⟩
      simp only [hk1, ↓reduceDIte] at hno'
      rw [hv k, hv ⟨k.val + 1, hk⟩]
      exact hno'
    · simp only [hk, ↓reduceDIte]
  unfold IsBallotFrom IsBallot
  constructor
  · rintro ⟨_, hsum⟩
    refine ⟨hno_v, fun q i => ?_⟩
    have hqb : q.val ≤ n - s := Nat.lt_succ_iff.mp q.isLt
    rw [sumRange_shift hs p₀ r v hv (Nat.zero_le q.val) hqb i, Nat.add_zero]
    exact hsum (s + q.val) (by omega) (by omega) i
  · rintro ⟨_, hsum⟩
    refine ⟨hno_r, fun q hsq hqn i => ?_⟩
    have hq_le : q - s ≤ n - s := by omega
    have hsum' := hsum ⟨q - s, Nat.lt_succ_of_le hq_le⟩ i
    rw [sumRange_shift hs p₀ r v hv (Nat.zero_le (q - s)) hq_le i,
      Nat.add_zero, show s + (q - s) = q by omega] at hsum'
    exact hsum'

def prefRibbon {n : ℕ} (r : Fin n → Fin 3) (s : ℕ) (hs : s ≤ n) : Fin s → Fin 3 :=
  fun k => r ⟨k.val, lt_of_lt_of_le k.isLt hs⟩

def suffRibbon {n : ℕ} (r : Fin n → Fin 3) (s : ℕ) : Fin (n - s) → Fin 3 :=
  fun k => r ⟨s + k.val, by omega⟩

def appendRibbon {n : ℕ} (s : ℕ) (u : Fin s → Fin 3) (v : Fin (n - s) → Fin 3) :
    Fin n → Fin 3 :=
  fun k => if hk : k.val < s then u ⟨k.val, hk⟩ else v ⟨k.val - s, by omega⟩

lemma pref_isBallot {n : ℕ} {p₀ : Bool} {r : Fin n → Fin 3} (hb : IsBallot p₀ r)
    {s : ℕ} (hs : s ≤ n) : IsBallot p₀ (prefRibbon r s hs) := by
  refine ⟨fun k => ?_, fun q i => ?_⟩
  · by_cases hk : k.val + 1 < s
    · simp only [hk, ↓reduceDIte]
      have hk_n : k.val + 1 < n := lt_of_lt_of_le hk hs
      have hno := hb.1 ⟨k.val, lt_of_lt_of_le k.isLt hs⟩
      simp only [hk_n, ↓reduceDIte] at hno
      exact hno
    · simp only [hk, ↓reduceDIte]
  · have hqb : q.val ≤ s := Nat.lt_succ_iff.mp q.isLt
    have hsum : sumRange p₀ (prefRibbon r s hs) 0 q.val i = sumRange p₀ r 0 q.val i := by
      unfold sumRange
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkq : k < q.val := (Finset.mem_Ico.mp hk).2
      have hks : k < s := lt_of_lt_of_le hkq hqb
      have hkn : k < n := lt_of_lt_of_le hks hs
      unfold colVal prefRibbon
      simp only [hks, hkn, ↓reduceDIte]
    rw [hsum]
    exact hb.2 ⟨q.val, Nat.lt_succ_of_le (le_trans hqb hs)⟩ i

lemma appendRibbon_pref {n s : ℕ} (hs : s ≤ n) (u : Fin s → Fin 3) (v : Fin (n - s) → Fin 3) :
    prefRibbon (appendRibbon s u v) s hs = u := by
  funext k
  unfold prefRibbon appendRibbon
  simp [k.isLt]

lemma appendRibbon_suff {n s : ℕ} (u : Fin s → Fin 3) (v : Fin (n - s) → Fin 3) :
    suffRibbon (appendRibbon s u v) s = v := by
  funext k
  unfold suffRibbon appendRibbon
  have hnot : ¬ (s + k.val < s) := by omega
  simp only [hnot, ↓reduceDIte]
  exact congrArg v (Fin.ext (by dsimp; omega))

lemma appendRibbon_pref_suff {n s : ℕ} (hs : s ≤ n) (r : Fin n → Fin 3) :
    appendRibbon s (prefRibbon r s hs) (suffRibbon r s) = r := by
  funext k
  unfold appendRibbon prefRibbon suffRibbon
  by_cases hk : k.val < s
  · simp only [hk, ↓reduceDIte]
  · simp only [hk, ↓reduceDIte]
    exact congrArg r (Fin.ext (by dsimp; omega))

lemma appendRibbon_ballot {n s : ℕ} (hs : s ≤ n)
    (u : Fin s → Fin 3) (hu : IsBallot false u)
    (v : Fin (n + 1 - s) → Fin 3) (hv : IsBallot (colPar false s) v) :
    IsBallot false (appendRibbon s u v) := by
  have hs1 : s ≤ n + 1 := Nat.le_succ_of_le hs
  have hno : No123 (appendRibbon s u v) := by
    intro k
    by_cases hk : k.val + 1 < n + 1
    · simp only [hk, ↓reduceDIte]
      by_cases hk1 : k.val + 1 < s
      · have hks : k.val < s := by omega
        have hno_u := hu.1 ⟨k.val, hks⟩
        simp only [hk1, ↓reduceDIte] at hno_u
        unfold appendRibbon
        simp only [hks, hk1, ↓reduceDIte]
        exact hno_u
      · by_cases hks : k.val < s
        · have hks1 : k.val + 1 = s := by omega
          have hpos : 0 < n + 1 - s := by omega
          have hv0 : v ⟨0, hpos⟩ = 0 := isBallot_first_zero (colPar false s) v hv hpos
          unfold appendRibbon
          simp only [hks, hk1, ↓reduceDIte]
          have hv_eq : v ⟨k.val + 1 - s, by omega⟩ = 0 :=
            (congrArg v (Fin.ext (by dsimp; omega) :
              (⟨k.val + 1 - s, by omega⟩ : Fin (n + 1 - s)) = ⟨0, hpos⟩)).trans hv0
          rw [hv_eq]
          intro ⟨_, h02⟩
          exact absurd h02 (by decide)
        · have hsub1 : k.val - s + 1 < n + 1 - s := by omega
          have hno_v := hv.1 ⟨k.val - s, by omega⟩
          simp only [hsub1, ↓reduceDIte] at hno_v
          unfold appendRibbon
          simp only [hks, hk1, ↓reduceDIte]
          have hv_eq : v ⟨k.val + 1 - s, by omega⟩ = v ⟨k.val - s + 1, hsub1⟩ :=
            congrArg v (Fin.ext (by dsimp; omega))
          rw [hv_eq]
          exact hno_v
    · simp only [hk, ↓reduceDIte]
  refine ⟨hno, fun q i => ?_⟩
  have hsum_pref : ∀ b, b ≤ s → sumRange false (appendRibbon s u v) 0 b i = sumRange false u 0 b i := by
    intro b hbs
    unfold sumRange
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkb : k < b := (Finset.mem_Ico.mp hk).2
    have hks : k < s := lt_of_lt_of_le hkb hbs
    have hkn : k < n + 1 := lt_of_lt_of_le hks hs1
    unfold colVal appendRibbon
    simp only [hks, hkn, ↓reduceDIte]
  by_cases hqs : q.val ≤ s
  · rw [hsum_pref q.val hqs]
    exact hu.2 ⟨q.val, Nat.lt_succ_of_le hqs⟩ i
  · have hsq : s ≤ q.val := le_of_not_ge hqs
    have hqb : q.val ≤ n + 1 := Nat.lt_succ_iff.mp q.isLt
    rw [← sumRange_add false (appendRibbon s u v) (Nat.zero_le s) hsq i,
      hsum_pref s le_rfl]
    have hshift : sumRange false (appendRibbon s u v) s q.val i =
        sumRange (colPar false s) v 0 (q.val - s) i := by
      have h1 := sumRange_shift hs1 false (appendRibbon s u v) v
        (fun k => (congrFun (appendRibbon_suff u v) k).symm) (Nat.zero_le (q.val - s)) (by omega) i
      have h2 : sumRange false (appendRibbon s u v) (s + 0) (s + (q.val - s)) i =
          sumRange false (appendRibbon s u v) s q.val i := by
        (congr 1; omega)
      exact h2.symm.trans h1.symm
    rw [hshift]
    have h1 := hu.2 ⟨s, Nat.lt_succ_self s⟩ i
    have h2 := hv.2 ⟨q.val - s, by omega⟩ i
    dsimp at h1 h2
    omega

noncomputable def maxBallotSplit {n : ℕ} (r : Fin (n + 1) → Fin 3) (hb : IsBallot false r) : ℕ :=
  let S := (Finset.range (n + 1)).filter (fun s => IsBallotFrom false r s)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n),
    (isBallotFrom_zero false r).mpr hb⟩⟩
  S.max' hS

lemma maxBallotSplit_le {n : ℕ} (r : Fin (n + 1) → Fin 3) (hb : IsBallot false r) :
    maxBallotSplit r hb ≤ n := by
  unfold maxBallotSplit
  dsimp only
  set S := (Finset.range (n + 1)).filter (fun s => IsBallotFrom false r s)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n),
    (isBallotFrom_zero false r).mpr hb⟩⟩
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hS)).1)

lemma maxBallotSplit_spec {n : ℕ} (r : Fin (n + 1) → Fin 3) (hb : IsBallot false r) :
    let s := maxBallotSplit r hb
    s ≤ n ∧ IsBallot false (prefRibbon r s (Nat.le_succ_of_le (maxBallotSplit_le r hb))) ∧
      IsAtomic (colPar false s) (suffRibbon r s) := by
  set s := maxBallotSplit r hb
  have hs_le : s ≤ n := maxBallotSplit_le r hb
  have hs1 : s ≤ n + 1 := Nat.le_succ_of_le hs_le
  let S := (Finset.range (n + 1)).filter (fun t => IsBallotFrom false r t)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n),
    (isBallotFrom_zero false r).mpr hb⟩⟩
  have hs_mem : s ∈ S := Finset.max'_mem S hS
  have hs_from : IsBallotFrom false r s := (Finset.mem_filter.mp hs_mem).2
  refine ⟨hs_le, pref_isBallot hb hs1, ?_⟩
  have hvb : IsBallot (colPar false s) (suffRibbon r s) :=
    (isBallotFrom_iff_suffix_ballot hs1 false r hb.1 (suffRibbon r s) fun _ => rfl).mp hs_from
  refine ⟨by omega, hvb, fun t ht1 htn hfrom => ?_⟩
  have hst : s + t < n + 1 := by omega
  have hfrom_r : IsBallotFrom false r (s + t) := by
    refine ⟨hb.1, fun q hq hqn i => ?_⟩
    have hsum := hfrom.2 (q - s) (by omega) (by omega) i
    rw [sumRange_shift hs1 false r (suffRibbon r s) (fun _ => rfl)
      (by omega : t ≤ q - s) (by omega) i, show s + (q - s) = q by omega] at hsum
    exact hsum
  have hmem : s + t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hst, hfrom_r⟩
  have hle : s + t ≤ s := Finset.le_max' S (s + t) hmem
  omega

lemma maxBallotSplit_append {n s : ℕ} (hs : s ≤ n)
    (u : Fin s → Fin 3) (hu : IsBallot false u)
    (v : Fin (n + 1 - s) → Fin 3) (hv : IsAtomic (colPar false s) v) :
    maxBallotSplit (appendRibbon s u v) (appendRibbon_ballot hs u hu v hv.2.1) = s := by
  unfold maxBallotSplit
  dsimp only
  set r := appendRibbon s u v
  have hr := appendRibbon_ballot hs u hu v hv.2.1
  set S := (Finset.range (n + 1)).filter (fun t => IsBallotFrom false r t)
  have hs1 : s ≤ n + 1 := Nat.le_succ_of_le hs
  have hs_from : IsBallotFrom false r s :=
    (isBallotFrom_iff_suffix_ballot hs1 false r hr.1 v
      fun k => (congrFun (appendRibbon_suff u v) k).symm).mpr hv.2.1
  have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hs), hs_from⟩
  have hS : S.Nonempty := ⟨s, hsS⟩
  refine le_antisymm ?_ (Finset.le_max' S s hsS)
  by_contra hgt
  have hmem := Finset.mem_filter.mp (Finset.max'_mem S hS)
  set t := S.max' hS
  have hst : s < t := not_le.mp hgt
  have htn : t < n + 1 := Finset.mem_range.mp hmem.1
  have hfrom_v : IsBallotFrom (colPar false s) v (t - s) := by
    refine ⟨hv.2.1.1, fun q hq hqn i => ?_⟩
    rw [sumRange_shift hs1 false r v (fun k => (congrFun (appendRibbon_suff u v) k).symm)
      hq (by omega) i, show s + (t - s) = t by omega]
    exact hmem.2.2 (s + q) (by omega) (by omega) i
  exact hv.2.2 (t - s) (by omega) (by omega) hfrom_v

lemma ballot_pair_heq {n s₁ s₂ : ℕ} (hs : s₁ = s₂)
    (u₁ : Fin s₁ → Fin 3) (hu₁ : IsBallot false u₁)
    (v₁ : Fin (n + 1 - s₁) → Fin 3) (hv₁ : IsAtomic (colPar false s₁) v₁)
    (u₂ : Fin s₂ → Fin 3) (hu₂ : IsBallot false u₂)
    (v₂ : Fin (n + 1 - s₂) → Fin 3) (hv₂ : IsAtomic (colPar false s₂) v₂)
    (hu_eq : ∀ (k : Fin s₁) (hk : k.val < s₂), u₁ k = u₂ ⟨k.val, hk⟩)
    (hv_eq : ∀ (k : Fin (n + 1 - s₁)) (hk : k.val < n + 1 - s₂), v₁ k = v₂ ⟨k.val, hk⟩) :
    HEq ((⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩) :
        {u : Fin s₁ → Fin 3 // IsBallot false u} ×
          {v : Fin (n + 1 - s₁) → Fin 3 // IsAtomic (colPar false s₁) v})
      ((⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩) :
        {u : Fin s₂ → Fin 3 // IsBallot false u} ×
          {v : Fin (n + 1 - s₂) → Fin 3 // IsAtomic (colPar false s₂) v}) := by
  subst hs
  refine heq_of_eq (Prod.ext (Subtype.ext (funext fun k => hu_eq k k.isLt))
    (Subtype.ext (funext fun k => hv_eq k k.isLt)))

noncomputable def ballotSplitEquiv (n : ℕ) :
    {r : Fin (n + 1) → Fin 3 // IsBallot false r} ≃
      Σ s : Fin (n + 1),
        {u : Fin s.val → Fin 3 // IsBallot false u} ×
          {v : Fin (n + 1 - s.val) → Fin 3 // IsAtomic (colPar false s.val) v} where
  toFun r :=
    let hsp := maxBallotSplit_spec r.1 r.2
    let s : Fin (n + 1) := ⟨maxBallotSplit r.1 r.2, Nat.lt_succ_of_le hsp.1⟩
    ⟨s, ⟨prefRibbon r.1 s.val (Nat.le_succ_of_le hsp.1), hsp.2.1⟩, ⟨suffRibbon r.1 s.val, hsp.2.2⟩⟩
  invFun p :=
    ⟨appendRibbon p.1.val p.2.1.1 p.2.2.1,
      appendRibbon_ballot (Nat.lt_succ_iff.mp p.1.isLt) p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2.1⟩
  left_inv r := by
    apply Subtype.ext
    exact appendRibbon_pref_suff (Nat.le_succ_of_le (maxBallotSplit_le r.1 r.2)) r.1
  right_inv p := by
    rcases p with ⟨⟨s, hs⟩, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩⟩
    have hs_le : s ≤ n := Nat.lt_succ_iff.mp hs
    have hs_eq : maxBallotSplit (appendRibbon s u v)
        (appendRibbon_ballot hs_le u hu v hv.2.1) = s :=
      maxBallotSplit_append hs_le u hu v hv
    refine Sigma.ext (Fin.ext hs_eq) ?_
    refine ballot_pair_heq hs_eq _ _ _ _ u hu v hv ?_ ?_
    · intro k hk'
      unfold prefRibbon appendRibbon
      simp [hk']
    · intro k hk'
      have h1 : suffRibbon (appendRibbon s u v)
          (maxBallotSplit (appendRibbon s u v) (appendRibbon_ballot hs_le u hu v hv.2.1)) k =
          suffRibbon (appendRibbon s u v) s ⟨k.val, hk'⟩ := by
        unfold suffRibbon
        exact congrArg (appendRibbon s u v) (Fin.ext (by dsimp; omega))
      exact h1.trans (congrFun (appendRibbon_suff u v) ⟨k.val, hk'⟩)

lemma atomicCount_one (p₀ : Bool) : atomicCount p₀ 1 = 1 := by
  unfold atomicCount
  rw [Fintype.card_eq_one_iff]
  have hzero_ballot : IsBallot p₀ (fun _ : Fin 1 => (0 : Fin 3)) := by
    refine ⟨fun k => ?_, fun q i => ?_⟩
    · have hk : ¬ (k.val + 1 < 1) := by have := k.isLt; omega
      simp only [hk, ↓reduceDIte]
    · by_cases hq : q.val = 0
      · rw [hq, sumRange_empty p₀ _ le_rfl i]
      · have hq1 : q.val = 1 := by have := q.isLt; omega
        rw [hq1, sumRange_succ p₀ _ (Nat.zero_le 0) i, sumRange_empty p₀ _ le_rfl i, zero_add]
        unfold colVal
        simp only [Nat.zero_lt_one, ↓reduceDIte]
        cases colPar p₀ 0 <;> fin_cases i <;> decide
  refine ⟨⟨fun _ => 0, Nat.zero_lt_one, hzero_ballot, fun s hs1 hsn => absurd hs1 (by omega)⟩, ?_⟩
  rintro ⟨r, hr⟩
  apply Subtype.ext
  funext k
  have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := k.isLt; omega)
  rw [hk0]
  exact isBallot_first_zero p₀ r hr.2.1 Nat.zero_lt_one

lemma atomicCount_two (p₀ : Bool) : atomicCount p₀ 2 = 0 := by
  unfold atomicCount
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨r, hr⟩ => no_atomic_two p₀ r hr⟩

lemma ribbon_count_zero : ballotCount 0 = 1 := by
  unfold ballotCount
  rw [Fintype.card_eq_one_iff]
  have helim : IsBallot false (Fin.elim0 : Fin 0 → Fin 3) := by
    refine ⟨fun k => Fin.elim0 k, fun q i => ?_⟩
    have hq : q.val = 0 := by have := q.isLt; omega
    rw [hq, sumRange_empty false _ le_rfl i]
  refine ⟨⟨Fin.elim0, helim⟩, fun ⟨r, _⟩ => Subtype.ext (funext fun k => Fin.elim0 k)⟩

lemma ribbon_count_succ (n : ℕ) :
    ballotCount (n + 1) = ballotCount n + ∑ j ∈ Finset.Ico 1 n, ballotCount j * ballotCount (n - 1 - j) := by
  unfold ballotCount
  rw [Fintype.card_congr (ballotSplitEquiv n), Fintype.card_sigma]
  simp only [Fintype.card_prod]
  change (∑ s : Fin (n + 1), ballotCount s.val * atomicCount (colPar false s.val) (n + 1 - s.val)) =
    ballotCount n + ∑ j ∈ Finset.Ico 1 n, ballotCount j * ballotCount (n - 1 - j)
  rw [Fin.sum_univ_eq_sum_range (fun s => ballotCount s * atomicCount (colPar false s) (n + 1 - s)) (n + 1),
    Finset.sum_range_succ, show n + 1 - n = 1 by omega, atomicCount_one, mul_one, add_comm]
  congr 1
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ, show m + 1 + 1 - m = 2 by omega, atomicCount_two, mul_zero, add_zero]
    refine Finset.sum_bij (fun s _ => m - s) ?_ ?_ ?_ ?_
    · intro s hs
      have hsm : s < m := Finset.mem_range.mp hs
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro s1 hs1 s2 hs2 heq
      have h1 := Finset.mem_range.mp hs1
      have h2 := Finset.mem_range.mp hs2
      omega
    · intro j hj
      obtain ⟨hj1, hjm⟩ := Finset.mem_Ico.mp hj
      refine ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro s hs
      have hsm : s < m := Finset.mem_range.mp hs
      have hm_sub : 0 < m - s := by omega
      have hlen : m + 1 + 1 - s = (m - s) + 2 := by omega
      have hat : atomicCount (colPar false s) ((m - s) + 2) = ballotCount (m - s) := by
        unfold atomicCount ballotCount
        exact Fintype.card_congr (atomicEquivBallot (colPar false s) hm_sub)
      rw [hlen, hat, show m + 1 - 1 - (m - s) = s by omega, mul_comm]

end

end PartRibbon

private lemma fib_ncard_eq_ballotCount (n : ℕ) :
    Set.ncard {S : Fin n → ℕ | OMA.S_oeis_a364367.IsFibonaccian 3 n S ∧
        OMA.S_oeis_a364367.IsBallotAdmissible 3 n S} =
      PartRibbon.ballotCount n := by
  have hset : {S : Fin n → ℕ | OMA.S_oeis_a364367.IsFibonaccian 3 n S ∧
        OMA.S_oeis_a364367.IsBallotAdmissible 3 n S} =
      {S : Fin n → ℕ | PartRibbon.IsFibonaccian 3 n S ∧
        PartRibbon.IsBallotAdmissible 3 n S} := rfl
  have e0 : ↥{S : Fin n → ℕ | PartRibbon.IsFibonaccian 3 n S ∧
        PartRibbon.IsBallotAdmissible 3 n S} ≃
      {S : Fin n → ℕ // PartRibbon.IsFibonaccian 3 n S ∧
        PartRibbon.IsBallotAdmissible 3 n S} :=
    Equiv.subtypeEquivRight (fun _ => Iff.rfl)
  rw [hset, ← Nat.card_coe_set_eq,
    Nat.card_congr (e0.trans (PartRibbon.fibBallotEquiv n)),
    Nat.card_eq_fintype_card]
  rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a364367.main := by
  intro n
  rw [fib_ncard_eq_ballotCount n]
  change PartRibbon.ballotCount n = PartMotzkin.A004148 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [PartRibbon.ribbon_count_zero, PartMotzkin.A004148_zero]
    | succ k =>
      rw [PartRibbon.ribbon_count_succ, PartMotzkin.A004148_succ, ih k (Nat.lt_succ_self k)]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := (Finset.mem_Ico.mp hj).2
      rw [ih j (by omega), ih (k - 1 - j) (by omega)]
