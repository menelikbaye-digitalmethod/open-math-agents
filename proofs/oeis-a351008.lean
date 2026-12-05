import OMAStatements.S_oeis_a351008

/-!
Proof. Shift the parts: `y j = w j + (k + 1 - (j+1)/2)` turns the partitions in `strictSet n k`
into antitone tuples `w` of length `2k` with sum `n - k (k+2)`, counted by
`P (2k) = prod_{i < 2k} (1 - x^(i+1))^(-1)`. So `a` has g.f. `Sum_k x^(k(k+2)) P (2k)`, and the
recursion `P (j+1) = P j + x^(j+1) P (j+1)` gives termwise
`x^((k+1)^2) P (2k+2) - x * x^(k^2+2k) P (2k+1) = x^((k+1)(k+3)) P (2k+2)`.
-/

namespace OMA.S_oeis_a351008

open PowerSeries Finset
theorem anti_of_adj {m : ℕ} (f : Fin m → ℕ)
    (h : ∀ i (hi : i + 1 < m), f ⟨i + 1, hi⟩ ≤ f ⟨i, by omega⟩) : Antitone f := by
  suffices H : ∀ d a (ha : a + d < m), f ⟨a + d, ha⟩ ≤ f ⟨a, by omega⟩ by
    intro x y hxy
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    have hxy' : x ≤ y := hxy
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy'
    exact H d x hy
  intro d
  induction d with
  | zero => intro a ha; exact le_refl _
  | succ d ih =>
    intro a ha
    exact (h (a + d) (by omega)).trans (ih a (by omega))

/-- Antitone tuples of length `j` with sum `m`. -/
def Aset (j m : ℕ) : Finset (Fin j → ℕ) :=
  (Finset.Nat.antidiagonalTuple j m).filter fun w => Antitone w

theorem mem_Aset {j m : ℕ} {w : Fin j → ℕ} : w ∈ Aset j m ↔ ∑ i, w i = m ∧ Antitone w := by
  simp [Aset, Finset.Nat.mem_antidiagonalTuple]

theorem card_Aset_succ (j m : ℕ) :
    (Aset (j + 1) m).card = (Aset j m).card +
      (if j + 1 ≤ m then (Aset (j + 1) (m - (j + 1))).card else 0) := by
  rw [← card_filter_add_card_filter_not (s := Aset (j + 1) m) (fun w => w (Fin.last j) = 0)]
  congr 1
  · apply card_nbij' (fun w => Fin.init w) (fun v => Fin.snoc v 0)
    · intro w hw
      simp only [coe_filter, Set.mem_ofPred_eq, mem_Aset] at hw
      obtain ⟨⟨hs, ha⟩, h0⟩ := hw
      simp only [mem_coe, mem_Aset]
      refine ⟨?_, ?_⟩
      · rw [Fin.sum_univ_castSucc, h0, add_zero] at hs
        simpa [Fin.init] using hs
      · intro a b hab
        exact ha (Fin.castSucc_le_castSucc_iff.mpr hab)
    · intro v hv
      simp only [mem_coe, mem_Aset] at hv
      obtain ⟨hs, ha⟩ := hv
      simp only [coe_filter, Set.mem_ofPred_eq, mem_Aset, Fin.snoc_last, and_true]
      refine ⟨?_, ?_⟩
      · rw [Fin.sum_univ_castSucc]; simpa using hs
      · rw [Fin.antitone_iff_succ_le]
        intro i
        by_cases hi : (i : ℕ) + 1 < j
        · have e : i.succ = Fin.castSucc ⟨i + 1, hi⟩ := Fin.ext (by simp)
          rw [e, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact ha (show i ≤ ⟨i + 1, hi⟩ by rw [Fin.le_def]; exact Nat.le_succ _)
        · have e : i.succ = Fin.last j := Fin.ext (by simp; omega)
          rw [e, Fin.snoc_last]; exact Nat.zero_le _
    · intro w hw
      simp only [coe_filter, Set.mem_ofPred_eq] at hw
      have h0 := hw.2
      simp only
      rw [← h0, Fin.snoc_init_self]
    · intro v _
      simp
  · split_ifs with hjm
    · apply card_nbij' (fun w => fun i => w i - 1) (fun v => fun i => v i + 1)
      · intro w hw
        simp only [coe_filter, Set.mem_ofPred_eq, mem_Aset] at hw
        obtain ⟨⟨hs, ha⟩, h0⟩ := hw
        have hpos : ∀ i, 1 ≤ w i := fun i =>
          (Nat.one_le_iff_ne_zero.mpr h0).trans (ha (Fin.le_last i))
        simp only [mem_coe, mem_Aset]
        refine ⟨?_, fun a b hab => Nat.sub_le_sub_right (ha hab) 1⟩
        have : ∑ i, (w i - 1) + ∑ _i : Fin (j + 1), 1 = ∑ i, w i := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hpos i)
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
        omega
      · intro v hv
        simp only [mem_coe, mem_Aset] at hv
        obtain ⟨hs, ha⟩ := hv
        simp only [coe_filter, Set.mem_ofPred_eq, mem_Aset]
        refine ⟨⟨?_, fun a b hab => Nat.add_le_add_right (ha hab) 1⟩, by omega⟩
        rw [sum_add_distrib]
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
      · intro w hw
        simp only [coe_filter, Set.mem_ofPred_eq, mem_Aset] at hw
        obtain ⟨⟨hs, ha⟩, h0⟩ := hw
        funext i
        have := (Nat.one_le_iff_ne_zero.mpr h0).trans (ha (Fin.le_last i))
        simp only
        omega
      · intro v _
        funext i
        simp
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro w hw h0
      rw [mem_Aset] at hw
      obtain ⟨hs, ha⟩ := hw
      have hpos : ∀ i, 1 ≤ w i := fun i =>
        (Nat.one_le_iff_ne_zero.mpr h0).trans (ha (Fin.le_last i))
      have : ∑ _i : Fin (j + 1), 1 ≤ ∑ i, w i := sum_le_sum fun i _ => hpos i
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
      omega

theorem card_Aset_zero (m : ℕ) : (Aset 0 m).card = if m = 0 then 1 else 0 := by
  rcases m with _ | m
  · simp [Aset, Finset.Nat.antidiagonalTuple_zero_zero]
    rw [Finset.filter_singleton, if_pos (show Antitone (![] : Fin 0 → ℕ) from fun a => a.elim0)]
    rfl
  · simp [Aset, Finset.Nat.antidiagonalTuple_zero_succ]

/-- The partial products. -/
noncomputable def P (j : ℕ) : PowerSeries ℚ := ∏ i ∈ range j, (1 - X ^ (i + 1))⁻¹

theorem P_succ (j : ℕ) : P (j + 1) = P j + X ^ (j + 1) * P (j + 1) := by
  have hc : constantCoeff ((1 : PowerSeries ℚ) - X ^ (j + 1)) ≠ 0 := by simp
  have h1 : P (j + 1) * (1 - X ^ (j + 1)) = P j := by
    rw [P, prod_range_succ, mul_assoc, PowerSeries.inv_mul_cancel _ hc, mul_one, P]
  linear_combination h1

theorem coeff_P (j m : ℕ) : coeff m (P j) = ((Aset j m).card : ℚ) := by
  induction j generalizing m with
  | zero =>
    rw [card_Aset_zero, P, prod_range_zero, coeff_one]
    split_ifs <;> simp
  | succ j ih =>
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      rw [P_succ, map_add, coeff_X_pow_mul', card_Aset_succ, ih]
      split_ifs with h
      · rw [ihm (m - (j + 1)) (by omega)]; push_cast; ring
      · simp

theorem mem_strictSet {n k : ℕ} {y : Fin (2 * k) → ℕ} : y ∈ strictSet n k ↔
    ∑ i, y i = n ∧ Antitone y ∧ (∀ j, 0 < y j) ∧
      ∀ j : Fin (2 * k), ∀ h : (j : ℕ) + 1 < 2 * k, Even (j : ℕ) → y j ≠ y ⟨j + 1, h⟩ := by
  simp [strictSet, Finset.Nat.mem_antidiagonalTuple]

theorem sum_shift (k : ℕ) : ∑ j : Fin (2 * k), (k + 1 - ((j : ℕ) + 1) / 2) = k * (k + 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => k + 1 - (j + 1) / 2) (2 * k)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ]
    have : ∑ x ∈ range (2 * k), (k + 1 + 1 - (x + 1) / 2) =
        ∑ x ∈ range (2 * k), ((k + 1 - (x + 1) / 2) + 1) :=
      sum_congr rfl fun x hx => by have := mem_range.mp hx; omega
    rw [this, sum_add_distrib, ih]
    simp only [sum_const, card_range, smul_eq_mul, mul_one]
    have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    ring_nf
    omega

theorem lower_bound {n k : ℕ} {y : Fin (2 * k) → ℕ} (hy : y ∈ strictSet n k) :
    ∀ j : Fin (2 * k), k + 1 - ((j : ℕ) + 1) / 2 ≤ y j := by
  rw [mem_strictSet] at hy
  obtain ⟨_, ha, hpos, hne⟩ := hy
  suffices H : ∀ d j (hj : j < 2 * k), 2 * k = j + 1 + d → k + 1 - (j + 1) / 2 ≤ y ⟨j, hj⟩ by
    intro j
    exact H (2 * k - j - 1) j j.2 (by omega)
  intro d
  induction d with
  | zero =>
    intro j hj he
    have := hpos ⟨j, hj⟩
    omega
  | succ d ih =>
    intro j hj he
    have h1 := ih (j + 1) (by omega) (by omega)
    have h2 : y ⟨j + 1, by omega⟩ ≤ y ⟨j, hj⟩ := ha (Fin.mk_le_mk.mpr (Nat.le_succ j))
    rcases Nat.even_or_odd j with he' | ho
    · have h3 := hne ⟨j, hj⟩ (by simp; omega) he'
      simp only at h3
      obtain ⟨t, rfl⟩ := he'
      omega
    · obtain ⟨t, rfl⟩ := ho
      omega

theorem card_strict (n k : ℕ) (h : k * (k + 2) ≤ n) :
    (strictSet n k).card = (Aset (2 * k) (n - k * (k + 2))).card := by
  apply card_nbij' (fun (y : Fin (2 * k) → ℕ) (j : Fin (2 * k)) => y j - (k + 1 - ((j : ℕ) + 1) / 2))
    (fun (w : Fin (2 * k) → ℕ) (j : Fin (2 * k)) => w j + (k + 1 - ((j : ℕ) + 1) / 2))
  · intro y hy
    have hlb := lower_bound hy
    rw [mem_coe, mem_strictSet] at hy
    obtain ⟨hs, ha, hpos, hne⟩ := hy
    rw [mem_coe, mem_Aset]
    beta_reduce
    refine ⟨?_, ?_⟩
    · have : ∑ j : Fin (2 * k), (y j - (k + 1 - ((j : ℕ) + 1) / 2)) +
          ∑ j : Fin (2 * k), (k + 1 - ((j : ℕ) + 1) / 2) = ∑ j, y j := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => Nat.sub_add_cancel (hlb j)
      rw [sum_shift] at this
      omega
    · apply anti_of_adj
      intro i hi
      have h1 := hlb ⟨i, by omega⟩
      have h2 := hlb ⟨i + 1, hi⟩
      have h3 : y ⟨i + 1, hi⟩ ≤ y ⟨i, by omega⟩ := ha (Fin.mk_le_mk.mpr (Nat.le_succ i))
      simp only at h1 h2 ⊢
      rcases Nat.even_or_odd i with he' | ho
      · have h4 := hne ⟨i, by omega⟩ hi he'
        simp only at h4
        obtain ⟨t, rfl⟩ := he'
        omega
      · obtain ⟨t, rfl⟩ := ho
        omega
  · intro w hw
    rw [mem_coe, mem_Aset] at hw
    obtain ⟨hs, ha⟩ := hw
    rw [mem_coe, mem_strictSet]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sum_add_distrib, sum_shift, hs]
      omega
    · apply anti_of_adj
      intro i hi
      have h3 : w ⟨i + 1, hi⟩ ≤ w ⟨i, by omega⟩ := ha (Fin.mk_le_mk.mpr (Nat.le_succ i))
      simp only
      omega
    · intro j
      have := j.2
      simp only
      omega
    · intro j hj he
      have h3 : w ⟨j + 1, hj⟩ ≤ w j := ha (Fin.mk_le_mk.mpr (Nat.le_succ j))
      simp only
      obtain ⟨t, ht⟩ := he
      omega
  · intro y hy
    have hlb := lower_bound hy
    funext j
    simp only
    exact Nat.sub_add_cancel (hlb j)
  · intro w _
    funext j
    simp

theorem strict_empty (n k : ℕ) (h : n < k * (k + 2)) : (strictSet n k).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro y hy
  have hlb := lower_bound hy
  rw [mem_strictSet] at hy
  have : ∑ j : Fin (2 * k), (k + 1 - ((j : ℕ) + 1) / 2) ≤ ∑ j, y j := sum_le_sum fun j _ => hlb j
  rw [sum_shift, hy.1] at this
  omega

theorem card_coeff (n k : ℕ) : ((strictSet n k).card : ℚ) = coeff n (X ^ (k * (k + 2)) * P (2 * k)) := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [card_strict n k h]
    exact (coeff_P (2 * k) _).symm
  · rw [strict_empty n k (by omega)]
    simp

theorem gf_id (n : ℕ) :
    ∑ k ∈ range (n + 1 + 1), (X : PowerSeries ℚ) ^ (k ^ 2) * P (2 * k) -
      X * ∑ k ∈ range (n + 1), (X : PowerSeries ℚ) ^ (k ^ 2 + 2 * k) * P (2 * k + 1) =
    ∑ k ∈ range (n + 1 + 1), (X : PowerSeries ℚ) ^ (k * (k + 2)) * P (2 * k) := by
  rw [sum_range_succ', sum_range_succ' (fun k => (X : PowerSeries ℚ) ^ (k * (k + 2)) * P (2 * k)),
    mul_sum]
  have T : ∀ k ∈ range (n + 1),
      (X : PowerSeries ℚ) ^ ((k + 1) ^ 2) * P (2 * (k + 1)) -
        X * ((X : PowerSeries ℚ) ^ (k ^ 2 + 2 * k) * P (2 * k + 1)) =
      (X : PowerSeries ℚ) ^ ((k + 1) * (k + 1 + 2)) * P (2 * (k + 1)) := by
    intro k _
    have hP := P_succ (2 * k + 1)
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring] at hP
    rw [show (k + 1) ^ 2 = (k ^ 2 + 2 * k) + 1 by ring,
      show (k + 1) * (k + 1 + 2) = (k ^ 2 + 2 * k) + 1 + (2 * (k + 1)) by ring, pow_add, pow_add,
      pow_one, show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
    conv_lhs => rw [hP]
    ring
  rw [show ∀ (A B C : PowerSeries ℚ), A + B - C = (A - C) + B by intros; ring, ← sum_sub_distrib,
    sum_congr rfl T]
  simp

theorem solution_main : ∀ n : ℕ, (a (n + 1) : ℚ) = A122129 (n + 1) - A122130 n := by
  intro n
  have e1 : A122129 (n + 1) = coeff (n + 1) (∑ k ∈ range (n + 1 + 1),
      (X : PowerSeries ℚ) ^ (k ^ 2) * P (2 * k)) := rfl
  have e2 : A122130 n = coeff (n + 1) (X * ∑ k ∈ range (n + 1),
      (X : PowerSeries ℚ) ^ (k ^ 2 + 2 * k) * P (2 * k + 1)) := by
    rw [coeff_succ_X_mul]; rfl
  rw [e1, e2, ← map_sub, gf_id, a, Nat.cast_sum, map_sum]
  exact sum_congr rfl fun k _ => card_coeff (n + 1) k

end OMA.S_oeis_a351008

theorem OMA.solution : type_of% @OMA.S_oeis_a351008.main := OMA.S_oeis_a351008.solution_main
