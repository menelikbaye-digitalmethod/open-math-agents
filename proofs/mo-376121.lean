import OMAStatements.S_mo_376121


namespace Mo376121Proof

open Finset Set Matrix OMA.S_mo_376121
open scoped BigOperators

theorem sum_column_weights {n r : ℕ} (hr : 0 < r) (hrn : r < n) (z : Fin n → ℝ)
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (hzsum : ∑ i, z i = (r : ℝ)) :
    ∃ x : Column n r → ℝ, (∀ s, 0 ≤ x s) ∧ (∑ s, x s) = 1 ∧
      ∀ i, (∑ s, if i ∈ s.val then x s else 0) = z i := by
  classical
  let U : Finset (Fin n) := univ.image (Fin.castLE hrn.le : Fin r → Fin n)
  have hU : U.card = r := by
    unfold U
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hrn.le), card_univ,
      Fintype.card_fin]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hnr : (0 : ℝ) < (n : ℝ) - r := by
    exact sub_pos.mpr (by exact_mod_cast hrn)
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun k i => if k ∈ U then z i / r else (1 - z i) / ((n : ℝ) - r)
  have hM : M ∈ doublyStochastic ℝ (Fin n) := by
    apply mem_doublyStochastic_iff_sum.mpr
    refine ⟨?_, ?_, ?_⟩
    · intro k i
      change 0 ≤ if k ∈ U then z i / r else (1 - z i) / ((n : ℝ) - r)
      split
      · exact div_nonneg (hz0 i) hr'.le
      · exact div_nonneg (sub_nonneg.mpr (hz1 i)) hnr.le
    · intro k
      by_cases hk : k ∈ U
      · simp [M, hk, ← sum_div, hzsum, hr'.ne']
      · simp only [M, of_apply, hk, if_false, ← sum_div, sum_sub_distrib, hzsum, sum_const,
          card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact div_self hnr.ne'
    · intro i
      rw [← sum_add_sum_compl U]
      simp only [M, of_apply]
      have hi : ∑ k ∈ U, (if k ∈ U then z i / r else (1 - z i) / ((n : ℝ) - r)) =
          (r : ℝ) * (z i / r) := by
        calc
          _ = ∑ _ ∈ U, z i / r := sum_congr rfl (fun k hk => if_pos hk)
          _ = _ := by simp [hU]
      have hic : ∑ k ∈ Uᶜ, (if k ∈ U then z i / r else (1 - z i) / ((n : ℝ) - r)) =
          ((n : ℝ) - r) * ((1 - z i) / ((n : ℝ) - r)) := by
        calc
          _ = ∑ _ ∈ Uᶜ, (1 - z i) / ((n : ℝ) - r) :=
            sum_congr rfl (fun k hk => if_neg (mem_compl.mp hk))
          _ = _ := by simp [card_compl, hU, Nat.cast_sub hrn.le]
      rw [hi, hic]
      field_simp [hr'.ne', hnr.ne'] <;> ring
  obtain ⟨w, hw, hws, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  let col (p : Equiv.Perm (Fin n)) : Column n r :=
    ⟨U.image p, (Finset.card_image_of_injective _ p.injective).trans hU⟩
  let x (s : Column n r) : ℝ := ∑ p ∈ univ.filter (fun p => col p = s), w p
  refine ⟨x, fun s => sum_nonneg (fun p _ => hw p), ?_, ?_⟩
  · dsimp [x]
    rw [Finset.sum_fiberwise univ col w, hws]
  · intro i
    calc
      (∑ s, if i ∈ s.val then x s else 0) =
          ∑ p, if i ∈ (col p).val then w p else 0 := by
        rw [← Finset.sum_fiberwise univ col (fun p => if i ∈ (col p).val then w p else 0)]
        refine sum_congr rfl fun s _ => ?_
        by_cases hi : i ∈ s.val
        · rw [if_pos hi]
          exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2, if_pos hi]
        · rw [if_neg hi]
          symm
          apply sum_eq_zero
          intro p hp
          rw [(mem_filter.mp hp).2, if_neg hi]
      _ = ∑ k ∈ U, ∑ p, w p * p.permMatrix ℝ k i := by
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
          Option.mem_def, Option.some.injEq, mul_ite, mul_one, mul_zero]
        change (if i ∈ U.image p then w p else 0) = _
        rw [← sum_image (f := fun j => if j = i then w p else 0)
          (fun _ _ _ _ h => p.injective h)]
        simp
      _ = ∑ k ∈ U, M k i := by
        refine sum_congr rfl fun k _ => ?_
        have h := congrFun (congrFun hwM k) i
        simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
      _ = z i := by
        calc
          _ = ∑ _ ∈ U, z i / r :=
            sum_congr rfl fun k hk => if_pos hk
          _ = _ := by
            simp only [sum_const, hU, nsmul_eq_mul]
            rw [← mul_div_assoc, mul_div_cancel_left₀ _ hr'.ne']

theorem objective_le_bound {n r : ℕ} {b : Fin n → ℝ} {t : ℝ} (ht : t ∈ ObjectiveValues r b)
    (S : Finset (Fin n)) (hS : S.card < r) : t ≤ CutBound r b S := by
  classical
  obtain ⟨x, hx, hb, rfl⟩ := ht
  apply (le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hS))).mpr
  calc
    (∑ s, x s) * ((r : ℝ) - S.card) ≤
        ∑ s, ((s.val \ S).card : ℝ) * x s := by
      rw [sum_mul]
      refine sum_le_sum fun s _ => ?_
      have hc := card_le_card_sdiff_add_card (s := s.val) (t := S)
      rw [s.property] at hc
      have hc' : (r : ℝ) ≤ ((s.val \ S).card : ℝ) + S.card := by exact_mod_cast hc
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (hx s)
    _ = ∑ i ∈ Sᶜ, ∑ s, if i ∈ s.val then x s else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [← sum_filter]
      have hf : Sᶜ.filter (fun i => i ∈ s.val) = s.val \ S := by
        ext i
        simp [and_comm]
      rw [hf]
      simp
    _ ≤ ∑ i ∈ Sᶜ, b i := sum_le_sum fun i _ => hb i

theorem capacity_ge {n r : ℕ} (b : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ i, 0 ≤ b i)
    (hcut : ∀ S : Finset (Fin n), S.card < r → t ≤ CutBound r b S) :
    (r : ℝ) * t ≤ ∑ i, min (b i) t := by
  classical
  let S := univ.filter (fun i => t ≤ b i)
  have hS (i : Fin n) : i ∈ S ↔ t ≤ b i := by simp [S]
  rw [← sum_add_sum_compl S]
  have hleft : ∑ i ∈ S, min (b i) t = (S.card : ℝ) * t := by
    calc
      _ = ∑ _ ∈ S, t := sum_congr rfl fun i hi => min_eq_right ((hS i).mp hi)
      _ = _ := by simp
  have hright : ∑ i ∈ Sᶜ, min (b i) t = ∑ i ∈ Sᶜ, b i := by
    refine sum_congr rfl fun i hi => min_eq_left ?_
    exact le_of_not_ge (fun h => mem_compl.mp hi ((hS i).mpr h))
  rw [hleft, hright]
  by_cases hc : S.card < r
  · have hd : 0 < (r : ℝ) - S.card := sub_pos.mpr (by exact_mod_cast hc)
    have hh := (le_div_iff₀ hd).mp (hcut S hc)
    linarith
  · have hh : (r : ℝ) ≤ S.card := by exact_mod_cast le_of_not_gt hc
    exact (mul_le_mul_of_nonneg_right hh ht).trans (le_add_of_nonneg_right
      (sum_nonneg fun i _ => hb i))

theorem feasible_optimum {n r : ℕ} (hr : 0 < r) (hrn : r < n) (b : Fin n → ℝ)
    (hb : ∀ i, 0 < b i) {t : ℝ} (ht : 0 < t)
    (hcut : ∀ S : Finset (Fin n), S.card < r → t ≤ CutBound r b S) :
    t ∈ ObjectiveValues r b := by
  let c := ∑ i, min (b i) t
  have hrt : 0 < (r : ℝ) * t := mul_pos (by exact_mod_cast hr) ht
  have hc : (r : ℝ) * t ≤ c := capacity_ge b ht.le (fun i => (hb i).le) hcut
  have hcpos : 0 < c := hrt.trans_le hc
  let z (i : Fin n) : ℝ := min (b i) t * (r : ℝ) / c
  have hz0 (i : Fin n) : 0 ≤ z i :=
    div_nonneg (mul_nonneg (le_min (hb i).le ht.le) (by positivity)) hcpos.le
  have hz1 (i : Fin n) : z i ≤ 1 := by
    apply (div_le_iff₀ hcpos).mpr
    calc
      min (b i) t * (r : ℝ) ≤ t * r :=
        mul_le_mul_of_nonneg_right (min_le_right (b i) t) (by positivity)
      _ = (r : ℝ) * t := mul_comm _ _
      _ ≤ 1 * c := by simpa using hc
  have hzsum : ∑ i, z i = (r : ℝ) := by
    simp only [z, ← sum_div, ← sum_mul]
    change c * (r : ℝ) / c = _
    field_simp [hcpos.ne']
  obtain ⟨x, hx, hxs, hrows⟩ := sum_column_weights hr hrn z hz0 hz1 hzsum
  refine ⟨fun s => t * x s, fun s => mul_nonneg ht.le (hx s), ?_, ?_⟩
  · intro i
    have heq : (∑ s, if i ∈ s.val then t * x s else 0) = t * z i := by
      rw [← hrows i, mul_sum]
      exact sum_congr rfl fun s _ => by split <;> simp_all
    rw [heq]
    apply (le_trans ?_ (min_le_left (b i) t))
    unfold z
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hcpos).mpr
    calc
      t * (min (b i) t * (r : ℝ)) = min (b i) t * ((r : ℝ) * t) := by ring
      _ ≤ min (b i) t * c := mul_le_mul_of_nonneg_left hc (le_min (hb i).le ht.le)
  · rw [← mul_sum, hxs, mul_one]

end Mo376121Proof

open Finset Set OMA.S_mo_376121 Mo376121Proof
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_376121.main := by
  classical
  intro n r hrn b hb
  constructor
  · rintro rfl ⟨u, hu⟩
    have hx (a : ℝ) (ha : 0 ≤ a) : a ∈ ObjectiveValues 0 b := by
      let : Unique (Column n 0) :=
        ⟨⟨⟨∅, rfl⟩⟩, fun s => Subtype.ext (card_eq_zero.mp s.property)⟩
      refine ⟨fun _ => a, fun _ => ha, ?_, ?_⟩
      · intro i
        have hempty (s : Column n 0) : s.val = ∅ := card_eq_zero.mp s.property
        simp [hempty, (hb i).le]
      · simp
    have hbad := hu (hx (max (u + 1) 0) (le_max_right _ _))
    exact (not_lt_of_ge hbad) ((lt_add_one u).trans_le (le_max_left _ _))
  · intro hr
    let : Nonempty {S : Finset (Fin n) // S.card < r} := ⟨⟨∅, by simpa using hr⟩⟩
    obtain ⟨S, _, hmin⟩ := exists_min_image univ
      (fun S : {S : Finset (Fin n) // S.card < r} => CutBound r b S.val) univ_nonempty
    let t := CutBound r b S.val
    have hcut (T : Finset (Fin n)) (hT : T.card < r) : t ≤ CutBound r b T :=
      hmin ⟨T, hT⟩ (mem_univ _)
    have ht : 0 < t := by
      have hcard : S.val.card < n := S.property.trans hrn
      have hne : S.valᶜ.Nonempty := by
        rw [← card_pos, card_compl, Fintype.card_fin]
        exact Nat.sub_pos_of_lt hcard
      apply div_pos (sum_pos (fun i _ => hb i) hne)
      exact sub_pos.mpr (by exact_mod_cast S.property)
    refine ⟨t, ⟨⟨S, rfl⟩, ?_⟩, ⟨feasible_optimum hr hrn b hb ht hcut, ?_⟩⟩
    · rintro _ ⟨T, rfl⟩
      exact hcut T.val T.property
    · intro u hu
      exact objective_le_bound hu S.val S.property
