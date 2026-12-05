import OMAStatements.S_mo_139559

open Function Finset
open scoped BigOperators ENNReal

namespace OMA.X_mo_139559

open OMA.S_mo_139559

open scoped Classical in
theorem expected_injectivity {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    (𝔼 f : A → B, (if Function.Injective f then 1 else 0 : ℝ)) =
      ((Fintype.card B).descFactorial (Fintype.card A) : ℝ) /
        (Fintype.card B : ℝ) ^ Fintype.card A := by
  classical
  let e : {f : A → B // Function.Injective f} ≃ (A ↪ B) :=
    { toFun := fun f => ⟨f.val, f.property⟩
      invFun := fun f => ⟨f, f.injective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc :
      (univ.filter (fun f : A → B => Function.Injective f)).card =
        (Fintype.card B).descFactorial (Fintype.card A) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_embedding_eq]
  rw [Finset.expect, Finset.card_univ, Fintype.card_fun, Finset.sum_boole, hc]
  simp [NNRat.smul_def, div_eq_mul_inv, mul_comm]

open scoped Classical in
theorem expected_injectivity_on {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (s : Finset A) :
    (𝔼 f : A → A, (if Set.InjOn f (s : Set A) then 1 else 0 : ℝ)) =
      ((Fintype.card A).descFactorial s.card : ℝ) /
        (Fintype.card A : ℝ) ^ s.card := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun a : A => a ∈ s) (fun _ => A)
  let : Nonempty ({a : A // a ∉ s} → A) := ⟨fun _ => Classical.choice ‹Nonempty A›⟩
  calc
    _ = 𝔼 f : (s → A) × ({a : A // a ∉ s} → A),
        (if Function.Injective f.1 then 1 else 0 : ℝ) := by
      apply Fintype.expect_equiv e
      intro f
      have hi : Set.InjOn f (s : Set A) ↔ Function.Injective (e f).1 := by
        constructor
        · intro h x y hxy
          exact Subtype.ext (h x.property y.property hxy)
        · intro h x hx y hy hxy
          have hsub : (⟨x, hx⟩ : s) = ⟨y, hy⟩ := h hxy
          exact congrArg Subtype.val hsub
      simp only [hi]
    _ = 𝔼 f : s → A, (if Function.Injective f then 1 else 0 : ℝ) := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      apply Finset.expect_congr rfl
      intro f _
      exact Fintype.expect_const (if Function.Injective f then (1 : ℝ) else 0)
    _ = _ := by simpa using (expected_injectivity (A := s) (B := A))

theorem product_collision_bound {I : Type*} (s : Finset I) (x : I → ℝ)
    (h : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    (1 + ∑ i ∈ s, x i) * (∏ i ∈ s, (1 - x i)) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hxs (i) (hi : i ∈ s) := h i (Finset.mem_insert_of_mem hi)
    have hxa := h a (Finset.mem_insert_self a s)
    have hs : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg (fun i hi => (hxs i hi).1)
    have hp : 0 ≤ ∏ i ∈ s, (1 - x i) := Finset.prod_nonneg (fun i hi => sub_nonneg.mpr (hxs i hi).2)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    calc
      _ = ((1 + (x a + ∑ i ∈ s, x i)) * (1 - x a)) * (∏ i ∈ s, (1 - x i)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (by
        nlinarith [sq_nonneg (x a), mul_nonneg hxa.1 hs]) hp).trans (ih hxs)

theorem sum_range_real (r : ℕ) :
    (∑ i ∈ Finset.range r, (i : ℝ)) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem no_collision_bound (m r : ℕ) (hm : 0 < m) (hrm : r ≤ m) :
    (1 + (r : ℝ) * ((r : ℝ) - 1) / (2 * m)) *
        ((m.descFactorial r : ℝ) / (m : ℝ) ^ r) ≤ 1 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h := product_collision_bound (Finset.range r) (fun j => (j : ℝ) / (m : ℝ))
    (fun j hj => ⟨by positivity,
      (div_le_one (by positivity : (0 : ℝ) < m)).mpr (by
        exact_mod_cast (Finset.mem_range.mp hj).le.trans hrm)⟩)
  have hprod : (∏ j ∈ Finset.range r, (1 - (j : ℝ) / (m : ℝ))) =
      (m.descFactorial r : ℝ) / (m : ℝ) ^ r := by
    calc
      _ = ∏ j ∈ Finset.range r, (↑(m - j) : ℝ) / (m : ℝ) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hrm), sub_div, div_self hm']
      _ = _ := by simp [Finset.prod_div_distrib, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hsum : (∑ j ∈ Finset.range r, (j : ℝ) / (m : ℝ)) =
      (r : ℝ) * ((r : ℝ) - 1) / (2 * m) := by
    calc
      _ = (∑ j ∈ Finset.range r, (j : ℝ)) / (m : ℝ) := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
      _ = _ := by rw [sum_range_real]; ring
  rw [hsum, hprod] at h
  exact h

noncomputable def potential (m r : ℕ) : ℝ :=
  r + 2 * (m : ℝ) * (1 - 1 / (r : ℝ))

theorem potential_nonneg (m : ℕ) {r : ℕ} (hr : 0 < r) : 0 ≤ potential m r := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hv : 0 ≤ (1 : ℝ) - 1 / r := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hr')
  unfold potential
  positivity

theorem potential_monotone (m : ℕ) {r s : ℕ} (hr : 0 < r) (hrs : r ≤ s) :
    potential m r ≤ potential m s := by
  have h1 : (r : ℝ) ≤ s := by exact_mod_cast hrs
  have h2 : (1 : ℝ) / s ≤ 1 / r := one_div_le_one_div_of_le (by positivity) h1
  unfold potential
  gcongr

theorem potential_gap (m r : ℕ) (hr : 1 < r) :
    potential m r - potential m (r - 1) =
      1 + 2 * (m : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)) := by
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr
  have h1 : (r : ℝ) ≠ 0 := by positivity
  have h2 : (r : ℝ) - 1 ≠ 0 := by linarith
  unfold potential
  rw [Nat.cast_sub hr.le, Nat.cast_one]
  field_simp
  ring

theorem average_drop {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] (s : Finset A)
    (hs : s.Nonempty) :
    (𝔼 f : A → A, potential (Fintype.card A) (s.image f).card) ≤
      potential (Fintype.card A) s.card - (if 1 < s.card then 1 else 0) := by
  classical
  let m := Fintype.card A
  let r := s.card
  have hr : 0 < r := Finset.card_pos.mpr hs
  have hrm : r ≤ m := Finset.card_le_univ s
  have hm : 0 < m := Fintype.card_pos
  change (𝔼 f : A → A, potential m (s.image f).card) ≤
    potential m r - (if 1 < r then 1 else 0)
  have hpos (f : A → A) : 0 < (s.image f).card := Finset.card_pos.mpr (hs.image f)
  by_cases hgt : 1 < r
  · let d := (r : ℝ) * ((r : ℝ) - 1) / (2 * (m : ℝ))
    have hd : 0 < d := by
      have hr' : (1 : ℝ) < r := by exact_mod_cast hgt
      dsimp [d]
      positivity
    let g := 1 + 1 / d
    have hgap : potential m r - potential m (r - 1) = g := by
      rw [potential_gap m r hgt]
      dsimp only [g, d]
      rw [one_div_div]
    let p : ℝ := (m.descFactorial r : ℝ) / (m : ℝ) ^ r
    have hp : (1 + d) * p ≤ 1 := no_collision_bound m r hm hrm
    have hgp : 1 ≤ g * (1 - p) := by
      have hg : g = (1 + d) / d := by
        dsimp only [g]
        rw [add_div, div_self hd.ne', add_comm]
      rw [hg, div_mul_eq_mul_div, le_div_iff₀ hd]
      nlinarith [hp]
    have hpoint (f : A → A) :
        potential m (s.image f).card ≤
          potential m r - g * (1 - (if Set.InjOn f (s : Set A) then 1 else 0)) := by
      by_cases hf : Set.InjOn f (s : Set A)
      · simp only [hf, if_true, sub_self, mul_zero, sub_zero]
        exact potential_monotone m (hpos f) Finset.card_image_le
      · have hlt : (s.image f).card < r := lt_of_le_of_ne Finset.card_image_le
          (fun h => hf (Finset.card_image_iff.mp h))
        simp only [hf, if_false, sub_zero, mul_one, ← hgap, sub_sub_cancel]
        exact potential_monotone m (hpos f) (by omega)
    have havg := Finset.expect_le_expect (s := (Finset.univ : Finset (A → A))) (fun f _ => hpoint f)
    have hmean :
        (𝔼 f : A → A, (potential m r - g * (1 - (if Set.InjOn f (s : Set A) then 1 else 0)))) =
          potential m r - g * (1 - p) := by
      simp only [Finset.expect_sub_distrib, Fintype.expect_const]
      change potential m r - (𝔼 f : A → A, g • (1 - (if Set.InjOn f (s : Set A) then 1 else 0))) =
        potential m r - g • (1 - p)
      rw [← Finset.smul_expect, Finset.expect_sub_distrib, Fintype.expect_const, expected_injectivity_on]
    rw [hmean] at havg
    simpa only [hgt, if_true] using havg.trans (sub_le_sub_left hgp _)
  · have havg := Finset.expect_le_expect (s := (Finset.univ : Finset (A → A)))
        (fun f _ => potential_monotone m (hpos f) (Finset.card_image_le (s := s) (f := f)))
    simpa only [Fintype.expect_const, hgt, if_false, sub_zero] using havg

theorem average_history_succ {A : Type*} [Fintype A] [DecidableEq A] {t : ℕ}
    (f : (A → A) → (Fin t → A → A) → ℝ) :
    (𝔼 maps : Fin (t + 1) → A → A, f (maps 0) (Fin.tail maps)) =
      𝔼 remaining : Fin t → A → A, 𝔼 earliest : A → A, f earliest remaining := by
  classical
  let e : (Fin (t + 1) → A → A) ≃ (Fin t → A → A) × (A → A) :=
    ((Fin.consEquiv (fun _ : Fin (t + 1) => A → A)).symm).trans (Equiv.prodComm _ _)
  calc
    _ = 𝔼 p : (Fin t → A → A) × (A → A), f p.2 p.1 :=
      Fintype.expect_equiv e _ _ fun _ => rfl
    _ = _ := by rw [← Finset.univ_product_univ, Finset.expect_product]

theorem card_le_image_of_surjective {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (f : A → A) (label : A → B) (h : Surjective (label ∘ f)) :
    Fintype.card B ≤ (Finset.univ.image f).card := by
  let s := Finset.univ.image f
  let fromImage : s → B := fun a => label a
  have hsurj : Surjective fromImage := by
    intro b
    obtain ⟨a, ha⟩ := h b
    exact ⟨⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩, ha⟩
  simpa using Fintype.card_le_of_surjective fromImage hsurj

noncomputable def averagePotential {A : Type*} [Fintype A] [DecidableEq A] (t : ℕ) : ℝ :=
  𝔼 maps : Fin t → A → A, potential (Fintype.card A) (Finset.univ.image (ancestors t maps)).card

theorem averagePotential_nonneg {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] (t : ℕ) :
    0 ≤ averagePotential (A := A) t := by
  apply Finset.expect_nonneg
  intro maps _
  exact potential_nonneg _ (Finset.card_pos.mpr (Finset.univ_nonempty.image _))

theorem expected_drift (k N t : ℕ) (hk : 1 < k) (hN : 0 < N) :
    survival k N t + averagePotential (A := Population k N) (t + 1) ≤
      averagePotential (A := Population k N) t := by
  classical
  let A := Population k N
  let : Nonempty A := ⟨⟨⟨0, by omega⟩, ⟨0, hN⟩⟩⟩
  have hpoint (maps : Fin t → A → A) :
      (if Surjective (Prod.fst ∘ ancestors t maps) then (1 : ℝ) else 0) +
        (𝔼 f : A → A, potential (Fintype.card A) ((Finset.univ.image (ancestors t maps)).image f).card) ≤
        potential (Fintype.card A) (Finset.univ.image (ancestors t maps)).card := by
    let s := Finset.univ.image (ancestors t maps)
    have hdrop := average_drop s (Finset.univ_nonempty.image _)
    have hsurvive :
        (if Surjective (Prod.fst ∘ ancestors t maps) then (1 : ℝ) else 0) ≤
          (if 1 < s.card then 1 else 0) := by
      by_cases h : Surjective (Prod.fst ∘ ancestors t maps)
      · have hcard : k ≤ s.card := by
          simpa [s] using card_le_image_of_surjective (ancestors t maps) Prod.fst h
        have hlt : 1 < s.card := hk.trans_le hcard
        simp [h, hlt]
      · simp only [h, if_false]
        split <;> norm_num
    change _ + _ ≤ potential (Fintype.card A) s.card
    linarith
  have hstep := Finset.expect_le_expect (s := (Finset.univ : Finset (Fin t → A → A)))
    (fun maps _ => hpoint maps)
  rw [Finset.expect_add_distrib] at hstep
  have hPot :
      averagePotential (A := A) (t + 1) =
        𝔼 maps : Fin t → A → A, 𝔼 f : A → A,
          potential (Fintype.card A) ((Finset.univ.image (ancestors t maps)).image f).card := by
    simpa only [averagePotential, ancestors, Finset.image_image] using
      (average_history_succ (t := t) (fun (f : A → A) maps =>
        potential (Fintype.card A) ((Finset.univ.image (ancestors t maps)).image f).card))
  rw [hPot]
  exact hstep

theorem nonnegative_survival (k N t : ℕ) : 0 ≤ survival k N t := by
  classical
  apply Finset.expect_nonneg
  intro history _
  split <;> norm_num

theorem one_type_survival (N t : ℕ) (hn : 0 < N) :
    survival 1 N t = 1 := by
  classical
  let : Nonempty (Population 1 N) := ⟨(0, ⟨0, hn⟩)⟩
  have hsurj (maps : Fin t → Population 1 N → Population 1 N) :
      Surjective (Prod.fst ∘ ancestors t maps) := by
    intro i
    exact ⟨(0, ⟨0, hn⟩), Subsingleton.elim _ i⟩
  simp only [survival, hsurj, if_true, Fintype.expect_const]

theorem expected_bound (k N : ℕ) (hk : 1 < k) (hN : 0 < N) :
    expectedFirstLoss k N ≤ ((3 * k * N : ℕ) : ℝ≥0∞) := by
  classical
  let A := Population k N
  let : Nonempty A := ⟨⟨⟨0, by omega⟩, ⟨0, hN⟩⟩⟩
  have hall (t : ℕ) : (∑ j ∈ Finset.range t, survival k N j) + averagePotential (A := A) t ≤
      averagePotential (A := A) 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      linarith [expected_drift k N t hk hN]
  have hinit : averagePotential (A := A) 0 ≤ (3 * k * N : ℕ) := by
    have hm : Fintype.card A = k * N := by simp [A, Population]
    simp only [averagePotential, ancestors, Finset.image_id, Finset.card_univ,
      Fintype.expect_const, hm, potential, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ (k : ℝ) * N + 2 * ((k : ℝ) * N) * 1 := by
        gcongr
        exact sub_le_self _ (by positivity)
      _ = _ := by ring
  rw [expectedFirstLoss, ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro t
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => nonnegative_survival k N j)]
  have ht : (∑ j ∈ Finset.range t, survival k N j) ≤ (3 * k * N : ℕ) := by
    linarith [hall t, averagePotential_nonneg (A := A) t]
  simpa using ENNReal.ofReal_le_ofReal ht

end OMA.X_mo_139559

open OMA.S_mo_139559 OMA.X_mo_139559 in
theorem OMA.solution : type_of% @OMA.S_mo_139559.main := by
  intro k N _ hN
  constructor
  · rintro rfl
    rw [expectedFirstLoss]
    simp only [one_type_survival N _ hN, ENNReal.ofReal_one]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  · exact fun hk => expected_bound k N hk hN
