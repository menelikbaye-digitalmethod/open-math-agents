import OMAStatements.S_mo_160720

open OMA.S_mo_160720
open scoped BigOperators
open Real

namespace OMA_mo_160720_Proof

def q1 (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun i j => if |(i.1 : ℤ) - (j.1 : ℤ)| = 1 then 1 else 0

def q2 (n : ℕ) (hn : 2 ≤ n) (t : ℕ) (j : Fin (n - 1)) :
    Finset (Fin (t + 1) → Fin (n - 1)) :=
  Finset.univ.filter fun p =>
    p 0 = ⟨0, by omega⟩ ∧
    p ⟨t, Nat.lt_succ_self t⟩ = j ∧
    ∀ k : Fin t, |((p k.succ).1 : ℤ) - ((p k.castSucc).1 : ℤ)| = 1

lemma q3 (n : ℕ) (hn : 2 ≤ n) :
    ∀ (t : ℕ) (j : Fin (n - 1)),
      ((q2 n hn t j).card : ℝ) = (q1 n ^ t) ⟨0, by omega⟩ j := by
  intro t
  induction t with
  | zero =>
    intro j
    rw [pow_zero, Matrix.one_apply]
    by_cases hj : (⟨0, by omega⟩ : Fin (n - 1)) = j
    · subst hj
      simp only [↓reduceIte]
      have q14 : q2 n hn 0 ⟨0, by omega⟩ = {fun _ => ⟨0, by omega⟩} := by
        ext p
        simp only [q2, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨h0, -, -⟩
          ext x
          have hx : x = 0 := Fin.ext (by omega)
          rw [hx, h0]
        · intro hp
          subst hp
          refine ⟨rfl, rfl, fun k => Fin.elim0 k⟩
      rw [q14, Finset.card_singleton, Nat.cast_one]
    · simp only [hj, ↓reduceIte]
      have q14 : q2 n hn 0 j = ∅ := by
        ext p
        simp only [q2, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨h0, h1, -⟩
        have q15 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := rfl
        rw [q15, h0] at h1
        exact hj h1
      rw [q14, Finset.card_empty, Nat.cast_zero]
  | succ t ih =>
    intro j
    let q16 : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun i => |(i.1 : ℤ) - (j.1 : ℤ)| = 1
    let q17 : (Fin (t + 1) → Fin (n - 1)) ↪ (Fin (t + 2) → Fin (n - 1)) :=
      ⟨fun q => Fin.snoc q j, fun q₁ q₂ h => by
        funext k
        have hk := congrFun h (Fin.castSucc k)
        simpa [Fin.snoc_castSucc] using hk⟩
    have q18 : q2 n hn (t + 1) j =
        q16.biUnion (fun i => (q2 n hn t i).map q17) := by
      ext p
      simp only [q2, q16, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_map]
      constructor
      · rintro ⟨h0, q83, hstep⟩
        refine ⟨p ⟨t, by omega⟩, ?_, Fin.init p, ?_, ?_⟩
        · have hs := hstep ⟨t, Nat.lt_succ_self t⟩
          have h1 : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)).succ =
              ⟨t + 1, Nat.lt_succ_self (t + 1)⟩ := rfl
          have h2 : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)).castSucc =
              ⟨t, by omega⟩ := rfl
          rw [h1, h2, q83] at hs
          rw [abs_sub_comm] at hs
          exact hs
        · refine ⟨?_, rfl, ?_⟩
          · simpa [Fin.init] using h0
          · intro k
            simpa [Fin.init] using hstep k.castSucc
        · funext x
          change Fin.snoc (Fin.init p) j x = p x
          refine Fin.lastCases ?_ ?_ x
          · rw [Fin.snoc_last]
            exact q83.symm
          · intro y
            simp [Fin.snoc_castSucc, Fin.init]
      · rintro ⟨i, hadj, q, ⟨hq0, hqlast, hqstep⟩, rfl⟩
        have q19 : q17 q = Fin.snoc q j := rfl
        rw [q19]
        refine ⟨?_, ?_, ?_⟩
        · have q20 : (0 : Fin (t + 2)) = Fin.castSucc (0 : Fin (t + 1)) := rfl
          rw [q20, Fin.snoc_castSucc]
          exact hq0
        · have q21 : (⟨t + 1, Nat.lt_succ_self (t + 1)⟩ : Fin (t + 2)) = Fin.last (t + 1) := rfl
          rw [q21, Fin.snoc_last]
        · intro k
          refine Fin.lastCases ?_ ?_ k
          · have h1 : (Fin.last t : Fin (t + 1)).succ = Fin.last (t + 1) := rfl
            have h2 : (Fin.last t : Fin (t + 1)).castSucc =
                Fin.castSucc (Fin.last t) := rfl
            rw [h1, h2, Fin.snoc_last, Fin.snoc_castSucc]
            have q22 : q (Fin.last t) = i := hqlast
            rw [q22, abs_sub_comm]
            exact hadj
          · intro k'
            have h1 : k'.castSucc.succ = Fin.castSucc k'.succ := rfl
            have h2 : k'.castSucc.castSucc = Fin.castSucc k'.castSucc := rfl
            rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hqstep k'
    have q23 : Set.PairwiseDisjoint (q16 : Set (Fin (n - 1)))
        (fun i => (q2 n hn t i).map q17) := by
      intro i₁ _ i₂ _ q99
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_map.mp hp₁ with ⟨q₁, hq₁, rfl⟩
      rcases Finset.mem_map.mp hp₂ with ⟨q₂, hq₂, hEqp⟩
      have hq : q₁ = q₂ := q17.injective hEqp.symm
      subst hq
      have h1 : q₁ ⟨t, Nat.lt_succ_self t⟩ = i₁ := (Finset.mem_filter.mp hq₁).2.2.1
      have h2 : q₁ ⟨t, Nat.lt_succ_self t⟩ = i₂ := (Finset.mem_filter.mp hq₂).2.2.1
      exact q99 (h1.symm.trans h2)
    rw [q18, Finset.card_biUnion q23]
    simp only [Finset.card_map, Nat.cast_sum]
    rw [pow_succ, Matrix.mul_apply]
    simp only [q16, Finset.sum_filter, q1, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih i]
    split_ifs <;> rfl

lemma q4 (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    hitBeforeReturnCount m n = (q2 n hn (m - 2) ⟨n - 2, by omega⟩).card := by
  let q24 : (Fin (m - 2 + 1) → Fin (n - 1)) → (Fin (m + 1) → ℤ) :=
    fun p k =>
      if h0 : k.1 = 0 then 0
      else if q83 : k.1 = m then (n : ℤ)
      else ((p ⟨k.1 - 1, by omega⟩).1 : ℤ) + 1
  have q25 : hitBeforeReturnWalks m n =
      q24 '' (q2 n hn (m - 2) ⟨n - 2, by omega⟩ : Set _) := by
    ext s
    simp only [Set.mem_image, Finset.mem_coe, q2, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hs
      rcases hs with ⟨hs0, hsm, hsstep, hsin⟩
      have q26 : ∀ r : Fin (m - 2 + 1),
          0 < s ⟨r.1 + 1, by omega⟩ ∧ s ⟨r.1 + 1, by omega⟩ < (n : ℤ) := fun r =>
        hsin ⟨r.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      let p : Fin (m - 2 + 1) → Fin (n - 1) := fun r =>
        ⟨(s ⟨r.1 + 1, by omega⟩ - 1).toNat, by
          have hr := q26 r
          omega⟩
      have q27 : ∀ r : Fin (m - 2 + 1), ((p r).1 : ℤ) + 1 = s ⟨r.1 + 1, by omega⟩ := by
        intro r
        have hr := q26 r
        change ((s ⟨r.1 + 1, by omega⟩ - 1).toNat : ℤ) + 1 = s ⟨r.1 + 1, by omega⟩
        omega
      refine ⟨p, ⟨?_, ?_, ?_⟩, ?_⟩
      · apply Fin.ext
        have q28 := hsstep ⟨0, by omega⟩
        have q29 : (⟨0, by omega⟩ : Fin m).castSucc = 0 := rfl
        have q30 : (⟨0, by omega⟩ : Fin m).succ = ⟨1, by omega⟩ := rfl
        rw [q29, q30, hs0, sub_zero] at q28
        have q31 : 0 < s ⟨1, by omega⟩ ∧ s ⟨1, by omega⟩ < (n : ℤ) := q26 0
        have q32 : ((p 0).1 : ℤ) + 1 = s ⟨1, by omega⟩ := q27 0
        have h1 : s ⟨1, by omega⟩ = 1 := by
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp q28 with h | h <;> omega
        change (p 0).1 = 0
        omega
      · apply Fin.ext
        have q33 := hsstep ⟨m - 1, by omega⟩
        have q34 : (⟨m - 1, by omega⟩ : Fin m).castSucc = ⟨m - 1, by omega⟩ := rfl
        have q35 : (⟨m - 1, by omega⟩ : Fin m).succ = ⟨m, Nat.lt_succ_self m⟩ := by
          apply Fin.ext; dsimp; omega
        rw [q34, q35, hsm] at q33
        have q36 := q26 ⟨m - 2, Nat.lt_succ_self (m - 2)⟩
        have q37 := q27 ⟨m - 2, Nat.lt_succ_self (m - 2)⟩
        have q38 : (⟨m - 2 + 1, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [q38] at q36 q37
        have hl : s ⟨m - 1, by omega⟩ = (n : ℤ) - 1 := by
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp q33 with h | h <;> omega
        change (p ⟨m - 2, Nat.lt_succ_self (m - 2)⟩).1 = n - 2
        omega
      · intro k
        have q39 := hsstep ⟨k.1 + 1, by omega⟩
        have h1 := q27 k.succ
        have h2 := q27 k.castSucc
        have q40 : (⟨k.succ.1 + 1, by omega⟩ : Fin (m + 1)) =
            (⟨k.1 + 1, by omega⟩ : Fin m).succ := rfl
        have q41 : (⟨k.castSucc.1 + 1, by omega⟩ : Fin (m + 1)) =
            (⟨k.1 + 1, by omega⟩ : Fin m).castSucc := rfl
        rw [q40] at h1
        rw [q41] at h2
        have q42 : ((p k.succ).1 : ℤ) - ((p k.castSucc).1 : ℤ) =
            s (⟨k.1 + 1, by omega⟩ : Fin m).succ - s (⟨k.1 + 1, by omega⟩ : Fin m).castSucc := by
          omega
        rw [q42]
        exact q39
      · funext k
        simp only [q24]
        split_ifs with h0 q83
        · have q43 : k = 0 := Fin.ext h0
          rw [q43, hs0]
        · have q44 : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext q83
          rw [q44, hsm]
        · have h1 := q27 ⟨k.1 - 1, by omega⟩
          have q45 : (⟨k.1 - 1 + 1, by omega⟩ : Fin (m + 1)) = k := by
            apply Fin.ext; dsimp; omega
          rw [q45] at h1
          exact h1
    · rintro ⟨p, ⟨q32, hplast, hpstep⟩, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [q24]
      · simp [q24, show m ≠ 0 by omega]
      · intro k
        by_cases q43 : k.1 = 0
        · have h1 : q24 p k.castSucc = 0 := by
            simp only [q24, Fin.val_castSucc, q43, ↓reduceDIte]
          have h2 : q24 p k.succ = 1 := by
            simp only [q24, Fin.val_succ, q43, Nat.zero_add,
              show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ m by omega, ↓reduceDIte]
            have q20 : (⟨0, by omega⟩ : Fin (m - 2 + 1)) = 0 := rfl
            rw [q20, q32]
            norm_num
          rw [h1, h2]
          norm_num
        · by_cases hkl : k.1 + 1 = m
          · have h1 : q24 p k.succ = (n : ℤ) := by
              simp [q24, hkl]
            have h2 : q24 p k.castSucc = (n : ℤ) - 1 := by
              simp only [q24, Fin.val_castSucc, q43,
                show k.1 ≠ m by omega, ↓reduceDIte]
              have q46 : (⟨k.1 - 1, by omega⟩ : Fin (m - 2 + 1)) =
                  ⟨m - 2, Nat.lt_succ_self (m - 2)⟩ := by
                apply Fin.ext; dsimp; omega
              rw [q46, hplast]
              change ((n - 2 : ℕ) : ℤ) + 1 = (n : ℤ) - 1
              omega
            rw [h1, h2]
            have : (n : ℤ) - ((n : ℤ) - 1) = 1 := by ring
            rw [this]
            norm_num
          · have h1 : q24 p k.castSucc = ((p ⟨k.1 - 1, by omega⟩).1 : ℤ) + 1 := by
              simp only [q24, Fin.val_castSucc, q43, show k.1 ≠ m by omega, ↓reduceDIte]
            have h2 : q24 p k.succ = ((p ⟨k.1, by omega⟩).1 : ℤ) + 1 := by
              simp only [q24, Fin.val_succ, show k.1 + 1 ≠ 0 by omega, hkl, ↓reduceDIte]
              rfl
            rw [h1, h2]
            have q47 : (((p ⟨k.1, by omega⟩).1 : ℤ) + 1) -
                (((p ⟨k.1 - 1, by omega⟩).1 : ℤ) + 1) =
                ((p (⟨k.1 - 1, by omega⟩ : Fin (m - 2)).succ).1 : ℤ) -
                ((p (⟨k.1 - 1, by omega⟩ : Fin (m - 2)).castSucc).1 : ℤ) := by
              have ha : (⟨k.1, by omega⟩ : Fin (m - 2 + 1)) =
                  (⟨k.1 - 1, by omega⟩ : Fin (m - 2)).succ := by
                apply Fin.ext; dsimp; omega
              have hb : (⟨k.1 - 1, by omega⟩ : Fin (m - 2 + 1)) =
                  (⟨k.1 - 1, by omega⟩ : Fin (m - 2)).castSucc := rfl
              rw [ha, hb]
              ring
            rw [q47]
            exact hpstep ⟨k.1 - 1, by omega⟩
      · intro k q43 q44
        simp only [q24, show k.1 ≠ 0 by omega, show k.1 ≠ m by omega, ↓reduceDIte]
        have q48 := (p ⟨k.1 - 1, by omega⟩).2
        omega
  have q49 : Function.Injective q24 := by
    intro p₁ p₂ h
    funext r
    have hr := congrFun h ⟨r.1 + 1, by omega⟩
    simp only [q24, show r.1 + 1 ≠ 0 by omega, show r.1 + 1 ≠ m by omega, ↓reduceDIte] at hr
    have q50 : (⟨r.1 + 1 - 1, by omega⟩ : Fin (m - 2 + 1)) = r := rfl
    rw [q50] at hr
    apply Fin.ext
    omega
  rw [hitBeforeReturnCount, q25, Set.ncard_image_of_injective _ q49, Set.ncard_coe_finset]

noncomputable def q5 (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun i j =>
    sqrt (2 / (n : ℝ)) *
      sin (((i.1 + 1 : ℕ) * (j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))

noncomputable def q6 (n : ℕ) (k : Fin (n - 1)) : ℝ :=
  2 * cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))

lemma q7 (n : ℕ) (hn : 2 ≤ n) (d : ℤ) (hd0 : 0 < |d|)
    (hdlt : |d| < 2 * (n : ℤ)) :
    ∑ j : Fin (n - 1), cos ((d : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) =
      if Even d then -1 else 0 := by
  have q51 : (0 : ℝ) < (n : ℝ) := by positivity
  let θ : ℝ := (d : ℝ) * Real.pi / (2 * (n : ℝ))
  have q52 : sin θ ≠ 0 := by
    rcases lt_or_gt_of_ne (abs_pos.mp hd0) with hneg | q26
    · have h1 : 0 < -θ := by
        have q53 : (d : ℝ) < 0 := by exact_mod_cast hneg
        dsimp [θ]
        rw [show -((d : ℝ) * Real.pi / (2 * (n : ℝ))) = (-(d : ℝ)) * Real.pi / (2 * (n : ℝ)) by ring]
        have : 0 < -(d : ℝ) := by linarith
        positivity
      have h2 : -θ < Real.pi := by
        have q53 : -(d : ℝ) < 2 * (n : ℝ) := by
          have : -d < 2 * (n : ℤ) := by
            rw [abs_of_neg hneg] at hdlt
            exact hdlt
          exact_mod_cast this
        dsimp [θ]
        rw [show -((d : ℝ) * Real.pi / (2 * (n : ℝ))) = (-(d : ℝ)) / (2 * (n : ℝ)) * Real.pi by ring]
        nlinarith [div_lt_one (by positivity : (0 : ℝ) < 2 * (n : ℝ)) |>.mpr q53, pi_pos]
      have q54 := sin_pos_of_pos_of_lt_pi h1 h2
      rw [sin_neg] at q54
      linarith
    · have h1 : 0 < θ := by
        have q53 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast q26
        dsimp [θ]
        positivity
      have h2 : θ < Real.pi := by
        have q53 : (d : ℝ) < 2 * (n : ℝ) := by
          have : d < 2 * (n : ℤ) := by
            rw [abs_of_pos q26] at hdlt
            exact hdlt
          exact_mod_cast this
        dsimp [θ]
        rw [show (d : ℝ) * Real.pi / (2 * (n : ℝ)) = (d : ℝ) / (2 * (n : ℝ)) * Real.pi by ring]
        nlinarith [div_lt_one (by positivity : (0 : ℝ) < 2 * (n : ℝ)) |>.mpr q53, pi_pos]
      exact ne_of_gt (sin_pos_of_pos_of_lt_pi h1 h2)
  have q55 : 2 * sin θ *
      ∑ j : Fin (n - 1), cos ((d : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) =
      sin ((d : ℝ) * Real.pi - θ) - sin θ := by
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun j : ℕ => 2 * sin θ * cos ((d : ℝ) * ((j + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)))]
    have q56 : ∀ j : ℕ,
        2 * sin θ * cos ((d : ℝ) * ((j + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) =
          sin ((2 * ((j + 1 : ℕ) : ℝ) + 1) * θ) -
          sin ((2 * (j : ℝ) + 1) * θ) := by
      intro j
      have q57 : (d : ℝ) * ((j + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) =
          (2 * (j : ℝ) + 2) * θ := by
        dsimp [θ]
        push_cast
        field_simp
      rw [q57]
      have h1 : (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ = (2 * (j : ℝ) + 2) * θ + θ := by
        push_cast; ring
      have h2 : (2 * (j : ℝ) + 1) * θ = (2 * (j : ℝ) + 2) * θ - θ := by ring
      rw [h1, h2, sin_add, sin_sub]
      ring
    simp_rw [q56]
    rw [Finset.sum_range_sub (fun j : ℕ => sin ((2 * (j : ℝ) + 1) * θ))]
    have q58 : (2 * ((n - 1 : ℕ) : ℝ) + 1) * θ = (d : ℝ) * Real.pi - θ := by
      have q59 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [q59]
      dsimp [θ]
      field_simp
      ring
    have q60 : (2 * ((0 : ℕ) : ℝ) + 1) * θ = θ := by simp
    rw [q58, q60]
  have q61 : cos ((d : ℝ) * Real.pi) = if Even d then 1 else -1 := by
    split_ifs with q70
    · rcases q70 with ⟨q, rfl⟩
      have q57 : (((q + q : ℤ) : ℝ) * Real.pi) = 0 + (q : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [q57, cos_add_int_mul_two_pi, cos_zero]
    · rcases Int.even_or_odd d with h | ⟨q, rfl⟩
      · exact (q70 h).elim
      · have q57 : (((2 * q + 1 : ℤ) : ℝ) * Real.pi) = Real.pi + (q : ℤ) * (2 * Real.pi) := by
          push_cast; ring
        rw [q57, cos_add_int_mul_two_pi, cos_pi]
  rw [sin_sub, sin_int_mul_pi, zero_mul, zero_sub, q61] at q55
  have q62 : 2 * sin θ ≠ 0 := mul_ne_zero two_ne_zero q52
  apply mul_left_cancel₀ q62
  rw [q55]
  split_ifs <;> ring

lemma q8 (n : ℕ) (hn : 2 ≤ n) :
    q5 n * q5 n = 1 := by
  have q51 : (0 : ℝ) < (n : ℝ) := by positivity
  have q63 : (n : ℝ) ≠ 0 := ne_of_gt q51
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  have q64 : sqrt (2 / (n : ℝ)) * sqrt (2 / (n : ℝ)) = 2 / (n : ℝ) :=
    mul_self_sqrt (by positivity)
  have q65 : ∀ j : Fin (n - 1),
      q5 n k j * q5 n j l =
        (1 / (n : ℝ)) *
          (cos ((((k.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) -
           cos ((((k.1 : ℤ) + (l.1 : ℤ) + 2 : ℤ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) := by
    intro j
    simp only [q5, Matrix.of_apply]
    have q66 :
        (sqrt (2 / (n : ℝ)) * sin (((k.1 + 1 : ℕ) * (j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) *
        (sqrt (2 / (n : ℝ)) * sin (((j.1 + 1 : ℕ) * (l.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) =
        (2 / (n : ℝ)) *
          (sin (((k.1 + 1 : ℕ) * (j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) *
           sin (((l.1 + 1 : ℕ) * (j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) := by
      calc _ = (sqrt (2 / (n : ℝ)) * sqrt (2 / (n : ℝ))) *
                (sin (((k.1 + 1 : ℕ) * (j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) *
                 sin (((j.1 + 1 : ℕ) * (l.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) := by ring
        _ = (2 / (n : ℝ)) *
              (sin (((k.1 + 1 : ℕ) * (j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) *
               sin (((l.1 + 1 : ℕ) * (j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) := by
            rw [q64, mul_comm ((j.1 + 1 : ℕ) : ℝ) ((l.1 + 1 : ℕ) : ℝ)]
    rw [q66]
    set A : ℝ := ((k.1 + 1 : ℕ) * (j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)
    set B : ℝ := ((l.1 + 1 : ℕ) * (j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)
    have q47 : (((k.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) =
        A - B := by
      dsimp [A, B]; push_cast; ring
    have q67 : (((k.1 : ℤ) + (l.1 : ℤ) + 2 : ℤ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) =
        A + B := by
      dsimp [A, B]; push_cast; ring
    rw [q47, q67, cos_sub, cos_add]
    ring
  simp_rw [q65]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have q68 : 0 < |(k.1 : ℤ) + (l.1 : ℤ) + 2| := by
    rw [abs_of_pos (by omega)]; omega
  have q69 : |(k.1 : ℤ) + (l.1 : ℤ) + 2| < 2 * (n : ℤ) := by
    have hk := k.2
    have hl := l.2
    rw [abs_of_pos (by omega)]
    omega
  rw [q7 n hn ((k.1 : ℤ) + (l.1 : ℤ) + 2) q68 q69]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte, sub_self, Int.cast_zero, zero_mul, zero_div, cos_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have q70 : Even ((k.1 : ℤ) + (k.1 : ℤ) + 2) := ⟨(k.1 : ℤ) + 1, by ring⟩
    simp only [q70, ↓reduceIte]
    have q59 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [q59]
    field_simp
    ring
  · simp only [hkl, ↓reduceIte]
    have q71 : k.1 ≠ l.1 := fun h => hkl (Fin.ext h)
    have q72 : 0 < |(k.1 : ℤ) - (l.1 : ℤ)| := abs_pos.mpr (by omega)
    have q73 : |(k.1 : ℤ) - (l.1 : ℤ)| < 2 * (n : ℤ) := by
      have hk := k.2
      have hl := l.2
      rw [abs_lt]
      constructor <;> omega
    rw [q7 n hn ((k.1 : ℤ) - (l.1 : ℤ)) q72 q73]
    have q74 : Even ((k.1 : ℤ) - (l.1 : ℤ)) ↔ Even ((k.1 : ℤ) + (l.1 : ℤ) + 2) := by
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨q + (l.1 : ℤ) + 1, by omega⟩
      · rintro ⟨q, hq⟩
        exact ⟨q - (l.1 : ℤ) - 1, by omega⟩
    simp only [q74, sub_self, mul_zero]

lemma q9 (n : ℕ) (hn : 2 ≤ n) :
    q1 n * q5 n = q5 n * Matrix.diagonal (q6 n) := by
  have q63 : (n : ℝ) ≠ 0 := by positivity
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [q1, q5, q6, Matrix.of_apply]
  set α : ℝ := ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)
  have q56 : ∀ j : Fin (n - 1),
      (if |(i.1 : ℤ) - (j.1 : ℤ)| = 1 then (1 : ℝ) else 0) *
        (sqrt (2 / (n : ℝ)) * sin (((j.1 + 1 : ℕ) * (k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) =
      sqrt (2 / (n : ℝ)) *
        ((if j.1 + 1 = i.1 then sin (((j.1 + 1 : ℕ) : ℝ) * α) else 0) +
         (if i.1 + 1 = j.1 then sin (((j.1 + 1 : ℕ) : ℝ) * α) else 0)) := by
    intro j
    have q57 : ((j.1 + 1 : ℕ) * (k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) =
        ((j.1 + 1 : ℕ) : ℝ) * α := by
      dsimp [α]; ring
    rw [q57]
    by_cases h1 : j.1 + 1 = i.1
    · have ha : |(i.1 : ℤ) - (j.1 : ℤ)| = 1 := by
        rw [show (i.1 : ℤ) - (j.1 : ℤ) = 1 by omega]; norm_num
      have h2 : ¬ (i.1 + 1 = j.1) := by omega
      simp [ha, h1, h2]
    · by_cases h2 : i.1 + 1 = j.1
      · have ha : |(i.1 : ℤ) - (j.1 : ℤ)| = 1 := by
          rw [show (i.1 : ℤ) - (j.1 : ℤ) = -1 by omega]; norm_num
        simp [ha, h1, h2]
      · have ha : ¬ (|(i.1 : ℤ) - (j.1 : ℤ)| = 1) := by
          intro h
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h with h' | h' <;> omega
        simp [ha, h1, h2]
  simp_rw [q56]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have q75 :
      ∑ j : Fin (n - 1), (if j.1 + 1 = i.1 then sin (((j.1 + 1 : ℕ) : ℝ) * α) else 0) =
        sin ((i.1 : ℝ) * α) := by
    by_cases hi0 : 0 < i.1
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · simp only [show i.1 - 1 + 1 = i.1 by omega, ↓reduceIte]
      · intro j _ hjne
        have : j.1 + 1 ≠ i.1 := by
          intro heq
          apply hjne
          apply Fin.ext
          dsimp
          omega
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hi : i.1 = 0 := by omega
      rw [hi, Nat.cast_zero, zero_mul, sin_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp
  have q76 :
      ∑ j : Fin (n - 1), (if i.1 + 1 = j.1 then sin (((j.1 + 1 : ℕ) : ℝ) * α) else 0) =
        sin (((i.1 + 2 : ℕ) : ℝ) * α) := by
    by_cases hil : i.1 + 1 < n - 1
    · rw [Finset.sum_eq_single ⟨i.1 + 1, hil⟩]
      · simp only [↓reduceIte]
      · intro j _ hjne
        have : i.1 + 1 ≠ j.1 := by
          intro heq
          apply hjne
          apply Fin.ext
          dsimp
          omega
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have q77 : i.1 + 2 = n := by
        have := i.2
        omega
      rw [q77]
      have q78 : sin ((n : ℝ) * α) = 0 := by
        have : (n : ℝ) * α = ((k.1 + 1 : ℕ) : ℝ) * Real.pi := by
          dsimp [α]; field_simp
        rw [this, sin_nat_mul_pi]
      rw [q78]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := j.2
      have : i.1 + 1 ≠ j.1 := by omega
      simp [this]
  rw [q75, q76]
  have q79 : ((i.1 + 1 : ℕ) * (k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) =
      ((i.1 + 1 : ℕ) : ℝ) * α := by
    dsimp [α]; ring
  rw [q79]
  have q80 : sin ((i.1 : ℝ) * α) + sin (((i.1 + 2 : ℕ) : ℝ) * α) =
      sin (((i.1 + 1 : ℕ) : ℝ) * α) * (2 * cos α) := by
    have h1 : (i.1 : ℝ) * α = ((i.1 + 1 : ℕ) : ℝ) * α - α := by push_cast; ring
    have h2 : ((i.1 + 2 : ℕ) : ℝ) * α = ((i.1 + 1 : ℕ) : ℝ) * α + α := by push_cast; ring
    rw [h1, h2, sin_sub, sin_add]
    ring
  rw [q80]
  ring

lemma q10 (n : ℕ) (hn : 2 ≤ n) (t : ℕ) :
    q1 n ^ t =
      q5 n * Matrix.diagonal (fun k => q6 n k ^ t) * q5 n := by
  have q81 := q8 n hn
  have hA : q1 n = q5 n * Matrix.diagonal (q6 n) * q5 n := by
    calc q1 n = q1 n * 1 := (Matrix.mul_one _).symm
      _ = q1 n * (q5 n * q5 n) := by rw [q81]
      _ = (q1 n * q5 n) * q5 n := (Matrix.mul_assoc _ _ _).symm
      _ = (q5 n * Matrix.diagonal (q6 n)) * q5 n := by
          rw [q9 n hn]
  induction t with
  | zero =>
    simp [q81]
  | succ t ih =>
    rw [pow_succ, ih, hA]
    calc (q5 n * Matrix.diagonal (fun k => q6 n k ^ t) * q5 n) *
          (q5 n * Matrix.diagonal (q6 n) * q5 n)
        = q5 n * Matrix.diagonal (fun k => q6 n k ^ t) * (q5 n * q5 n) *
          Matrix.diagonal (q6 n) * q5 n := by
          simp only [Matrix.mul_assoc]
      _ = q5 n * (Matrix.diagonal (fun k => q6 n k ^ t) * Matrix.diagonal (q6 n)) *
          q5 n := by
          rw [q81, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = q5 n * Matrix.diagonal (fun k => q6 n k ^ (t + 1)) * q5 n := by
          rw [Matrix.diagonal_mul_diagonal]
          have q82 : (fun k => q6 n k ^ t * q6 n k) = (fun k => q6 n k ^ (t + 1)) := by
            funext k
            rw [pow_succ]
          rw [q82]

lemma q11 (k : ℕ) (θ : ℝ) :
    sin (((k + 1 : ℕ) : ℝ) * Real.pi - θ) = (-1 : ℝ) ^ k * sin θ := by
  rw [sin_sub, sin_nat_mul_pi, zero_mul, zero_sub, cos_nat_mul_pi]
  rw [pow_succ]
  ring

lemma hitBeforeReturnProb_eq (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    hitBeforeReturnProb m n =
      (1 / (2 * (n : ℝ))) *
        ∑ k : Fin (n - 1),
          (-1 : ℝ) ^ k.1 *
            (sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 *
            (cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ (m - 2) := by
  have q63 : (n : ℝ) ≠ 0 := by positivity
  rw [hitBeforeReturnProb, q4 n m hn hm,
    q3 n hn (m - 2) ⟨n - 2, by omega⟩, q10 n hn (m - 2)]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, q5, q6, Matrix.of_apply]
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have q64 : sqrt (2 / (n : ℝ)) * sqrt (2 / (n : ℝ)) = 2 / (n : ℝ) :=
    mul_self_sqrt (by positivity)
  have h0 : ((0 + 1 : ℕ) * (k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) =
      ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
    push_cast; ring
  have q83 : (((k.1 + 1 : ℕ) * (n - 2 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) =
      ((k.1 + 1 : ℕ) : ℝ) * Real.pi - ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
    have q59 : ((n - 2 + 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have q47 : n - 2 + 1 = n - 1 := by omega
      rw [q47, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [q59]
    field_simp
  rw [h0, q83, q11, mul_pow]
  have q84 : (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ (m - 2) := by
    have q85 : m = (m - 2) + 2 := by omega
    conv_lhs => rw [q85]
    rw [pow_add]
    ring
  have q86 : (2 : ℝ) ^ (m - 2) ≠ 0 := by positivity
  rw [q84]
  calc (sqrt (2 / (n : ℝ)) * sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) *
        ((2 : ℝ) ^ (m - 2) * cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) ^ (m - 2)) *
        (sqrt (2 / (n : ℝ)) * ((-1 : ℝ) ^ k.1 * sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))))) /
        (4 * (2 : ℝ) ^ (m - 2))
      = ((sqrt (2 / (n : ℝ)) * sqrt (2 / (n : ℝ))) * (2 : ℝ) ^ (m - 2) / (4 * (2 : ℝ) ^ (m - 2))) *
          ((-1 : ℝ) ^ k.1 * sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) ^ 2 *
            cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) ^ (m - 2)) := by ring
    _ = 1 / (2 * (n : ℝ)) *
          ((-1 : ℝ) ^ k.1 * sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) ^ 2 *
            cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) ^ (m - 2)) := by
        rw [q64]
        field_simp
        ring

lemma q12 (n : ℕ) (hn : 2 ≤ n) :
    ∑ k : Fin (n - 1), (sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 =
      (n : ℝ) / 2 := by
  have q63 : (n : ℝ) ≠ 0 := by positivity
  have h := congrFun (congrFun (q8 n hn) ⟨0, by omega⟩) ⟨0, by omega⟩
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simp only [q5, Matrix.of_apply] at h
  have q64 : sqrt (2 / (n : ℝ)) * sqrt (2 / (n : ℝ)) = 2 / (n : ℝ) :=
    mul_self_sqrt (by positivity)
  have q65 : ∀ k : Fin (n - 1),
      (sqrt (2 / (n : ℝ)) * sin (((0 + 1 : ℕ) * (k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) *
      (sqrt (2 / (n : ℝ)) * sin (((k.1 + 1 : ℕ) * (0 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) =
      (2 / (n : ℝ)) * (sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 := by
    intro k
    have h1 : ((0 + 1 : ℕ) * (k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) =
        ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by push_cast; ring
    have h2 : ((k.1 + 1 : ℕ) * (0 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) =
        ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by push_cast; ring
    rw [h1, h2]
    calc _ = (sqrt (2 / (n : ℝ)) * sqrt (2 / (n : ℝ))) *
              (sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 := by ring
      _ = (2 / (n : ℝ)) * (sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 := by
          rw [q64]
  simp_rw [q65] at h
  rw [← Finset.mul_sum] at h
  have q66 := congrArg (fun x : ℝ => ((n : ℝ) / 2) * x) h
  rw [← mul_assoc] at q66
  have q87 : ((n : ℝ) / 2) * (2 / (n : ℝ)) = 1 := by field_simp
  rw [q87, one_mul, mul_one] at q66
  exact q66

lemma q13 (n : ℕ) (hn : 2 ≤ n) (k : Fin (n - 1)) :
    |cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))| ≤ cos (Real.pi / (n : ℝ)) := by
  have q51 : (0 : ℝ) < (n : ℝ) := by positivity
  have q88 := pi_pos
  have q89 : (1 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k.1
  have q90 : ((k.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
    have hk := k.2
    have : k.1 + 1 ≤ n - 1 := by omega
    have h' : ((k.1 + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h'
  have q60 : Real.pi / (n : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
    have : Real.pi ≤ ((k.1 + 1 : ℕ) : ℝ) * Real.pi := by nlinarith
    exact div_le_div_of_nonneg_right this q51.le
  have q58 : ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi - Real.pi / (n : ℝ) := by
    rw [show Real.pi - Real.pi / (n : ℝ) = ((n : ℝ) - 1) * Real.pi / (n : ℝ) by field_simp]
    exact div_le_div_of_nonneg_right (by nlinarith) q51.le
  have q91 : Real.pi / (n : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
    refine ⟨by positivity, ?_⟩
    exact div_le_self q88.le (by exact_mod_cast (by omega : 1 ≤ n))
  have q92 : Real.pi - Real.pi / (n : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor
    · linarith [q91.2]
    · linarith [q91.1]
  have q93 : ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨le_trans q91.1 q60, le_trans q58 q92.2⟩
  rw [abs_le]
  constructor
  · rw [← cos_pi_sub]
    exact strictAntiOn_cos.antitoneOn q93 q92 q58
  · exact strictAntiOn_cos.antitoneOn q91 q93 q60

lemma hitBeforeReturnProb_le (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    hitBeforeReturnProb m n ≤ (1 / 4 : ℝ) * (cos (Real.pi / (n : ℝ))) ^ (m - 2) := by
  have q51 : (0 : ℝ) < (n : ℝ) := by positivity
  rw [hitBeforeReturnProb_eq n m hn hm]
  have q94 :
      ∑ k : Fin (n - 1),
        (-1 : ℝ) ^ k.1 *
          (sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 *
          (cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ (m - 2) ≤
      ∑ k : Fin (n - 1),
        (sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 *
          (cos (Real.pi / (n : ℝ))) ^ (m - 2) := by
    refine Finset.sum_le_sum fun k _ => ?_
    calc (-1 : ℝ) ^ k.1 *
          (sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 *
          (cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ (m - 2)
        ≤ |(-1 : ℝ) ^ k.1 *
          (sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 *
          (cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ (m - 2)| := le_abs_self _
      _ = (sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 *
          |cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))| ^ (m - 2) := by
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (sq_nonneg _), abs_pow]
      _ ≤ (sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 *
          (cos (Real.pi / (n : ℝ))) ^ (m - 2) := by
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (q13 n hn k) _) (sq_nonneg _)
  rw [← Finset.sum_mul, q12 n hn] at q94
  calc (1 / (2 * (n : ℝ))) *
        ∑ k : Fin (n - 1),
          (-1 : ℝ) ^ k.1 *
            (sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 *
            (cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ (m - 2)
      ≤ (1 / (2 * (n : ℝ))) * ((n : ℝ) / 2 * (cos (Real.pi / (n : ℝ))) ^ (m - 2)) :=
        mul_le_mul_of_nonneg_left q94 (by positivity)
    _ = (1 / 4 : ℝ) * (cos (Real.pi / (n : ℝ))) ^ (m - 2) := by
        field_simp
        ring

lemma hitBeforeReturnProb_tendsto (n : ℕ) (hn : 3 ≤ n) :
    Filter.Tendsto
      (fun j : ℕ =>
        hitBeforeReturnProb (n + 2 * j) n /
          ((1 / (n : ℝ)) * (sin (Real.pi / (n : ℝ))) ^ 2 *
            (cos (Real.pi / (n : ℝ))) ^ (n + 2 * j - 2)))
      Filter.atTop (nhds 1) := by
  have q95 : 2 ≤ n := by omega
  have q51 : (0 : ℝ) < (n : ℝ) := by positivity
  have q88 := pi_pos
  have q96 : 0 < sin (Real.pi / (n : ℝ)) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    exact div_lt_self q88 (by exact_mod_cast (by omega : 1 < n))
  have q97 : 0 < cos (Real.pi / (n : ℝ)) := by
    apply cos_pos_of_mem_Ioo
    constructor
    · linarith [show (0 : ℝ) < Real.pi / (n : ℝ) by positivity]
    · have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
      exact div_lt_div_of_pos_left q88 two_pos this
  let L : Fin (n - 1) → ℝ := fun k => if k.1 = 0 ∨ k.1 = n - 2 then (1 / 2 : ℝ) else 0
  have q98 : ∑ k : Fin (n - 1), L k = 1 := by
    have q99 : (⟨0, by omega⟩ : Fin (n - 1)) ≠ ⟨n - 2, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      dsimp at this
      omega
    have q18 : ∑ k : Fin (n - 1), L k =
        ∑ k ∈ ({⟨0, by omega⟩, ⟨n - 2, by omega⟩} : Finset (Fin (n - 1))), L k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      dsimp [L]
      have h1 : k.1 ≠ 0 := fun h => hk.1 (Fin.ext h)
      have h2 : k.1 ≠ n - 2 := fun h => hk.2 (Fin.ext h)
      simp [h1, h2]
    rw [q18, Finset.sum_pair q99]
    dsimp [L]
    norm_num
  have q100 : (fun j : ℕ =>
      hitBeforeReturnProb (n + 2 * j) n /
        ((1 / (n : ℝ)) * (sin (Real.pi / (n : ℝ))) ^ 2 *
          (cos (Real.pi / (n : ℝ))) ^ (n + 2 * j - 2))) =
      fun j : ℕ =>
        ∑ k : Fin (n - 1),
          (1 / 2 : ℝ) * (-1 : ℝ) ^ k.1 *
            ((sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
              sin (Real.pi / (n : ℝ))) ^ 2) *
            ((cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
              cos (Real.pi / (n : ℝ))) ^ (n + 2 * j - 2)) := by
    funext j
    rw [hitBeforeReturnProb_eq n (n + 2 * j) q95 (by omega), Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have q101 : sin (Real.pi / (n : ℝ)) ≠ 0 := ne_of_gt q96
    have q102 : cos (Real.pi / (n : ℝ)) ≠ 0 := ne_of_gt q97
    have q103 : (cos (Real.pi / (n : ℝ))) ^ (n + 2 * j - 2) ≠ 0 := pow_ne_zero _ q102
    have q104 : (n : ℝ) ≠ 0 := ne_of_gt q51
    rw [div_pow, div_pow]
    field_simp
  rw [q100, show nhds (1 : ℝ) = nhds (∑ k : Fin (n - 1), L k) from congrArg nhds q98.symm]
  refine tendsto_finsetSum Finset.univ fun k _ => ?_
  by_cases q43 : k.1 = 0
  · have q105 : (fun j : ℕ =>
        (1 / 2 : ℝ) * (-1 : ℝ) ^ k.1 *
          ((sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
            sin (Real.pi / (n : ℝ))) ^ 2) *
          ((cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
            cos (Real.pi / (n : ℝ))) ^ (n + 2 * j - 2))) = fun _ : ℕ => L k := by
      funext j
      dsimp [L]
      rw [q43]
      simp [ne_of_gt q96, ne_of_gt q97]
    rw [q105]
    exact tendsto_const_nhds
  · by_cases hkl : k.1 = n - 2
    · have q105 : (fun j : ℕ =>
          (1 / 2 : ℝ) * (-1 : ℝ) ^ k.1 *
            ((sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
              sin (Real.pi / (n : ℝ))) ^ 2) *
            ((cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
              cos (Real.pi / (n : ℝ))) ^ (n + 2 * j - 2))) = fun _ : ℕ => L k := by
        funext j
        dsimp [L]
        rw [hkl]
        have q57 : (((n - 2 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) =
            Real.pi - Real.pi / (n : ℝ) := by
          have : ((n - 2 + 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            have hs : n - 2 + 1 = n - 1 := by omega
            rw [hs, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          rw [this]
          field_simp
        rw [q57, sin_pi_sub, cos_pi_sub, div_self (ne_of_gt q96),
          neg_div, div_self (ne_of_gt q97)]
        have q106 : n + 2 * j - 2 = (n - 2) + 2 * j := by omega
        rw [q106, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
        have q107 : (-1 : ℝ) ^ (n - 2) * (-1 : ℝ) ^ (n - 2) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        simp only [or_true, ↓reduceIte, one_pow, mul_one]
        calc (1 / 2 : ℝ) * (-1 : ℝ) ^ (n - 2) * (-1 : ℝ) ^ (n - 2)
            = (1 / 2 : ℝ) * ((-1 : ℝ) ^ (n - 2) * (-1 : ℝ) ^ (n - 2)) := by ring
          _ = 1 / 2 := by rw [q107, mul_one]
      rw [q105]
      exact tendsto_const_nhds
    · have q108 : L k = 0 := by simp [L, q43, hkl]
      rw [q108]
      set r : ℝ := cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
        cos (Real.pi / (n : ℝ))
      have q109 : |r| < 1 := by
        dsimp [r]
        rw [abs_div, abs_of_pos q97, div_lt_one q97, abs_lt]
        have q60 : Real.pi / (n : ℝ) < ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
          have q89 : (1 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k.1 + 1)
          exact div_lt_div_of_pos_right (by nlinarith) q51
        have q58 : ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) < Real.pi - Real.pi / (n : ℝ) := by
          have q90 : ((k.1 + 1 : ℕ) : ℝ) < (n : ℝ) - 1 := by
            have hk := k.2
            have : k.1 + 1 < n - 1 := by omega
            have h' : ((k.1 + 1 : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
            rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h'
          rw [show Real.pi - Real.pi / (n : ℝ) = ((n : ℝ) - 1) * Real.pi / (n : ℝ) by field_simp]
          exact div_lt_div_of_pos_right (by nlinarith) q51
        have q91 : Real.pi / (n : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi :=
          ⟨by positivity, div_le_self q88.le (by exact_mod_cast (by omega : 1 ≤ n))⟩
        have q92 : Real.pi - Real.pi / (n : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi :=
          ⟨by linarith [q91.2], by linarith [q91.1]⟩
        have q93 : ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi :=
          ⟨le_trans q91.1 q60.le, le_trans q58.le q92.2⟩
        constructor
        · rw [← cos_pi_sub]
          exact strictAntiOn_cos q93 q92 q58
        · exact strictAntiOn_cos q91 q93 q60
      have q110 : r ^ 2 < 1 := by
        have h := abs_lt.mp q109
        nlinarith
      have q111 : Filter.Tendsto (fun j : ℕ => (r ^ 2) ^ j) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) q110
      set C : ℝ := (1 / 2 : ℝ) * (-1 : ℝ) ^ k.1 *
        ((sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
          sin (Real.pi / (n : ℝ))) ^ 2) * r ^ (n - 2)
      have q112 : (fun j : ℕ =>
          (1 / 2 : ℝ) * (-1 : ℝ) ^ k.1 *
            ((sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
              sin (Real.pi / (n : ℝ))) ^ 2) *
            r ^ (n + 2 * j - 2)) =
          fun j : ℕ => C * (r ^ 2) ^ j := by
        funext j
        have q106 : n + 2 * j - 2 = (n - 2) + 2 * j := by omega
        rw [q106, pow_add, pow_mul]
        dsimp [C]
        ring
      rw [q112]
      simpa [mul_zero] using q111.const_mul C

end OMA_mo_160720_Proof

theorem OMA.solution : type_of% @OMA.S_mo_160720.main :=
  ⟨OMA_mo_160720_Proof.hitBeforeReturnProb_eq,
   OMA_mo_160720_Proof.hitBeforeReturnProb_le,
   OMA_mo_160720_Proof.hitBeforeReturnProb_tendsto⟩
