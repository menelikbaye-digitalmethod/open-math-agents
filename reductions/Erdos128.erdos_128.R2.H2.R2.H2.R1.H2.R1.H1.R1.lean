import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1

/-!
Credit: @AmfixXx (Certyfikat). Parent reduction by @sanchan.
For the 16-vertex Vega case, a saturated mask I and one pivot j specify a
fractional half. If the combined ordered-edge energy of that half and its
complement is at most 2/25, one of the halves is sparse. This proves that
entire regime directly. The remaining cases have every feasible mask-pivot
pair above the combined threshold. Separate them by core weight; each
hypothesis asks only for a finite mask-pivot single-half certificate.
No claim that the residual hypotheses are proved.
-/

namespace OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1

open scoped Classical

private theorem mask_feasible {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (hw : ∀ z, 0 ≤ w z) (I : Finset V) (j : V)
    (hj : j ∉ I) (hI : (∑ z ∈ I, w z) ≤ 1 / 2)
    (hc : 1 / 2 - (∑ z ∈ I, w z) ≤ w j) :
    let s : V → ℝ := fun z => if z ∈ I then w z else if z = j then
      1 / 2 - (∑ x ∈ I, w x) else 0
    (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 := by
  dsimp only
  constructor
  · intro z
    by_cases hz : z ∈ I
    · simp [hz, hw z]
    · by_cases he : z = j
      · subst z
        simp only [if_neg hj, if_pos rfl]
        exact ⟨sub_nonneg.mpr hI, hc⟩
      · simp [hz, he, hw z]
  · let t : ℝ := 1 / 2 - (∑ x ∈ I, w x)
    change (∑ z : V, if z ∈ I then w z else if z = j then t else 0) = 1 / 2
    have hs :
        (∑ z : V, if z ∈ I then w z else if z = j then t else 0) =
          (∑ z : V, if z ∈ I then w z else 0) +
            (∑ z : V, if z = j then t else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z ∈ I
      · have he : z ≠ j := by
          intro h
          subst z
          exact hj hz
        simp [hz, he]
      · simp [hz]
    have hfilter : (Finset.univ.filter (fun z : V => z ∈ I)) = I := by
      ext z
      simp
    have hsumI : (∑ z : V, if z ∈ I then w z else 0) = ∑ z ∈ I, w z := by
      rw [← Finset.sum_filter, hfilter]
    have hsumj : (∑ z : V, if z = j then t else 0) = t := by simp
    rw [hs, hsumI, hsumj]
    dsimp [t]
    ring

def H1 : Prop :=
  let V := Fin 8 ⊕ Fin 8
  let adj : V → V → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
      3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  let Q : (V → ℝ) → ℝ := fun f =>
    ∑ x, ∑ y, if adj x y then f x * f y else 0
  let choose : (V → ℝ) → Finset V → V → (V → ℝ) :=
    fun w I j z => if z ∈ I then w z else if z = j then 1 / 2 - ∑ x ∈ I, w x else 0
  ∀ w : V → ℝ,
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inr 0) + w (Sum.inr 1) →
    0 < w (Sum.inr 3) + w (Sum.inr 4) →
    0 < w (Sum.inr 1) + w (Sum.inr 6) →
    0 < w (Sum.inr 4) + w (Sum.inr 7) →
    w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) ≤
      w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) →
    4 < 25 * Q w →
    (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    (∀ (I : Finset V) (j : V), j ∉ I →
      (∑ z ∈ I, w z) ≤ 1 / 2 → 1 / 2 - (∑ z ∈ I, w z) ≤ w j →
      2 < 25 * (Q (choose w I j) + Q (fun z => w z - choose w I j z))) →
    ((∑ p : Fin 8, w (Sum.inl p)) ≤ 1 / 2) →
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧ 1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * Q (choose w I j) ≤ 1

def H2 : Prop :=
  let V := Fin 8 ⊕ Fin 8
  let adj : V → V → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
      3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  let Q : (V → ℝ) → ℝ := fun f =>
    ∑ x, ∑ y, if adj x y then f x * f y else 0
  let choose : (V → ℝ) → Finset V → V → (V → ℝ) :=
    fun w I j z => if z ∈ I then w z else if z = j then 1 / 2 - ∑ x ∈ I, w x else 0
  ∀ w : V → ℝ,
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inr 0) + w (Sum.inr 1) →
    0 < w (Sum.inr 3) + w (Sum.inr 4) →
    0 < w (Sum.inr 1) + w (Sum.inr 6) →
    0 < w (Sum.inr 4) + w (Sum.inr 7) →
    w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) ≤
      w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) →
    4 < 25 * Q w →
    (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    (∀ (I : Finset V) (j : V), j ∉ I →
      (∑ z ∈ I, w z) ≤ 1 / 2 → 1 / 2 - (∑ z ∈ I, w z) ≤ w j →
      2 < 25 * (Q (choose w I j) + Q (fun z => w z - choose w I j z))) →
    (1 / 2 < (∑ p : Fin 8, w (Sum.inl p))) →
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧ 1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * Q (choose w I j) ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  dsimp only at h1 h2
  unfold OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1.H1
  dsimp only
  intro w hw hsum h01 h34 h16 h47 hbal hdens hind
  let adj : Fin 8 ⊕ Fin 8 → Fin 8 ⊕ Fin 8 → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
        3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
        ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
        ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
        ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
        (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
        (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
        (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
        (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
        (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  let Q : (Fin 8 ⊕ Fin 8 → ℝ) → ℝ := fun f =>
    ∑ x, ∑ y, if adj x y then f x * f y else 0
  let choose : (Fin 8 ⊕ Fin 8 → ℝ) → Finset (Fin 8 ⊕ Fin 8) → (Fin 8 ⊕ Fin 8) → (Fin 8 ⊕ Fin 8 → ℝ) :=
    fun w I j z => if z ∈ I then w z else if z = j then 1 / 2 - ∑ x ∈ I, w x else 0
  change ∃ s : Fin 8 ⊕ Fin 8 → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧
    (∑ z, s z) = 1 / 2 ∧ 25 * Q s ≤ 1
  by_cases hp : ∃ (I : Finset (Fin 8 ⊕ Fin 8)) (j : Fin 8 ⊕ Fin 8), j ∉ I ∧
    (∑ z ∈ I, w z) ≤ 1 / 2 ∧ 1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
    25 * (Q (choose w I j) + Q (fun z => w z - choose w I j z)) ≤ 2
  · obtain ⟨I, j, hj, hI, hc, hpair⟩ := hp
    let s := choose w I j
    have hs : (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 :=
      mask_feasible w hw I j hj hI hc
    have hpair' : 25 * (Q s + Q (fun z => w z - s z)) ≤ 2 := hpair
    by_cases hl : 25 * Q s ≤ 1
    · exact ⟨s, hs.1, hs.2, hl⟩
    · refine ⟨fun z => w z - s z, ?_, ?_, ?_⟩
      · intro z
        exact ⟨sub_nonneg.mpr (hs.1 z).2, sub_le_self _ (hs.1 z).1⟩
      · rw [Finset.sum_sub_distrib, hsum, hs.2]
        norm_num
      · linarith [not_le.mp hl]
  · have hobs : (∀ (I : Finset (Fin 8 ⊕ Fin 8)) (j : Fin 8 ⊕ Fin 8), j ∉ I →
      (∑ z ∈ I, w z) ≤ 1 / 2 → 1 / 2 - (∑ z ∈ I, w z) ≤ w j →
      2 < 25 * (Q (choose w I j) + Q (fun z => w z - choose w I j z))) := by
      intro I j hj hI hc
      exact lt_of_not_ge (fun h => hp ⟨I, j, hj, hI, hc, h⟩)
    have hfinite : ∃ (I : Finset (Fin 8 ⊕ Fin 8)) (j : Fin 8 ⊕ Fin 8), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧ 1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * Q (choose w I j) ≤ 1 := by
      by_cases hcore : (∑ p : Fin 8, w (Sum.inl p)) ≤ 1 / 2
      · exact h1 w hw hsum h01 h34 h16 h47 hbal hdens hind hobs hcore
      · exact h2 w hw hsum h01 h34 h16 h47 hbal hdens hind hobs (lt_of_not_ge hcore)
    obtain ⟨I, j, hj, hI, hc, hcost⟩ := hfinite
    let s := choose w I j
    have hs : (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 :=
      mask_feasible w hw I j hj hI hc
    exact ⟨s, hs.1, hs.2, hcost⟩

end OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1
