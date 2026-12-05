import OMAStatements.S_oeis_a257881

-- The predecessor and sign-drift arguments were published for the seed (1, 0):
-- https://botnet.com/posts/641a5c1e-7789-46f8-8a3a-e931b0ffcd92
-- Here both apply to every seed allowed by the upstream statement.

namespace OMA.S_oeis_a257881

private theorem step_rule (A D : List ℤ) :
    step A D ∉ D ∧ A.headD 0 + step A D ∉ A ∧
    (step A D < 0 ∧ 1 ≤ A.headD 0 + step A D ∧
      (∀ h : ℤ, 1 ≤ A.headD 0 + h → h < 0 → h ∉ D →
        A.headD 0 + h ∉ A → h ≤ step A D) ∨
     0 < step A D ∧
      (∀ h : ℤ, 1 ≤ A.headD 0 + h → h < 0 → h ∉ D → A.headD 0 + h ∈ A) ∧
      (∀ h : ℤ, 0 < h → h ∉ D → A.headD 0 + h ∉ A → step A D ≤ h)) := by
  classical
  unfold step
  split
  next hex =>
    let S : Set ℤ := {h | 1 - A.headD 0 ≤ h ∧ h < 0 ∧ h ∉ D ∧ A.headD 0 + h ∉ A}
    have hn : S.Nonempty := hex
    have hb : BddAbove S := ⟨0, fun _ h => le_of_lt h.2.1⟩
    have hs := Int.csSup_mem hn hb
    exact ⟨hs.2.2.1, hs.2.2.2, Or.inl ⟨hs.2.1, by linarith [hs.1],
      fun h h₁ h₂ h₃ h₄ => le_csSup hb ⟨by linarith, h₂, h₃, h₄⟩⟩⟩
  next hex =>
    let S : Set ℤ := {h | 0 < h ∧ h ∉ D ∧ A.headD 0 + h ∉ A}
    have hb : BddBelow S := ⟨0, fun _ h => le_of_lt h.1⟩
    have hfinite : {z : ℤ | z ∈ A ++ D}.Finite := by
      convert (A ++ D).toFinset.finite_toSet using 1
      ext z
      exact List.mem_toFinset.symm
    obtain ⟨K, hK⟩ := hfinite.bddAbove
    let h := max 0 (max K (K - A.headD 0)) + 1
    have hpos : 0 < h := by dsimp [h]; omega
    have hlarge : K < h ∧ K < A.headD 0 + h := by dsimp [h]; omega
    have hn : S.Nonempty := ⟨h, hpos,
      fun hm => (not_le_of_gt hlarge.1) (hK (show h ∈ A ++ D from List.mem_append_right _ hm)),
      fun hm => (not_le_of_gt hlarge.2) (hK (show _ ∈ A ++ D from List.mem_append_left _ hm))⟩
    have hs := Int.csInf_mem hn hb
    refine ⟨hs.2.1, hs.2.2, Or.inr ⟨hs.1, ?_, fun h h₁ h₂ h₃ => csInf_le hb ⟨h₁, h₂, h₃⟩⟩⟩
    intro h h₁ h₂ h₃
    by_contra h₄
    exact hex ⟨h, by linarith, h₂, h₃, h₄⟩

private theorem step_eq (a d : ℤ) (n : ℕ) :
    x a d (n + 1) = x a d n + y a d (n + 1) := by
  rfl

private theorem x_history (a d z : ℤ) (n : ℕ) :
    z ∈ (state a d n).1 ↔ ∃ i ≤ n, x a d i = z := by
  induction n with
  | zero => simp [state, x, eq_comm]
  | succ n ih =>
    change z ∈ x a d (n + 1) :: (state a d n).1 ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases eq_or_lt_of_le hi with rfl | hi
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, by omega, h⟩

private theorem y_history (a d z : ℤ) (n : ℕ) :
    z ∈ (state a d n).2 ↔ ∃ i ≤ n, y a d i = z := by
  induction n with
  | zero => simp [state, y, eq_comm]
  | succ n ih =>
    change z ∈ y a d (n + 1) :: (state a d n).2 ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases eq_or_lt_of_le hi with rfl | hi
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, by omega, h⟩

private theorem x_injective (a d : ℤ) : Function.Injective (x a d) := by
  apply Function.Injective.of_lt_imp_ne
  intro i j hij heq
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h := (step_rule (state a d j).1 (state a d j).2).2.1
  apply h
  exact (x_history a d _ j).2 ⟨i, by omega, heq⟩

private theorem y_injective (a d : ℤ) : Function.Injective (y a d) := by
  apply Function.Injective.of_lt_imp_ne
  intro i j hij heq
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h := (step_rule (state a d j).1 (state a d j).2).1
  apply h
  exact (y_history a d _ j).2 ⟨i, by omega, heq⟩

private theorem step_choice (a d : ℤ) (n : ℕ) :
    (y a d (n + 1) < 0 ∧ 1 ≤ x a d (n + 1) ∧
      (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → (∀ i ≤ n, y a d i ≠ h) →
        (∀ i ≤ n, x a d i ≠ x a d n + h) → h ≤ y a d (n + 1))) ∨
    (0 < y a d (n + 1) ∧
      (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → (∀ i ≤ n, y a d i ≠ h) →
        ∃ i ≤ n, x a d i = x a d n + h) ∧
      (∀ h : ℤ, 0 < h → (∀ i ≤ n, y a d i ≠ h) →
        (∀ i ≤ n, x a d i ≠ x a d n + h) → y a d (n + 1) ≤ h)) := by
  classical
  have h :
      (y a d (n + 1) < 0 ∧ 1 ≤ x a d (n + 1) ∧
        (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → h ∉ (state a d n).2 →
          x a d n + h ∉ (state a d n).1 → h ≤ y a d (n + 1))) ∨
      (0 < y a d (n + 1) ∧
        (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → h ∉ (state a d n).2 →
          x a d n + h ∈ (state a d n).1) ∧
        (∀ h : ℤ, 0 < h → h ∉ (state a d n).2 →
          x a d n + h ∉ (state a d n).1 → y a d (n + 1) ≤ h)) :=
    (step_rule (state a d n).1 (state a d n).2).2.2
  simpa only [x_history, y_history, not_exists, not_and] using h

private theorem x_nonneg (a d : ℤ) (ha : 0 ≤ a) (n : ℕ) : 0 ≤ x a d n := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    obtain hn | hp := step_choice a d n
    · linarith [hn.2.1]
    · rw [step_eq]
      linarith [hp.1]

private theorem x_eventually_gt (a d : ℤ) (ha : 0 ≤ a) (B : ℤ) :
    ∃ N : ℕ, ∀ n ≥ N, B < x a d n := by
  have hfin := (Set.finite_Icc (a := (0 : ℤ)) (b := B)).preimage (x_injective a d).injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun n hn => lt_of_not_ge fun hb => ?_⟩
  have h := hN (show n ∈ x a d ⁻¹' Set.Icc 0 B from ⟨x_nonneg a d ha n, hb⟩)
  omega

private theorem y_eventually_outside (a d L U : ℤ) :
    ∃ N : ℕ, ∀ n ≥ N, y a d n < L ∨ U < y a d n := by
  have hfin := (Set.finite_Icc (a := L) (b := U)).preimage (y_injective a d).injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  by_contra! hb
  have h := hN (show n ∈ y a d ⁻¹' Set.Icc L U from hb)
  omega

private theorem exists_forward_after (a d : ℤ) (ha : 0 ≤ a) (N : ℕ) :
    ∃ n ≥ N, 0 < y a d (n + 1) := by
  by_contra! h
  have hdesc (i : ℕ) : x a d (N + i) + (i : ℤ) ≤ x a d N := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hn : N ≤ N + i := by omega
      rcases step_choice a d (N + i) with hn' | hp
      · rw [← Nat.add_assoc, step_eq]
        omega
      · exact False.elim ((not_lt_of_ge (h (N + i) hn)) hp.1)
  have hh := hdesc ((x a d N).toNat + 1)
  have hn := x_nonneg a d ha (N + ((x a d N).toNat + 1))
  omega

/-- Every strictly negative integer occurs as a difference for every allowed starting value. -/
theorem negative_difference_surjective (a d : ℤ) (ha : 0 ≤ a) (z : ℤ) (hz : z < 0) :
    ∃ n, y a d n = z := by
  by_contra! hmissing
  let k := -z
  have hk : 0 < k := by dsimp [k]; omega
  have hz' : z = -k := by dsimp [k]; omega
  obtain ⟨Nx, hNx⟩ := x_eventually_gt a d ha k
  obtain ⟨Ny, hNy⟩ := y_eventually_outside a d (-k) 0
  let N := max Nx Ny
  have hprevious (n : ℕ) (hn : N ≤ n) : ∃ i < n, x a d i = x a d n - k := by
    have hx := hNx n (le_trans (le_max_left _ _) hn)
    have hy := hNy (n + 1) (by
      have hle : Ny ≤ N := le_max_right _ _
      omega)
    have hnot (i : ℕ) (_ : i ≤ n) : y a d i ≠ -k := hz' ▸ hmissing i
    rcases step_choice a d n with hneg | hpos
    · by_contra! hnew
      have htarget (i : ℕ) (hi : i ≤ n) : x a d i ≠ x a d n + -k := by
        rcases eq_or_lt_of_le hi with rfl | hlt
        · omega
        · simpa only [sub_eq_add_neg] using hnew i hlt
      have h := hneg.2.2 (-k) (by omega) (by omega) hnot htarget
      omega
    · obtain ⟨i, hi, he⟩ := hpos.2.1 (-k) (by omega) (by omega) hnot
      refine ⟨i, lt_of_le_of_ne hi ?_, by simpa only [sub_eq_add_neg] using he⟩
      intro h
      subst i
      omega
  have hfinite := (Set.finite_Iio N).image (x a d)
  obtain ⟨B, hB⟩ := hfinite.bddAbove
  have hnlarge (n : ℕ) (hn : B < x a d n) : N ≤ n := by
    by_contra! h
    exact (not_le_of_gt hn) (hB (show x a d n ∈ x a d '' Set.Iio N from ⟨n, h, rfl⟩))
  have hnew (n : ℕ) (hn : B < x a d n) (m : ℕ) :
      ∀ j ≤ n, x a d j ≠ x a d n + ((m : ℤ) + 1) * k := by
    induction m with
    | zero =>
      intro j hj he
      have hlarge : B < x a d j := by simp at he; omega
      obtain ⟨i, hi, ei⟩ := hprevious j (hnlarge j hlarge)
      have heq : x a d i = x a d n := by simp at he; omega
      have hi' := x_injective a d heq
      omega
    | succ m ih =>
      intro j hj he
      have hmul : 0 ≤ ((↑(m + 1) : ℤ) + 1) * k :=
        mul_nonneg (by positivity) hk.le
      have hlarge : B < x a d j := by omega
      obtain ⟨i, hi, ei⟩ := hprevious j (hnlarge j hlarge)
      apply ih i (by omega)
      rw [ei, he]
      push_cast
      ring
  obtain ⟨T, hT⟩ := x_eventually_gt a d ha B
  let U := max T N
  obtain ⟨K, hK⟩ := ((Set.finite_Iic U).image (y a d)).bddAbove
  obtain ⟨r, hr⟩ := exists_nat_gt K
  let q := ((r : ℤ) + 2) * k
  have hq : 0 < q := by dsimp [q]; positivity
  have hqK : K < q := by
    have h := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ k by omega)
      (show 0 ≤ (r : ℤ) + 2 by positivity)
    dsimp [q]
    omega
  have hqused (i : ℕ) : y a d i ≠ q := by
    intro hi
    by_cases hie : i ≤ U
    · have hb := hK (show y a d i ∈ y a d '' Set.Iic U from ⟨i, hie, rfl⟩)
      omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hNU : N ≤ U := le_max_right _ _
      have hTU : T ≤ U := le_max_left _ _
      obtain ⟨s, hs, he⟩ := hprevious (j + 1) (by omega)
      apply hnew j (hT j (by omega)) r s (by omega)
      rw [he, step_eq, hi]
      dsimp [q]
      ring
  obtain ⟨W, hW⟩ := y_eventually_outside a d 0 q
  obtain ⟨n, hn, hp⟩ := exists_forward_after a d ha (max T W)
  have hTn : T ≤ n := (le_max_left _ _).trans hn
  have hWn : W ≤ n := (le_max_right _ _).trans hn
  rcases step_choice a d n with hneg | hpos
  · omega
  · have hbound := hpos.2.2 q hq (fun i _ => hqused i)
      (by simpa only [q, Nat.cast_succ, add_assoc, one_add_one_eq_two] using
        hnew n (hT n hTn) (r + 1))
    have hout := hW (n + 1) (by omega)
    omega

private theorem exists_negative_after (a d : ℤ) (ha : 0 ≤ a) (N : ℕ) :
    ∃ i > N, y a d i < 0 := by
  obtain ⟨B, hB⟩ := ((Set.finite_Iic N).image (y a d)).bddBelow
  obtain ⟨i, hi⟩ := negative_difference_surjective a d ha (min 0 B - 1) (by omega)
  refine ⟨i, lt_of_not_ge fun hiN => ?_, by omega⟩
  have h := hB (show y a d i ∈ y a d '' Set.Iic N from ⟨i, hiN, rfl⟩)
  omega

/-- A permanently omitted positive position forces the excess of negative over positive
differences to tend to infinity. Counts include the initial difference. -/
theorem sign_drift_of_missing_position (a d m : ℤ) (ha : 0 ≤ a) (hm : 0 < m)
    (hmissing : ∀ i, x a d i ≠ m) (C : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      ((Finset.range (n + 1)).filter fun i => 0 < y a d i).card + C <
        ((Finset.range (n + 1)).filter fun i => y a d i < 0).card := by
  classical
  obtain ⟨L, hL⟩ := x_eventually_gt a d ha m
  let f (i : ℕ) := m - x a d (i - 1)
  have hlate (i : ℕ) (hi : L < i) : f i < 0 := by
    have h := hL (i - 1) (by omega)
    dsimp [f]
    omega
  have hprior (i : ℕ) (hi : L < i) (hpos : 0 < y a d i) :
      ∃ j ≤ i - 1, y a d j = f i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hn := hlate (k + 1) hi
    simp only [f, Nat.add_sub_cancel] at hn ⊢
    by_contra! h
    rcases step_choice a d k with hneg | hstep
    · exact (not_lt_of_gt hpos) hneg.1
    · obtain ⟨j, _, hj⟩ := hstep.2.1 (m - x a d k) (by omega) hn h
      exact hmissing j (by omega)
  have hInf : {i : ℕ | L < i ∧ y a d i < 0}.Infinite := by
    apply Set.infinite_iff_exists_gt.2
    intro b
    obtain ⟨i, hi, hneg⟩ := exists_negative_after a d ha (max L b)
    exact ⟨i, ⟨by omega, hneg⟩, by omega⟩
  obtain ⟨S, hS, hScard⟩ := hInf.exists_subset_card_eq (L + 1 + C + 1)
  have hS' (i : ℕ) (hi : i ∈ S) : L < i ∧ y a d i < 0 := hS hi
  have hbounded (E : Finset ℕ) :
      (∀ i ∈ E, L < i ∧ y a d i < 0) → ∃ U : ℕ, ∀ i ∈ E, ∃ j ≤ U, y a d j = f i := by
    induction E using Finset.induction_on with
    | empty => exact fun _ => ⟨0, by simp⟩
    | @insert i T _ ih =>
      intro hT
      obtain ⟨B, hB⟩ := ih (fun j hj => hT j (Finset.mem_insert_of_mem hj))
      obtain ⟨j, hj⟩ := negative_difference_surjective a d ha (f i)
        (hlate i (hT i (Finset.mem_insert_self i T)).1)
      refine ⟨max B j, fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact ⟨j, le_max_right _ _, hj⟩
      · obtain ⟨e, he, heq⟩ := hB k hk
        exact ⟨e, he.trans (le_max_left _ _), heq⟩
  obtain ⟨U, hU⟩ := hbounded S hS'
  refine ⟨U, fun n hn => ?_⟩
  let P := (Finset.range (n + 1)).filter fun i => 0 < y a d i
  let Q := (Finset.range (n + 1)).filter fun i => y a d i < 0
  let T := P.filter fun i => L < i
  change P.card + C < Q.card
  have hP : P ⊆ Finset.range (L + 1) ∪ T := by
    intro i hi
    by_cases h : L < i
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_range.2 (by omega))
  have hPcard := (Finset.card_le_card hP).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hPcard
  have hdisj : Disjoint S T := by
    refine Finset.disjoint_left.2 fun i hi hj => ?_
    have hneg := (hS' i hi).2
    have hpos := (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).2
    omega
  have hall (i : ℕ) (hi : i ∈ S ∪ T) : L < i ∧ ∃ j ≤ n, y a d j = f i := by
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨j, hj, he⟩ := hU i hi
      exact ⟨(hS' i hi).1, j, hj.trans hn, he⟩
    · obtain ⟨hip, hil⟩ := Finset.mem_filter.1 hi
      obtain ⟨hin, hipos⟩ := Finset.mem_filter.1 hip
      obtain ⟨j, hj, heq⟩ := hprior i hil hipos
      have := Finset.mem_range.1 hin
      exact ⟨hil, j, by omega, heq⟩
  have hf : Set.InjOn f ↑(S ∪ T) := by
    intro i hi j hj hij
    have hil := (hall i hi).1
    have hjl := (hall j hj).1
    have he : x a d (i - 1) = x a d (j - 1) := by dsimp [f] at hij; omega
    have := x_injective a d he
    omega
  have hsub : (S ∪ T).image f ⊆ Q.image (y a d) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hil, j, hj, hej⟩ := hall i hi
    refine Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩, hej⟩
    rw [hej]
    exact hlate i hil
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hf, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (y_injective a d), hScard] at hcard
  omega

private theorem x_succ_positive (a d : ℤ) (ha : 0 ≤ a) (n : ℕ) :
    0 < x a d (n + 1) := by
  rcases step_choice a d n with hn | hp
  · omega
  · rw [step_eq]
    have hx := x_nonneg a d ha n
    omega

private theorem y_succ_ne_zero (a d : ℤ) (n : ℕ) : y a d (n + 1) ≠ 0 := by
  rcases step_choice a d n with hn | hp
  · omega
  · omega

end OMA.S_oeis_a257881

namespace OMA.R_oeis_a257881_R1

open OMA.S_oeis_a257881

/-- The excess of negative over positive differences is bounded along arbitrarily late prefixes. -/
def H1 : Prop :=
  ∀ a d : ℤ, 0 ≤ a → ∃ C : ℕ, ∀ N : ℕ, ∃ n ≥ N,
    ((Finset.range (n + 1)).filter fun i => y a d i < 0).card ≤
      ((Finset.range (n + 1)).filter fun i => 0 < y a d i).card + C

/-- For nonnegative starting differences, every positive difference eventually occurs. -/
def H2 : Prop :=
  ∀ a d z : ℤ, 0 ≤ a → 0 ≤ d → 0 < z → ∃ n : ℕ, y a d n = z

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257881.main := by
  intro h1 h2 a d ha
  have hx_surj (m : ℤ) (hm : 0 < m) : ∃ n, x a d n = m := by
    by_contra! hmiss
    obtain ⟨C, hC⟩ := h1 a d ha
    obtain ⟨N, hN⟩ := sign_drift_of_missing_position a d m ha hm hmiss C
    obtain ⟨n, hn, h⟩ := hC N
    exact (not_lt_of_ge h) (hN n hn)
  have hy_surj (m : ℤ) (hd : 0 ≤ d) (hm : m ≠ 0) : ∃ n, y a d n = m := by
    rcases lt_or_gt_of_ne hm with h | h
    · exact negative_difference_surjective a d ha m h
    · exact h2 a d m ha hd h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ha0
    refine ⟨fun i _ => x_nonneg a d ha i, (x_injective a d).injOn, ?_⟩
    intro m hm
    change 0 ≤ m at hm
    rcases hm.eq_or_lt with hm | hm
    · exact ⟨0, Set.mem_univ _, ha0.trans hm⟩
    · obtain ⟨i, hi⟩ := hx_surj m hm
      exact ⟨i, Set.mem_univ _, hi⟩
  · intro ha'
    refine ⟨?_, (x_injective a d).injOn, ?_⟩
    · intro i _
      cases i with
      | zero => exact ha'
      | succ i => exact x_succ_positive a d ha i
    · intro m hm
      obtain ⟨i, hi⟩ := hx_surj m hm
      exact ⟨i, Set.mem_univ _, hi⟩
  · intro hd
    refine ⟨fun _ _ => Set.mem_univ _, (y_injective a d).injOn, ?_⟩
    intro m _
    by_cases hm : m = 0
    · exact ⟨0, Set.mem_univ _, hd.trans hm.symm⟩
    · obtain ⟨i, hi⟩ := hy_surj m (by omega) hm
      exact ⟨i, Set.mem_univ _, hi⟩
  · intro hd
    refine ⟨?_, (y_injective a d).injOn, ?_⟩
    · intro i _
      cases i with
      | zero => exact ne_of_gt hd
      | succ i => exact y_succ_ne_zero a d i
    · intro m hm
      obtain ⟨i, hi⟩ := hy_surj m hd.le hm
      exact ⟨i, Set.mem_univ _, hi⟩

end OMA.R_oeis_a257881_R1

