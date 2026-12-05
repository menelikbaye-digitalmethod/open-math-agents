import OMAStatements.S_oeis_a241870

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace A241870Proof

open Filter Topology

/-! ### Part 1: Compositions, finiteness, and `Comp2` recurrence -/

def Comp (n : ℕ) : Set (List ℕ) :=
  {l : List ℕ | (∀ x ∈ l, 0 < x) ∧ l.sum = n}

def Comp2 (r : ℕ) : Set (List ℕ) :=
  {l : List ℕ | (∀ x ∈ l, 2 ≤ x) ∧ l.sum = r}

noncomputable def b (r : ℕ) : ℕ := Set.ncard (Comp2 r)

lemma comp_finite : ∀ n : ℕ, (Comp n).Finite := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hsub : Comp n ⊆ {[]} ∪ ⋃ h ∈ (Finset.Icc 1 n : Set ℕ), (fun t => h :: t) '' Comp (n - h) := by
      intro l hl
      cases l with
      | nil => exact Or.inl rfl
      | cons h t =>
        right
        rcases hl with ⟨hpos, hsum⟩
        have hh : 0 < h := hpos h (List.mem_cons_self ..)
        have hsum' : h + t.sum = n := by simpa using hsum
        refine Set.mem_iUnion₂.mpr ⟨h, ?_, t, ⟨?_, ?_⟩, rfl⟩
        · simp only [Finset.mem_coe, Finset.mem_Icc]
          omega
        · intro x hx; exact hpos x (List.mem_cons_of_mem h hx)
        · omega
    refine Set.Finite.subset (Set.Finite.union (Set.finite_singleton _) ?_) hsub
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun h hh => ?_
    simp only [Finset.mem_coe, Finset.mem_Icc] at hh
    exact Set.Finite.image _ (ih (n - h) (by omega))

lemma comp2_subset_comp (r : ℕ) : Comp2 r ⊆ Comp r := by
  intro l ⟨h2, hs⟩
  exact ⟨fun x hx => by have := h2 x hx; omega, hs⟩

lemma comp2_finite (r : ℕ) : (Comp2 r).Finite :=
  (comp_finite r).subset (comp2_subset_comp r)

lemma b_zero : b 0 = 1 := by
  have h : Comp2 0 = {[]} := by
    ext l
    simp only [Comp2, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h2, hs⟩
      cases l with
      | nil => rfl
      | cons a t =>
        have ha := h2 a (List.mem_cons_self ..)
        simp at hs
        omega
    · rintro rfl
      simp
  simp [b, h]

lemma b_one : b 1 = 0 := by
  have h : Comp2 1 = ∅ := by
    ext l
    simp only [Comp2, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h2, hs⟩
    cases l with
    | nil => simp at hs
    | cons a t =>
      have ha := h2 a (List.mem_cons_self ..)
      simp at hs
      omega
  simp [b, h]

lemma b_add_two (r : ℕ) : b (r + 2) = b (r + 1) + b r := by
  let f1 : List ℕ → List ℕ := fun t => 2 :: t
  let f2 : List ℕ → List ℕ := fun l => match l with
    | [] => []
    | h :: t => (h + 1) :: t
  have hunion : Comp2 (r + 2) = f2 '' Comp2 (r + 1) ∪ f1 '' Comp2 r := by
    ext l
    constructor
    · rintro ⟨h2, hs⟩
      cases l with
      | nil => simp at hs
      | cons h t =>
        have hh : 2 ≤ h := h2 h (List.mem_cons_self ..)
        have ht : ∀ x ∈ t, 2 ≤ x := fun x hx => h2 x (List.mem_cons_of_mem h hx)
        simp only [List.sum_cons] at hs
        by_cases hEq : h = 2
        · right
          refine ⟨t, ⟨ht, by omega⟩, ?_⟩
          simp [f1, hEq]
        · left
          refine ⟨(h - 1) :: t, ⟨?_, ?_⟩, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · omega
            · exact ht x hx
          · simp only [List.sum_cons]; omega
          · simp only [f2]; congr 1; omega
    · rintro (⟨l', ⟨h2, hs⟩, rfl⟩ | ⟨t, ⟨h2, hs⟩, rfl⟩)
      · cases l' with
        | nil => simp at hs
        | cons h t =>
          simp only [List.sum_cons] at hs
          refine ⟨?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · have := h2 h (List.mem_cons_self ..); omega
            · exact h2 x (List.mem_cons_of_mem h hx)
          · simp only [f2, List.sum_cons]; omega
      · refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact h2 x hx
        · simp only [f1, List.sum_cons]; omega
  have hdisj : Disjoint (f2 '' Comp2 (r + 1)) (f1 '' Comp2 r) := by
    rw [Set.disjoint_left]
    rintro l ⟨l', ⟨h2, hs⟩, rfl⟩ ⟨t, _, heq⟩
    cases l' with
    | nil => simp at hs
    | cons h t' =>
      have hh : 2 ≤ h := h2 h (List.mem_cons_self ..)
      simp only [f1, f2, List.cons.injEq] at heq
      omega
  have hf1_inj : Set.InjOn f1 (Comp2 r) := fun _ _ _ _ h => (List.cons.inj h).2
  have hf2_inj : Set.InjOn f2 (Comp2 (r + 1)) := by
    rintro l1 ⟨_, hs1⟩ l2 ⟨_, hs2⟩ heq
    cases l1 with
    | nil => simp at hs1
    | cons h1 t1 =>
      cases l2 with
      | nil => simp at hs2
      | cons h2 t2 =>
        simp only [f2, List.cons.injEq] at heq
        obtain ⟨hh, ht⟩ := heq
        congr 1; omega
  unfold b
  rw [hunion, Set.ncard_union_eq hdisj ((comp2_finite _).image _) ((comp2_finite _).image _),
    hf2_inj.ncard_image, hf1_inj.ncard_image]

/-! ### Part 2: Binet's formula for `b r` and error bound -/

noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def ψ : ℝ := (1 - Real.sqrt 5) / 2

lemma sqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)

lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  have h : (2 : ℝ) ^ 2 < (5 : ℝ) := by norm_num
  nlinarith [sqrt5_sq, sqrt5_pos]

lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  have h : (5 : ℝ) < (3 : ℝ) ^ 2 := by norm_num
  nlinarith [sqrt5_sq, sqrt5_pos]

lemma φ_gt_one : 1 < φ := by
  unfold φ
  linarith [sqrt5_gt_two]

lemma φ_pos : 0 < φ := by linarith [φ_gt_one]

lemma φ_sq : φ ^ 2 = φ + 1 := by
  unfold φ
  nlinarith [sqrt5_sq]

lemma ψ_sq : ψ ^ 2 = ψ + 1 := by
  unfold ψ
  nlinarith [sqrt5_sq]

lemma φ_mul_ψ : φ * ψ = -1 := by
  unfold φ ψ
  nlinarith [sqrt5_sq]

lemma ψ_ne_zero : ψ ≠ 0 := by
  intro h
  have := φ_mul_ψ
  rw [h, mul_zero] at this
  norm_num at this

lemma abs_ψ_lt_one : |ψ| < 1 := by
  unfold ψ
  rw [abs_lt]
  constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three]

lemma b_binet : ∀ r : ℕ, (b r : ℝ) = (φ ^ ((r : ℤ) - 1) - ψ ^ ((r : ℤ) - 1)) / Real.sqrt 5 := by
  have hφ_inv : φ ^ (-1 : ℤ) = -ψ := by
    rw [zpow_neg_one]
    have h := φ_mul_ψ
    field_simp [ne_of_gt φ_pos]
    linarith
  have hψ_inv : ψ ^ (-1 : ℤ) = -φ := by
    rw [zpow_neg_one]
    have h := φ_mul_ψ
    field_simp [ψ_ne_zero]
    linarith
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 =>
      rw [b_zero]
      simp only [Nat.cast_one, Nat.cast_zero, zero_sub, hφ_inv, hψ_inv]
      unfold φ ψ
      field_simp [ne_of_gt sqrt5_pos]
      ring
    | 1 =>
      rw [b_one]
      simp
    | r + 2 =>
      rw [b_add_two, Nat.cast_add, ih (r + 1) (by omega), ih r (by omega)]
      have hφ_rec : φ ^ (((r + 2 : ℕ) : ℤ) - 1) = φ ^ (((r + 1 : ℕ) : ℤ) - 1) + φ ^ ((r : ℤ) - 1) := by
        have h1 : (((r + 2 : ℕ) : ℤ) - 1) = ((r : ℤ) - 1) + 2 := by push_cast; ring
        have h2 : (((r + 1 : ℕ) : ℤ) - 1) = ((r : ℤ) - 1) + 1 := by push_cast; ring
        rw [h1, h2, zpow_add₀ (ne_of_gt φ_pos), zpow_add₀ (ne_of_gt φ_pos)]
        have : φ ^ (2 : ℤ) = φ + 1 := by simpa using φ_sq
        rw [this, zpow_one]; ring
      have hψ_rec : ψ ^ (((r + 2 : ℕ) : ℤ) - 1) = ψ ^ (((r + 1 : ℕ) : ℤ) - 1) + ψ ^ ((r : ℤ) - 1) := by
        have h1 : (((r + 2 : ℕ) : ℤ) - 1) = ((r : ℤ) - 1) + 2 := by push_cast; ring
        have h2 : (((r + 1 : ℕ) : ℤ) - 1) = ((r : ℤ) - 1) + 1 := by push_cast; ring
        rw [h1, h2, zpow_add₀ ψ_ne_zero, zpow_add₀ ψ_ne_zero]
        have : ψ ^ (2 : ℤ) = ψ + 1 := by simpa using ψ_sq
        rw [this, zpow_one]; ring
      rw [hφ_rec, hψ_rec]
      ring

noncomputable def A (r : ℕ) : ℝ := φ ^ ((r : ℤ) - 1) / Real.sqrt 5
noncomputable def e (r : ℕ) : ℝ := (b r : ℝ) - A r

lemma A_nonneg (r : ℕ) : 0 ≤ A r :=
  div_nonneg (zpow_nonneg (le_of_lt φ_pos) _) (le_of_lt sqrt5_pos)

lemma A_le_φ_pow (r : ℕ) : A r ≤ φ ^ r := by
  unfold A
  have h1 : φ ^ ((r : ℤ) - 1) ≤ φ ^ (r : ℤ) :=
    zpow_le_zpow_right₀ (le_of_lt φ_gt_one) (by omega)
  have h2 : φ ^ (r : ℤ) = φ ^ r := zpow_natCast φ r
  have h3 : (1 : ℝ) ≤ Real.sqrt 5 := by linarith [sqrt5_gt_two]
  calc φ ^ ((r : ℤ) - 1) / Real.sqrt 5
      ≤ φ ^ ((r : ℤ) - 1) / 1 :=
        div_le_div_of_nonneg_left (zpow_nonneg (le_of_lt φ_pos) _) (by norm_num) h3
    _ = φ ^ ((r : ℤ) - 1) := div_one _
    _ ≤ φ ^ r := by linarith

lemma abs_e_le_one (r : ℕ) : |e r| ≤ 1 := by
  have he : e r = - ψ ^ ((r : ℤ) - 1) / Real.sqrt 5 := by
    unfold e A
    rw [b_binet r]
    ring
  rw [he, abs_div, abs_neg, abs_of_pos sqrt5_pos]
  rw [div_le_one sqrt5_pos]
  cases r with
  | zero =>
    simp only [Nat.cast_zero, zero_sub]
    have hψ_inv : ψ ^ (-1 : ℤ) = -φ := by
      rw [zpow_neg_one]
      have h := φ_mul_ψ
      field_simp [ψ_ne_zero]
      linarith
    rw [hψ_inv, abs_neg, abs_of_pos φ_pos]
    unfold φ
    linarith [sqrt5_gt_two]
  | succ r =>
    have hcast : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by push_cast; ring
    rw [hcast, zpow_natCast, abs_pow]
    have h1 : |ψ| ^ r ≤ 1 := pow_le_one₀ (abs_nonneg _) (le_of_lt abs_ψ_lt_one)
    linarith [sqrt5_gt_two]

lemma sum_φ_pow_le (n : ℕ) : ∑ r ∈ Finset.range n, φ ^ r ≤ 3 * φ ^ n := by
  have hgeom : (φ - 1) * ∑ r ∈ Finset.range n, φ ^ r = φ ^ n - 1 := by
    rw [mul_comm]
    simpa [mul_comm] using geom_sum_mul φ n
  have hφ1 : (1 : ℝ) / 2 < φ - 1 := by
    unfold φ
    linarith [sqrt5_gt_two]
  have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.range n, φ ^ r :=
    Finset.sum_nonneg fun _ _ => pow_nonneg (le_of_lt φ_pos) _
  have hpow_nonneg : 0 ≤ φ ^ n := pow_nonneg (le_of_lt φ_pos) _
  nlinarith

/-! ### Part 3: Splitting `a k n` into `S1 k n` (`m = 1`) and `S2 k n` (`m ≥ 2`) -/

def S (k n : ℕ) : Set (List ℕ) :=
  {l : List ℕ | (∀ x ∈ l, 0 < x) ∧ l.sum = n ∧
    ∃ m : ℕ, 0 < m ∧ (∀ x ∈ l, m ≤ x) ∧ l.count m = k}

def S1 (k n : ℕ) : Set (List ℕ) :=
  {l : List ℕ | (∀ x ∈ l, 0 < x) ∧ l.sum = n ∧ l.count 1 = k}

def S2 (k n : ℕ) : Set (List ℕ) :=
  {l : List ℕ | (∀ x ∈ l, 2 ≤ x) ∧ l.sum = n ∧
    ∃ m : ℕ, 2 ≤ m ∧ (∀ x ∈ l, m ≤ x) ∧ l.count m = k}

noncomputable def c (k n : ℕ) : ℕ := Set.ncard (S1 k n)

lemma S1_finite (k n : ℕ) : (S1 k n).Finite :=
  (comp_finite n).subset fun _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩

lemma S2_subset_comp2 (k n : ℕ) : S2 k n ⊆ Comp2 n :=
  fun _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩

lemma S2_finite (k n : ℕ) : (S2 k n).Finite :=
  (comp2_finite n).subset (S2_subset_comp2 k n)

lemma a_eq_c_add_S2 {k : ℕ} (hk : 0 < k) (n : ℕ) :
    OMA.S_oeis_a241870.a k n = c k n + Set.ncard (S2 k n) := by
  have hunion : S k n = S1 k n ∪ S2 k n := by
    ext l
    constructor
    · rintro ⟨hpos, hsum, m, hm, hle, hcnt⟩
      by_cases hm1 : m = 1
      · subst hm1
        exact Or.inl ⟨hpos, hsum, hcnt⟩
      · right
        have hm2 : 2 ≤ m := by omega
        exact ⟨fun x hx => le_trans hm2 (hle x hx), hsum, m, hm2, hle, hcnt⟩
    · rintro (⟨hpos, hsum, hcnt⟩ | ⟨h2, hsum, m, hm2, hle, hcnt⟩)
      · exact ⟨hpos, hsum, 1, by omega, fun x hx => hpos x hx, hcnt⟩
      · exact ⟨fun x hx => by have := h2 x hx; omega, hsum, m, by omega, hle, hcnt⟩
  have hdisj : Disjoint (S1 k n) (S2 k n) := by
    rw [Set.disjoint_left]
    rintro l ⟨_, _, hcnt⟩ ⟨h2, _, _⟩
    have hmem : 1 ∈ l := List.count_pos_iff.mp (by omega)
    have := h2 1 hmem
    omega
  change Set.ncard (S k n) = Set.ncard (S1 k n) + Set.ncard (S2 k n)
  rw [hunion, Set.ncard_union_eq hdisj (S1_finite k n) (S2_finite k n)]

lemma ncard_S2_le_b (k n : ℕ) : Set.ncard (S2 k n) ≤ b n :=
  Set.ncard_le_ncard (S2_subset_comp2 k n) (comp2_finite n)

/-! ### Part 4: Convolution recurrence for `c k n` -/

lemma c_zero (n : ℕ) : c 0 n = b n := by
  have h : S1 0 n = Comp2 n := by
    ext l
    simp only [S1, Comp2, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hpos, hsum, hcnt⟩
      refine ⟨fun x hx => ?_, hsum⟩
      have hxpos := hpos x hx
      have hxne : x ≠ 1 := by
        intro hx1
        subst hx1
        have := List.count_pos_iff.mpr hx
        omega
      omega
    · rintro ⟨h2, hsum⟩
      refine ⟨fun x hx => by have := h2 x hx; omega, hsum, ?_⟩
      rw [List.count_eq_zero]
      intro hmem
      have := h2 1 hmem
      omega
  simp [c, b, h]

lemma append_cons_one_inj :
    ∀ {l1 l1' l2 l2' : List ℕ},
      (∀ x ∈ l1, 2 ≤ x) → (∀ x ∈ l1', 2 ≤ x) →
      l1 ++ 1 :: l2 = l1' ++ 1 :: l2' → l1 = l1' ∧ l2 = l2' := by
  intro l1
  induction l1 with
  | nil =>
    intro l1' l2 l2' _ h1' heq
    cases l1' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, true_and] at heq
      exact ⟨rfl, heq⟩
    | cons a t =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      have := h1' a (List.mem_cons_self ..)
      omega
  | cons a t ih =>
    intro l1' l2 l2' h1 h1' heq
    cases l1' with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      have := h1 a (List.mem_cons_self ..)
      omega
    | cons a' t' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨ha, htail⟩ := heq
      obtain ⟨ht, h2⟩ := ih (fun x hx => h1 x (List.mem_cons_of_mem a hx))
        (fun x hx => h1' x (List.mem_cons_of_mem a' hx)) htail
      exact ⟨by rw [ha, ht], h2⟩

lemma split_at_first_one :
    ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → 1 ∈ l →
      ∃ l1 l2 : List ℕ, (∀ x ∈ l1, 2 ≤ x) ∧ l = l1 ++ 1 :: l2 := by
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons a t ih =>
    intro hpos hmem
    by_cases ha : a = 1
    · subst ha
      exact ⟨[], t, by simp, rfl⟩
    · have ha2 : 2 ≤ a := by have := hpos a (List.mem_cons_self ..); omega
      have hmem' : 1 ∈ t := by
        rcases List.mem_cons.mp hmem with h1 | h1
        · exact absurd h1.symm ha
        · exact h1
      obtain ⟨l1, l2, hl1, ht⟩ := ih (fun x hx => hpos x (List.mem_cons_of_mem a hx)) hmem'
      refine ⟨a :: l1, l2, ?_, by simp [ht]⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha2
      · exact hl1 x hx

lemma ncard_biUnion_finset_eq {α β : Type*} [DecidableEq α]
    (s : Finset α) (f : α → Set β)
    (hfin : ∀ i ∈ s, (f i).Finite)
    (hdisj : Set.PairwiseDisjoint (s : Set α) f) :
    Set.ncard (⋃ i ∈ (s : Set α), f i) = ∑ i ∈ s, Set.ncard (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
    have hdisj' : Disjoint (f a) (⋃ i ∈ (s : Set α), f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi))
        (fun h => ha (h ▸ hi))
    have hfin_a : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfin_s : ∀ i ∈ s, (f i).Finite := fun i hi => hfin i (Finset.mem_insert_of_mem hi)
    have hfin_u : (⋃ i ∈ (s : Set α), f i).Finite := Set.Finite.biUnion (Finset.finite_toSet s) hfin_s
    rw [Set.ncard_union_eq hdisj' hfin_a hfin_u, ih hfin_s (hdisj.subset (Finset.subset_insert a s))]

lemma c_succ (k n : ℕ) : c (k + 1) n = ∑ r ∈ Finset.range n, b r * c k (n - 1 - r) := by
  let g : List ℕ × List ℕ → List ℕ := fun p => p.1 ++ 1 :: p.2
  let piece : ℕ → Set (List ℕ) := fun r => g '' (Comp2 r ×ˢ S1 k (n - 1 - r))
  have hunion : S1 (k + 1) n = ⋃ r ∈ (Finset.range n : Set ℕ), piece r := by
    ext l
    constructor
    · rintro ⟨hpos, hsum, hcnt⟩
      have h1 : 1 ∈ l := List.count_pos_iff.mp (by omega)
      obtain ⟨l1, l2, hl1, rfl⟩ := split_at_first_one l hpos h1
      have hsum' : l1.sum + 1 + l2.sum = n := by
        simpa [List.sum_append, List.sum_cons, add_assoc] using hsum
      have hl1_cnt : l1.count 1 = 0 := by
        rw [List.count_eq_zero]
        intro hm; have := hl1 1 hm; omega
      have hl2_cnt : l2.count 1 = k := by
        rw [List.count_append, List.count_cons_self, hl1_cnt, zero_add] at hcnt
        omega
      refine Set.mem_iUnion₂.mpr ⟨l1.sum, ?_, (l1, l2), ⟨⟨hl1, rfl⟩, ⟨?_, ?_, hl2_cnt⟩⟩, rfl⟩
      · simp only [Finset.mem_coe, Finset.mem_range]; omega
      · intro x hx; exact hpos x (List.mem_append_right l1 (List.mem_cons_of_mem 1 hx))
      · dsimp only; omega
    · intro hl
      rcases Set.mem_iUnion₂.mp hl with ⟨r, hr, ⟨l1, l2⟩, ⟨⟨hl1, hs1⟩, ⟨hl2pos, hs2, hcnt2⟩⟩, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_range] at hr
      dsimp only at hl1 hs1 hl2pos hs2 hcnt2
      have hl1_cnt : l1.count 1 = 0 := by
        rw [List.count_eq_zero]
        intro hm; have := hl1 1 hm; omega
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · have := hl1 x hx1; omega
        · rcases List.mem_cons.mp hx2 with rfl | hx2'
          · omega
          · exact hl2pos x hx2'
      · simp only [g, List.sum_append, List.sum_cons]; omega
      · simp only [g, List.count_append, List.count_cons_self, hl1_cnt, hcnt2, zero_add]
  have hfin : ∀ r ∈ Finset.range n, (piece r).Finite := fun r _ =>
    ((comp2_finite r).prod (S1_finite k (n - 1 - r))).image g
  have hdisj : Set.PairwiseDisjoint (Finset.range n : Set ℕ) piece := by
    intro r1 _ r2 _ hne
    change Disjoint (piece r1) (piece r2)
    rw [Set.disjoint_left]
    rintro l ⟨⟨l1, l2⟩, ⟨⟨h1, hs1⟩, _⟩, rfl⟩ ⟨⟨l1', l2'⟩, ⟨⟨h1', hs1'⟩, _⟩, heq⟩
    obtain ⟨hl1, _⟩ := append_cons_one_inj h1' h1 heq
    exact hne (by rw [← hs1, ← hs1', hl1])
  have hcard : ∀ r ∈ Finset.range n, Set.ncard (piece r) = b r * c k (n - 1 - r) := by
    intro r _
    have hinj : Set.InjOn g (Comp2 r ×ˢ S1 k (n - 1 - r)) := by
      rintro ⟨l1, l2⟩ ⟨⟨h1, _⟩, _⟩ ⟨l1', l2'⟩ ⟨⟨h1', _⟩, _⟩ heq
      obtain ⟨e1, e2⟩ := append_cons_one_inj h1 h1' heq
      exact Prod.ext e1 e2
    rw [hinj.ncard_image, Set.ncard_prod]
    rfl
  unfold c
  rw [hunion, ncard_biUnion_finset_eq (Finset.range n) piece hfin hdisj]
  exact Finset.sum_congr rfl hcard

/-! ### Part 5: Exact main term `P k n` and induction on `k` -/

noncomputable def P (k n : ℕ) : ℝ :=
  (n.choose k : ℝ) * φ ^ ((n : ℤ) - 2 * (k : ℤ) - 1) / (Real.sqrt 5 ^ (k + 1))

lemma hockey_stick (k n : ℕ) :
    ∑ r ∈ Finset.range n, (n - 1 - r).choose k = n.choose (k + 1) := by
  have h1 : ∑ r ∈ Finset.range n, (n - 1 - r).choose k = ∑ m ∈ Finset.range n, m.choose k := by
    simpa using Finset.sum_range_reflect (fun m => m.choose k) n
  rw [h1]
  clear h1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    ring

lemma P_succ_eq_sum (k n : ℕ) :
    P (k + 1) n = ∑ r ∈ Finset.range n, A r * P k (n - 1 - r) := by
  have hterm : ∀ r ∈ Finset.range n,
      A r * P k (n - 1 - r) =
        ((n - 1 - r).choose k : ℝ) * (φ ^ ((n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) - 1) / Real.sqrt 5 ^ (k + 2)) := by
    intro r hr
    rw [Finset.mem_range] at hr
    unfold A P
    have hexp : ((r : ℤ) - 1) + (((n - 1 - r : ℕ) : ℤ) - 2 * (k : ℤ) - 1) =
        (n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) - 1 := by
      have hcast : ((n - 1 - r : ℕ) : ℤ) = (n : ℤ) - 1 - (r : ℤ) := by omega
      rw [hcast]; push_cast; ring
    have hpow : φ ^ ((r : ℤ) - 1) * φ ^ (((n - 1 - r : ℕ) : ℤ) - 2 * (k : ℤ) - 1) =
        φ ^ ((n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) - 1) := by
      rw [← zpow_add₀ (ne_of_gt φ_pos), hexp]
    have hsq : Real.sqrt 5 * Real.sqrt 5 ^ (k + 1) = Real.sqrt 5 ^ (k + 2) := by
      rw [← pow_succ']
    calc (φ ^ ((r : ℤ) - 1) / Real.sqrt 5) *
          (((n - 1 - r).choose k : ℝ) * φ ^ (((n - 1 - r : ℕ) : ℤ) - 2 * (k : ℤ) - 1) /
            Real.sqrt 5 ^ (k + 1))
        = ((n - 1 - r).choose k : ℝ) *
            ((φ ^ ((r : ℤ) - 1) * φ ^ (((n - 1 - r : ℕ) : ℤ) - 2 * (k : ℤ) - 1)) /
              (Real.sqrt 5 * Real.sqrt 5 ^ (k + 1))) := by ring
      _ = ((n - 1 - r).choose k : ℝ) *
            (φ ^ ((n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) - 1) / Real.sqrt 5 ^ (k + 2)) := by
          rw [hpow, hsq]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hhs : ∑ r ∈ Finset.range n, ((n - 1 - r).choose k : ℝ) = (n.choose (k + 1) : ℝ) := by
    exact_mod_cast hockey_stick k n
  rw [hhs]
  unfold P
  ring

lemma P_nonneg (k n : ℕ) : 0 ≤ P k n := by
  unfold P
  positivity [φ_pos, sqrt5_pos]

lemma P_le (k n : ℕ) : P k n ≤ ((n : ℝ) + 1) ^ k * φ ^ n := by
  unfold P
  have hch_nat : n.choose k ≤ n ^ k := by
    have h1 : k.factorial * n.choose k = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    have h2 : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
    have h3 : n.choose k ≤ k.factorial * n.choose k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
    omega
  have hch : (n.choose k : ℝ) ≤ ((n : ℝ) + 1) ^ k := by
    calc (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hch_nat
      _ ≤ ((n : ℝ) + 1) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k
  have hφ : φ ^ ((n : ℤ) - 2 * (k : ℤ) - 1) ≤ φ ^ n := by
    have h1 : φ ^ ((n : ℤ) - 2 * (k : ℤ) - 1) ≤ φ ^ (n : ℤ) :=
      zpow_le_zpow_right₀ (le_of_lt φ_gt_one) (by omega)
    simpa [zpow_natCast] using h1
  have hsq : (1 : ℝ) ≤ Real.sqrt 5 ^ (k + 1) :=
    one_le_pow₀ (by linarith [sqrt5_gt_two])
  have hnum : (n.choose k : ℝ) * φ ^ ((n : ℤ) - 2 * (k : ℤ) - 1) ≤ ((n : ℝ) + 1) ^ k * φ ^ n :=
    mul_le_mul hch hφ (zpow_nonneg (le_of_lt φ_pos) _) (pow_nonneg (by positivity) _)
  calc (n.choose k : ℝ) * φ ^ ((n : ℤ) - 2 * (k : ℤ) - 1) / Real.sqrt 5 ^ (k + 1)
      ≤ (n.choose k : ℝ) * φ ^ ((n : ℤ) - 2 * (k : ℤ) - 1) / 1 :=
        div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (le_of_lt φ_pos) _))
          (by norm_num) hsq
    _ = (n.choose k : ℝ) * φ ^ ((n : ℤ) - 2 * (k : ℤ) - 1) := div_one _
    _ ≤ ((n : ℝ) + 1) ^ k * φ ^ n := hnum

lemma c_zero_sub_P_zero (n : ℕ) : |(c 0 n : ℝ) - P 0 n| ≤ 1 := by
  rw [c_zero]
  have hP0 : P 0 n = A n := by
    unfold P A
    simp
  rw [hP0]
  exact abs_e_le_one n

lemma b_le_two_φ_pow (n : ℕ) : (b n : ℝ) ≤ 2 * φ ^ n := by
  have h1 : |(b n : ℝ) - A n| ≤ 1 := abs_e_le_one n
  have h2 : (b n : ℝ) ≤ A n + 1 := by linarith [(abs_le.mp h1).2]
  have h3 : A n ≤ φ ^ n := A_le_φ_pow n
  have h4 : (1 : ℝ) ≤ φ ^ n := one_le_pow₀ (le_of_lt φ_gt_one)
  linarith

lemma c_succ_error :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, |(c (k + 1) n : ℝ) - P (k + 1) n| ≤ C * ((n : ℝ) + 1) ^ k * φ ^ n := by
  intro k
  induction k with
  | zero =>
    refine ⟨9, by norm_num, fun n => ?_⟩
    rw [c_succ, P_succ_eq_sum]
    push_cast
    rw [← Finset.sum_sub_distrib]
    have htri : |∑ r ∈ Finset.range n, ((b r : ℝ) * (c 0 (n - 1 - r) : ℝ) - A r * P 0 (n - 1 - r))| ≤
        ∑ r ∈ Finset.range n, |(b r : ℝ) * (c 0 (n - 1 - r) : ℝ) - A r * P 0 (n - 1 - r)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ r ∈ Finset.range n,
        |(b r : ℝ) * (c 0 (n - 1 - r) : ℝ) - A r * P 0 (n - 1 - r)| ≤
          2 * φ ^ (n - 1 - r) + φ ^ r := by
      intro r _
      have hsplit : (b r : ℝ) * (c 0 (n - 1 - r) : ℝ) - A r * P 0 (n - 1 - r) =
          e r * (c 0 (n - 1 - r) : ℝ) + A r * ((c 0 (n - 1 - r) : ℝ) - P 0 (n - 1 - r)) := by
        unfold e; ring
      rw [hsplit]
      have h1 : |e r * (c 0 (n - 1 - r) : ℝ)| ≤ 2 * φ ^ (n - 1 - r) := by
        rw [abs_mul, Nat.abs_cast, c_zero]
        calc |e r| * (b (n - 1 - r) : ℝ)
            ≤ 1 * (2 * φ ^ (n - 1 - r)) :=
              mul_le_mul (abs_e_le_one r) (b_le_two_φ_pow _) (Nat.cast_nonneg _) (by norm_num)
          _ = 2 * φ ^ (n - 1 - r) := one_mul _
      have h2 : |A r * ((c 0 (n - 1 - r) : ℝ) - P 0 (n - 1 - r))| ≤ φ ^ r := by
        rw [abs_mul, abs_of_nonneg (A_nonneg r)]
        calc A r * |(c 0 (n - 1 - r) : ℝ) - P 0 (n - 1 - r)|
            ≤ φ ^ r * 1 :=
              mul_le_mul (A_le_φ_pow r) (c_zero_sub_P_zero _) (abs_nonneg _) (pow_nonneg (le_of_lt φ_pos) _)
          _ = φ ^ r := mul_one _
      exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    have hsum1 : ∑ r ∈ Finset.range n, φ ^ (n - 1 - r) ≤ 3 * φ ^ n := by
      have hrf : ∑ r ∈ Finset.range n, φ ^ (n - 1 - r) = ∑ m ∈ Finset.range n, φ ^ m := by
        simpa using Finset.sum_range_reflect (fun m => φ ^ m) n
      rw [hrf]
      exact sum_φ_pow_le n
    have hsum2 : ∑ r ∈ Finset.range n, φ ^ r ≤ 3 * φ ^ n := sum_φ_pow_le n
    calc |∑ r ∈ Finset.range n, ((b r : ℝ) * (c 0 (n - 1 - r) : ℝ) - A r * P 0 (n - 1 - r))|
        ≤ ∑ r ∈ Finset.range n, (2 * φ ^ (n - 1 - r) + φ ^ r) :=
          le_trans htri (Finset.sum_le_sum hterm)
      _ = 2 * (∑ r ∈ Finset.range n, φ ^ (n - 1 - r)) + ∑ r ∈ Finset.range n, φ ^ r := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * (3 * φ ^ n) + 3 * φ ^ n := by linarith
      _ = 9 * ((n : ℝ) + 1) ^ 0 * φ ^ n := by simp; ring
  | succ k ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    refine ⟨3 * (1 + C) + C, by linarith, fun n => ?_⟩
    have hc_le : ∀ m : ℕ, (c (k + 1) m : ℝ) ≤ (1 + C) * ((m : ℝ) + 1) ^ (k + 1) * φ ^ m := by
      intro m
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hpow_le : ((m : ℝ) + 1) ^ k ≤ ((m : ℝ) + 1) ^ (k + 1) :=
        pow_le_pow_right₀ hm1 (Nat.le_succ k)
      have h1 : (c (k + 1) m : ℝ) ≤ P (k + 1) m + C * ((m : ℝ) + 1) ^ k * φ ^ m := by
        linarith [(abs_le.mp (hC m)).2]
      have h2 : P (k + 1) m ≤ ((m : ℝ) + 1) ^ (k + 1) * φ ^ m := P_le (k + 1) m
      have h3 : C * ((m : ℝ) + 1) ^ k * φ ^ m ≤ C * ((m : ℝ) + 1) ^ (k + 1) * φ ^ m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC0)
          (pow_nonneg (le_of_lt φ_pos) m)
      linarith
    rw [c_succ, P_succ_eq_sum]
    push_cast
    rw [← Finset.sum_sub_distrib]
    have htri : |∑ r ∈ Finset.range n,
        ((b r : ℝ) * (c (k + 1) (n - 1 - r) : ℝ) - A r * P (k + 1) (n - 1 - r))| ≤
        ∑ r ∈ Finset.range n,
          |(b r : ℝ) * (c (k + 1) (n - 1 - r) : ℝ) - A r * P (k + 1) (n - 1 - r)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ r ∈ Finset.range n,
        |(b r : ℝ) * (c (k + 1) (n - 1 - r) : ℝ) - A r * P (k + 1) (n - 1 - r)| ≤
          (1 + C) * ((n : ℝ) + 1) ^ (k + 1) * φ ^ (n - 1 - r) +
            C * ((n : ℝ) + 1) ^ k * φ ^ n := by
      intro r hr
      rw [Finset.mem_range] at hr
      have hsplit : (b r : ℝ) * (c (k + 1) (n - 1 - r) : ℝ) - A r * P (k + 1) (n - 1 - r) =
          e r * (c (k + 1) (n - 1 - r) : ℝ) +
            A r * ((c (k + 1) (n - 1 - r) : ℝ) - P (k + 1) (n - 1 - r)) := by
        unfold e; ring
      rw [hsplit]
      have hmn : ((n - 1 - r : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        have : n - 1 - r ≤ n := by omega
        have : ((n - 1 - r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have h1 : |e r * (c (k + 1) (n - 1 - r) : ℝ)| ≤
          (1 + C) * ((n : ℝ) + 1) ^ (k + 1) * φ ^ (n - 1 - r) := by
        rw [abs_mul, Nat.abs_cast]
        have hp : ((n - 1 - r : ℕ) + 1 : ℝ) ^ (k + 1) ≤ ((n : ℝ) + 1) ^ (k + 1) :=
          pow_le_pow_left₀ (by positivity) hmn (k + 1)
        have hc' : (c (k + 1) (n - 1 - r) : ℝ) ≤
            (1 + C) * ((n : ℝ) + 1) ^ (k + 1) * φ ^ (n - 1 - r) :=
          le_trans (hc_le (n - 1 - r))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by linarith))
              (pow_nonneg (le_of_lt φ_pos) _))
        calc |e r| * (c (k + 1) (n - 1 - r) : ℝ)
            ≤ 1 * ((1 + C) * ((n : ℝ) + 1) ^ (k + 1) * φ ^ (n - 1 - r)) :=
              mul_le_mul (abs_e_le_one r) hc' (Nat.cast_nonneg _) (by norm_num)
          _ = (1 + C) * ((n : ℝ) + 1) ^ (k + 1) * φ ^ (n - 1 - r) := one_mul _
      have h2 : |A r * ((c (k + 1) (n - 1 - r) : ℝ) - P (k + 1) (n - 1 - r))| ≤
          C * ((n : ℝ) + 1) ^ k * φ ^ n := by
        rw [abs_mul, abs_of_nonneg (A_nonneg r)]
        have hprod : φ ^ r * φ ^ (n - 1 - r) ≤ φ ^ n := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (le_of_lt φ_gt_one) (by omega)
        have hp : (((n - 1 - r : ℕ) : ℝ) + 1) ^ k ≤ ((n : ℝ) + 1) ^ k :=
          pow_le_pow_left₀ (by positivity) hmn k
        calc A r * |(c (k + 1) (n - 1 - r) : ℝ) - P (k + 1) (n - 1 - r)|
            ≤ φ ^ r * (C * (((n - 1 - r : ℕ) : ℝ) + 1) ^ k * φ ^ (n - 1 - r)) :=
              mul_le_mul (A_le_φ_pow r) (hC (n - 1 - r)) (abs_nonneg _)
                (pow_nonneg (le_of_lt φ_pos) _)
          _ = C * (((n - 1 - r : ℕ) : ℝ) + 1) ^ k * (φ ^ r * φ ^ (n - 1 - r)) := by ring
          _ ≤ C * ((n : ℝ) + 1) ^ k * φ ^ n := by
              have hA : C * (((n - 1 - r : ℕ) : ℝ) + 1) ^ k ≤ C * ((n : ℝ) + 1) ^ k :=
                mul_le_mul_of_nonneg_left hp hC0
              exact mul_le_mul hA hprod (mul_nonneg (pow_nonneg (le_of_lt φ_pos) _)
                (pow_nonneg (le_of_lt φ_pos) _)) (mul_nonneg hC0 (pow_nonneg (by positivity) _))
      exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    have hsum1 : ∑ r ∈ Finset.range n, φ ^ (n - 1 - r) ≤ 3 * φ ^ n := by
      have hrf : ∑ r ∈ Finset.range n, φ ^ (n - 1 - r) = ∑ m ∈ Finset.range n, φ ^ m := by
        simpa using Finset.sum_range_reflect (fun m => φ ^ m) n
      rw [hrf]
      exact sum_φ_pow_le n
    have hsum2 : ∑ _r ∈ Finset.range n, (C * ((n : ℝ) + 1) ^ k * φ ^ n) ≤
        C * ((n : ℝ) + 1) ^ (k + 1) * φ ^ n := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hn : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hnn : 0 ≤ C * ((n : ℝ) + 1) ^ k * φ ^ n := by
        exact mul_nonneg (mul_nonneg hC0 (pow_nonneg (by positivity) _))
          (pow_nonneg (le_of_lt φ_pos) _)
      calc (n : ℝ) * (C * ((n : ℝ) + 1) ^ k * φ ^ n)
          ≤ ((n : ℝ) + 1) * (C * ((n : ℝ) + 1) ^ k * φ ^ n) :=
            mul_le_mul_of_nonneg_right hn hnn
        _ = C * ((n : ℝ) + 1) ^ (k + 1) * φ ^ n := by rw [pow_succ']; ring
    calc |∑ r ∈ Finset.range n,
          ((b r : ℝ) * (c (k + 1) (n - 1 - r) : ℝ) - A r * P (k + 1) (n - 1 - r))|
        ≤ ∑ r ∈ Finset.range n,
            ((1 + C) * ((n : ℝ) + 1) ^ (k + 1) * φ ^ (n - 1 - r) +
              C * ((n : ℝ) + 1) ^ k * φ ^ n) :=
          le_trans htri (Finset.sum_le_sum hterm)
      _ = (1 + C) * ((n : ℝ) + 1) ^ (k + 1) * (∑ r ∈ Finset.range n, φ ^ (n - 1 - r)) +
            ∑ _r ∈ Finset.range n, (C * ((n : ℝ) + 1) ^ k * φ ^ n) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (1 + C) * ((n : ℝ) + 1) ^ (k + 1) * (3 * φ ^ n) +
            C * ((n : ℝ) + 1) ^ (k + 1) * φ ^ n := by
          have h1 : (1 + C) * ((n : ℝ) + 1) ^ (k + 1) * (∑ r ∈ Finset.range n, φ ^ (n - 1 - r)) ≤
              (1 + C) * ((n : ℝ) + 1) ^ (k + 1) * (3 * φ ^ n) :=
            mul_le_mul_of_nonneg_left hsum1
              (mul_nonneg (by linarith) (pow_nonneg (by positivity) _))
          linarith
      _ = (3 * (1 + C) + C) * ((n : ℝ) + 1) ^ (k + 1) * φ ^ n := by ring

/-! ### Part 6: Asymptotic equivalence -/

lemma tendsto_choose_mul_fac_div_pow (k : ℕ) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ) * (k.factorial : ℝ) / (n : ℝ) ^ k) atTop (nhds 1) := by
  have hprod : Tendsto (fun n : ℕ => ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ))) atTop (nhds 1) := by
    have h1 : (1 : ℝ) = ∏ _i ∈ Finset.range k, (1 : ℝ) := by simp
    rw [h1]
    refine tendsto_finsetProd (Finset.range k) fun i _ => ?_
    have hi : Tendsto (fun n : ℕ => (i : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub hi
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn
  have hnk : k ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdesc : (n.choose k : ℝ) * (k.factorial : ℝ) = ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) := by
    have h1 : n.choose k * k.factorial = n.descFactorial k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have h2 : n.descFactorial k = ∏ i ∈ Finset.range k, (n - i) :=
      Nat.descFactorial_eq_prod_range n k
    have h3 : ((n.choose k * k.factorial : ℕ) : ℝ) = ∏ i ∈ Finset.range k, ((n - i : ℕ) : ℝ) := by
      rw [h1, h2, Nat.cast_prod]
    rw [Nat.cast_mul] at h3
    rw [h3]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [Nat.cast_sub (by omega)]
  rw [hdesc]
  have hpow : (n : ℝ) ^ k = ∏ _i ∈ Finset.range k, (n : ℝ) := by simp
  rw [hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  field_simp [hn0]

lemma tendsto_succ_pow_div_pow_succ (j : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ j / (n : ℝ) ^ (j + 1)) atTop (nhds 0) := by
  have hbase : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ j * (1 / (n : ℝ))) atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ j) atTop (nhds ((1 + 0) ^ j)) :=
      (tendsto_const_nhds.add hinv).pow j
    simpa using h1.mul hinv
  refine hbase.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hadd : (1 + 1 / (n : ℝ)) = ((n : ℝ) + 1) / (n : ℝ) := by field_simp [hn0]
  rw [hadd, div_pow, pow_succ]
  field_simp [hn0]

lemma sqrt5_pow_eq_rpow (k : ℕ) :
    Real.sqrt 5 ^ (k + 1) = (5 : ℝ) ^ (((k : ℝ) + 1) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  push_cast
  ring

lemma φ_zpow_eq_rpow (k n : ℕ) :
    φ ^ ((n : ℤ) - 2 * (k : ℤ) - 1) = φ ^ ((n : ℝ) - 2 * (k : ℝ) - 1) := by
  rw [← Real.rpow_intCast]
  congr 1
  push_cast
  ring

lemma main_proof : ∀ k : ℕ, 0 < k →
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (OMA.S_oeis_a241870.a k n : ℝ))
      (fun n : ℕ =>
        (n : ℝ) ^ k * ((1 + Real.sqrt 5) / 2) ^ ((n : ℝ) - 2 * (k : ℝ) - 1) /
          ((5 : ℝ) ^ (((k : ℝ) + 1) / 2) * (k.factorial : ℝ))) := by
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  let g : ℕ → ℝ := fun n =>
    (n : ℝ) ^ (j + 1) * φ ^ ((n : ℝ) - 2 * ((j + 1 : ℕ) : ℝ) - 1) /
      ((5 : ℝ) ^ ((((j + 1 : ℕ) : ℝ) + 1) / 2) * ((j + 1).factorial : ℝ))
  change Asymptotics.IsEquivalent atTop (fun n : ℕ => (OMA.S_oeis_a241870.a (j + 1) n : ℝ)) g
  have hg_pos : ∀ n : ℕ, 1 ≤ n → 0 < g n := by
    intro n hn
    unfold g
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h5 : (0 : ℝ) < (5 : ℝ) ^ ((((j + 1 : ℕ) : ℝ) + 1) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hfac : (0 : ℝ) < ((j + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hφ : (0 : ℝ) < φ ^ ((n : ℝ) - 2 * ((j + 1 : ℕ) : ℝ) - 1) := Real.rpow_pos_of_pos φ_pos _
    positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · obtain ⟨C, hC0, hC⟩ := c_succ_error j
    have hdiff : ∀ n : ℕ, |(OMA.S_oeis_a241870.a (j + 1) n : ℝ) - P (j + 1) n| ≤
        (C + 2) * ((n : ℝ) + 1) ^ j * φ ^ n := by
      intro n
      rw [a_eq_c_add_S2 (Nat.succ_pos j) n, Nat.cast_add]
      have h1 : (c (j + 1) n : ℝ) + (Set.ncard (S2 (j + 1) n) : ℝ) - P (j + 1) n =
          ((c (j + 1) n : ℝ) - P (j + 1) n) + (Set.ncard (S2 (j + 1) n) : ℝ) := by ring
      rw [h1]
      have hS2 : (Set.ncard (S2 (j + 1) n) : ℝ) ≤ 2 * φ ^ n := by
        have hle : (Set.ncard (S2 (j + 1) n) : ℝ) ≤ (b n : ℝ) := by
          exact_mod_cast ncard_S2_le_b (j + 1) n
        exact le_trans hle (b_le_two_φ_pow n)
      have hpow1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ j :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hS2' : (Set.ncard (S2 (j + 1) n) : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ j * φ ^ n := by
        have hφp : 0 ≤ φ ^ n := pow_nonneg (le_of_lt φ_pos) n
        nlinarith
      calc |((c (j + 1) n : ℝ) - P (j + 1) n) + (Set.ncard (S2 (j + 1) n) : ℝ)|
          ≤ |(c (j + 1) n : ℝ) - P (j + 1) n| + |(Set.ncard (S2 (j + 1) n) : ℝ)| := abs_add_le _ _
        _ = |(c (j + 1) n : ℝ) - P (j + 1) n| + (Set.ncard (S2 (j + 1) n) : ℝ) := by
            rw [Nat.abs_cast]
        _ ≤ C * ((n : ℝ) + 1) ^ j * φ ^ n + 2 * ((n : ℝ) + 1) ^ j * φ ^ n :=
            add_le_add (hC n) hS2'
        _ = (C + 2) * ((n : ℝ) + 1) ^ j * φ ^ n := by ring
    have hP_div : Tendsto (fun n : ℕ => P (j + 1) n / g n) atTop (nhds 1) := by
      refine (tendsto_choose_mul_fac_div_pow (j + 1)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      unfold P g
      rw [sqrt5_pow_eq_rpow (j + 1), φ_zpow_eq_rpow (j + 1) n]
      have hφ0 : φ ^ ((n : ℝ) - 2 * ((j + 1 : ℕ) : ℝ) - 1) ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos φ_pos _)
      have h50 : (5 : ℝ) ^ ((((j + 1 : ℕ) : ℝ) + 1) / 2) ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
      have hfac0 : ((j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hn0 : (n : ℝ) ^ (j + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
      field_simp [hφ0, h50, hfac0, hn0]
    have herr_div : Tendsto (fun n : ℕ => ((OMA.S_oeis_a241870.a (j + 1) n : ℝ) - P (j + 1) n) / g n)
        atTop (nhds 0) := by
      let K : ℝ := (C + 2) * ((5 : ℝ) ^ ((((j + 1 : ℕ) : ℝ) + 1) / 2) * ((j + 1).factorial : ℝ)) *
        φ ^ (2 * (j + 1) + 1)
      have hbound : Tendsto (fun n : ℕ => K * (((n : ℝ) + 1) ^ j / (n : ℝ) ^ (j + 1))) atTop (nhds 0) := by
        simpa using (tendsto_succ_pow_div_pow_succ j).const_mul K
      refine squeeze_zero_norm' ?_ hbound
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hg_pos n hn)]
      have hφ_ratio : φ ^ n / φ ^ ((n : ℝ) - 2 * ((j + 1 : ℕ) : ℝ) - 1) = φ ^ (2 * (j + 1) + 1) := by
        rw [← φ_zpow_eq_rpow (j + 1) n, ← zpow_natCast φ n, ← zpow_sub₀ (ne_of_gt φ_pos)]
        have hexp : (n : ℤ) - ((n : ℤ) - 2 * ((j + 1 : ℕ) : ℤ) - 1) = ((2 * (j + 1) + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [hexp, zpow_natCast]
      calc |(OMA.S_oeis_a241870.a (j + 1) n : ℝ) - P (j + 1) n| / g n
          ≤ ((C + 2) * ((n : ℝ) + 1) ^ j * φ ^ n) / g n :=
            div_le_div_of_nonneg_right (hdiff n) (le_of_lt (hg_pos n hn))
        _ = K * (((n : ℝ) + 1) ^ j / (n : ℝ) ^ (j + 1)) := by
            unfold g K
            rw [← hφ_ratio]
            have hφ0 : φ ^ ((n : ℝ) - 2 * ((j + 1 : ℕ) : ℝ) - 1) ≠ 0 :=
              ne_of_gt (Real.rpow_pos_of_pos φ_pos _)
            have h50 : (5 : ℝ) ^ ((((j + 1 : ℕ) : ℝ) + 1) / 2) ≠ 0 :=
              ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
            have hfac0 : ((j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hn0 : (n : ℝ) ^ (j + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
            field_simp [hφ0, h50, hfac0, hn0]
    have hsum : Tendsto (fun n : ℕ => P (j + 1) n / g n +
        ((OMA.S_oeis_a241870.a (j + 1) n : ℝ) - P (j + 1) n) / g n) atTop (nhds (1 + 0)) :=
      hP_div.add herr_div
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [← add_div, add_sub_cancel]
    rfl
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact ne_of_gt (hg_pos n hn)

end A241870Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a241870.main :=
  A241870Proof.main_proof
