import OMAStatements.S_oeis_a025180

/-!
Credit: @bnb9001. Integer-walk counting with a strict prefix, adapted from the natural-number
walk lemmas of @hermitokatt (A026329, PR 32216) as used in our A026327 proof (PR 43199). The walk
count is a fixed combination of trinomial coefficients, and Mathar's recurrence is a linear
combination of the trinomial step, symmetry and derivative relations.
-/

namespace OMA.A025180Proof

open OMA.S_oeis_a025180

/-- Integer walks on `N` positions from `h` to `y`; steps with index `≤ k` are `±1`, later steps
are in `{-1, 0, 1}`. -/
def Y (k N : ℕ) (h y : ℤ) : Set (Fin N → ℤ) :=
  {s | (∀ i : Fin N, i.val = 0 → s i = h) ∧
       (∀ i : Fin N, i.val = N - 1 → s i = y) ∧
       (∀ i j : Fin N, j.val = i.val + 1 → j.val ≤ k → |s j - s i| = 1) ∧
       (∀ i j : Fin N, j.val = i.val + 1 → k < j.val → |s j - s i| ≤ 1)}

def zext (L : ℕ) (y : ℤ) (t : Fin (L + 1) → ℤ) : Fin (L + 2) → ℤ :=
  fun i => if h : i.val < L + 1 then t ⟨i.val, h⟩ else y

theorem zext_inj (L : ℕ) (y : ℤ) : Function.Injective (zext L y) := by
  intro t t' h
  funext i
  have := congrFun h ⟨i.val, by omega⟩
  simpa [zext, i.isLt] using this

theorem zstep (k N : ℕ) (h y : ℤ) (s : Fin N → ℤ) (hs : s ∈ Y k N h y) :
    ∀ v (hv : v < N), |s ⟨v, hv⟩ - h| ≤ v := by
  intro v
  induction v with
  | zero => intro hv; have := hs.1 ⟨0, hv⟩ rfl; simp [this]
  | succ v ih =>
    intro hv
    have e := ih (by omega)
    have d : |s ⟨v + 1, hv⟩ - s ⟨v, by omega⟩| ≤ 1 := by
      by_cases hk : v + 1 ≤ k
      · exact (hs.2.2.1 ⟨v, by omega⟩ ⟨v + 1, hv⟩ rfl hk).le
      · exact hs.2.2.2 ⟨v, by omega⟩ ⟨v + 1, hv⟩ rfl (show k < v + 1 by omega)
    rw [abs_le] at e d ⊢
    push_cast
    constructor <;> linarith [e.1, e.2, d.1, d.2]

theorem zstep' (k N : ℕ) (h y : ℤ) (s : Fin N → ℤ) (hs : s ∈ Y k N h y) (i : Fin N) :
    |s i - h| ≤ i.val := by
  have := zstep k N h y s hs i.val i.isLt
  simpa using this

theorem Y_finite (k N : ℕ) (h y : ℤ) : (Y k N h y).Finite := by
  apply (Set.Finite.pi (t := fun _ : Fin N => Set.Icc (h - N) (h + N))
    (fun _ => Set.finite_Icc _ _)).subset
  intro s hs
  simp only [Set.mem_univ_pi, Set.mem_Icc]
  intro i
  have := zstep' k N h y s hs i
  have hi := i.isLt
  rw [abs_le] at this
  constructor <;> omega

theorem Y_one (k : ℕ) (h y : ℤ) : (Y k 1 h y).ncard = if y = h then 1 else 0 := by
  split_ifs with hy
  · have : Y k 1 h y = {fun _ => h} := by
      ext s
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hs; funext i; exact hs.1 i (by have := i.isLt; omega)
      · rintro rfl
        exact ⟨fun _ _ => rfl, fun _ _ => hy.symm,
          fun i j hij _ => absurd hij (by have := j.isLt; omega),
          fun i j hij _ => absurd hij (by have := j.isLt; omega)⟩
    rw [this, Set.ncard_singleton]
  · have : Y k 1 h y = ∅ := by
      ext s
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hs
      exact hy ((hs.2.1 0 (by simp)).symm.trans (hs.1 0 rfl))
    rw [this, Set.ncard_empty]

theorem mem_Y_succ (k L : ℕ) (h y : ℤ) (s : Fin (L + 2) → ℤ) :
    s ∈ Y k (L + 2) h y ↔ ∃ z t, t ∈ Y k (L + 1) h z ∧
      (L + 1 ≤ k → |y - z| = 1) ∧ (k < L + 1 → |y - z| ≤ 1) ∧ zext L y t = s := by
  constructor
  · rintro ⟨h0, hN, h1, h2⟩
    refine ⟨s ⟨L, by omega⟩, fun i => s ⟨i.val, by omega⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro i hi; exact h0 _ hi
    · intro i hi; exact congrArg s (Fin.ext (by simp at hi ⊢; omega))
    · intro i j hij hj; exact h1 _ _ hij hj
    · intro i j hij hj; exact h2 _ _ hij hj
    · intro hk
      have e := h1 ⟨L, by omega⟩ ⟨L + 1, by omega⟩ rfl hk
      rwa [hN ⟨L + 1, by omega⟩ (by simp)] at e
    · intro hk
      have e := h2 ⟨L, by omega⟩ ⟨L + 1, by omega⟩ rfl hk
      rwa [hN ⟨L + 1, by omega⟩ (by simp)] at e
    · funext i
      by_cases hi : i.val < L + 1
      · simp [zext, hi]
      · simp only [zext, hi, dite_false]
        exact (hN i (by omega)).symm
  · rintro ⟨z, t, ⟨h0, hN, h1, h2⟩, hz1, hz2, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [zext, show i.val < L + 1 by omega, dite_true]
      exact h0 _ hi
    · intro i hi
      simp only [zext, show ¬ i.val < L + 1 by omega, dite_false]
    · intro i j hij hj
      by_cases hjl : j.val < L + 1
      · simp only [zext, hjl, show i.val < L + 1 by omega, dite_true]
        exact h1 ⟨i.val, by omega⟩ ⟨j.val, hjl⟩ hij hj
      · simp only [zext, hjl, show i.val < L + 1 by omega, dite_true, dite_false]
        rw [hN ⟨i.val, by omega⟩ (by simp; omega)]
        exact hz1 (by omega)
    · intro i j hij hj
      by_cases hjl : j.val < L + 1
      · simp only [zext, hjl, show i.val < L + 1 by omega, dite_true]
        exact h2 ⟨i.val, by omega⟩ ⟨j.val, hjl⟩ hij hj
      · simp only [zext, hjl, show i.val < L + 1 by omega, dite_true, dite_false]
        rw [hN ⟨i.val, by omega⟩ (by simp; omega)]
        exact hz2 (by omega)

theorem zdisj (k L : ℕ) (h y z w : ℤ) (hzw : z ≠ w) :
    Disjoint (zext L y '' Y k (L + 1) h z) (zext L y '' Y k (L + 1) h w) := by
  rw [Set.disjoint_left]
  rintro s ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
  have e1 := congrFun e ⟨L, by omega⟩
  simp only [zext, show L < L + 1 by omega, dite_true] at e1
  rw [ht.2.1 ⟨L, by omega⟩ (by simp), ht'.2.1 ⟨L, by omega⟩ (by simp)] at e1
  exact hzw e1.symm

noncomputable def yc (k L : ℕ) (h y : ℤ) : ℕ := (Y k (L + 1) h y).ncard

theorem yc_free (k L : ℕ) (h y : ℤ) (hk : k < L + 1) :
    yc k (L + 1) h y = yc k L h (y - 1) + yc k L h y + yc k L h (y + 1) := by
  unfold yc
  have eq : Y k (L + 2) h y = zext L y '' Y k (L + 1) h (y - 1) ∪
      zext L y '' Y k (L + 1) h y ∪ zext L y '' Y k (L + 1) h (y + 1) := by
    ext s
    rw [mem_Y_succ]
    constructor
    · rintro ⟨z, t, ht, -, hz, rfl⟩
      have hz' := hz hk
      have : z = y - 1 ∨ z = y ∨ z = y + 1 := by rw [abs_le] at hz'; omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨t, ht, rfl⟩)
      · exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
      · exact Or.inr ⟨t, ht, rfl⟩
    · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
      · exact ⟨y - 1, t, ht, fun h' => absurd h' (by omega), fun _ => by rw [abs_le]; omega, rfl⟩
      · exact ⟨y, t, ht, fun h' => absurd h' (by omega), fun _ => by rw [abs_le]; omega, rfl⟩
      · exact ⟨y + 1, t, ht, fun h' => absurd h' (by omega), fun _ => by rw [abs_le]; omega, rfl⟩
  rw [show L + 1 + 1 = L + 2 by ring, eq,
    Set.ncard_union_eq (Set.disjoint_union_left.2
      ⟨zdisj k L h y _ _ (by omega), zdisj k L h y _ _ (by omega)⟩)
      (((Y_finite _ _ _ _).image _).union ((Y_finite _ _ _ _).image _)) ((Y_finite _ _ _ _).image _),
    Set.ncard_union_eq (zdisj k L h y _ _ (by omega)) ((Y_finite _ _ _ _).image _)
      ((Y_finite _ _ _ _).image _),
    Set.ncard_image_of_injective _ (zext_inj _ _), Set.ncard_image_of_injective _ (zext_inj _ _),
    Set.ncard_image_of_injective _ (zext_inj _ _)]

theorem yc_strict (k L : ℕ) (h y : ℤ) (hk : L + 1 ≤ k) :
    yc k (L + 1) h y = yc k L h (y - 1) + yc k L h (y + 1) := by
  unfold yc
  have eq : Y k (L + 2) h y =
      zext L y '' Y k (L + 1) h (y - 1) ∪ zext L y '' Y k (L + 1) h (y + 1) := by
    ext s
    rw [mem_Y_succ]
    constructor
    · rintro ⟨z, t, ht, hz, -, rfl⟩
      have hz' := hz hk
      have : z = y - 1 ∨ z = y + 1 := by rw [abs_eq (by norm_num)] at hz'; omega
      rcases this with rfl | rfl
      · exact Or.inl ⟨t, ht, rfl⟩
      · exact Or.inr ⟨t, ht, rfl⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨y - 1, t, ht, fun _ => by rw [abs_eq (by norm_num)]; omega,
          fun h' => absurd h' (by omega), rfl⟩
      · exact ⟨y + 1, t, ht, fun _ => by rw [abs_eq (by norm_num)]; omega,
          fun h' => absurd h' (by omega), rfl⟩
  rw [show L + 1 + 1 = L + 2 by ring, eq,
    Set.ncard_union_eq (zdisj k L h y _ _ (by omega)) ((Y_finite _ _ _ _).image _)
      ((Y_finite _ _ _ _).image _),
    Set.ncard_image_of_injective _ (zext_inj _ _), Set.ncard_image_of_injective _ (zext_inj _ _)]

theorem yc_zero (k : ℕ) (h y : ℤ) : yc k 0 h y = if y = h then 1 else 0 := Y_one k h y

def T : ℕ → ℤ → ℤ
  | 0, d => if d = 0 then 1 else 0
  | L + 1, d => T L (d - 1) + T L d + T L (d + 1)

theorem T_succ (L : ℕ) (d : ℤ) : T (L + 1) d = T L (d - 1) + T L d + T L (d + 1) := rfl

theorem T_symm (L : ℕ) : ∀ d, T L (-d) = T L d := by
  induction L with
  | zero => intro d; simp [T]
  | succ L ih =>
    intro d
    rw [T_succ, T_succ, show -d - 1 = -(d + 1) by ring, show -d + 1 = -(d - 1) by ring, ih, ih, ih]
    ring

theorem T_deriv : ∀ (M : ℕ) (j : ℤ),
    (j - 1) * T M (j - 1) + j * T M j + (j + 1) * T M (j + 1) = M * (T M (j - 1) - T M (j + 1))
  | 0, j => by
    simp only [T, Nat.cast_zero, zero_mul]
    by_cases h1 : j - 1 = 0 <;> by_cases h2 : j = 0 <;> by_cases h3 : j + 1 = 0 <;>
      simp [h1, h2, h3] <;> omega
  | M + 1, j => by
    have h1 := T_deriv M (j - 1)
    have h2 := T_deriv M j
    have h3 := T_deriv M (j + 1)
    have s1 := T_succ M (j - 1)
    have s2 := T_succ M j
    have s3 := T_succ M (j + 1)
    simp only [sub_add_cancel, add_sub_cancel_right] at h1 h3 s1 s3
    push_cast
    linear_combination h1 + h2 + h3 + (-(M : ℤ) + j - 2) * s1 + j * s2 + ((M : ℤ) + j + 2) * s3

/-- One strict step, then free steps: `yc 1 (L+1) 0 y = T L (y-1) + T L (y+1)`. -/
theorem yc1 : ∀ (L : ℕ) (y : ℤ), (yc 1 (L + 1) 0 y : ℤ) = T L (y - 1) + T L (y + 1) := by
  intro L
  induction L with
  | zero =>
    intro y
    rw [yc_strict 1 0 0 y (by norm_num), yc_zero, yc_zero]
    simp only [T]
    push_cast
    split_ifs <;> omega
  | succ L ih =>
    intro y
    rw [yc_free 1 (L + 1) 0 y (by omega)]
    push_cast
    rw [ih, ih, ih, T_succ, T_succ]
    ring_nf

theorem a_closed (L : ℕ) : a (L + 1) = T L 1 + T L 3 := by
  have hw : walks (L + 1) = Y 1 (L + 1 + 1) 0 2 := by
    ext s
    constructor
    · rintro ⟨h0, hN, h1, h2⟩
      exact ⟨h0, fun i hi => hN i (by omega), h1, h2⟩
    · rintro ⟨h0, hN, h1, h2⟩
      exact ⟨h0, fun i hi => hN i (by omega), h1, h2⟩
  unfold a
  rw [hw]
  have := yc1 L 2
  unfold yc at this
  rw [this]
  norm_num

end OMA.A025180Proof

open OMA.S_oeis_a025180 OMA.A025180Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a025180.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [show m + 5 - 1 = (m + 3) + 1 by omega, show m + 5 - 2 = (m + 2) + 1 by omega, show m + 5 - 3 = (m + 1) + 1 by omega, show m + 5 = (m + 4) + 1 by omega]
  simp only [a_closed]
  push_cast
  linear_combination (norm := (push_cast; ring_nf)) ((m:ℤ) + 6) * T_deriv (m + 1) (-1)
      + (-(m:ℤ)^2 - 9*(m:ℤ) - 14) * T_succ (m + 1) (-1)
      + (-(m:ℤ) - 2) * T_deriv (m + 1) (0)
      + (2*(m:ℤ)^2 + 12*(m:ℤ) + 16) * T_succ (m + 1) (0)
      + ((m:ℤ) + 9) * T_deriv (m + 1) (1)
      + (-(m:ℤ)^2 - 6*(m:ℤ) - 5) * T_succ (m + 1) (1)
      + (4) * T_symm (m + 1) (1)
      + (4*(m:ℤ)^2 + 24*(m:ℤ) + 32) * T_succ (m + 1) (2)
      + (4) * T_symm (m + 1) (2)
      + (-(m:ℤ) - 1) * T_deriv (m + 1) (3)
      + (-(m:ℤ)^2 - 6*(m:ℤ) - 5) * T_succ (m + 1) (3)
      + ((m:ℤ) + 2) * T_deriv (m + 1) (4)
      + (2*(m:ℤ)^2 + 12*(m:ℤ) + 16) * T_succ (m + 1) (4)
      + (-(m:ℤ) - 2) * T_deriv (m + 1) (5)
      + (-(m:ℤ)^2 - 9*(m:ℤ) - 14) * T_succ (m + 1) (5)
      + (-(m:ℤ)^2 - 9*(m:ℤ) - 14) * T_succ (m + 2) (0)
      + (3*(m:ℤ)^2 + 21*(m:ℤ) + 30) * T_succ (m + 2) (1)
      + (-2*(m:ℤ)^2 - 18*(m:ℤ) - 28) * T_succ (m + 2) (2)
      + (3*(m:ℤ)^2 + 21*(m:ℤ) + 30) * T_succ (m + 2) (3)
      + (-(m:ℤ)^2 - 9*(m:ℤ) - 14) * T_succ (m + 2) (4)
      + (-(m:ℤ)^2 - 9*(m:ℤ) - 14) * T_succ (m + 3) (1)
      + (-(m:ℤ)^2 - 9*(m:ℤ) - 14) * T_succ (m + 3) (3)
