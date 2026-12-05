import OMAStatements.S_oeis_a026122

/-!
Credit: @bnb9001. The generic walk-counting lemmas (X, ext, mem_X_succ, X_zero, X_pos, disj, xr0,
xrp, T, T_symm, T_rel) are adapted from @hermitokatt's A026329 proof (PR 32216), as adapted in our
A026327 proof (PR 43199). New here: the strict first-step recursion, the closed form
a(n) = 2T(n-1,1) - T(n-1,3) - T(n-1,5), and the trinomial certificate for Mathar's recurrence.
-/

namespace OMA.A026122Proof

open OMA.S_oeis_a026122

/-- Walks on `N` positions from `h` to `y`, staying nonnegative; steps with index `≤ k` are
`±1`, later steps are in `{-1, 0, 1}`. -/
def X (k N h y : ℕ) : Set (Fin N → ℕ) :=
  {s | (∀ i : Fin N, i.val = 0 → s i = h) ∧
       (∀ i : Fin N, i.val = N - 1 → s i = y) ∧
       (∀ i j : Fin N, j.val = i.val + 1 → j.val ≤ k → |(s j : ℤ) - (s i : ℤ)| = 1) ∧
       (∀ i j : Fin N, j.val = i.val + 1 → k < j.val → |(s j : ℤ) - (s i : ℤ)| ≤ 1)}

/-- Extend a walk on `L+1` positions by a last value `y`. -/
def ext (L y : ℕ) (t : Fin (L + 1) → ℕ) : Fin (L + 2) → ℕ :=
  fun i => if h : i.val < L + 1 then t ⟨i.val, h⟩ else y

theorem ext_inj (L y : ℕ) : Function.Injective (ext L y) := by
  intro t t' h
  funext i
  have := congrFun h ⟨i.val, by omega⟩
  simpa [ext, i.isLt] using this

/-- Values grow by at most one per step. -/
theorem step_le (k N h y : ℕ) (s : Fin N → ℕ) (hs : s ∈ X k N h y) :
    ∀ v (hv : v < N), s ⟨v, hv⟩ ≤ h + v := by
  intro v
  induction v with
  | zero => intro hv; have := hs.1 ⟨0, hv⟩ rfl; omega
  | succ v ih =>
    intro hv
    have e := ih (by omega)
    have d : (s ⟨v + 1, hv⟩ : ℤ) - s ⟨v, by omega⟩ ≤ 1 := by
      by_cases hk : v + 1 ≤ k
      · exact (le_abs_self _).trans (hs.2.2.1 ⟨v, by omega⟩ ⟨v + 1, hv⟩ rfl hk).le
      · exact (le_abs_self _).trans
          (hs.2.2.2 ⟨v, by omega⟩ ⟨v + 1, hv⟩ rfl (show k < v + 1 by omega))
    omega

theorem step_le' (k N h y : ℕ) (s : Fin N → ℕ) (hs : s ∈ X k N h y) (i : Fin N) :
    s i ≤ h + i.val := by
  have := step_le k N h y s hs i.val i.isLt
  simpa using this

theorem X_finite (k N h y : ℕ) : (X k N h y).Finite := by
  apply (Set.Finite.pi (t := fun _ : Fin N => Set.Iic (h + N)) (fun _ => Set.finite_Iic _)).subset
  intro s hs
  simp only [Set.mem_univ_pi, Set.mem_Iic]
  intro i
  have := step_le' k N h y s hs i
  have hi := i.isLt
  omega

theorem X_top (k L h y : ℕ) (hy : h + L < y) : X k (L + 1) h y = ∅ := by
  ext s
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hs
  have e1 : s ⟨L, by omega⟩ ≤ h + L := step_le k (L + 1) h y s hs L (by omega)
  rw [hs.2.1 ⟨L, by omega⟩ (by simp)] at e1
  omega

theorem X_one (k h y : ℕ) : (X k 1 h y).ncard = if y = h then 1 else 0 := by
  split_ifs with hy
  · have : X k 1 h y = {fun _ => h} := by
      ext s
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hs; funext i; exact hs.1 i (by have := i.isLt; omega)
      · rintro rfl
        exact ⟨fun _ _ => rfl, fun _ _ => hy.symm,
          fun i j hij _ => absurd hij (by have := j.isLt; omega),
          fun i j hij _ => absurd hij (by have := j.isLt; omega)⟩
    rw [this, Set.ncard_singleton]
  · have : X k 1 h y = ∅ := by
      ext s
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hs
      exact hy ((hs.2.1 0 (by simp)).symm.trans (hs.1 0 rfl))
    rw [this, Set.ncard_empty]

theorem mem_X_succ (k L h y : ℕ) (hk : k < L + 1) (s : Fin (L + 2) → ℕ) :
    s ∈ X k (L + 2) h y ↔ ∃ z t, t ∈ X k (L + 1) h z ∧ |(y : ℤ) - z| ≤ 1 ∧ ext L y t = s := by
  constructor
  · rintro ⟨h0, hN, h1, h2⟩
    refine ⟨s ⟨L, by omega⟩, fun i => s ⟨i.val, by omega⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i hi; exact h0 _ hi
    · intro i hi; exact congrArg s (Fin.ext (by simp at hi ⊢; omega))
    · intro i j hij hj; exact h1 _ _ hij hj
    · intro i j hij hj; exact h2 _ _ hij hj
    · have e := h2 ⟨L, by omega⟩ ⟨L + 1, by omega⟩ rfl hk
      rw [hN ⟨L + 1, by omega⟩ (by simp)] at e
      exact e
    · funext i
      by_cases hi : i.val < L + 1
      · simp [ext, hi]
      · simp only [ext, hi, dite_false]
        exact (hN i (by omega)).symm
  · rintro ⟨z, t, ⟨h0, hN, h1, h2⟩, hz, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [ext, show i.val < L + 1 by omega, dite_true]
      exact h0 _ hi
    · intro i hi
      simp only [ext, show ¬ i.val < L + 1 by omega, dite_false]
    · intro i j hij hj
      simp only [ext, show j.val < L + 1 by omega, show i.val < L + 1 by omega, dite_true]
      exact h1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij hj
    · intro i j hij hj
      by_cases hjl : j.val < L + 1
      · simp only [ext, hjl, show i.val < L + 1 by omega, dite_true]
        exact h2 ⟨i.val, by omega⟩ ⟨j.val, hjl⟩ hij hj
      · simp only [ext, hjl, show i.val < L + 1 by omega, dite_true, dite_false]
        rw [hN ⟨i.val, by omega⟩ (by simp; omega)]
        exact hz

theorem X_zero (k L h : ℕ) (hk : k < L + 1) :
    X k (L + 2) h 0 = ext L 0 '' X k (L + 1) h 0 ∪ ext L 0 '' X k (L + 1) h 1 := by
  ext s
  rw [mem_X_succ k L h 0 hk]
  constructor
  · rintro ⟨z, t, ht, hz, rfl⟩
    have : z = 0 ∨ z = 1 := by rw [abs_le] at hz; omega
    rcases this with rfl | rfl
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr ⟨t, ht, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨0, t, ht, by rw [abs_le]; omega, rfl⟩
    · exact ⟨1, t, ht, by rw [abs_le]; omega, rfl⟩

theorem X_pos (k L h y : ℕ) (hk : k < L + 1) :
    X k (L + 2) h (y + 1) = ext L (y + 1) '' X k (L + 1) h y ∪
      ext L (y + 1) '' X k (L + 1) h (y + 1) ∪ ext L (y + 1) '' X k (L + 1) h (y + 2) := by
  ext s
  rw [mem_X_succ k L h (y + 1) hk]
  constructor
  · rintro ⟨z, t, ht, hz, rfl⟩
    have : z = y ∨ z = y + 1 ∨ z = y + 2 := by rw [abs_le] at hz; omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨t, ht, rfl⟩)
    · exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
    · exact Or.inr ⟨t, ht, rfl⟩
  · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact ⟨y, t, ht, by rw [abs_le]; omega, rfl⟩
    · exact ⟨y + 1, t, ht, by rw [abs_le]; omega, rfl⟩
    · exact ⟨y + 2, t, ht, by rw [abs_le]; omega, rfl⟩

theorem disj (k L h y z w : ℕ) (hzw : z ≠ w) :
    Disjoint (ext L y '' X k (L + 1) h z) (ext L y '' X k (L + 1) h w) := by
  rw [Set.disjoint_left]
  rintro s ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
  have e1 := congrFun e ⟨L, by omega⟩
  simp only [ext, show L < L + 1 by omega, dite_true] at e1
  rw [ht.2.1 ⟨L, by omega⟩ (by simp), ht'.2.1 ⟨L, by omega⟩ (by simp)] at e1
  exact hzw e1.symm

/-- `x k L h y`: the number of walks of length `L` from `h` to `y`. -/
noncomputable def x (k L h y : ℕ) : ℕ := (X k (L + 1) h y).ncard

theorem x_len0 (k h y : ℕ) : x k 0 h y = if y = h then 1 else 0 := X_one k h y

theorem x_top (k L h y : ℕ) (hy : h + L < y) : x k L h y = 0 := by
  unfold x; rw [X_top k L h y hy, Set.ncard_empty]

theorem xr0 (k L h : ℕ) (hk : k < L + 1) : x k (L + 1) h 0 = x k L h 0 + x k L h 1 := by
  unfold x
  rw [X_zero k L h hk, Set.ncard_union_eq (disj k L h 0 0 1 (by omega))
    ((X_finite _ _ _ _).image _) ((X_finite _ _ _ _).image _),
    Set.ncard_image_of_injective _ (ext_inj _ _), Set.ncard_image_of_injective _ (ext_inj _ _)]

theorem xrp (k L h y : ℕ) (hk : k < L + 1) :
    x k (L + 1) h (y + 1) = x k L h y + x k L h (y + 1) + x k L h (y + 2) := by
  unfold x
  have fA := (X_finite k (L + 1) h y).image (ext L (y + 1))
  have fB := (X_finite k (L + 1) h (y + 1)).image (ext L (y + 1))
  have fC := (X_finite k (L + 1) h (y + 2)).image (ext L (y + 1))
  have dAB := disj k L h (y + 1) y (y + 1) (by omega)
  have dAC := disj k L h (y + 1) y (y + 2) (by omega)
  have dBC := disj k L h (y + 1) (y + 1) (y + 2) (by omega)
  rw [X_pos k L h y hk,
    Set.ncard_union_eq (Set.disjoint_union_left.2 ⟨dAC, dBC⟩) (fA.union fB) fC,
    Set.ncard_union_eq dAB fA fB, Set.ncard_image_of_injective _ (ext_inj _ _),
    Set.ncard_image_of_injective _ (ext_inj _ _), Set.ncard_image_of_injective _ (ext_inj _ _)]

/-- Trinomial coefficients: `T L d` is the coefficient of `x^d` in `(x⁻¹ + 1 + x)^L`. -/
def T : ℕ → ℤ → ℤ
  | 0, d => if d = 0 then 1 else 0
  | L + 1, d => T L (d - 1) + T L d + T L (d + 1)

theorem T_zero (d : ℤ) : T 0 d = if d = 0 then 1 else 0 := rfl

theorem T_succ (L : ℕ) (d : ℤ) : T (L + 1) d = T L (d - 1) + T L d + T L (d + 1) := rfl

theorem T_succ' (L : ℕ) (d a b : ℤ) (ha : a = d - 1) (hb : b = d + 1) :
    T (L + 1) d = T L a + T L d + T L b := by
  subst ha hb; exact T_succ L d

theorem T_symm (L : ℕ) : ∀ d, T L (-d) = T L d := by
  induction L with
  | zero => intro d; simp [T_zero]
  | succ L ih =>
    intro d
    rw [T_succ, T_succ, show -d - 1 = -(d + 1) by ring, show -d + 1 = -(d - 1) by ring, ih, ih, ih]
    ring

theorem T_symm' (L : ℕ) (d e : ℤ) (h : e = -d) : T L e = T L d := by rw [h, T_symm]

/-- The row relation `(L+d+1) T(L,d+1) + d T(L,d) - (L-d+1) T(L,d-1) = 0`. -/
theorem T_rel (L : ℕ) : ∀ d : ℤ,
    ((L : ℤ) + d + 1) * T L (d + 1) + d * T L d - ((L : ℤ) - d + 1) * T L (d - 1) = 0 := by
  induction L with
  | zero =>
    intro d
    simp only [T_zero]
    split_ifs <;> omega
  | succ L ih =>
    intro d
    have h1 := ih (d + 1)
    have h0 := ih d
    have hm := ih (d - 1)
    rw [T_succ' L (d + 1) d (d + 2) (by ring) (by ring), T_succ' L d (d - 1) (d + 1) rfl rfl,
      T_succ' L (d - 1) (d - 2) d (by ring) (by ring)]
    rw [show d + 1 + 1 = d + 2 by ring, show d + 1 - 1 = d by ring] at h1
    rw [show d - 1 + 1 = d by ring, show d - 1 - 1 = d - 2 by ring] at hm
    push_cast
    linear_combination h1 + h0 + hm

theorem T_rel' (L : ℕ) (d e f : ℤ) (he : e = d + 1) (hf : f = d - 1) :
    ((L : ℤ) + d + 1) * T L e + d * T L d - ((L : ℤ) - d + 1) * T L f = 0 := by
  subst he hf; exact T_rel L d

/-- The reflection principle for Motzkin walks: `x 0 L h y = T(L, y-h) - T(L, y+h+2)`. -/

theorem mem_X_succ_strict (k L h y : ℕ) (hk : L + 1 ≤ k) (s : Fin (L + 2) → ℕ) :
    s ∈ X k (L + 2) h y ↔ ∃ z t, t ∈ X k (L + 1) h z ∧ |(y : ℤ) - z| = 1 ∧ ext L y t = s := by
  constructor
  · rintro ⟨h0, hN, h1, h2⟩
    refine ⟨s ⟨L, by omega⟩, fun i => s ⟨i.val, by omega⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i hi; exact h0 _ hi
    · intro i hi; exact congrArg s (Fin.ext (by simp at hi ⊢; omega))
    · intro i j hij hj; exact h1 _ _ hij hj
    · intro i j hij hj; exact h2 _ _ hij hj
    · have e := h1 ⟨L, by omega⟩ ⟨L + 1, by omega⟩ rfl hk
      rw [hN ⟨L + 1, by omega⟩ (by simp)] at e
      exact e
    · funext i
      by_cases hi : i.val < L + 1
      · simp [ext, hi]
      · simp only [ext, hi, dite_false]
        exact (hN i (by omega)).symm
  · rintro ⟨z, t, ⟨h0, hN, h1, h2⟩, hz, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [ext, show i.val < L + 1 by omega, dite_true]
      exact h0 _ hi
    · intro i hi
      simp only [ext, show ¬ i.val < L + 1 by omega, dite_false]
    · intro i j hij hj
      by_cases hjl : j.val < L + 1
      · simp only [ext, hjl, show i.val < L + 1 by omega, dite_true]
        exact h1 ⟨i.val, by omega⟩ ⟨j.val, hjl⟩ hij hj
      · simp only [ext, hjl, show i.val < L + 1 by omega, dite_true, dite_false]
        rw [hN ⟨i.val, by omega⟩ (by simp; omega)]
        exact hz
    · intro i j hij hj
      exact absurd hj (by omega)

theorem X_zero_strict (k L h : ℕ) (hk : L + 1 ≤ k) :
    X k (L + 2) h 0 = ext L 0 '' X k (L + 1) h 1 := by
  ext s
  rw [mem_X_succ_strict k L h 0 hk]
  constructor
  · rintro ⟨z, t, ht, hz, rfl⟩
    have : z = 1 := by rw [abs_eq (by norm_num)] at hz; omega
    subst this
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1, t, ht, by norm_num, rfl⟩

theorem X_pos_strict (k L h y : ℕ) (hk : L + 1 ≤ k) :
    X k (L + 2) h (y + 1) = ext L (y + 1) '' X k (L + 1) h y ∪ ext L (y + 1) '' X k (L + 1) h (y + 2) := by
  ext s
  rw [mem_X_succ_strict k L h (y + 1) hk]
  constructor
  · rintro ⟨z, t, ht, hz, rfl⟩
    have : z = y ∨ z = y + 2 := by rw [abs_eq (by norm_num)] at hz; omega
    rcases this with rfl | rfl
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr ⟨t, ht, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨y, t, ht, by push_cast; rw [abs_eq (by norm_num)]; omega, rfl⟩
    · exact ⟨y + 2, t, ht, by push_cast; rw [abs_eq (by norm_num)]; omega, rfl⟩

theorem x1_base (y : ℕ) : (x 1 1 1 y : ℤ) = (if y = 0 then 1 else 0) + (if y = 2 then 1 else 0) := by
  unfold x
  cases y with
  | zero =>
    rw [X_zero_strict 1 0 1 (by norm_num), Set.ncard_image_of_injective _ (ext_inj _ _), X_one]
    simp
  | succ y =>
    rw [X_pos_strict 1 0 1 y (by norm_num), Set.ncard_union_eq (disj 1 0 1 (y + 1) y (y + 2) (by omega))
      ((X_finite _ _ _ _).image _) ((X_finite _ _ _ _).image _),
      Set.ncard_image_of_injective _ (ext_inj _ _), Set.ncard_image_of_injective _ (ext_inj _ _),
      X_one, X_one]
    rcases (show y = 1 ∨ y ≠ 1 by omega) with rfl | hy
    · simp
    · simp [hy, show y + 1 ≠ 2 by omega, show y + 2 ≠ 1 by omega]

theorem x1_closed : ∀ (L : ℕ) (y : ℕ),
    (x 1 (L + 1) 1 y : ℤ) = T L y - T L (y + 2) + T L (y - 2) - T L (y + 4) := by
  intro L
  induction L with
  | zero =>
    intro y
    rw [x1_base]
    simp only [T_zero]
    split_ifs <;> omega
  | succ L ih =>
    intro y
    cases y with
    | zero =>
      rw [xr0 1 (L + 1) 1 (by omega), Nat.cast_add, ih 0, ih 1]
      have s1 := T_symm L 1
      have s3 := T_symm L 3
      simp only [T_succ]
      push_cast
      norm_num at s1 s3 ⊢
      linear_combination -s1 - s3
    | succ y =>
      rw [xrp 1 (L + 1) 1 y (by omega), Nat.cast_add, Nat.cast_add, ih y, ih (y + 1), ih (y + 2)]
      simp only [T_succ]
      push_cast
      ring_nf

theorem c_deriv (M : ℕ) (j : ℤ) :
    (j - 1) * T M (j - 1) + j * T M j + (j + 1) * T M (j + 1) = M * (T M (j - 1) - T M (j + 1)) := by
  have h := T_rel M j
  linear_combination h

theorem a_closed (L : ℕ) : a (L + 1) = 2 * T L 1 - T L 3 - T L 5 := by
  have hw : walks (L + 1) = X 1 (L + 1 + 1) 1 1 := by
    ext s
    constructor
    · rintro ⟨h0, hN, h1, h2⟩
      exact ⟨h0, fun i hi => hN i (by omega), h1, h2⟩
    · rintro ⟨h0, hN, h1, h2⟩
      exact ⟨h0, fun i hi => hN i (by omega), h1, h2⟩
  unfold a
  rw [hw]
  have := x1_closed L 1
  unfold x at this
  rw [this]
  have s := T_symm L 1
  push_cast
  norm_num at s ⊢
  linear_combination s

end OMA.A026122Proof

open OMA.S_oeis_a026122 OMA.A026122Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a026122.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [show m + 5 - 1 = (m + 3) + 1 by omega, show m + 5 - 2 = (m + 2) + 1 by omega,
    show m + 5 - 3 = (m + 1) + 1 by omega, show m + 5 = (m + 4) + 1 by omega]
  rw [a_closed, a_closed, a_closed, a_closed]
  push_cast
  linear_combination (norm := (push_cast; ring_nf)) (-2) * c_deriv m (-2)
      + (2*(m:ℤ) + 18) * T_succ m (-2)
      + (-2) * c_deriv m (-1)
      + (14) * T_succ m (-1)
      + (-1) * c_deriv m (0)
      + (-3*(m:ℤ) - 3) * T_succ m (0)
      + (1) * c_deriv m (1)
      + (-11) * T_succ m (1)
      + (24) * T_symm m (1)
      + (4) * c_deriv m (2)
      + (-2*(m:ℤ) - 6) * T_succ m (2)
      + (24) * T_symm m (2)
      + (3) * c_deriv m (3)
      + (9) * T_succ m (3)
      + (12) * T_symm m (3)
      + (2) * c_deriv m (4)
      + (4*(m:ℤ) + 12) * T_succ m (4)
      + (-1) * c_deriv m (5)
      + (-5) * T_succ m (5)
      + (-1) * c_deriv m (6)
      + (-(m:ℤ) - 7) * T_succ m (6)
      + (2*(m:ℤ) + 18) * T_succ (m + 1) (-1)
      + (-2*(m:ℤ) - 4) * T_succ (m + 1) (0)
      + (-3*(m:ℤ) - 17) * T_succ (m + 1) (1)
      + (-(m:ℤ) - 2) * T_succ (m + 1) (2)
      + (2*(m:ℤ) + 13) * T_succ (m + 1) (3)
      + (2*(m:ℤ) + 4) * T_succ (m + 1) (4)
      + (-5) * T_succ (m + 1) (5)
      + ((m:ℤ) + 2) * T_succ (m + 1) (6)
      + (-1) * c_deriv (m + 1) (7)
      + (-(m:ℤ) - 9) * T_succ (m + 1) (7)
      + (2*(m:ℤ) + 18) * T_succ (m + 2) (0)
      + (-4*(m:ℤ) - 22) * T_succ (m + 2) (1)
      + ((m:ℤ) + 9) * T_succ (m + 2) (2)
      + (2*(m:ℤ) + 11) * T_succ (m + 2) (3)
      + (-2*(m:ℤ) - 18) * T_succ (m + 2) (4)
      + (2*(m:ℤ) + 11) * T_succ (m + 2) (5)
      + (-(m:ℤ) - 9) * T_succ (m + 2) (6)
      + (2*(m:ℤ) + 18) * T_succ (m + 3) (1)
      + (-(m:ℤ) - 9) * T_succ (m + 3) (3)
      + (-(m:ℤ) - 9) * T_succ (m + 3) (5)
