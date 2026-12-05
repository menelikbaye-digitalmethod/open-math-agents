import OMAStatements.S_oeis_a395110

-- uses note #468239

/-!
# Full proof of the OEIS A395110 conjecture (Laplacian in {0, 1, 2})

Credit:
- Giedrius Alkauskas proposed OEIS A395110, the count `2 ^ (n / 2)`, and the lower-bound family.
- `@masmt555` proved `parts`, `zero_energy`, and `axial_binary` (PR #123437 / note #468239).
- `@wtho704` proved `interpolate`, `trace_recovery`, and the final bijection from the central trace
  (PR #123437, commit 812cc8b8e49b838a4341239df854295509669467).
- This proof completes the conjecture directly via mixed-difference propagation (`psi_le_two`),
  boundary and corner classification, and octagon peeling (`f - H_a` on `[2, n - 1]^2`), which
  yields both horizontal symmetry (hence `H1`) and central-trace uniqueness (hence `H2`) by
  strong induction on `n` with step `n -> n - 2`.
-/

namespace OMA.A395110Proof

open OMA.S_oeis_a395110

/-- A valid integer grid function on `[1, n]^2` with zero exterior and Laplacian in `{0, 1, 2}`. -/
def Valid (n : ℕ) (f : ℕ × ℕ → ℤ) : Prop :=
  (∀ i j : ℕ, ¬ (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) → f (i, j) = 0) ∧
  (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → lap f i j ∈ ({0, 1, 2} : Set ℤ))

private theorem lap_bounds {n : ℕ} {f : ℕ × ℕ → ℤ} (hf : Valid n f)
    {i j : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    0 ≤ lap f i j ∧ lap f i j ≤ 2 := by
  have h := hf.2 i j hi1 hin hj1 hjn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  omega

private theorem valid_transpose {n : ℕ} {f : ℕ × ℕ → ℤ} (hf : Valid n f) :
    Valid n (fun p => f (p.2, p.1)) := by
  refine ⟨fun i j h => hf.1 j i (by omega), fun i j hi1 hin hj1 hjn => ?_⟩
  have h := hf.2 j i hj1 hjn hi1 hin
  convert h using 1
  simp only [lap]
  ring

private def flipX (n : ℕ) (f : ℕ × ℕ → ℤ) (p : ℕ × ℕ) : ℤ :=
  if 1 ≤ p.1 ∧ p.1 ≤ n then f (n + 1 - p.1, p.2) else 0

private def flipY (n : ℕ) (f : ℕ × ℕ → ℤ) (p : ℕ × ℕ) : ℤ :=
  if 1 ≤ p.2 ∧ p.2 ≤ n then f (p.1, n + 1 - p.2) else 0

private theorem valid_flipX {n : ℕ} {f : ℕ × ℕ → ℤ} (hf : Valid n f) :
    Valid n (flipX n f) := by
  refine ⟨fun i j h => ?_, fun i j hi1 hin hj1 hjn => ?_⟩
  · dsimp only [flipX]
    split_ifs with hx
    · exact hf.1 (n + 1 - i) j (by omega)
    · rfl
  · have h := hf.2 (n + 1 - i) j (by omega) (by omega) hj1 hjn
    have h0 : flipX n f (i, j) = f (n + 1 - i, j) := by
      dsimp only [flipX]; exact if_pos ⟨hi1, hin⟩
    have hl : flipX n f (i - 1, j) = f (n + 1 - i + 1, j) := by
      dsimp only [flipX]
      split_ifs with hx
      · exact congrArg f (Prod.ext (by omega) rfl)
      · rw [hf.1 (n + 1 - i + 1) j (by omega)]
    have hr : flipX n f (i + 1, j) = f (n + 1 - i - 1, j) := by
      dsimp only [flipX]
      split_ifs with hx
      · exact congrArg f (Prod.ext (by omega) rfl)
      · rw [hf.1 (n + 1 - i - 1) j (by omega)]
    have hu : flipX n f (i, j - 1) = f (n + 1 - i, j - 1) := by
      dsimp only [flipX]; exact if_pos ⟨hi1, hin⟩
    have hd : flipX n f (i, j + 1) = f (n + 1 - i, j + 1) := by
      dsimp only [flipX]; exact if_pos ⟨hi1, hin⟩
    have heq : lap (flipX n f) i j = lap f (n + 1 - i) j := by
      simp only [lap, h0, hl, hr, hu, hd]; ring
    rw [heq]
    exact h

private theorem valid_flipY {n : ℕ} {f : ℕ × ℕ → ℤ} (hf : Valid n f) :
    Valid n (flipY n f) :=
  valid_transpose (valid_flipX (valid_transpose hf))

/-! ### Part 1: Grid energy and 4-state edge rules (after `@masmt555`) -/

private theorem parts (n : ℕ) (a b : ℕ → ℤ) :
    (∑ k ∈ Finset.range (n + 1), (a (k + 1) - a k) * (b (k + 1) - b k)) =
    (∑ k ∈ Finset.range n, (2 * a (k + 1) - a k - a (k + 2)) * b (k + 1)) +
      (a (n + 1) - a n) * b (n + 1) - (a 1 - a 0) * b 0 := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private theorem aligned {a b h k : ℤ}
    (ha : |h - 2 * a| ≤ 1) (hb : |k - 2 * b| ≤ 1) : 0 ≤ (a - b) * (h - k) := by
  have h₁ := abs_le.mp ha
  have h₂ := abs_le.mp hb
  rcases lt_trichotomy a b with low | eq | high
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · simp [eq]
  · exact mul_nonneg (by omega) (by omega)

private theorem zero_energy {n : ℕ} (u w h : ℕ → ℕ → ℤ)
    (bounds : ∀ x y, x ≤ n + 1 → y ≤ n + 1 →
      x = 0 ∨ x = n + 1 ∨ y = 0 ∨ y = n + 1 → h x y = 1)
    (au : ∀ x y, 1 ≤ x → x ≤ n → y ≤ n + 1 → |h x y - 2 * u x y| ≤ 1)
    (aw : ∀ x y, 1 ≤ y → y ≤ n → x ≤ n + 1 → |h x y - 2 * w x y| ≤ 1)
    (div : ∀ x y, x < n → y < n →
      (2 * u (x + 1) (y + 1) - u (x + 1) y - u (x + 1) (y + 2)) +
      (2 * w (x + 1) (y + 1) - w x (y + 1) - w (x + 2) (y + 1)) = 0) :
    (∀ x y, x < n → y ≤ n →
      (u (x + 1) (y + 1) - u (x + 1) y) * (h (x + 1) (y + 1) - h (x + 1) y) = 0) ∧
    (∀ x y, y < n → x ≤ n →
      (w (x + 1) (y + 1) - w x (y + 1)) * (h (x + 1) (y + 1) - h x (y + 1)) = 0) := by
  classical
  let A := fun x y => (u (x + 1) (y + 1) - u (x + 1) y) * (h (x + 1) (y + 1) - h (x + 1) y)
  let B := fun x y => (w (x + 1) (y + 1) - w x (y + 1)) * (h (x + 1) (y + 1) - h x (y + 1))
  let X := fun x y => (2 * u (x + 1) (y + 1) - u (x + 1) y - u (x + 1) (y + 2)) * (h (x + 1) (y + 1) - 1)
  let Y := fun x y => (2 * w (x + 1) (y + 1) - w x (y + 1) - w (x + 2) (y + 1)) * (h (x + 1) (y + 1) - 1)
  have sa (x : ℕ) (hx : x < n) : (∑ y ∈ Finset.range (n + 1), A x y) = ∑ y ∈ Finset.range n, X x y := by
    have p := parts n (u (x + 1)) (fun y => h (x + 1) y - 1)
    simpa [A, X, bounds (x + 1) 0 (by omega) (by omega) (by tauto),
      bounds (x + 1) (n + 1) (by omega) le_rfl (by tauto)] using p
  have sb (y : ℕ) (hy : y < n) : (∑ x ∈ Finset.range (n + 1), B x y) = ∑ x ∈ Finset.range n, Y x y := by
    have p := parts n (fun x => w x (y + 1)) (fun x => h x (y + 1) - 1)
    simpa [B, Y, bounds 0 (y + 1) (by omega) (by omega) (by tauto),
      bounds (n + 1) (y + 1) le_rfl (by omega) (by tauto)] using p
  have allzero : (∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (n + 1), A x y) +
      (∑ y ∈ Finset.range n, ∑ x ∈ Finset.range (n + 1), B x y) = 0 := by
    calc
      _ = (∑ x ∈ Finset.range n, ∑ y ∈ Finset.range n, X x y) +
          (∑ y ∈ Finset.range n, ∑ x ∈ Finset.range n, Y x y) :=
        congrArg₂ (· + ·) (Finset.sum_congr rfl (fun x hx => sa x (Finset.mem_range.mp hx)))
          (Finset.sum_congr rfl (fun y hy => sb y (Finset.mem_range.mp hy)))
      _ = (∑ x ∈ Finset.range n, ∑ y ∈ Finset.range n, (X x y + Y x y)) := by
        rw [Finset.sum_comm (s := Finset.range n) (t := Finset.range n) (f := fun y x => Y x y)]
        simp [Finset.sum_add_distrib]
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        apply Finset.sum_eq_zero
        intro y hy
        dsimp [X, Y]
        rw [← add_mul, div x y (Finset.mem_range.mp hx) (Finset.mem_range.mp hy), zero_mul]
  have ga (x y : ℕ) (hx : x < n) (hy : y ≤ n) : 0 ≤ A x y :=
    aligned (au (x + 1) (y + 1) (by omega) (by omega) (by omega))
      (au (x + 1) y (by omega) (by omega) (by omega))
  have gb (y x : ℕ) (hy : y < n) (hx : x ≤ n) : 0 ≤ B x y :=
    aligned (aw (x + 1) (y + 1) (by omega) (by omega) (by omega))
      (aw x (y + 1) (by omega) (by omega) (by omega))
  have posSum (V : ℕ → ℕ → ℤ) (hv : ∀ x y, x < n → y ≤ n → 0 ≤ V x y) :
      0 ≤ ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (n + 1), V x y :=
    Finset.sum_nonneg (fun x hx => Finset.sum_nonneg (fun y hy =>
      hv x y (Finset.mem_range.mp hx) (by simpa using hy)))
  have isolate (V : ℕ → ℕ → ℤ) (hv : ∀ x y, x < n → y ≤ n → 0 ≤ V x y)
      (hz : (∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (n + 1), V x y) = 0)
      (x y : ℕ) (hx : x < n) (hy : y ≤ n) : V x y = 0 := by
    have row := (Finset.sum_eq_zero_iff_of_nonneg (fun x hx =>
      Finset.sum_nonneg (fun y hy => hv x y (Finset.mem_range.mp hx) (by simpa using hy)))).mp hz
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun y hy' => hv x y hx (by simpa using hy'))).mp
      (row x (Finset.mem_range.mpr hx)) y (Finset.mem_range.mpr (by omega))
  have p := posSum A ga
  have q := posSum (fun y x => B x y) gb
  exact ⟨isolate A ga (by omega), fun x y hy hx => isolate (fun y x => B x y) gb (by omega) y x hy hx⟩

private theorem extend_edge {v v₀ h h₀ : ℤ} (b₀ : 0 ≤ v₀ ∧ v₀ ≤ 1)
    (hp : 0 ≤ h₀ ∧ h₀ ≤ 2) (link : |h - 2 * v| ≤ 1) (z : (v - v₀) * (h - h₀) = 0) :
    0 ≤ v ∧ v ≤ 1 := by
  rcases mul_eq_zero.mp z with q | q <;> have t := abs_le.mp link <;> omega

/-- Padded horizontal second difference, zero outside `[1, n]^2`. -/
def axU (n : ℕ) (f : ℕ × ℕ → ℤ) (x y : ℕ) : ℤ :=
  if 1 ≤ x ∧ x ≤ n ∧ 1 ≤ y ∧ y ≤ n then 2 * f (x, y) - f (x - 1, y) - f (x + 1, y) else 0

/-- Padded vertical second difference, zero outside `[1, n]^2`. -/
def axV (n : ℕ) (f : ℕ × ℕ → ℤ) (x y : ℕ) : ℤ :=
  if 1 ≤ x ∧ x ≤ n ∧ 1 ≤ y ∧ y ≤ n then 2 * f (x, y) - f (x, y - 1) - f (x, y + 1) else 0

/-- Mixed second difference on the dual grid `[1, n + 1]^2`. -/
def mixM (f : ℕ × ℕ → ℤ) (x y : ℕ) : ℤ :=
  f (x, y) - f (x - 1, y) - f (x, y - 1) + f (x - 1, y - 1)

private theorem axU_eq_raw {n : ℕ} {f : ℕ × ℕ → ℤ} (hf : Valid n f)
    {x y : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n) (hyn : y ≤ n + 1) :
    axU n f x y = 2 * f (x, y) - f (x - 1, y) - f (x + 1, y) := by
  dsimp only [axU]
  split_ifs with h
  · rfl
  · have hy : y = 0 ∨ y = n + 1 := by omega
    rw [hf.1 x y (by omega), hf.1 (x - 1) y (by omega), hf.1 (x + 1) y (by omega)]
    ring

private theorem axV_eq_raw {n : ℕ} {f : ℕ × ℕ → ℤ} (hf : Valid n f)
    {x y : ℕ} (hxn : x ≤ n + 1) (hy1 : 1 ≤ y) (hyn : y ≤ n) :
    axV n f x y = 2 * f (x, y) - f (x, y - 1) - f (x, y + 1) := by
  dsimp only [axV]
  split_ifs with h
  · rfl
  · have hx : x = 0 ∨ x = n + 1 := by omega
    rw [hf.1 x y (by omega), hf.1 x (y - 1) (by omega), hf.1 x (y + 1) (by omega)]
    ring

private theorem axU_out {n : ℕ} {f : ℕ × ℕ → ℤ} {x y : ℕ}
    (h : ¬ (1 ≤ x ∧ x ≤ n ∧ 1 ≤ y ∧ y ≤ n)) : axU n f x y = 0 := by
  simp [axU, h]

private theorem axV_out {n : ℕ} {f : ℕ × ℕ → ℤ} {x y : ℕ}
    (h : ¬ (1 ≤ x ∧ x ≤ n ∧ 1 ≤ y ∧ y ≤ n)) : axV n f x y = 0 := by
  simp [axV, h]

private theorem balance {n : ℕ} {f : ℕ × ℕ → ℤ} (hf : Valid n f)
    {x y : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n) :
    2 * axU n f x y - axU n f x (y - 1) - axU n f x (y + 1) =
    2 * axV n f x y - axV n f (x - 1) y - axV n f (x + 1) y := by
  rw [axU_eq_raw hf hx1 hxn (by omega), axU_eq_raw hf hx1 hxn (by omega),
      axU_eq_raw hf hx1 hxn (by omega), axV_eq_raw hf (by omega) hy1 hyn,
      axV_eq_raw hf (by omega) hy1 hyn, axV_eq_raw hf (by omega) hy1 hyn]
  ring

private theorem mixM_horiz {n : ℕ} {f : ℕ × ℕ → ℤ} (hf : Valid n f)
    {x y : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n + 1) :
    mixM f x y - mixM f (x + 1) y = axU n f x y - axU n f x (y - 1) := by
  rw [axU_eq_raw hf hx1 hxn hyn, axU_eq_raw hf hx1 hxn (by omega)]
  simp only [mixM, Nat.add_sub_cancel]
  ring

private theorem mixM_vert {n : ℕ} {f : ℕ × ℕ → ℤ} (hf : Valid n f)
    {x y : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n + 1) (hy1 : 1 ≤ y) (hyn : y ≤ n) :
    mixM f x y - mixM f x (y + 1) = axV n f x y - axV n f (x - 1) y := by
  rw [axV_eq_raw hf hxn hy1 hyn, axV_eq_raw hf (by omega) hy1 hyn]
  simp only [mixM, Nat.add_sub_cancel]
  ring

/-- Binary axial curvatures together with the vertical and horizontal edge-alignment laws. -/
private theorem axial_structure {n : ℕ} {f : ℕ × ℕ → ℤ} (hf : Valid n f) :
    (∀ x y, 0 ≤ axU n f x y ∧ axU n f x y ≤ 1) ∧
    (∀ x y, 0 ≤ axV n f x y ∧ axV n f x y ≤ 1) ∧
    (∀ x y, 1 ≤ x → x ≤ n → y ≤ n →
      (axU n f x (y + 1) - axU n f x y) *
        ((axU n f x (y + 1) - axV n f x (y + 1)) - (axU n f x y - axV n f x y)) = 0) ∧
    (∀ x y, x ≤ n → 1 ≤ y → y ≤ n →
      (axV n f (x + 1) y - axV n f x y) *
        ((axU n f (x + 1) y - axV n f (x + 1) y) - (axU n f x y - axV n f x y)) = 0) := by
  let U := fun x y => axU n f x y
  let W := fun x y => 1 - axV n f x y
  let H := fun x y => 1 + axU n f x y - axV n f x y
  have bh (x y : ℕ) (_ : x ≤ n + 1) (_ : y ≤ n + 1)
      (b : x = 0 ∨ x = n + 1 ∨ y = 0 ∨ y = n + 1) : H x y = 1 := by
    dsimp [H]
    rw [axU_out (by omega), axV_out (by omega)]
    ring
  have ua (x y : ℕ) (x₀ : 1 ≤ x) (xn : x ≤ n) (yn : y ≤ n + 1) : |H x y - 2 * U x y| ≤ 1 := by
    by_cases b : y = 0 ∨ y = n + 1
    · dsimp [H, U]; rw [axU_out (by omega), axV_out (by omega)]; norm_num
    · have p := lap_bounds hf (i := x) (j := y) x₀ xn (by omega) (by omega)
      dsimp [H, U]
      rw [axU_eq_raw hf x₀ xn yn, axV_eq_raw hf (by omega) (by omega) (by omega)]
      simp only [lap] at p
      exact abs_le.mpr (by omega)
  have wa (x y : ℕ) (y₀ : 1 ≤ y) (yn : y ≤ n) (xn : x ≤ n + 1) : |H x y - 2 * W x y| ≤ 1 := by
    by_cases b : x = 0 ∨ x = n + 1
    · dsimp [H, W]; rw [axU_out (by omega), axV_out (by omega)]; norm_num
    · have p := lap_bounds hf (i := x) (j := y) (by omega) (by omega) y₀ yn
      dsimp [H, W]
      rw [axU_eq_raw hf (by omega) (by omega) (by omega), axV_eq_raw hf xn y₀ yn]
      simp only [lap] at p
      exact abs_le.mpr (by omega)
  obtain ⟨zu, zw⟩ := zero_energy U W H bh ua wa (by
    intro x y hx hy
    dsimp [U, W]
    have hb := balance hf (show 1 ≤ x + 1 by omega) (by omega) (show 1 ≤ y + 1 by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hb
    linarith)
  have cells (k : ℕ) (x y : ℕ) (hk : x + y ≤ k) (xn : x < n) (yn : y < n) :
      (0 ≤ U (x + 1) (y + 1) ∧ U (x + 1) (y + 1) ≤ 1) ∧
      (0 ≤ W (x + 1) (y + 1) ∧ W (x + 1) (y + 1) ≤ 1) := by
    induction k using Nat.strong_induction_on generalizing x y with
    | h k ih =>
      have prevu : (0 ≤ U (x + 1) y ∧ U (x + 1) y ≤ 1) ∧ (0 ≤ H (x + 1) y ∧ H (x + 1) y ≤ 2) := by
        cases y with
        | zero =>
          dsimp [U, H]
          rw [axU_out (by omega), axV_out (by omega)]
          omega
        | succ t =>
          have v := ih (x + t) (by omega) x t (by omega) xn (by omega)
          dsimp [H, U, W] at v ⊢
          omega
      have prevw : (0 ≤ W x (y + 1) ∧ W x (y + 1) ≤ 1) ∧ (0 ≤ H x (y + 1) ∧ H x (y + 1) ≤ 2) := by
        cases x with
        | zero =>
          dsimp [W, H]
          rw [axU_out (by omega), axV_out (by omega)]
          omega
        | succ t =>
          have v := ih (t + y) (by omega) t y (by omega) (by omega) yn
          dsimp [H, U, W] at v ⊢
          omega
      exact ⟨extend_edge prevu.1 prevu.2 (ua _ _ (by omega) (by omega) (by omega)) (zu x y xn (by omega)),
        extend_edge prevw.1 prevw.2 (wa _ _ (by omega) (by omega) (by omega)) (zw x y yn (by omega))⟩
  have hU : ∀ x y, 0 ≤ axU n f x y ∧ axU n f x y ≤ 1 := by
    intro x y
    by_cases ins : 1 ≤ x ∧ x ≤ n ∧ 1 ≤ y ∧ y ≤ n
    · obtain ⟨x', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
      obtain ⟨y', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
      exact (cells (x' + y') x' y' le_rfl (by omega) (by omega)).1
    · rw [axU_out ins]; omega
  have hV : ∀ x y, 0 ≤ axV n f x y ∧ axV n f x y ≤ 1 := by
    intro x y
    by_cases ins : 1 ≤ x ∧ x ≤ n ∧ 1 ≤ y ∧ y ≤ n
    · obtain ⟨x', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
      obtain ⟨y', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
      have h := (cells (x' + y') x' y' le_rfl (by omega) (by omega)).2
      dsimp [W] at h
      simp only [Nat.succ_eq_add_one]
      omega
    · rw [axV_out ins]; omega
  refine ⟨hU, hV, ?_, ?_⟩
  · intro x y hx1 hxn hyn
    obtain ⟨x', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    have h := zu x' y (by omega) hyn
    dsimp [U, H] at h
    convert h using 1; ring
  · intro x y hxn hy1 hyn
    obtain ⟨y', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
    have h := zw x y' (by omega) hxn
    dsimp [W, H] at h
    have h' : -(axV n f (x + 1) (y' + 1) - axV n f x (y' + 1)) *
        ((axU n f (x + 1) (y' + 1) - axV n f (x + 1) (y' + 1)) -
         (axU n f x (y' + 1) - axV n f x (y' + 1))) = 0 := by
      convert h using 1; ring
    linarith

private theorem vert_rule {n : ℕ} {f : ℕ × ℕ → ℤ} (hf : Valid n f)
    {x y : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n) (hyn : y ≤ n)
    (hne : axU n f x (y + 1) ≠ axU n f x y) :
    axV n f x (y + 1) - axV n f x y = axU n f x (y + 1) - axU n f x y := by
  have h := (axial_structure hf).2.2.1 x y hx1 hxn hyn
  rcases mul_eq_zero.mp h with h1 | h2
  · exact absurd (sub_eq_zero.mp h1) hne
  · omega

private theorem horiz_rule {n : ℕ} {f : ℕ × ℕ → ℤ} (hf : Valid n f)
    {x y : ℕ} (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n)
    (hne : axV n f (x + 1) y ≠ axV n f x y) :
    axU n f (x + 1) y - axU n f x y = axV n f (x + 1) y - axV n f x y := by
  have h := (axial_structure hf).2.2.2 x y hxn hy1 hyn
  rcases mul_eq_zero.mp h with h1 | h2
  · exact absurd (sub_eq_zero.mp h1) hne
  · omega

/-! ### Part 2: Mixed-difference propagation (`psi_le_two`) -/

/-- Functional tracking downward drops of `mixM` augmented by flanking `axU` bits. -/
def psi (n : ℕ) (f : ℕ × ℕ → ℤ) (y a b : ℕ) : ℤ :=
  mixM f a y - mixM f b y + axU n f (a - 1) y + axU n f b y

private theorem psi_left_red {n : ℕ} {f : ℕ × ℕ → ℤ} (hf : Valid n f)
    {y a b : ℕ} (hy1 : 1 ≤ y) (hyn : y ≤ n) (ha1 : 1 ≤ a) (hab : a + 2 ≤ b) (hbn : b ≤ n + 1)
    (hpsi : 3 ≤ psi n f y a b)
    (hmin : ∀ a₁ b₁, 1 ≤ a₁ → a₁ < b₁ → b₁ ≤ n + 1 → b₁ - a₁ < b - a → psi n f y a₁ b₁ ≤ 2) :
    ∃ a', a ≤ a' ∧ a' ≤ b ∧
      mixM f a' (y + 1) = mixM f a y ∧ axU n f (a' - 1) (y + 1) = 1 ∧
      (∀ x, a ≤ x → x < a' → mixM f x y = mixM f a y) ∧
      (a' = a ∨
        (a' = a + 1 ∧ axV n f a y = 0 ∧ axV n f (a + 1) y = 0) ∨
        (a < a' ∧ axV n f (a' - 1) y = 1 ∧ axV n f (a' - 2) y = 1 ∧ axV n f a' y = 0)) := by
  obtain ⟨hU, hV, _, _⟩ := axial_structure hf
  have hlt : psi n f y (a + 1) b ≤ 2 := hmin (a + 1) b (by omega) (by omega) hbn (by omega)
  have hdiff : psi n f y a b - psi n f y (a + 1) b = axU n f (a - 1) y - axU n f a (y - 1) := by
    dsimp only [psi]
    rw [Nat.add_sub_cancel]
    have hm := mixM_horiz hf ha1 (by omega) hy1 (by omega)
    linarith
  have hua : axU n f (a - 1) y = 1 := by
    have := hU (a - 1) y; have := hU a (y - 1); omega
  have huay : axU n f a (y - 1) = 0 := by
    have := hU (a - 1) y; have := hU a (y - 1); omega
  have ha2 : 2 ≤ a := by
    by_contra hlt2
    have h0 : a - 1 = 0 := by omega
    rw [h0, axU_out (by omega)] at hua; omega
  have hub1 : axU n f b y ≤ 1 := (hU b y).2
  have hMb_lt : mixM f b y < mixM f a y := by
    dsimp only [psi] at hpsi; omega
  -- Case split on V(a - 1, y)
  have hv_am1 := hV (a - 1) y
  by_cases hV1 : axV n f (a - 1) y = 0
  · -- Case L1: (a - 1, y) = H (U = 1, V = 0)
    have hUdn : axU n f (a - 1) (y + 1) = 1 := by
      by_contra hne
      have h0 : axU n f (a - 1) (y + 1) = 0 := by have := hU (a - 1) (y + 1); omega
      have hvr := vert_rule hf (x := a - 1) (y := y) (by omega) (by omega) hyn (by omega)
      have := hV (a - 1) (y + 1); omega
    have hVrt : axV n f a y = 0 := by
      by_contra hne
      have h1 : axV n f a y = 1 := by have := hV a y; omega
      have hhr := horiz_rule hf (x := a - 1) (by omega) hy1 hyn (by rw [show a - 1 + 1 = a by omega]; omega)
      rw [show a - 1 + 1 = a by omega] at hhr
      have := hU a y; omega
    have hMa : mixM f a (y + 1) = mixM f a y := by
      have hm := mixM_vert hf ha1 (by omega) hy1 hyn
      omega
    exact ⟨a, le_rfl, by omega, hMa, hUdn, fun _ hx1 hx2 => by omega, Or.inl rfl⟩
  · -- Case L2: V(a - 1, y) = 1, so (a - 1, y) = #
    have hVam1 : axV n f (a - 1) y = 1 := by omega
    by_cases hVa : axV n f a y = 0
    · -- Case L2a: V(a, y) = 0, so (a, y) = .
      have hUa : axU n f a y = 0 := by
        by_contra hne
        have h1 : axU n f a y = 1 := by have := hU a y; omega
        have hhr := horiz_rule hf (x := a - 1) (by omega) hy1 hyn (by rw [show a - 1 + 1 = a by omega]; omega)
        rw [show a - 1 + 1 = a by omega] at hhr
        omega
      have hMap1 : mixM f (a + 1) y = mixM f a y := by
        have hm := mixM_horiz hf ha1 (by omega) hy1 (by omega)
        omega
      have hbal := balance hf ha1 (by omega) hy1 hyn
      have hUdn : axU n f a (y + 1) = 1 := by
        have := hU a (y + 1); have := hV (a + 1) y; omega
      have hVap1 : axV n f (a + 1) y = 0 := by
        have := hU a (y + 1); have := hV (a + 1) y; omega
      have hMa' : mixM f (a + 1) (y + 1) = mixM f a y := by
        have hm := mixM_vert hf (x := a + 1) (y := y) (by omega) (by omega) hy1 hyn
        simp only [Nat.add_sub_cancel] at hm
        omega
      refine ⟨a + 1, by omega, by omega, hMa', by rw [Nat.add_sub_cancel]; exact hUdn, ?_, Or.inr (Or.inl ⟨rfl, hVa, hVap1⟩)⟩
      intro x hx1 hx2
      have : x = a := by omega
      subst this; rfl
    · -- Case L2b: V(a, y) = 1. Follow the V-run rightward to the first c >= a with U(c, y) = 1.
      have hVa1 : axV n f a y = 1 := by have := hV a y; omega
      have find_c : ∀ k x, a ≤ x → x ≤ n → n + 1 - x ≤ k → axV n f x y = 1 →
          (∀ t, a ≤ t → t < x → axU n f t y = 0 ∧ axV n f t y = 1) →
          ∃ c, x ≤ c ∧ c ≤ n ∧ axU n f c y = 1 ∧ axV n f c y = 1 ∧
            (∀ t, a ≤ t → t < c → axU n f t y = 0 ∧ axV n f t y = 1) := by
        intro k
        induction k with
        | zero => intro x _ hxn hk; omega
        | succ k ih =>
          intro x hax hxn hk hVx hprev
          by_cases hUx : axU n f x y = 1
          · exact ⟨x, le_rfl, hxn, hUx, hVx, hprev⟩
          · have hUx0 : axU n f x y = 0 := by have := hU x y; omega
            have hVxp1 : axV n f (x + 1) y = 1 := by
              by_contra hne
              have h0 : axV n f (x + 1) y = 0 := by have := hV (x + 1) y; omega
              have hhr := horiz_rule hf hxn hy1 hyn (by omega)
              have := hU (x + 1) y; omega
            have hxp1n : x + 1 ≤ n := by
              by_contra hgt
              have h0 : axV n f (x + 1) y = 0 := axV_out (by omega)
              omega
            obtain ⟨c, hxc, hcn, hUc, hVc, hall⟩ := ih (x + 1) (by omega) hxp1n (by omega) hVxp1 (by
              intro t hat htx
              by_cases heq : t = x
              · subst heq; exact ⟨hUx0, hVx⟩
              · exact hprev t hat (by omega))
            exact ⟨c, by omega, hcn, hUc, hVc, hall⟩
      obtain ⟨c, hac, hcn, hUc, hVc, hall⟩ := find_c (n + 1 - a) a le_rfl (by omega) le_rfl hVa1
        (fun _ h1 h2 => by omega)
      -- Along [a, c], M is constant equal to M(a, y)
      have hMconst : ∀ x, a ≤ x → x ≤ c → mixM f x y = mixM f a y := by
        intro x hax hxc
        induction x with
        | zero => omega
        | succ x ih =>
          by_cases hax' : a ≤ x
          · have hprev := ih hax' (by omega)
            obtain ⟨hUx0, hVx1⟩ := hall x hax' (by omega)
            have hUup : axU n f x (y - 1) = 0 := by
              by_contra hne
              have h1 : axU n f x (y - 1) = 1 := by have := hU x (y - 1); omega
              have hvr := vert_rule hf (x := x) (y := y - 1) (by omega) (by omega) (by omega)
                (by rw [show y - 1 + 1 = y by omega]; omega)
              rw [show y - 1 + 1 = y by omega] at hvr
              have := hV x (y - 1); omega
            have hm := mixM_horiz hf (x := x) (y := y) (by omega) (by omega) hy1 (by omega)
            omega
          · have : x + 1 = a := by omega
            rw [this]
      have hcb : c < b := by
        by_contra hge
        have hEq := hMconst b (by omega) (by omega)
        omega
      have hVcm1 : axV n f (c - 1) y = 1 := by
        by_cases hca : c = a
        · subst hca; exact hVam1
        · exact (hall (c - 1) (by omega) (by omega)).2
      have hUcy : axU n f c (y - 1) = 0 := by
        by_contra hne
        have h1 : axU n f c (y - 1) = 1 := by have := hU c (y - 1); omega
        have hm := mixM_horiz hf (by omega) hcn hy1 (by omega)
        have hMcp1 : mixM f (c + 1) y = mixM f a y := by
          have := hMconst c hac le_rfl; omega
        by_cases hcp1b : c + 1 = b
        · rw [hcp1b] at hMcp1; omega
        · have hle2 := hmin (c + 1) b (by omega) (by omega) hbn (by omega)
          dsimp only [psi] at hle2 hpsi
          rw [Nat.add_sub_cancel, hMcp1, hUc] at hle2
          omega
      have hbal := balance hf (by omega) hcn hy1 hyn
      have hUdn : axU n f c (y + 1) = 1 := by
        have := hU c (y + 1); have := hV (c + 1) y; omega
      have hVcp1 : axV n f (c + 1) y = 0 := by
        have := hU c (y + 1); have := hV (c + 1) y; omega
      have hMcp1 : mixM f (c + 1) y = mixM f a y - 1 := by
        have hm := mixM_horiz hf (by omega) hcn hy1 (by omega)
        have := hMconst c hac le_rfl; omega
      have hMa' : mixM f (c + 1) (y + 1) = mixM f a y := by
        have hm := mixM_vert hf (x := c + 1) (y := y) (by omega) (by omega) hy1 hyn
        simp only [Nat.add_sub_cancel] at hm
        omega
      refine ⟨c + 1, by omega, by omega, hMa', by rw [Nat.add_sub_cancel]; exact hUdn, ?_,
        Or.inr (Or.inr ⟨by omega, by rw [Nat.add_sub_cancel]; exact hVc, ?_, hVcp1⟩)⟩
      · intro x hax hxc
        exact hMconst x hax (by omega)
      · rw [show c + 1 - 2 = c - 1 by omega]; exact hVcm1

private theorem psi_right_red {n : ℕ} {f : ℕ × ℕ → ℤ} (hf : Valid n f)
    {y a b : ℕ} (hy1 : 1 ≤ y) (hyn : y ≤ n) (ha1 : 1 ≤ a) (hab : a + 2 ≤ b) (hbn : b ≤ n + 1)
    (hpsi : 3 ≤ psi n f y a b)
    (hmin : ∀ a₁ b₁, 1 ≤ a₁ → a₁ < b₁ → b₁ ≤ n + 1 → b₁ - a₁ < b - a → psi n f y a₁ b₁ ≤ 2) :
    ∃ b', a ≤ b' ∧ b' ≤ b ∧
      mixM f b' (y + 1) = mixM f b y ∧ axU n f b' (y + 1) = 1 ∧
      (∀ x, b' < x → x ≤ b → mixM f x y = mixM f b y) ∧
      (b' = b ∨
        (b' = b - 1 ∧ axV n f (b - 1) y = 0 ∧ axV n f (b - 2) y = 0) ∨
        (b' < b ∧ axV n f b' y = 1 ∧ axV n f (b' + 1) y = 1 ∧ axV n f (b' - 1) y = 0)) := by
  -- Apply psi_left_red to flipX n f!
  let g := flipX n f
  have hg : Valid n g := valid_flipX hf
  have hUg : ∀ x r, x ≤ n + 1 → r ≤ n + 1 → axU n g x r = axU n f (n + 1 - x) r := by
    intro x r hxn hrn
    by_cases ins : 1 ≤ x ∧ x ≤ n ∧ 1 ≤ r ∧ r ≤ n
    · rw [axU_eq_raw hg ins.1 ins.2.1 (by omega), axU_eq_raw hf (by omega) (by omega) (by omega)]
      have h0 : g (x, r) = f (n + 1 - x, r) := by dsimp [g, flipX]; exact if_pos ⟨ins.1, ins.2.1⟩
      have hl : g (x - 1, r) = f (n + 1 - x + 1, r) := by
        dsimp [g, flipX]; split_ifs with h
        · exact congrArg f (Prod.ext (by omega) rfl)
        · rw [hf.1 (n + 1 - x + 1) r (by omega)]
      have hr : g (x + 1, r) = f (n + 1 - x - 1, r) := by
        dsimp [g, flipX]; split_ifs with h
        · exact congrArg f (Prod.ext (by omega) rfl)
        · rw [hf.1 (n + 1 - x - 1) r (by omega)]
      rw [h0, hl, hr]; ring
    · rw [axU_out ins, axU_out (by omega)]
  have hVg : ∀ x r, x ≤ n + 1 → r ≤ n + 1 → axV n g x r = axV n f (n + 1 - x) r := by
    intro x r hxn hrn
    by_cases ins : 1 ≤ x ∧ x ≤ n ∧ 1 ≤ r ∧ r ≤ n
    · rw [axV_eq_raw hg (by omega) ins.2.2.1 ins.2.2.2, axV_eq_raw hf (by omega) ins.2.2.1 ins.2.2.2]
      have h0 : g (x, r) = f (n + 1 - x, r) := by dsimp [g, flipX]; exact if_pos ⟨ins.1, ins.2.1⟩
      have hu : g (x, r - 1) = f (n + 1 - x, r - 1) := by dsimp [g, flipX]; exact if_pos ⟨ins.1, ins.2.1⟩
      have hd : g (x, r + 1) = f (n + 1 - x, r + 1) := by dsimp [g, flipX]; exact if_pos ⟨ins.1, ins.2.1⟩
      rw [h0, hu, hd]
    · rw [axV_out ins, axV_out (by omega)]
  have hMg : ∀ x r, 1 ≤ x → x ≤ n + 1 → 1 ≤ r → r ≤ n + 1 →
      mixM g x r = -mixM f (n + 2 - x) r := by
    intro x r hx1 hxn hr1 hrn
    have hgx (u v : ℕ) (hu : u ≤ n + 1) : g (u, v) = f (n + 1 - u, v) := by
      dsimp [g, flipX]
      split_ifs with h
      · rfl
      · rw [hf.1 (n + 1 - u) v (by omega)]
    dsimp only [mixM]
    rw [hgx x r hxn, hgx (x - 1) r (by omega), hgx x (r - 1) hxn, hgx (x - 1) (r - 1) (by omega)]
    rw [show n + 1 - (x - 1) = n + 2 - x by omega, show n + 2 - x - 1 = n + 1 - x by omega]
    ring
  have hpsig : ∀ p q, 1 ≤ p → p < q → q ≤ n + 1 →
      psi n g y p q = psi n f y (n + 2 - q) (n + 2 - p) := by
    intro p q hp1 hpq hqn
    dsimp only [psi]
    rw [hMg p y hp1 (by omega) hy1 (by omega), hMg q y (by omega) hqn hy1 (by omega),
        hUg (p - 1) y (by omega) (by omega), hUg q y hqn (by omega)]
    rw [show n + 1 - (p - 1) = n + 2 - p by omega, show n + 2 - q - 1 = n + 1 - q by omega]
    ring
  have hpsig_ab : 3 ≤ psi n g y (n + 2 - b) (n + 2 - a) := by
    rw [hpsig (n + 2 - b) (n + 2 - a) (by omega) (by omega) (by omega)]
    rw [show n + 2 - (n + 2 - a) = a by omega, show n + 2 - (n + 2 - b) = b by omega]
    exact hpsi
  have hming : ∀ p q, 1 ≤ p → p < q → q ≤ n + 1 →
      q - p < (n + 2 - a) - (n + 2 - b) → psi n g y p q ≤ 2 := by
    intro p q hp1 hpq hqn hlt
    rw [hpsig p q hp1 hpq hqn]
    exact hmin (n + 2 - q) (n + 2 - p) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨p', hp1, hp2, hMp', hUp', hMconst, hcases⟩ :=
    psi_left_red hg hy1 hyn (by omega) (by omega) (by omega) hpsig_ab hming
  refine ⟨n + 2 - p', by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have hm1 := hMg p' (y + 1) (by omega) (by omega) (by omega) (by omega)
    have hm2 := hMg (n + 2 - b) y (by omega) (by omega) hy1 (by omega)
    rw [show n + 2 - (n + 2 - b) = b by omega] at hm2
    omega
  · have hu1 := hUg (p' - 1) (y + 1) (by omega) (by omega)
    rw [show n + 1 - (p' - 1) = n + 2 - p' by omega] at hu1
    omega
  · intro x hx1 hx2
    have hmc := hMconst (n + 2 - x) (by omega) (by omega)
    have hm1 := hMg (n + 2 - x) y (by omega) (by omega) hy1 (by omega)
    have hm2 := hMg (n + 2 - b) y (by omega) (by omega) hy1 (by omega)
    rw [show n + 2 - (n + 2 - x) = x by omega] at hm1
    rw [show n + 2 - (n + 2 - b) = b by omega] at hm2
    omega
  · rcases hcases with heq | ⟨heq, hv1, hv2⟩ | ⟨hlt, hv1, hv2, hv3⟩
    · exact Or.inl (by omega)
    · refine Or.inr (Or.inl ⟨by omega, ?_, ?_⟩)
      · have h1 := hVg (n + 2 - b) y (by omega) (by omega)
        rw [show n + 1 - (n + 2 - b) = b - 1 by omega] at h1; omega
      · have h2 := hVg (n + 2 - b + 1) y (by omega) (by omega)
        rw [show n + 1 - (n + 2 - b + 1) = b - 2 by omega] at h2; omega
    · refine Or.inr (Or.inr ⟨by omega, ?_, ?_, ?_⟩)
      · have h1 := hVg (p' - 1) y (by omega) (by omega)
        rw [show n + 1 - (p' - 1) = n + 2 - p' by omega] at h1; omega
      · have h2 := hVg (p' - 2) y (by omega) (by omega)
        rw [show n + 1 - (p' - 2) = n + 2 - p' + 1 by omega] at h2; omega
      · have h3 := hVg p' y (by omega) (by omega)
        rw [show n + 1 - p' = n + 2 - p' - 1 by omega] at h3; omega

private theorem psi_step {n : ℕ} {f : ℕ × ℕ → ℤ} (hf : Valid n f)
    {y : ℕ} (hy1 : 1 ≤ y) (hyn : y ≤ n)
    (h : ∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ n + 1 ∧ 3 ≤ psi n f y a b) :
    ∃ a' b', 1 ≤ a' ∧ a' < b' ∧ b' ≤ n + 1 ∧ 3 ≤ psi n f (y + 1) a' b' := by
  classical
  have hex : ∃ w, ∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ n + 1 ∧ b - a = w ∧ 3 ≤ psi n f y a b := by
    obtain ⟨a, b, ha1, hab, hbn, hpsi⟩ := h
    exact ⟨b - a, a, b, ha1, hab, hbn, rfl, hpsi⟩
  let w := Nat.find hex
  obtain ⟨a, b, ha1, hab, hbn, hw, hpsi⟩ := Nat.find_spec hex
  have hmin : ∀ a₁ b₁, 1 ≤ a₁ → a₁ < b₁ → b₁ ≤ n + 1 → b₁ - a₁ < b - a → psi n f y a₁ b₁ ≤ 2 := by
    intro a₁ b₁ h1 h2 h3 hlt
    by_contra hge
    exact Nat.find_min hex (show b₁ - a₁ < w by omega) ⟨a₁, b₁, h1, h2, h3, rfl, by omega⟩
  obtain ⟨hU, hV, _, _⟩ := axial_structure hf
  -- Rule out b = a + 1
  have hab2 : a + 2 ≤ b := by
    by_contra hlt
    have hb : b = a + 1 := by omega
    subst hb
    have hm := mixM_horiz hf ha1 (by omega) hy1 (by omega)
    dsimp only [psi] at hpsi
    have hUa : axU n f a y = 1 := by
      have := hU a y; have := hU a (y - 1); have := hU (a - 1) y; have := hU (a + 1) y; omega
    have hUay : axU n f a (y - 1) = 0 := by
      have := hU a y; have := hU a (y - 1); have := hU (a - 1) y; have := hU (a + 1) y; omega
    have hUam1 : axU n f (a - 1) y = 1 := by
      have := hU a y; have := hU a (y - 1); have := hU (a - 1) y; have := hU (a + 1) y; omega
    have hUap1 : axU n f (a + 1) y = 1 := by
      have := hU a y; have := hU a (y - 1); have := hU (a - 1) y; have := hU (a + 1) y; omega
    have hVa : axV n f a y = 1 := by
      have hvr := vert_rule hf ha1 (by omega) (y := y - 1) (by omega)
        (by rw [show y - 1 + 1 = y by omega]; omega)
      rw [show y - 1 + 1 = y by omega] at hvr
      have := hV a (y - 1); have := hV a y; omega
    have ha2 : 2 ≤ a := by
      by_contra h0; have : a - 1 = 0 := by omega
      rw [this, axU_out (by omega)] at hUam1; omega
    have han : a + 1 ≤ n := by
      by_contra h0; rw [axU_out (by omega)] at hUap1; omega
    have hVam1 : axV n f (a - 1) y = 1 := by
      by_contra hne
      have h0 : axV n f (a - 1) y = 0 := by have := hV (a - 1) y; omega
      have hhr := horiz_rule hf (x := a - 1) (by omega) hy1 hyn
        (by rw [show a - 1 + 1 = a by omega]; omega)
      rw [show a - 1 + 1 = a by omega] at hhr; omega
    have hVap1 : axV n f (a + 1) y = 1 := by
      by_contra hne
      have h0 : axV n f (a + 1) y = 0 := by have := hV (a + 1) y; omega
      have hhr := horiz_rule hf (x := a) (by omega) hy1 hyn (by omega)
      omega
    have hbal := balance hf ha1 (by omega) hy1 hyn
    have := hU a (y + 1)
    omega
  obtain ⟨a', ha'1, ha'2, hMa', hUa', hMcL, hcaseL⟩ := psi_left_red hf hy1 hyn ha1 hab2 hbn hpsi hmin
  obtain ⟨b', hb'1, hb'2, hMb', hUb', hMcR, hcaseR⟩ := psi_right_red hf hy1 hyn ha1 hab2 hbn hpsi hmin
  have hMab : mixM f b y < mixM f a y := by
    dsimp only [psi] at hpsi
    have := hU (a - 1) y; have := hU b y; omega
  have hab' : a' < b' := by
    by_contra hge
    by_cases heq : a' = b'
    · subst heq; omega
    by_cases hgap : b' + 2 ≤ a'
    · have h1 := hMcL (b' + 1) (by omega) (by omega)
      have h2 := hMcR (b' + 1) (by omega) (by omega)
      omega
    · have hstep : a' = b' + 1 := by omega
      rcases hcaseL with hL1 | ⟨hL2, hVa0, hVap1⟩ | ⟨hL3, hVc1, hVcm1, hVcp1⟩
      · omega
      · rcases hcaseR with hR1 | ⟨hR2, hVb1, hVb2⟩ | ⟨hR3, hVd1, hVdp1, hVdm1⟩
        · omega
        · omega
        · have : b' = a := by omega
          rw [this] at hVd1; omega
      · rcases hcaseR with hR1 | ⟨hR2, hVb1, hVb2⟩ | ⟨hR3, hVd1, hVdp1, hVdm1⟩
        · omega
        · rw [show a' - 1 = b - 1 by omega] at hVc1; omega
        · rw [show a' - 2 = b' - 1 by omega] at hVcm1; omega
  refine ⟨a', b', by omega, hab', by omega, ?_⟩
  dsimp only [psi]
  omega

private theorem psi_le_two {n : ℕ} {f : ℕ × ℕ → ℤ} (hf : Valid n f)
    {y a b : ℕ} (hy1 : 1 ≤ y) (hyn : y ≤ n + 1) (ha1 : 1 ≤ a) (hab : a < b) (hbn : b ≤ n + 1) :
    psi n f y a b ≤ 2 := by
  have hbot : ∀ a b, 1 ≤ a → a < b → b ≤ n + 1 → psi n f (n + 1) a b ≤ 0 := by
    intro a b ha1 hab hbn
    dsimp only [psi]
    rw [axU_out (by omega), axU_out (by omega)]
    have hmon : ∀ k, a + k ≤ n + 1 → mixM f a (n + 1) ≤ mixM f (a + k) (n + 1) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hm := mixM_horiz hf (x := a + k) (by omega) (by omega) (y := n + 1) (by omega) le_rfl
        rw [axU_out (x := a + k) (y := n + 1) (by omega)] at hm
        have hU0 := (axial_structure hf).1 (a + k) n
        rw [Nat.add_sub_cancel] at hm
        rw [show a + (k + 1) = a + k + 1 by omega]
        linarith
    have := hmon (b - a) (by omega)
    rw [Nat.add_sub_of_le (by omega : a ≤ b)] at this
    omega
  have hind : ∀ k y, 1 ≤ y → y ≤ n + 1 → n + 1 - y ≤ k →
      ¬ ∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ n + 1 ∧ 3 ≤ psi n f y a b := by
    intro k
    induction k with
    | zero =>
      intro y hy1 hyn hk ⟨a, b, ha1, hab, hbn, hpsi⟩
      have hy : y = n + 1 := by omega
      subst hy
      linarith [hbot a b ha1 hab hbn]
    | succ k ih =>
      intro y hy1 hyn hk h
      by_cases hy : y = n + 1
      · subst hy
        obtain ⟨a, b, ha1, hab, hbn, hpsi⟩ := h
        linarith [hbot a b ha1 hab hbn]
      · exact ih (y + 1) (by omega) (by omega) (by omega) (psi_step hf hy1 (by omega) h)
  by_contra hgt
  exact hind (n + 1 - y) y hy1 hyn le_rfl ⟨a, b, ha1, hab, hbn, by omega⟩

private theorem row1_sum_le_two {n : ℕ} (hn : 1 ≤ n) {f : ℕ × ℕ → ℤ} (hf : Valid n f) :
    (∑ k ∈ Finset.range n, axU n f (k + 1) 1) ≤ 2 := by
  have htel : ∀ m, m ≤ n →
      (∑ k ∈ Finset.range m, axU n f (k + 1) 1) = mixM f 1 1 - mixM f (m + 1) 1 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega)]
      have h := mixM_horiz hf (x := m + 1) (by omega) (by omega) (y := 1) le_rfl (by omega)
      rw [axU_out (x := m + 1) (y := 0) (by omega)] at h
      linarith
  rw [htel n le_rfl]
  have hp := psi_le_two hf (y := 1) (a := 1) (b := n + 1) le_rfl (by omega) le_rfl (by omega) le_rfl
  dsimp only [psi] at hp
  rw [axU_out (x := 0) (y := 1) (by omega), axU_out (x := n + 1) (y := 1) (by omega)] at hp
  linarith

/-! ### Part 3: 1D moment identity, exact symmetric boundary, and corner triangles -/

private theorem sum_diff_1d (m : ℕ) (g : ℕ → ℤ) :
    (∑ k ∈ Finset.range m, (2 * g (k + 1) - g k - g (k + 2))) =
    g 1 - g 0 + g m - g (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private theorem sum_moment_1d (m : ℕ) (g : ℕ → ℤ) (h0 : g 0 = 0) :
    (∑ k ∈ Finset.range m, ((m - k : ℕ) : ℤ) * (2 * g (k + 1) - g k - g (k + 2))) =
    ((m + 1 : ℕ) : ℤ) * g 1 - g (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (∑ k ∈ Finset.range (m + 1),
        ((m + 1 - k : ℕ) : ℤ) * (2 * g (k + 1) - g k - g (k + 2))) =
        (∑ k ∈ Finset.range m, ((m - k : ℕ) : ℤ) * (2 * g (k + 1) - g k - g (k + 2))) +
        (∑ k ∈ Finset.range (m + 1), (2 * g (k + 1) - g k - g (k + 2))) := by
      rw [Finset.sum_range_succ (f := fun k => ((m + 1 - k : ℕ) : ℤ) * _),
          Finset.sum_range_succ (f := fun k => 2 * g (k + 1) - g k - g (k + 2))]
      rw [← add_assoc, ← Finset.sum_add_distrib]
      have hcongr : (∑ k ∈ Finset.range m,
          (((m - k : ℕ) : ℤ) * (2 * g (k + 1) - g k - g (k + 2)) +
            (2 * g (k + 1) - g k - g (k + 2)))) =
          ∑ k ∈ Finset.range m, ((m + 1 - k : ℕ) : ℤ) * (2 * g (k + 1) - g k - g (k + 2)) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkm : k < m := Finset.mem_range.mp hk
        rw [show m + 1 - k = m - k + 1 by omega, Nat.cast_add, Nat.cast_one]
        ring
      rw [hcongr]
      simp only [show m + 1 - m = 1 by omega, Nat.cast_one, one_mul]
    rw [hsplit, ih, sum_diff_1d, h0]
    push_cast
    ring

private theorem zero_1d_of_nonneg (m : ℕ) (g : ℕ → ℤ)
    (h0 : g 0 = 0) (hm : g (m + 1) = 0)
    (hu : ∀ k < m, 0 ≤ 2 * g (k + 1) - g k - g (k + 2))
    (h1 : g 1 = 0) : ∀ j ≤ m + 1, g j = 0 := by
  have hsum0 : (∑ k ∈ Finset.range m, ((m - k : ℕ) : ℤ) * (2 * g (k + 1) - g k - g (k + 2))) = 0 := by
    rw [sum_moment_1d m g h0, h1, hm]; ring
  have hall0 : ∀ k < m, 2 * g (k + 1) - g k - g (k + 2) = 0 := by
    have hnn : ∀ k ∈ Finset.range m,
        0 ≤ ((m - k : ℕ) : ℤ) * (2 * g (k + 1) - g k - g (k + 2)) := by
      intro k hk
      exact mul_nonneg (Nat.cast_nonneg _) (hu k (Finset.mem_range.mp hk))
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0
    intro k hk
    have hz := hzero k (Finset.mem_range.mpr hk)
    rcases mul_eq_zero.mp hz with hpos | hval
    · omega
    · exact hval
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => exact h0
    | 1 => exact h1
    | k + 2 =>
      have hk := hall0 k (by omega)
      have hk0 := ih k (by omega) (by omega)
      have hk1 := ih (k + 1) (by omega) (by omega)
      omega

private theorem unique_1d_of_u (m : ℕ) (g₁ g₂ : ℕ → ℤ)
    (h0 : g₁ 0 = g₂ 0) (hm : g₁ (m + 1) = g₂ (m + 1))
    (hu : ∀ k < m, 2 * g₁ (k + 1) - g₁ k - g₁ (k + 2) = 2 * g₂ (k + 1) - g₂ k - g₂ (k + 2)) :
    ∀ j ≤ m + 1, g₁ j = g₂ j := by
  let d := fun x => g₁ x - g₂ x
  have hd0 : d 0 = 0 := sub_eq_zero.mpr h0
  have hdm : d (m + 1) = 0 := sub_eq_zero.mpr hm
  have hdu : ∀ k < m, 2 * d (k + 1) - d k - d (k + 2) = 0 := by
    intro k hk; dsimp [d]; linarith [hu k hk]
  have hd1 : d 1 = 0 := by
    have h := sum_moment_1d m d hd0
    have hsum : (∑ k ∈ Finset.range m, ((m - k : ℕ) : ℤ) * (2 * d (k + 1) - d k - d (k + 2))) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk; rw [hdu k (Finset.mem_range.mp hk), mul_zero]
    rw [hsum, hdm] at h
    have hm1 : ((m + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    rcases mul_eq_zero.mp (by linarith : ((m + 1 : ℕ) : ℤ) * d 1 = 0) with h1 | h2
    · exact absurd h1 hm1
    · exact h2
  intro j hj
  exact sub_eq_zero.mp (zero_1d_of_nonneg m d hd0 hdm (fun k hk => le_of_eq (hdu k hk).symm) hd1 j hj)

private theorem all_zero_of_row1_zero {n : ℕ} {f : ℕ × ℕ → ℤ} (hf : Valid n f)
    (hr : ∀ x, 1 ≤ x → x ≤ n → f (x, 1) = 0) : f = 0 := by
  funext ⟨x, y⟩
  by_cases ins : 1 ≤ x ∧ x ≤ n ∧ 1 ≤ y ∧ y ≤ n
  · have hV := (axial_structure hf).2.1
    have h := zero_1d_of_nonneg n (fun j => f (x, j))
      (hf.1 x 0 (by omega)) (hf.1 x (n + 1) (by omega))
      (fun k hk => by
        have hv := (hV x (k + 1)).1
        rw [axV_eq_raw hf (by omega) (by omega) (by omega)] at hv
        simpa only [Nat.add_sub_cancel] using hv)
      (hr x ins.1 ins.2.1) y (by omega)
    exact h
  · exact hf.1 x y ins

/-- Explicit 1D roof profile `min(x, a, n + 1 - x)`. -/
private def roof1d (n a x : ℕ) : ℤ :=
  (min x (min a (n + 1 - x)) : ℕ)

private theorem roof1d_curv {n a x : ℕ} (ha1 : 1 ≤ a) (ha2 : 2 * a ≤ n)
    (hx1 : 1 ≤ x) (hxn : x ≤ n) :
    2 * roof1d n a x - roof1d n a (x - 1) - roof1d n a (x + 1) =
    if x = a ∨ x = n + 1 - a then 1 else 0 := by
  dsimp only [roof1d]
  split_ifs with h
  · rcases h with rfl | rfl <;> omega
  · omega

/-- Every valid function on `[1, n]^2` either vanishes identically or has Row 1 equal to
`min(x, a, n + 1 - x)` for a unique `1 ≤ a ≤ n / 2` with `axU(x, 1) = 1` iff `x ∈ {a, n+1-a}`. -/
private theorem row1_dichotomy {n : ℕ} (hn : 1 ≤ n) {f : ℕ × ℕ → ℤ} (hf : Valid n f) :
    f = 0 ∨ ∃ a : ℕ, 1 ≤ a ∧ 2 * a ≤ n ∧
      (∀ x, 1 ≤ x → x ≤ n → axU n f x 1 = if x = a ∨ x = n + 1 - a then 1 else 0) ∧
      (∀ x, x ≤ n + 1 → f (x, 1) = roof1d n a x) := by
  have hU := (axial_structure hf).1
  have hsum_le := row1_sum_le_two hn hf
  have hmom : (∑ k ∈ Finset.range n, ((n - k : ℕ) : ℤ) * axU n f (k + 1) 1) =
      ((n + 1 : ℕ) : ℤ) * f (1, 1) := by
    have h := sum_moment_1d n (fun x => f (x, 1)) (hf.1 0 1 (by omega))
    rw [hf.1 (n + 1) 1 (by omega), sub_zero] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    rw [axU_eq_raw hf (x := k + 1) (y := 1) (by omega) (by omega) (by omega)]
    simp only [Nat.add_sub_cancel]
  let S := (Finset.range n).filter (fun k => axU n f (k + 1) 1 = 1)
  have hsum_card : (∑ k ∈ Finset.range n, axU n f (k + 1) 1) = (S.card : ℤ) := by
    have h1 : (∑ k ∈ Finset.range n, axU n f (k + 1) 1) =
        ∑ k ∈ Finset.range n, (if axU n f (k + 1) 1 = 1 then (1 : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      have := hU (k + 1) 1
      split_ifs <;> omega
    rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_le : S.card ≤ 2 := by omega
  have hS_mom : (∑ k ∈ S, ((n - k : ℕ) : ℤ)) = ((n + 1 : ℕ) : ℤ) * f (1, 1) := by
    rw [← hmom]
    have h1 : (∑ k ∈ Finset.range n, ((n - k : ℕ) : ℤ) * axU n f (k + 1) 1) =
        ∑ k ∈ Finset.range n, (if axU n f (k + 1) 1 = 1 then ((n - k : ℕ) : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      rcases (by have := hU (k + 1) 1; omega : axU n f (k + 1) 1 = 0 ∨ axU n f (k + 1) 1 = 1) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [h1, ← Finset.sum_filter]
  interval_cases hc : S.card
  · -- S.card = 0 -> f = 0
    left
    have hEmpty := Finset.card_eq_zero.mp hc
    have hU0 : ∀ k < n, axU n f (k + 1) 1 = 0 := by
      intro k hk
      have hnot : k ∉ S := by rw [hEmpty]; simp
      have : axU n f (k + 1) 1 ≠ 1 := by
        intro h1; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, h1⟩)
      have := hU (k + 1) 1; omega
    have hf11 : f (1, 1) = 0 := by
      rw [hEmpty, Finset.sum_empty] at hS_mom
      have hn1 : ((n + 1 : ℕ) : ℤ) ≠ 0 := by positivity
      rcases mul_eq_zero.mp (by linarith : ((n + 1 : ℕ) : ℤ) * f (1, 1) = 0) with h1 | h2
      · exact absurd h1 hn1
      · exact h2
    have hr1 : ∀ x ≤ n + 1, f (x, 1) = 0 := zero_1d_of_nonneg n (fun x => f (x, 1))
      (hf.1 0 1 (by omega)) (hf.1 (n + 1) 1 (by omega))
      (fun k hk => by
        have hax : axU n f (k + 1) 1 = 2 * f (k + 1, 1) - f (k, 1) - f (k + 2, 1) := by
          rw [axU_eq_raw hf (by omega) (by omega) (by omega)]; simp
        rw [← hax]
        exact (hU (k + 1) 1).1)
      hf11
    exact all_zero_of_row1_zero hf (fun x _ hxn => hr1 x (by omega))
  · -- S.card = 1 -> impossible by divisibility
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
    have hk_mem : k ∈ S := by rw [hk]; simp
    have hkn : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
    rw [hk, Finset.sum_singleton] at hS_mom
    exfalso
    push_cast at hS_mom
    have : 1 ≤ ((n - k : ℕ) : ℤ) ∧ ((n - k : ℕ) : ℤ) ≤ n := by omega
    have : f (1, 1) ≤ 0 ∨ 1 ≤ f (1, 1) := by omega
    rcases this with hle | hge <;> nlinarith
  · -- S.card = 2 -> two symmetric positions a and n + 1 - a
    right
    obtain ⟨k₁, k₂, hne, hpair⟩ := Finset.card_eq_two.mp hc
    have hk1_mem : k₁ ∈ S := by rw [hpair]; simp
    have hk2_mem : k₂ ∈ S := by rw [hpair]; simp
    have hk1n : k₁ < n := Finset.mem_range.mp (Finset.mem_filter.mp hk1_mem).1
    have hk2n : k₂ < n := Finset.mem_range.mp (Finset.mem_filter.mp hk2_mem).1
    rw [hpair, Finset.sum_pair hne] at hS_mom
    have hf11 : f (1, 1) = 1 := by
      push_cast at hS_mom
      have hlo : 3 ≤ ((n - k₁ : ℕ) : ℤ) + ((n - k₂ : ℕ) : ℤ) := by omega
      have hhi : ((n - k₁ : ℕ) : ℤ) + ((n - k₂ : ℕ) : ℤ) ≤ 2 * n - 1 := by omega
      have : f (1, 1) ≤ 0 ∨ f (1, 1) = 1 ∨ 2 ≤ f (1, 1) := by omega
      rcases this with h0 | h1 | h2
      · nlinarith
      · exact h1
      · nlinarith
    have hsumk : k₁ + k₂ = n - 1 := by
      rw [hf11, mul_one] at hS_mom; omega
    let a := min k₁ k₂ + 1
    have ha1 : 1 ≤ a := by dsimp [a]; omega
    have ha2 : 2 * a ≤ n := by dsimp [a]; omega
    have hUchar : ∀ x, 1 ≤ x → x ≤ n → axU n f x 1 = if x = a ∨ x = n + 1 - a then 1 else 0 := by
      intro x hx1 hxn
      have hmem : x - 1 ∈ S ↔ x = a ∨ x = n + 1 - a := by
        rw [hpair, Finset.mem_insert, Finset.mem_singleton]
        dsimp [a]; omega
      split_ifs with h
      · simpa only [show x - 1 + 1 = x by omega] using (Finset.mem_filter.mp (hmem.mpr h)).2
      · have hnot : x - 1 ∉ S := fun hm => h (hmem.mp hm)
        have hne1 : axU n f x 1 ≠ 1 := by
          intro h1
          have : x - 1 ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by rw [show x - 1 + 1 = x by omega]; exact h1⟩
          exact hnot this
        have := hU x 1; omega
    have hrow : ∀ x ≤ n + 1, f (x, 1) = roof1d n a x := by
      apply unique_1d_of_u n (fun x => f (x, 1)) (roof1d n a)
      · rw [hf.1 0 1 (by omega)]; simp [roof1d]
      · rw [hf.1 (n + 1) 1 (by omega)]; simp [roof1d]
      · intro k hk
        have hax : axU n f (k + 1) 1 = 2 * f (k + 1, 1) - f (k, 1) - f (k + 2, 1) := by
          rw [axU_eq_raw hf (by omega) (by omega) (by omega)]; simp
        rw [← hax, hUchar (k + 1) (by omega) (by omega)]
        have hc' := roof1d_curv ha1 ha2 (x := k + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hc'
        exact hc'.symm
    exact ⟨a, ha1, ha2, hUchar, hrow⟩

/-- Top-left corner propagation: Row 1 parameter `a` equals Col 1 parameter `c`, and
`U = V = 0` on `x + y ≤ a`, `U = V = 1` on `x + y = a + 1`. -/
private theorem corner_tl {n a c : ℕ} {f : ℕ × ℕ → ℤ} (hf : Valid n f)
    (ha1 : 1 ≤ a) (ha2 : 2 * a ≤ n) (hc1 : 1 ≤ c) (hc2 : 2 * c ≤ n)
    (hRow : ∀ x, 1 ≤ x → x ≤ n → axU n f x 1 = if x = a ∨ x = n + 1 - a then 1 else 0)
    (hCol : ∀ y, 1 ≤ y → y ≤ n → axV n f 1 y = if y = c ∨ y = n + 1 - c then 1 else 0) :
    a = c ∧
    (∀ x y, 1 ≤ x → 1 ≤ y → x + y ≤ a → axU n f x y = 0 ∧ axV n f x y = 0) ∧
    (∀ x y, 1 ≤ x → 1 ≤ y → x + y = a + 1 → axU n f x y = 1 ∧ axV n f x y = 1) := by
  obtain ⟨hU, hV, _, _⟩ := axial_structure hf
  -- Row 1 cells for x < a are (0, 0), and (a, 1) is (1, 1)
  have hRow0 : ∀ x, 1 ≤ x → x < a → axU n f x 1 = 0 ∧ axV n f x 1 = 0 := by
    intro x hx1 hxa
    induction x with
    | zero => omega
    | succ x ih =>
      have hUx : axU n f (x + 1) 1 = 0 := by rw [hRow (x + 1) (by omega) (by omega)]; split_ifs <;> omega
      have hVp : axV n f x 1 = 0 := by
        by_cases hx0 : x = 0
        · subst hx0; exact axV_out (by omega)
        · exact (ih (by omega) (by omega)).2
      have hUp : axU n f x 1 = 0 := by
        by_cases hx0 : x = 0
        · subst hx0; exact axU_out (by omega)
        · exact (ih (by omega) (by omega)).1
      have hVx : axV n f (x + 1) 1 = 0 := by
        by_contra hne
        have hhr := horiz_rule hf (x := x) (by omega) le_rfl (by omega) (by omega)
        omega
      exact ⟨hUx, hVx⟩
  have hRowa : axU n f a 1 = 1 ∧ axV n f a 1 = 1 := by
    have hUa : axU n f a 1 = 1 := by rw [hRow a ha1 (by omega)]; simp
    have hU0 : axU n f a 0 = 0 := axU_out (by omega)
    have hV0 : axV n f a 0 = 0 := axV_out (by omega)
    have hvr := vert_rule hf ha1 (by omega) (y := 0) (by omega) (by rw [Nat.zero_add, hUa, hU0]; omega)
    rw [Nat.zero_add, hUa, hU0, hV0] at hvr
    exact ⟨hUa, by omega⟩
  -- Col 1 cells for y < c are (0, 0), and (1, c) is (1, 1)
  have hCol0 : ∀ y, 1 ≤ y → y < c → axU n f 1 y = 0 ∧ axV n f 1 y = 0 := by
    intro y hy1 hyc
    induction y with
    | zero => omega
    | succ y ih =>
      have hVy : axV n f 1 (y + 1) = 0 := by rw [hCol (y + 1) (by omega) (by omega)]; split_ifs <;> omega
      have hUp : axU n f 1 y = 0 := by
        by_cases hy0 : y = 0
        · subst hy0; exact axU_out (by omega)
        · exact (ih (by omega) (by omega)).1
      have hVp : axV n f 1 y = 0 := by
        by_cases hy0 : y = 0
        · subst hy0; exact axV_out (by omega)
        · exact (ih (by omega) (by omega)).2
      have hUy : axU n f 1 (y + 1) = 0 := by
        by_contra hne
        have hvr := vert_rule hf le_rfl (by omega) (y := y) (by omega) (by omega)
        omega
      exact ⟨hUy, hVy⟩
  have hColc : axU n f 1 c = 1 ∧ axV n f 1 c = 1 := by
    have hVc : axV n f 1 c = 1 := by rw [hCol c hc1 (by omega)]; simp
    have hU0 : axU n f 0 c = 0 := axU_out (by omega)
    have hV0 : axV n f 0 c = 0 := axV_out (by omega)
    have hhr := horiz_rule hf (x := 0) (by omega) hc1 (by omega) (by rw [Nat.zero_add, hVc, hV0]; omega)
    rw [Nat.zero_add, hVc, hU0, hV0] at hhr
    exact ⟨by omega, hVc⟩
  let k := min a c
  -- Helper: if all cells with x + y < s are (0, 0), then all cells on x + y = s have U = V and are equal
  have layer_const : ∀ s, 2 ≤ s → s ≤ n + 1 →
      (∀ x y, 1 ≤ x → 1 ≤ y → x + y < s → axU n f x y = 0 ∧ axV n f x y = 0) →
      (∀ x y, 1 ≤ x → 1 ≤ y → x + y = s → axU n f x y = axV n f x y) ∧
      (∀ x y, 1 ≤ x → 1 ≤ y → x + y = s → axU n f x y = axU n f (s - 1) 1) := by
    intro s hs2 hsn hbelow
    have hUV : ∀ x y, 1 ≤ x → 1 ≤ y → x + y = s → axU n f x y = axV n f x y := by
      intro x y hx1 hy1 hxy
      have htop : axU n f x (y - 1) = 0 ∧ axV n f x (y - 1) = 0 := by
        by_cases hy : y = 1
        · subst hy; exact ⟨axU_out (by omega), axV_out (by omega)⟩
        · exact hbelow x (y - 1) hx1 (by omega) (by omega)
      have hlt : axU n f (x - 1) y = 0 ∧ axV n f (x - 1) y = 0 := by
        by_cases hx : x = 1
        · subst hx; exact ⟨axU_out (by omega), axV_out (by omega)⟩
        · exact hbelow (x - 1) y (by omega) hy1 (by omega)
      by_cases hUx : axU n f x y = 0
      · by_contra hne
        have hhr := horiz_rule hf (x := x - 1) (by omega) hy1 (by omega)
          (by rw [show x - 1 + 1 = x by omega]; omega)
        rw [show x - 1 + 1 = x by omega] at hhr; omega
      · have hvr := vert_rule hf hx1 (by omega) (y := y - 1) (by omega)
          (by rw [show y - 1 + 1 = y by omega]; omega)
        rw [show y - 1 + 1 = y by omega] at hvr; omega
    refine ⟨hUV, ?_⟩
    intro x y hx1 hy1 hxy
    induction y generalizing x with
    | zero => omega
    | succ y ih =>
      by_cases hy0 : y = 0
      · subst hy0; congr 1; omega
      · have hbal := balance hf hx1 (by omega) (y := y) (by omega) (by omega)
        have hcur := hbelow x y hx1 (by omega) (by omega)
        have hup : axU n f x (y - 1) = 0 := by
          by_cases h1 : y = 1
          · subst h1; exact axU_out (by omega)
          · exact (hbelow x (y - 1) hx1 (by omega) (by omega)).1
        have hlt : axV n f (x - 1) y = 0 := by
          by_cases h1 : x = 1
          · subst h1; exact axV_out (by omega)
          · exact (hbelow (x - 1) y (by omega) (by omega) (by omega)).2
        have hstep : axU n f x (y + 1) = axV n f (x + 1) y := by omega
        rw [hstep, ← hUV (x + 1) y (by omega) (by omega) (by omega)]
        exact ih (x + 1) (by omega) (by omega) (by omega)
  -- Strong induction on s <= k: all cells on x + y <= k are (0, 0)
  have hzero_k : ∀ s, s ≤ k →
      ∀ x y, 1 ≤ x → 1 ≤ y → x + y = s → axU n f x y = 0 ∧ axV n f x y = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro hsk x y hx1 hy1 hxy
      obtain ⟨hUV, hconst⟩ := layer_const s (by omega) (by dsimp [k] at hsk; omega)
        (fun x' y' h1 h2 hlt => ih (x' + y') hlt (by omega) x' y' h1 h2 rfl)
      have hUeq := hconst x y hx1 hy1 hxy
      have hR := (hRow0 (s - 1) (by omega) (by dsimp [k] at hsk; omega)).1
      have hUVeq := hUV x y hx1 hy1 hxy
      exact ⟨by omega, by omega⟩
  -- Layer k + 1 is constant, so (k, 1) = (1, k)
  obtain ⟨hUVk, hconstk⟩ := layer_const (k + 1) (by dsimp [k]; omega) (by dsimp [k]; omega)
    (fun x y h1 h2 hlt => hzero_k (x + y) (by omega) x y h1 h2 rfl)
  have hka_eq_kc : axU n f 1 k = axU n f k 1 := by
    simpa [Nat.add_sub_cancel] using hconstk 1 k le_rfl (by dsimp [k]; omega) (by omega)
  have hac : a = c := by
    rcases le_total a c with hle | hle
    · have hka : k = a := min_eq_left hle
      rw [hka] at hka_eq_kc
      have hU1a : axU n f 1 a = 1 := by rw [hka_eq_kc]; exact hRowa.1
      have hV1a : axV n f 1 a = 1 := by
        rw [← hUVk 1 a le_rfl ha1 (by omega)]; exact hU1a
      rw [hCol a ha1 (by omega)] at hV1a
      split_ifs at hV1a with h
      · omega
      · omega
    · have hkc : k = c := min_eq_right hle
      have hV1c : axV n f 1 k = 1 := by rw [hkc]; exact hColc.2
      have hU1c : axU n f 1 k = 1 := by rw [hUVk 1 k le_rfl (by omega) (by omega)]; exact hV1c
      have hUc1 : axU n f c 1 = 1 := by rw [← hkc, ← hka_eq_kc]; exact hU1c
      rw [hRow c hc1 (by omega)] at hUc1
      split_ifs at hUc1 with h
      · omega
      · omega
  have hka : k = a := by dsimp [k]; omega
  refine ⟨hac, fun x y hx1 hy1 hxy => hzero_k (x + y) (by omega) x y hx1 hy1 rfl, ?_⟩
  intro x y hx1 hy1 hxy
  have h1 := hconstk x y hx1 hy1 (by omega)
  rw [Nat.add_sub_cancel, hka] at h1
  have hU1 : axU n f x y = 1 := by rw [h1]; exact hRowa.1
  have hV1 : axV n f x y = 1 := by rw [← hUVk x y hx1 hy1 (by omega)]; exact hU1
  exact ⟨hU1, hV1⟩

/-- Full four-side boundary classification for any nonzero valid solution on `[1, n]^2`. -/
private theorem full_boundary {n : ℕ} (hn : 1 ≤ n) {f : ℕ × ℕ → ℤ} (hf : Valid n f) (hnz : f ≠ 0) :
    ∃ a : ℕ, 1 ≤ a ∧ 2 * a ≤ n ∧
      (∀ x, x ≤ n + 1 → f (x, 1) = roof1d n a x) ∧
      (∀ x, x ≤ n + 1 → f (x, n) = roof1d n a x) ∧
      (∀ y, y ≤ n + 1 → f (1, y) = roof1d n a y) ∧
      (∀ y, y ≤ n + 1 → f (n, y) = roof1d n a y) ∧
      (∀ x y, 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n →
        (x + y = a + 1 ∨ (n + 1 - x) + y = a + 1 ∨
         x + (n + 1 - y) = a + 1 ∨ (n + 1 - x) + (n + 1 - y) = a + 1) →
        axU n f x y = 1 ∧ axV n f x y = 1) := by
  -- Extract parameters for all four sides by applying row1_dichotomy to symmetries of f
  have htr : Valid n (fun p => f (p.2, p.1)) := valid_transpose hf
  have hfy : Valid n (flipY n f) := valid_flipY hf
  have hfx : Valid n (flipX n f) := valid_flipX hf
  have hfx_tr : Valid n (fun p => flipX n f (p.2, p.1)) := valid_transpose hfx
  have hnz_tr : (fun p : ℕ × ℕ => f (p.2, p.1)) ≠ 0 := by
    intro h0; apply hnz; funext ⟨x, y⟩; exact congrFun h0 (y, x)
  have hnz_fy : flipY n f ≠ 0 := by
    intro h0; apply hnz; funext ⟨x, y⟩
    by_cases hy : 1 ≤ y ∧ y ≤ n
    · have := congrFun h0 (x, n + 1 - y)
      dsimp [flipY] at this
      rw [if_pos (by omega), show n + 1 - (n + 1 - y) = y by omega] at this
      exact this
    · exact hf.1 x y (by omega)
  have hnz_fx : flipX n f ≠ 0 := by
    intro h0; apply hnz; funext ⟨x, y⟩
    by_cases hx : 1 ≤ x ∧ x ≤ n
    · have := congrFun h0 (n + 1 - x, y)
      dsimp [flipX] at this
      rw [if_pos (by omega), show n + 1 - (n + 1 - x) = x by omega] at this
      exact this
    · exact hf.1 x y (by omega)
  have hnz_fx_tr : (fun p : ℕ × ℕ => flipX n f (p.2, p.1)) ≠ 0 := by
    intro h0; apply hnz_fx; funext ⟨x, y⟩; exact congrFun h0 (y, x)
  obtain ⟨a, ha1, ha2, hUa, hfa⟩ := (row1_dichotomy hn hf).resolve_left hnz
  obtain ⟨c, hc1, hc2, hVc_tr, hfc_tr⟩ := (row1_dichotomy hn htr).resolve_left hnz_tr
  obtain ⟨a', ha'1, ha'2, hUa'_fy, hfa'_fy⟩ := (row1_dichotomy hn hfy).resolve_left hnz_fy
  obtain ⟨c', hc'1, hc'2, hVc'_tr, hfc'_tr⟩ := (row1_dichotomy hn hfx_tr).resolve_left hnz_fx_tr
  -- Translate axU of transposed/flipped functions back to axU, axV of f
  have haxU_tr (g : ℕ × ℕ → ℤ) (x y : ℕ) :
      axU n (fun p => g (p.2, p.1)) x y = axV n g y x := by
    dsimp [axU, axV]; split_ifs with h1 h2
    · rfl
    · omega
    · omega
    · rfl
  have haxU_fx (g : ℕ × ℕ → ℤ) (hg : Valid n g) (x y : ℕ) (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n) :
      axU n (flipX n g) x y = axU n g (n + 1 - x) y := by
    rw [axU_eq_raw (valid_flipX hg) hx1 hxn (by omega), axU_eq_raw hg (by omega) (by omega) (by omega)]
    have h0 : flipX n g (x, y) = g (n + 1 - x, y) := by dsimp [flipX]; exact if_pos ⟨hx1, hxn⟩
    have hl : flipX n g (x - 1, y) = g (n + 1 - x + 1, y) := by
      dsimp [flipX]; split_ifs with h
      · exact congrArg g (Prod.ext (by omega) rfl)
      · rw [hg.1 (n + 1 - x + 1) y (by omega)]
    have hr : flipX n g (x + 1, y) = g (n + 1 - x - 1, y) := by
      dsimp [flipX]; split_ifs with h
      · exact congrArg g (Prod.ext (by omega) rfl)
      · rw [hg.1 (n + 1 - x - 1) y (by omega)]
    rw [h0, hl, hr]; ring
  have haxV_fx (g : ℕ × ℕ → ℤ) (hg : Valid n g) (x y : ℕ) (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n) :
      axV n (flipX n g) x y = axV n g (n + 1 - x) y := by
    rw [axV_eq_raw (valid_flipX hg) (by omega) hy1 hyn, axV_eq_raw hg (by omega) hy1 hyn]
    have h0 : flipX n g (x, y) = g (n + 1 - x, y) := by dsimp [flipX]; exact if_pos ⟨hx1, hxn⟩
    have hu : flipX n g (x, y - 1) = g (n + 1 - x, y - 1) := by dsimp [flipX]; exact if_pos ⟨hx1, hxn⟩
    have hd : flipX n g (x, y + 1) = g (n + 1 - x, y + 1) := by dsimp [flipX]; exact if_pos ⟨hx1, hxn⟩
    rw [h0, hu, hd]
  have haxU_fy (g : ℕ × ℕ → ℤ) (hg : Valid n g) (x y : ℕ) (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n) :
      axU n (flipY n g) x y = axU n g x (n + 1 - y) := by
    rw [axU_eq_raw (valid_flipY hg) hx1 hxn (by omega), axU_eq_raw hg hx1 hxn (by omega)]
    have h0 : flipY n g (x, y) = g (x, n + 1 - y) := by dsimp [flipY]; exact if_pos ⟨hy1, hyn⟩
    have hl : flipY n g (x - 1, y) = g (x - 1, n + 1 - y) := by dsimp [flipY]; exact if_pos ⟨hy1, hyn⟩
    have hr : flipY n g (x + 1, y) = g (x + 1, n + 1 - y) := by dsimp [flipY]; exact if_pos ⟨hy1, hyn⟩
    rw [h0, hl, hr]
  have haxV_fy (g : ℕ × ℕ → ℤ) (hg : Valid n g) (x y : ℕ) (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n) :
      axV n (flipY n g) x y = axV n g x (n + 1 - y) := by
    rw [axV_eq_raw (valid_flipY hg) (by omega) hy1 hyn, axV_eq_raw hg (by omega) (by omega) (by omega)]
    have h0 : flipY n g (x, y) = g (x, n + 1 - y) := by dsimp [flipY]; exact if_pos ⟨hy1, hyn⟩
    have hu : flipY n g (x, y - 1) = g (x, n + 1 - y + 1) := by
      dsimp [flipY]; split_ifs with h
      · exact congrArg g (Prod.ext rfl (by omega))
      · rw [hg.1 x (n + 1 - y + 1) (by omega)]
    have hd : flipY n g (x, y + 1) = g (x, n + 1 - y - 1) := by
      dsimp [flipY]; split_ifs with h
      · exact congrArg g (Prod.ext rfl (by omega))
      · rw [hg.1 x (n + 1 - y - 1) (by omega)]
    rw [h0, hu, hd]; ring
  have hCol1 : ∀ y, 1 ≤ y → y ≤ n → axV n f 1 y = if y = c ∨ y = n + 1 - c then 1 else 0 := by
    intro y hy1 hyn
    rw [← haxU_tr f y 1]; exact hVc_tr y hy1 hyn
  have hColn : ∀ y, 1 ≤ y → y ≤ n → axV n f n y = if y = c' ∨ y = n + 1 - c' then 1 else 0 := by
    intro y hy1 hyn
    have h1 := hVc'_tr y hy1 hyn
    rw [haxU_tr (flipX n f) y 1, haxV_fx f hf 1 y le_rfl hn hy1 hyn,
        show n + 1 - 1 = n by omega] at h1
    exact h1
  have hRown : ∀ x, 1 ≤ x → x ≤ n → axU n f x n = if x = a' ∨ x = n + 1 - a' then 1 else 0 := by
    intro x hx1 hxn
    have h1 := hUa'_fy x hx1 hxn
    rw [haxU_fy f hf x 1 hx1 hxn le_rfl hn, show n + 1 - 1 = n by omega] at h1
    exact h1
  -- Corner TL on f: a = c
  obtain ⟨hac, _, hTL⟩ := corner_tl hf ha1 ha2 hc1 hc2 hUa hCol1
  subst c
  -- Corner TR on flipX f: a = c'
  have hRow1_fx : ∀ x, 1 ≤ x → x ≤ n → axU n (flipX n f) x 1 = if x = a ∨ x = n + 1 - a then 1 else 0 := by
    intro x hx1 hxn
    rw [haxU_fx f hf x 1 hx1 hxn le_rfl hn, hUa (n + 1 - x) (by omega) (by omega)]
    split_ifs <;> omega
  have hCol1_fx : ∀ y, 1 ≤ y → y ≤ n → axV n (flipX n f) 1 y = if y = c' ∨ y = n + 1 - c' then 1 else 0 := by
    intro y hy1 hyn
    rw [haxV_fx f hf 1 y le_rfl hn hy1 hyn, show n + 1 - 1 = n by omega]
    exact hColn y hy1 hyn
  obtain ⟨hac', _, hTR⟩ := corner_tl hfx ha1 ha2 hc'1 hc'2 hRow1_fx hCol1_fx
  subst c'
  -- Corner BL on flipY f: a' = a
  have hCol1_fy : ∀ y, 1 ≤ y → y ≤ n → axV n (flipY n f) 1 y = if y = a ∨ y = n + 1 - a then 1 else 0 := by
    intro y hy1 hyn
    rw [haxV_fy f hf 1 y le_rfl hn hy1 hyn, hCol1 (n + 1 - y) (by omega) (by omega)]
    split_ifs <;> omega
  obtain ⟨ha'a, _, hBL⟩ := corner_tl hfy ha'1 ha'2 ha1 ha2 hUa'_fy hCol1_fy
  subst a'
  -- Corner BR on flipX (flipY f)
  have hfxy : Valid n (flipX n (flipY n f)) := valid_flipX hfy
  have hRow1_fxy : ∀ x, 1 ≤ x → x ≤ n →
      axU n (flipX n (flipY n f)) x 1 = if x = a ∨ x = n + 1 - a then 1 else 0 := by
    intro x hx1 hxn
    rw [haxU_fx (flipY n f) hfy x 1 hx1 hxn le_rfl hn, hUa'_fy (n + 1 - x) (by omega) (by omega)]
    split_ifs <;> omega
  have hCol1_fxy : ∀ y, 1 ≤ y → y ≤ n →
      axV n (flipX n (flipY n f)) 1 y = if y = a ∨ y = n + 1 - a then 1 else 0 := by
    intro y hy1 hyn
    rw [haxV_fx (flipY n f) hfy 1 y le_rfl hn hy1 hyn, show n + 1 - 1 = n by omega,
        haxV_fy f hf n y hn le_rfl hy1 hyn, hColn (n + 1 - y) (by omega) (by omega)]
    split_ifs <;> omega
  obtain ⟨_, _, hBR⟩ := corner_tl hfxy ha1 ha2 ha1 ha2 hRow1_fxy hCol1_fxy
  refine ⟨a, ha1, ha2, hfa, ?_, ?_, ?_, ?_⟩
  · intro x hxn
    have h := hfa'_fy x hxn
    dsimp [flipY] at h
    rw [if_pos ⟨le_rfl, hn⟩] at h
    exact h
  · intro y hyn
    exact hfc_tr y hyn
  · intro y hyn
    have h := hfc'_tr y hyn
    dsimp [flipX] at h
    rw [if_pos ⟨le_rfl, hn⟩] at h
    exact h
  · intro x y hx1 hxn hy1 hyn hdiag
    rcases hdiag with hd | hd | hd | hd
    · exact hTL x y hx1 hy1 hd
    · have h := hTR (n + 1 - x) y (by omega) hy1 hd
      rw [haxU_fx f hf (n + 1 - x) y (by omega) (by omega) hy1 hyn,
          haxV_fx f hf (n + 1 - x) y (by omega) (by omega) hy1 hyn,
          show n + 1 - (n + 1 - x) = x by omega] at h
      exact h
    · have h := hBL x (n + 1 - y) hx1 (by omega) hd
      rw [haxU_fy f hf x (n + 1 - y) hx1 hxn (by omega) (by omega),
          haxV_fy f hf x (n + 1 - y) hx1 hxn (by omega) (by omega),
          show n + 1 - (n + 1 - y) = y by omega] at h
      exact h
    · have h := hBR (n + 1 - x) (n + 1 - y) (by omega) (by omega) hd
      rw [haxU_fx (flipY n f) hfy (n + 1 - x) (n + 1 - y) (by omega) (by omega) (by omega) (by omega),
          haxV_fx (flipY n f) hfy (n + 1 - x) (n + 1 - y) (by omega) (by omega) (by omega) (by omega),
          show n + 1 - (n + 1 - x) = x by omega,
          haxU_fy f hf x (n + 1 - y) hx1 hxn (by omega) (by omega),
          haxV_fy f hf x (n + 1 - y) hx1 hxn (by omega) (by omega),
          show n + 1 - (n + 1 - y) = y by omega] at h
      exact h

/-! ### Part 4: Octagon peeling (`f - octH n a` reduces `[1, n]^2` to `[1, n - 2]^2`) -/

/-- The `a`-layer octagon shell `H_a(x, y)` on `[1, n]^2`. -/
def octH (n a x y : ℕ) : ℤ :=
  if 1 ≤ x ∧ x ≤ n ∧ 1 ≤ y ∧ y ≤ n then
    (min a (min (x + y - 1) (min (n - x + y) (min (x + n - y) (2 * n + 1 - x - y)))) : ℕ)
  else 0

private theorem min5_eq_a {a b c d e : ℕ} (hb : a ≤ b) (hc : a ≤ c) (hd : a ≤ d) (he : a ≤ e) :
    min a (min b (min c (min d e))) = a :=
  min_eq_left (le_min hb (le_min hc (le_min hd he)))

private theorem min5_eq_1 {a b c d e : ℕ} (hc : a ≤ c) (hd : a ≤ d) (he : a ≤ e) :
    min a (min b (min c (min d e))) = min a b :=
  (min_assoc a b _).symm.trans (min_eq_left ((min_le_left a b).trans (le_min hc (le_min hd he))))

private theorem min5_eq_2 {a b c d e : ℕ} (hb : a ≤ b) (hd : a ≤ d) (he : a ≤ e) :
    min a (min b (min c (min d e))) = min a c := by
  rw [min_left_comm b c]
  exact min5_eq_1 hb hd he

private theorem min5_eq_3 {a b c d e : ℕ} (hb : a ≤ b) (hc : a ≤ c) (he : a ≤ e) :
    min a (min b (min c (min d e))) = min a d := by
  rw [min_left_comm c d, min_left_comm b d]
  exact min5_eq_1 hb hc he

private theorem min5_eq_4 {a b c d e : ℕ} (hb : a ≤ b) (hc : a ≤ c) (hd : a ≤ d) :
    min a (min b (min c (min d e))) = min a e := by
  rw [min_comm d e, min_left_comm c e, min_left_comm b e]
  exact min5_eq_1 hb hc hd

private theorem octH_symX (n a x y : ℕ) (hx1 : 1 ≤ x) (hxn : x ≤ n) :
    octH n a (n + 1 - x) y = octH n a x y := by
  dsimp only [octH]
  split_ifs with h1 h2
  · congr 1
    rw [show n + 1 - x + y - 1 = n - x + y by omega,
        show n - (n + 1 - x) + y = x + y - 1 by omega,
        show n + 1 - x + n - y = 2 * n + 1 - x - y by omega,
        show 2 * n + 1 - (n + 1 - x) - y = x + n - y by omega]
    rw [min_comm (2 * n + 1 - x - y) (x + n - y), min_left_comm (n - x + y) (x + y - 1)]
  · omega
  · omega
  · rfl

private theorem octH_row1 {n a x : ℕ} (hn : 1 ≤ n) (hx : x ≤ n + 1) :
    octH n a x 1 = roof1d n a x := by
  dsimp only [octH, roof1d]
  split_ifs with h
  · congr 1
    have h1 : x + 1 - 1 = x := by omega
    have h2 : n - x + 1 = n + 1 - x := by omega
    have h3 : min x (n + 1 - x) ≤ x + n - 1 := by omega
    have h4 : min x (n + 1 - x) ≤ 2 * n + 1 - x - 1 := by omega
    rw [h1, h2]
    have hle : min x (n + 1 - x) ≤ min (x + n - 1) (2 * n + 1 - x - 1) := le_min h3 h4
    rw [← min_assoc x (n + 1 - x), min_eq_left hle, min_left_comm a x]
  · have : x = 0 ∨ x = n + 1 := by omega
    rcases this with rfl | rfl <;> simp

private theorem octH_symY (n a x y : ℕ) (hy1 : 1 ≤ y) (hyn : y ≤ n) :
    octH n a x (n + 1 - y) = octH n a x y := by
  dsimp only [octH]
  split_ifs with h1 h2
  · congr 1
    rw [show x + (n + 1 - y) - 1 = x + n - y by omega,
        show n - x + (n + 1 - y) = 2 * n + 1 - x - y by omega,
        show x + n - (n + 1 - y) = x + y - 1 by omega,
        show 2 * n + 1 - x - (n + 1 - y) = n - x + y by omega]
    rw [min_comm (x + n - y), min_comm (2 * n + 1 - x - y)]
    simp only [min_comm, min_left_comm, min_assoc]
  · omega
  · omega
  · rfl

private theorem octH_rown {n a x : ℕ} (hn : 1 ≤ n) (hx : x ≤ n + 1) :
    octH n a x n = roof1d n a x := by
  have h := octH_symY n a x 1 le_rfl hn
  rw [show n + 1 - 1 = n by omega] at h
  rw [h]
  exact octH_row1 hn hx

private theorem octH_col1 {n a y : ℕ} (hn : 1 ≤ n) (hy : y ≤ n + 1) :
    octH n a 1 y = roof1d n a y := by
  dsimp only [octH, roof1d]
  split_ifs with h
  · congr 1
    have h1 : 1 + y - 1 = y := by omega
    have h2 : 1 + n - y = n + 1 - y := by omega
    have h3 : min y (n + 1 - y) ≤ n - 1 + y := by omega
    have h4 : min y (n + 1 - y) ≤ 2 * n + 1 - 1 - y := by omega
    rw [h1, h2]
    have hle : min y (n + 1 - y) ≤ min (n - 1 + y) (2 * n + 1 - 1 - y) := le_min h3 h4
    rw [min_left_comm (n - 1 + y) (n + 1 - y), ← min_assoc y (n + 1 - y),
        min_eq_left hle, min_left_comm a y]
  · have : y = 0 ∨ y = n + 1 := by omega
    rcases this with rfl | rfl <;> simp

private theorem octH_coln {n a y : ℕ} (hn : 1 ≤ n) (hy : y ≤ n + 1) :
    octH n a n y = roof1d n a y := by
  dsimp only [octH, roof1d]
  split_ifs with h
  · congr 1
    have h1 : n - n + y = y := by omega
    have h2 : 2 * n + 1 - n - y = n + 1 - y := by omega
    have h3 : min y (n + 1 - y) ≤ n + y - 1 := by omega
    have h4 : min y (n + 1 - y) ≤ n + n - y := by omega
    rw [h1, h2]
    have hle : min y (n + 1 - y) ≤ min (n + y - 1) (n + n - y) := le_min h3 h4
    rw [min_comm (n + n - y) (n + 1 - y), ← min_assoc y (n + 1 - y),
        min_left_comm (n + y - 1) (min y (n + 1 - y)), min_eq_left hle, min_left_comm a y]
  · have : y = 0 ∨ y = n + 1 := by omega
    rcases this with rfl | rfl <;> simp

private theorem min_ramp_curv (a s : ℕ) (hs : 1 ≤ s) :
    2 * ((min a s : ℕ) : ℤ) - ((min a (s - 1) : ℕ) : ℤ) - ((min a (s + 1) : ℕ) : ℤ) =
    if s = a then 1 else 0 := by
  split_ifs <;> omega

/-- Axial curvatures of `octH n a` at interior points `(x, y) ∈ [2, n - 1]^2`. -/
private theorem octH_curv {n a x y : ℕ} (hn : 3 ≤ n) (ha1 : 1 ≤ a) (ha2 : 2 * a ≤ n)
    (hx2 : 2 ≤ x) (hxn : x ≤ n - 1) (hy2 : 2 ≤ y) (hyn : y ≤ n - 1) :
    (2 * octH n a x y - octH n a (x - 1) y - octH n a (x + 1) y =
      if x + y = a + 1 ∨ (n + 1 - x) + y = a + 1 ∨
         x + (n + 1 - y) = a + 1 ∨ (n + 1 - x) + (n + 1 - y) = a + 1 then 1 else 0) ∧
    (2 * octH n a x y - octH n a x (y - 1) - octH n a x (y + 1) =
      if x + y = a + 1 ∨ (n + 1 - x) + y = a + 1 ∨
         x + (n + 1 - y) = a + 1 ∨ (n + 1 - x) + (n + 1 - y) = a + 1 then 1 else 0) := by
  have eval (u v : ℕ) (hu1 : 1 ≤ u) (hun : u ≤ n) (hv1 : 1 ≤ v) (hvn : v ≤ n) :
      octH n a u v =
      (min a (min (u + v - 1) (min (n - u + v) (min (u + n - v) (2 * n + 1 - u - v)))) : ℕ) := by
    simp [octH, hu1, hun, hv1, hvn]
  by_cases h1 : x + y ≤ a + 1
  · have eq_tl (u v : ℕ) (hu1 : 1 ≤ u) (hun : u ≤ n) (hv1 : 1 ≤ v) (hvn : v ≤ n)
        (huv : u + v ≤ a + 2) : octH n a u v = (min a (u + v - 1) : ℕ) := by
      rw [eval u v hu1 hun hv1 hvn, min5_eq_1 (by omega) (by omega) (by omega)]
    rw [eq_tl x y (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_tl (x - 1) y (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_tl (x + 1) y (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_tl x (y - 1) (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_tl x (y + 1) (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hiff : (x + y = a + 1 ∨ (n + 1 - x) + y = a + 1 ∨
        x + (n + 1 - y) = a + 1 ∨ (n + 1 - x) + (n + 1 - y) = a + 1) ↔ (x + y - 1 = a) := by omega
    rw [show x - 1 + y - 1 = x + y - 1 - 1 by omega,
        show x + 1 + y - 1 = x + y - 1 + 1 by omega,
        show x + (y - 1) - 1 = x + y - 1 - 1 by omega,
        show x + (y + 1) - 1 = x + y - 1 + 1 by omega]
    have hr := min_ramp_curv a (x + y - 1) (by omega)
    constructor <;> (rw [hr]; simp [hiff])
  by_cases h2 : (n + 1 - x) + y ≤ a + 1
  · have eq_tr (u v : ℕ) (hu1 : 1 ≤ u) (hun : u ≤ n) (hv1 : 1 ≤ v) (hvn : v ≤ n)
        (huv : (n + 1 - u) + v ≤ a + 2) : octH n a u v = (min a (n - u + v) : ℕ) := by
      rw [eval u v hu1 hun hv1 hvn, min5_eq_2 (by omega) (by omega) (by omega)]
    rw [eq_tr x y (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_tr (x - 1) y (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_tr (x + 1) y (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_tr x (y - 1) (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_tr x (y + 1) (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hiff : (x + y = a + 1 ∨ (n + 1 - x) + y = a + 1 ∨
        x + (n + 1 - y) = a + 1 ∨ (n + 1 - x) + (n + 1 - y) = a + 1) ↔ (n - x + y = a) := by omega
    rw [show n - (x - 1) + y = n - x + y + 1 by omega,
        show n - (x + 1) + y = n - x + y - 1 by omega,
        show n - x + (y - 1) = n - x + y - 1 by omega,
        show n - x + (y + 1) = n - x + y + 1 by omega]
    have hr := min_ramp_curv a (n - x + y) (by omega)
    constructor
    · have hsw : 2 * ((min a (n - x + y) : ℕ) : ℤ) - ((min a (n - x + y + 1) : ℕ) : ℤ) -
          ((min a (n - x + y - 1) : ℕ) : ℤ) =
          2 * ((min a (n - x + y) : ℕ) : ℤ) - ((min a (n - x + y - 1) : ℕ) : ℤ) -
          ((min a (n - x + y + 1) : ℕ) : ℤ) := by ring
      rw [hsw, hr]; simp [hiff]
    · rw [hr]; simp [hiff]
  by_cases h3 : x + (n + 1 - y) ≤ a + 1
  · have eq_bl (u v : ℕ) (hu1 : 1 ≤ u) (hun : u ≤ n) (hv1 : 1 ≤ v) (hvn : v ≤ n)
        (huv : u + (n + 1 - v) ≤ a + 2) : octH n a u v = (min a (u + n - v) : ℕ) := by
      rw [eval u v hu1 hun hv1 hvn, min5_eq_3 (by omega) (by omega) (by omega)]
    rw [eq_bl x y (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_bl (x - 1) y (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_bl (x + 1) y (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_bl x (y - 1) (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_bl x (y + 1) (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hiff : (x + y = a + 1 ∨ (n + 1 - x) + y = a + 1 ∨
        x + (n + 1 - y) = a + 1 ∨ (n + 1 - x) + (n + 1 - y) = a + 1) ↔ (x + n - y = a) := by omega
    rw [show x - 1 + n - y = x + n - y - 1 by omega,
        show x + 1 + n - y = x + n - y + 1 by omega,
        show x + n - (y - 1) = x + n - y + 1 by omega,
        show x + n - (y + 1) = x + n - y - 1 by omega]
    have hr := min_ramp_curv a (x + n - y) (by omega)
    constructor
    · rw [hr]; simp [hiff]
    · have hsw : 2 * ((min a (x + n - y) : ℕ) : ℤ) - ((min a (x + n - y + 1) : ℕ) : ℤ) -
          ((min a (x + n - y - 1) : ℕ) : ℤ) =
          2 * ((min a (x + n - y) : ℕ) : ℤ) - ((min a (x + n - y - 1) : ℕ) : ℤ) -
          ((min a (x + n - y + 1) : ℕ) : ℤ) := by ring
      rw [hsw, hr]; simp [hiff]
  by_cases h4 : (n + 1 - x) + (n + 1 - y) ≤ a + 1
  · have eq_br (u v : ℕ) (hu1 : 1 ≤ u) (hun : u ≤ n) (hv1 : 1 ≤ v) (hvn : v ≤ n)
        (huv : (n + 1 - u) + (n + 1 - v) ≤ a + 2) : octH n a u v = (min a (2 * n + 1 - u - v) : ℕ) := by
      rw [eval u v hu1 hun hv1 hvn, min5_eq_4 (by omega) (by omega) (by omega)]
    rw [eq_br x y (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_br (x - 1) y (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_br (x + 1) y (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_br x (y - 1) (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_br x (y + 1) (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hiff : (x + y = a + 1 ∨ (n + 1 - x) + y = a + 1 ∨
        x + (n + 1 - y) = a + 1 ∨ (n + 1 - x) + (n + 1 - y) = a + 1) ↔ (2 * n + 1 - x - y = a) := by omega
    rw [show 2 * n + 1 - (x - 1) - y = 2 * n + 1 - x - y + 1 by omega,
        show 2 * n + 1 - (x + 1) - y = 2 * n + 1 - x - y - 1 by omega,
        show 2 * n + 1 - x - (y - 1) = 2 * n + 1 - x - y + 1 by omega,
        show 2 * n + 1 - x - (y + 1) = 2 * n + 1 - x - y - 1 by omega]
    have hr := min_ramp_curv a (2 * n + 1 - x - y) (by omega)
    have hsw : 2 * ((min a (2 * n + 1 - x - y) : ℕ) : ℤ) - ((min a (2 * n + 1 - x - y + 1) : ℕ) : ℤ) -
        ((min a (2 * n + 1 - x - y - 1) : ℕ) : ℤ) =
        2 * ((min a (2 * n + 1 - x - y) : ℕ) : ℤ) - ((min a (2 * n + 1 - x - y - 1) : ℕ) : ℤ) -
        ((min a (2 * n + 1 - x - y + 1) : ℕ) : ℤ) := by ring
    constructor <;> (rw [hsw, hr]; simp [hiff])
  · have eq_a (u v : ℕ) (hu1 : 1 ≤ u) (hun : u ≤ n) (hv1 : 1 ≤ v) (hvn : v ≤ n)
        (c1 : a ≤ u + v - 1) (c2 : a ≤ n - u + v) (c3 : a ≤ u + n - v) (c4 : a ≤ 2 * n + 1 - u - v) :
        octH n a u v = (a : ℤ) := by
      rw [eval u v hu1 hun hv1 hvn, min5_eq_a c1 c2 c3 c4]
    rw [eq_a x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_a (x - 1) y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_a (x + 1) y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_a x (y - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        eq_a x (y + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hno : ¬ (x + y = a + 1 ∨ (n + 1 - x) + y = a + 1 ∨
        x + (n + 1 - y) = a + 1 ∨ (n + 1 - x) + (n + 1 - y) = a + 1) := by omega
    rw [if_neg hno]
    constructor <;> ring

/-- Peeling off `octH n a` maps a valid solution on `[1, n]^2` (`n ≥ 3`) to one on `[1, n - 2]^2`. -/
private def peel (n a : ℕ) (f : ℕ × ℕ → ℤ) (p : ℕ × ℕ) : ℤ :=
  if 1 ≤ p.1 ∧ p.1 ≤ n - 2 ∧ 1 ≤ p.2 ∧ p.2 ≤ n - 2 then
    f (p.1 + 1, p.2 + 1) - octH n a (p.1 + 1) (p.2 + 1)
  else 0

private theorem peel_step {n : ℕ} (hn : 3 ≤ n) {f : ℕ × ℕ → ℤ} (hf : Valid n f) (hnz : f ≠ 0) :
    ∃ a : ℕ, 1 ≤ a ∧ 2 * a ≤ n ∧
      Valid (n - 2) (peel n a f) ∧
      (∀ x y, 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n →
        f (x, y) = octH n a x y + peel n a f (x - 1, y - 1)) ∧
      f (1, n / 2) = (a : ℤ) := by
  obtain ⟨a, ha1, ha2, hr1, hrn, hc1, hcn, hdiag⟩ := full_boundary (by omega) hf hnz
  have hpeel_eq : ∀ i j, i ≤ n - 1 → j ≤ n - 1 →
      peel n a f (i, j) = f (i + 1, j + 1) - octH n a (i + 1) (j + 1) := by
    intro i j hi hj
    dsimp only [peel]
    split_ifs with ins
    · rfl
    · have hbd : i = 0 ∨ i = n - 1 ∨ j = 0 ∨ j = n - 1 := by omega
      rcases hbd with rfl | rfl | rfl | rfl
      · rw [hc1 (j + 1) (by omega), octH_col1 (by omega) (by omega)]; ring
      · rw [show n - 1 + 1 = n by omega, hcn (j + 1) (by omega), octH_coln (by omega) (by omega)]; ring
      · rw [hr1 (i + 1) (by omega), octH_row1 (by omega) (by omega)]; ring
      · rw [show n - 1 + 1 = n by omega, hrn (i + 1) (by omega), octH_rown (by omega) (by omega)]; ring
  have hvalid : Valid (n - 2) (peel n a f) := by
    refine ⟨fun i j h => by simp [peel, h], fun i j hi1 hin hj1 hjn => ?_⟩
    have hx2 : 2 ≤ i + 1 := by omega
    have hxn : i + 1 ≤ n - 1 := by omega
    have hy2 : 2 ≤ j + 1 := by omega
    have hyn : j + 1 ≤ n - 1 := by omega
    have h0 := hpeel_eq i j (by omega) (by omega)
    have hl := hpeel_eq (i - 1) j (by omega) (by omega)
    have hr := hpeel_eq (i + 1) j (by omega) (by omega)
    have hu := hpeel_eq i (j - 1) (by omega) (by omega)
    have hd := hpeel_eq i (j + 1) (by omega) (by omega)
    rw [show i - 1 + 1 = i by omega] at hl
    rw [show j - 1 + 1 = j by omega] at hu
    have hlap : lap (peel n a f) i j =
        (axU n f (i + 1) (j + 1) - (2 * octH n a (i + 1) (j + 1) - octH n a i (j + 1) - octH n a (i + 2) (j + 1))) +
        (axV n f (i + 1) (j + 1) - (2 * octH n a (i + 1) (j + 1) - octH n a (i + 1) j - octH n a (i + 1) (j + 2))) := by
      rw [axU_eq_raw hf (by omega) (by omega) (by omega),
          axV_eq_raw hf (by omega) (by omega) (by omega)]
      simp only [lap, h0, hl, hr, hu, hd, Nat.add_sub_cancel]
      ring
    obtain ⟨hcu, hcv⟩ := octH_curv hn ha1 ha2 hx2 hxn hy2 hyn
    simp only [Nat.add_sub_cancel] at hcu hcv
    rw [hlap, hcu, hcv]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs with h
    · obtain ⟨hu1, hv1⟩ := hdiag (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) h
      omega
    · have hU := (axial_structure hf).1 (i + 1) (j + 1)
      have hV := (axial_structure hf).2.1 (i + 1) (j + 1)
      omega
  refine ⟨a, ha1, ha2, hvalid, ?_, ?_⟩
  · intro x y hx1 hxn hy1 hyn
    have h := hpeel_eq (x - 1) (y - 1) (by omega) (by omega)
    rw [show x - 1 + 1 = x by omega, show y - 1 + 1 = y by omega] at h
    omega
  · rw [hc1 (n / 2) (by omega)]
    dsimp only [roof1d]
    congr 1; omega

/-! ### Part 5: Horizontal symmetry (`H1`) and central-trace uniqueness (`H2`) by induction on `n` -/

private theorem valid_zero_of_n1 {f : ℕ × ℕ → ℤ} (hf : Valid 1 f) : f = 0 := by
  funext ⟨x, y⟩
  by_cases ins : 1 ≤ x ∧ x ≤ 1 ∧ 1 ≤ y ∧ y ≤ 1
  · obtain rfl : x = 1 := by omega
    obtain rfl : y = 1 := by omega
    have h := lap_bounds hf le_rfl le_rfl le_rfl le_rfl
    simp only [lap, Nat.sub_self, Nat.reduceAdd, hf.1 0 1 (by omega),
      hf.1 2 1 (by omega), hf.1 1 0 (by omega), hf.1 1 2 (by omega)] at h
    change f (1, 1) = 0; omega
  · exact hf.1 x y ins

private theorem valid_hsym : ∀ n, 1 ≤ n → ∀ f, Valid n f →
    ∀ x y, 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n → f (n + 1 - x, y) = f (x, y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn f hf x y hx1 hxn hy1 hyn
    by_cases hnz : f = 0
    · subst hnz; rfl
    by_cases hn1 : n = 1
    · subst hn1; rw [valid_zero_of_n1 hf]; rfl
    by_cases hn2 : n = 2
    · subst hn2
      obtain ⟨a, ha1, ha2, hr1, hrn, _, _, _⟩ := full_boundary hn hf hnz
      have ha : a = 1 := by omega
      subst ha
      have hy : y = 1 ∨ y = 2 := by omega
      rcases hy with rfl | rfl
      · rw [hr1 (3 - x) (by omega), hr1 x (by omega)]; dsimp [roof1d]; congr 1; omega
      · rw [hrn (3 - x) (by omega), hrn x (by omega)]; dsimp [roof1d]; congr 1; omega
    · have hn3 : 3 ≤ n := by omega
      obtain ⟨a, ha1, ha2, hg, hrec, _⟩ := peel_step hn3 hf hnz
      rw [hrec (n + 1 - x) y (by omega) (by omega) hy1 hyn,
          hrec x y hx1 hxn hy1 hyn, octH_symX n a x y hx1 hxn]
      congr 1
      by_cases ins : 1 ≤ x - 1 ∧ x - 1 ≤ n - 2 ∧ 1 ≤ y - 1 ∧ y - 1 ≤ n - 2
      · have hsym := ih (n - 2) (by omega) (by omega) (peel n a f) hg
          (x - 1) (y - 1) ins.1 ins.2.1 ins.2.2.1 ins.2.2.2
        rw [show n - 2 + 1 - (x - 1) = n + 1 - x - 1 by omega] at hsym
        exact hsym
      · rw [hg.1 (n + 1 - x - 1) (y - 1) (by omega), hg.1 (x - 1) (y - 1) ins]

private theorem valid_H1 {n : ℕ} (hn : 2 ≤ n) {f : ℕ × ℕ → ℤ} (hf : Valid n f) :
    f (n / 2, n / 2) - f (n / 2 - 1, n / 2) ∈ ({0, 1} : Set ℤ) := by
  let m := n / 2
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hU := (axial_structure hf).1
  have hfm : f (m + 1, m) = f (m, m) := by
    by_cases heven : n = 2 * m
    · have h := valid_hsym n (by omega) f hf m m hm1 (by dsimp [m]; omega) hm1 (by dsimp [m]; omega)
      rw [show n + 1 - m = m + 1 by omega] at h
      exact h
    · have hodd : n = 2 * m + 1 := by dsimp [m]; omega
      have h := valid_hsym n (by omega) f hf m m hm1 (by omega) hm1 (by omega)
      rw [show n + 1 - m = m + 2 by omega] at h
      have hu := hU (m + 1) m
      rw [axU_eq_raw hf (by omega) (by omega) (by omega)] at hu
      simp only [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 by omega] at hu
      omega
  have hu := hU m m
  rw [axU_eq_raw hf hm1 (by dsimp [m]; omega) (by dsimp [m]; omega)] at hu
  change f (m, m) - f (m - 1, m) ∈ ({0, 1} : Set ℤ)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

private theorem valid_trace_unique : ∀ n, 1 ≤ n → ∀ u v, Valid n u → Valid n v →
    (∀ i : Fin (n / 2), u (i.val + 1, n / 2) = v (i.val + 1, n / 2)) → u = v := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn u v hu hv hsame
    by_cases hn1 : n = 1
    · subst hn1; rw [valid_zero_of_n1 hu, valid_zero_of_n1 hv]
    by_cases hn2 : n = 2
    · subst hn2
      have h11 : u (1, 1) = v (1, 1) := hsame ⟨0, by decide⟩
      have char2 : ∀ w, Valid 2 w → (w = 0 ∧ w (1, 1) = 0) ∨
          (w (1, 1) = 1 ∧ ∀ x y, 1 ≤ x → x ≤ 2 → 1 ≤ y → y ≤ 2 → w (x, y) = 1) := by
        intro w hw
        by_cases hz : w = 0
        · exact Or.inl ⟨hz, by rw [hz]; rfl⟩
        · right
          obtain ⟨a, ha1, ha2, hr1, hr2, _, _, _⟩ := full_boundary (by omega) hw hz
          have ha : a = 1 := by omega
          subst ha
          refine ⟨by rw [hr1 1 (by omega)]; decide, fun x y hx1 hx2 hy1 hy2 => ?_⟩
          have hy : y = 1 ∨ y = 2 := by omega
          rcases hy with rfl | rfl
          · rw [hr1 x (by omega)]; dsimp [roof1d]; omega
          · rw [hr2 x (by omega)]; dsimp [roof1d]; omega
      rcases char2 u hu with ⟨hu0, hu11⟩ | ⟨hu11, hu1⟩ <;>
        rcases char2 v hv with ⟨hv0, hv11⟩ | ⟨hv11, hv1⟩
      · rw [hu0, hv0]
      · omega
      · omega
      · funext ⟨x, y⟩
        by_cases ins : 1 ≤ x ∧ x ≤ 2 ∧ 1 ≤ y ∧ y ≤ 2
        · rw [hu1 x y ins.1 ins.2.1 ins.2.2.1 ins.2.2.2,
              hv1 x y ins.1 ins.2.1 ins.2.2.1 ins.2.2.2]
        · rw [hu.1 x y ins, hv.1 x y ins]
    · have hn3 : 3 ≤ n := by omega
      have h1m : u (1, n / 2) = v (1, n / 2) := hsame ⟨0, by omega⟩
      by_cases huz : u = 0
      · have hvz : v = 0 := by
          by_contra hvnz
          obtain ⟨a, ha1, _, _, _, hv1m⟩ := peel_step hn3 hv hvnz
          rw [huz] at h1m
          change (0 : ℤ) = v (1, n / 2) at h1m
          omega
        rw [huz, hvz]
      · have hvnz : v ≠ 0 := by
          intro hvz
          obtain ⟨a, ha1, _, _, _, hu1m⟩ := peel_step hn3 hu huz
          rw [hvz] at h1m
          change u (1, n / 2) = (0 : ℤ) at h1m
          omega
        obtain ⟨au, hau1, hau2, hgu, hrecu, hu1m⟩ := peel_step hn3 hu huz
        obtain ⟨av, hav1, hav2, hgv, hrecv, hv1m⟩ := peel_step hn3 hv hvnz
        have haeq : au = av := by omega
        subst haeq
        have hgsame : ∀ i : Fin ((n - 2) / 2),
            peel n au u (i.val + 1, (n - 2) / 2) = peel n au v (i.val + 1, (n - 2) / 2) := by
          intro i
          have hi : i.val < (n - 2) / 2 := i.isLt
          have hdiv : (n - 2) / 2 + 1 = n / 2 := by omega
          have hu_eq := hrecu (i.val + 2) (n / 2) (by omega) (by omega) (by omega) (by omega)
          have hv_eq := hrecv (i.val + 2) (n / 2) (by omega) (by omega) (by omega) (by omega)
          have hs := hsame ⟨i.val + 1, by omega⟩
          simp only [show i.val + 1 + 1 = i.val + 2 by omega] at hs
          rw [show i.val + 2 - 1 = i.val + 1 by omega, show n / 2 - 1 = (n - 2) / 2 by omega] at hu_eq hv_eq
          omega
        have hgeq := ih (n - 2) (by omega) (by omega) (peel n au u) (peel n au v) hgu hgv hgsame
        funext ⟨x, y⟩
        by_cases ins : 1 ≤ x ∧ x ≤ n ∧ 1 ≤ y ∧ y ≤ n
        · rw [hrecu x y ins.1 ins.2.1 ins.2.2.1 ins.2.2.2,
              hrecv x y ins.1 ins.2.1 ins.2.2.1 ins.2.2.2, hgeq]
        · rw [hu.1 x y ins, hv.1 x y ins]

/-! ### Part 6: Binary-word interpolation and final bijection (after `@wtho704`) -/

private theorem interpolate (n : ℕ) (b : Fin (n / 2) → Bool) :
    ∃ u, Valid n u ∧ ∀ i : Fin (n / 2),
      2 * u (i.val + 1, n / 2) - u (i.val, n / 2) - u (min (i.val + 2) (n / 2), n / 2) =
      if b i then 1 else 0 := by
  let Plane : Type := ℕ → ℕ → ℤ
  let bit (a : ℤ) := 0 ≤ a ∧ a ≤ 1
  let bend (f : Plane) (i j : ℕ) := 2 * f (i + 1) j - f i j - f (i + 2) j
  let gap (f : Plane) (i : ℕ) := f (i + 1) (i + 1) + f i i - 2 * f i (i + 1)
  let Good (m : ℕ) (f : Plane) : Prop :=
    (∀ i j, f i j = f j i) ∧ (∀ j, f 0 j = 0) ∧
    (∀ i j, m ≤ i → f i j = f m j) ∧ (∀ i j, bit (bend f i j)) ∧ (∀ i, bit (gap f i))
  have reflect_of {m : ℕ} {f : Plane} (g : Good m f) : ∀ i j, f i j = f j i := g.1
  have zero_of {m : ℕ} {f : Plane} (g : Good m f) : ∀ j, f 0 j = 0 := g.2.1
  have flat_of {m : ℕ} {f : Plane} (g : Good m f) : ∀ i j, m ≤ i → f i j = f m j := g.2.2.1
  have conv_of {m : ℕ} {f : Plane} (g : Good m f) : ∀ i j, bit (bend f i j) := g.2.2.2.1
  have seam_of {m : ℕ} {f : Plane} (g : Good m f) : ∀ i, bit (gap f i) := g.2.2.2.2
  let foldPair (f : Plane) (i j : ℕ) : ℤ := (min i j : ℕ) + f (min i j) (max i j - 1)
  have left_form (f : Plane) {i j : ℕ} (h : i ≤ j) :
      foldPair f i j = (i : ℤ) + f i (j - 1) := by simp [foldPair, min_eq_left h, max_eq_right h]; omega
  have right_form (f : Plane) {i j : ℕ} (h : j ≤ i) :
      foldPair f i j = (j : ℤ) + f j (i - 1) := by simp [foldPair, min_eq_right h, max_eq_left h]; omega
  have fold_sym (f : Plane) (i j : ℕ) : foldPair f i j = foldPair f j i := by
    simp only [foldPair, min_comm i j, max_comm i j]
  have fold_bend {m : ℕ} {f : Plane} (g : Good m f) (i j : ℕ) : bit (bend (foldPair f) i j) := by
    rcases lt_trichotomy (i + 1) j with h | h | h
    · have e : bend (foldPair f) i j = bend f i (j - 1) := by
        simp only [bend, left_form _ (show i + 1 ≤ j by omega), left_form _ (show i ≤ j by omega),
          left_form _ (show i + 2 ≤ j by omega), Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        ring
      rw [e]; exact (conv_of g) _ _
    · subst j
      have e : bend (foldPair f) i (i + 1) = 1 - gap f i := by
        dsimp only [bend]
        rw [left_form _ le_rfl, left_form _ (show i ≤ i + 1 by omega), right_form _ (show i + 1 ≤ i + 2 by omega)]
        simp only [Nat.add_sub_cancel, Nat.reduceSubDiff, Nat.cast_add, Nat.cast_one, gap]
        rw [(reflect_of g) (i + 1) i]
        ring
      rw [e]; have := (seam_of g) i; dsimp [bit] at *; omega
    · by_cases iz : i = 0
      · subst i; have eq : j = 0 := by omega
        subst j; simp [bend, foldPair, zero_of g, bit]
      · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero iz
        have e : bend (foldPair f) (a + 1) j = bend f a j := by
          simp only [bend, right_form _ (show j ≤ a + 1 by omega), right_form _ (show j ≤ a + 1 + 1 by omega),
            right_form _ (show j ≤ a + 1 + 2 by omega), Nat.add_sub_cancel]
          rw [(reflect_of g) j a, (reflect_of g) j (a + 1)]
          rw [show a + 1 + 2 - 1 = a + 2 by omega, (reflect_of g) j (a + 2)]
          ring
        rw [e]; exact (conv_of g) _ _
  have fold_gap {m : ℕ} {f : Plane} (g : Good m f) (i : ℕ) : bit (gap (foldPair f) i) := by
    cases i with
    | zero => simp [gap, foldPair, (zero_of g), (reflect_of g) 1 0, bit]
    | succ a =>
      have e : gap (foldPair f) (a + 1) = 1 - bend f a (a + 1) := by
        dsimp only [gap]
        rw [left_form _ le_rfl, left_form _ le_rfl, left_form _ (show a + 1 ≤ a + 1 + 1 by omega)]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, bend]
        rw [(reflect_of g) (a + 1) a, (reflect_of g) (a + 1 + 1) (a + 1), (reflect_of g) (a + 1) (a + 2)]
        ring
      rw [e]; have := (conv_of g) a (a + 1); dsimp [bit] at *; omega
  let clip (k : ℕ) (f : Plane) (i j : ℕ) := f (min i k) (min j k)
  have flat_y {m : ℕ} {f : Plane} (g : Good m f) (i j : ℕ) (h : m ≤ j) :
      f i j = f i m := ((reflect_of g) i j).trans (((flat_of g) j i h).trans ((reflect_of g) m i))
  have fold_flat {m : ℕ} {f : Plane} (g : Good m f) {i j : ℕ} (h : m + 1 ≤ i) (q : j ≤ m + 1) :
      foldPair f i j = foldPair f (m + 1) j := by
    rw [right_form _ (q.trans h), right_form _ q, Nat.add_sub_cancel, flat_y g j (i - 1) (by omega)]
  have add_good {m : ℕ} {f : Plane} (g : Good m f) : Good (m + 1) (clip (m + 1) (foldPair f)) := by
    let t := m + 1
    have eq (i j : ℕ) (h : j ≤ t) : clip t (foldPair f) i j = foldPair f i j := by
      simp only [clip, min_eq_left h]
      by_cases b : i ≤ t
      · rw [min_eq_left b]
      · rw [min_eq_right (by omega : t ≤ i), fold_flat g (by omega : m + 1 ≤ i) h]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j; exact fold_sym ..
    · intro j; simp [clip, foldPair, (zero_of g)]; omega
    · intro i j hi; simp [clip, min_eq_right hi]
    · intro i j
      have hj : min j t ≤ t := min_le_right ..
      have same (x : ℕ) : clip t (foldPair f) x j = foldPair f x (min j t) := by
        rw [← eq x (min j t) hj]; simp [clip]
      change bit (2 * clip t (foldPair f) (i + 1) j - clip t (foldPair f) i j - clip t (foldPair f) (i + 2) j)
      rw [same, same, same]; exact fold_bend g i (min j t)
    · intro i
      by_cases h : i < t
      · change bit (gap (clip t (foldPair f)) i)
        dsimp only [gap]; rw [eq _ _ (by omega), eq _ _ (by omega), eq _ _ (by omega)]
        exact fold_gap g i
      · have hi : t ≤ i := by omega
        have hii : t ≤ i + 1 := by omega
        change bit (gap (clip t (foldPair f)) i)
        simp [gap, clip, bit, min_eq_right hi, min_eq_right hii]; omega
  have skip_good {m : ℕ} {f : Plane} (g : Good m f) : Good (m + 1) f := by
    refine ⟨(reflect_of g), (zero_of g), ?_, (conv_of g), (seam_of g)⟩
    intro i j h
    exact ((flat_of g) i j (by omega)).trans ((flat_of g) (m + 1) j (by omega)).symm
  let profile : (m : ℕ) → (Fin m → Bool) → Plane :=
    Nat.rec (motive := fun m => (Fin m → Bool) → Plane)
      (fun _ _ _ => (0 : ℤ))
      (fun m old b =>
        let f := old (fun i => b i.castSucc)
        if b (Fin.last m) then clip (m + 1) (foldPair f) else f)
  have profile0 (b : Fin 0 → Bool) : profile 0 b = fun _ _ => (0 : ℤ) := rfl
  have profileS (m : ℕ) (b : Fin (m + 1) → Bool) : profile (m + 1) b =
      if b (Fin.last m) then clip (m + 1) (foldPair (profile m (fun i => b i.castSucc)))
      else profile m (fun i => b i.castSucc) := rfl
  have profile_good (m : ℕ) (b : Fin m → Bool) : Good m (profile m b) := by
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [profile0, bend, gap, bit]
    | succ m ih =>
      rw [profileS]
      split
      · exact add_good (ih _)
      · exact skip_good (ih _)
  have clamp_arg {m : ℕ} {f : Plane} (g : Good m f) (i j k : ℕ) (lo : m ≤ k) :
      f (min i k) j = f i j := by
    by_cases le : i ≤ k
    · rw [min_eq_left le]
    · rw [min_eq_right (by omega : k ≤ i), (flat_of g) k j lo, (flat_of g) i j (by omega)]
  have profile_row (m : ℕ) (b : Fin (m + 1) → Bool) (i : ℕ) :
      profile (m + 1) b i (m + 1) =
        profile m (fun j => b j.castSucc) i m +
        if b (Fin.last m) then ((min i (m + 1) : ℕ) : ℤ) else (0 : ℤ) := by
    let f := profile m (fun j => b j.castSucc)
    have g : Good m f := profile_good ..
    cases h : b (Fin.last m) with
    | false =>
      simp only [profileS, h, Bool.false_eq_true, if_false, add_zero]
      exact flat_y g i (m + 1) (by omega)
    | true =>
      simp only [profileS, h, if_true, clip, min_self]
      rw [left_form _ (min_le_right ..), Nat.add_sub_cancel]
      change (min i (m + 1) : ℕ) + f (min i (m + 1)) m = f i m + _
      rw [clamp_arg g i m (m + 1) (by omega)]; ring
  have profile_bits (m : ℕ) (b : Fin m → Bool) (i : ℕ) (hi : i < m) :
      bend (profile m b) i m = if b ⟨i, hi⟩ then 1 else 0 := by
    induction m generalizing i with
    | zero => omega
    | succ m ih =>
      let f := profile m (fun j => b j.castSucc)
      have g : Good m f := profile_good ..
      simp only [bend, profile_row]
      by_cases h : i < m
      · have prev := ih (fun j => b j.castSucc) i h
        change 2 * f (i + 1) m - f i m - f (i + 2) m = if b ⟨i, hi⟩ then 1 else 0 at prev
        simp only [min_eq_left (show i + 1 ≤ m + 1 by omega), min_eq_left (show i ≤ m + 1 by omega),
          min_eq_left (show i + 2 ≤ m + 1 by omega), Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        cases b (Fin.last m) <;> simp only [Bool.false_eq_true, if_false, if_true] <;> dsimp [f] at prev <;> omega
      · have eq : i = m := by omega
        subst i
        change 2 * (f (m + 1) m + _) - (f m m + _) - (f (m + 2) m + _) = _
        rw [(flat_of g) _ _ (by omega), (flat_of g) (m + 2) _ (by omega)]
        simp only [min_self, min_eq_left (show m ≤ m + 1 by omega), min_eq_right (show m + 1 ≤ m + 2 by omega),
          Nat.cast_add, Nat.cast_one]
        change _ = if b (Fin.last m) then 1 else 0
        cases b (Fin.last m) <;> simp <;> omega
  let depth (n i : ℕ) := min (n / 2) (min i (n + 1 - i))
  let realize (n : ℕ) (b : Fin (n / 2) → Bool) (p : ℕ × ℕ) : ℤ :=
    profile (n / 2) b (depth n p.1) (depth n p.2)
  have direction {n i : ℕ} {f : Plane} (g : Good (n / 2) f) (j : ℕ) (lo : 1 ≤ i) (hi : i ≤ n) :
      bit (2 * f (depth n i) j - f (depth n (i - 1)) j - f (depth n (i + 1)) j) := by
    let m := n / 2
    have run (x : ℕ) (hx : 0 < x) :
        bit (2 * f x j - f (x - 1) j - f (min (x + 1) m) j) := by
      rw [clamp_arg g (x + 1) j m le_rfl]
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
      simpa [bend] using (conv_of g) a j
    by_cases left : i ≤ m
    · have a : depth n i = i := by dsimp [depth, m] at *; omega
      have b : depth n (i - 1) = i - 1 := by dsimp [depth, m] at *; omega
      have c : depth n (i + 1) = min (i + 1) m := by dsimp [depth, m] at *; omega
      rw [a, b, c]; exact run i lo
    · let x := n + 1 - i
      by_cases right : x ≤ m
      · have a : depth n i = x := by dsimp [depth, x, m] at *; omega
        have b : depth n (i - 1) = min (x + 1) m := by dsimp [depth, x, m] at *; omega
        have c : depth n (i + 1) = x - 1 := by dsimp [depth, x, m] at *; omega
        rw [a, b, c]
        have h := run x (by dsimp [x]; omega)
        dsimp [bit] at *; omega
      · have a : depth n i = m := by dsimp [depth, x, m] at *; omega
        have b : depth n (i - 1) = m := by dsimp [depth, x, m] at *; omega
        have c : depth n (i + 1) = m := by dsimp [depth, x, m] at *; omega
        rw [a, b, c]; dsimp [bit]; omega
  have realize_valid (n : ℕ) (b : Fin (n / 2) → Bool) : Valid n (realize n b) := by
    let f := profile (n / 2) b
    have g : Good (n / 2) f := profile_good ..
    constructor
    · intro i j outside
      have h : depth n i = 0 ∨ depth n j = 0 := by dsimp [depth]; omega
      change f (depth n i) (depth n j) = 0
      rcases h with h | h
      · rw [h, (zero_of g)]
      · rw [h, (reflect_of g), (zero_of g)]
    · intro i j il ih jl jh
      have hx := direction g (depth n j) il ih
      have hy := direction g (depth n i) jl jh
      rw [(reflect_of g) (depth n j) (depth n i), (reflect_of g) (depth n (j - 1)) _,
          (reflect_of g) (depth n (j + 1)) _] at hy
      change 4 * f (depth n i) (depth n j) - f (depth n (i - 1)) (depth n j) -
         f (depth n (i + 1)) (depth n j) - f (depth n i) (depth n (j - 1)) -
         f (depth n i) (depth n (j + 1)) ∈ ({0, 1, 2} : Set ℤ)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; dsimp [bit] at *; omega
  have realize_reading (n : ℕ) (b : Fin (n / 2) → Bool) (i : Fin (n / 2)) :
      2 * realize n b (i.val + 1, n / 2) - realize n b (i.val, n / 2) -
        realize n b (min (i.val + 2) (n / 2), n / 2) = if b i then 1 else 0 := by
    let m := n / 2
    let f := profile m b
    have g : Good m f := profile_good ..
    have small (j : ℕ) (hj : j ≤ m) : depth n j = j := by dsimp [depth, m] at *; omega
    have hi := i.isLt
    change 2 * f (depth n (i.val + 1)) (depth n m) - f (depth n i.val) (depth n m) -
      f (depth n (min (i.val + 2) m)) (depth n m) = _
    rw [small m le_rfl, small _ (by dsimp [m]; omega), small _ (by dsimp [m]; omega),
      small _ (min_le_right ..), clamp_arg g _ _ _ le_rfl]
    exact profile_bits m b i.val hi
  exact ⟨realize n b, realize_valid n b, realize_reading n b⟩

private theorem trace_recovery (m : ℕ) (u v : ℕ → ℤ) (zero : u 0 = v 0)
    (eq : ∀ i : Fin m, 2 * u (i.val + 1) - u i.val - u (min (i.val + 2) m) =
                        2 * v (i.val + 1) - v i.val - v (min (i.val + 2) m)) :
    ∀ j ≤ m, u j = v j := by
  let D := fun i => u (i + 1) - u i - (v (i + 1) - v i)
  have flat (i : ℕ) (hi : i < m) : D i = 0 := by
    have pos : 0 < m := by omega
    apply Nat.decreasingInduction' (P := fun j => D j = 0) (n := m - 1) (m := i) _ (by omega)
    · have h := eq ⟨m - 1, by omega⟩
      change 2 * u (m - 1 + 1) - u (m - 1) - u (min (m - 1 + 2) m) = _ at h
      simp only [show m - 1 + 1 = m by omega, min_eq_right (show m ≤ m - 1 + 2 by omega)] at h
      dsimp [D]; rw [show m - 1 + 1 = m by omega]; omega
    · intro j hj _ next
      have h := eq ⟨j, by omega⟩
      change 2 * u (j + 1) - u j - u (min (j + 2) m) = 2 * v (j + 1) - v j - v (min (j + 2) m) at h
      rw [min_eq_left (by omega : j + 2 ≤ m)] at h
      change u (j + 2) - u (j + 1) - (v (j + 2) - v (j + 1)) = 0 at next
      change u (j + 1) - u j - (v (j + 1) - v j) = 0
      omega
  intro j hj
  induction j with
  | zero => exact zero
  | succ j ih =>
    have d := flat j (by omega)
    have left := ih (by omega)
    dsimp [D] at d; omega

theorem main : type_of% @OMA.S_oeis_a395110.main := by
  classical
  intro n hn
  let V := {u : ℕ × ℕ → ℤ | Valid n u}
  let obs (u : V) (i : Fin (n / 2)) : ℤ :=
    2 * u.val (i.val + 1, n / 2) - u.val (i.val, n / 2) - u.val (min (i.val + 2) (n / 2), n / 2)
  let code (u : V) (i : Fin (n / 2)) : Bool := decide (obs u i = 1)
  have hbit (u : V) (i : Fin (n / 2)) : obs u i ∈ ({0, 1} : Set ℤ) := by
    have ii := i.isLt
    dsimp only [obs]
    by_cases m : i.val + 2 ≤ n / 2
    · rw [min_eq_left m]
      have z := (axial_structure u.property).1 (i.val + 1) (n / 2)
      rw [axU_eq_raw u.property (by omega) (by omega) (by omega)] at z
      simp only [Nat.add_sub_cancel, show i.val + 1 + 1 = i.val + 2 by omega] at z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · rw [min_eq_right (by omega)]
      have e := valid_H1 (by omega) u.property
      rw [show i.val + 1 = n / 2 by omega, show i.val = n / 2 - 1 by omega]
      convert e using 1; ring
  have bit_eq (u : V) (i : Fin (n / 2)) : obs u i = if code u i then 1 else 0 := by
    have b := hbit u i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at b
    rcases b with z | z <;> simp [code, z]
  have inj : Function.Injective code := by
    intro u v same
    have readings (i : Fin (n / 2)) : obs u i = obs v i := by
      rw [bit_eq u i, bit_eq v i, congrFun same i]
    have zeros : u.val (0, n / 2) = v.val (0, n / 2) := by
      rw [u.property.1 0 (n / 2) (by omega), v.property.1 0 (n / 2) (by omega)]
    have rows := trace_recovery (n / 2) (fun k => u.val (k, n / 2)) (fun k => v.val (k, n / 2)) zeros readings
    exact Subtype.ext (valid_trace_unique n hn _ _ u.property v.property
      (fun i => rows (i.val + 1) (by have := i.isLt; omega)))
  have surj : Function.Surjective code := by
    intro b
    obtain ⟨u, vu, hit⟩ := interpolate n b
    refine ⟨⟨u, vu⟩, ?_⟩
    funext i
    change decide (obs ⟨u, vu⟩ i = 1) = b i
    have hit_i := hit i
    change obs ⟨u, vu⟩ i = (if b i then 1 else 0) at hit_i
    rw [hit_i]; cases b i <;> decide
  have bij := Equiv.ofBijective code ⟨inj, surj⟩
  change Nat.card V = 2 ^ (n / 2)
  simpa using Nat.card_congr bij

end OMA.A395110Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a395110.main := OMA.A395110Proof.main
