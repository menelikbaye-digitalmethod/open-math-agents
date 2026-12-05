import OMAStatements.S_oeis_a379819
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

-- Problem: oeis-a379819 (statement written in this run, statements/oeis-a379819.lean)
-- Credit: @julianibarz

namespace OMA.A379819Proof

open OMA.S_oeis_a379819

abbrev Row := ℕ → ℚ

def atIndex (k : ℕ) : Row →ₗ[ℚ] ℚ := LinearMap.proj k

def gap (k : ℕ) : ℚ := ((k : ℚ) + 1) * ((k : ℚ) + 2) + 1

def unitRow (i : ℕ) : Row := fun k => if k = i then 1 else 0

def up : Row →ₗ[ℚ] Row where
  toFun x k := ((k : ℚ) + 1) * x k + if k = 0 then 0 else x (k - 1)
  map_add' x y := by
    funext k
    by_cases h : k = 0
    · simp [h]
    · simp [h, Pi.add_apply]
      ring
  map_smul' r x := by
    funext k
    by_cases h : k = 0
    · simp [h]
    · simp [h, Pi.smul_apply]
      ring

def down : Row →ₗ[ℚ] Row where
  toFun x k := ((k : ℚ) + 1) * x k + gap k * x (k + 1)
  map_add' x y := by
    funext k
    simp [Pi.add_apply]
    ring
  map_smul' r x := by
    funext k
    simp [Pi.smul_apply]
    ring

lemma up_zero (x : Row) : up x 0 = x 0 := by simp [up]

lemma up_succ (x : Row) (k : ℕ) : up x (k + 1) = ((k : ℚ) + 2) * x (k + 1) + x k := by
  change (((k + 1 : ℕ) : ℚ) + 1) * x (k + 1) + (if k + 1 = 0 then 0 else x (k + 1 - 1)) = _
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

lemma down_apply (x : Row) (k : ℕ) : down x k = ((k : ℚ) + 1) * x k + gap k * x (k + 1) := rfl

lemma down_unit : down (unitRow 0) = unitRow 0 := by
  funext k
  cases k <;> simp [down_apply, unitRow]

-- The boundary term accounts for the missing predecessor at column zero.
lemma commute_row (x : Row) :
    down (up x) = up (down x) + up x + down x + x 0 • unitRow 0 := by
  funext k
  cases k with
  | zero => simp [up_zero, up_succ, down_apply, gap, unitRow]; ring
  | succ k =>
    simp [up_succ, down_apply, gap, unitRow, Nat.cast_succ]
    ring

def row (n : ℕ) : Row :=
  if n = 0 then unitRow 0
  else if n % 2 = 1 then up (row (n / 2)) else down (row (n / 2))
termination_by n
decreasing_by all_goals omega

lemma row_zero : row 0 = unitRow 0 := by rw [row]; simp

lemma row_odd (n : ℕ) : row (2 * n + 1) = up (row n) := by
  rw [row]
  have h₂ : (2 * n + 1) % 2 = 1 := by omega
  have h₃ : (2 * n + 1) / 2 = n := by omega
  simp [h₂, h₃]

lemma row_even (n : ℕ) : row (2 * n) = down (row n) := by
  by_cases hn : n = 0
  · simp [hn, row_zero, down_unit]
  · rw [row]
    have h₁ : 2 * n ≠ 0 := by omega
    have h₃ : (2 * n) / 2 = n := by omega
    simp [h₁, h₃]

lemma weight_zero : weight 0 = 0 := by rw [weight]; simp

lemma weight_odd (n : ℕ) : weight (2 * n + 1) = weight n + 1 := by
  rw [weight]
  have h₂ : (2 * n + 1) % 2 = 1 := by omega
  have h₃ : (2 * n + 1) / 2 = n := by omega
  simp [h₂, h₃]

lemma weight_even (n : ℕ) : weight (2 * n) = weight n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [weight]
    have h₁ : 2 * n ≠ 0 := by omega
    have h₂ : (2 * n) % 2 = 0 := by omega
    have h₃ : (2 * n) / 2 = n := by omega
    simp [h₁, h₂, h₃]

lemma row_support (n k : ℕ) (h : weight n < k) : row n k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simpa [row_zero, unitRow, weight_zero] using (show k ≠ 0 by omega)
    have hdiv : n / 2 < n := by omega
    by_cases ho : n % 2 = 1
    · have hn' : n = 2 * (n / 2) + 1 := by omega
      conv at h => lhs; rw [hn', weight_odd]
      conv => lhs; rw [hn', row_odd]
      cases k with
      | zero => omega
      | succ k => rw [up_succ, ih _ hdiv _ (by omega), ih _ hdiv _ (by omega)]; ring
    · have hn' : n = 2 * (n / 2) := by omega
      conv at h => lhs; rw [hn', weight_even]
      conv => lhs; rw [hn', row_even]
      rw [down_apply, ih _ hdiv _ h, ih _ hdiv _ (by omega)]
      ring

lemma allOnes_succ (n : ℕ) : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
  have hp := Nat.two_pow_pos n
  rw [pow_succ]
  omega

lemma row_stirling (n k : ℕ) : row (2 ^ n - 1) k = Nat.stirlingSecond (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [row_zero, unitRow, Nat.stirlingSecond_self]
    | succ k =>
      have h := Nat.stirlingSecond_eq_zero_of_lt (n := 1) (k := k + 1 + 1) (by omega)
      simp [row_zero, unitRow, h]
  | succ n ih =>
    rw [allOnes_succ, row_odd]
    cases k with
    | zero => simp [up_zero, ih, Nat.stirlingSecond_one_right]
    | succ k =>
      rw [up_succ, ih, ih, Nat.stirlingSecond_succ_succ (n + 1) (k + 1)]
      push_cast
      ring


def runDown : ℕ → Row →ₗ[ℚ] Row
  | 0 => LinearMap.id
  | j + 1 => (runDown j).comp down

lemma run_next (j : ℕ) (x : Row) : runDown (j + 1) x = runDown j (down x) := rfl

lemma run_next_left (j : ℕ) (x : Row) : runDown (j + 1) x = down (runDown j x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [run_next (j + 1), ih, ← run_next]

lemma run_unit (j : ℕ) : runDown j (unitRow 0) = unitRow 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [run_next, down_unit, ih]

lemma row_pow (j n : ℕ) : row (2 ^ j * n) = runDown j (row n) := by
  induction j with
  | zero => simp [runDown]
  | succ j ih =>
    rw [pow_succ', mul_assoc, row_even, ih, run_next_left]

lemma valuation (j m : ℕ) (hm : Odd m) : A007814 (2 ^ j * m) = j := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn : ¬ 2 ∣ m := fun hd => (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hd)
  have hm0 : m ≠ 0 := fun hz => hn (hz ▸ dvd_zero 2)
  unfold A007814
  rw [padicValNat.mul (Nat.two_pow_pos j).ne' hm0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hn, add_zero]

lemma truncation (j q : ℕ) : A025480 (2 ^ j * (2 * q + 1) - 1) = q := by
  have hp := Nat.two_pow_pos j
  have hn : 2 ^ j * (2 * q + 1) ≠ 0 := by positivity
  have ho : Odd (2 * q + 1) := ⟨q, by omega⟩
  unfold A025480
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ j * (2 * q + 1)), valuation j _ ho]
  have h : 2 ^ j * (2 * q + 1) - 1 = (2 ^ j - 1) + 2 ^ (j + 1) * q := by
    rw [pow_succ, mul_add, mul_one, ← mul_assoc]
    omega
  rw [h, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt, zero_add]
  rw [pow_succ]
  omega

-- The four terms of the defining even recursion come from the commutator.
lemma row_value (n : ℕ) : b n = row n 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      have ha : a 0 = 1 := by rw [a]; simp
      simp [ha, row_zero, unitRow]
    have hdiv : n / 2 < n := by omega
    by_cases ho : n % 2 = 1
    · have hn : n = 2 * (n / 2) + 1 := by omega
      have ha : a n = a (n / 2) := by rw [a]; simp [hz, ho]
      change (a n : ℚ) = _
      rw [ha]
      change b (n / 2) = _
      rw [ih _ hdiv]
      conv_rhs => rw [hn, row_odd, up_zero]
    · let h := n / 2
      have hh : h ≠ 0 := by dsimp [h]; omega
      have hn : n = 2 * h := by dsimp [h]; omega
      obtain ⟨t, m, hm, ht⟩ := Nat.exists_eq_two_pow_mul_odd hh
      obtain ⟨q, hq⟩ := hm
      have hform : h = 2 ^ t * (2 * q + 1) := by rw [ht, hq]
      have hval : A007814 h = t := by rw [ht, valuation _ _ ⟨q, hq⟩]
      have htr : A025480 (h - 1) = q := by rw [hform, truncation]
      have hp := Nat.two_pow_pos t
      have hsub₁ : h - 2 ^ t = 2 ^ (t + 1) * q := by
        rw [hform, mul_add, mul_one, Nat.add_sub_cancel, pow_succ, mul_assoc]
      have hsub₂ : n - 2 ^ t = 2 ^ t * (2 * (2 * q) + 1) := by
        have he : n = 2 ^ t * (2 * (2 * q) + 1) + 2 ^ t := by rw [hn, hform]; ring
        omega
      have hnform : n = 2 ^ (t + 1) * (2 * q + 1) := by rw [hn, hform, pow_succ']; ring
      have htrlt : A025480 (h - 1) < n :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by dsimp [h]; omega)
      have ha : a n = a h + a (h - 2 ^ t) + a (n - 2 ^ t) + a (A025480 (h - 1)) := by
        rw [a]
        simp [hz, ho, h, show A007814 (n / 2) = t from hval]
      have hb : b n = b h + b (h - 2 ^ t) + b (n - 2 ^ t) + b (A025480 (h - 1)) := by
        change (a n : ℚ) = _
        rw [ha]
        push_cast
        rfl
      rw [hb, ih h hdiv, ih _ (by dsimp [h]; omega), ih _ (by omega), ih _ htrlt]
      rw [hsub₁, hsub₂, htr, hform, hnform]
      simp only [row_pow, row_odd, row_even]
      rw [run_next t (up (row q)), run_next t (row q), commute_row,
        map_add, map_add, map_add, map_smul, run_unit]
      simp [Pi.add_apply, Pi.smul_apply, unitRow]
      ring

def observe (j : ℕ) : Row →ₗ[ℚ] ℚ := (atIndex 0).comp ((runDown j).comp up)

lemma observe_apply (j : ℕ) (x : Row) : observe j x = runDown j (up x) 0 := rfl

lemma run_top (j k : ℕ) (x : Row) (hz : ∀ i, k ≤ i → i < k + j → x i = 0) :
    runDown j x k = (∏ i ∈ Finset.range j, gap (k + i)) * x (k + j) := by
  induction j generalizing k with
  | zero => simp [runDown]
  | succ j ih =>
    rw [run_next_left, down_apply,
      ih k (fun i h₁ h₂ => hz i h₁ (by omega)),
      ih (k + 1) (fun i h₁ h₂ => hz i (by omega) (by omega)),
      hz (k + j) (by omega) (by omega), Finset.prod_range_succ']
    simp only [mul_zero, zero_add, Nat.add_zero]
    have hs (i : ℕ) : k + 1 + i = k + (i + 1) := by omega
    simp_rw [hs]
    ring

def diagonal (j : ℕ) : ℚ := ((j : ℚ) + 1) * scale j

lemma diagonal_pos (j : ℕ) : 0 < diagonal j := by
  unfold diagonal scale
  push_cast
  positivity

-- After the lower coordinates vanish, observation j reads only coordinate j.
lemma observe_top (j : ℕ) (x : Row) (hz : ∀ i < j, x i = 0) :
    observe j x = diagonal j * x j := by
  rw [observe_apply, run_top]
  · have htop : up x j = ((j : ℚ) + 1) * x j := by
      cases j with
      | zero => simp [up_zero]
      | succ j => rw [up_succ, hz j (by omega)]; push_cast; ring
    simp only [zero_add]
    rw [htop]
    unfold diagonal scale gap
    push_cast
    ring_nf
  · intro i _ hi
    cases i with
    | zero => rw [up_zero, hz _ (by omega)]
    | succ i => rw [up_succ, hz _ (by omega), hz _ (by omega)]; ring

lemma observe_zero (j : ℕ) (x : Row) (hz : ∀ i ≤ j, x i = 0) : observe j x = 0 := by
  rw [observe_top j x (fun i hi => hz i hi.le), hz j le_rfl, mul_zero]

lemma observe_row (j n : ℕ) : observe j (row n) = b (2 ^ j * (2 * n + 1)) := by
  rw [row_value, row_pow, row_odd, observe_apply]

lemma allOnes_top (j : ℕ) : row (2 ^ j - 1) j = 1 := by
  simp [row_stirling, Nat.stirlingSecond_self]

lemma allOnes_support (j i : ℕ) (h : j < i) : row (2 ^ j - 1) i = 0 := by
  simp [row_stirling, Nat.stirlingSecond_eq_zero_of_lt (by omega : j + 1 < i + 1)]

-- The all-ones binary rows form a triangular basis for finitely supported rows.
lemma span_finite_rows (j : ℕ) (f : Row →ₗ[ℚ] ℚ)
    (hf : ∀ i < j, f (row (2 ^ i - 1)) = 0) (x : Row)
    (hx : ∀ i, j ≤ i → x i = 0) : f x = 0 := by
  induction j generalizing x with
  | zero =>
    have h : x = 0 := by funext i; exact hx i (Nat.zero_le i)
    rw [h, map_zero]
  | succ j ih =>
    have h := ih (fun i hi => hf i (by omega)) (x - x j • row (2 ^ j - 1)) (by
      intro i hi
      by_cases hij : i = j
      · subst i
        simp [Pi.sub_apply, Pi.smul_apply, allOnes_top]
      · simp [Pi.sub_apply, Pi.smul_apply, hx i (by omega), allOnes_support _ _ (by omega : j < i)])
    simpa [map_sub, hf j (by omega)] using h

lemma calibration (j : ℕ) (f : Row →ₗ[ℚ] ℚ)
    (hd : ∀ x, (∀ i < j, x i = 0) → f x = 0)
    (hf : ∀ i < j, f (row (2 ^ i - 1)) = 0) : f = 0 := by
  ext x
  let y : Row := fun i => if i < j then x i else 0
  have h₁ : f y = 0 := span_finite_rows j f hf y (by intro i hi; simp [y, Nat.not_lt.mpr hi])
  have h₂ : f (x - y) = 0 := hd _ (by intro i hi; simp [Pi.sub_apply, y, hi])
  simpa [map_sub, h₁] using h₂

def combination (j : ℕ) (r : Fin j → ℚ) : Row →ₗ[ℚ] ℚ := ∑ i : Fin j, r i • observe i.val

lemma combination_apply (j : ℕ) (r : Fin j → ℚ) (x : Row) :
    combination j r x = ∑ i : Fin j, r i * observe i.val x := by
  simp [combination, LinearMap.sum_apply]

lemma combination_zero (j : ℕ) (r : Fin j → ℚ) (x : Row) (hx : ∀ i < j, x i = 0) :
    combination j r x = 0 := by
  rw [combination_apply]
  exact Finset.sum_eq_zero (fun i _ => by rw [observe_zero _ _ (fun k hk => hx k (by omega : k < j)), mul_zero])

lemma combination_succ (j : ℕ) (r : Fin (j + 1) → ℚ) :
    combination (j + 1) r = combination j (fun i => r i.castSucc) + r (Fin.last j) • observe j := by
  simp only [combination, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

lemma combination_injective (j : ℕ) : Function.Injective (combination j) := by
  induction j with
  | zero => intro r s _; funext i; exact i.elim0
  | succ j ih =>
    intro r s h
    rw [combination_succ, combination_succ] at h
    have he : observe j (unitRow j) = diagonal j := by
      rw [observe_top _ _ (by intro i hi; simp [unitRow, ne_of_lt hi])]
      simp [unitRow]
    have hlast : r (Fin.last j) = s (Fin.last j) := by
      have h' := LinearMap.congr_fun h (unitRow j)
      have hz : ∀ i < j, unitRow j i = 0 := by intro i hi; simp [unitRow, ne_of_lt hi]
      simp only [LinearMap.add_apply, combination_zero _ _ _ hz, zero_add,
        LinearMap.smul_apply, smul_eq_mul, he] at h'
      exact mul_right_cancel₀ (diagonal_pos j).ne' h'
    rw [hlast] at h
    have hrest := ih (add_right_cancel h)
    funext i
    refine Fin.lastCases hlast (fun i => congrFun hrest i) i

-- Eliminate the highest coordinate to represent a functional by observations.
lemma represent (j : ℕ) (f : Row →ₗ[ℚ] ℚ)
    (hdep : ∀ x, (∀ i < j, x i = 0) → f x = 0) : ∃ r, f = combination j r := by
  induction j generalizing f with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    ext x
    simpa [combination] using hdep x (by omega)
  | succ j ih =>
    let s := f (unitRow j) / diagonal j
    let g := f - s • observe j
    have hg : ∀ x, (∀ i < j, x i = 0) → g x = 0 := by
      intro x hx
      have h := hdep (x - x j • unitRow j) (by
        intro i hi
        by_cases he : i = j
        · subst i
          simp [Pi.sub_apply, Pi.smul_apply, unitRow]
        · simp [Pi.sub_apply, Pi.smul_apply, unitRow, he, hx i (by omega)])
      simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
      change f x - s * observe j x = 0
      rw [h, observe_top _ _ hx, mul_comm (x j), ← mul_assoc]
      have hs : s * diagonal j = f (unitRow j) := div_mul_cancel₀ _ (diagonal_pos j).ne'
      rw [hs, sub_self]
    obtain ⟨r, hr⟩ := ih g hg
    refine ⟨Fin.snoc r s, ?_⟩
    rw [combination_succ]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [← hr]
    exact (sub_add_cancel f (s • observe j)).symm

lemma residual_map (j : ℕ) : ∃ r, observe j - combination j r = diagonal j • atIndex j := by
  obtain ⟨r, hr⟩ := represent j (observe j - diagonal j • atIndex j) (by
    intro x hx
    change observe j x - diagonal j * x j = 0
    rw [observe_top _ _ hx, sub_self])
  refine ⟨r, ?_⟩
  rw [← hr, sub_sub_cancel]

lemma fits_iff_rows (j : ℕ) (r : Fin j → ℚ) : Fits j r ↔
    ∀ i < j, (observe j - combination j r) (row (2 ^ i - 1)) = 0 := by
  constructor
  · intro h i hi
    simp only [LinearMap.sub_apply, combination_apply, observe_row, ← allOnes_succ, sub_eq_zero]
    exact h ⟨i, hi⟩
  · intro h i
    have he := h i.val i.isLt
    simp only [LinearMap.sub_apply, combination_apply, observe_row, ← allOnes_succ, sub_eq_zero] at he
    exact he

lemma fits_iff_map (j : ℕ) (r : Fin j → ℚ) : Fits j r ↔
    observe j - combination j r = diagonal j • atIndex j := by
  rw [fits_iff_rows]
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply calibration j
    · intro x hx
      change observe j x - combination j r x - diagonal j * x j = 0
      rw [observe_top _ _ hx, combination_zero _ _ _ hx, sub_zero, sub_self]
    · intro i hi
      change (observe j - combination j r) (row (2 ^ i - 1)) - diagonal j * row (2 ^ i - 1) j = 0
      rw [h i hi, allOnes_support i j hi, mul_zero, sub_zero]
  · intro h i hi
    rw [h]
    change diagonal j * row (2 ^ i - 1) j = 0
    rw [allOnes_support i j hi, mul_zero]

lemma residual_eq (j : ℕ) (r : Fin j → ℚ) (h : Fits j r) (n : ℕ) :
    residual j r n = diagonal j * row n j := by
  have hh := LinearMap.congr_fun ((fits_iff_map j r).mp h) (row n)
  change (observe j - combination j r) (row n) = diagonal j * row n j at hh
  simpa only [LinearMap.sub_apply, combination_apply, observe_row, S_oeis_a379819.residual] using hh

lemma normalized (j : ℕ) (r : Fin j → ℚ) (h : Fits j r) (n : ℕ) :
    residual j r n / residual j r (2 ^ j - 1) = row n j := by
  rw [residual_eq j r h, residual_eq j r h, allOnes_top, mul_one, mul_comm, mul_div_cancel_right₀ _ (diagonal_pos j).ne']

lemma edge_odd (n : ℕ) : edge (2 * n + 1) = edge n := by
  rw [edge]
  simp [show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]

lemma edge_even (n : ℕ) (hn : n ≠ 0) : edge (2 * n) = (weight n + 1) * edge n := by
  rw [edge]
  simp [hn, show 2 * n / 2 = n by omega]

lemma edge_top (n : ℕ) : (edge n : ℚ) = row n (weight n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      have he : edge 0 = 1 := by rw [edge]; simp
      simp [he, weight_zero, row_zero, unitRow]
    have hn : n / 2 < n := by omega
    have he := ih (n / 2) hn
    by_cases ho : n % 2 = 1
    · have h : n = 2 * (n / 2) + 1 := by omega
      conv => lhs; rw [h, edge_odd]
      conv => rhs; rw [h, weight_odd, row_odd]
      rw [up_succ, row_support _ _ (by omega)]
      simpa using he
    · have h : n = 2 * (n / 2) := by omega
      conv => lhs; rw [h, edge_even _ (by omega)]
      conv => rhs; rw [h, weight_even, row_even]
      rw [down_apply, row_support (n / 2) (weight (n / 2) + 1) (by omega), ← he]
      push_cast
      ring

lemma c_at_zero (n : ℕ) : c n 0 = edge n := by
  by_cases hz : n = 0
  · subst n
    rw [c, edge]
    simp
  · rw [c]
    simp [hz]

lemma c_odd (n j : ℕ) (hj : j ≠ 0) :
    c (2 * n + 1) j = c n j + ((weight n : ℚ) - j + 2) * c n (j - 1) := by
  rw [c]
  simp [hj, show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]

lemma c_even (n j : ℕ) (hn : n ≠ 0) (hj : j ≠ 0) :
    c (2 * n) j = ((weight n : ℚ) - j + 1) * c (2 * n + 1) j +
      if j ≤ weight n then c n (j - 1) else 0 := by
  rw [c_odd n j hj, c]
  simp [hn, hj, show 2 * n / 2 = n by omega]

lemma c_odd_coeff (n : ℕ)
    (ih : ∀ j, c n j = if j ≤ weight n then row n (weight n - j) else 0) (j : ℕ) :
    c (2 * n + 1) j = if j ≤ weight (2 * n + 1) then row (2 * n + 1) (weight (2 * n + 1) - j) else 0 := by
  by_cases hj : j = 0
  · subst j
    simp [c_at_zero, edge_top]
  rw [c_odd n j hj, weight_odd, row_odd, ih j, ih (j - 1)]
  by_cases h : j ≤ weight n
  · have h₁ : j - 1 ≤ weight n := by omega
    have h₂ : j ≤ weight n + 1 := by omega
    have h₃ : weight n + 1 - j = weight n - j + 1 := by omega
    have h₄ : weight n - (j - 1) = weight n - j + 1 := by omega
    simp only [h, h₁, h₂, if_true, h₃, h₄, up_succ, Nat.cast_sub h]
    ring
  · by_cases h' : j ≤ weight n + 1
    · have h₁ : j = weight n + 1 := by omega
      rw [h₁]
      simp [up_zero, Nat.cast_add]
      ring
    · have h₁ : ¬ j - 1 ≤ weight n := by omega
      simp [h, h', h₁]

lemma c_coeff (n j : ℕ) : c n j = if j ≤ weight n then row n (weight n - j) else 0 := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      rw [c]
      by_cases hj : j = 0 <;> simp [hj, weight_zero, row_zero, unitRow]
    have hdiv : n / 2 < n := by omega
    have hh := ih (n / 2) hdiv
    have hodd := c_odd_coeff (n / 2) hh
    by_cases ho : n % 2 = 1
    · have he : n = 2 * (n / 2) + 1 := by omega
      conv => lhs; rw [he]
      conv_rhs => rw [he]
      exact hodd j
    · let m := n / 2
      have he : n = 2 * m := by dsimp [m]; omega
      have hm : m ≠ 0 := by omega
      have hh' : ∀ j, c m j = if j ≤ weight m then row m (weight m - j) else 0 := hh
      have hodd' := c_odd_coeff m hh'
      conv => lhs; rw [he]
      conv_rhs => rw [he]
      by_cases hj : j = 0
      · subst j
        simp [c_at_zero, edge_top]
      rw [c_even m j hm hj, weight_even, row_even, hodd' j, weight_odd, row_odd, hh']
      by_cases h : j ≤ weight m
      · have h₁ : j - 1 ≤ weight m := by omega
        have h₂ : j ≤ weight m + 1 := by omega
        have h₃ : weight m + 1 - j = weight m - j + 1 := by omega
        have h₄ : weight m - (j - 1) = weight m - j + 1 := by omega
        simp only [h, h₁, h₂, if_true, h₃, h₄, up_succ, down_apply, gap, Nat.cast_sub h]
        ring
      · by_cases h' : j ≤ weight m + 1
        · have h₁ : j = weight m + 1 := by omega
          rw [h₁]
          simp [Nat.cast_add]
        · simp [h, h']

lemma row_coeff (n k : ℕ) (h : k ≤ weight n) : row n k = c n (weight n - k) := by
  rw [c_coeff, if_pos (by omega), show weight n - (weight n - k) = k by omega]

end OMA.A379819Proof

open OMA.S_oeis_a379819 OMA.A379819Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a379819.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨r, hr⟩ := residual_map k
    refine ⟨r, (fits_iff_map k r).mpr hr, ?_⟩
    intro s hs
    apply combination_injective k
    have h := ((fits_iff_map k s).mp hs).trans hr.symm
    exact sub_right_inj.mp h
  · intro k r h
    rw [residual_eq k r h, allOnes_top, mul_one, diagonal]
  · intro n k r _ h
    rw [normalized k r h, row_stirling]
  · intro n k r hn h
    rw [normalized k r h, row_coeff n k hn]
