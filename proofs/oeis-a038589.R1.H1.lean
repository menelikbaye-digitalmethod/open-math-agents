import OMAReductions.R_oeis_a038589_R1

/-!
# Exact 1D Row Slicing of the Hexagonal Lattice A₂ Cluster Count

Proves `OMA.R_oeis_a038589_R1.H1`: for every `n : ℕ`, the lattice-point count
`a n = #{(x, y) ∈ ℤ² : x² + x * y + y² ≤ n}` equals the sum over
`x ∈ Icc (-⌊√(4n/3)⌋₊) ⌊√(4n/3)⌋₊` of the integer interval lengths
`Int.toNat (⌊(√(4n - 3x²) - x) / 2⌋ - ⌈(-x - √(4n - 3x²)) / 2⌉ + 1)`.
-/

open Finset

lemma a038589_mem_x_iff (n : ℕ) (x : ℤ) :
    x ∈ Finset.Icc (-(⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ))
        (⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ) ↔
      3 * (x : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by
  rw [Finset.mem_Icc]
  have hnat : (-(⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ) ≤ x ∧
      x ≤ (⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ)) ↔
      x.natAbs ≤ ⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ := by
    omega
  have hsq : (x.natAbs : ℝ) ^ 2 = (x : ℝ) ^ 2 := by
    have hcase : (x.natAbs : ℤ) = x ∨ (x.natAbs : ℤ) = -x := by omega
    rcases hcase with h | h
    · have hr := congrArg (Int.cast : ℤ → ℝ) h
      simp only [Int.cast_natCast] at hr
      rw [hr]
    · have hr := congrArg (Int.cast : ℤ → ℝ) h
      simp only [Int.cast_natCast, Int.cast_neg] at hr
      rw [hr, neg_sq]
  rw [hnat, Nat.le_floor_iff (Real.sqrt_nonneg _),
    ← sq_le_sq₀ (Nat.cast_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity), hsq]
  constructor <;> intro h <;> linarith

lemma a038589_mem_y_iff (n : ℕ) (x y : ℤ) (hx : 3 * (x : ℝ) ^ 2 ≤ 4 * (n : ℝ)) :
    y ∈ Finset.Icc
        ⌈(-(x : ℝ) - Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ) ^ 2)) / 2⌉
        ⌊(Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ) ^ 2) - (x : ℝ)) / 2⌋ ↔
      x ^ 2 + x * y + y ^ 2 ≤ (n : ℤ) := by
  set D : ℝ := Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ) ^ 2)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hD2 : D ^ 2 = 4 * (n : ℝ) - 3 * (x : ℝ) ^ 2 := Real.sq_sqrt (by linarith)
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  have hlin : ((-(x : ℝ) - D) / 2 ≤ (y : ℝ) ∧ (y : ℝ) ≤ (D - (x : ℝ)) / 2) ↔
      (2 * (y : ℝ) + (x : ℝ)) ^ 2 ≤ D ^ 2 := by
    constructor
    · rintro ⟨h1, h2⟩
      nlinarith
    · intro h
      have habs : |2 * (y : ℝ) + (x : ℝ)| ≤ D := by
        rw [← abs_of_nonneg hD0]
        exact sq_le_sq.mp h
      rw [abs_le] at habs
      constructor <;> linarith
  rw [hlin, hD2]
  have hid : (2 * (y : ℝ) + (x : ℝ)) ^ 2 =
      4 * ((x : ℝ) ^ 2 + (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2) - 3 * (x : ℝ) ^ 2 := by
    ring
  rw [hid]
  have hreal : ((x : ℝ) ^ 2 + (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2 ≤ (n : ℝ)) ↔
      x ^ 2 + x * y + y ^ 2 ≤ (n : ℤ) := by
    exact_mod_cast Iff.rfl
  rw [← hreal]
  constructor <;> intro h <;> linarith

theorem OMA.solution : OMA.R_oeis_a038589_R1.H1 := by
  intro n
  let X : Finset ℤ := Finset.Icc (-(⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ))
    (⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ)
  let Y : ℤ → Finset ℤ := fun x =>
    Finset.Icc ⌈(-(x : ℝ) - Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ) ^ 2)) / 2⌉
      ⌊(Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ) ^ 2) - (x : ℝ)) / 2⌋
  let S : Finset (ℤ × ℤ) := (X.sigma Y).map
    ⟨fun p => (p.1, p.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by cases h; rfl⟩
  have hset : {p : ℤ × ℤ | p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ (n : ℤ)} = (S : Set (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, S, Finset.mem_map, Finset.mem_sigma]
    constructor
    · intro hxy
      have hreal : (x : ℝ) ^ 2 + (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2 ≤ (n : ℝ) := by
        exact_mod_cast hxy
      have hx3 : 3 * (x : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by
        have hsq : 0 ≤ (2 * (y : ℝ) + (x : ℝ)) ^ 2 := sq_nonneg _
        linarith
      refine ⟨⟨x, y⟩, ⟨(a038589_mem_x_iff n x).mpr hx3,
        (a038589_mem_y_iff n x y hx3).mpr hxy⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, heq⟩
      rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      have hx3 : 3 * (a : ℝ) ^ 2 ≤ 4 * (n : ℝ) := (a038589_mem_x_iff n a).mp ha
      exact (a038589_mem_y_iff n a b hx3).mp hb
  have ha : OMA.S_oeis_a038589.a n = S.card := by
    rw [OMA.S_oeis_a038589.a, hset, Set.ncard_coe_finset]
  rw [ha, Finset.card_map, Finset.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only [Y]
  rw [Int.card_Icc]
  congr 1
  congr 1
  ring
