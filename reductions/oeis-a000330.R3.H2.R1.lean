import OMAReductions.R_oeis_a000330_R3

namespace OMA.R_oeis_a000330_R3_H2_R1

open OMA.S_oeis_a000330

private theorem six_mul_pyramidal (r : ℕ) (n : ℤ) :
    6 * generalizedPolygonalPyramidal r n =
      ((r : ℤ) - 2) * n ^ 3 + 3 * n ^ 2 + (5 - (r : ℤ)) * n := by
  have pair_even := Int.two_dvd_mul_add_one n
  have triple_even : (2 : ℤ) ∣ (n - 1) * n * (n + 1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right pair_even _
  have triple_three : (3 : ℤ) ∣ (n - 1) * n * (n + 1) := by
    have residues : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases residues with zero | one | two
    · have divides : (3 : ℤ) ∣ n := Int.dvd_of_emod_eq_zero zero
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right divides _) _
    · have divides : (3 : ℤ) ∣ n - 1 := Int.dvd_of_emod_eq_zero (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left divides _) _
    · have divides : (3 : ℤ) ∣ n + 1 := Int.dvd_of_emod_eq_zero (by omega)
      exact dvd_mul_of_dvd_right divides _
  have triple_six : (6 : ℤ) ∣ (n - 1) * n * (n + 1) := by omega
  have pair_six : (6 : ℤ) ∣ 3 * (n * (n + 1)) := by omega
  have numerator_six : (6 : ℤ) ∣ n * (n + 1) * (((r : ℤ) - 2) * n - ((r : ℤ) - 5)) := by
    rw [show n * (n + 1) * (((r : ℤ) - 2) * n - ((r : ℤ) - 5)) =
      ((r : ℤ) - 2) * ((n - 1) * n * (n + 1)) + 3 * (n * (n + 1)) by ring]
    exact dvd_add (dvd_mul_of_dvd_right triple_six _) pair_six
  rw [generalizedPolygonalPyramidal, mul_comm 6, Int.ediv_mul_cancel numerator_six]
  ring

private theorem square_pair (r : ℕ) (n : ℤ) :
    generalizedPolygonalPyramidal r n + generalizedPolygonalPyramidal r (-n) = n ^ 2 := by
  have cleared : 6 * (generalizedPolygonalPyramidal r n +
      generalizedPolygonalPyramidal r (-n)) = 6 * n ^ 2 := by
    linear_combination six_mul_pyramidal r n + six_mul_pyramidal r (-n)
  omega

private theorem triangle_pair (r : ℕ) (n : ℤ) :
    generalizedPolygonalPyramidal r n + generalizedPolygonalPyramidal r (-n - 1) =
      (4 - (r : ℤ)) * (n * (n + 1) / 2) := by
  have twice_triangle : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
    rw [mul_comm 2, Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)]
  have cleared : 6 * (generalizedPolygonalPyramidal r n +
      generalizedPolygonalPyramidal r (-n - 1)) =
        6 * ((4 - (r : ℤ)) * (n * (n + 1) / 2)) := by
    linear_combination six_mul_pyramidal r n + six_mul_pyramidal r (-n - 1) -
      3 * (4 - (r : ℤ)) * twice_triangle
  omega

private theorem tetrahedral_reflection (n : ℤ) :
    generalizedPolygonalPyramidal 3 (-n - 2) = -generalizedPolygonalPyramidal 3 n := by
  have cleared : 6 * generalizedPolygonalPyramidal 3 (-n - 2) =
      6 * (-generalizedPolygonalPyramidal 3 n) := by
    linear_combination six_mul_pyramidal 3 (-n - 2) + six_mul_pyramidal 3 n
  omega

private theorem tetrahedral_product (a b c : ℤ) :
    (a + b + 2) * (b + c + 2) * (c + a + 2) =
      2 * (generalizedPolygonalPyramidal 3 (a + b + c + 2) -
        (generalizedPolygonalPyramidal 3 a + generalizedPolygonalPyramidal 3 b +
          generalizedPolygonalPyramidal 3 c)) := by
  have cleared : 3 * ((a + b + 2) * (b + c + 2) * (c + a + 2)) =
      6 * (generalizedPolygonalPyramidal 3 (a + b + c + 2) -
        (generalizedPolygonalPyramidal 3 a + generalizedPolygonalPyramidal 3 b +
          generalizedPolygonalPyramidal 3 c)) := by
    linear_combination six_mul_pyramidal 3 a + six_mul_pyramidal 3 b + six_mul_pyramidal 3 c -
      six_mul_pyramidal 3 (a + b + c + 2)
  omega

private theorem pyramidal_product (r : ℕ) (a b c : ℤ) :
    let d : ℤ := (r : ℤ) - 2
    let s := a + b + c
    (d * (s - a) + 2) * (d * (s - b) + 2) * (d * (s - c) + 2) =
      2 * (d * s + 2) ^ 2 + 2 * d ^ 2 * (generalizedPolygonalPyramidal r s -
        (generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
          generalizedPolygonalPyramidal r c)) := by
  let d : ℤ := (r : ℤ) - 2
  let s := a + b + c
  change (d * (s - a) + 2) * (d * (s - b) + 2) * (d * (s - c) + 2) =
    2 * (d * s + 2) ^ 2 + 2 * d ^ 2 * (generalizedPolygonalPyramidal r s -
      (generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
        generalizedPolygonalPyramidal r c))
  have cleared : 3 * ((d * (s - a) + 2) * (d * (s - b) + 2) * (d * (s - c) + 2)) =
      3 * (2 * (d * s + 2) ^ 2 + 2 * d ^ 2 * (generalizedPolygonalPyramidal r s -
        (generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
          generalizedPolygonalPyramidal r c))) := by
    dsimp [d, s]
    linear_combination ((r : ℤ) - 2) ^ 2 * (six_mul_pyramidal r a + six_mul_pyramidal r b +
      six_mul_pyramidal r c - six_mul_pyramidal r (a + b + c))
  omega

/-- A fixed sum of the shifted indices leads to a product with prescribed sum. -/
private theorem tetrahedral_factor_iff (z : ℤ) :
    (∃ a b c : ℤ, z = generalizedPolygonalPyramidal 3 a + generalizedPolygonalPyramidal 3 b +
      generalizedPolygonalPyramidal 3 c) ↔
    ∃ s u v : ℤ, u * v * (2 * s - u - v) = 2 * (generalizedPolygonalPyramidal 3 (s - 1) - z) := by
  constructor
  · rintro ⟨a, b, c, rfl⟩
    refine ⟨a + b + c + 3, a + b + 2, b + c + 2, ?_⟩
    rw [show 2 * (a + b + c + 3) - (a + b + 2) - (b + c + 2) = c + a + 2 by ring,
        show a + b + c + 3 - 1 = a + b + c + 2 by ring]
    exact tetrahedral_product a b c
  · rintro ⟨s, u, v, product⟩
    let a := s - v - 1
    let b := u + v - s - 1
    let c := s - u - 1
    have hu : a + b + 2 = u := by dsimp [a, b]; ring
    have hv : b + c + 2 = v := by dsimp [b, c]; ring
    have hw : c + a + 2 = 2 * s - u - v := by dsimp [a, c]; ring
    have hs : a + b + c + 2 = s - 1 := by dsimp [a, b, c]; ring
    have identity := tetrahedral_product a b c
    rw [hu, hv, hw, hs, product] at identity
    exact ⟨a, b, c, by omega⟩

private theorem affine_factor_ne_zero {d : ℤ} (hd : 3 ≤ d) (x : ℤ) : d * x + 2 ≠ 0 := by
  have hd_nonneg : 0 ≤ d := by omega
  by_cases hx : 0 ≤ x
  · have := mul_nonneg hd_nonneg hx
    omega
  · have bound := mul_le_mul_of_nonneg_left (show x ≤ -1 by omega) hd_nonneg
    rw [mul_neg_one] at bound
    omega

/-- For larger polygonal orders, all three factors lie in the class 2 modulo r − 2. -/
private theorem pyramidal_factor_iff (r : ℕ) (hr : 5 ≤ r) (z : ℤ) :
    (∃ a b c : ℤ, z = generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
      generalizedPolygonalPyramidal r c) ↔
    ∃ s u v : ℤ,
      let d : ℤ := (r : ℤ) - 2
      let m := 2 * (d * s + 2) ^ 2 + 2 * d ^ 2 * (generalizedPolygonalPyramidal r s - z)
      m ≠ 0 ∧ d ∣ u - 2 ∧ d ∣ v - 2 ∧ u * v * (2 * d * s + 6 - u - v) = m := by
  let d : ℤ := (r : ℤ) - 2
  have hd : 3 ≤ d := by dsimp [d]; omega
  change (∃ a b c : ℤ, z = generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
    generalizedPolygonalPyramidal r c) ↔ ∃ s u v : ℤ,
      let m := 2 * (d * s + 2) ^ 2 + 2 * d ^ 2 * (generalizedPolygonalPyramidal r s - z)
      m ≠ 0 ∧ d ∣ u - 2 ∧ d ∣ v - 2 ∧ u * v * (2 * d * s + 6 - u - v) = m
  constructor
  · rintro ⟨a, b, c, rfl⟩
    let s := a + b + c
    let u := d * (s - a) + 2
    let v := d * (s - b) + 2
    have hw : 2 * d * s + 6 - u - v = d * (s - c) + 2 := by dsimp [s, u, v]; ring
    have product : u * v * (2 * d * s + 6 - u - v) =
        2 * (d * s + 2) ^ 2 + 2 * d ^ 2 * (generalizedPolygonalPyramidal r s -
          (generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
            generalizedPolygonalPyramidal r c)) := by
      rw [hw]
      exact pyramidal_product r a b c
    refine ⟨s, u, v, ?_, ⟨s - a, by dsimp [u]; ring⟩, ⟨s - b, by dsimp [v]; ring⟩, product⟩
    rw [← product, hw]
    exact mul_ne_zero (mul_ne_zero (affine_factor_ne_zero hd (s - a))
      (affine_factor_ne_zero hd (s - b))) (affine_factor_ne_zero hd (s - c))
  · rintro ⟨s, u, v, _, ⟨x, hx⟩, ⟨y, hy⟩, product⟩
    let a := s - x
    let b := s - y
    let c := x + y - s
    have hs : a + b + c = s := by dsimp [a, b, c]; ring
    have hu : d * (s - a) + 2 = u := by dsimp [a]; linear_combination -hx
    have hv : d * (s - b) + 2 = v := by dsimp [b]; linear_combination -hy
    have hw : d * (s - c) + 2 = 2 * d * s + 6 - u - v := by
      dsimp [c]
      linear_combination hx + hy
    have identity :
        (d * (a + b + c - a) + 2) * (d * (a + b + c - b) + 2) * (d * (a + b + c - c) + 2) =
          2 * (d * (a + b + c) + 2) ^ 2 + 2 * d ^ 2 * (generalizedPolygonalPyramidal r (a + b + c) -
            (generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
              generalizedPolygonalPyramidal r c)) := pyramidal_product r a b c
    rw [hs, hu, hv, hw, product] at identity
    have cleared : 2 * d ^ 2 * (z - (generalizedPolygonalPyramidal r a +
        generalizedPolygonalPyramidal r b + generalizedPolygonalPyramidal r c)) = 0 := by
      linear_combination -identity
    have factor_pos : 0 < 2 * d ^ 2 := by
      have : 0 < d := by omega
      positivity
    exact ⟨a, b, c, sub_eq_zero.mp ((mul_eq_zero.mp cleared).resolve_left (ne_of_gt factor_pos))⟩

private theorem of_remaining (r : ℕ) (z : ℤ)
    (remaining : (∀ a b : ℤ, z ≠ generalizedPolygonalPyramidal r a + b ^ 2 ∧
      z ≠ generalizedPolygonalPyramidal r a + (4 - (r : ℤ)) * (b * (b + 1) / 2)) →
      ∃ a b c : ℤ, z = generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
        generalizedPolygonalPyramidal r c) :
    ∃ a b c : ℤ, z = generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
      generalizedPolygonalPyramidal r c := by
  by_cases square : ∃ a b : ℤ, z = generalizedPolygonalPyramidal r a + b ^ 2
  · obtain ⟨a, b, eq⟩ := square
    exact ⟨a, b, -b, by rw [add_assoc, square_pair]; exact eq⟩
  by_cases triangle : ∃ a b : ℤ, z = generalizedPolygonalPyramidal r a +
      (4 - (r : ℤ)) * (b * (b + 1) / 2)
  · obtain ⟨a, b, eq⟩ := triangle
    exact ⟨a, b, -b - 1, by rw [add_assoc, triangle_pair]; exact eq⟩
  exact remaining (fun a b => ⟨fun h => square ⟨a, b, h⟩, fun h => triangle ⟨a, b, h⟩⟩)

/-- Positive tetrahedral targets outside the square and triangular translates. -/
def H1 : Prop := ∀ z : ℤ, 0 < z →
  (∀ a b : ℤ, z ≠ generalizedPolygonalPyramidal 3 a + b ^ 2 ∧
    z ≠ generalizedPolygonalPyramidal 3 a + b * (b + 1) / 2) →
  ∃ s u v : ℤ, u * v * (2 * s - u - v) = 2 * (generalizedPolygonalPyramidal 3 (s - 1) - z)

/-- For r ≥ 5, find a center with a factorization in the required residue class. -/
def H2 : Prop := ∀ r : ℕ, 5 ≤ r → ∀ z : ℤ,
  (∀ a b : ℤ, z ≠ generalizedPolygonalPyramidal r a + b ^ 2 ∧
    z ≠ generalizedPolygonalPyramidal r a + (4 - (r : ℤ)) * (b * (b + 1) / 2)) →
  ∃ s u v : ℤ,
    let d : ℤ := (r : ℤ) - 2
    let m := 2 * (d * s + 2) ^ 2 + 2 * d ^ 2 * (generalizedPolygonalPyramidal r s - z)
    m ≠ 0 ∧ d ∣ u - 2 ∧ d ∣ v - 2 ∧ u * v * (2 * d * s + 6 - u - v) = m

theorem main : H1 → H2 → OMA.R_oeis_a000330_R3.H2 := by
  intro tetrahedral polygonal r hr different z
  by_cases three : r = 3
  · subst r
    have positive (w : ℤ) (hw : 0 < w) : ∃ a b c : ℤ,
        w = generalizedPolygonalPyramidal 3 a + generalizedPolygonalPyramidal 3 b +
          generalizedPolygonalPyramidal 3 c :=
      of_remaining 3 w (fun h => (tetrahedral_factor_iff w).mpr (tetrahedral w hw (by
        simpa only [show (4 : ℤ) - ((3 : ℕ) : ℤ) = 1 by decide, one_mul] using h)))
    rcases lt_trichotomy z 0 with neg | zero | pos
    · obtain ⟨a, b, c, eq⟩ := positive (-z) (by omega)
      refine ⟨-a - 2, -b - 2, -c - 2, ?_⟩
      rw [tetrahedral_reflection, tetrahedral_reflection, tetrahedral_reflection]
      omega
    · exact ⟨0, 0, 0, by rw [zero]; decide⟩
    · exact positive z pos
  · have large : 5 ≤ r := by omega
    exact of_remaining r z (fun h => (pyramidal_factor_iff r large z).mpr (polygonal r large z h))

end OMA.R_oeis_a000330_R3_H2_R1
