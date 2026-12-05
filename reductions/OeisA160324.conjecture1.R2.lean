import FormalConjectures.OEIS.«160324»

-- Credit: @perturbedmuffin

/-!
The signed representation problem is the completed-square form
24x²+(6y−1)²+3(4z−1)²=24n+4. Separate signed existence, as in Sun's
Theorem 1.7(i), from the distribution of representations in the quadrant
where both polygonal indices are nonnegative.
-/

namespace OMA.R_OeisA160324_conjecture1_R2

open OeisA160324 (a polygonalNumber hexagonal)

private def signedRepresentations (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  let box := Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2)
  ((Finset.Icc 0 ((n : ℤ) + 2)).product (box.product box)).filter fun xyz =>
    24 * xyz.1 ^ 2 + (6 * xyz.2.1 - 1) ^ 2 + 3 * (4 * xyz.2.2 - 1) ^ 2 =
      24 * (n : ℤ) + 4

private def nonnegativeRepresentations (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (signedRepresentations n).filter fun xyz => 0 ≤ xyz.2.1 ∧ 0 ≤ xyz.2.2

private def sideSign (u : ℤ) : ℤ := if 0 ≤ u then 1 else -1

private def pentagonalMoment (n : ℕ) : ℤ :=
  ∑ xyz ∈ signedRepresentations n, sideSign xyz.2.1

private def hexagonalMoment (n : ℕ) : ℤ :=
  ∑ xyz ∈ signedRepresentations n, sideSign xyz.2.2

private def mixedMoment (n : ℕ) : ℤ :=
  ∑ xyz ∈ signedRepresentations n, sideSign xyz.2.1 * sideSign xyz.2.2

private theorem quadrant_count (n : ℕ) :
    4 * ((nonnegativeRepresentations n).card : ℤ) =
      ((signedRepresentations n).card : ℤ) + pentagonalMoment n + hexagonalMoment n +
        mixedMoment n := by
  calc
    _ = ∑ xyz ∈ signedRepresentations n, if 0 ≤ xyz.2.1 ∧ 0 ≤ xyz.2.2 then (4 : ℤ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl
    _ = ∑ xyz ∈ signedRepresentations n,
        (1 + sideSign xyz.2.1 + sideSign xyz.2.2 + sideSign xyz.2.1 * sideSign xyz.2.2) := by
      apply Finset.sum_congr rfl
      intro xyz _
      unfold sideSign
      split_ifs <;> omega
    _ = _ := by
      simp [Finset.sum_add_distrib, pentagonalMoment, hexagonalMoment, mixedMoment]

private theorem polygonal_identity (k t : ℕ) :
    2 * (polygonalNumber k t : ℤ) =
      ((k - 2 : ℕ) : ℤ) * (t : ℤ) * ((t : ℤ) - 1) + 2 * (t : ℤ) := by
  have hd : 2 * (t * (t - 1) / 2) = t * (t - 1) :=
    Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one t)
  have hd' : 2 * ((t * (t - 1) / 2 : ℕ) : ℤ) = ((t * (t - 1) : ℕ) : ℤ) := by
    exact_mod_cast hd
  have hprod : ((t * (t - 1) : ℕ) : ℤ) = (t : ℤ) * ((t : ℤ) - 1) := by
    cases t with
    | zero => norm_num
    | succ t =>
      push_cast [Nat.cast_sub (Nat.succ_pos t)]
      ring
  calc
    _ = ((k - 2 : ℕ) : ℤ) * (2 * ((t * (t - 1) / 2 : ℕ) : ℤ)) + 2 * (t : ℤ) := by
      simp only [polygonalNumber, Nat.cast_add, Nat.cast_mul]
      ring
    _ = _ := by rw [hd', hprod]; ring

private theorem pentagonal_bound (t : ℕ) : t ^ 2 ≤ OeisA160324.pentagonal t := by
  have ht : (t : ℤ) ≤ (t : ℤ) ^ 2 := by
    exact_mod_cast (by simpa [pow_two] using Nat.le_mul_self t : t ≤ t ^ 2)
  have hp := polygonal_identity 5 t
  change 2 * (OeisA160324.pentagonal t : ℤ) = 3 * (t : ℤ) * ((t : ℤ) - 1) + 2 * (t : ℤ) at hp
  exact_mod_cast (show (t : ℤ) ^ 2 ≤ (OeisA160324.pentagonal t : ℤ) by nlinarith)

private theorem hexagonal_bound (t : ℕ) : t ^ 2 ≤ hexagonal t := by
  have ht : (t : ℤ) ≤ (t : ℤ) ^ 2 := by
    exact_mod_cast (by simpa [pow_two] using Nat.le_mul_self t : t ≤ t ^ 2)
  have hp := polygonal_identity 6 t
  change 2 * (hexagonal t : ℤ) = 4 * (t : ℤ) * ((t : ℤ) - 1) + 2 * (t : ℤ) at hp
  exact_mod_cast (show (t : ℤ) ^ 2 ≤ (hexagonal t : ℤ) by nlinarith)

private theorem of_quadrant {n : ℕ} {x y z : ℤ}
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hf : 24 * x ^ 2 + (6 * y - 1) ^ 2 + 3 * (4 * z - 1) ^ 2 = 24 * (n : ℤ) + 4) :
    0 < a n := by
  let X := x.natAbs
  let Y := y.toNat
  let Z := z.toNat
  have hY : (Y : ℤ) = y := Int.toNat_of_nonneg hy
  have hZ : (Z : ℤ) = z := Int.toNat_of_nonneg hz
  have hX : (X : ℤ) ^ 2 = x ^ 2 := by
    change ((x.natAbs : ℕ) : ℤ) ^ 2 = x ^ 2
    rw [Int.natCast_natAbs, sq_abs]
  have hp := polygonal_identity 5 Y
  have hh := polygonal_identity 6 Z
  change 2 * (OeisA160324.pentagonal Y : ℤ) = 3 * (Y : ℤ) * ((Y : ℤ) - 1) + 2 * (Y : ℤ) at hp
  change 2 * (hexagonal Z : ℤ) = 4 * (Z : ℤ) * ((Z : ℤ) - 1) + 2 * (Z : ℤ) at hh
  rw [hY] at hp
  rw [hZ] at hh
  have hval : X ^ 2 + OeisA160324.pentagonal Y + hexagonal Z = n := by
    exact_mod_cast (show (X : ℤ) ^ 2 + (OeisA160324.pentagonal Y : ℤ) + (hexagonal Z : ℤ) = (n : ℤ) by
      rw [hX]
      nlinarith only [hf, hp, hh])
  have hxle : X ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hyle : Y ≤ n.sqrt := Nat.le_sqrt'.mpr ((pentagonal_bound Y).trans (by omega))
  have hzle : Z ≤ n.sqrt := Nat.le_sqrt'.mpr ((hexagonal_bound Z).trans (by omega))
  unfold a
  dsimp only
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨X, Finset.mem_range.mpr (by omega), ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨Y, Finset.mem_range.mpr (by omega), ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨Z, Finset.mem_range.mpr (by omega), ?_⟩
  simp [hval]

/-- Sun's published verification range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 1000000 → 0 < OeisA160324.a n

/-- Signed representations exist in the bounded completed-square box. -/
def H2 : Prop := ∀ n : ℕ, 1000000 < n → (signedRepresentations n).Nonempty

/-- Both marginal sign discrepancies are at most one quarter of the total. -/
def H3 : Prop := ∀ n : ℕ, 1000000 < n →
  4 * |pentagonalMoment n| ≤ (signedRepresentations n).card ∧
  4 * |hexagonalMoment n| ≤ (signedRepresentations n).card

/-- The mixed sign discrepancy is at most one quarter of the total. -/
def H4 : Prop := ∀ n : ℕ, 1000000 < n →
  4 * |mixedMoment n| ≤ (signedRepresentations n).card

theorem main : H1 → H2 → H3 → H4 → type_of% @OeisA160324.conjecture1 := by
  intro initial signed marginals mixed n
  by_cases hsmall : n ≤ 1000000
  · exact initial n hsmall
  have hlarge : 1000000 < n := by omega
  have htotal := Finset.card_pos.mpr (signed n hlarge)
  obtain ⟨hyBound, hzBound⟩ := marginals n hlarge
  have hmixBound := mixed n hlarge
  have good : (nonnegativeRepresentations n).Nonempty := by
    apply Finset.card_pos.mp
    have hpositive : (0 : ℤ) < (signedRepresentations n).card := by exact_mod_cast htotal
    have hcount := quadrant_count n
    exact_mod_cast (show (0 : ℤ) < (nonnegativeRepresentations n).card from by
      linarith only [hpositive, hcount, hyBound, hzBound, hmixBound,
        neg_abs_le (pentagonalMoment n), neg_abs_le (hexagonalMoment n), neg_abs_le (mixedMoment n)])
  obtain ⟨⟨x, y, z⟩, hxyz⟩ := good
  obtain ⟨hS, hy, hz⟩ := Finset.mem_filter.mp hxyz
  have hform := (Finset.mem_filter.mp hS).2
  exact of_quadrant hy hz hform

end OMA.R_OeisA160324_conjecture1_R2
