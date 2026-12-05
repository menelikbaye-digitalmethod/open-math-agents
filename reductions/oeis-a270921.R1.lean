import OMAStatements.S_oeis_a270921

-- Reduction oeis-a270921.R1 of A270921
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a270921_R1

open Finset
open scoped BigOperators
open OMA.S_oeis_a270921

/-- The positive representation count of the discriminant -120 form in the
residue class used by the problem. The divisor sum counts twice this number. -/
def H1 : Prop :=
  ∀ N : ℕ, N % 120 = 43 →
    (∑ d ∈ N.divisors, jacobiSym (-120) d) =
      2 * (Set.ncard {t : ℤ × ℤ | 0 < t.1 ∧ 0 < t.2 ∧
        3 * t.1 ^ 2 + 10 * t.2 ^ 2 = (N : ℤ)} : ℤ)

/-- A finite check through the largest listed exception, using divisor sums. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 20087 →
    (if n ∈ ({0, 5, 6, 12, 13, 14, 112, 193, 194, 200, 242, 333, 345, 376, 492, 528,
        550, 551, 613, 797, 1178, 1195, 1222, 1663, 3380, 3635, 6508, 8755, 9132,
        12434, 20087} : Finset ℕ) then (2 : ℤ) else 4) ≤
      ∑ z ∈ (range (n + 1)).filter (fun z ↦ z ^ 4 ≤ n),
        ∑ d ∈ (120 * (n + z ^ 4) + 43).divisors, jacobiSym (-120) d

/-- Beyond the finite range the combined character sum has at least two
contributions from positive representations, counted with multiplicity. -/
def H3 : Prop :=
  ∀ n : ℕ, 20087 < n →
    (4 : ℤ) ≤ ∑ z ∈ (range (n + 1)).filter (fun z ↦ z ^ 4 ≤ n),
      ∑ d ∈ (120 * (n + z ^ 4) + 43).divisors, jacobiSym (-120) d

lemma polygonal_square_pair (n z : ℕ) (x y : ℤ) (hz : z^4 ≤ n) :
    P n x y z ↔ 3 * |10*y+1|^2 + 10 * |6*x+2|^2 = (120 * (n+z^4) + 43 : ℕ) := by
  have hy : (y * (5*y+1)) % 2 = 0 := by
    have hs := (Int.mod_modEq y 2).mul (((Int.mod_modEq y 2).mul_left 5).add_right 1)
    have hh := hs.eq
    have hyl := Int.emod_nonneg y (by decide : (2 : ℤ) ≠ 0)
    have hyu := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 2)
    interval_cases hr : y % 2 <;> norm_num [hr] at hh <;> omega
  have hdiv : 2 * (y * (5*y+1) / 2) = y * (5*y+1) := by omega
  rw [P, and_iff_right hz, sq_abs, sq_abs]
  push_cast
  constructor <;> intro h <;> nlinarith only [hdiv, h]

lemma square_pair_residues {v w m : ℤ} (h : 3*v^2+10*w^2 = 120*m+43) :
    (v % 10 = 1 ∨ v % 10 = 9) ∧ (w % 6 = 2 ∨ w % 6 = 4) := by
  have residues (d : ℤ) : (3*(v%d)^2+10*(w%d)^2)%d = (120*m+43)%d := by
    rw [← h]
    exact (((Int.mod_modEq v d).pow 2).mul_left 3 |>.add
      (((Int.mod_modEq w d).pow 2).mul_left 10)).eq
  have hpar : v % 2 = 1 ∧ w % 2 = 0 := by
    have h4 := residues 4
    have h4' : (3*(v%4)^2+10*(w%4)^2)%4 = 3 := by omega
    have hv0 := Int.emod_nonneg v (by decide : (4 : ℤ) ≠ 0)
    have hw0 := Int.emod_nonneg w (by decide : (4 : ℤ) ≠ 0)
    have hv4 := Int.emod_lt_of_pos v (by decide : (0 : ℤ) < 4)
    have hw4 := Int.emod_lt_of_pos w (by decide : (0 : ℤ) < 4)
    interval_cases hv : v % 4 <;> interval_cases hw : w % 4 <;>
      norm_num [hv, hw] at h4' <;> omega
  have hv5 : v % 5 = 1 ∨ v % 5 = 4 := by
    have h5 := residues 5
    have h5' : (3*(v%5)^2)%5 = 3 := by omega
    have hv0 := Int.emod_nonneg v (by decide : (5 : ℤ) ≠ 0)
    have hv5 := Int.emod_lt_of_pos v (by decide : (0 : ℤ) < 5)
    interval_cases hv : v % 5 <;> norm_num [hv] at h5' <;> omega
  have hw3 : w % 3 = 1 ∨ w % 3 = 2 := by
    have h3 := residues 3
    have h3' : (10*(w%3)^2)%3 = 1 := by omega
    have hw0 := Int.emod_nonneg w (by decide : (3 : ℤ) ≠ 0)
    have hw3 := Int.emod_lt_of_pos w (by decide : (0 : ℤ) < 3)
    interval_cases hw : w % 3 <;> norm_num [hw] at h3' <;> omega
  omega

lemma pair_count (n z : ℕ) (hz : z^4 ≤ n) :
    Set.ncard {t : ℤ × ℤ | P n t.1 t.2 z} =
      Set.ncard {t : ℤ × ℤ | 0 < t.1 ∧ 0 < t.2 ∧
        3*t.1^2+10*t.2^2 = (120*(n+z^4)+43 : ℕ)} := by
  let f (t : ℤ × ℤ) : ℤ × ℤ := (|10*t.2+1|, |6*t.1+2|)
  apply Set.BijOn.ncard_eq (f := f)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x,y⟩ hxy
    change P n x y z at hxy
    change 0 < |10*y+1| ∧ 0 < |6*x+2| ∧ _
    exact ⟨abs_pos.mpr (by omega), abs_pos.mpr (by omega),
      (polygonal_square_pair n z x y hz).mp hxy⟩
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ he
    have hv : |10*y+1| = |10*y'+1| := congrArg Prod.fst he
    have hw : |6*x+2| = |6*x'+2| := congrArg Prod.snd he
    rcases abs_eq_abs.mp hv with hv | hv <;> rcases abs_eq_abs.mp hw with hw | hw <;>
      ext <;> dsimp <;> omega
  · rintro ⟨v,w⟩ hvw
    change 0 < v ∧ 0 < w ∧ 3*v^2+10*w^2 = (120*(n+z^4)+43 : ℕ) at hvw
    obtain ⟨hv, hw, he⟩ := hvw
    have hs := he
    push_cast at hs
    obtain ⟨hy6, hx6⟩ := square_pair_residues hs
    have hx : ∃ x : ℤ, |6*x+2| = w := by
      rcases hx6 with h | h
      · exact ⟨w/6, by rw [show 6*(w/6)+2 = w by omega, abs_of_pos hw]⟩
      · exact ⟨(-w)/6, by rw [show 6*((-w)/6)+2 = -w by omega, abs_neg, abs_of_pos hw]⟩
    have hy : ∃ y : ℤ, |10*y+1| = v := by
      rcases hy6 with h | h
      · exact ⟨v/10, by rw [show 10*(v/10)+1 = v by omega, abs_of_pos hv]⟩
      · exact ⟨(-v)/10, by rw [show 10*((-v)/10)+1 = -v by omega, abs_neg, abs_of_pos hv]⟩
    obtain ⟨x, hx⟩ := hx
    obtain ⟨y, hy⟩ := hy
    refine ⟨(x,y), (polygonal_square_pair n z x y hz).mpr ?_, Prod.ext hy hx⟩
    rwa [hy, hx]

lemma x_abs_le (x : ℤ) : |x| ≤ x * (3 * x + 2) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    nlinarith [sq_nonneg x]
  · have hx' : x + 1 ≤ 0 := by omega
    rw [abs_of_nonpos (by omega)]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show x ≤ 0 by omega) hx']

lemma y_abs_le (y : ℤ) : |y| ≤ y * (5 * y + 1) / 2 := by
  rw [Int.le_ediv_iff_mul_le (by norm_num : (0 : ℤ) < 2)]
  by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hy]
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hy' : 0 ≤ y - 1 := by omega
      nlinarith [mul_nonneg hy hy']
  · have hy' : y + 1 ≤ 0 := by omega
    rw [abs_of_nonpos (by omega)]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show y ≤ 0 by omega) hy']

lemma polynomial_fiber_finite (n z : ℕ) :
    Set.Finite {t : ℤ × ℤ | P n t.1 t.2 z} := by
  let b : ℤ := (n : ℤ) + (z : ℤ) ^ 4
  refine (Set.finite_Icc (-b, -b) (b, b)).subset ?_
  rintro ⟨x, y⟩ ⟨_, h⟩
  change x * (3 * x + 2) + y * (5 * y + 1) / 2 - (z : ℤ) ^ 4 = (n : ℤ) at h
  have hx := x_abs_le x
  have hy := y_abs_le y
  have hx0 := abs_nonneg x
  have hy0 := abs_nonneg y
  change (-b, -b) ≤ (x, y) ∧ (x, y) ≤ (b, b)
  have hxb : |x| ≤ b := by dsimp [b]; omega
  have hyb : |y| ≤ b := by dsimp [b]; omega
  exact ⟨⟨(abs_le.mp hxb).1, (abs_le.mp hyb).1⟩, ⟨(abs_le.mp hxb).2, (abs_le.mp hyb).2⟩⟩

lemma count_as_sum (n : ℕ) :
    a n = ∑ z ∈ (Finset.range (n + 1)).filter (fun z => z ^ 4 ≤ n),
      (Set.ncard {t : ℤ × ℤ | P n t.1 t.2 z}) := by
  let Z := (Finset.range (n + 1)).filter (fun z => z ^ 4 ≤ n)
  let F (z : ↥Z) : Set (ℤ × ℤ) := {t | P n t.1 t.2 z}
  let _ (z : ↥Z) : Finite ↥(F z) := (polynomial_fiber_finite n z).to_subtype
  have e : {t : ℤ × ℤ × ℕ | P n t.1 t.2.1 t.2.2} ≃ Sigma (fun z : ↥Z => ↥(F z)) := {
    toFun := fun ⟨⟨x, y, z⟩, h⟩ =>
      ⟨⟨z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        have hz : z ≤ z ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) z
        have hn : z ^ 4 ≤ n := h.1
        omega), h.1⟩⟩, ⟨(x, y), h⟩⟩
    invFun := fun ⟨z, ⟨⟨x, y⟩, h⟩⟩ => ⟨(x, y, z), h⟩
    left_inv := by rintro ⟨⟨x, y, z⟩, h⟩; rfl
    right_inv := by rintro ⟨⟨z, hz⟩, ⟨⟨x, y⟩, h⟩⟩; rfl
  }
  unfold a
  change Nat.card _ = _
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_coe_sort Z (fun z => Set.ncard {t : ℤ × ℤ | P n t.1 t.2 z})

lemma divisor_sum_eq_twice_count (hForm : H1) (n : ℕ) :
    (∑ z ∈ (range (n + 1)).filter (fun z ↦ z ^ 4 ≤ n),
      ∑ d ∈ (120 * (n + z ^ 4) + 43).divisors, jacobiSym (-120) d) = 2 * (a n : ℤ) := by
  calc
    _ = ∑ z ∈ (range (n + 1)).filter (fun z ↦ z ^ 4 ≤ n),
        2 * (Set.ncard {t : ℤ × ℤ | P n t.1 t.2 z} : ℤ) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [pair_count n z (Finset.mem_filter.mp hz).2]
      exact hForm _ (by omega)
    _ = _ := by rw [← Finset.mul_sum, ← Nat.cast_sum, ← count_as_sum]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a270921.main := by
  intro hForm hSmall hLarge n
  have hcount := divisor_sum_eq_twice_count hForm n
  by_cases hn : n ≤ 20087
  · have hs := hSmall n hn
    rw [hcount] at hs
    split at hs
    · exact ⟨fun _ ↦ by omega, fun _ ↦ by assumption⟩
    · exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  · have hs := hLarge n (by omega)
    rw [hcount] at hs
    exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩

end OMA.R_oeis_a270921_R1
