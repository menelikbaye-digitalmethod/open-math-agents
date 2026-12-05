import OMAStatements.S_oeis_a052276
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reduction `oeis-a052276.R1`: common terms of A003325 and A052276

The conjecture is that `a052276Set ∩ a003325Set` is infinite, i.e. that there are
infinitely many `m` that are both a sum of two positive cubes and of the form
`n ^ 3 ± 3`.

Two such terms are known and are checked below:

* `128 = 4 ^ 3 + 4 ^ 3 = 5 ^ 3 + 3` (the only example in the OEIS entry);
* the 2025 example derived by G. Resta from Booker and Sutherland,
  *On a question of Mordell* (arXiv:2007.01209): from
  `A ^ 3 - B ^ 3 - C ^ 3 = 3` with
  `A = 569936821221962380720`, `B = 569936821113563493509`,
  `C = 472715493453327032`, the number `A ^ 3 - 3 = B ^ 3 + C ^ 3`
  is a common term.

The reduction splits the conjecture into two independent statements:

* `H1`: the cubic surface `x ^ 3 + y ^ 3 + z ^ 3 = 3` has infinitely many
  integer points.  This is the infinitude half of the Mordell / Heath-Brown
  question on sums of three cubes for `k = 3`; only finitely many solutions are
  known (Booker and Sutherland found one in 2019), and infinitude is open.
* `H2`: every integer solution of `x ^ 3 + y ^ 3 + z ^ 3 = 3` other than
  `(1, 1, 1)` has mixed signs and yields a common term that bounds all three
  coordinates up to `n + 3`.

`H2` is proved completely below (`classify_solutions`), so the reduction turns
the conjecture into `H1`.  The converse transfer (infinitely many common terms
give infinitely many solutions) is not needed for `main`.

Credit: @hafidh561
-/

namespace OMA.R_oeis_a052276_R1

open OMA.S_oeis_a052276

private theorem cube_mod_nine (x : ℤ) :
    x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have hlo := Int.emod_nonneg x (by norm_num : (9 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 9)
  have hpow : (x % 9) ^ 3 % 9 = x ^ 3 % 9 := (Int.mod_modEq x 9).pow 3
  rw [← hpow]
  interval_cases (x % 9) <;> decide

/-- Each cube in a solution is congruent to one modulo nine. -/
theorem cube_residues {x y z : ℤ} (h : x ^ 3 + y ^ 3 + z ^ 3 = 3) :
    x ^ 3 % 9 = 1 ∧ y ^ 3 % 9 = 1 ∧ z ^ 3 % 9 = 1 := by
  have hm : (x ^ 3 + y ^ 3 + z ^ 3) % 9 = 3 := by
    rw [h]
    decide
  rw [Int.add_emod, Int.add_emod (x ^ 3) (y ^ 3) 9] at hm
  rcases cube_mod_nine x with hx | hx | hx <;>
    rcases cube_mod_nine y with hy | hy | hy <;>
    rcases cube_mod_nine z with hz | hz | hz <;>
    norm_num [hx, hy, hz] at hm
  norm_num [hx, hy, hz]

private theorem cast_natAbs_of_neg {x : ℤ} (hx : x < 0) : (x.natAbs : ℤ) = -x := by
  simpa only [Int.natAbs_neg] using Int.natAbs_of_nonneg (neg_pos.mpr hx).le

private theorem coordinate_bounds {a b c : ℕ}
    (h : a ^ 3 + b ^ 3 = c ^ 3 + 3 ∨ a ^ 3 + b ^ 3 + 3 = c ^ 3) :
    a ≤ a ^ 3 + b ^ 3 + 3 ∧ b ≤ a ^ 3 + b ^ 3 + 3 ∧ c ≤ a ^ 3 + b ^ 3 + 3 := by
  have ha := Nat.le_self_pow (by decide : 3 ≠ 0) a
  have hb := Nat.le_self_pow (by decide : 3 ≠ 0) b
  have hc := Nat.le_self_pow (by decide : 3 ≠ 0) c
  rcases h with h | h <;> omega

private theorem mixed_sign_solution {x y z : ℤ}
    (h : x ^ 3 + y ^ 3 + z ^ 3 = 3)
    (hs : (0 < x ∧ 0 < y ∧ z < 0) ∨ (x < 0 ∧ y < 0 ∧ 0 < z)) :
    ∃ n, (a052276Set n ∧ a003325Set n) ∧
      x.natAbs ≤ n + 3 ∧ y.natAbs ≤ n + 3 ∧ z.natAbs ≤ n + 3 := by
  have he : x.natAbs ^ 3 + y.natAbs ^ 3 = z.natAbs ^ 3 + 3 ∨
      x.natAbs ^ 3 + y.natAbs ^ 3 + 3 = z.natAbs ^ 3 := by
    rcases hs with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
    · left
      have he : (x.natAbs : ℤ) ^ 3 + (y.natAbs : ℤ) ^ 3 = (z.natAbs : ℤ) ^ 3 + 3 := by
        rw [Int.natAbs_of_nonneg hx.le, Int.natAbs_of_nonneg hy.le, cast_natAbs_of_neg hz]
        nlinarith only [h]
      exact_mod_cast he
    · right
      have he : (x.natAbs : ℤ) ^ 3 + (y.natAbs : ℤ) ^ 3 + 3 = (z.natAbs : ℤ) ^ 3 := by
        rw [cast_natAbs_of_neg hx, cast_natAbs_of_neg hy, Int.natAbs_of_nonneg hz.le]
        nlinarith only [h]
      exact_mod_cast he
  have hx : x ≠ 0 := by rcases hs with ⟨hx, _, _⟩ | ⟨hx, _, _⟩ <;> omega
  have hy : y ≠ 0 := by rcases hs with ⟨_, hy, _⟩ | ⟨_, hy, _⟩ <;> omega
  exact ⟨_, ⟨⟨z.natAbs, he⟩,
    ⟨x.natAbs, y.natAbs, Int.natAbs_pos.mpr hx, Int.natAbs_pos.mpr hy, rfl⟩⟩, coordinate_bounds he⟩

private theorem le_cube_of_pos {x : ℤ} (hx : 0 < x) : x ≤ x ^ 3 := by
  have h : (x.natAbs : ℤ) ≤ (x.natAbs : ℤ) ^ 3 := by
    exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) x.natAbs
  simpa only [Int.natAbs_of_nonneg hx.le] using h

private theorem cube_nonpos_of_neg {x : ℤ} (hx : x < 0) : x ^ 3 ≤ 0 := by
  simpa [pow_succ] using mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg x) hx.le


/-- Infinitely many integer points of `x ^ 3 + y ^ 3 + z ^ 3 = 3`. -/
def H1 : Prop :=
  {p : ℤ × ℤ × ℤ | p.1 ^ 3 + p.2.1 ^ 3 + p.2.2 ^ 3 = 3}.Infinite

/-- Every solution other than `(1, 1, 1)` yields a common term bounding all coordinates. -/
def H2 : Prop :=
  ∀ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = 3 →
    (x = 1 ∧ y = 1 ∧ z = 1) ∨
      ∃ n, (a052276Set n ∧ a003325Set n) ∧
        x.natAbs ≤ n + 3 ∧ y.natAbs ≤ n + 3 ∧ z.natAbs ≤ n + 3

theorem classify_solutions : H2 := by
  intro x y z h
  obtain ⟨hx, hy, hz⟩ := cube_residues h
  have hxn : x ≠ 0 := by rintro rfl; norm_num at hx
  have hyn : y ≠ 0 := by rintro rfl; norm_num at hy
  have hzn : z ≠ 0 := by rintro rfl; norm_num at hz
  have hyzx : y ^ 3 + z ^ 3 + x ^ 3 = 3 := by linarith only [h]
  have hzxy : z ^ 3 + x ^ 3 + y ^ 3 = 3 := by linarith only [h]
  rcases lt_or_gt_of_ne hxn with hx | hx <;>
    rcases lt_or_gt_of_ne hyn with hy | hy <;>
    rcases lt_or_gt_of_ne hzn with hz | hz
  · have hxc := cube_nonpos_of_neg hx
    have hyc := cube_nonpos_of_neg hy
    have hzc := cube_nonpos_of_neg hz
    omega
  · exact Or.inr (mixed_sign_solution h (Or.inr ⟨hx, hy, hz⟩))
  · obtain ⟨n, hn, hz', hx', hy'⟩ := mixed_sign_solution hzxy (Or.inr ⟨hz, hx, hy⟩)
    exact Or.inr ⟨n, hn, hx', hy', hz'⟩
  · obtain ⟨n, hn, hy', hz', hx'⟩ := mixed_sign_solution hyzx (Or.inl ⟨hy, hz, hx⟩)
    exact Or.inr ⟨n, hn, hx', hy', hz'⟩
  · obtain ⟨n, hn, hy', hz', hx'⟩ := mixed_sign_solution hyzx (Or.inr ⟨hy, hz, hx⟩)
    exact Or.inr ⟨n, hn, hx', hy', hz'⟩
  · obtain ⟨n, hn, hz', hx', hy'⟩ := mixed_sign_solution hzxy (Or.inl ⟨hz, hx, hy⟩)
    exact Or.inr ⟨n, hn, hx', hy', hz'⟩
  · exact Or.inr (mixed_sign_solution h (Or.inl ⟨hx, hy, hz⟩))
  · have hxc := le_cube_of_pos hx
    have hyc := le_cube_of_pos hy
    have hzc := le_cube_of_pos hz
    exact Or.inl (by omega)

private theorem natAbs_mem_Icc {x : ℤ} {N : ℕ} (hx : x.natAbs ≤ N) :
    x ∈ Set.Icc (-(N : ℤ)) (N : ℤ) := by
  change -(N : ℤ) ≤ x ∧ x ≤ (N : ℤ)
  have hcast : (x.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hx
  by_cases hs : 0 ≤ x
  · rw [Int.natAbs_of_nonneg hs] at hcast
    omega
  · rw [cast_natAbs_of_neg (lt_of_not_ge hs)] at hcast
    omega


/-- `128 = 4 ^ 3 + 4 ^ 3 = 5 ^ 3 + 3` is a common term. -/
theorem term_128 : a052276Set 128 ∧ a003325Set 128 := by
  constructor
  · exact ⟨5, Or.inl (by norm_num)⟩
  · exact ⟨4, 4, by norm_num, by norm_num, by norm_num⟩

/-- Resta's 2025 common term, from the Booker--Sutherland solution of `x ^ 3 + y ^ 3 + z ^ 3 = 3`. -/
theorem term_booker_sutherland :
    a052276Set (569936821221962380720 ^ 3 - 3) ∧
      a003325Set (569936821221962380720 ^ 3 - 3) := by
  constructor
  · refine ⟨569936821221962380720, Or.inr ?_⟩
    rw [Nat.sub_add_cancel (by norm_num : (3 : ℕ) ≤ 569936821221962380720 ^ 3)]
  · exact ⟨569936821113563493509, 472715493453327032, by norm_num, by norm_num, by norm_num⟩

/-- A finite set of common terms would put all integer solutions in a finite box. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a052276.main := by
  intro hinf transfer hfinite
  obtain ⟨N, hN⟩ := hfinite.bddAbove
  let box := Set.Icc (-((N + 3 : ℕ) : ℤ)) ((N + 3 : ℕ) : ℤ)
  have hbox : box.Finite := Set.finite_Icc _ _
  apply hinf ((hbox.prod (hbox.prod hbox)).subset ?_)
  rintro ⟨x, y, z⟩ (h : x ^ 3 + y ^ 3 + z ^ 3 = 3)
  change x ∈ box ∧ y ∈ box ∧ z ∈ box
  rcases transfer x y z h with ⟨rfl, rfl, rfl⟩ | ⟨n, ⟨hA, hB⟩, hx, hy, hz⟩
  · have hone : (1 : ℤ).natAbs ≤ N + 3 := by norm_num
    exact ⟨natAbs_mem_Icc hone, natAbs_mem_Icc hone, natAbs_mem_Icc hone⟩
  · have hb : n + 3 ≤ N + 3 := Nat.add_le_add_right (hN ⟨hA, hB⟩) 3
    exact ⟨natAbs_mem_Icc (hx.trans hb), natAbs_mem_Icc (hy.trans hb),
      natAbs_mem_Icc (hz.trans hb)⟩

end OMA.R_oeis_a052276_R1
