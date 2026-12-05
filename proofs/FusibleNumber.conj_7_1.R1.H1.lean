import OMAReductions.R_FusibleNumber_conj_7_1_R1

-- Step FusibleNumber.conj_7_1.R1.H1: hypothesis H1 of reduction FusibleNumber.conj_7_1.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ (x y : ℚ), 0 < x → x < y →     FusibleNumber.IsFusible x →     FusibleNumber.IsFusible y →     (∀ z, FusibleNumber.IsFusible z → z ∉ Set.Ioo x y) →     FusibleNumber.IsFusible (2 * x + 1 - y)

/-!
If a representation of a fusible number has height `h`, one may move up by
half a mesh and, at positive height, down by a full mesh. This formalizes the
perturbation argument in Erickson, Nivasch and Xu, *Fusible numbers and Peano
Arithmetic*, Lemmas 2.8–2.9 (https://lmcs.episciences.org/9850).
Applied at two consecutive fusible numbers, these moves determine their gap.
-/
namespace FusibleReflection

open FusibleNumber OMA.R_FusibleNumber_conj_7_1_R1

private theorem grid_refine {x : ℚ} {m n : ℕ} (hmn : m ≤ n)
    (hx : ∃ a : ℤ, x * 2 ^ m = a) : ∃ a : ℤ, x * 2 ^ n = a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  obtain ⟨a, ha⟩ := hx
  refine ⟨a * 2 ^ k, ?_⟩
  rw [pow_add, ← mul_assoc, ha]
  push_cast
  rfl

private theorem grid_spacing {x y : ℚ} (n : ℕ) (hlt : x < y)
    (hx : ∃ a : ℤ, x * 2 ^ n = a)
    (hy : ∃ b : ℤ, y * 2 ^ n = b) : (1 : ℚ) / 2 ^ n ≤ y - x := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have hp : (0 : ℚ) < 2 ^ n := by positivity
  have hab : a < b := by
    have hh := mul_lt_mul_of_pos_right hlt hp
    rw [ha, hb] at hh
    exact_mod_cast hh
  apply (div_le_iff₀ hp).2
  rw [sub_mul, ha, hb]
  exact_mod_cast (show (1 : ℤ) ≤ b - a by omega)

/-- On the common dyadic grid an admissible pair is at least one mesh away
from either forbidden endpoint. This allows the taller child to be perturbed. -/
private theorem ordered_cert {a b : ℚ} {h k : ℕ} (hk : k ≤ h)
    (ha : IsFusible a) (hb : IsFusible b) (hadj : |a - b| < 1)
    (ga : ∃ i : ℤ, a * 2 ^ h = i) (gb : ∃ i : ℤ, b * 2 ^ k = i)
    (up : IsFusible (a + 1 / 2 ^ (h + 1)))
    (lo : 0 < h → IsFusible (a - 1 / 2 ^ h)) :
    ∃ n : ℕ, (∃ i : ℤ, ((a + b + 1) / 2) * 2 ^ n = i) ∧
      IsFusible (((a + b + 1) / 2) + 1 / 2 ^ (n + 1)) ∧
      (0 < n → IsFusible (((a + b + 1) / 2) - 1 / 2 ^ n)) := by
  have gb' := grid_refine hk gb
  have add_one_grid (z : ℚ) (g : ∃ i : ℤ, z * 2 ^ h = i) :
      ∃ i : ℤ, (z + 1) * 2 ^ h = i := by
    obtain ⟨i, hi⟩ := g
    refine ⟨i + 2 ^ h, ?_⟩
    push_cast
    rw [add_mul, hi, one_mul]
  obtain ⟨left, right⟩ := abs_lt.mp hadj
  have lower := grid_spacing h (show b < a + 1 by linarith) gb' (add_one_grid a ga)
  have upper := grid_spacing h (show a < b + 1 by linarith) ga (add_one_grid b gb')
  have stepPos := inv_two_pow_pos h
  refine ⟨h + 1, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := ga
    obtain ⟨j, hj⟩ := gb'
    refine ⟨i + j + (2 : ℤ) ^ h, ?_⟩
    push_cast
    rw [pow_succ, ← hi, ← hj]
    ring
  · have hadj' : |(a + 1 / 2 ^ (h + 1)) - b| < 1 := by
      rw [abs_lt, inv_two_pow_succ]
      constructor <;> linarith
    apply isFusible_of_eq (IsFusible.fuse _ _ up hb hadj')
    rw [inv_two_pow_succ (h + 1)]
    ring
  · intro _
    by_cases hz : h = 0
    · subst h
      norm_num at lower upper
      apply isFusible_of_eq ha
      norm_num
      linarith
    · by_cases valid : |(a - 1 / 2 ^ h) - b| < 1
      · apply isFusible_of_eq (IsFusible.fuse _ _ (lo (Nat.pos_of_ne_zero hz)) hb valid)
        rw [inv_two_pow_succ]
        ring
      · rw [abs_lt] at valid
        have leanRight : a - 1 / 2 ^ h - b < 1 := by linarith
        have boundary : a - 1 / 2 ^ h - b ≤ -1 := le_of_not_gt (fun hlt => valid ⟨hlt, leanRight⟩)
        apply isFusible_of_eq hb
        rw [inv_two_pow_succ]
        linarith

private theorem fusible_cert (x : ℚ) (hx : FusibleNumber.IsFusible x) :
    ∃ h : ℕ, (∃ a : ℤ, x * 2 ^ h = a) ∧ FusibleNumber.IsFusible (x + 1 / 2 ^ (h + 1)) ∧
      (0 < h → FusibleNumber.IsFusible (x - 1 / 2 ^ h)) := by
  induction hx with
  | zero =>
    refine ⟨0, ⟨0, by norm_num⟩, ?_, by omega⟩
    simpa using FusibleNumber.isFusible_one_half
  | fuse a b ha hb hd ia ib =>
    obtain ⟨h, ga, ua, la⟩ := ia
    obtain ⟨k, gb, ub, lb⟩ := ib
    rcases le_total k h with hkh | hhk
    · exact ordered_cert hkh ha hb hd ga gb ua la
    · rw [add_comm a b]
      exact ordered_cert hhk hb ha (by rwa [abs_sub_comm]) gb ga ub lb

private theorem fusible_translate {x : ℚ} (hx : IsFusible x) {z : ℚ} (hz : IsFusible z) :
    IsFusible (x + z) := by
  induction hz with
  | zero => simpa using hx
  | fuse a b _ _ hd ia ib =>
    have hh := IsFusible.fuse (x + a) (x + b) ia ib (by simpa using hd)
    convert hh using 1
    ring

/-- If `y` immediately follows `x`, the downward move from `y` lands at `x`. -/
private theorem reflected : H1 := by
  intro x y _ hlt hx hy hnone
  obtain ⟨m, hmx, hup, _⟩ := fusible_cert x hx
  obtain ⟨n, hny, _, hdown⟩ := fusible_cert y hy
  have hmn : m < n := by
    by_contra! hnm
    have hgap := grid_spacing m hlt hmx (grid_refine hnm hny)
    have hsmall : (1 : ℚ) / 2 ^ (m + 1) < 1 / 2 ^ m :=
      inv_two_pow_strictAnti (Nat.lt_succ_self m)
    have hpos := inv_two_pow_pos (m + 1)
    exact hnone _ hup ⟨by linarith, by linarith⟩
  have hgap := grid_spacing n hlt (grid_refine hmn.le hmx) hny
  have hpos := inv_two_pow_pos n
  have hd := hdown (by omega)
  have heq : y - 1 / 2 ^ n = x := by
    by_contra hne
    exact hnone _ hd ⟨by grind, by linarith⟩
  convert fusible_translate hx (isFusible_one_sub_inv_pow n) using 1
  linarith

end FusibleReflection

theorem OMA.solution : OMA.R_FusibleNumber_conj_7_1_R1.H1 :=
  FusibleReflection.reflected
