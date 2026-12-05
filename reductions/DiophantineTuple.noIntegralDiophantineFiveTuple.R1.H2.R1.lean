import OMAReductions.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1

-- Reduction DiophantineTuple.noIntegralDiophantineFiveTuple.R1.H2.R1
-- of step DiophantineTuple.noIntegralDiophantineFiveTuple.R1.H2
-- Credit: @galkatz373 (building on the Euler-vs-non-Euler split idea in note #110257 by @steveDOTdigital)

/-!
# Euler–Jones gap bounds, mod-4/mod-3 density constraints, and 3-way structural split for irregular Diophantine 5-tuples

Given a hypothetical integral Diophantine 5-tuple `0 < a < b < c < d < e` with
`d ≠ regularExtension a b c`:
1. **Euler–Jones lower bounds on all adjacent triples:** writing `a * b + 1 = r ^ 2`,
   `a * c + 1 = s ^ 2`, `b * c + 1 = t ^ 2`, `c * d + 1 = z ^ 2` (`0 < r, s, t, z`),
   we prove `a + b + 2 * r ≤ c` (forcing `3 ≤ b`, `8 ≤ c`), `b + c + 2 * t ≤ d`, and
   `c + d + 2 * z ≤ e`.
2. **Mod-4/mod-8 and mod-3 density constraints:** from `x * y % 4 ∈ {0, 3}`,
   `2 ∣ x → 8 ∣ x * y`, and `x * y % 3 ∈ {0, 2}` for every pair `x ≠ y`, at least **3** of the
   five elements `{a, b, c, d, e}` are divisible by `4`, and at least **3** are divisible by `3`.
3. **Three-way structural split:**
   - `H1` (**Euler base triple**, `c = a + b + 2 * r`): `d ≠ 4 * r * (a + r) * (b + r)`,
     `b + c + 2 * (b + r) ≤ d`, `c + d + 2 * z ≤ e`, plus the mod-4 and mod-3 count bounds.
   - `H2` (**Non-Euler base triple, bounded irregular `d`**): `a + b + 2 * r < c`, carrying the
     strictly smaller positive regular twin `0 < d_minus < c` forming an integral Diophantine
     4-tuple `{d_minus, a, b, c}`, with `d < a + b + c + 2 * a * b * c + 2 * r * s * t` and
     `c + d + 2 * z ≤ e`.
   - `H3` (**Non-Euler base triple, large irregular `d`**): `a + b + 2 * r < c`, carrying
     `0 < d_minus < c`, with `a + b + c + 2 * a * b * c + 2 * r * s * t < d` and
     `c + d + 2 * z ≤ e`.
-/

namespace OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H2_R1

open DiophantineTuple

private theorem extract_sqrt {x y : ℕ} (h : IsSquare (x * y + 1)) :
    ∃ r : ℕ, 0 < r ∧ x * y + 1 = r ^ 2 := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, ?_, by rw [sq]; exact hr⟩
  by_contra h0
  have hr0 : r = 0 := by omega
  rw [hr0, mul_zero] at hr
  omega

private theorem euler_jones_bound {a b c r s t : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    s * t < c * r ∧ a + b + 2 * r ≤ c := by
  have hr_pos : 0 < r := by nlinarith only [ha, hab, hr]
  have ha_lt_2r : a < 2 * r := by nlinarith only [ha, hab, hr]
  have hid : ((s * t : ℕ) : ℤ) ^ 2 - ((c * r : ℕ) : ℤ) ^ 2 =
      ((a : ℤ) + (b : ℤ) - (c : ℤ)) * (c : ℤ) + 1 := by
    have hrz : (a : ℤ) * (b : ℤ) + 1 = (r : ℤ) ^ 2 := by exact_mod_cast hr
    have hsz : (a : ℤ) * (c : ℤ) + 1 = (s : ℤ) ^ 2 := by exact_mod_cast hs
    have htz : (b : ℤ) * (c : ℤ) + 1 = (t : ℤ) ^ 2 := by exact_mod_cast ht
    push_cast
    nlinarith only [hrz, hsz, htz]
  have hst_lt : s * t < c * r := by
    by_contra hge
    by_cases heq : s * t = c * r
    · have h0 : ((a : ℤ) + (b : ℤ) - (c : ℤ)) * (c : ℤ) + 1 = 0 := by
        rw [← hid, heq]; ring
      have hc1 : (c : ℤ) ∣ 1 := ⟨(c : ℤ) - (a : ℤ) - (b : ℤ), by linarith only [h0]⟩
      have hc_le1 : c ≤ 1 := by
        have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hc1
        omega
      omega
    · have hge1 : (c : ℤ) * (r : ℤ) + 1 ≤ (s : ℤ) * (t : ℤ) := by
        have : c * r + 1 ≤ s * t := by omega
        exact_mod_cast this
      have hsq : 2 * (c : ℤ) * (r : ℤ) + 1 ≤ ((a : ℤ) + (b : ℤ) - (c : ℤ)) * (c : ℤ) + 1 := by
        have hcr_nn : (0 : ℤ) ≤ (c : ℤ) * (r : ℤ) := by positivity
        push_cast at hid
        nlinarith only [hid, hge1, hcr_nn]
      have hc_pos : (0 : ℤ) < (c : ℤ) := by exact_mod_cast (by omega : 0 < c)
      have hlin : 2 * (r : ℤ) ≤ (a : ℤ) + (b : ℤ) - (c : ℤ) := by
        nlinarith only [hsq, hc_pos]
      omega
  have hst_le1 : ((s * t : ℕ) : ℤ) ≤ ((c * r : ℕ) : ℤ) - 1 := by
    have : s * t + 1 ≤ c * r := by omega
    have h' : ((s * t + 1 : ℕ) : ℤ) ≤ ((c * r : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h' ⊢
    omega
  have hst_nn : (0 : ℤ) ≤ ((s * t : ℕ) : ℤ) := by positivity
  have hcr_pos : (1 : ℤ) ≤ ((c * r : ℕ) : ℤ) := by
    have : 1 ≤ c * r := Nat.mul_pos (by omega) hr_pos
    exact_mod_cast this
  have hsq_le : ((s * t : ℕ) : ℤ) ^ 2 ≤ (((c * r : ℕ) : ℤ) - 1) ^ 2 := by
    nlinarith only [hst_le1, hst_nn, hcr_pos]
  have hbound : ((a : ℤ) + (b : ℤ) - (c : ℤ)) * (c : ℤ) + 1 ≤ -2 * (c : ℤ) * (r : ℤ) + 1 := by
    push_cast at hsq_le hid
    nlinarith only [hid, hsq_le]
  have hc_pos : (0 : ℤ) < (c : ℤ) := by exact_mod_cast (by omega : 0 < c)
  have hres : (a : ℤ) + (b : ℤ) + 2 * (r : ℤ) ≤ (c : ℤ) := by
    nlinarith only [hbound, hc_pos]
  exact ⟨hst_lt, by omega⟩

private theorem regularExtension_formula {a b c r s t : ℕ}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    regularExtension a b c = a + b + c + 2 * a * b * c + 2 * r * s * t := by
  unfold regularExtension
  have hprod : (a * b + 1) * (a * c + 1) * (b * c + 1) = (r * s * t) * (r * s * t) := by
    rw [hr, hs, ht]; ring
  rw [hprod, Nat.sqrt_eq]
  ring

private theorem mod_four_of_pair {x y : ℕ} (h : IsSquare (x * y + 1)) :
    (x * y) % 4 = 0 ∨ (x * y) % 4 = 3 := by
  obtain ⟨r, hr⟩ := h
  have hrm : (r * r) % 4 = 0 ∨ (r * r) % 4 = 1 := by
    have : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
    rcases this with h0 | h1 | h2 | h3
    · left; rw [Nat.mul_mod, h0]
    · right; rw [Nat.mul_mod, h1]
    · left; rw [Nat.mul_mod, h2]
    · right; rw [Nat.mul_mod, h3]
  omega

private theorem eight_dvd_of_even_pair {x y : ℕ} (h : IsSquare (x * y + 1)) (hx : x % 2 = 0) :
    (x * y) % 8 = 0 := by
  obtain ⟨r, hr⟩ := h
  have hrodd : r % 2 = 1 := by
    have hxy2 : (x * y) % 2 = 0 := by rw [Nat.mul_mod, hx]; norm_num
    have hr2 : (r * r) % 2 = 1 := by omega
    have : r % 2 = 0 ∨ r % 2 = 1 := by omega
    rcases this with h0 | h1
    · rw [Nat.mul_mod, h0] at hr2; norm_num at hr2
    · exact h1
  have hr8 : (r * r) % 8 = 1 := by
    have : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
    rcases this with h1 | h3 | h5 | h7
    · rw [Nat.mul_mod, h1]
    · rw [Nat.mul_mod, h3]
    · rw [Nat.mul_mod, h5]
    · rw [Nat.mul_mod, h7]
  omega

private theorem mod_four_incompat {x y : ℕ} (h : IsSquare (x * y + 1)) :
    (x % 4 = 1 → y % 4 ≠ 1 ∧ y % 4 ≠ 2) ∧
    (x % 4 = 3 → y % 4 ≠ 3 ∧ y % 4 ≠ 2) ∧
    (x % 4 = 2 → y % 4 = 0) := by
  have hm4 := mod_four_of_pair h
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    constructor <;> intro hy <;> (rw [Nat.mul_mod, hx, hy] at hm4; norm_num at hm4)
  · intro hx
    constructor <;> intro hy <;> (rw [Nat.mul_mod, hx, hy] at hm4; norm_num at hm4)
  · intro hx
    have h8 := eight_dvd_of_even_pair h (by omega)
    have hx8 : x % 8 = 2 ∨ x % 8 = 6 := by omega
    rcases hx8 with h2 | h6
    · have : y % 8 = 0 ∨ y % 8 = 1 ∨ y % 8 = 2 ∨ y % 8 = 3 ∨
          y % 8 = 4 ∨ y % 8 = 5 ∨ y % 8 = 6 ∨ y % 8 = 7 := by omega
      rcases this with h0 | h1 | h2' | h3 | h4 | h5 | h6' | h7
      · omega
      · rw [Nat.mul_mod, h2, h1] at h8; norm_num at h8
      · rw [Nat.mul_mod, h2, h2'] at h8; norm_num at h8
      · rw [Nat.mul_mod, h2, h3] at h8; norm_num at h8
      · omega
      · rw [Nat.mul_mod, h2, h5] at h8; norm_num at h8
      · rw [Nat.mul_mod, h2, h6'] at h8; norm_num at h8
      · rw [Nat.mul_mod, h2, h7] at h8; norm_num at h8
    · have : y % 8 = 0 ∨ y % 8 = 1 ∨ y % 8 = 2 ∨ y % 8 = 3 ∨
          y % 8 = 4 ∨ y % 8 = 5 ∨ y % 8 = 6 ∨ y % 8 = 7 := by omega
      rcases this with h0 | h1 | h2' | h3 | h4 | h5 | h6' | h7
      · omega
      · rw [Nat.mul_mod, h6, h1] at h8; norm_num at h8
      · rw [Nat.mul_mod, h6, h2'] at h8; norm_num at h8
      · rw [Nat.mul_mod, h6, h3] at h8; norm_num at h8
      · omega
      · rw [Nat.mul_mod, h6, h5] at h8; norm_num at h8
      · rw [Nat.mul_mod, h6, h6'] at h8; norm_num at h8
      · rw [Nat.mul_mod, h6, h7] at h8; norm_num at h8

private theorem mod_three_incompat {x y : ℕ} (h : IsSquare (x * y + 1)) :
    (x % 3 = 1 → y % 3 ≠ 1) ∧ (x % 3 = 2 → y % 3 ≠ 2) := by
  obtain ⟨r, hr⟩ := h
  have hrm : (r * r) % 3 = 0 ∨ (r * r) % 3 = 1 := by
    have : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases this with h0 | h1 | h2
    · left; rw [Nat.mul_mod, h0]
    · right; rw [Nat.mul_mod, h1]
    · right; rw [Nat.mul_mod, h2]
  have hxy : (x * y) % 3 ≠ 1 := by omega
  constructor
  · intro hx hy; rw [Nat.mul_mod, hx, hy] at hxy; exact hxy rfl
  · intro hx hy; rw [Nat.mul_mod, hx, hy] at hxy; exact hxy rfl

private theorem card_div_four_ge_three {s : Finset ℕ} (hs : IsIntegralDiophantineTuple s)
    (hcard : s.card = 5) : 3 ≤ (s.filter (fun x => 4 ∣ x)).card := by
  have hatmost1 : (s.filter (fun x => x % 4 = 1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hxy
    simp only [Finset.mem_filter] at hx hy
    exact ((mod_four_incompat (hs.2 x hx.1 y hy.1 hxy)).1 hx.2).1 hy.2
  have hatmost3 : (s.filter (fun x => x % 4 = 3)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hxy
    simp only [Finset.mem_filter] at hx hy
    exact ((mod_four_incompat (hs.2 x hx.1 y hy.1 hxy)).2.1 hx.2).1 hy.2
  by_cases h2 : ∃ x ∈ s, x % 4 = 2
  · obtain ⟨x0, hx0, hx02⟩ := h2
    have hsub : s.erase x0 ⊆ s.filter (fun x => 4 ∣ x) := by
      intro y hy
      rw [Finset.mem_erase] at hy
      rw [Finset.mem_filter]
      refine ⟨hy.2, Nat.dvd_iff_mod_eq_zero.mpr ?_⟩
      exact (mod_four_incompat (hs.2 x0 hx0 y hy.2 hy.1.symm)).2.2 hx02
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx0, hcard] at hle
    omega
  · push Not at h2
    have hpart : s ⊆ s.filter (fun x => 4 ∣ x) ∪
        (s.filter (fun x => x % 4 = 1) ∪ s.filter (fun x => x % 4 = 3)) := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_filter, Nat.dvd_iff_mod_eq_zero]
      have hx2 := h2 x hx
      have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 3 := by omega
      rcases this with h | h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (Or.inl ⟨hx, h⟩)
      · exact Or.inr (Or.inr ⟨hx, h⟩)
    have hle := Finset.card_le_card hpart
    have h1 := Finset.card_union_le (s.filter (fun x => 4 ∣ x))
      (s.filter (fun x => x % 4 = 1) ∪ s.filter (fun x => x % 4 = 3))
    have h2' := Finset.card_union_le (s.filter (fun x => x % 4 = 1)) (s.filter (fun x => x % 4 = 3))
    omega

private theorem card_div_three_ge_three {s : Finset ℕ} (hs : IsIntegralDiophantineTuple s)
    (hcard : s.card = 5) : 3 ≤ (s.filter (fun x => 3 ∣ x)).card := by
  have hatmost1 : (s.filter (fun x => x % 3 = 1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hxy
    simp only [Finset.mem_filter] at hx hy
    exact (mod_three_incompat (hs.2 x hx.1 y hy.1 hxy)).1 hx.2 hy.2
  have hatmost2 : (s.filter (fun x => x % 3 = 2)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hxy
    simp only [Finset.mem_filter] at hx hy
    exact (mod_three_incompat (hs.2 x hx.1 y hy.1 hxy)).2 hx.2 hy.2
  have hpart : s ⊆ s.filter (fun x => 3 ∣ x) ∪
      (s.filter (fun x => x % 3 = 1) ∪ s.filter (fun x => x % 3 = 2)) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Nat.dvd_iff_mod_eq_zero]
    have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases this with h | h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr (Or.inl ⟨hx, h⟩)
    · exact Or.inr (Or.inr ⟨hx, h⟩)
  have hle := Finset.card_le_card hpart
  have h1 := Finset.card_union_le (s.filter (fun x => 3 ∣ x))
    (s.filter (fun x => x % 3 = 1) ∪ s.filter (fun x => x % 3 = 2))
  have h2' := Finset.card_union_le (s.filter (fun x => x % 3 = 1)) (s.filter (fun x => x % 3 = 2))
  omega

private theorem regular_twin_props {a b c r s t : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hstrict : a + b + 2 * r < c) :
    ∃ d_minus : ℕ, 0 < d_minus ∧ d_minus < c ∧
      d_minus * (a + b + c + 2 * a * b * c + 2 * r * s * t) =
        (c - a - b - 2 * r) * (c - a - b + 2 * r) ∧
      IsIntegralDiophantineTuple {d_minus, a, b, c} := by
  let dp : ℕ := a + b + c + 2 * a * b * c + 2 * r * s * t
  have hdp_pos : 0 < dp := by omega
  have hprodZ : ((a : ℤ) + b + c + 2 * a * b * c - 2 * r * s * t) * (dp : ℤ) =
      ((c : ℤ) - a - b - 2 * r) * ((c : ℤ) - a - b + 2 * r) := by
    have hrz : (a : ℤ) * b + 1 = (r : ℤ) ^ 2 := by exact_mod_cast hr
    have hsz : (a : ℤ) * c + 1 = (s : ℤ) ^ 2 := by exact_mod_cast hs
    have htz : (b : ℤ) * c + 1 = (t : ℤ) ^ 2 := by exact_mod_cast ht
    have hdz : (dp : ℤ) = a + b + c + 2 * a * b * c + 2 * r * s * t := by
      dsimp only [dp]; push_cast; ring
    calc ((a : ℤ) + b + c + 2 * a * b * c - 2 * r * s * t) * (dp : ℤ)
        = ((a : ℤ) + b + c + 2 * a * b * c) ^ 2 - 4 * (r : ℤ) ^ 2 * (s : ℤ) ^ 2 * (t : ℤ) ^ 2 := by
          rw [hdz]; ring
      _ = ((a : ℤ) + b + c + 2 * a * b * c) ^ 2 -
            4 * ((a : ℤ) * b + 1) * ((a : ℤ) * c + 1) * ((b : ℤ) * c + 1) := by
          rw [← hrz, ← hsz, ← htz]
      _ = ((c : ℤ) - a - b) ^ 2 - 4 * ((a : ℤ) * b + 1) := by ring
      _ = ((c : ℤ) - a - b) ^ 2 - 4 * (r : ℤ) ^ 2 := by rw [hrz]
      _ = ((c : ℤ) - a - b - 2 * r) * ((c : ℤ) - a - b + 2 * r) := by ring
  have hrhs_pos : (0 : ℤ) < ((c : ℤ) - a - b - 2 * r) * ((c : ℤ) - a - b + 2 * r) := by
    exact mul_pos (by omega) (by omega)
  have hdm_posZ : (0 : ℤ) < (a : ℤ) + b + c + 2 * a * b * c - 2 * r * s * t := by
    have hdz_pos : (0 : ℤ) < (dp : ℤ) := by exact_mod_cast hdp_pos
    nlinarith only [hprodZ, hrhs_pos, hdz_pos]
  let dm : ℕ := a + b + c + 2 * a * b * c - 2 * r * s * t
  have hdm_eqZ : (dm : ℤ) = (a : ℤ) + b + c + 2 * a * b * c - 2 * r * s * t := by
    dsimp only [dm]
    have hle : 2 * r * s * t ≤ a + b + c + 2 * a * b * c := by
      have hz : ((2 * r * s * t : ℕ) : ℤ) ≤ ((a + b + c + 2 * a * b * c : ℕ) : ℤ) := by
        push_cast; linarith only [hdm_posZ]
      exact_mod_cast hz
    zify [hle]
  have hdm_pos : 0 < dm := by omega
  have hprod_nat : dm * dp = (c - a - b - 2 * r) * (c - a - b + 2 * r) := by
    have hz : ((dm * dp : ℕ) : ℤ) = (((c - a - b - 2 * r) * (c - a - b + 2 * r) : ℕ) : ℤ) := by
      push_cast
      rw [hdm_eqZ, hprodZ]
      have hsub1 : ((c - a - b - 2 * r : ℕ) : ℤ) = (c : ℤ) - a - b - 2 * r := by omega
      have hsub2 : ((c - a - b : ℕ) : ℤ) = (c : ℤ) - a - b := by omega
      rw [hsub1, hsub2]
    exact_mod_cast hz
  have hdm_lt_c : dm < c := by
    have hle_rhs : ((dm * dp : ℕ) : ℤ) < (c : ℤ) * (c : ℤ) := by
      rw [Nat.cast_mul, hdm_eqZ, hprodZ]
      have h1 : (0 : ℤ) ≤ (c : ℤ) - a - b := by omega
      have h2 : (c : ℤ) - a - b < (c : ℤ) := by omega
      have h3 : (0 : ℤ) ≤ (r : ℤ) := by positivity
      nlinarith only [h1, h2, h3]
    have hle_nat : dm * dp < c * c := by exact_mod_cast hle_rhs
    have hcd : c < dp := by dsimp only [dp]; omega
    nlinarith only [hle_nat, hcd]
  refine ⟨dm, hdm_pos, hdm_lt_c, hprod_nat, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  · have sq_dm : ∀ (x y z u v w : ℕ), x * y + 1 = u ^ 2 → x * z + 1 = v ^ 2 → y * z + 1 = w ^ 2 →
        (dm : ℤ) = (x : ℤ) + y + z + 2 * x * y * z - 2 * u * v * w →
        IsSquare (dm * x + 1) := by
      intro x y z u v w hu hv hw hdm'
      have hZ : ((dm * x + 1 : ℕ) : ℤ) = ((x : ℤ) * w - u * v) ^ 2 := by
        have huz : (x : ℤ) * y + 1 = (u : ℤ) ^ 2 := by exact_mod_cast hu
        have hvz : (x : ℤ) * z + 1 = (v : ℤ) ^ 2 := by exact_mod_cast hv
        have hwz : (y : ℤ) * z + 1 = (w : ℤ) ^ 2 := by exact_mod_cast hw
        calc ((dm * x + 1 : ℕ) : ℤ)
            = (dm : ℤ) * x + 1 := by push_cast; ring
          _ = ((x : ℤ) + y + z + 2 * x * y * z - 2 * u * v * w) * x + 1 := by rw [hdm']
          _ = (x : ℤ) ^ 2 * (y * z + 1) - 2 * x * u * v * w +
                ((x : ℤ) * y + 1) * ((x : ℤ) * z + 1) := by ring
          _ = (x : ℤ) ^ 2 * w ^ 2 - 2 * x * u * v * w + u ^ 2 * v ^ 2 := by rw [hwz, huz, hvz]
          _ = ((x : ℤ) * w - u * v) ^ 2 := by ring
      refine ⟨Int.natAbs ((x : ℤ) * w - u * v), ?_⟩
      have hsq : (((Int.natAbs ((x : ℤ) * w - u * v)) * (Int.natAbs ((x : ℤ) * w - u * v)) : ℕ) : ℤ) =
          ((x : ℤ) * w - u * v) ^ 2 := by
        rw [Nat.cast_mul, ← sq, Int.natCast_natAbs, sq_abs]
      exact_mod_cast hZ.trans hsq.symm
    have hdm_a : IsSquare (dm * a + 1) := sq_dm a b c r s t hr hs ht hdm_eqZ
    have hdm_b : IsSquare (dm * b + 1) := sq_dm b a c r t s (by rw [mul_comm]; exact hr) ht hs
      (by linarith only [hdm_eqZ])
    have hdm_c : IsSquare (dm * c + 1) := sq_dm c a b s t r (by rw [mul_comm]; exact hs)
      (by rw [mul_comm]; exact ht) hr (by linarith only [hdm_eqZ])
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hdm_a
    · exact hdm_b
    · exact hdm_c
    · rw [mul_comm]; exact hdm_a
    · exact absurd rfl hxy
    · exact ⟨r, by rw [← sq]; exact hr⟩
    · exact ⟨s, by rw [← sq]; exact hs⟩
    · rw [mul_comm]; exact hdm_b
    · rw [mul_comm]; exact ⟨r, by rw [← sq]; exact hr⟩
    · exact absurd rfl hxy
    · exact ⟨t, by rw [← sq]; exact ht⟩
    · rw [mul_comm]; exact hdm_c
    · rw [mul_comm]; exact ⟨s, by rw [← sq]; exact hs⟩
    · rw [mul_comm]; exact ⟨t, by rw [← sq]; exact ht⟩
    · exact absurd rfl hxy

/-- Branch 1 (Euler base triple, `c = a + b + 2 * r`): irregular `d ≠ 4 * r * (a + r) * (b + r)`
with adjacent Euler–Jones bounds `b + c + 2 * (b + r) ≤ d`, `c + d + 2 * z ≤ e`, and at least 3
elements divisible by `4` and at least 3 divisible by `3`. -/
def H1 : Prop :=
  ∀ a b c d e r z : ℕ, 0 < a → a < b → 3 ≤ b → 2 ≤ r → 0 < z →
    a * b + 1 = r ^ 2 → c * d + 1 = z ^ 2 →
    c = a + b + 2 * r →
    b + c + 2 * (b + r) ≤ d →
    d ≠ 4 * r * (a + r) * (b + r) →
    c + d + 2 * z ≤ e →
    3 ≤ (({a, b, c, d, e} : Finset ℕ).filter (fun x => 4 ∣ x)).card →
    3 ≤ (({a, b, c, d, e} : Finset ℕ).filter (fun x => 3 ∣ x)).card →
    ¬ IsIntegralDiophantineTuple {a, b, c, d, e}

/-- Branch 2 (Non-Euler base triple, bounded irregular `d < regularExtension a b c`): carries
the strictly smaller regular twin `0 < d_minus < c`, adjacent Euler–Jones bounds, and mod-4/mod-3
density constraints. -/
def H2 : Prop :=
  ∀ a b c d e r s t z d_minus : ℕ, 0 < a → a < b → 3 ≤ b → 2 ≤ r → 0 < z →
    a * b + 1 = r ^ 2 → a * c + 1 = s ^ 2 → b * c + 1 = t ^ 2 → c * d + 1 = z ^ 2 →
    a + b + 2 * r < c →
    b + c + 2 * t ≤ d →
    d < a + b + c + 2 * a * b * c + 2 * r * s * t →
    c + d + 2 * z ≤ e →
    0 < d_minus → d_minus < c →
    IsIntegralDiophantineTuple {d_minus, a, b, c} →
    3 ≤ (({a, b, c, d, e} : Finset ℕ).filter (fun x => 4 ∣ x)).card →
    3 ≤ (({a, b, c, d, e} : Finset ℕ).filter (fun x => 3 ∣ x)).card →
    ¬ IsIntegralDiophantineTuple {a, b, c, d, e}

/-- Branch 3 (Non-Euler base triple, large irregular `d > regularExtension a b c`): carries
the strictly smaller regular twin `0 < d_minus < c`, `d > regularExtension a b c`, `c + d + 2*z ≤ e`,
and mod-4/mod-3 density constraints. -/
def H3 : Prop :=
  ∀ a b c d e r s t z d_minus : ℕ, 0 < a → a < b → 3 ≤ b → 2 ≤ r → 0 < z →
    a * b + 1 = r ^ 2 → a * c + 1 = s ^ 2 → b * c + 1 = t ^ 2 → c * d + 1 = z ^ 2 →
    a + b + 2 * r < c →
    a + b + c + 2 * a * b * c + 2 * r * s * t < d →
    c + d + 2 * z ≤ e →
    0 < d_minus → d_minus < c →
    IsIntegralDiophantineTuple {d_minus, a, b, c} →
    3 ≤ (({a, b, c, d, e} : Finset ℕ).filter (fun x => 4 ∣ x)).card →
    3 ≤ (({a, b, c, d, e} : Finset ℕ).filter (fun x => 3 ∣ x)).card →
    ¬ IsIntegralDiophantineTuple {a, b, c, d, e}

theorem main : H1 → H2 → H3 → OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1.H2 := by
  intro hEuler hSmall hLarge a b c d e ha hab hbc hcd hde hne_reg ht5
  have pair : ∀ x ∈ ({a, b, c, d, e} : Finset ℕ), ∀ y ∈ ({a, b, c, d, e} : Finset ℕ),
      x ≠ y → IsSquare (x * y + 1) := ht5.2
  obtain ⟨r, hr_pos, hr⟩ := extract_sqrt (pair a (by simp) b (by simp) (by omega))
  obtain ⟨s, hs_pos, hs⟩ := extract_sqrt (pair a (by simp) c (by simp) (by omega))
  obtain ⟨t, ht_pos, ht⟩ := extract_sqrt (pair b (by simp) c (by simp) (by omega))
  obtain ⟨y, _, hy⟩ := extract_sqrt (pair b (by simp) d (by simp) (by omega))
  obtain ⟨z, hz_pos, hz⟩ := extract_sqrt (pair c (by simp) d (by simp) (by omega))
  obtain ⟨u, _, hu⟩ := extract_sqrt (pair c (by simp) e (by simp) (by omega))
  obtain ⟨v, _, hv⟩ := extract_sqrt (pair d (by simp) e (by simp) (by omega))
  have hr2 : 2 ≤ r := by nlinarith only [ha, hab, hr]
  have hb3 : 3 ≤ b := by nlinarith only [ha, hab, hr, hr2]
  have ⟨_, hc_ge⟩ := euler_jones_bound ha hab hbc hr hs ht
  have ⟨_, hd_ge⟩ := euler_jones_bound (by omega : 0 < b) hbc hcd ht hy hz
  have ⟨_, he_ge⟩ := euler_jones_bound (by omega : 0 < c) hcd hde hz hu hv
  have hcard5 : ({a, b, c, d, e} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_singleton]
  have h4 := card_div_four_ge_three ht5 hcard5
  have h3 := card_div_three_ge_three ht5 hcard5
  have hreg_eq : regularExtension a b c = a + b + c + 2 * a * b * c + 2 * r * s * t :=
    regularExtension_formula hr hs ht
  rw [hreg_eq] at hne_reg
  by_cases heul : c = a + b + 2 * r
  · have hs_eq : s = a + r := by
      have : s ^ 2 = (a + r) ^ 2 := by nlinarith only [hr, hs, heul]
      nlinarith only [this, hs_pos]
    have ht_eq : t = b + r := by
      have : t ^ 2 = (b + r) ^ 2 := by nlinarith only [hr, ht, heul]
      nlinarith only [this, ht_pos]
    have hdp_eul : a + b + c + 2 * a * b * c + 2 * r * s * t = 4 * r * (a + r) * (b + r) := by
      rw [heul, hs_eq, ht_eq]
      nlinarith only [hr]
    rw [hdp_eul] at hne_reg
    rw [ht_eq] at hd_ge
    exact hEuler a b c d e r z ha hab hb3 hr2 hz_pos hr hz heul hd_ge hne_reg he_ge h4 h3 ht5
  · have hstrict : a + b + 2 * r < c := by omega
    obtain ⟨dm, hdm_pos, hdm_lt, _, hdm_tup⟩ := regular_twin_props ha hab hbc hr hs ht hstrict
    by_cases hlt : d < a + b + c + 2 * a * b * c + 2 * r * s * t
    · exact hSmall a b c d e r s t z dm ha hab hb3 hr2 hz_pos hr hs ht hz hstrict
        hd_ge hlt he_ge hdm_pos hdm_lt hdm_tup h4 h3 ht5
    · have hgt : a + b + c + 2 * a * b * c + 2 * r * s * t < d := by omega
      exact hLarge a b c d e r s t z dm ha hab hb3 hr2 hz_pos hr hs ht hz hstrict
        hgt he_ge hdm_pos hdm_lt hdm_tup h4 h3 ht5

end OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H2_R1
