import OMAStatements.S_mo_261530

-- Problem: The number of faces in a Farey diagram/graph
-- Upstream: formal-conjectures statements/mo-261530.lean:0 (declaration OMA.S_mo_261530.main)
-- Credit: @indexasuna (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_261530

open OMA.S_mo_261530 Set

abbrev LineCoeff := ℤ × ℤ × ℤ

def evalL (t : LineCoeff) (q : ℝ × ℝ) : ℝ :=
  (t.1 : ℝ) * q.1 + (t.2.1 : ℝ) * q.2 + (t.2.2 : ℝ)

def lineOf (t : LineCoeff) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | evalL t q = 0}

def subL (t₁ t₂ : LineCoeff) : LineCoeff :=
  (t₁.1 - t₂.1, t₁.2.1 - t₂.2.1, t₁.2.2 - t₂.2.2)

def negL (t : LineCoeff) : LineCoeff :=
  (-t.1, -t.2.1, -t.2.2)

def boxLines : Finset LineCoeff :=
  {(1, 0, 0), (-1, 0, 1), (0, 1, 0), (0, -1, 1)}

lemma continuous_evalL (t : LineCoeff) : Continuous (evalL t) := by
  unfold evalL
  fun_prop

lemma evalL_combo (t : LineCoeff) (a b : ℝ × ℝ) (s : ℝ) :
    evalL t ((1 - s) • a + s • b) = (1 - s) * evalL t a + s * evalL t b := by
  simp only [evalL, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma evalL_sub (t₁ t₂ : LineCoeff) (q : ℝ × ℝ) :
    evalL (subL t₁ t₂) q = evalL t₁ q - evalL t₂ q := by
  simp only [evalL, subL, Int.cast_sub]
  ring

lemma evalL_neg (t : LineCoeff) (q : ℝ × ℝ) :
    evalL (negL t) q = -evalL t q := by
  simp only [evalL, negL, Int.cast_neg]
  ring

lemma lineOf_neg (t : LineCoeff) : lineOf (negL t) = lineOf t := by
  ext q
  simp [lineOf, evalL_neg]

lemma evalL_add_vec (t : LineCoeff) (q d : ℝ × ℝ) (s : ℝ) :
    evalL t (q.1 + s * d.1, q.2 + s * d.2) =
      evalL t q + s * ((t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2) := by
  simp only [evalL]
  ring

lemma mem_border_iff (q : ℝ × ℝ) :
    q ∈ border ↔
      (0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1) ∧
      (q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1) := by
  have hcl : closure (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    (isClosed_Icc.prod isClosed_Icc).closure_eq
  have hint : interior (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    rw [interior_prod_eq, interior_Icc]
  rw [border, frontier, hcl, hint]
  simp only [mem_sdiff, mem_prod, mem_Icc, mem_Ioo]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hnot⟩
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    by_contra h
    push Not at h
    rcases h with ⟨h1', h2', h3', h4'⟩
    exact hnot ⟨⟨lt_of_le_of_ne h1 (Ne.symm h1'), lt_of_le_of_ne h2 h2'⟩,
      ⟨lt_of_le_of_ne h3 (Ne.symm h3'), lt_of_le_of_ne h4 h4'⟩⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, hor⟩
    refine ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ?_⟩
    rintro ⟨⟨h1', h2'⟩, ⟨h3', h4'⟩⟩
    rcases hor with h | h | h | h <;> linarith

lemma border_subset_unitSquare : border ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  intro q hq
  rw [mem_border_iff] at hq
  exact ⟨⟨hq.1.1, hq.1.2.1⟩, ⟨hq.1.2.2.1, hq.1.2.2.2⟩⟩

/-- Ray exit from an interior point of `(0,1)²` along a nonzero direction `d` hits `border`
at a strictly positive parameter `τ > 0`. -/
lemma ray_exit_border (p d : ℝ × ℝ) (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hd : d.1 ≠ 0 ∨ d.2 ≠ 0) :
    ∃ τ : ℝ, 0 < τ ∧ (p.1 + τ * d.1, p.2 + τ * d.2) ∈ border := by
  rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  by_cases hd1 : d.1 = 0
  · have hd2 : d.2 ≠ 0 := hd.resolve_left (not_not.mpr hd1)
    by_cases hpos : 0 < d.2
    · refine ⟨(1 - p.2) / d.2, by positivity, ?_⟩
      rw [mem_border_iff]
      have hy : p.2 + (1 - p.2) / d.2 * d.2 = 1 := by field_simp; ring
      simp only [hd1, mul_zero, add_zero, hy]
      exact ⟨⟨le_of_lt hx0, le_of_lt hx1, by norm_num, le_rfl⟩, by simp⟩
    · have hneg : d.2 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd2
      refine ⟨-p.2 / d.2, div_pos_of_neg_of_neg (by linarith) hneg, ?_⟩
      rw [mem_border_iff]
      have hy : p.2 + -p.2 / d.2 * d.2 = 0 := by field_simp; ring
      simp only [hd1, mul_zero, add_zero, hy]
      exact ⟨⟨le_of_lt hx0, le_of_lt hx1, le_rfl, by norm_num⟩, by simp⟩
  · by_cases hd2 : d.2 = 0
    · by_cases hpos : 0 < d.1
      · refine ⟨(1 - p.1) / d.1, by positivity, ?_⟩
        rw [mem_border_iff]
        have hx : p.1 + (1 - p.1) / d.1 * d.1 = 1 := by field_simp; ring
        simp only [hd2, mul_zero, add_zero, hx]
        exact ⟨⟨by norm_num, le_rfl, le_of_lt hy0, le_of_lt hy1⟩, by simp⟩
      · have hneg : d.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd1
        refine ⟨-p.1 / d.1, div_pos_of_neg_of_neg (by linarith) hneg, ?_⟩
        rw [mem_border_iff]
        have hx : p.1 + -p.1 / d.1 * d.1 = 0 := by field_simp; ring
        simp only [hd2, mul_zero, add_zero, hx]
        exact ⟨⟨le_rfl, by norm_num, le_of_lt hy0, le_of_lt hy1⟩, by simp⟩
    · set t1 : ℝ := if 0 < d.1 then (1 - p.1) / d.1 else -p.1 / d.1
      set t2 : ℝ := if 0 < d.2 then (1 - p.2) / d.2 else -p.2 / d.2
      have ht1_pos : 0 < t1 := by
        dsimp only [t1]
        split_ifs with h
        · exact div_pos (by linarith) h
        · exact div_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne (not_lt.mp h) hd1)
      have ht2_pos : 0 < t2 := by
        dsimp only [t2]
        split_ifs with h
        · exact div_pos (by linarith) h
        · exact div_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne (not_lt.mp h) hd2)
      set τ : ℝ := min t1 t2
      have hτpos : 0 < τ := lt_min ht1_pos ht2_pos
      have hle1 : τ ≤ t1 := min_le_left t1 t2
      have hle2 : τ ≤ t2 := min_le_right t1 t2
      refine ⟨τ, hτpos, ?_⟩
      rw [mem_border_iff]
      have hx_bounds : 0 ≤ p.1 + τ * d.1 ∧ p.1 + τ * d.1 ≤ 1 := by
        dsimp only [t1] at hle1
        split_ifs at hle1 with h
        · have hm : τ * d.1 ≤ 1 - p.1 := (le_div_iff₀ h).mp hle1
          exact ⟨by nlinarith, by linarith⟩
        · have hneg : d.1 < 0 := lt_of_le_of_ne (not_lt.mp h) hd1
          have hm : -p.1 ≤ τ * d.1 := (le_div_iff_of_neg hneg).mp hle1
          exact ⟨by linarith, by nlinarith⟩
      have hy_bounds : 0 ≤ p.2 + τ * d.2 ∧ p.2 + τ * d.2 ≤ 1 := by
        dsimp only [t2] at hle2
        split_ifs at hle2 with h
        · have hm : τ * d.2 ≤ 1 - p.2 := (le_div_iff₀ h).mp hle2
          exact ⟨by nlinarith, by linarith⟩
        · have hneg : d.2 < 0 := lt_of_le_of_ne (not_lt.mp h) hd2
          have hm : -p.2 ≤ τ * d.2 := (le_div_iff_of_neg hneg).mp hle2
          exact ⟨by linarith, by nlinarith⟩
      refine ⟨⟨hx_bounds.1, hx_bounds.2, hy_bounds.1, hy_bounds.2⟩, ?_⟩
      rcases min_choice t1 t2 with hmin | hmin
      · have hτeq : τ = t1 := hmin
        rw [hτeq]
        dsimp only [t1]
        split_ifs with h
        · right; left; field_simp; ring
        · left; field_simp; ring
      · have hτeq : τ = t2 := hmin
        rw [hτeq]
        dsimp only [t2]
        split_ifs with h
        · right; right; right; field_simp; ring
        · right; right; left; field_simp; ring

/-- Any line through an interior point of `(0,1)²` with `|u| ≤ m`, `|v| ≤ n` is a Farey line. -/
lemma isFareyLine_of_interior (m n : ℕ) (t : LineCoeff)
    (hne : t.1 ≠ 0 ∨ t.2.1 ≠ 0) (hu : |t.1| ≤ (m : ℤ)) (hv : |t.2.1| ≤ (n : ℤ))
    (p : ℝ × ℝ) (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (hpL : evalL t p = 0) :
    IsFareyLine m n (lineOf t) := by
  refine ⟨t.1, t.2.1, t.2.2, hne, hu, hv, rfl, ?_⟩
  let d : ℝ × ℝ := (-(t.2.1 : ℝ), (t.1 : ℝ))
  have hd : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    rcases hne with h | h
    · right; exact Int.cast_ne_zero.mpr h
    · left; exact neg_ne_zero.mpr (Int.cast_ne_zero.mpr h)
  have hnd : (-d.1) ≠ 0 ∨ (-d.2) ≠ 0 := by
    rcases hd with h | h
    · left; exact neg_ne_zero.mpr h
    · right; exact neg_ne_zero.mpr h
  obtain ⟨τ₁, hτ₁_pos, hq₁_b⟩ := ray_exit_border p d hp hd
  obtain ⟨τ₂, hτ₂_pos, hq₂_b⟩ := ray_exit_border p (-d.1, -d.2) hp hnd
  let q₁ : ℝ × ℝ := (p.1 + τ₁ * d.1, p.2 + τ₁ * d.2)
  let q₂ : ℝ × ℝ := (p.1 + τ₂ * (-d.1), p.2 + τ₂ * (-d.2))
  have hq₁_L : q₁ ∈ lineOf t := by
    show evalL t q₁ = 0
    unfold evalL at hpL ⊢
    dsimp only [q₁, d]
    linarith
  have hq₂_L : q₂ ∈ lineOf t := by
    show evalL t q₂ = 0
    unfold evalL at hpL ⊢
    dsimp only [q₂, d]
    linarith
  have hq_ne : q₁ ≠ q₂ := by
    intro heq
    have h1 : p.1 + τ₁ * d.1 = p.1 + τ₂ * (-d.1) := congrArg Prod.fst heq
    have h2 : p.2 + τ₁ * d.2 = p.2 + τ₂ * (-d.2) := congrArg Prod.snd heq
    have hsum : τ₁ + τ₂ ≠ 0 := ne_of_gt (add_pos hτ₁_pos hτ₂_pos)
    rcases hd with hd1 | hd2
    · have : (τ₁ + τ₂) * d.1 = 0 := by linarith
      exact (mul_ne_zero hsum hd1) this
    · have : (τ₁ + τ₂) * d.2 = 0 := by linarith
      exact (mul_ne_zero hsum hd2) this
  have hsub : ({q₁, q₂} : Set (ℝ × ℝ)) ⊆ lineOf t ∩ border := by
    intro q hq
    rcases hq with rfl | rfl
    · exact ⟨hq₁_L, hq₁_b⟩
    · exact ⟨hq₂_L, hq₂_b⟩
  calc
    (2 : ℕ∞) = ({q₁, q₂} : Set (ℝ × ℝ)).encard := by
      rw [encard_pair hq_ne]
    _ ≤ (lineOf t ∩ border).encard := encard_le_encard hsub

/-- Every Farey line of order `(m, n)` has a coefficient triple in the finite box
`[-m, m] × [-n, n] × [-(m+n), m+n]`. -/
lemma coeff_w_bound (m n : ℕ) (u v w : ℤ)
    (hu : |u| ≤ (m : ℤ)) (hv : |v| ≤ (n : ℤ))
    (hmeet : 2 ≤ (lineOf (u, v, w) ∩ border).encard) :
    |w| ≤ (m : ℤ) + (n : ℤ) := by
  have hne : (lineOf (u, v, w) ∩ border).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, encard_empty] at hmeet
    exact absurd hmeet (by decide)
  obtain ⟨q, hqL, hqb⟩ := hne
  have hsq := border_subset_unitSquare hqb
  rcases hsq with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  have heq : (w : ℝ) = -((u : ℝ) * q.1 + (v : ℝ) * q.2) := by
    have h0 : evalL (u, v, w) q = 0 := hqL
    unfold evalL at h0
    linarith
  have hreal : |(w : ℝ)| ≤ (m : ℝ) + (n : ℝ) := by
    rw [heq, abs_neg]
    calc
      |(u : ℝ) * q.1 + (v : ℝ) * q.2| ≤ |(u : ℝ) * q.1| + |(v : ℝ) * q.2| := abs_add_le _ _
      _ = |(u : ℝ)| * |q.1| + |(v : ℝ)| * |q.2| := by rw [abs_mul, abs_mul]
      _ ≤ |(u : ℝ)| * 1 + |(v : ℝ)| * 1 := by
        have hax : |q.1| ≤ 1 := abs_le.mpr ⟨by linarith, hx1⟩
        have hay : |q.2| ≤ 1 := abs_le.mpr ⟨by linarith, hy1⟩
        gcongr
      _ = |(u : ℝ)| + |(v : ℝ)| := by ring
      _ ≤ (m : ℝ) + (n : ℝ) := by
        have hu' : |(u : ℝ)| ≤ (m : ℝ) := by exact_mod_cast hu
        have hv' : |(v : ℝ)| ≤ (n : ℝ) := by exact_mod_cast hv
        linarith
  exact_mod_cast hreal

/-- Partition of `ℤ² \ {(0, 0)}` into four disjoint quadrants. -/
def quadrant (t : LineCoeff) : Fin 4 :=
  if 0 < t.1 ∧ 0 ≤ t.2.1 then 0
  else if t.1 ≤ 0 ∧ 0 < t.2.1 then 1
  else if t.1 < 0 ∧ t.2.1 ≤ 0 then 2
  else 3

lemma quadrant_spec (t : LineCoeff) (hne : t.1 ≠ 0 ∨ t.2.1 ≠ 0) :
    (quadrant t = 0 → 0 < t.1 ∧ 0 ≤ t.2.1) ∧
    (quadrant t = 1 → t.1 ≤ 0 ∧ 0 < t.2.1) ∧
    (quadrant t = 2 → t.1 < 0 ∧ t.2.1 ≤ 0) ∧
    (quadrant t = 3 → 0 ≤ t.1 ∧ t.2.1 < 0) := by
  unfold quadrant
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    split_ifs at h with h0 h1 h2
    · exact h0
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · intro h
    split_ifs at h with h0 h1 h2
    · exact absurd h (by decide)
    · exact h1
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · intro h
    split_ifs at h with h0 h1 h2
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact h2
    · exact absurd h (by decide)
  · intro h
    split_ifs at h with h0 h1 h2
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · omega

/-- Every finite collection of half-planes defining `K` has an inclusion-minimal subcollection
defining the same set `K`. -/
lemma exists_minimal_subfinset (F : Finset LineCoeff) :
    ∃ F' ⊆ F,
      ({q : ℝ × ℝ | ∀ t ∈ F', 0 ≤ evalL t q} = {q : ℝ × ℝ | ∀ t ∈ F, 0 ≤ evalL t q}) ∧
      ∀ t ∈ F', {q : ℝ × ℝ | ∀ s ∈ F'.erase t, 0 ≤ evalL s q} ≠
        {q : ℝ × ℝ | ∀ s ∈ F', 0 ≤ evalL s q} := by
  classical
  let K : Set (ℝ × ℝ) := {q | ∀ t ∈ F, 0 ≤ evalL t q}
  suffices h : ∀ k : ℕ, ∀ G : Finset LineCoeff, G.card = k → G ⊆ F →
      ({q | ∀ t ∈ G, 0 ≤ evalL t q} = K) →
      ∃ F' ⊆ G, ({q | ∀ t ∈ F', 0 ≤ evalL t q} = K) ∧
        ∀ t ∈ F', {q | ∀ s ∈ F'.erase t, 0 ≤ evalL s q} ≠ {q | ∀ s ∈ F', 0 ≤ evalL s q} by
    obtain ⟨F', hsub, heq, hmin⟩ := h F.card F rfl Subset.rfl rfl
    exact ⟨F', hsub, heq, hmin⟩
  intro k
  induction k with
  | zero =>
    intro G hcard _ hGK
    refine ⟨G, Subset.rfl, hGK, ?_⟩
    intro t ht
    rw [Finset.card_eq_zero.mp hcard] at ht
    exact absurd ht (Finset.notMem_empty t)
  | succ k ih =>
    intro G hcard hGF hGK
    by_cases hred : ∃ t ∈ G, {q | ∀ s ∈ G.erase t, 0 ≤ evalL s q} = {q | ∀ s ∈ G, 0 ≤ evalL s q}
    · obtain ⟨t, htG, hteq⟩ := hred
      have hcard' : (G.erase t).card = k := by
        rw [Finset.card_erase_of_mem htG, hcard]
        omega
      obtain ⟨F', hF'sub, hF'K, hF'min⟩ :=
        ih (G.erase t) hcard' ((Finset.erase_subset t G).trans hGF) (hteq.trans hGK)
      exact ⟨F', hF'sub.trans (Finset.erase_subset t G), hF'K, hF'min⟩
    · push Not at hred
      exact ⟨G, Subset.rfl, hGK, hred⟩

/-- Three distinct real numbers always have one strictly between the other two. -/
lemma three_reals_middle {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (a < b ∧ b < c) ∨ (c < b ∧ b < a) ∨
    (b < a ∧ a < c) ∨ (c < a ∧ a < b) ∨
    (a < c ∧ c < b) ∨ (b < c ∧ c < a) := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
  rcases lt_or_gt_of_ne hac with h2 | h2 <;>
  rcases lt_or_gt_of_ne hbc with h3 | h3 <;>
  tauto

/-- On any line `evalL t q = 0` with `t.1 ≠ 0 ∨ t.2.1 ≠ 0`, at most two extreme points of `K`
can lie on the line. -/
lemma card_extremePoints_on_line_le_two {K : Set (ℝ × ℝ)} {E : Finset (ℝ × ℝ)}
    (hE : ∀ x ∈ E, x ∈ K.extremePoints ℝ) (t : LineCoeff) (hne : t.1 ≠ 0 ∨ t.2.1 ≠ 0) :
    (E.filter fun x => evalL t x = 0).card ≤ 2 := by
  classical
  by_contra hgt
  push Not at hgt
  have h1 : ∃ a ∈ E.filter fun x => evalL t x = 0, True := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (E.filter fun x => evalL t x = 0).card)
    exact ⟨a, ha, trivial⟩
  obtain ⟨a, ha, _⟩ := h1
  have hcard1 : 2 ≤ ((E.filter fun x => evalL t x = 0).erase a).card := by
    rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb'⟩ := Finset.card_pos.mp (by omega : 0 < ((E.filter fun x => evalL t x = 0).erase a).card)
  have hcard2 : 1 ≤ (((E.filter fun x => evalL t x = 0).erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb']; omega
  obtain ⟨c, hc'⟩ := Finset.card_pos.mp (by omega : 0 < (((E.filter fun x => evalL t x = 0).erase a).erase b).card)
  have hba : b ≠ a := (Finset.mem_erase.mp hb').1
  have hb : b ∈ E.filter fun x => evalL t x = 0 := (Finset.mem_erase.mp hb').2
  have hcb : c ≠ b := (Finset.mem_erase.mp hc').1
  have hc1 : c ∈ (E.filter fun x => evalL t x = 0).erase a := (Finset.mem_erase.mp hc').2
  have hca : c ≠ a := (Finset.mem_erase.mp hc1).1
  have hc : c ∈ E.filter fun x => evalL t x = 0 := (Finset.mem_erase.mp hc1).2
  simp only [Finset.mem_filter] at ha hb hc
  have hnot_between : ∀ u v w : ℝ × ℝ, u ∈ E → v ∈ E → w ∈ E →
      evalL t u = 0 → evalL t v = 0 → evalL t w = 0 →
      u ≠ v →
      (t.2.1 ≠ 0 → u.1 < v.1 → v.1 < w.1 → False) ∧
      (t.1 ≠ 0 → u.2 < v.2 → v.2 < w.2 → False) := by
    intro u v w huE hvE hwE huL hvL hwL huv
    have huK : u ∈ K := (hE u huE).1
    have hwK : w ∈ K := (hE w hwE).1
    constructor
    · intro hv0 hlt1 hlt2
      let s : ℝ := (v.1 - u.1) / (w.1 - u.1)
      have hs0 : 0 < s := div_pos (by linarith) (by linarith)
      have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hv_eq : (1 - s) • u + s • w = v := by
        apply Prod.ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, s]
          have hden : w.1 - u.1 ≠ 0 := by linarith
          field_simp
          ring
        · have hv0R : (t.2.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hv0
          have hev : evalL t ((1 - s) • u + s • w) = 0 := by
            rw [evalL_combo, huL, hwL]; ring
          have hfst : ((1 - s) • u + s • w).1 = v.1 := by
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, s]
            have hden : w.1 - u.1 ≠ 0 := by linarith
            field_simp
            ring
          unfold evalL at hev hvL
          rw [hfst] at hev
          have hmul : (t.2.1 : ℝ) * (((1 - s) • u + s • w).2 - v.2) = 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hv0R)
      have hseg : v ∈ openSegment ℝ u w := ⟨1 - s, s, by linarith, hs0, by ring, hv_eq⟩
      exact huv ((hE v hvE).2 huK hwK hseg)
    · intro hu0 hlt1 hlt2
      let s : ℝ := (v.2 - u.2) / (w.2 - u.2)
      have hs0 : 0 < s := div_pos (by linarith) (by linarith)
      have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hv_eq : (1 - s) • u + s • w = v := by
        apply Prod.ext
        · have hu0R : (t.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hu0
          have hev : evalL t ((1 - s) • u + s • w) = 0 := by
            rw [evalL_combo, huL, hwL]; ring
          have hsnd : ((1 - s) • u + s • w).2 = v.2 := by
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, s]
            have hden : w.2 - u.2 ≠ 0 := by linarith
            field_simp
            ring
          unfold evalL at hev hvL
          rw [hsnd] at hev
          have hmul : (t.1 : ℝ) * (((1 - s) • u + s • w).1 - v.1) = 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hu0R)
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, s]
          have hden : w.2 - u.2 ≠ 0 := by linarith
          field_simp
          ring
      have hseg : v ∈ openSegment ℝ u w := ⟨1 - s, s, by linarith, hs0, by ring, hv_eq⟩
      exact huv ((hE v hvE).2 huK hwK hseg)
  rcases hne with hu0 | hv0
  · have hu0R : (t.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hu0
    have hinj : ∀ u v : ℝ × ℝ, evalL t u = 0 → evalL t v = 0 → u.2 = v.2 → u = v := by
      intro u v huL hvL h2
      apply Prod.ext _ h2
      unfold evalL at huL hvL
      rw [h2] at huL
      have : (t.1 : ℝ) * (u.1 - v.1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hu0R)
    have h12 : a.2 ≠ b.2 := fun h => hba (hinj a b ha.2 hb.2 h).symm
    have h13 : a.2 ≠ c.2 := fun h => hca (hinj a c ha.2 hc.2 h).symm
    have h23 : b.2 ≠ c.2 := fun h => hcb (hinj b c hb.2 hc.2 h).symm
    rcases three_reals_middle h12 h13 h23 with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hnot_between a b c ha.1 hb.1 hc.1 ha.2 hb.2 hc.2 hba.symm).2 hu0 h1 h2
    · exact (hnot_between c b a hc.1 hb.1 ha.1 hc.2 hb.2 ha.2 hcb).2 hu0 h1 h2
    · exact (hnot_between b a c hb.1 ha.1 hc.1 hb.2 ha.2 hc.2 hba).2 hu0 h1 h2
    · exact (hnot_between c a b hc.1 ha.1 hb.1 hc.2 ha.2 hb.2 hca).2 hu0 h1 h2
    · exact (hnot_between a c b ha.1 hc.1 hb.1 ha.2 hc.2 hb.2 hca.symm).2 hu0 h1 h2
    · exact (hnot_between b c a hb.1 hc.1 ha.1 hb.2 hc.2 ha.2 hcb.symm).2 hu0 h1 h2
  · have hv0R : (t.2.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hv0
    have hinj : ∀ u v : ℝ × ℝ, evalL t u = 0 → evalL t v = 0 → u.1 = v.1 → u = v := by
      intro u v huL hvL h1
      apply Prod.ext h1
      unfold evalL at huL hvL
      rw [h1] at huL
      have : (t.2.1 : ℝ) * (u.2 - v.2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hv0R)
    have h12 : a.1 ≠ b.1 := fun h => hba (hinj a b ha.2 hb.2 h).symm
    have h13 : a.1 ≠ c.1 := fun h => hca (hinj a c ha.2 hc.2 h).symm
    have h23 : b.1 ≠ c.1 := fun h => hcb (hinj b c hb.2 hc.2 h).symm
    rcases three_reals_middle h12 h13 h23 with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hnot_between a b c ha.1 hb.1 hc.1 ha.2 hb.2 hc.2 hba.symm).1 hv0 h1 h2
    · exact (hnot_between c b a hc.1 hb.1 ha.1 hc.2 hb.2 ha.2 hcb).1 hv0 h1 h2
    · exact (hnot_between b a c hb.1 ha.1 hc.1 hb.2 ha.2 hc.2 hba).1 hv0 h1 h2
    · exact (hnot_between c a b hc.1 ha.1 hb.1 hc.2 ha.2 hb.2 hca).1 hv0 h1 h2
    · exact (hnot_between a c b ha.1 hc.1 hb.1 ha.2 hc.2 hb.2 hca.symm).1 hv0 h1 h2
    · exact (hnot_between b c a hb.1 hc.1 ha.1 hb.2 hc.2 ha.2 hcb.symm).1 hv0 h1 h2

/-- Every extreme point of a polygon `K = {q | ∀ t ∈ F', 0 ≤ evalL t q}` has at least two
linearly independent active constraints in `F'`. -/
lemma extremePoint_two_indep_active (F' : Finset LineCoeff)
    (hF'_nz : ∀ t ∈ F', t.1 ≠ 0 ∨ t.2.1 ≠ 0)
    (x : ℝ × ℝ) (hx : x ∈ ({q : ℝ × ℝ | ∀ t ∈ F', 0 ≤ evalL t q}).extremePoints ℝ) :
    ∃ t₁ ∈ F', ∃ t₂ ∈ F',
      evalL t₁ x = 0 ∧ evalL t₂ x = 0 ∧ t₁.1 * t₂.2.1 - t₂.1 * t₁.2.1 ≠ 0 := by
  classical
  let K : Set (ℝ × ℝ) := {q | ∀ t ∈ F', 0 ≤ evalL t q}
  have hxK : x ∈ K := hx.1
  let A : Finset LineCoeff := F'.filter fun t => evalL t x = 0
  let B : Finset LineCoeff := F'.filter fun t => evalL t x ≠ 0
  have hBpos : ∀ t ∈ B, 0 < evalL t x := by
    intro t ht
    rw [Finset.mem_filter] at ht
    exact lt_of_le_of_ne (hxK t ht.1) (Ne.symm ht.2)
  by_contra hno
  push Not at hno
  -- Find a nonzero direction d orthogonal to all active constraints in A
  have hdir : ∃ d : ℝ × ℝ, (d.1 ≠ 0 ∨ d.2 ≠ 0) ∧
      ∀ t ∈ A, (t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2 = 0 := by
    by_cases hA : A.Nonempty
    · obtain ⟨t₀, ht₀⟩ := hA
      have ht₀F : t₀ ∈ F' := (Finset.mem_filter.mp ht₀).1
      have ht₀0 : evalL t₀ x = 0 := (Finset.mem_filter.mp ht₀).2
      refine ⟨(-(t₀.2.1 : ℝ), (t₀.1 : ℝ)), ?_, ?_⟩
      · rcases hF'_nz t₀ ht₀F with h | h
        · right; exact Int.cast_ne_zero.mpr h
        · left; exact neg_ne_zero.mpr (Int.cast_ne_zero.mpr h)
      · intro t ht
        have htF : t ∈ F' := (Finset.mem_filter.mp ht).1
        have ht0 : evalL t x = 0 := (Finset.mem_filter.mp ht).2
        have hdet : t₀.1 * t.2.1 - t.1 * t₀.2.1 = 0 := hno t₀ ht₀F t htF ht₀0 ht0
        have hdetR : (t₀.1 : ℝ) * (t.2.1 : ℝ) - (t.1 : ℝ) * (t₀.2.1 : ℝ) = 0 := by
          exact_mod_cast hdet
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      exact ⟨(1, 0), Or.inl one_ne_zero, fun t ht => by simp [hA] at ht⟩
  obtain ⟨d, hd, hAorth⟩ := hdir
  -- Choose ε > 0 small enough that x ± ε d stay in K for all t ∈ B
  have hε : ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ B, ε * |(t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2| ≤ evalL t x := by
    by_cases hB : B.Nonempty
    · let g : LineCoeff → ℝ := fun t =>
        evalL t x / (|(t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2| + 1)
      let ε := B.inf' hB g
      have hε_pos : 0 < ε := by
        rw [Finset.lt_inf'_iff]
        intro t ht
        exact div_pos (hBpos t ht) (by positivity)
      refine ⟨ε, hε_pos, ?_⟩
      intro t ht
      have hle : ε ≤ g t := Finset.inf'_le g ht
      have hden : 0 < |(t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2| + 1 := by positivity
      have h1 : ε * (|(t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2| + 1) ≤ evalL t x :=
        (le_div_iff₀ hden).mp hle
      nlinarith
    · exact ⟨1, one_pos, fun t ht => absurd ⟨t, ht⟩ hB⟩
  obtain ⟨ε, hε_pos, hεB⟩ := hε
  let x₁ : ℝ × ℝ := (x.1 + ε * d.1, x.2 + ε * d.2)
  let x₂ : ℝ × ℝ := (x.1 - ε * d.1, x.2 - ε * d.2)
  have hx₁K : x₁ ∈ K := by
    intro t ht
    change 0 ≤ evalL t (x.1 + ε * d.1, x.2 + ε * d.2)
    rw [evalL_add_vec]
    by_cases htx : evalL t x = 0
    · have htA : t ∈ A := Finset.mem_filter.mpr ⟨ht, htx⟩
      rw [htx, hAorth t htA, mul_zero, add_zero]
    · have htB : t ∈ B := Finset.mem_filter.mpr ⟨ht, htx⟩
      have hbd := hεB t htB
      have hle := neg_abs_le ((t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2)
      nlinarith
  have hx₂K : x₂ ∈ K := by
    intro t ht
    have hx₂eq : x₂ = (x.1 + (-ε) * d.1, x.2 + (-ε) * d.2) := by
      simp only [x₂, neg_mul, sub_eq_add_neg]
    change 0 ≤ evalL t x₂
    rw [hx₂eq, evalL_add_vec]
    by_cases htx : evalL t x = 0
    · have htA : t ∈ A := Finset.mem_filter.mpr ⟨ht, htx⟩
      rw [htx, hAorth t htA, mul_zero, add_zero]
    · have htB : t ∈ B := Finset.mem_filter.mpr ⟨ht, htx⟩
      have hbd := hεB t htB
      have hle := le_abs_self ((t.1 : ℝ) * d.1 + (t.2.1 : ℝ) * d.2)
      nlinarith
  have hseg : x ∈ openSegment ℝ x₁ x₂ := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    apply Prod.ext <;> simp [x₁, x₂] <;> ring
  have hx₁eq : x₁ = x := hx.2 hx₁K hx₂K hseg
  rcases hd with hd1 | hd2
  · have : x.1 + ε * d.1 = x.1 := congrArg Prod.fst hx₁eq
    have : ε * d.1 = 0 := by linarith
    exact (mul_ne_zero (ne_of_gt hε_pos) hd1) this
  · have : x.2 + ε * d.2 = x.2 := congrArg Prod.snd hx₁eq
    have : ε * d.2 = 0 := by linarith
    exact (mul_ne_zero (ne_of_gt hε_pos) hd2) this

/-- Main proof of OMA.S_mo_261530.main. -/
theorem proof_main : ∀ m n : ℕ, ∀ p ∈ faceRegion m n,
    (Set.extremePoints ℝ (closure (connectedComponentIn (faceRegion m n) p))).ncard = 3 ∨
    (Set.extremePoints ℝ (closure (connectedComponentIn (faceRegion m n) p))).ncard = 4 := by
  classical
  intro m n p₀ hp₀
  have hp₀_sq : p₀ ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := hp₀.1
  have hp₀_avoid : ∀ L, IsFareyLine m n L → p₀ ∉ L := by
    intro L hL hpL
    exact hp₀.2 (mem_iUnion₂.mpr ⟨L, hL, hpL⟩)
  -- Finite universe of candidate Farey line triples
  let U : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
  let V : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)
  let W : Finset ℤ := Finset.Icc (-((m : ℤ) + (n : ℤ))) ((m : ℤ) + (n : ℤ))
  let Ffarey : Finset LineCoeff :=
    (U ×ˢ (V ×ˢ W)).filter fun t =>
      (t.1 ≠ 0 ∨ t.2.1 ≠ 0) ∧ IsFareyLine m n (lineOf t) ∧ 0 < evalL t p₀
  let F : Finset LineCoeff := boxLines ∪ Ffarey
  -- Basic properties of F
  have hF_nz : ∀ t ∈ F, t.1 ≠ 0 ∨ t.2.1 ≠ 0 := by
    intro t ht
    rw [Finset.mem_union] at ht
    rcases ht with hb | hf
    · simp only [boxLines, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> decide
    · exact (Finset.mem_filter.mp hf).2.1
  have hF_pos_p₀ : ∀ t ∈ F, 0 < evalL t p₀ := by
    intro t ht
    rw [Finset.mem_union] at ht
    rcases ht with hb | hf
    · rcases hp₀_sq with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      simp only [boxLines, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> simp [evalL] <;> linarith
    · exact (Finset.mem_filter.mp hf).2.2.2
  have hF_ne_zero_on_face : ∀ t ∈ F, ∀ q ∈ faceRegion m n, evalL t q ≠ 0 := by
    intro t ht q hq
    rw [Finset.mem_union] at ht
    rcases ht with hb | hf
    · rcases hq.1 with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      simp only [boxLines, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> simp [evalL] <;> linarith
    · have hFL : IsFareyLine m n (lineOf t) := (Finset.mem_filter.mp hf).2.2.1
      intro h0
      exact hq.2 (mem_iUnion₂.mpr ⟨lineOf t, hFL, h0⟩)
  -- Define open polytope P and closed polytope K
  let P : Set (ℝ × ℝ) := {q | ∀ t ∈ F, 0 < evalL t q}
  let K : Set (ℝ × ℝ) := {q | ∀ t ∈ F, 0 ≤ evalL t q}
  have hp₀_P : p₀ ∈ P := hF_pos_p₀
  have hP_sub_face : P ⊆ faceRegion m n := by
    intro q hq
    refine ⟨?_, ?_⟩
    · have h1 : 0 < evalL (1, 0, 0) q := hq (1, 0, 0) (Finset.mem_union_left _ (by simp [boxLines]))
      have h2 : 0 < evalL (-1, 0, 1) q := hq (-1, 0, 1) (Finset.mem_union_left _ (by simp [boxLines]))
      have h3 : 0 < evalL (0, 1, 0) q := hq (0, 1, 0) (Finset.mem_union_left _ (by simp [boxLines]))
      have h4 : 0 < evalL (0, -1, 1) q := hq (0, -1, 1) (Finset.mem_union_left _ (by simp [boxLines]))
      simp only [evalL, Int.cast_one, Int.cast_zero, Int.cast_neg, one_mul, zero_mul, add_zero,
        zero_add, neg_mul] at h1 h2 h3 h4
      exact ⟨⟨h1, by linarith⟩, ⟨h3, by linarith⟩⟩
    · intro hmem
      rw [mem_iUnion₂] at hmem
      obtain ⟨L, hL, hqL⟩ := hmem
      rcases hL with ⟨u, v, w, hne, hu, hv, rfl, hmeet⟩
      have hw : |w| ≤ (m : ℤ) + (n : ℤ) := coeff_w_bound m n u v w hu hv hmeet
      have hp₀_ne : evalL (u, v, w) p₀ ≠ 0 := by
        intro h0
        exact hp₀_avoid (lineOf (u, v, w)) ⟨u, v, w, hne, hu, hv, rfl, hmeet⟩ h0
      rcases lt_or_gt_of_ne hp₀_ne with hneg | hpos
      · let t : LineCoeff := negL (u, v, w)
        have htF : t ∈ F := by
          apply Finset.mem_union_right
          rw [Finset.mem_filter]
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [t, negL, U, V, W, Finset.mem_product, Finset.mem_Icc]
            rw [abs_le] at hu hv hw
            omega
          · simp only [t, negL]; omega
          · rw [lineOf_neg]; exact ⟨u, v, w, hne, hu, hv, rfl, hmeet⟩
          · rw [evalL_neg]; linarith
        have hqt : 0 < evalL t q := hq t htF
        have hqt0 : evalL t q = 0 := by rw [evalL_neg]; exact neg_eq_zero.mpr hqL
        linarith
      · have htF : (u, v, w) ∈ F := by
          apply Finset.mem_union_right
          rw [Finset.mem_filter]
          refine ⟨?_, hne, ⟨u, v, w, hne, hu, hv, rfl, hmeet⟩, hpos⟩
          simp only [U, V, W, Finset.mem_product, Finset.mem_Icc]
          rw [abs_le] at hu hv hw
          omega
        have hqt : 0 < evalL (u, v, w) q := hq (u, v, w) htF
        have hqt0 : evalL (u, v, w) q = 0 := hqL
        linarith
  have hP_convex : Convex ℝ P := by
    intro a ha b hb r s hr hs hrs t ht
    have hEq : r • a + s • b = (1 - s) • a + s • b := by
      have : r = 1 - s := by linarith
      rw [this]
    change 0 < evalL t (r • a + s • b)
    rw [hEq, evalL_combo]
    have ha' : 0 < evalL t a := ha t ht
    have hb' : 0 < evalL t b := hb t ht
    have hr' : 0 ≤ 1 - s := by linarith
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · nlinarith
    · nlinarith
  -- Step 1: connectedComponentIn (faceRegion m n) p₀ = P
  have hC_eq_P : connectedComponentIn (faceRegion m n) p₀ = P := by
    apply Subset.antisymm
    · intro q hq t ht
      by_contra hle
      push Not at hle
      have hq_ne : evalL t q ≠ 0 := hF_ne_zero_on_face t ht q (connectedComponentIn_subset _ _ hq)
      have hq_lt : evalL t q < 0 := lt_of_le_of_ne hle hq_ne
      have hp_gt : 0 < evalL t p₀ := hF_pos_p₀ t ht
      have himg_pre : IsPreconnected (evalL t '' connectedComponentIn (faceRegion m n) p₀) :=
        isPreconnected_connectedComponentIn.image (evalL t) (continuous_evalL t).continuousOn
      have h0_mem : (0 : ℝ) ∈ evalL t '' connectedComponentIn (faceRegion m n) p₀ :=
        himg_pre.Icc_subset ⟨q, hq, rfl⟩ ⟨p₀, mem_connectedComponentIn hp₀, rfl⟩
          ⟨le_of_lt hq_lt, le_of_lt hp_gt⟩
      obtain ⟨x, hxC, hx0⟩ := h0_mem
      exact hF_ne_zero_on_face t ht x (connectedComponentIn_subset _ _ hxC) hx0
    · exact hP_convex.isPreconnected.subset_connectedComponentIn hp₀_P hP_sub_face
  -- Step 2: closure P = K
  have hK_closed : IsClosed K := by
    have hEq : K = ⋂ t ∈ F, {q : ℝ × ℝ | 0 ≤ evalL t q} := by ext q; simp [K]
    rw [hEq]
    exact isClosed_biInter fun t _ => isClosed_le continuous_const (continuous_evalL t)
  have hP_open : IsOpen P := by
    have hEq : P = ⋂ t ∈ F, {q : ℝ × ℝ | 0 < evalL t q} := by ext q; simp [P]
    rw [hEq]
    exact F.finite_toSet.isOpen_biInter fun t _ => isOpen_lt continuous_const (continuous_evalL t)
  have hcl_P : closure P = K := by
    apply Subset.antisymm
    · exact closure_minimal (fun q hq t ht => le_of_lt (hq t ht)) hK_closed
    · intro q hq
      rw [Metric.mem_closure_iff]
      intro ε hε
      let r : ℝ := min (1 / 2) (ε / (2 * (dist q p₀ + 1)))
      have hr_pos : 0 < r := by
        apply lt_min (by norm_num)
        exact div_pos hε (by linarith [dist_nonneg (x := q) (y := p₀)])
      have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      refine ⟨(1 - r) • q + r • p₀, ?_, ?_⟩
      · intro t ht
        change 0 < evalL t ((1 - r) • q + r • p₀)
        rw [evalL_combo]
        have hqt : 0 ≤ evalL t q := hq t ht
        have hp₀t : 0 < evalL t p₀ := hF_pos_p₀ t ht
        nlinarith
      · have hsub : q - ((1 - r) • q + r • p₀) = r • (q - p₀) := by
          apply Prod.ext <;> simp <;> ring
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hr_pos), ← dist_eq_norm]
        have hr_le : r ≤ ε / (2 * (dist q p₀ + 1)) := min_le_right _ _
        have hden : 0 < 2 * (dist q p₀ + 1) := by linarith [dist_nonneg (x := q) (y := p₀)]
        have h1 : r * (2 * (dist q p₀ + 1)) ≤ ε := (le_div_iff₀ hden).mp hr_le
        nlinarith [dist_nonneg (x := q) (y := p₀)]
  rw [hC_eq_P, hcl_P]
  -- Step 3: Take an inclusion-minimal subfinset F' ⊆ F defining K
  obtain ⟨F', hF'_sub, hF'_K, hF'_min⟩ := exists_minimal_subfinset F
  have hF'_nz : ∀ t ∈ F', t.1 ≠ 0 ∨ t.2.1 ≠ 0 := fun t ht => hF_nz t (hF'_sub ht)
  -- For every t ∈ F', minimality gives a strict face-interior point q_t ∈ K
  have hface_pt : ∀ t ∈ F', ∃ q : ℝ × ℝ, evalL t q = 0 ∧ ∀ s ∈ F', s ≠ t → 0 < evalL s q := by
    intro t ht
    have hneq := hF'_min t ht
    have hsub : {q : ℝ × ℝ | ∀ s ∈ F', 0 ≤ evalL s q} ⊆
        {q : ℝ × ℝ | ∀ s ∈ F'.erase t, 0 ≤ evalL s q} :=
      fun q hq s hs => hq s (Finset.mem_of_mem_erase hs)
    have hnot_sub : ¬ ({q : ℝ × ℝ | ∀ s ∈ F'.erase t, 0 ≤ evalL s q} ⊆
        {q : ℝ × ℝ | ∀ s ∈ F', 0 ≤ evalL s q}) := fun h => hneq (Subset.antisymm h hsub)
    rw [Set.not_subset] at hnot_sub
    obtain ⟨r, hr_er, hr_not⟩ := hnot_sub
    have hrt_neg : evalL t r < 0 := by
      by_contra hge
      push Not at hge
      apply hr_not
      intro s hs
      by_cases hst : s = t
      · rw [hst]; exact hge
      · exact hr_er s (Finset.mem_erase.mpr ⟨hst, hs⟩)
    have hpt_pos : 0 < evalL t p₀ := hF_pos_p₀ t (hF'_sub ht)
    let lam : ℝ := evalL t p₀ / (evalL t p₀ - evalL t r)
    have hden : 0 < evalL t p₀ - evalL t r := by linarith
    have hlam0 : 0 < lam := div_pos hpt_pos hden
    have hlam1 : lam < 1 := (div_lt_one hden).mpr (by linarith)
    refine ⟨(1 - lam) • p₀ + lam • r, ?_, ?_⟩
    · rw [evalL_combo]
      dsimp only [lam]
      field_simp
      ring
    · intro s hs hst
      rw [evalL_combo]
      have hps : 0 < evalL s p₀ := hF_pos_p₀ s (hF'_sub hs)
      have hrs : 0 ≤ evalL s r := hr_er s (Finset.mem_erase.mpr ⟨hst, hs⟩)
      nlinarith
  -- Helper: any point with evalL s q > 0 for all s ∈ F' lies in P
  have hstrict_mem_P : ∀ q : ℝ × ℝ, (∀ s ∈ F', 0 < evalL s q) → q ∈ P := by
    intro q hq
    have hqK : q ∈ K := by
      change q ∈ {x : ℝ × ℝ | ∀ t ∈ F, 0 ≤ evalL t x}
      rw [← hF'_K]
      exact fun s hs => le_of_lt (hq s hs)
    intro t ht
    have hge : 0 ≤ evalL t q := hqK t ht
    by_contra hle
    have h0 : evalL t q = 0 := le_antisymm (not_lt.mp hle) hge
    -- Open ball around q lies in {s ∈ F' | 0 < evalL s} ⊆ K
    have hUopen : IsOpen {x : ℝ × ℝ | ∀ s ∈ F', 0 < evalL s x} := by
      have hEq : {x : ℝ × ℝ | ∀ s ∈ F', 0 < evalL s x} =
          ⋂ s ∈ F', {x : ℝ × ℝ | 0 < evalL s x} := by ext x; simp
      rw [hEq]
      exact F'.finite_toSet.isOpen_biInter fun s _ => isOpen_lt continuous_const (continuous_evalL s)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hUopen q hq
    let d : ℝ × ℝ := (-(t.1 : ℝ), -(t.2.1 : ℝ))
    have hd_norm : 0 < ‖d‖ := by
      rw [norm_pos_iff]
      intro hd0
      have h1 : t.1 = 0 := by simpa [d] using congrArg Prod.fst hd0
      have h2 : t.2.1 = 0 := by simpa [d] using congrArg Prod.snd hd0
      rcases hF_nz t ht with h | h
      · exact h h1
      · exact h h2
    let ε : ℝ := δ / (2 * ‖d‖)
    have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
    let q' : ℝ × ℝ := (q.1 + ε * d.1, q.2 + ε * d.2)
    have hq'_ball : q' ∈ Metric.ball q δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : q' - q = ε • d := by apply Prod.ext <;> simp [q']
      rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos)]
      dsimp only [ε]
      have : δ / (2 * ‖d‖) * ‖d‖ = δ / 2 := by field_simp
      linarith
    have hq'_K : q' ∈ K := by
      change q' ∈ {x : ℝ × ℝ | ∀ t ∈ F, 0 ≤ evalL t x}
      rw [← hF'_K]
      exact fun s hs => le_of_lt (hball hq'_ball s hs)
    have hq'_ge : 0 ≤ evalL t q' := hq'_K t ht
    have hq'_val : evalL t q' = -ε * ((t.1 : ℝ) ^ 2 + (t.2.1 : ℝ) ^ 2) := by
      unfold evalL at h0 ⊢
      dsimp only [q', d]
      linarith
    have hsq_pos : 0 < (t.1 : ℝ) ^ 2 + (t.2.1 : ℝ) ^ 2 := by
      rcases hF_nz t ht with h | h
      · have : (t.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
        positivity
      · have : (t.2.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
        positivity
    nlinarith
  -- Step 4: quadrant is injective on F', hence F'.card ≤ 4
  have hquad_inj : Set.InjOn quadrant (F' : Set LineCoeff) := by
    intro t₁ ht₁ t₂ ht₂ hqeq
    by_contra hne
    have ht₁F : t₁ ∈ F := hF'_sub ht₁
    have ht₂F : t₂ ∈ F := hF'_sub ht₂
    have hne₁ : t₁.1 ≠ 0 ∨ t₁.2.1 ≠ 0 := hF_nz t₁ ht₁F
    have hne₂ : t₂.1 ≠ 0 ∨ t₂.2.1 ≠ 0 := hF_nz t₂ ht₂F
    -- Show both t₁, t₂ satisfy |u| ≤ m and |v| ≤ n, and same-sign bounds give |u₁-u₂| ≤ m, |v₁-v₂| ≤ n
    have hcoeff_bd : ∀ t ∈ F, t ∈ boxLines ∨ (|t.1| ≤ (m : ℤ) ∧ |t.2.1| ≤ (n : ℤ)) := by
      intro t ht
      rw [Finset.mem_union] at ht
      rcases ht with hb | hf
      · exact Or.inl hb
      · right
        have hmem := (Finset.mem_filter.mp hf).1
        simp only [U, V, W, Finset.mem_product, Finset.mem_Icc] at hmem
        exact ⟨abs_le.mpr hmem.1, abs_le.mpr hmem.2.1⟩
    have hsub_bd : |t₁.1 - t₂.1| ≤ (m : ℤ) ∧ |t₁.2.1 - t₂.2.1| ≤ (n : ℤ) := by
      have hspec₁ := quadrant_spec t₁ hne₁
      have hspec₂ := quadrant_spec t₂ hne₂
      have hbd₁ := hcoeff_bd t₁ ht₁F
      have hbd₂ := hcoeff_bd t₂ ht₂F
      have hbox_only : ∀ t ∈ boxLines,
          (quadrant t = 0 → t = (1, 0, 0)) ∧
          (quadrant t = 1 → t = (0, 1, 0)) ∧
          (quadrant t = 2 → t = (-1, 0, 1)) ∧
          (quadrant t = 3 → t = (0, -1, 1)) := by
        intro t ht
        simp only [boxLines, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> decide
      generalize hq : quadrant t₁ = q
      fin_cases q
      · have hq₁ : quadrant t₁ = 0 := hq
        have hq₂ : quadrant t₂ = 0 := hqeq.symm.trans hq₁
        have hs₁ := hspec₁.1 hq₁
        have hs₂ := hspec₂.1 hq₂
        rcases hbd₁ with hb₁ | ⟨hu₁, hv₁⟩ <;> rcases hbd₂ with hb₂ | ⟨hu₂, hv₂⟩
        · exact absurd (((hbox_only t₁ hb₁).1 hq₁).trans ((hbox_only t₂ hb₂).1 hq₂).symm) hne
        · have he₁ := (hbox_only t₁ hb₁).1 hq₁; subst he₁
          dsimp only at hs₁ hs₂ ⊢; simp only [abs_le] at hu₂ hv₂ ⊢; omega
        · have he₂ := (hbox_only t₂ hb₂).1 hq₂; subst he₂
          dsimp only at hs₁ hs₂ ⊢; simp only [abs_le] at hu₁ hv₁ ⊢; omega
        · simp only [abs_le] at hu₁ hv₁ hu₂ hv₂ ⊢; omega
      · have hq₁ : quadrant t₁ = 1 := hq
        have hq₂ : quadrant t₂ = 1 := hqeq.symm.trans hq₁
        have hs₁ := hspec₁.2.1 hq₁
        have hs₂ := hspec₂.2.1 hq₂
        rcases hbd₁ with hb₁ | ⟨hu₁, hv₁⟩ <;> rcases hbd₂ with hb₂ | ⟨hu₂, hv₂⟩
        · exact absurd (((hbox_only t₁ hb₁).2.1 hq₁).trans ((hbox_only t₂ hb₂).2.1 hq₂).symm) hne
        · have he₁ := (hbox_only t₁ hb₁).2.1 hq₁; subst he₁
          dsimp only at hs₁ hs₂ ⊢; simp only [abs_le] at hu₂ hv₂ ⊢; omega
        · have he₂ := (hbox_only t₂ hb₂).2.1 hq₂; subst he₂
          dsimp only at hs₁ hs₂ ⊢; simp only [abs_le] at hu₁ hv₁ ⊢; omega
        · simp only [abs_le] at hu₁ hv₁ hu₂ hv₂ ⊢; omega
      · have hq₁ : quadrant t₁ = 2 := hq
        have hq₂ : quadrant t₂ = 2 := hqeq.symm.trans hq₁
        have hs₁ := hspec₁.2.2.1 hq₁
        have hs₂ := hspec₂.2.2.1 hq₂
        rcases hbd₁ with hb₁ | ⟨hu₁, hv₁⟩ <;> rcases hbd₂ with hb₂ | ⟨hu₂, hv₂⟩
        · exact absurd (((hbox_only t₁ hb₁).2.2.1 hq₁).trans ((hbox_only t₂ hb₂).2.2.1 hq₂).symm) hne
        · have he₁ := (hbox_only t₁ hb₁).2.2.1 hq₁; subst he₁
          dsimp only at hs₁ hs₂ ⊢; simp only [abs_le] at hu₂ hv₂ ⊢; omega
        · have he₂ := (hbox_only t₂ hb₂).2.2.1 hq₂; subst he₂
          dsimp only at hs₁ hs₂ ⊢; simp only [abs_le] at hu₁ hv₁ ⊢; omega
        · simp only [abs_le] at hu₁ hv₁ hu₂ hv₂ ⊢; omega
      · have hq₁ : quadrant t₁ = 3 := hq
        have hq₂ : quadrant t₂ = 3 := hqeq.symm.trans hq₁
        have hs₁ := hspec₁.2.2.2 hq₁
        have hs₂ := hspec₂.2.2.2 hq₂
        rcases hbd₁ with hb₁ | ⟨hu₁, hv₁⟩ <;> rcases hbd₂ with hb₂ | ⟨hu₂, hv₂⟩
        · exact absurd (((hbox_only t₁ hb₁).2.2.2 hq₁).trans ((hbox_only t₂ hb₂).2.2.2 hq₂).symm) hne
        · have he₁ := (hbox_only t₁ hb₁).2.2.2 hq₁; subst he₁
          dsimp only at hs₁ hs₂ ⊢; simp only [abs_le] at hu₂ hv₂ ⊢; omega
        · have he₂ := (hbox_only t₂ hb₂).2.2.2 hq₂; subst he₂
          dsimp only at hs₁ hs₂ ⊢; simp only [abs_le] at hu₁ hv₁ ⊢; omega
        · simp only [abs_le] at hu₁ hv₁ hu₂ hv₂ ⊢; omega
    -- Use face-interior points q₁, q₂ to build interior point p* ∈ P on line (subL t₁ t₂)
    obtain ⟨q₁, hq₁_0, hq₁_pos⟩ := hface_pt t₁ ht₁
    obtain ⟨q₂, hq₂_0, hq₂_pos⟩ := hface_pt t₂ ht₂
    have ha : 0 < evalL t₂ q₁ := hq₁_pos t₂ ht₂ (Ne.symm hne)
    have hb : 0 < evalL t₁ q₂ := hq₂_pos t₁ ht₁ hne
    let td : LineCoeff := subL t₁ t₂
    have htd_nz : td.1 ≠ 0 ∨ td.2.1 ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 : evalL td q₁ = (td.2.2 : ℝ) := by simp [evalL, hall.1, hall.2]
      have h2 : evalL td q₂ = (td.2.2 : ℝ) := by simp [evalL, hall.1, hall.2]
      have h1' : evalL td q₁ < 0 := by rw [evalL_sub, hq₁_0]; linarith
      have h2' : 0 < evalL td q₂ := by rw [evalL_sub, hq₂_0]; linarith
      linarith
    let μ : ℝ := evalL t₂ q₁ / (evalL t₂ q₁ + evalL t₁ q₂)
    have hden : 0 < evalL t₂ q₁ + evalL t₁ q₂ := add_pos ha hb
    have hμ0 : 0 < μ := div_pos ha hden
    have hμ1 : μ < 1 := (div_lt_one hden).mpr (by linarith)
    let pstar : ℝ × ℝ := (1 - μ) • q₁ + μ • q₂
    have hpstar_F' : ∀ s ∈ F', 0 < evalL s pstar := by
      intro s hs
      dsimp only [pstar]
      rw [evalL_combo]
      by_cases hs1 : s = t₁
      · rw [hs1, hq₁_0]; nlinarith
      · by_cases hs2 : s = t₂
        · rw [hs2, hq₂_0]; nlinarith
        · have h1 := hq₁_pos s hs hs1
          have h2 := hq₂_pos s hs hs2
          nlinarith
    have hpstar_P : pstar ∈ P := hstrict_mem_P pstar hpstar_F'
    have hpstar_face : pstar ∈ faceRegion m n := hP_sub_face hpstar_P
    have hpstar_L : evalL td pstar = 0 := by
      dsimp only [td, pstar]
      rw [evalL_sub, evalL_combo, evalL_combo, hq₁_0, hq₂_0]
      dsimp only [μ]
      field_simp
      ring
    have htd_farey : IsFareyLine m n (lineOf td) :=
      isFareyLine_of_interior m n td htd_nz hsub_bd.1 hsub_bd.2 pstar hpstar_face.1 hpstar_L
    exact hpstar_face.2 (mem_iUnion₂.mpr ⟨lineOf td, htd_farey, hpstar_L⟩)
  have hF'_card_le_4 : F'.card ≤ 4 := by
    have h1 := Finset.card_le_card_of_injOn quadrant (fun _ _ => Finset.mem_univ _) hquad_inj
    simpa using h1
  -- Step 5: Finiteness of extremePoints ℝ K via Cramer's rule
  let detL : LineCoeff × LineCoeff → ℤ := fun p => p.1.1 * p.2.2.1 - p.2.1 * p.1.2.1
  let cramer : LineCoeff × LineCoeff → ℝ × ℝ := fun p =>
    let d : ℝ := (detL p : ℝ)
    (((p.1.2.1 : ℝ) * (p.2.2.2 : ℝ) - (p.2.2.1 : ℝ) * (p.1.2.2 : ℝ)) / d,
     ((p.1.2.2 : ℝ) * (p.2.1 : ℝ) - (p.2.2.2 : ℝ) * (p.1.1 : ℝ)) / d)
  have hE_sub : K.extremePoints ℝ ⊆ (((F' ×ˢ F').filter fun p => detL p ≠ 0).image cramer : Set (ℝ × ℝ)) := by
    intro x hx
    have hx' : x ∈ ({q : ℝ × ℝ | ∀ t ∈ F', 0 ≤ evalL t q}).extremePoints ℝ := by
      rwa [hF'_K]
    obtain ⟨t₁, ht₁, t₂, ht₂, h0₁, h0₂, hdet⟩ := extremePoint_two_indep_active F' hF'_nz x hx'
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(t₁, t₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht₁, ht₂⟩, hdet⟩, ?_⟩
    have hdR : (detL (t₁, t₂) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdet
    unfold evalL at h0₁ h0₂
    apply Prod.ext
    · dsimp only [cramer]
      rw [div_eq_iff hdR]
      dsimp only [detL]
      push_cast
      linear_combination -(t₂.2.1 : ℝ) * h0₁ + (t₁.2.1 : ℝ) * h0₂
    · dsimp only [cramer]
      rw [div_eq_iff hdR]
      dsimp only [detL]
      push_cast
      linear_combination (t₂.1 : ℝ) * h0₁ - (t₁.1 : ℝ) * h0₂
  have hE_fin : (K.extremePoints ℝ).Finite :=
    (Finset.finite_toSet _).subset hE_sub
  let E : Finset (ℝ × ℝ) := hE_fin.toFinset
  have hE_ncard : (K.extremePoints ℝ).ncard = E.card := by
    rw [Set.ncard_eq_toFinset_card (K.extremePoints ℝ) hE_fin]
  -- Step 6: Double-counting gives E.card ≤ F'.card ≤ 4
  have hE_le_4 : E.card ≤ 4 := by
    have hE_mem : ∀ x ∈ E, x ∈ K.extremePoints ℝ := fun x hx => hE_fin.mem_toFinset.mp hx
    have hlow : 2 * E.card ≤ ∑ x ∈ E, (F'.filter fun t => evalL t x = 0).card := by
      calc
        2 * E.card = ∑ _ ∈ E, 2 := by simp [mul_comm]
        _ ≤ ∑ x ∈ E, (F'.filter fun t => evalL t x = 0).card := by
          apply Finset.sum_le_sum
          intro x hx
          have hx' : x ∈ ({q : ℝ × ℝ | ∀ t ∈ F', 0 ≤ evalL t q}).extremePoints ℝ := by
            rw [hF'_K]; exact hE_mem x hx
          obtain ⟨t₁, ht₁, t₂, ht₂, h0₁, h0₂, hdet⟩ :=
            extremePoint_two_indep_active F' hF'_nz x hx'
          have htne : t₁ ≠ t₂ := by
            intro heq; subst heq; exact hdet (by ring)
          have hsub2 : ({t₁, t₂} : Finset LineCoeff) ⊆ F'.filter fun t => evalL t x = 0 := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨ht₁, h0₁⟩
            · exact Finset.mem_filter.mpr ⟨ht₂, h0₂⟩
          calc
            2 = ({t₁, t₂} : Finset LineCoeff).card := (Finset.card_pair htne).symm
            _ ≤ (F'.filter fun t => evalL t x = 0).card := Finset.card_le_card hsub2
    have hswap : (∑ x ∈ E, (F'.filter fun t => evalL t x = 0).card) =
        ∑ t ∈ F', (E.filter fun x => evalL t x = 0).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hhigh : (∑ t ∈ F', (E.filter fun x => evalL t x = 0).card) ≤ 2 * F'.card := by
      calc
        ∑ t ∈ F', (E.filter fun x => evalL t x = 0).card ≤ ∑ _ ∈ F', 2 := by
          apply Finset.sum_le_sum
          intro t ht
          exact card_extremePoints_on_line_le_two hE_mem t (hF'_nz t ht)
        _ = 2 * F'.card := by simp [mul_comm]
    omega
  -- Step 7: Compactness + Krein-Milman gives 3 ≤ E.card
  have hK_sub_sq : K ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    intro q hq
    have h1 : 0 ≤ evalL (1, 0, 0) q := hq (1, 0, 0) (Finset.mem_union_left _ (by simp [boxLines]))
    have h2 : 0 ≤ evalL (-1, 0, 1) q := hq (-1, 0, 1) (Finset.mem_union_left _ (by simp [boxLines]))
    have h3 : 0 ≤ evalL (0, 1, 0) q := hq (0, 1, 0) (Finset.mem_union_left _ (by simp [boxLines]))
    have h4 : 0 ≤ evalL (0, -1, 1) q := hq (0, -1, 1) (Finset.mem_union_left _ (by simp [boxLines]))
    simp only [evalL, Int.cast_one, Int.cast_zero, Int.cast_neg, one_mul, zero_mul, add_zero,
      zero_add, neg_mul] at h1 h2 h3 h4
    exact ⟨⟨h1, by linarith⟩, ⟨h3, by linarith⟩⟩
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub_sq
  have hK_convex : Convex ℝ K := by
    intro a ha b hb r s hr hs hrs t ht
    have hEq : r • a + s • b = (1 - s) • a + s • b := by
      have : r = 1 - s := by linarith
      rw [this]
    change 0 ≤ evalL t (r • a + s • b)
    rw [hEq, evalL_combo]
    have ha' : 0 ≤ evalL t a := ha t ht
    have hb' : 0 ≤ evalL t b := hb t ht
    nlinarith
  have hKM : closure (convexHull ℝ (K.extremePoints ℝ)) = K :=
    closure_convexHull_extremePoints hK_compact hK_convex
  have h3_le_E : 3 ≤ E.card := by
    by_contra hlt
    push Not at hlt
    have hline : ∃ (a b c : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧
        ∀ x ∈ K.extremePoints ℝ, a * x.1 + b * x.2 + c = 0 := by
      have hcard_le : E.card ≤ 2 := by omega
      rcases Nat.le_succ_iff.mp hcard_le with hle1 | heq2
      · rcases Nat.le_succ_iff.mp hle1 with hle0 | heq1
        · have hE0 : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle0)
          refine ⟨1, 0, 0, Or.inl one_ne_zero, ?_⟩
          intro x hx
          have : x ∈ E := hE_fin.mem_toFinset.mpr hx
          rw [hE0] at this
          exact absurd this (Finset.notMem_empty x)
        · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp heq1
          refine ⟨1, 0, -u.1, Or.inl one_ne_zero, ?_⟩
          intro x hx
          have : x ∈ E := hE_fin.mem_toFinset.mpr hx
          rw [hu, Finset.mem_singleton] at this
          rw [this]; ring
      · obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp heq2
        refine ⟨v.2 - u.2, -(v.1 - u.1), u.2 * v.1 - u.1 * v.2, ?_, ?_⟩
        · by_contra hall
          push Not at hall
          apply huv
          apply Prod.ext <;> linarith
        · intro x hx
          have : x ∈ E := hE_fin.mem_toFinset.mpr hx
          rw [huv_eq, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> ring
    obtain ⟨a, b, c, hab, hE_line⟩ := hline
    let H : Set (ℝ × ℝ) := {q | a * q.1 + b * q.2 + c = 0}
    have hH_convex : Convex ℝ H := by
      intro x hx y hy r s hr hs hrs
      show a * (r • x + s • y).1 + b * (r • x + s • y).2 + c = 0
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have hx' : a * x.1 + b * x.2 + c = 0 := hx
      have hy' : a * y.1 + b * y.2 + c = 0 := hy
      linear_combination r * hx' + s * hy' - c * hrs
    have hH_closed : IsClosed H :=
      isClosed_eq (by fun_prop) continuous_const
    have hK_sub_H : K ⊆ H := by
      rw [← hKM]
      exact closure_minimal (convexHull_min hE_line hH_convex) hH_closed
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hP_open p₀ hp₀_P
    have hP_sub_K : P ⊆ K := fun q hq t ht => le_of_lt (hq t ht)
    have h0 : a * p₀.1 + b * p₀.2 + c = 0 := hK_sub_H (hP_sub_K hp₀_P)
    have hpx_ball : (p₀.1 + δ / 2, p₀.2) ∈ Metric.ball p₀ δ := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [add_sub_cancel_left, sub_self, abs_zero]
      rw [abs_of_pos (by positivity)]
      exact max_lt (by linarith) hδ_pos
    have hpy_ball : (p₀.1, p₀.2 + δ / 2) ∈ Metric.ball p₀ δ := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [add_sub_cancel_left, sub_self, abs_zero]
      rw [abs_of_pos (by positivity)]
      exact max_lt hδ_pos (by linarith)
    have hxH : a * (p₀.1 + δ / 2) + b * p₀.2 + c = 0 := hK_sub_H (hP_sub_K (hball hpx_ball))
    have hyH : a * p₀.1 + b * (p₀.2 + δ / 2) + c = 0 := hK_sub_H (hP_sub_K (hball hpy_ball))
    have ha0 : a * (δ / 2) = 0 := by linarith
    have hb0 : b * (δ / 2) = 0 := by linarith
    have hd2 : δ / 2 ≠ 0 := by positivity
    rcases hab with ha_ne | hb_ne
    · exact (mul_ne_zero ha_ne hd2) ha0
    · exact (mul_ne_zero hb_ne hd2) hb0
  rw [hE_ncard]
  omega

end OMA.P_mo_261530

theorem OMA.solution : type_of% @OMA.S_mo_261530.main :=
  OMA.P_mo_261530.proof_main

-- check re-trigger
