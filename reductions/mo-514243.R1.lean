import OMAStatements.S_mo_514243
import Mathlib

/-! Reduction of mo-514243 to the near-centre down-sets.

For b ≠ 0 a side `a r + b k < c` meets every row `r` in a prefix or a suffix of `κ r` cells, and
  side sum - half total = Σ_{r=2}^{R} D(r, κ r),  D(r, j) = Σ_{s ≤ j} C(r, s) - 2^(r-1),  R = n+1.
(b = 0 is tilted slightly.) Lines of slope 0..1 give sequences with steps 0/1 (Case I, proved
here by a column count). The other lines give, up to complement, a full-row prefix followed by
nonincreasing counts (Case II, down-sets with strictly decreasing column heights). In Case II,
write a = κ R and b = κ (R-1). If a + b ≥ R the sum is positive. If a + b ∈ {R-2, R-1}, the
last two rows merge into one row of R-1 rows (Pascal plus antisymmetry), so induction applies.
If a + b ≤ R-3 and a is small (Σ_{s<a} C(R-1,s) < C(R-1,a+1) + R - 1), the sum is negative.
H1 (R even) and H2 (R odd) are the remaining near-centre case: a + b ≤ R-3 with a near (R-3)/2.
Tested: an exhaustive search over all Case II down-sets (every strict partition with parts
≤ R-1, a superset of these hypotheses) finds no zero sum for R ≤ 120, and the residue
sequences themselves were enumerated for R ≤ 17.
-/
namespace OMA.R_mo_514243_R1

/- The near-centre Case II sums are nonzero, R even. -/
def H1 : Prop := ∀ R : ℕ, 3 ≤ R → R % 2 = 0 → ∀ κ : ℕ → ℕ,
  (∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) →
  (∀ r, 2 ≤ r → r < R → κ (r + 1) ≤ κ r ∨ (κ r = r - 1 ∧ κ (r + 1) = r)) →
  κ R + κ (R - 1) + 3 ≤ R →
  ((R - 1).choose (κ R + 1) : ℤ) + R - 1 ≤ ∑ s ∈ Finset.range (κ R - 1 + 1), ((R - 1).choose s : ℤ) →
  (∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range (κ r + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) ≠ 0

/- The near-centre Case II sums are nonzero, R odd. -/
def H2 : Prop := ∀ R : ℕ, 3 ≤ R → R % 2 = 1 → ∀ κ : ℕ → ℕ,
  (∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) →
  (∀ r, 2 ≤ r → r < R → κ (r + 1) ≤ κ r ∨ (κ r = r - 1 ∧ κ (r + 1) = r)) →
  κ R + κ (R - 1) + 3 ≤ R →
  ((R - 1).choose (κ R + 1) : ℤ) + R - 1 ≤ ∑ s ∈ Finset.range (κ R - 1 + 1), ((R - 1).choose s : ℤ) →
  (∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range (κ r + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) ≠ 0

open OMA.S_mo_514243

lemma mem_cells {n : ℕ} {q : ℕ × ℕ} (hq : q ∈ cells n) :
    2 ≤ q.1 ∧ q.1 ≤ n + 1 ∧ 1 ≤ q.2 ∧ q.2 < q.1 := by
  simp only [cells, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_range] at hq
  omega

lemma sum_cells (n : ℕ) (F : ℕ × ℕ → ℤ) :
    ∑ q ∈ cells n, F q = ∑ r ∈ Finset.Icc 2 (n + 1), ∑ k ∈ Finset.Ico 1 r, F (r, k) := by
  unfold cells
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_Icc] at hr
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

lemma row_aux (r : ℕ) (hr : 2 ≤ r) (x : ℝ) (K : ℕ)
    (hK : ((Finset.Ico 1 r).filter fun k : ℕ => (k : ℝ) < x).card = K) :
    ∑ k ∈ Finset.Ico 1 r, (2 * (if (k : ℝ) < x then (r.choose k : ℤ) else 0) - r.choose k)
      = 2 * ((∑ s ∈ Finset.range (K + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) := by
  have e : (Finset.Ico 1 r).filter (fun k : ℕ => (k : ℝ) < x)
      = Finset.Ico 1 (max 1 (min r ⌈x⌉₊)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico, ← Nat.lt_ceil]
    omega
  have hk : K = max 1 (min r ⌈x⌉₊) - 1 := by
    rw [← hK, e, Nat.card_Ico]
  have hf : (Finset.Ico 1 r).filter (fun k : ℕ => (k : ℝ) < x) = Finset.Ico 1 (K + 1) := by
    rw [e, hk]
    congr 1
    omega
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, hf]
  have s1 := Finset.sum_Ico_eq_sub (fun s => (r.choose s : ℤ)) (show 1 ≤ K + 1 by omega)
  have s2 := Finset.sum_Ico_eq_sub (fun s => (r.choose s : ℤ)) (show 1 ≤ r by omega)
  have s3 : ∑ s ∈ Finset.range (r + 1), (r.choose s : ℤ) = 2 ^ r := by
    exact_mod_cast Nat.sum_range_choose r
  rw [Finset.sum_range_succ, Nat.choose_self] at s3
  have p : (2 : ℤ) ^ r = 2 * 2 ^ (r - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  simp only [Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one] at s1 s2
  rw [s1, s2]
  push_cast at s3
  linarith

lemma row (r : ℕ) (hr : 2 ≤ r) (x : ℝ) :
    ∑ k ∈ Finset.Ico 1 r, (2 * (if (k : ℝ) < x then (r.choose k : ℤ) else 0) - r.choose k)
      = 2 * ((∑ s ∈ Finset.range (((((Finset.Ico 1 r).filter fun k : ℕ => (k : ℝ) < x).card)) + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) :=
  row_aux r hr x _ rfl

lemma pos_case (h : (∀ R : ℕ, 2 ≤ R → ∀ α β : ℝ, (∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range ((((Finset.Ico 1 r).filter fun k : ℕ => (k : ℝ) < α * r + β).card) + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) ≠ 0)) (n : ℕ) (hn : 1 ≤ n) (a b c : ℝ) (hb : 0 < b)
    (hon : ∀ q ∈ cells n, a * q.1 + b * q.2 ≠ c)
    (heq : ∑ q ∈ cells n, (if a * q.1 + b * q.2 < c then q.1.choose q.2 else 0) =
      ∑ q ∈ cells n, (if c < a * q.1 + b * q.2 then q.1.choose q.2 else 0)) : False := by
  have iffP : ∀ q : ℕ × ℕ, ((q.2 : ℝ) < (-a / b) * q.1 + c / b) ↔ a * q.1 + b * q.2 < c := by
    intro q
    rw [show (-a / b) * (q.1 : ℝ) + c / b = (c - a * q.1) / b by field_simp; ring,
      lt_div_iff₀ hb]
    constructor <;> intro <;> linarith
  have h1 : ∑ q ∈ cells n, (if a * q.1 + b * q.2 < c then (q.1.choose q.2 : ℤ) else 0) =
      ∑ q ∈ cells n, (if c < a * q.1 + b * q.2 then (q.1.choose q.2 : ℤ) else 0) := by
    have := congrArg (Nat.cast : ℕ → ℤ) heq
    push_cast at this
    exact this
  have e : ∀ q ∈ cells n,
      (2 * (if (q.2 : ℝ) < (-a / b) * q.1 + c / b then (q.1.choose q.2 : ℤ) else 0)
        - q.1.choose q.2) =
      (if a * q.1 + b * q.2 < c then (q.1.choose q.2 : ℤ) else 0) -
        (if c < a * q.1 + b * q.2 then (q.1.choose q.2 : ℤ) else 0) := by
    intro q hq
    by_cases hP : a * q.1 + b * q.2 < c
    · have hQ : ¬ c < a * q.1 + b * q.2 := by linarith
      rw [if_pos ((iffP q).mpr hP), if_pos hP, if_neg hQ]
      ring
    · have hQ : c < a * q.1 + b * q.2 := lt_of_le_of_ne (not_lt.mp hP) (hon q hq).symm
      have hX : ¬ (q.2 : ℝ) < (-a / b) * q.1 + c / b := fun h => hP ((iffP q).mp h)
      rw [if_neg hX, if_neg hP, if_pos hQ]
      ring
  have h2 : ∑ q ∈ cells n,
      (2 * (if (q.2 : ℝ) < (-a / b) * q.1 + c / b then (q.1.choose q.2 : ℤ) else 0)
        - q.1.choose q.2) = 0 := by
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, h1, sub_self]
  rw [sum_cells] at h2
  rw [Finset.sum_congr rfl (fun r hr => row r (Finset.mem_Icc.mp hr).1 ((-a / b) * r + c / b)),
    ← Finset.mul_sum] at h2
  exact h (n + 1) (by omega) (-a / b) (c / b) (by linarith)

/-- TO PROVE (helper): the problem statement follows from the core. -/
theorem main_of_core (h : (∀ R : ℕ, 2 ≤ R → ∀ α β : ℝ, (∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range ((((Finset.Ico 1 r).filter fun k : ℕ => (k : ℝ) < α * r + β).card) + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) ≠ 0)) : ¬ ∃ n : ℕ, 1 ≤ n ∧ ∃ a b c : ℝ,
    (∀ q ∈ cells n, a * q.1 + b * q.2 ≠ c) ∧
    ∑ q ∈ cells n, (if a * q.1 + b * q.2 < c then q.1.choose q.2 else 0) =
      ∑ q ∈ cells n, (if c < a * q.1 + b * q.2 then q.1.choose q.2 else 0) := by
  rintro ⟨n, hn, a, b, c, hon, heq⟩
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have i1 : ∀ q : ℕ × ℕ, (-a * q.1 + -b * q.2 < -c ↔ c < a * q.1 + b * q.2) := by
      intro q; constructor <;> intro <;> linarith
    have i2 : ∀ q : ℕ × ℕ, (-c < -a * q.1 + -b * q.2 ↔ a * q.1 + b * q.2 < c) := by
      intro q; constructor <;> intro <;> linarith
    refine pos_case h n hn (-a) (-b) (-c) (by linarith) ?_ ?_
    · intro q hq hc
      exact hon q hq (by linarith)
    · simp only [i1, i2]
      exact heq.symm
  · subst hb
    obtain ⟨r0, hr0, hmin⟩ := (Finset.Icc 2 (n + 1)).exists_min_image
      (fun r : ℕ => |a * r - c|) ⟨2, Finset.mem_Icc.mpr ⟨le_refl 2, by omega⟩⟩
    have hδ : 0 < |a * r0 - c| := by
      have := hon (r0, 1) (by
        simp only [cells, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        rw [Finset.mem_Icc] at hr0 ⊢
        omega)
      apply abs_pos.mpr
      intro h0
      apply this
      simp only [Nat.cast_one]
      linarith
    set δ := |a * r0 - c|
    have key : ∀ q ∈ cells n, |a * q.1 - c| > δ / (n + 2) * q.2 ∧ 0 ≤ δ / (n + 2) * q.2 := by
      intro q hq
      obtain ⟨h1, h2, h3, h4⟩ := mem_cells hq
      have hm := hmin q.1 (Finset.mem_Icc.mpr ⟨h1, h2⟩)
      have hq2 : (q.2 : ℝ) < n + 2 := by exact_mod_cast (show q.2 < n + 2 by omega)
      have hpos : (0 : ℝ) < n + 2 := by positivity
      constructor
      · have : δ / (n + 2) * q.2 < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
          exact mul_lt_mul_of_pos_left hq2 hδ
        linarith
      · positivity
    have i1 : ∀ q ∈ cells n,
        (a * q.1 + δ / (n + 2) * q.2 < c ↔ a * q.1 + 0 * q.2 < c) ∧
        (c < a * q.1 + δ / (n + 2) * q.2 ↔ c < a * q.1 + 0 * q.2) ∧
        a * q.1 + δ / (n + 2) * q.2 ≠ c := by
      intro q hq
      obtain ⟨k1, k2⟩ := key q hq
      rcases lt_or_ge (a * q.1 - c) 0 with hs | hs
      · rw [abs_of_neg hs] at k1
        refine ⟨⟨fun _ => by linarith, fun _ => by linarith⟩,
          ⟨fun _ => by linarith, fun _ => by linarith⟩, by intro; linarith⟩
      · rw [abs_of_nonneg hs] at k1
        refine ⟨⟨fun _ => by linarith, fun _ => by linarith⟩,
          ⟨fun _ => by linarith, fun _ => by linarith⟩, by intro; linarith⟩
    refine pos_case h n hn a (δ / (n + 2)) c (by positivity) (fun q hq => (i1 q hq).2.2) ?_
    rw [Finset.sum_congr rfl (fun q hq => if_congr (i1 q hq).1 rfl rfl),
      Finset.sum_congr rfl (fun q hq => if_congr (i1 q hq).2.1 rfl rfl)]
    exact heq
  · exact pos_case h n hn a b c hb hon heq

theorem kap_int (x : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    ((((Finset.Ico 1 r).filter fun k : ℕ => (k : ℝ) < x).card) : ℤ) = max 0 (min ((r : ℤ) - 1) (⌈x⌉ - 1)) := by
  have hf : (Finset.Ico 1 r).filter (fun k : ℕ => (k : ℝ) < x)
      = Finset.Ico 1 (max 1 (min r ⌈x⌉₊)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Ico, ← Nat.lt_ceil]; omega
  rw [hf, Nat.card_Ico, ← Int.ceil_toNat]
  omega

theorem caseI_of (R : ℕ) (c : ℕ → ℤ) (κ : ℕ → ℕ)
    (hκ : ∀ r, 1 ≤ r → (κ r : ℤ) = max 0 (min ((r : ℤ) - 1) (c r - 1)))
    (h1 : ∀ r, c r ≤ c (r + 1)) (h2 : ∀ r, c (r + 1) ≤ c r + 1)
    (h3 : ∀ r, c (r + 2) ≤ c r + 1) : ((∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < R → κ r ≤ κ (r + 1) ∧ κ (r + 1) ≤ κ r + 1) ∧ (∀ r, 2 ≤ r → r + 2 ≤ R → κ (r + 2) = κ r + 2 → κ (r + 2) = r + 1)) := by
  refine ⟨fun r hr _ => ?_, fun r hr _ => ?_, fun r hr _ => ?_⟩
  · have := hκ r (by omega); omega
  · have := hκ r (by omega); have := hκ (r + 1) (by omega)
    have := h1 r; have := h2 r
    push_cast at *; omega
  · intro he
    have := hκ r (by omega); have := hκ (r + 2) (by omega)
    have := h3 r
    push_cast at *; omega

theorem caseII_of (R : ℕ) (c : ℕ → ℤ) (κ : ℕ → ℕ)
    (hκ : ∀ r, 1 ≤ r → (κ r : ℤ) = max 0 (min ((r : ℤ) - 1) (c r - 1)))
    (h1 : ∀ r, c (r + 1) ≤ c r) : ((∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < R → κ (r + 1) ≤ κ r ∨ (κ r = r - 1 ∧ κ (r + 1) = r))) := by
  refine ⟨fun r hr _ => ?_, fun r hr _ => ?_⟩
  · have := hκ r (by omega); omega
  · have := hκ r (by omega); have := hκ (r + 1) (by omega)
    have := h1 r
    push_cast at *; omega

theorem sum_symm (n j : ℕ) :
    (∑ s ∈ Finset.range (n + 1), (n + j + 1).choose s)
      + ∑ s ∈ Finset.range (j + 1), (n + j + 1).choose s = 2 ^ (n + j + 1) := by
  have h := Nat.sum_range_choose (n + j + 1)
  rw [show n + j + 1 + 1 = (j + 1) + (n + 1) by ring, Finset.sum_range_add] at h
  have h2 : ∑ k ∈ Finset.range (n + 1), (n + j + 1).choose (j + 1 + k)
      = ∑ k ∈ Finset.range (n + 1), (n + j + 1).choose k := by
    calc ∑ k ∈ Finset.range (n + 1), (n + j + 1).choose (j + 1 + k)
        = ∑ k ∈ Finset.range (n + 1), (n + j + 1).choose (n + 1 - 1 - k) := by
          apply Finset.sum_congr rfl
          intro k hk
          simp only [Finset.mem_range] at hk
          exact Nat.choose_symm_of_eq_add (by omega)
      _ = ∑ k ∈ Finset.range (n + 1), (n + j + 1).choose k :=
          Finset.sum_range_reflect (fun k => (n + j + 1).choose k) (n + 1)
  omega

theorem D_anti (r j : ℕ) (hj : j + 1 ≤ r) : ((∑ s ∈ Finset.range ((r - 1 - j) + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) = - ((∑ s ∈ Finset.range (j + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + j + 1 := ⟨r - 1 - j, by omega⟩
  have e : n + j + 1 - 1 - j = n := by omega
  rw [e]
  have h := sum_symm n j
  have h' : ((∑ s ∈ Finset.range (n + 1), (n + j + 1).choose s : ℕ) : ℤ)
      + ((∑ s ∈ Finset.range (j + 1), (n + j + 1).choose s : ℕ) : ℤ)
      = (2 : ℤ) ^ (n + j + 1) := by exact_mod_cast h
  push_cast at h'
  have e2 : n + j + 1 - 1 = n + j := by omega
  rw [e2]
  rw [pow_succ] at h'
  linarith

theorem core_of_cases
    (hI : ∀ R, 2 ≤ R → ∀ κ : ℕ → ℕ, ((∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < R → κ r ≤ κ (r + 1) ∧ κ (r + 1) ≤ κ r + 1) ∧ (∀ r, 2 ≤ r → r + 2 ≤ R → κ (r + 2) = κ r + 2 → κ (r + 2) = r + 1)) → (∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range ((κ r) + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) ≠ 0)
    (hII : ∀ R, 2 ≤ R → ∀ κ : ℕ → ℕ, ((∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < R → κ (r + 1) ≤ κ r ∨ (κ r = r - 1 ∧ κ (r + 1) = r))) → (∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range ((κ r) + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) ≠ 0) :
    (∀ R : ℕ, 2 ≤ R → ∀ α β : ℝ, (∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range ((((Finset.Ico 1 r).filter fun k : ℕ => (k : ℝ) < α * r + β).card) + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) ≠ 0) := by
  intro R hR α β
  set c : ℕ → ℤ := fun r => ⌈α * r + β⌉ with hc
  have hk : ∀ r : ℕ, 1 ≤ r → ((((Finset.Ico 1 r).filter fun k : ℕ => (k : ℝ) < (α * r + β)).card) : ℤ) = max 0 (min ((r : ℤ) - 1) (c r - 1)) :=
    fun r hr => kap_int _ r hr
  have hx1 : ∀ r : ℕ, α * ((r + 1 : ℕ) : ℝ) + β = (α * r + β) + α := by
    intro r; push_cast; ring
  have hx2 : ∀ r : ℕ, α * ((r + 2 : ℕ) : ℝ) + β = (α * r + β) + 2 * α := by
    intro r; push_cast; ring
  have hc1 : ∀ r : ℕ, c (r + 1) = ⌈(α * r + β) + α⌉ := fun r => by simp only [hc, hx1]
  have hc2 : ∀ r : ℕ, c (r + 2) = ⌈(α * r + β) + 2 * α⌉ := fun r => by simp only [hc, hx2]
  have hc0 : ∀ r : ℕ, c r + 1 = ⌈(α * r + β) + 1⌉ := fun r => by
    simp only [hc, Int.ceil_add_one]
  set c' : ℕ → ℤ := fun r => (r : ℤ) + 1 - c r with hc'
  have hkσ : ∀ r : ℕ, 1 ≤ r → (((fun r : ℕ => r - 1 - (((Finset.Ico 1 r).filter fun k : ℕ => (k : ℝ) < (α * r + β)).card)) r : ℕ) : ℤ)
      = max 0 (min ((r : ℤ) - 1) (c' r - 1)) := by
    intro r hr
    have := hk r hr
    simp only [hc']
    omega
  have hanti : (∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range (((fun r : ℕ => r - 1 - (((Finset.Ico 1 r).filter fun k : ℕ => (k : ℝ) < (α * r + β)).card)) r) + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)))
      = - ∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range (((((Finset.Ico 1 r).filter fun k : ℕ => (k : ℝ) < (α * r + β)).card)) + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [Finset.mem_Icc] at hr
    have := hk r (by omega)
    exact D_anti r _ (by omega)
  rcases le_total α 0 with ha | ha
  · apply hII R hR _ (caseII_of R c _ hk ?_)
    intro r; rw [hc1]; exact Int.ceil_mono (by linarith)
  rcases le_total α (1 / 2) with hb | hb
  · apply hI R hR _ (caseI_of R c _ hk ?_ ?_ ?_)
    · intro r; rw [hc1]; exact Int.ceil_mono (by linarith)
    · intro r; rw [hc1, hc0]; exact Int.ceil_mono (by linarith)
    · intro r; rw [hc2, hc0]; exact Int.ceil_mono (by linarith)
  rcases le_total α 1 with hd | hd
  · have := hI R hR _ (caseI_of R c' _ hkσ ?_ ?_ ?_)
    · rw [hanti] at this; intro h; exact this (by rw [h, neg_zero])
    · intro r
      have : c (r + 1) ≤ c r + 1 := by rw [hc1, hc0]; exact Int.ceil_mono (by linarith)
      simp only [hc']; push_cast; omega
    · intro r
      have : c r ≤ c (r + 1) := by rw [hc1]; exact Int.ceil_mono (by linarith)
      simp only [hc']; push_cast; omega
    · intro r
      have : c r + 1 ≤ c (r + 2) := by rw [hc2, hc0]; exact Int.ceil_mono (by linarith)
      simp only [hc']; push_cast; omega
  · have := hII R hR _ (caseII_of R c' _ hkσ ?_)
    · rw [hanti] at this; intro h; exact this (by rw [h, neg_zero])
    · intro r
      have : c r + 1 ≤ c (r + 1) := by rw [hc1, hc0]; exact Int.ceil_mono (by linarith)
      simp only [hc']; push_cast; omega

lemma D_succ (N j : ℕ) : ((∑ s ∈ Finset.range ((j + 1) + 1), (N.choose s : ℤ)) - 2 ^ (N - 1)) = ((∑ s ∈ Finset.range (j + 1), (N.choose s : ℤ)) - 2 ^ (N - 1)) + (N.choose (j + 1) : ℤ) := by
  rw [Finset.sum_range_succ]; ring

lemma sum_pascal (N j : ℕ) :
    (∑ s ∈ Finset.range (j + 1 + 1), ((N + 1).choose s : ℤ)) =
      (∑ s ∈ Finset.range (j + 1 + 1), (N.choose s : ℤ)) +
        ∑ s ∈ Finset.range (j + 1), (N.choose s : ℤ) := by
  induction j with
  | zero => simp [Finset.sum_range_succ]; ring
  | succ j ih =>
    have e1 : (∑ s ∈ Finset.range (j + 1 + 1 + 1), ((N + 1).choose s : ℤ)) =
        (∑ s ∈ Finset.range (j + 1 + 1), ((N + 1).choose s : ℤ)) +
          ((N + 1).choose (j + 1 + 1) : ℤ) := Finset.sum_range_succ _ _
    have e2 : (∑ s ∈ Finset.range (j + 1 + 1 + 1), (N.choose s : ℤ)) =
        (∑ s ∈ Finset.range (j + 1 + 1), (N.choose s : ℤ)) +
          (N.choose (j + 1 + 1) : ℤ) := Finset.sum_range_succ _ _
    have e3 : (∑ s ∈ Finset.range (j + 1 + 1), (N.choose s : ℤ)) =
        (∑ s ∈ Finset.range (j + 1), (N.choose s : ℤ)) +
          (N.choose (j + 1) : ℤ) := Finset.sum_range_succ _ _
    have e4 : (N + 1).choose (j + 1 + 1) = N.choose (j + 1) + N.choose (j + 1 + 1) :=
      Nat.choose_succ_succ' _ _
    rw [e1, ih, e2, e3, e4]; push_cast; ring

lemma D_pascal (N j : ℕ) (hN : 1 ≤ N) : ((∑ s ∈ Finset.range ((j + 1) + 1), ((N + 1).choose s : ℤ)) - 2 ^ ((N + 1) - 1)) = ((∑ s ∈ Finset.range ((j + 1) + 1), (N.choose s : ℤ)) - 2 ^ (N - 1)) + ((∑ s ∈ Finset.range (j + 1), (N.choose s : ℤ)) - 2 ^ (N - 1)) := by
  rw [sum_pascal]
  have : (2 : ℤ) ^ (N + 1 - 1) = 2 * 2 ^ (N - 1) := by
    rw [show N + 1 - 1 = (N - 1) + 1 by omega, pow_succ]; ring
  rw [this]; ring

lemma D_mono (N j k : ℕ) : ((∑ s ∈ Finset.range (j + 1), (N.choose s : ℤ)) - 2 ^ (N - 1)) ≤ ((∑ s ∈ Finset.range ((j + k) + 1), (N.choose s : ℤ)) - 2 ^ (N - 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, D_succ]
    have : (0 : ℤ) ≤ (N.choose (j + k + 1) : ℤ) := by positivity
    linarith

lemma D_half (m : ℕ) : ((∑ s ∈ Finset.range (m + 1), ((2 * m + 1).choose s : ℤ)) - 2 ^ ((2 * m + 1) - 1)) = 0 := by
  have h := Nat.sum_range_choose_halfway m
  have h' : (∑ i ∈ Finset.range (m + 1), ((2 * m + 1).choose i : ℤ)) = 4 ^ m := by
    exact_mod_cast h
  rw [h', Nat.add_sub_cancel, pow_mul]; norm_num

lemma D_nonpos (N j : ℕ) (h : 2 * j + 1 ≤ N) : ((∑ s ∈ Finset.range (j + 1), (N.choose s : ℤ)) - 2 ^ (N - 1)) ≤ 0 := by
  obtain ⟨m, hm | hm⟩ : ∃ m, N = 2 * m + 1 ∨ N = 2 * m + 2 := ⟨(N - 1) / 2, by omega⟩
  · have hj := D_mono N j (m - j)
    rw [show j + (m - j) = m by omega, hm, D_half] at hj
    rw [hm]; exact hj
  · rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have : j = 0 := by omega
      subst this; subst hm
      simp []
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have e := D_pascal (2 * (k + 1) + 1) k (by omega)
      have h0 := D_half (k + 1)
      have hm1 := D_mono (2 * (k + 1) + 1) k 1
      have hj := D_mono N j (k + 1 - j)
      rw [show j + (k + 1 - j) = k + 1 by omega] at hj
      rw [show 2 * (k + 1) + 1 + 1 = N by omega] at e
      linarith

lemma D_nonneg (N j : ℕ) (h1 : 1 ≤ N) (h : N ≤ 2 * j + 1) : 0 ≤ ((∑ s ∈ Finset.range (j + 1), (N.choose s : ℤ)) - 2 ^ (N - 1)) := by
  obtain ⟨m, hm | hm⟩ : ∃ m, N = 2 * m + 1 ∨ N = 2 * m + 2 := ⟨(N - 1) / 2, by omega⟩
  · have hj := D_mono N m (j - m)
    rw [show m + (j - m) = j by omega, hm, D_half] at hj
    rw [hm]; exact hj
  · have e := D_pascal (2 * m + 1) m (by omega)
    have e2 := D_succ (2 * m + 1) m
    have h0 := D_half m
    have hj := D_mono N (m + 1) (j - (m + 1))
    rw [show m + 1 + (j - (m + 1)) = j by omega] at hj
    rw [show 2 * m + 1 + 1 = N by omega] at e
    have : (0 : ℤ) ≤ ((2 * m + 1).choose (m + 1) : ℤ) := by positivity
    linarith

lemma D_center (k : ℕ) : ((∑ s ∈ Finset.range ((k + 1) + 1), ((2 * k + 2).choose s : ℤ)) - 2 ^ ((2 * k + 2) - 1)) = ((2 * k + 1).choose (k + 1) : ℤ) := by
  have e := D_pascal (2 * k + 1) k (by omega)
  have e2 := D_succ (2 * k + 1) k
  have h0 := D_half k
  rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega] at e
  linarith

lemma choose_gap : ∀ n κ : ℕ, 1 ≤ κ → κ + 1 ≤ n → n ≤ 2 * κ →
    n.choose (κ + 1) + κ ≤ n.choose κ := by
  intro n
  induction n with
  | zero => intro κ _ h _; omega
  | succ n ih =>
    intro κ h1 h2 h3
    rcases Nat.eq_or_lt_of_le h2 with h | h
    · have : κ = n := by omega
      subst this
      rw [Nat.choose_self, Nat.choose_succ_self_right]; omega
    · obtain ⟨k, rfl⟩ : ∃ k, κ = k + 1 := ⟨κ - 1, by omega⟩
      have ih' := ih (k + 1) (by omega) (by omega) (by omega)
      have r := Nat.choose_succ_right_eq n k
      have hnk : n - k ≤ k + 1 := by omega
      have hle : n.choose (k + 1) ≤ n.choose k :=
        Nat.le_of_mul_le_mul_right (by rw [r]; exact Nat.mul_le_mul_left _ hnk) (Nat.succ_pos k)
      rw [Nat.choose_succ_succ' n (k + 1), Nat.choose_succ_succ' n k]
      omega

theorem caseI_gen (Dg : ℕ → ℕ → ℤ) (hD : Dg = fun r j => (∑ s ∈ Finset.range (j + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) :
    ∀ (R : ℕ) (_ : 2 ≤ R) (κ : ℕ → ℕ) (_ : ((∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < R → κ r ≤ κ (r + 1) ∧ κ (r + 1) ≤ κ r + 1) ∧ (∀ r, 2 ≤ r → r + 2 ≤ R → κ (r + 2) = κ r + 2 → κ (r + 2) = r + 1))), (∑ r ∈ Finset.Icc 2 R, Dg r (κ r)) ≠ 0 := by
  have D_succ : ∀ (N j : ℕ), Dg N (j + 1) = Dg N j + (N.choose (j + 1) : ℤ) := by
    subst hD; exact @OMA.R_mo_514243_R1.D_succ
  have D_pascal : ∀ (N j : ℕ) (hN : 1 ≤ N), Dg (N + 1) (j + 1) = Dg N (j + 1) + Dg N j := by
    subst hD; exact @OMA.R_mo_514243_R1.D_pascal
  have D_nonpos : ∀ (N j : ℕ) (h : 2 * j + 1 ≤ N), Dg N j ≤ 0 := by
    subst hD; exact @OMA.R_mo_514243_R1.D_nonpos
  have D_nonneg : ∀ (N j : ℕ) (h1 : 1 ≤ N) (h : N ≤ 2 * j + 1), 0 ≤ Dg N j := by
    subst hD; exact @OMA.R_mo_514243_R1.D_nonneg
  have D_center : ∀ (k : ℕ), Dg (2 * k + 2) (k + 1) = ((2 * k + 1).choose (k + 1) : ℤ) := by
    subst hD; exact @OMA.R_mo_514243_R1.D_center
  intro R hR κ h
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ r, 2 ≤ r → r ≤ R → ∃ B M ℓ : ℕ,
      (∑ s ∈ Finset.Icc 2 r, Dg s (κ s)) = Dg (r + 1) (κ r + 1) - 1 - (B : ℤ) ∧
      (κ r = 0 → B = 0) ∧
      (1 ≤ κ r → ℓ ≤ r ∧ M = ℓ.choose (κ r + 1) ∧ 1 ≤ M ∧ M + κ r ≤ B + 1 ∧
        B + 2 ≤ κ r + 2 * M ∧ (ℓ = r → r = 2 ∨ κ (r - 1) + 1 = κ r)) := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base =>
      intro hR2
      have hk := h1 2 le_rfl hR2
      rcases (show κ 2 = 0 ∨ κ 2 = 1 by omega) with hk | hk
      · refine ⟨0, 0, 0, ?_, fun _ => rfl, fun h => by omega⟩
        rw [Finset.Icc_self, Finset.sum_singleton, hk]
        simp [hD, Finset.sum_range_succ]
      · refine ⟨1, 1, 2, ?_, fun h => by omega,
          fun _ => ⟨le_rfl, by rw [hk]; rfl, le_rfl, by omega, by omega, fun _ => Or.inl rfl⟩⟩
        rw [Finset.Icc_self, Finset.sum_singleton, hk]
        simp [hD, Finset.sum_range_succ]
    | succ r hr ih =>
      intro hr1
      obtain ⟨B, M, ℓ, hQ, h0, hb⟩ := ih (by omega)
      have hstep := h2 r hr (by omega)
      rw [Finset.sum_Icc_succ_top (by omega), hQ]
      rcases (show κ (r + 1) = κ r ∨ κ (r + 1) = κ r + 1 by omega) with hk | hk
      · refine ⟨B, M, ℓ, ?_, ?_, ?_⟩
        · rw [hk]
          have := D_pascal (r + 1) (κ r) (by omega)
          linarith
        · rw [hk]; exact h0
        · rw [hk]; intro h1k
          obtain ⟨a, b, c, d, e, _⟩ := hb h1k
          exact ⟨by omega, b, c, d, e, fun h => by omega⟩
      · refine ⟨B + (r + 1).choose (κ r + 1 + 1), (r + 1).choose (κ r + 1 + 1), r + 1, ?_,
          fun h => by omega, ?_⟩
        · rw [hk]
          have e1 := D_pascal (r + 1) (κ r + 1) (by omega)
          have e2 := D_succ (r + 1) (κ r + 1)
          push_cast
          linarith
        · rw [hk]; intro _
          have hM1 : 1 ≤ (r + 1).choose (κ r + 1 + 1) :=
            Nat.choose_pos (by have := h1 (r + 1) (by omega) hr1; omega)
          have hbd : (r + 1).choose (κ r + 1 + 1) + (κ r + 1) ≤
                B + (r + 1).choose (κ r + 1 + 1) + 1 ∧
              B + (r + 1).choose (κ r + 1 + 1) + 2 ≤
                κ r + 1 + 2 * (r + 1).choose (κ r + 1 + 1) := by
            rcases Nat.eq_zero_or_pos (κ r) with hz | hpos
            · have := h0 hz; omega
            · obtain ⟨hl, hMdef, hM, hlo, hup, hlast⟩ := hb hpos
              refine ⟨by omega, ?_⟩
              rcases Nat.eq_or_lt_of_le hl with hl' | hl'
              · have hfull : κ r = r - 1 := by
                  by_cases h22 : r = 2
                  · have := h1 2 le_rfl (by omega); rw [h22] at hpos ⊢; omega
                  · have hprev := (hlast hl').resolve_left h22
                    have := h3 (r - 1) (by omega) (by omega)
                      (by rw [show r - 1 + 2 = r + 1 by omega]; omega)
                    rw [show r - 1 + 2 = r + 1 by omega] at this
                    omega
                have : M = 1 := by
                  rw [hMdef, hl', show κ r + 1 = r by omega, Nat.choose_self]
                omega
              · have c1 : (ℓ + 1 + 1).choose (κ r + 1 + 1) =
                    (ℓ + 1).choose (κ r + 1) + (ℓ + 1).choose (κ r + 1 + 1) :=
                  Nat.choose_succ_succ' _ _
                have c2 : (ℓ + 1).choose (κ r + 1) = ℓ.choose (κ r) + ℓ.choose (κ r + 1) :=
                  Nat.choose_succ_succ' _ _
                have c3 : (ℓ + 1).choose (κ r + 1 + 1) =
                    ℓ.choose (κ r + 1) + ℓ.choose (κ r + 1 + 1) :=
                  Nat.choose_succ_succ' _ _
                have c4 : (ℓ + 1 + 1).choose (κ r + 1 + 1) ≤ (r + 1).choose (κ r + 1 + 1) :=
                  Nat.choose_le_choose _ (by omega)
                omega
          exact ⟨le_rfl, rfl, hM1, hbd.1, hbd.2, fun _ => Or.inr (by rw [Nat.add_sub_cancel])⟩
  obtain ⟨B, M, ℓ, hQ, h0, hb⟩ := key R hR le_rfl
  rw [hQ]
  have hkR := h1 R hR le_rfl
  have hB0 : (0 : ℤ) ≤ (B : ℤ) := by positivity
  rcases Nat.eq_zero_or_pos (κ R) with hz | hpos
  · rw [hz, h0 hz]
    have := D_nonpos (R + 1) (0 + 1) (by omega)
    intro hc; push_cast at hc; linarith
  obtain ⟨hl, hMdef, hM, hlo, hup, _⟩ := hb hpos
  obtain ⟨k, hk⟩ : ∃ k, κ R = k := ⟨_, rfl⟩
  rw [hk] at hMdef hlo hup hkR hpos ⊢
  by_cases hA : 2 * (k + 1) ≤ R
  · have := D_nonpos (R + 1) (k + 1) (by omega)
    intro hc; linarith
  by_cases hB : R = 2 * k + 1
  · have e := D_center k
    rw [show R + 1 = 2 * k + 2 by omega, e]
    rcases Nat.eq_or_lt_of_le hl with hl' | hl'
    · rw [hl', hB] at hMdef
      have hc : (M : ℤ) + k ≤ B + 1 := by exact_mod_cast hlo
      rw [hMdef] at hc
      intro hc'; linarith
    · have c1 : (2 * k + 1).choose (k + 1) = (2 * k).choose k + (2 * k).choose (k + 1) :=
        Nat.choose_succ_succ' _ _
      have c2 : ℓ.choose (k + 1) ≤ (2 * k).choose (k + 1) := Nat.choose_le_choose _ (by omega)
      have c3 := choose_gap (2 * k) k hpos (by omega) le_rfl
      have : B + 1 < (2 * k + 1).choose (k + 1) := by omega
      have hc : (B : ℤ) + 1 < ((2 * k + 1).choose (k + 1) : ℕ) := by exact_mod_cast this
      intro hc'; linarith
  · have e := D_succ (R + 1) k
    have hn := D_nonneg (R + 1) k (by omega) (by omega)
    have c1 : (R + 1).choose (k + 1) = R.choose k + R.choose (k + 1) :=
      Nat.choose_succ_succ' _ _
    have c2 : ℓ.choose (k + 1) ≤ R.choose (k + 1) := Nat.choose_le_choose _ hl
    have c3 := choose_gap R k hpos (by omega) (by omega)
    have : B + 1 < (R + 1).choose (k + 1) := by omega
    have hc : (B : ℤ) + 1 < ((R + 1).choose (k + 1) : ℕ) := by exact_mod_cast this
    intro hc'; linarith

theorem caseI (R : ℕ) (hR : 2 ≤ R) (κ : ℕ → ℕ) (h : ((∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < R → κ r ≤ κ (r + 1) ∧ κ (r + 1) ≤ κ r + 1) ∧ (∀ r, 2 ≤ r → r + 2 ≤ R → κ (r + 2) = κ r + 2 → κ (r + 2) = r + 1))) :
    (∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range ((κ r) + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) ≠ 0 := by
  revert R hR κ h
  exact caseI_gen (fun r j => (∑ s ∈ Finset.range (j + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) rfl

/-- Leg 2 result: the problem follows from the Case II sequence statement alone. -/
theorem main_of_caseII
    (hII : ∀ R, 2 ≤ R → ∀ κ : ℕ → ℕ, ((∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < R → κ (r + 1) ≤ κ r ∨ (κ r = r - 1 ∧ κ (r + 1) = r))) → (∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range ((κ r) + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) ≠ 0) :
    ¬ ∃ n : ℕ, 1 ≤ n ∧ ∃ a b c : ℝ,
      (∀ q ∈ cells n, a * q.1 + b * q.2 ≠ c) ∧
      ∑ q ∈ cells n, (if a * q.1 + b * q.2 < c then q.1.choose q.2 else 0) =
        ∑ q ∈ cells n, (if c < a * q.1 + b * q.2 then q.1.choose q.2 else 0) :=
  main_of_core (core_of_cases (fun R hR κ h => caseI R hR κ h) hII)

lemma D_le (n j k : ℕ) (h : j ≤ k) : ((∑ s ∈ Finset.range (j + 1), (n.choose s : ℤ)) - 2 ^ (n - 1)) ≤ ((∑ s ∈ Finset.range (k + 1), (n.choose s : ℤ)) - 2 ^ (n - 1)) := by
  have := D_mono n j (k - j)
  rwa [show j + (k - j) = k by omega] at this

lemma D_zero1 (n : ℕ) : ((∑ s ∈ Finset.range (0 + 1), ((n + 1).choose s : ℤ)) - 2 ^ ((n + 1) - 1)) = 1 - 2 ^ n := by
  simp []

lemma D_one (n : ℕ) : ((∑ s ∈ Finset.range (1 + 1), ((n + 1).choose s : ℤ)) - 2 ^ ((n + 1) - 1)) = (n : ℤ) + 2 - 2 ^ n := by
  simp [Finset.sum_range_succ]
  ring

lemma D_top1 (n : ℕ) : ((∑ s ∈ Finset.range (n + 1), ((n + 1).choose s : ℤ)) - 2 ^ ((n + 1) - 1)) = 2 ^ n - 1 := by
  have h := D_anti (n + 1) 0 (by omega)
  rw [show n + 1 - 1 - 0 = n by omega, D_zero1] at h
  linarith

lemma sum_mono (N : ℕ) (f g : ℕ → ℕ) (h : ∀ r, 2 ≤ r → r ≤ N → f r ≤ g r) :
    (∑ r ∈ Finset.Icc 2 N, ((∑ s ∈ Finset.range ((f r) + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) ≤ ∑ r ∈ Finset.Icc 2 N, ((∑ s ∈ Finset.range ((g r) + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) := by
  apply Finset.sum_le_sum
  intro r hr
  rw [Finset.mem_Icc] at hr
  exact D_le r _ _ (h r hr.1 hr.2)

theorem sum_full_gen (Dg : ℕ → ℕ → ℤ) (hD : Dg = fun r j => (∑ s ∈ Finset.range (j + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) :
    ∀ (N : ℕ) (_ : 1 ≤ N), (∑ r ∈ Finset.Icc 2 N, Dg r (r - 1)) = 2 ^ N - N - 1 := by
  have D_top1 : ∀ (n : ℕ), Dg (n + 1) n = 2 ^ n - 1 := by
    subst hD; exact @OMA.R_mo_514243_R1.D_top1
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel, D_top1]
    push_cast; ring

lemma sum_full (N : ℕ) (hN : 1 ≤ N) :
    (∑ r ∈ Finset.Icc 2 N, ((∑ s ∈ Finset.range ((r - 1) + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) = 2 ^ N - N - 1 := by
  revert N hN
  exact sum_full_gen (fun r j => (∑ s ∈ Finset.range (j + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) rfl

theorem sum_vert_gen (Dg : ℕ → ℕ → ℤ) (hD : Dg = fun r j => (∑ s ∈ Finset.range (j + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) :
    ∀ (N K : ℕ) (_ : 2 ≤ N), (∑ r ∈ Finset.Icc 2 N, Dg r (min (r - 1) K)) =
      Dg (N + 1) (min (N - 1) K + 1) - 1 - (min (N - 1) K : ℕ) := by
  have D_succ : ∀ (N j : ℕ), Dg N (j + 1) = Dg N j + (N.choose (j + 1) : ℤ) := by
    subst hD; exact @OMA.R_mo_514243_R1.D_succ
  have D_pascal : ∀ (N j : ℕ) (hN : 1 ≤ N), Dg (N + 1) (j + 1) = Dg N (j + 1) + Dg N j := by
    subst hD; exact @OMA.R_mo_514243_R1.D_pascal
  intro N K hN
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h
      simp [hD, Finset.sum_range_succ]
    · rw [show min (2 - 1) K = 1 by omega]
      simp [hD, Finset.sum_range_succ]
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
    by_cases hK : N ≤ K
    · rw [show min (N - 1) K = N - 1 by omega, show min N K = N by omega,
        show N - 1 + 1 = N by omega]
      have e1 := D_pascal (N + 1) N (by omega)
      have e2 := D_succ (N + 1) N
      rw [Nat.choose_self] at e2
      have c : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
      rw [c]; push_cast at e2 ⊢
      linarith
    · rw [show min (N - 1) K = K by omega, show min N K = K by omega]
      have e1 := D_pascal (N + 1) K (by omega)
      linarith

lemma sum_vert (N K : ℕ) (hN : 2 ≤ N) :
    (∑ r ∈ Finset.Icc 2 N, ((∑ s ∈ Finset.range ((min (r - 1) K) + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) =
      ((∑ s ∈ Finset.range ((min (N - 1) K + 1) + 1), ((N + 1).choose s : ℤ)) - 2 ^ ((N + 1) - 1)) - 1 - (min (N - 1) K : ℕ) := by
  revert N K hN
  exact sum_vert_gen (fun r j => (∑ s ∈ Finset.range (j + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) rfl

lemma down (R : ℕ) (κ : ℕ → ℕ) (h : ((∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < R → κ (r + 1) ≤ κ r ∨ (κ r = r - 1 ∧ κ (r + 1) = r)))) :
    ∀ d s, 2 ≤ s → s + d ≤ R → min (s - 1) (κ (s + d)) ≤ κ s := by
  intro d
  induction d with
  | zero => intro s _ _; exact min_le_right _ _
  | succ d ih =>
    intro s hs hd
    have ih' := ih s hs (by omega)
    have hst := h.2 (s + d) (by omega) (by omega)
    rw [show s + (d + 1) = s + d + 1 by omega]
    omega

lemma le_choose : ∀ m k : ℕ, 1 ≤ k → k + 1 ≤ m → m ≤ m.choose k := by
  intro m
  induction m with
  | zero => intro k _ h; omega
  | succ m ih =>
    intro k h1 h2
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.choose_succ_succ']
    rcases Nat.eq_or_lt_of_le h2 with h | h
    · have e : m = j + 1 := by omega
      subst e
      rw [Nat.choose_succ_self_right, Nat.choose_self]
    · have := ih (j + 1) (by omega) (by omega)
      have := Nat.choose_pos (show j ≤ m by omega)
      omega

lemma Q_split (N : ℕ) (hN : 1 ≤ N) (κ : ℕ → ℕ) :
    (∑ r ∈ Finset.Icc 2 (N + 2), ((∑ s ∈ Finset.range (κ r + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) = (∑ r ∈ Finset.Icc 2 N, ((∑ s ∈ Finset.range ((κ r) + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) + ((∑ s ∈ Finset.range ((κ (N + 1)) + 1), ((N + 1).choose s : ℤ)) - 2 ^ ((N + 1) - 1)) +
      ((∑ s ∈ Finset.range ((κ (N + 2)) + 1), ((N + 2).choose s : ℤ)) - 2 ^ ((N + 2) - 1)) := by
  rw [show N + 2 = N + 1 + 1 by omega, Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega)]

/-- (1) the last two rows reach at least R in total: the sum is positive -/
theorem pos_of_sum_ge_gen (Dg : ℕ → ℕ → ℤ) (hD : Dg = fun r j => (∑ s ∈ Finset.range (j + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) (Qg : ℕ → (ℕ → ℕ) → ℤ) (hQ : Qg = fun R (κ : ℕ → ℕ) => ∑ r ∈ Finset.Icc 2 R, Dg r (κ r)) :
    ∀ (R : ℕ) (_ : 3 ≤ R) (κ : ℕ → ℕ) (_ : ((∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < R → κ (r + 1) ≤ κ r ∨ (κ r = r - 1 ∧ κ (r + 1) = r)))) (_ : R ≤ κ R + κ (R - 1)), 0 < Qg R κ := by
  have D_anti : ∀ (r j : ℕ) (hj : j + 1 ≤ r), Dg r (r - 1 - j) = - Dg r j := by
    subst hQ; subst hD; exact @OMA.R_mo_514243_R1.D_anti
  have D_succ : ∀ (N j : ℕ), Dg N (j + 1) = Dg N j + (N.choose (j + 1) : ℤ) := by
    subst hQ; subst hD; exact @OMA.R_mo_514243_R1.D_succ
  have D_pascal : ∀ (N j : ℕ) (hN : 1 ≤ N), Dg (N + 1) (j + 1) = Dg N (j + 1) + Dg N j := by
    subst hQ; subst hD; exact @OMA.R_mo_514243_R1.D_pascal
  have D_le : ∀ (n j k : ℕ) (h : j ≤ k), Dg n j ≤ Dg n k := by
    subst hQ; subst hD; exact @OMA.R_mo_514243_R1.D_le
  have D_one : ∀ (n : ℕ), Dg (n + 1) 1 = (n : ℤ) + 2 - 2 ^ n := by
    subst hQ; subst hD; exact @OMA.R_mo_514243_R1.D_one
  have D_top1 : ∀ (n : ℕ), Dg (n + 1) n = 2 ^ n - 1 := by
    subst hQ; subst hD; exact @OMA.R_mo_514243_R1.D_top1
  have sum_mono : ∀ (N : ℕ) (f g : ℕ → ℕ) (h : ∀ r, 2 ≤ r → r ≤ N → f r ≤ g r), (∑ r ∈ Finset.Icc 2 N, Dg r (f r)) ≤ ∑ r ∈ Finset.Icc 2 N, Dg r (g r) := by
    subst hQ; subst hD; exact @OMA.R_mo_514243_R1.sum_mono
  have sum_full : ∀ (N : ℕ) (hN : 1 ≤ N), (∑ r ∈ Finset.Icc 2 N, Dg r (r - 1)) = 2 ^ N - N - 1 := by
    subst hQ; subst hD; exact @OMA.R_mo_514243_R1.sum_full
  have sum_vert : ∀ (N K : ℕ) (hN : 2 ≤ N), (∑ r ∈ Finset.Icc 2 N, Dg r (min (r - 1) K)) =
      Dg (N + 1) (min (N - 1) K + 1) - 1 - (min (N - 1) K : ℕ) := by
    subst hQ; subst hD; exact @OMA.R_mo_514243_R1.sum_vert
  have Q_split : ∀ (N : ℕ) (hN : 1 ≤ N) (κ : ℕ → ℕ), Qg (N + 2) κ = (∑ r ∈ Finset.Icc 2 N, Dg r (κ r)) + Dg (N + 1) (κ (N + 1)) +
      Dg (N + 2) (κ (N + 2)) := by
    subst hQ; subst hD; exact @OMA.R_mo_514243_R1.Q_split
  intro R hR κ h hab
  obtain ⟨N, rfl⟩ : ∃ N, R = N + 2 := ⟨R - 2, by omega⟩
  rw [show N + 2 - 1 = N + 1 by omega] at hab
  have hN : 1 ≤ N := by omega
  rw [Q_split N hN κ]
  have hb := h.1 (N + 1) (by omega) (by omega)
  have ha := h.1 (N + 2) (by omega) le_rfl
  have hdown := down (N + 2) κ h
  have hst := h.2 (N + 1) (by omega) (by omega)
  have hp2 : (2 : ℤ) ^ (N + 1) = 2 * 2 ^ N := by ring
  by_cases hfull : κ (N + 1) = N
  · have hlow : (∑ r ∈ Finset.Icc 2 N, Dg r (r - 1)) ≤ ∑ r ∈ Finset.Icc 2 N, Dg r (κ r) := by
      apply sum_mono
      intro r hr hrN
      have := hdown (N + 1 - r) r hr (by omega)
      rw [show r + (N + 1 - r) = N + 1 by omega] at this
      omega
    rw [sum_full N hN] at hlow
    rw [hfull, D_top1]
    have h1 := D_le (N + 2) 1 (κ (N + 2)) (by omega)
    have h2 := D_one (N + 1)
    rw [show N + 1 + 1 = N + 2 by omega] at h2
    rw [h2] at h1
    push_cast at h1
    linarith
  · obtain ⟨a, haa⟩ : ∃ a, κ (N + 2) = a := ⟨_, rfl⟩
    obtain ⟨b, hbb⟩ : ∃ b, κ (N + 1) = b := ⟨_, rfl⟩
    rw [show N + 1 + 1 = N + 2 by omega] at hst
    rw [haa, hbb] at hab hst ⊢
    rw [haa] at ha
    rw [hbb] at hb hfull
    have hab2 : a ≤ b := by omega
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k, N = c + 1 + k := ⟨N - (c + 1), by omega⟩
    have hp := D_pascal (N + 1) c (by omega)
    rw [show N + 1 + 1 = N + 2 by omega] at hp
    have ha1 := D_anti (N + 1) k (by omega)
    rw [show N + 1 - 1 - k = c + 1 by omega] at ha1
    have ha2 := D_anti (N + 1) (k + 1) (by omega)
    rw [show N + 1 - 1 - (k + 1) = c by omega] at ha2
    have hV := sum_vert N (k + 2) (by omega)
    rw [show min (N - 1) (k + 2) = k + 2 by omega] at hV
    have hlow : (∑ r ∈ Finset.Icc 2 N, Dg r (min (r - 1) (k + 2))) ≤
        ∑ r ∈ Finset.Icc 2 N, Dg r (κ r) := by
      apply sum_mono
      intro r hr hrN
      have := hdown (N + 1 - r) r hr (by omega)
      rw [show r + (N + 1 - r) = N + 1 by omega, hbb] at this
      omega
    have hbK := D_le (N + 1) (k + 2) b (by omega)
    have s1 := D_succ (N + 1) (k + 2)
    have s2 := D_succ (N + 1) (k + 1)
    rw [show k + 1 + 1 = k + 2 by omega] at s2
    have s3 := D_succ (N + 1) k
    have hc := le_choose (N + 1) (k + 2) (by omega) (by omega)
    have hc' : ((N : ℤ) + 1) ≤ ((N + 1).choose (k + 2) : ℤ) := by exact_mod_cast hc
    have n1 : (0 : ℤ) ≤ ((N + 1).choose (k + 2 + 1) : ℤ) := by positivity
    have n3 : (0 : ℤ) ≤ ((N + 1).choose (k + 1) : ℤ) := by positivity
    have hNk : (k : ℤ) + 2 ≤ N := by omega
    push_cast at hV
    linarith

theorem pos_of_sum_ge (R : ℕ) (hR : 3 ≤ R) (κ : ℕ → ℕ) (h : ((∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < R → κ (r + 1) ≤ κ r ∨ (κ r = r - 1 ∧ κ (r + 1) = r)))) (hab : R ≤ κ R + κ (R - 1)) :
    0 < (∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range (κ r + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) := by
  revert R hR κ h hab
  exact pos_of_sum_ge_gen (fun r j => (∑ s ∈ Finset.range (j + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) rfl (fun R κ => ∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range (κ r + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) rfl

/-- (2) early drop with a small top row: the sum is negative -/
theorem neg_of_small_gen (Dg : ℕ → ℕ → ℤ) (hD : Dg = fun r j => (∑ s ∈ Finset.range (j + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) (Qg : ℕ → (ℕ → ℕ) → ℤ) (hQ : Qg = fun R (κ : ℕ → ℕ) => ∑ r ∈ Finset.Icc 2 R, Dg r (κ r)) (Psg : ℕ → ℕ → ℤ) (hP : Psg = fun N j => ∑ s ∈ Finset.range (j + 1), (N.choose s : ℤ)) :
    ∀ (R : ℕ) (_ : 3 ≤ R) (κ : ℕ → ℕ) (_ : ((∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < R → κ (r + 1) ≤ κ r ∨ (κ r = r - 1 ∧ κ (r + 1) = r)))) (_ : κ R + κ (R - 1) + 3 ≤ R) (_ : Psg (R - 1) (κ R - 1) < ((R - 1).choose (κ R + 1) : ℤ) + R - 1), Qg R κ < 0 := by
  have D_anti : ∀ (r j : ℕ) (hj : j + 1 ≤ r), Dg r (r - 1 - j) = - Dg r j := by
    subst hP; subst hQ; subst hD; exact @OMA.R_mo_514243_R1.D_anti
  have D_succ : ∀ (N j : ℕ), Dg N (j + 1) = Dg N j + (N.choose (j + 1) : ℤ) := by
    subst hP; subst hQ; subst hD; exact @OMA.R_mo_514243_R1.D_succ
  have D_pascal : ∀ (N j : ℕ) (hN : 1 ≤ N), Dg (N + 1) (j + 1) = Dg N (j + 1) + Dg N j := by
    subst hP; subst hQ; subst hD; exact @OMA.R_mo_514243_R1.D_pascal
  have D_le : ∀ (n j k : ℕ) (h : j ≤ k), Dg n j ≤ Dg n k := by
    subst hP; subst hQ; subst hD; exact @OMA.R_mo_514243_R1.D_le
  have D_zero1 : ∀ (n : ℕ), Dg (n + 1) 0 = 1 - 2 ^ n := by
    subst hP; subst hQ; subst hD; exact @OMA.R_mo_514243_R1.D_zero1
  have D_one : ∀ (n : ℕ), Dg (n + 1) 1 = (n : ℤ) + 2 - 2 ^ n := by
    subst hP; subst hQ; subst hD; exact @OMA.R_mo_514243_R1.D_one
  have sum_mono : ∀ (N : ℕ) (f g : ℕ → ℕ) (h : ∀ r, 2 ≤ r → r ≤ N → f r ≤ g r), (∑ r ∈ Finset.Icc 2 N, Dg r (f r)) ≤ ∑ r ∈ Finset.Icc 2 N, Dg r (g r) := by
    subst hP; subst hQ; subst hD; exact @OMA.R_mo_514243_R1.sum_mono
  have sum_full : ∀ (N : ℕ) (hN : 1 ≤ N), (∑ r ∈ Finset.Icc 2 N, Dg r (r - 1)) = 2 ^ N - N - 1 := by
    subst hP; subst hQ; subst hD; exact @OMA.R_mo_514243_R1.sum_full
  have Q_split : ∀ (N : ℕ) (hN : 1 ≤ N) (κ : ℕ → ℕ), Qg (N + 2) κ = (∑ r ∈ Finset.Icc 2 N, Dg r (κ r)) + Dg (N + 1) (κ (N + 1)) +
      Dg (N + 2) (κ (N + 2)) := by
    subst hP; subst hQ; subst hD; exact @OMA.R_mo_514243_R1.Q_split
  intro R hR κ h hab hs
  obtain ⟨N, rfl⟩ : ∃ N, R = N + 2 := ⟨R - 2, by omega⟩
  rw [show N + 2 - 1 = N + 1 by omega] at hab hs
  have hN : 1 ≤ N := by omega
  rw [Q_split N hN κ]
  have hup : (∑ r ∈ Finset.Icc 2 N, Dg r (κ r)) ≤ ∑ r ∈ Finset.Icc 2 N, Dg r (r - 1) := by
    apply sum_mono
    intro r hr hrN
    have := h.1 r hr (by omega)
    omega
  rw [sum_full N hN] at hup
  have hp2 : (2 : ℤ) ^ (N + 1) = 2 * 2 ^ N := by ring
  obtain ⟨a, haa⟩ : ∃ a, κ (N + 2) = a := ⟨_, rfl⟩
  obtain ⟨b, hbb⟩ : ∃ b, κ (N + 1) = b := ⟨_, rfl⟩
  rw [haa, hbb] at hab
  rw [haa] at hs
  rw [haa, hbb]
  rcases a with _ | c
  · have hb := D_le (N + 1) b (N - 1) (by omega)
    have han := D_anti (N + 1) 1 (by omega)
    rw [show N + 1 - 1 - 1 = N - 1 by omega, D_one N] at han
    have hz := D_zero1 (N + 1)
    rw [show N + 1 + 1 = N + 2 by omega] at hz
    rw [hz]
    linarith
  · have hb := D_le (N + 1) b (N - 2 - c) (by omega)
    have han := D_anti (N + 1) (c + 2) (by omega)
    rw [show N + 1 - 1 - (c + 2) = N - 2 - c by omega] at han
    have hp := D_pascal (N + 1) c (by omega)
    rw [show N + 1 + 1 = N + 2 by omega] at hp
    have s := D_succ (N + 1) (c + 1)
    rw [show c + 1 + 1 = c + 2 by omega] at s
    rw [show c + 1 - 1 = c by omega, show c + 1 + 1 = c + 2 by omega] at hs
    have hPs : Dg (N + 1) c = Psg (N + 1) c - 2 ^ N := by
      simp only [hD, hP]; rw [Nat.add_sub_cancel]
    push_cast at hs
    linarith

theorem neg_of_small (R : ℕ) (hR : 3 ≤ R) (κ : ℕ → ℕ) (h : ((∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < R → κ (r + 1) ≤ κ r ∨ (κ r = r - 1 ∧ κ (r + 1) = r)))) (hab : κ R + κ (R - 1) + 3 ≤ R) (hs : (∑ s ∈ Finset.range ((κ R - 1) + 1), ((R - 1).choose s : ℤ)) < ((R - 1).choose (κ R + 1) : ℤ) + R - 1) :
    (∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range (κ r + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) < 0 := by
  revert R hR κ h hab hs
  exact neg_of_small_gen (fun r j => (∑ s ∈ Finset.range (j + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) rfl (fun R κ => ∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range (κ r + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) rfl (fun N j => ∑ s ∈ Finset.range (j + 1), (N.choose s : ℤ)) rfl

/-- (3) merge induction: no early drop means the sum is nonzero -/
lemma D_top (r : ℕ) (hr : 1 ≤ r) : ((∑ s ∈ Finset.range ((r - 1) + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) = 2 ^ (r - 1) - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have h := Nat.sum_range_choose (n + 1)
  rw [Finset.sum_range_succ, Nat.choose_self] at h
  have h' : (∑ s ∈ Finset.range (n + 1), ((n + 1).choose s : ℤ)) + 1 = 2 ^ (n + 1) := by
    exact_mod_cast h
  rw [show n + 1 - 1 = n by omega, pow_succ] at *
  linarith

lemma D_zero (r : ℕ) : ((∑ s ∈ Finset.range (0 + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) = 1 - 2 ^ (r - 1) := by
  simp []

lemma full_sum (n : ℕ) (hn : 1 ≤ n) :
    ∑ r ∈ Finset.Icc 2 n, ((∑ s ∈ Finset.range ((r - 1) + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) = 2 ^ n - n - 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · rw [Finset.sum_Icc_succ_top (by omega), ih hpos, D_top _ (by omega),
        show n + 1 - 1 = n by omega, pow_succ]
      push_cast; ring

lemma Q_succ (n : ℕ) (hn : 1 ≤ n) (κ : ℕ → ℕ) :
    (∑ r ∈ Finset.Icc 2 (n + 1), ((∑ s ∈ Finset.range (κ r + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) = (∑ r ∈ Finset.Icc 2 n, ((∑ s ∈ Finset.range (κ r + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) + ((∑ s ∈ Finset.range ((κ (n + 1)) + 1), ((n + 1).choose s : ℤ)) - 2 ^ ((n + 1) - 1)) := by
  rw [Finset.sum_Icc_succ_top (by omega)]

theorem Q_merge_gen (Dg : ℕ → ℕ → ℤ) (hD : Dg = fun r j => (∑ s ∈ Finset.range (j + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) (Qg : ℕ → (ℕ → ℕ) → ℤ) (hQ : Qg = fun R (κ : ℕ → ℕ) => ∑ r ∈ Finset.Icc 2 R, Dg r (κ r)) :
    ∀ (R : ℕ) (_ : 3 ≤ R) (κ : ℕ → ℕ) (c : ℕ) (_ : Dg R (κ R) + Dg (R - 1) (κ (R - 1)) = Dg (R - 1) c), Qg R κ = Qg (R - 1) (Function.update κ (R - 1) c) := by
  have Q_succ : ∀ (n : ℕ) (hn : 1 ≤ n) (κ : ℕ → ℕ), Qg (n + 1) κ = Qg n κ + Dg (n + 1) (κ (n + 1)) := by
    subst hQ; subst hD; exact @OMA.R_mo_514243_R1.Q_succ
  intro R hR κ c hc
  obtain ⟨n, rfl⟩ : ∃ n, R = n + 2 := ⟨R - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 by omega] at *
  have e0 : Qg n (Function.update κ (n + 1) c) = Qg n κ := by
    simp only [hQ]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [Finset.mem_Icc] at hr
    rw [Function.update_of_ne (by omega)]
  rw [show n + 2 = n + 1 + 1 by omega, Q_succ (n + 1) (by omega), Q_succ n (by omega),
    Q_succ n (by omega), e0, Function.update_self]
  rw [show n + 1 + 1 = n + 2 by omega]
  linarith

lemma Q_merge (R : ℕ) (hR : 3 ≤ R) (κ : ℕ → ℕ) (c : ℕ) (hc : ((∑ s ∈ Finset.range ((κ R) + 1), (R.choose s : ℤ)) - 2 ^ (R - 1)) + ((∑ s ∈ Finset.range ((κ (R - 1)) + 1), ((R - 1).choose s : ℤ)) - 2 ^ ((R - 1) - 1)) = ((∑ s ∈ Finset.range (c + 1), ((R - 1).choose s : ℤ)) - 2 ^ ((R - 1) - 1))) :
    (∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range (κ r + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) = (∑ r ∈ Finset.Icc 2 (R - 1), ((∑ s ∈ Finset.range ((Function.update κ (R - 1) c) r + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) := by
  revert R hR κ c hc
  exact Q_merge_gen (fun r j => (∑ s ∈ Finset.range (j + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) rfl (fun R κ => ∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range (κ r + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) rfl

lemma upd_seq (R : ℕ) (hR : 3 ≤ R) (κ : ℕ → ℕ) (h : ((∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < R → κ (r + 1) ≤ κ r ∨ (κ r = r - 1 ∧ κ (r + 1) = r)))) (c : ℕ)
    (hc : c ≤ κ (R - 1)) : ((∀ r, 2 ≤ r → r ≤ (R - 1) → (Function.update κ (R - 1) c) r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < (R - 1) → (Function.update κ (R - 1) c) (r + 1) ≤ (Function.update κ (R - 1) c) r ∨ ((Function.update κ (R - 1) c) r = r - 1 ∧ (Function.update κ (R - 1) c) (r + 1) = r))) := by
  have hb := h.1 (R - 1) (by omega) (by omega)
  constructor
  · intro r h2 hr
    by_cases e : r = R - 1
    · subst e; rw [Function.update_self]; omega
    · rw [Function.update_of_ne e]; exact h.1 r h2 (by omega)
  · intro r h2 hr
    have hs := h.2 r h2 (by omega)
    rw [Function.update_of_ne (show r ≠ R - 1 by omega)]
    by_cases e : r + 1 = R - 1
    · rw [e, Function.update_self]
      rw [e] at hs
      omega
    · rw [Function.update_of_ne e]; exact hs

lemma full_rows (R : ℕ) (hR : 3 ≤ R) (κ : ℕ → ℕ) (h : ((∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < R → κ (r + 1) ≤ κ r ∨ (κ r = r - 1 ∧ κ (r + 1) = r))))
    (hf : κ (R - 1) = R - 2) : ∀ d, d + 2 ≤ R - 1 → κ (R - 1 - d) = R - 2 - d := by
  intro d
  induction d with
  | zero => intro _; simpa using hf
  | succ d ih =>
    intro hd
    have h1 := ih (by omega)
    have hs := h.2 (R - 1 - (d + 1)) (by omega) (by omega)
    have hl := h.1 (R - 1 - (d + 1)) (by omega) (by omega)
    rw [show R - 1 - (d + 1) + 1 = R - 1 - d by omega, h1] at hs
    omega

/-- (3) merge induction: no early drop means the sum is nonzero -/
theorem caseII_main_gen (Dg : ℕ → ℕ → ℤ) (hD : Dg = fun r j => (∑ s ∈ Finset.range (j + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) (Qg : ℕ → (ℕ → ℕ) → ℤ) (hQ : Qg = fun R (κ : ℕ → ℕ) => ∑ r ∈ Finset.Icc 2 R, Dg r (κ r)) :
    ∀ (R : ℕ) (_ : 2 ≤ R) (κ : ℕ → ℕ) (_ : ((∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < R → κ (r + 1) ≤ κ r ∨ (κ r = r - 1 ∧ κ (r + 1) = r)))) (_ : R ≤ κ R + κ (R - 1) + 2), Qg R κ ≠ 0 := by
  have D_anti : ∀ (r j : ℕ) (hj : j + 1 ≤ r), Dg r (r - 1 - j) = - Dg r j := by
    subst hQ; subst hD; exact @OMA.R_mo_514243_R1.D_anti
  have D_pascal : ∀ (N j : ℕ) (hN : 1 ≤ N), Dg (N + 1) (j + 1) = Dg N (j + 1) + Dg N j := by
    subst hQ; subst hD; exact @OMA.R_mo_514243_R1.D_pascal
  have pos_of_sum_ge : ∀ (R : ℕ) (hR : 3 ≤ R) (κ : ℕ → ℕ) (h : ((∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < R → κ (r + 1) ≤ κ r ∨ (κ r = r - 1 ∧ κ (r + 1) = r)))) (hab : R ≤ κ R + κ (R - 1)), 0 < Qg R κ := by
    subst hQ; subst hD; exact @OMA.R_mo_514243_R1.pos_of_sum_ge
  have D_zero : ∀ (r : ℕ), Dg r 0 = 1 - 2 ^ (r - 1) := by
    subst hQ; subst hD; exact @OMA.R_mo_514243_R1.D_zero
  have full_sum : ∀ (n : ℕ) (hn : 1 ≤ n), ∑ r ∈ Finset.Icc 2 n, Dg r (r - 1) = 2 ^ n - n - 1 := by
    subst hQ; subst hD; exact @OMA.R_mo_514243_R1.full_sum
  have Q_succ : ∀ (n : ℕ) (hn : 1 ≤ n) (κ : ℕ → ℕ), Qg (n + 1) κ = Qg n κ + Dg (n + 1) (κ (n + 1)) := by
    subst hQ; subst hD; exact @OMA.R_mo_514243_R1.Q_succ
  have Q_merge : ∀ (R : ℕ) (hR : 3 ≤ R) (κ : ℕ → ℕ) (c : ℕ) (hc : Dg R (κ R) + Dg (R - 1) (κ (R - 1)) = Dg (R - 1) c), Qg R κ = Qg (R - 1) (Function.update κ (R - 1) c) := by
    subst hQ; subst hD; exact @OMA.R_mo_514243_R1.Q_merge
  intro R hR κ h hab
  induction R using Nat.strong_induction_on generalizing κ with
  | _ R ih =>
  rcases Nat.lt_or_ge R 3 with hR3 | hR3
  · have hR2 : R = 2 := by omega
    subst hR2
    have hk := h.1 2 le_rfl le_rfl
    simp only [hQ]
    rw [Finset.Icc_self, Finset.sum_singleton]
    rcases (show κ 2 = 0 ∨ κ 2 = 1 by omega) with e | e <;> rw [e] <;>
      simp [hD, Finset.sum_range_succ]
  have ha := h.1 R (by omega) le_rfl
  have hb := h.1 (R - 1) (by omega) (by omega)
  have hst := h.2 (R - 1) (by omega) (by omega)
  rw [show R - 1 + 1 = R by omega] at hst
  have hprev : R = 3 ∨ (κ (R - 1) ≤ κ (R - 2) ∨ κ (R - 2) = R - 3) := by
    rcases Nat.lt_or_ge R 4 with h4 | h4
    · left; omega
    · right
      have hs2 := h.2 (R - 2) (by omega) (by omega)
      rw [show R - 2 + 1 = R - 1 by omega] at hs2
      omega
  rcases Nat.lt_or_ge (κ R + κ (R - 1)) R with hlt | hge
  · rcases (show κ R + κ (R - 1) = R - 1 ∨ κ R + κ (R - 1) = R - 2 by omega) with e1 | e2
    · -- merge with c = κ R
      have hle : κ R ≤ κ (R - 1) := by omega
      have key := D_pascal (R - 1) (κ R - 1) (by omega)
      have anti := D_anti (R - 1) (κ R - 1) (by omega)
      rw [show R - 1 + 1 = R by omega, show κ R - 1 + 1 = κ R by omega] at key
      rw [show R - 1 - 1 - (κ R - 1) = κ (R - 1) by omega] at anti
      rw [Q_merge R hR3 κ (κ R) (by linarith)]
      apply ih (R - 1) (by omega) (by omega) _ (upd_seq R hR3 κ h _ hle)
      rw [Function.update_self, Function.update_of_ne (show R - 1 - 1 ≠ R - 1 by omega),
        show R - 1 - 1 = R - 2 by omega]
      omega
    · rcases Nat.eq_zero_or_pos (κ R) with a0 | apos
      · -- all rows below R are full
        have hf : κ (R - 1) = R - 2 := by omega
        have fr := full_rows R hR3 κ h hf
        have hR' : R = (R - 1) + 1 := by omega
        have hQ : Qg (R - 1) κ = ∑ r ∈ Finset.Icc 2 (R - 1), Dg r (r - 1) := by
          simp only [hQ]
          apply Finset.sum_congr rfl
          intro r hr
          simp only [Finset.mem_Icc] at hr
          have := fr (R - 1 - r) (by omega)
          rw [show R - 1 - (R - 1 - r) = r by omega] at this
          rw [this, show R - 2 - (R - 1 - r) = r - 1 by omega]
        rw [hR', Q_succ (R - 1) (by omega), hQ, full_sum (R - 1) (by omega),
          ← hR', a0, D_zero]
        have : (2 : ℤ) ^ (R - 1) - ((R - 1 : ℕ) : ℤ) - 1 + (1 - 2 ^ (R - 1)) = 1 - R := by
          push_cast [show 1 ≤ R by omega]; ring
        rw [this]
        have : (3 : ℤ) ≤ R := by exact_mod_cast hR3
        omega
      · -- merge with c = κ R - 1
        have hle : κ R - 1 ≤ κ (R - 1) := by omega
        have key := D_pascal (R - 1) (κ R - 1) (by omega)
        have anti := D_anti (R - 1) (κ R) (by omega)
        rw [show R - 1 + 1 = R by omega, show κ R - 1 + 1 = κ R by omega] at key
        rw [show R - 1 - 1 - κ R = κ (R - 1) by omega] at anti
        rw [Q_merge R hR3 κ (κ R - 1) (by linarith)]
        apply ih (R - 1) (by omega) (by omega) _ (upd_seq R hR3 κ h _ hle)
        rw [Function.update_self, Function.update_of_ne (show R - 1 - 1 ≠ R - 1 by omega),
          show R - 1 - 1 = R - 2 by omega]
        omega
  · exact ne_of_gt (pos_of_sum_ge R hR3 κ h hge)

theorem caseII_main (R : ℕ) (hR : 2 ≤ R) (κ : ℕ → ℕ) (h : ((∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < R → κ (r + 1) ≤ κ r ∨ (κ r = r - 1 ∧ κ (r + 1) = r)))) (hab : R ≤ κ R + κ (R - 1) + 2) :
    (∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range (κ r + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) ≠ 0 := by
  revert R hR κ h hab
  exact caseII_main_gen (fun r j => (∑ s ∈ Finset.range (j + 1), (r.choose s : ℤ)) - 2 ^ (r - 1)) rfl (fun R κ => ∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range (κ r + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) rfl

/-- Case II follows from the near-centre residue alone. -/
theorem caseII_of_residue
    (hres : ∀ R, 3 ≤ R → ∀ κ : ℕ → ℕ, ((∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < R → κ (r + 1) ≤ κ r ∨ (κ r = r - 1 ∧ κ (r + 1) = r))) → κ R + κ (R - 1) + 3 ≤ R →
      ((R - 1).choose (κ R + 1) : ℤ) + R - 1 ≤ (∑ s ∈ Finset.range ((κ R - 1) + 1), ((R - 1).choose s : ℤ)) → (∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range (κ r + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) ≠ 0) :
    ∀ R, 2 ≤ R → ∀ κ : ℕ → ℕ, ((∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) ∧ (∀ r, 2 ≤ r → r < R → κ (r + 1) ≤ κ r ∨ (κ r = r - 1 ∧ κ (r + 1) = r))) → (∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range (κ r + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) ≠ 0 := by
  intro R hR κ h
  by_cases hab : R ≤ κ R + κ (R - 1) + 2
  · exact caseII_main R hR κ h hab
  · have hR3 : 3 ≤ R := by omega
    by_cases hs : (∑ s ∈ Finset.range ((κ R - 1) + 1), ((R - 1).choose s : ℤ)) < ((R - 1).choose (κ R + 1) : ℤ) + R - 1
    · exact ne_of_lt (neg_of_small R hR3 κ h (by omega) hs)
    · exact hres R hR3 κ h (by omega) (by linarith)

theorem main : H1 → H2 → type_of% @OMA.S_mo_514243.main := by
  intro h1 h2
  refine main_of_caseII (caseII_of_residue ?_)
  intro R hR κ hκ hab hs
  rcases Nat.mod_two_eq_zero_or_one R with hp | hp
  · exact h1 R hR hp κ hκ.1 hκ.2 hab hs
  · exact h2 R hR hp κ hκ.1 hκ.2 hab hs

end OMA.R_mo_514243_R1
