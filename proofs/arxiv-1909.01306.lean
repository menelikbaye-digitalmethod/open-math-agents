import OMAStatements.S_arxiv_1909_01306
import Mathlib

/-!
# arXiv 1909.01306: visible points in the lattice parallelograms `P_{a,n}`

A point `(x, y) ∈ ℤ²` is interior to `P_{a,n}` iff `0 < y < n` and `0 < n x - a y < n`, with
`t₂ = y/n` and `t₁ = (n x - a y)/n`.

* **Symmetry.** Let `a b ≡ 1 (mod n)` and `q = (1 - a b)/n`. The map
  `g (x, y) = (b x + q y, n x - a y)` has inverse `(x, y) ↦ (a x + q y, n x - b y)`. It sends the
  interior points of `P_{a,n}` onto those of `P_{b,n}`, because `n (b x + q y) - b (n x - a y) = y`.
  It is unimodular, so it preserves `gcd`, and `V(a,n) = V(b,n)`.
* **Counting.** For `a` coprime to `n` and `0 < y < n`, the only interior `x` is `a y / n + 1`.
  So there are exactly `n - 1` interior points.
  - `a = 1`: every interior point is `(1, y)`, which is visible.
  - `a ≥ 2`: one interior point is invisible. Take `(2, 2)` if `2a > n`, and
    `(2, 2(n/(2a) + 1))` if `2a < n`.
  - `a = n - 1`: the interior points are `(y, y)`, and only `(1, 1)` is visible.
  - `a ≤ n - 2`: both `(1, 1)` and `(y - 1, y)` with `y = n/(n-a) + 1` are visible.
-/

namespace OMA.P1909_01306

open OMA.S_arxiv_1909_01306

lemma mem_interior_iff {a n : ℕ} (hn : 0 < n) (p : ℤ × ℤ) :
    p ∈ interiorPoints a n ↔
      0 < p.2 ∧ p.2 < n ∧ 0 < n * p.1 - a * p.2 ∧ n * p.1 - a * p.2 < n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rintro ⟨t₁, t₂, h1, h2, h3, h4, e1, e2⟩
    simp only [mul_one, mul_zero, zero_add] at e1 e2
    have key : ((n * p.1 - a * p.2 : ℤ) : ℝ) = n * t₁ := by
      push_cast; rw [e1, e2]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : (0 : ℝ) < p.2 := by rw [e2]; positivity
      exact_mod_cast this
    · have : (p.2 : ℝ) < n := by rw [e2]; nlinarith
      exact_mod_cast this
    · have : (0 : ℝ) < ((n * p.1 - a * p.2 : ℤ) : ℝ) := by rw [key]; positivity
      exact_mod_cast this
    · have : ((n * p.1 - a * p.2 : ℤ) : ℝ) < (n : ℝ) := by rw [key]; nlinarith
      exact_mod_cast this
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨((n * p.1 - a * p.2 : ℤ) : ℝ) / n, (p.2 : ℝ) / n, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (0 : ℝ) < ((n * p.1 - a * p.2 : ℤ) : ℝ) := by exact_mod_cast h3
      positivity
    · rw [div_lt_one hn']; exact_mod_cast h4
    · have : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast h1
      positivity
    · rw [div_lt_one hn']; exact_mod_cast h2
    · push_cast; field_simp; ring
    · rw [mul_zero, zero_add, div_mul_cancel₀ _ hn'.ne']

/-- The set counted by `V`. -/
def S (a n : ℕ) : Set (ℤ × ℤ) := {p | p ∈ interiorPoints a n ∧ Int.gcd p.1 p.2 = 1}

lemma V_eq (a n : ℕ) : V a n = (S a n).ncard := rfl

/-- The interior points as an explicit finset. -/
noncomputable def T (a n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ioo (0 : ℤ) n).image (fun y => (a * y / n + 1, y))

lemma interior_eq {a n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime a n) :
    interiorPoints a n = ↑(T a n) := by
  ext ⟨x, y⟩
  rw [mem_interior_iff hn]
  simp only [T, Finset.coe_image, Finset.coe_Ioo, Set.mem_image, Set.mem_Ioo, Prod.mk.injEq]
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hr := Int.mul_ediv_add_emod (a * y) n
  have hr0 := Int.emod_nonneg (a * y) hn'.ne'
  have hrn := Int.emod_lt_of_pos (a * y) hn'
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨y, ⟨h1, h2⟩, ?_, rfl⟩
    set q := a * y / (n : ℤ)
    set r := a * y % (n : ℤ)
    have e1 : 0 < x - q := by
      by_contra h; push Not at h; nlinarith
    have e2 : x - q < 2 := by
      by_contra h; push Not at h; nlinarith
    omega
  · rintro ⟨y', ⟨h1, h2⟩, hx, rfl⟩
    subst hx
    have hr' := Int.mul_ediv_add_emod (a * y') n
    have hr0' := Int.emod_nonneg (a * y') hn'.ne'
    have hrn' := Int.emod_lt_of_pos (a * y') hn'
    set q := a * y' / (n : ℤ)
    set r := a * y' % (n : ℤ)
    have hr_ne : r ≠ 0 := by
      intro h0
      have hdvd : (n : ℤ) ∣ a * y' := Int.dvd_of_emod_eq_zero h0
      have hcop' : IsCoprime (n : ℤ) (a : ℤ) := Nat.isCoprime_iff_coprime.2 hcop.symm
      have := hcop'.dvd_of_dvd_mul_left hdvd
      have := Int.le_of_dvd h1 this
      omega
    have hrpos : 0 < r := lt_of_le_of_ne hr0' (Ne.symm hr_ne)
    refine ⟨h1, h2, ?_, ?_⟩ <;> nlinarith

lemma card_T (a n : ℕ) : (T a n).card = n - 1 := by
  unfold T
  rw [Finset.card_image_of_injective _ (fun y₁ y₂ h => (Prod.mk.inj h).2), Int.card_Ioo]
  omega

lemma interior_finite {a n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime a n) :
    (interiorPoints a n).Finite := by
  rw [interior_eq hn hcop]; exact Finset.finite_toSet _

lemma interior_ncard {a n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime a n) :
    (interiorPoints a n).ncard = n - 1 := by
  rw [interior_eq hn hcop, Set.ncard_coe_finset, card_T]

lemma S_subset (a n : ℕ) : S a n ⊆ interiorPoints a n := fun _ hp => hp.1

/-- The unimodular map preserves `gcd`. -/
lemma gcd_map (a b q n x y : ℤ) (h : a * b + n * q = 1) :
    Int.gcd (b * x + q * y) (n * x - a * y) = Int.gcd x y := by
  have dvd_map (a b c d x y : ℤ) :
      Int.gcd x y ∣ Int.gcd (a * x + b * y) (c * x - d * y) := by
    exact_mod_cast Int.dvd_gcd
      (dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left x y) a)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right x y) b))
      (dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left x y) c)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right x y) d))
  have hx : a * (b * x + q * y) + q * (n * x - a * y) = x := by
    linear_combination x * h
  have hy : n * (b * x + q * y) - b * (n * x - a * y) = y := by
    linear_combination y * h
  exact Nat.dvd_antisymm
    (by simpa only [hx, hy] using dvd_map a q n b (b * x + q * y) (n * x - a * y))
    (dvd_map b q n a x y)

lemma symmetry {a b n : ℕ} (hn : 0 < n) (hab : a * b ≡ 1 [MOD n]) : V a n = V b n := by
  have hdvd : (n : ℤ) ∣ (a : ℤ) * b - 1 := by
    have := (Nat.modEq_iff_dvd.1 hab.symm)
    push_cast at this
    exact this
  obtain ⟨q', hq'⟩ := hdvd
  set q : ℤ := -q' with hqdef
  have hrel : (a : ℤ) * b + n * q = 1 := by rw [hqdef]; linarith
  rw [V_eq, V_eq]
  apply Set.ncard_congr (fun p _ => ((b : ℤ) * p.1 + q * p.2, (n : ℤ) * p.1 - a * p.2))
  · rintro ⟨x, y⟩ ⟨hp, hg⟩
    rw [mem_interior_iff hn] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    refine ⟨(mem_interior_iff hn _).2 ⟨h3, h4, ?_, ?_⟩, ?_⟩
    · have : (n : ℤ) * (b * x + q * y) - b * (n * x - a * y) = y := by
        linear_combination y * hrel
      simp only; rw [this]; exact h1
    · have : (n : ℤ) * (b * x + q * y) - b * (n * x - a * y) = y := by
        linear_combination y * hrel
      simp only; rw [this]; exact h2
    · simp only; rw [gcd_map a b q n x y hrel]; exact hg
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨e1, e2⟩ := h
    apply Prod.ext
    · linear_combination (a : ℤ) * e1 + q * e2 - (x₁ - x₂) * hrel
    · linear_combination (n : ℤ) * e1 - b * e2 - (y₁ - y₂) * hrel
  · rintro ⟨x', y'⟩ ⟨hp, hg⟩
    rw [mem_interior_iff hn] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    refine ⟨((a : ℤ) * x' + q * y', (n : ℤ) * x' - b * y'), ⟨?_, ?_⟩, ?_⟩
    · have e : (n : ℤ) * (a * x' + q * y') - a * (n * x' - b * y') = y' := by
        linear_combination y' * hrel
      exact (mem_interior_iff hn _).2 ⟨h3, h4, by simp only; rw [e]; exact h1,
        by simp only; rw [e]; exact h2⟩
    · simp only
      have hrel' : (b : ℤ) * a + n * q = 1 := by linarith
      rw [gcd_map b a q n x' y' hrel']; exact hg
    · simp only [Prod.mk.injEq]
      constructor
      · linear_combination x' * hrel
      · linear_combination y' * hrel

theorem main' : ∀ a n : ℕ, 1 ≤ a → a < n → Nat.Coprime a n →
    (V a n = n - 1 ↔ a = 1) ∧ (V a n = 1 ↔ a = n - 1) ∧
    (∀ b : ℕ, 1 ≤ b → b < n → a * b ≡ 1 [MOD n] → V a n = V b n) := by
  intro a n ha han hcop
  have hn : 0 < n := by omega
  have hfin := interior_finite hn hcop
  have hcard := interior_ncard hn hcop
  have hSfin : (S a n).Finite := hfin.subset (S_subset a n)
  refine ⟨⟨fun hV => ?_, fun h1 => ?_⟩, ⟨fun hV => ?_, fun h1 => ?_⟩,
    fun b _ _ hab => symmetry hn hab⟩
  · -- `V = n - 1` forces `a = 1`
    by_contra hne
    have ha2 : 2 ≤ a := by omega
    -- an invisible interior point
    obtain ⟨p, hp, hpg⟩ : ∃ p ∈ interiorPoints a n, Int.gcd p.1 p.2 ≠ 1 := by
      rcases lt_or_gt_of_ne (show 2 * a ≠ n by
        intro h; have := Nat.Coprime.coprime_dvd_right (show a ∣ n from ⟨2, by omega⟩) hcop
        rw [Nat.coprime_self] at this; omega) with hlt | hgt
      · refine ⟨(2, 2 * ((n / (2 * a) : ℕ) + 1)), ?_, ?_⟩
        · rw [mem_interior_iff hn]
          have h1 := Nat.div_mul_le_self n (2 * a)
          have h2 := Nat.lt_div_mul_add (a := n) (b := 2 * a) (by omega)
          have h3 : n / (2 * a) * 2 ≤ n / a := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            nlinarith [Nat.div_mul_le_self n (2 * a)]
          have h4 : n / a * a ≤ n := Nat.div_mul_le_self n a
          have h5 : n / a ≤ n / 2 := Nat.div_le_div_left ha2 (by norm_num)
          have h6 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
          refine ⟨by positivity, ?_, ?_, ?_⟩ <;> push_cast <;> nlinarith
        · simp
      · refine ⟨(2, 2), ?_, by simp⟩
        rw [mem_interior_iff hn]
        refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> push_cast <;> omega
    have hsub : S a n ⊂ interiorPoints a n :=
      Set.ssubset_iff_subset_ne.2 ⟨S_subset a n, fun h => hpg (h ▸ hp : p ∈ S a n).2⟩
    have := Set.ncard_lt_ncard hsub hfin
    rw [V_eq] at hV
    omega
  · -- `a = 1`: all interior points `(1, y)` are visible
    subst h1
    rw [V_eq, ← hcard]
    congr 1
    ext ⟨x, y⟩
    constructor
    · exact fun h => h.1
    · intro hp
      refine ⟨hp, ?_⟩
      rw [mem_interior_iff hn] at hp
      obtain ⟨h1, h2, h3, h4⟩ := hp
      have hx : x = 1 := by
        push_cast at h3 h4
        have e1 : 0 < x := by by_contra h; push Not at h; nlinarith
        have e2 : x < 2 := by by_contra h; push Not at h; nlinarith
        omega
      simp [hx]
  · -- `V = 1` forces `a = n - 1`
    by_contra hne
    have ha2 : a ≤ n - 2 := by omega
    obtain ⟨m, hm⟩ : ∃ m, n / (n - a) = m := ⟨_, rfl⟩
    have hy1 : m * (n - a) ≤ n := hm ▸ Nat.div_mul_le_self n (n - a)
    have hy2 : n < m * (n - a) + (n - a) := hm ▸ Nat.lt_div_mul_add (by omega)
    have hy3 : m ≤ n / 2 := hm ▸ Nat.div_le_div_left (by omega) (by norm_num)
    have hy4 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
    have hna : ((n - a : ℕ) : ℤ) = (n : ℤ) - a := by push_cast [show a ≤ n by omega]; ring
    have c1 : (m : ℤ) * ((n : ℤ) - a) ≤ n := by
      rw [← hna]; exact_mod_cast hy1
    have c2 : (n : ℤ) < (m : ℤ) * ((n : ℤ) - a) + ((n : ℤ) - a) := by
      rw [← hna]; exact_mod_cast hy2
    set y : ℕ := m + 1 with hy
    have hpt1 : ((1 : ℤ), (1 : ℤ)) ∈ S a n :=
      ⟨(mem_interior_iff hn _).2 ⟨by norm_num, by show (1 : ℤ) < n; omega,
        by show (0 : ℤ) < n * 1 - a * 1; omega, by show (n : ℤ) * 1 - a * 1 < n; omega⟩,
        by simp⟩
    have hpt2 : (((y : ℤ) - 1), (y : ℤ)) ∈ S a n := by
      refine ⟨(mem_interior_iff hn _).2 ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · show (0 : ℤ) < y; omega
      · show (y : ℤ) < n; omega
      · show (0 : ℤ) < n * ((y : ℤ) - 1) - a * y
        rw [hy]; push_cast; nlinarith
      · show (n : ℤ) * ((y : ℤ) - 1) - a * y < n
        rw [hy]; push_cast; nlinarith
      · simp only
        have hc : IsCoprime ((y : ℤ) - 1) (y : ℤ) := ⟨-1, 1, by ring⟩
        exact Int.isCoprime_iff_gcd_eq_one.1 hc
    have hne2 : ((1 : ℤ), (1 : ℤ)) ≠ (((y : ℤ) - 1), (y : ℤ)) := by
      simp only [ne_eq, Prod.mk.injEq, not_and]
      intro _; omega
    have h2 : 2 ≤ (S a n).ncard := by
      rw [← Set.ncard_pair hne2]
      exact Set.ncard_le_ncard (by
        intro p hp
        rcases hp with rfl | rfl
        · exact hpt1
        · exact hpt2) hSfin
    rw [V_eq] at hV
    omega
  · -- `a = n - 1`: the interior points are `(y, y)`; only `(1, 1)` is visible
    subst h1
    rw [V_eq]
    have : S (n - 1) n = {((1 : ℤ), (1 : ℤ))} := by
      ext ⟨x, y⟩
      simp only [Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hp, hg⟩
        rw [mem_interior_iff hn] at hp
        obtain ⟨h1, h2, h3, h4⟩ := hp
        push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h3 h4
        have hxy : x = y := by
          have e1 : 0 ≤ x - y := by by_contra h; push Not at h; nlinarith
          have e2 : x - y < 1 := by by_contra h; push Not at h; nlinarith
          omega
        subst hxy
        rw [Int.gcd_self] at hg
        have : x = 1 := by omega
        exact ⟨this, this⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨(mem_interior_iff hn _).2 ⟨by norm_num, ?_, ?_, ?_⟩, by simp⟩ <;>
          push_cast [Nat.cast_sub (show 1 ≤ n by omega)] <;> omega
    rw [this, Set.ncard_singleton]

end OMA.P1909_01306

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_01306.main := OMA.P1909_01306.main'
