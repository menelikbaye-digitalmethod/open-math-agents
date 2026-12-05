import OMAReductions.R_arxiv_2011_02611_R1

-- Credit: @JohannesDav
namespace OMA.R_arxiv_2011_02611_R1.Kernel

/-- The distance from an integer to the closest odd multiple of a positive integer. -/
def oddDistance (t x : ℤ) : ℤ := |x % (2 * t) - t|

theorem oddDistance_le (t x j : ℤ) (ht : 0 < t) :
    oddDistance t x ≤ |t * (2 * j + 1) - x| := by
  let q := x / (2 * t)
  let r := x % (2 * t)
  have hsplit : r + 2 * t * q = x := Int.emod_add_mul_ediv x (2 * t)
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr₁ : r < 2 * t := Int.emod_lt_of_pos _ (by omega)
  change |r - t| ≤ _
  have hd : |r - t| ≤ t := abs_le.mpr (by constructor <;> omega)
  have heq : t * (2 * j + 1) - x = 2 * t * (j - q) + (t - r) := by
    rw [← hsplit]
    ring
  rw [heq]
  rcases lt_trichotomy j q with h | h | h
  · have hmul : 2 * t * (j - q) ≤ 2 * t * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact hd.trans (le_trans (by omega) (neg_le_abs _))
  · subst j
    simp [abs_sub_comm]
  · have hmul : 2 * t * 1 ≤ 2 * t * (j - q) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact hd.trans (le_trans (by omega) (le_abs_self _))

theorem oddDistance_attained (t x : ℤ) : ∃ j : ℤ,
    |t * (2 * j + 1) - x| = oddDistance t x := by
  use x / (2 * t)
  have hx := Int.emod_add_mul_ediv x (2 * t)
  unfold oddDistance
  rw [← abs_neg (x % (2 * t) - t)]
  congr 1
  linarith only [hx]

/-- Number of nonnegative representative exponents failing the coefficient condition. -/
def badCount (t m b r : ℤ) : ℕ :=
  ((2 * m * r ^ 2 + t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2 +
     8 * m * t - 1) / (8 * m * t)).toNat

theorem bad_iff_lt_badCount (t m b r : ℤ) (N : ℕ) (ht : 0 < t) (hm : 0 < m) :
    2 * m * (4 * t * (N : ℤ) - r ^ 2) <
      t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2 ↔ N < badCount t m b r := by
  unfold badCount
  rw [Int.lt_toNat]
  have hden : 0 < 8 * m * t := by positivity
  set D := 8 * m * t
  set A := 2 * m * r ^ 2 + t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2
  have hh : 2 * m * (4 * t * (N : ℤ) - r ^ 2) <
      t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2 ↔ (N : ℤ) * D < A := by
    dsimp [D, A]
    constructor <;> intro h <;> linarith only [h]
  rw [hh]
  change _ ↔ _ < (A + D - 1) / D
  conv_rhs => rw [Int.lt_iff_add_one_le, Int.le_ediv_iff_mul_le hden, add_mul, one_mul]
  omega

/-- Elliptic translation of the charge preserves the discriminant and the
distance used by the coefficient test. -/
theorem translate_invariants (b t N L k : ℤ) :
    (4 * t * (N + k * L + t * k ^ 2) - (L + 2 * t * k) ^ 2 =
      4 * t * N - L ^ 2) ∧
    oddDistance t (b * (L + 2 * t * k)) = oddDistance t (b * L) := by
  constructor
  · ring
  · unfold oddDistance
    rw [show b * (L + 2 * t * k) = b * L + (b * k) * (2 * t) by ring]
    simp

theorem oddDistance_neg (t x : ℤ) (ht : 0 < t) : oddDistance t (-x) = oddDistance t x := by
  have h (y : ℤ) : oddDistance t (-y) ≤ oddDistance t y := by
    obtain ⟨j, hj⟩ := oddDistance_attained t y
    rw [← hj]
    calc
      oddDistance t (-y) ≤ |t * (2 * (-j - 1) + 1) - -y| := oddDistance_le _ _ _ ht
      _ = |t * (2 * j + 1) - y| := by
        rw [show t * (2 * (-j - 1) + 1) - -y = -(t * (2 * j + 1) - y) by ring, abs_neg]
  exact le_antisymm (h x) (by simpa using h (-x))

abbrev Coefficients := ℤ → ℤ → ℂ

/-- The three coefficient laws needed for the finite reduction. -/
structure CoefficientLaws (t : ℤ) (c : Coefficients) : Prop where
  weak : ∀ N L, N < 0 → c N L = 0
  odd : ∀ N L, c N (-L) = -c N L
  elliptic : ∀ N L k, c (N + k * L + t * k ^ 2) (L + 2 * t * k) = c N L

def coefficientBound (t m b N L : ℤ) : Prop :=
  t * (m - 2 * b ^ 2) - oddDistance t (b * L) ^ 2 ≤ 2 * m * (4 * t * N - L ^ 2)

def totalBad (t : ℕ) (m b : ℤ) : ℕ :=
  ∑ i : Fin (t - 1), badCount (t : ℤ) m b ((i.val : ℤ) + 1)

private theorem bound_neg {t m b N L : ℤ} (ht : 0 < t) :
    coefficientBound t m b N (-L) ↔ coefficientBound t m b N L := by
  simp [coefficientBound, oddDistance_neg t _ ht]

private theorem bound_translate (t m b N L k : ℤ) :
    coefficientBound t m b (N + k * L + t * k ^ 2) (L + 2 * t * k) ↔
      coefficientBound t m b N L := by
  obtain ⟨h₁, h₂⟩ := translate_invariants b t N L k
  simp [coefficientBound, h₁, h₂]

/-- It suffices to test the positive charges strictly less than the index. -/
theorem bounds_of_charge_representatives {t m b : ℤ} {c : Coefficients}
    (ht : 0 < t) (hc : CoefficientLaws t c)
    (hreps : ∀ (n : ℕ) (r : ℤ), 0 < r → r < t → c n r ≠ 0 →
      coefficientBound t m b n r) :
    ∀ N L : ℤ, c N L ≠ 0 → coefficientBound t m b N L := by
  intro N L hn
  let k := (L + t) / (2 * t)
  let r := (L + t) % (2 * t) - t
  have heq : r + 2 * t * k = L := by
    have := Int.emod_add_mul_ediv (L + t) (2 * t)
    dsimp [r, k]
    omega
  let M := N - k * r - t * k ^ 2
  have hM : M + k * r + t * k ^ 2 = N := by dsimp [M]; ring
  have hn' : c M r ≠ 0 := by
    rw [← hc.elliptic M r k, hM, heq]
    exact hn
  rw [← hM, ← heq, bound_translate]
  have hpos : 0 ≤ M := by
    by_contra! h
    exact hn' (hc.weak M r h)
  have hrlo : -t ≤ r := by
    dsimp [r]
    have := Int.emod_nonneg (L + t) (show (2 * t : ℤ) ≠ 0 by omega)
    omega
  have hrhi : r < t := by
    dsimp [r]
    have := Int.emod_lt_of_pos (L + t) (show 0 < 2 * t by omega)
    omega
  have hzero : r ≠ 0 := by
    rintro h
    have hneg := hc.odd M r
    simp only [h, neg_zero] at hn' hneg
    apply hn'
    linear_combination (1 / 2 : ℂ) * hneg
  have hlast : r ≠ -t := by
    rintro h
    rw [h] at hn'
    have hneg := hc.odd M t
    have hell := hc.elliptic M (-t) 1
    have he : c M t = c M (-t) := by
      convert hell using 2 <;> ring
    rw [he] at hneg
    apply hn'
    linear_combination (1 / 2 : ℂ) * hneg
  have rep (s : ℤ) (hs : 0 < s) (hs' : s < t) (hn'' : c M s ≠ 0) :
      coefficientBound t m b M s := by
    have hh := hreps M.toNat s hs hs'
    rw [Int.toNat_of_nonneg hpos] at hh
    exact hh hn''
  rcases lt_or_gt_of_ne hzero with h | h
  · apply (bound_neg (L := r) ht).mp
    apply rep (-r) (by omega) (by omega)
    rw [hc.odd]
    exact neg_ne_zero.mpr hn'
  · exact rep r h hrhi hn'

private abbrev BadIndex (t : ℕ) (m b : ℤ) :=
  Σ i : Fin (t - 1), Fin (badCount (t : ℤ) m b ((i.val : ℤ) + 1))

/-- If there are fewer exceptional coefficient positions than independent
coefficient arrays, a nonzero array satisfies the bound at every position. -/
theorem exists_nonzero_bounded (V : Submodule ℂ Coefficients) [FiniteDimensional ℂ V]
    (t : ℕ) (m b : ℤ) (ht : 0 < t) (hm : 0 < m)
    (hlaws : ∀ c : V, CoefficientLaws t c.val)
    (hdim : totalBad t m b < Module.finrank ℂ V) :
    ∃ c : V, c ≠ 0 ∧ ∀ N L : ℤ, c.val N L ≠ 0 → coefficientBound t m b N L := by
  classical
  let E : V →ₗ[ℂ] (BadIndex t m b → ℂ) :=
    { toFun := fun c i => c.val (i.2.val : ℤ) ((i.1.val : ℤ) + 1)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hdim' : Module.finrank ℂ (BadIndex t m b → ℂ) < Module.finrank ℂ V := by
    simpa [BadIndex, totalBad, Module.finrank_pi, Fintype.card_sigma] using hdim
  obtain ⟨c, hker, hc⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := E) hdim')
  refine ⟨c, hc, bounds_of_charge_representatives (by exact_mod_cast ht) (hlaws c) ?_⟩
  intro n r hr hr' hn
  by_contra h
  have hbad : n < badCount (t : ℤ) m b r :=
    (bad_iff_lt_badCount _ _ _ _ _ (by exact_mod_cast ht) hm).mp (lt_of_not_ge h)
  let i : Fin (t - 1) := ⟨(r - 1).toNat, by omega⟩
  have hi : (i.val : ℤ) + 1 = r := by dsimp [i]; omega
  let j : Fin (badCount (t : ℤ) m b ((i.val : ℤ) + 1)) := ⟨n, by simpa [hi] using hbad⟩
  have hE : E c = 0 := hker
  have hz := congrFun hE (⟨i, j⟩ : BadIndex t m b)
  change c.val n ((i.val : ℤ) + 1) = 0 at hz
  exact hn (hi ▸ hz)

end OMA.R_arxiv_2011_02611_R1.Kernel

open OMA.R_arxiv_2011_02611_R1.Kernel in
theorem OMA.solution : OMA.R_arxiv_2011_02611_R1.H3 := by
  classical
  intro m d t V hm ht hfinite hdim hlaws
  let _ : FiniteDimensional ℂ V := hfinite
  have hdim' : totalBad t m (2 * (d : ℤ)) < Module.finrank ℂ V := by
    change (∑ r ∈ Finset.Ico 1 t, badCount (t : ℤ) m (2 * (d : ℤ)) (r : ℤ)) < _ at hdim
    rw [Finset.sum_Ico_eq_sum_range] at hdim
    unfold totalBad
    rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => badCount t m (2 * (d : ℤ)) ((r : ℤ) + 1))]
    simpa [Nat.cast_add, add_comm] using hdim
  obtain ⟨c, hc, hbound⟩ := exists_nonzero_bounded V t m (2 * (d : ℤ))
    (by omega) (by exact_mod_cast hm) (fun a => by
      obtain ⟨hw, ho, he⟩ := hlaws a.val a.property
      exact ⟨hw, ho, he⟩) hdim'
  exact ⟨c.val, c.property, fun h => hc (Subtype.ext h), hbound⟩
