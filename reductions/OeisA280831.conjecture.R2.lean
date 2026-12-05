import FormalConjectures.OEIS.«280831»

-- Credit: @perturbedmuffin

/-!
For u*v=420y³z, a square gap v−u=x² gives
x⁴+1680y³z=(x²+2u)². The two square conditions can be considered as
separate marginals on the set of divisor pairs. Their overlap supplies a
restricted four-square representation in the residue class 7 modulo 8.
-/

namespace OMA.R_OeisA280831_conjecture_R2

open OeisA280831 (A)

private def productValue (t : ℕ × ℕ × ℕ) : ℕ := 420 * t.1 ^ 3 * t.2.1

private def gap (t : ℕ × ℕ × ℕ) : ℕ := productValue t / t.2.2 - t.2.2

private def used (t : ℕ × ℕ × ℕ) : ℕ := t.1 ^ 2 + t.2.1 ^ 2 + gap t

private def candidates (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 n).product ((Finset.Icc 1 n).product (Finset.Icc 1 (420 * n ^ 4)))).filter
    fun t => t.2.2 ∣ productValue t ∧ t.2.2 < productValue t / t.2.2 ∧ used t ≤ n

private noncomputable def gapSquares (n : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (candidates n).filter fun t => IsSquare (gap t)

private noncomputable def residualSquares (n : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (candidates n).filter fun t => IsSquare (n - used t)

private theorem gapSquares_nonempty {n : ℕ} (hn : 7 ≤ n) : (gapSquares n).Nonempty := by
  classical
  refine ⟨(1, 1, 20), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · have hnexp : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ (by omega)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by omega⟩, ?_⟩, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by change 1 ≤ n; omega⟩,
        Finset.mem_Icc.mpr ⟨by decide, by change 20 ≤ 420 * n ^ 4; omega⟩⟩
    · norm_num [productValue, gap, used]
      omega
  · exact ⟨1, by decide⟩

private theorem of_overlap {n : ℕ} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ (gapSquares n) ∩ (residualSquares n)) : A n := by
  classical
  obtain ⟨hg, hw⟩ := Finset.mem_inter.mp ht
  obtain ⟨ht, hsq⟩ := Finset.mem_filter.mp hg
  obtain ⟨_, hw⟩ := Finset.mem_filter.mp hw
  obtain ⟨_, hd, horder, hused⟩ := Finset.mem_filter.mp ht
  obtain ⟨x, hx⟩ := hsq
  obtain ⟨w, hw⟩ := hw
  let y := t.1
  let z := t.2.1
  let u := t.2.2
  let v := productValue t / u
  change v - u = x * x at hx
  change u < v at horder
  have hv : v = u + x ^ 2 := by rw [pow_two]; omega
  have hprod : u * v = 420 * y ^ 3 * z := Nat.mul_div_cancel' hd
  change y ^ 2 + z ^ 2 + (v - u) ≤ n at hused
  change n - (y ^ 2 + z ^ 2 + (v - u)) = w * w at hw
  refine ⟨x, y, z, w, ?_, x ^ 2 + 2 * u, ?_⟩
  · rw [hx] at hw hused
    rw [show x ^ 2 = x * x by ring, show w ^ 2 = w * w by ring]
    omega
  · rw [hv] at hprod
    calc
      x ^ 4 + 1680 * y ^ 3 * z = x ^ 4 + 4 * (420 * y ^ 3 * z) := by ring
      _ = (x ^ 2 + 2 * u) * (x ^ 2 + 2 * u) := by rw [← hprod]; ring

private theorem scale_four {n : ℕ} (h : A n) : A (4 * n) := by
  obtain ⟨x, y, z, w, heq, r, hr⟩ := h
  refine ⟨2 * x, 2 * y, 2 * z, 2 * w, ?_, 4 * r, ?_⟩
  · rw [heq]
    ring
  · calc
      (2 * x) ^ 4 + 1680 * (2 * y) ^ 3 * (2 * z) = 16 * (x ^ 4 + 1680 * y ^ 3 * z) := by ring
      _ = 4 * r * (4 * r) := by rw [hr]; ring

/-- The three-square branch after stripping factors of four. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 4 ≠ 0 → n % 8 ≠ 7 → ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2

/-- A divisor pair leaves a square residual when its gap need only be positive. -/
def H2 : Prop := ∀ n : ℕ, n % 8 = 7 → (residualSquares n).Nonempty

/-- The overlap has at least a fixed positive fraction of the count
predicted from the independent square-gap and square-residual marginals. -/
def H3 : Prop := ∃ C : ℕ, ∀ n : ℕ, n % 8 = 7 →
  (gapSquares n).card * (residualSquares n).card ≤
    C * (candidates n).card * ((gapSquares n) ∩ (residualSquares n)).card

theorem main : H1 → H2 → H3 → type_of% @OeisA280831.conjecture := by
  intro three residual correlation n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst n
      exact OeisA280831.a_0
    by_cases hn4 : n % 4 = 0
    · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hn4
      exact scale_four (ih m (by omega))
    by_cases hn7 : n % 8 = 7
    · have hA := Finset.card_pos.mpr (gapSquares_nonempty (by omega : 7 ≤ n))
      have hB := Finset.card_pos.mpr (residual n hn7)
      obtain ⟨C, hC⟩ := correlation
      have hbound := hC n hn7
      have hBoth : ((gapSquares n) ∩ (residualSquares n)).Nonempty := by
        apply Finset.card_pos.mp
        by_contra! hzero
        have hz : ((gapSquares n) ∩ (residualSquares n)).card = 0 :=
          Nat.eq_zero_of_le_zero hzero
        rw [hz, mul_zero] at hbound
        exact (not_le_of_gt (Nat.mul_pos hA hB)) hbound
      obtain ⟨t, ht⟩ := hBoth
      exact of_overlap ht
    · obtain ⟨a, b, c, h⟩ := three n hn4 hn7
      exact ⟨a, 0, b, c, by rw [h]; ring, a ^ 2, by ring⟩

end OMA.R_OeisA280831_conjecture_R2
