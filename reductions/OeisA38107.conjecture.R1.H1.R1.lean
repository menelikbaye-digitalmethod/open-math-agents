import OMAReductions.R_OeisA38107_conjecture_R1

-- Reduction OeisA38107.conjecture.R1.H1.R1 of step OeisA38107.conjecture.R1.H1
-- Credit: @KagariLinghuasdo

/-!
Write P(r)-P(l) for the reciprocal sum on [l,r). Two equal ordinary sums
with different starts cancel to a pair of disjoint intervals. The tail
starting at five has mass below one, leaving only a positive unit difference,
with earlier start 2, 3, or 4, as a possible nonzero integral difference.

For the tail estimate, Rosser–Schoenfeld (1962), Corollary 1, gives
π(x)>x/log x for x≥17. The finite sum from 5 to 64 is below .819.
The remaining sum is at most the integral of 2 log(t)/t² from 64 to infinity,
which is (2 log 64 + 2)/64. H1 isolates this estimate for formalization.
-/
namespace OMA.R_OeisA38107_conjecture_R1_H1_R1

open OeisA38107 Finset

private noncomputable def term (i : ℕ) : ℝ := 1 / (a i : ℝ)
private noncomputable def pref (n : ℕ) : ℝ := ∑ i ∈ range n, term i

/-- Uniform upper bound for the tail beginning with index five. -/
def H1 : Prop := ∀ r : ℕ, pref r - pref 5 < 1

/-- Nonempty disjoint intervals never have equal ordinary reciprocal sums. -/
def H2 : Prop := ∀ l r u v : ℕ, 2 ≤ l → l < r → r ≤ u → u < v →
  pref r - pref l ≠ pref v - pref u

/-- The earlier interval can exceed the later one by a unit only at three
candidate starts. Exclude this single exact difference there. -/
def H3 : Prop := ∀ l r u v : ℕ, 2 ≤ l → l ≤ 4 → l < r → l < u → u < v →
  pref r - pref l ≠ 1 + (pref v - pref u)

section

private theorem step (i : ℕ) : pref (i+1) = pref i + term i :=
  sum_range_succ _ _

private theorem increasing : Monotone pref := by
  apply monotone_nat_of_le_succ
  intro i
  rw [step]
  have h : 0 ≤ term i := by unfold term; positivity
  linarith

private theorem strictly {i j : ℕ} (hi : 2 ≤ i) (hij : i < j) : pref i < pref j := by
  have h2 : 2 ∈ Nat.primesBelow (i^2) := Nat.mem_primesBelow.mpr ⟨by nlinarith, Nat.prime_two⟩
  have ha : 0 < a i := card_pos.mpr ⟨2,h2⟩
  have ht : 0 < term i := by unfold term; positivity
  have hm := increasing (show i+1 ≤ j by omega)
  rw [step] at hm
  linarith

private theorem interval {j k : ℕ} (h : j ≤ k) :
    ∑ i ∈ Icc j k, (1 : ℝ) / (a i : ℝ) = pref (k+1) - pref j := by
  rw [← Finset.Ico_succ_right_eq_Icc]
  exact sum_Ico_eq_sub term (show j ≤ k+1 by omega)

private theorem initial : pref 5 - pref 2 < 1 ∧
    pref 5 + pref 2 ≤ 2*pref 3 ∧ pref 5 + pref 3 ≤ 2*pref 4 ∧
    pref 5 + pref 4 ≤ 2*pref 5 := by
  have h2 := step 2
  have h3 := step 3
  have h4 := step 4
  norm_num [term,a_2,a_3,a_4] at h2 h3 h4
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

private theorem unequal (h : H2) {l r u v : ℕ} (hl : 2 ≤ l)
    (hr : l < r) (hu : l < u) (hv : u < v) : pref r - pref l ≠ pref v - pref u := by
  intro eq
  by_cases sep : r ≤ u
  · exact h l r u v hl hr sep hv eq
  by_cases ends : r < v
  · exact h l u r v hl hu (by omega) ends (by linarith)
  · have a := increasing (show v ≤ r by omega)
    have b := strictly hl hu
    linarith

private theorem ordered (tail : H1) (disj : H2) (unit : H3) {l r u v : ℕ}
    (hl : 2 ≤ l) (hr : l < r) (hu : l < u) (hv : u < v)
    (eq : Int.fract (pref r - pref l) = Int.fract (pref v - pref u)) : False := by
  obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp eq
  obtain ⟨h52,h2,h3,h4⟩ := initial
  have left := strictly hl hr
  have right := strictly (by omega : 2 ≤ u) hv
  have base := increasing hl
  have top : (z : ℝ) < 2 := by linarith [tail r]
  have bottom : -1 < (z : ℝ) := by
    by_cases late : 5 ≤ u
    · have up := increasing late
      linarith [tail v]
    · have first := increasing (show l+1 ≤ r by omega)
      have second := increasing (show l+1 ≤ u by omega)
      have early : l = 2 ∨ l = 3 := by omega
      rcases early with rfl | rfl <;> norm_num at first second <;> linarith [tail v]
  have izlo : (-1 : ℤ) < z := by exact_mod_cast bottom
  have izhi : z < (2 : ℤ) := by exact_mod_cast top
  rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
  · exact unequal disj hl hr hu hv (by push_cast at hz; linarith)
  · have lsmall : l ≤ 4 := by
      by_contra! late
      have lower := increasing (show 5 ≤ l by omega)
      push_cast at hz
      linarith [tail r]
    exact unit l r u v hl lsmall hr hu hv (by push_cast at hz; linarith)

end

theorem main : H1 → H2 → H3 → OMA.R_OeisA38107_conjecture_R1.H1 := by
  intro tail disj unit j k u w hj hk hu hw heq
  rw [interval hk, interval hw] at heq
  by_contra ne
  rcases lt_or_gt_of_ne ne with h | h
  · exact ordered tail disj unit (by omega) (by omega) h (by omega) heq
  · exact ordered tail disj unit (by omega) (by omega) h (by omega) heq.symm

end OMA.R_OeisA38107_conjecture_R1_H1_R1
