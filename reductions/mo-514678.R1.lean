import OMAStatements.S_mo_514678
import Mathlib

/-!
Myungheon Lee and collaborators proposed reflecting a signed half-permutation around zero.
This reduction separates the ordering of the positive magnitudes from the choice of signs.
-/
namespace OMA.R_mo_514678_R1

/-- An unsigned ordering with an admissible discriminant at each triple. -/
def H1 : Prop := ∀ n : ℕ, ∃ b : ℕ → ℤ,
    Set.BijOn b (Set.Iio n) (Set.Icc 1 (n : ℤ)) ∧ ∀ i, i+2 < n → (IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨ IsSquare (b (i+1)^2 + 4*b i*b (i+2)))

/-- The signs allowed independently by the triples can be realized simultaneously. -/
def H2 : Prop := ∀ (n : ℕ) (b : ℕ → ℤ), (∀ i, i+2 < n → (IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨ IsSquare (b (i+1)^2 + 4*b i*b (i+2)))) →
    ∃ s : ℕ → ℤ, (∀ i, s i = b i ∨ s i = -b i) ∧
      ∀ i, i+2 < n → IsSquare (s (i+1)^2 - 4*s i*s (i+2))

theorem main : H1 → H2 → type_of% @OMA.S_mo_514678.main := by
  intro paths signs n
  obtain ⟨b, hb, tests⟩ := paths n
  obtain ⟨s, hs, sq⟩ := signs n b tests
  let a (i : ℕ) : ℤ := if i < n then s i else if i=n then 0 else -s (2*n-i)
  have left (i : ℕ) (h : i < n) : a i = s i := if_pos h
  have mid : a n = 0 := by simp [a]
  have right (i : ℕ) (h : n < i) : a i = -s (2*n-i) := by simp [a,show ¬i < n by omega,ne_of_gt h]
  have bounds (i : ℕ) (hi : i < n) : 1 ≤ b i ∧ b i ≤ (n:ℤ) := hb.mapsTo hi
  have abs_s (i : ℕ) (hi : i < n) : |s i| = b i := by
    rcases hs i with h|h <;> rw [h] <;> simp [abs_of_nonneg (show 0≤b i by have := bounds i hi; omega)]
  have maps : Set.MapsTo a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) (n:ℤ)) := by
    intro i hi
    obtain ⟨_,hi⟩ := hi
    change -(n:ℤ) ≤ a i ∧ a i ≤ n
    rcases lt_trichotomy i n with h|h|h
    · rw [left i h]; exact abs_le.mp ((abs_s i h).le.trans (bounds i h).2)
    · subst i; rw [mid]; omega
    · rw [right i h]
      have hj : 2*n-i < n := by omega
      have z := abs_le.mp ((abs_s _ hj).le.trans (bounds _ hj).2)
      omega
  have surj : Set.SurjOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) (n:ℤ)) := by
    intro z hz
    by_cases h : z=0
    · subst z; exact ⟨n,⟨by omega,by omega⟩,mid⟩
    have hab : |z| ∈ Set.Icc 1 (n:ℤ) := ⟨by have := abs_pos.mpr h; omega,abs_le.mpr hz⟩
    obtain ⟨i,hi,e⟩ := hb.surjOn hab
    change i < n at hi
    rcases abs_eq_abs.mp ((abs_s i hi).trans e) with e'|e'
    · exact ⟨i,⟨by omega,by omega⟩,(left i hi).trans e'⟩
    · refine ⟨2*n-i,⟨by omega,by omega⟩,?_⟩
      rw [right _ (by omega), show 2*n-(2*n-i)=i by omega,e',neg_neg]
  have inj : Set.InjOn a (Set.Icc 0 (2*n)) := by
    refine Set.injOn_of_ncard_image_eq ?_ (Set.finite_Icc _ _)
    rw [Set.Subset.antisymm maps.image_subset surj, Set.ncard_Icc_nat,
      ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    omega
  refine ⟨a,⟨maps,inj,surj⟩,?_⟩
  intro i hi htop
  by_cases lo : i+1 < n
  · rw [left i (by omega),left (i-1) (by omega),left (i+1) lo]
    simpa only [show i-1+1=i by omega,show i-1+2=i+1 by omega] using sq (i-1) (by omega)
  by_cases pre : i+1=n
  · rw [pre,mid]; simpa using (IsSquare.sq (a i))
  by_cases ce : i=n
  · subst i
    rw [mid,left (n-1) (by omega),right (n+1) (by omega),show 2*n-(n+1)=n-1 by omega]
    exact ⟨2*s (n-1),by ring⟩
  by_cases post : i=n+1
  · rw [show i-1=n by omega,mid]; simpa using (IsSquare.sq (a i))
  rw [right i (by omega),right (i-1) (by omega),right (i+1) (by omega)]
  let j := 2*n-(i+1)
  have e1 : j+1=2*n-i := by dsimp [j]; omega
  have e2 : j+2=2*n-(i-1) := by dsimp [j]; omega
  have w := sq j (by dsimp [j]; omega)
  rw [e1,e2] at w
  convert w using 1 <;> dsimp [j] <;> ring

end OMA.R_mo_514678_R1
