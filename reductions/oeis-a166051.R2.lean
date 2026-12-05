import OMAStatements.S_oeis_a166051
import Mathlib

/-!
Write S(u) for the Jacobi character sum on [1,u]. When k = 5 mod 8 and
3 does not divide k, doubling and reflection partition [1,k/3] and give
S(k/6) + S(k/2) = 0. If both sums are nonnegative, they vanish. The
neighbor immediately before or after k/6 then gives a negative partial sum
when (5/k) = 1. Thus these moduli can be removed from the open case.

The reflection lemma follows PR 142358. That earlier reduction handles the classes k = 1 mod 8
and nonsquarefree k. The sixth-interval obstruction below addresses its
remaining squarefree class. Its proof works for nonsquarefree moduli as well.
-/

namespace OMA.R_oeis_a166051_R2
open Finset

private abbrev χ (k i : ℕ) := jacobiSym (i : ℤ) k
private abbrev S (k u : ℕ) := ∑ i ∈ Icc 1 u, χ k i

private lemma reflect {k i : ℕ} (h : k % 4 = 1) (hi : i ≤ k) :
    χ k (k-i) = χ k i := by
  have hm : (↑(k-i) : ℤ) % (k : ℤ) = (-(i : ℤ)) % (k : ℤ) := by
    rw [Nat.cast_sub hi, sub_eq_neg_add, Int.add_emod_right]
  rw [χ, χ, jacobiSym.mod_left' hm, jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_one_mod_four h, one_mul]

private lemma symbol_two {k : ℕ} (h : k % 8 = 5) : jacobiSym 2 k = -1 := by
  have ho : Odd k := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight, h, Nat.odd_iff.mp ho]
  norm_num

private lemma double_neg {k i : ℕ} (h : k % 8 = 5) : χ k (2*i) = -χ k i := by
  change jacobiSym (↑(2*i) : ℤ) k = -jacobiSym (i : ℤ) k
  rw [Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, symbol_two h, neg_one_mul]

private lemma sixth_identity {k : ℕ} (hk : k % 8 = 5) (h3 : k % 3 ≠ 0) :
    S k (k/6) + S k (k/2) = 0 := by
  let A := Icc 1 (k/6)
  let B := Icc (k/3+1) (k/2)
  have sets : Icc 1 (k/3) = A.image (2*·) ∪ B.image (fun j => k-2*j) := by
    ext i
    simp only [A, B, mem_Icc, mem_union, mem_image]
    constructor
    · rintro ⟨hi, hj⟩
      by_cases he : i % 2 = 0
      · exact Or.inl ⟨i/2, ⟨by omega, by omega⟩, by omega⟩
      · exact Or.inr ⟨(k-i)/2, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨j, ⟨_,_⟩,rfl⟩ | ⟨j, ⟨_,_⟩,rfl⟩) <;> constructor <;> omega
  have disj : Disjoint (A.image (2*·)) (B.image (fun j => k-2*j)) := by
    rw [Finset.disjoint_left]
    intro i ha hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,he⟩ := mem_image.mp hb
    have := (mem_Icc.mp hy).2
    omega
  have sb : ∑ j ∈ B, χ k j = S k (k/2) - S k (k/3) := by
    have union : Icc 1 (k/2) = Icc 1 (k/3) ∪ B := by
      ext j
      simp only [B, mem_Icc, mem_union]
      omega
    have dj : Disjoint (Icc 1 (k/3)) B := by
      rw [disjoint_left]
      intro j hj hj'
      have := (mem_Icc.mp hj).2
      have := (mem_Icc.mp hj').1
      omega
    unfold S
    rw [union, sum_union dj]
    omega
  have eq : S k (k/3) = -S k (k/6) - ∑ j ∈ B, χ k j := by
    change (∑ i ∈ Icc 1 (k/3), χ k i) = _
    rw [sets, sum_union disj, sum_image, sum_image]
    · have refl : ∀ j ∈ B, χ k (k-2*j) = -χ k j := by
        intro j hj
        have := (mem_Icc.mp hj).2
        rw [reflect (by omega) (by omega), double_neg hk]
      simp_rw [double_neg hk]
      rw [sum_congr rfl refl, sum_neg_distrib, sum_neg_distrib]
      rfl
    · intro x hx y hy he
      have xb : x ≤ k/2 := (mem_Icc.mp hx).2
      have yb : y ≤ k/2 := (mem_Icc.mp hy).2
      change k-2*x = k-2*y at he
      omega
    · intro x _ y _ he
      change 2*x = 2*y at he
      omega
  rw [sb] at eq
  omega

private lemma symbol_six {k : ℕ} (hk : k % 8 = 5) (h3 : k % 3 ≠ 0) :
    jacobiSym 6 k = if k%3 = 1 then -1 else 1 := by
  have reciprocity : jacobiSym 3 k = jacobiSym (k : ℤ) 3 :=
    jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) (by omega)
  rw [show (6 : ℤ) = 2*3 by norm_num, jacobiSym.mul_left, symbol_two hk, reciprocity,
    jacobiSym.mod_left (k : ℤ) 3]
  simp only [Nat.cast_ofNat]
  split_ifs with h
  · have hh : (k : ℤ) % 3 = 1 := by exact_mod_cast h
    rw [hh]
    norm_num
  · have hh : (k : ℤ) % 3 = 2 := by exact_mod_cast (show k % 3 = 2 by omega)
    rw [hh]
    norm_num

private lemma sum_next (k u : ℕ) : S k (u+1) = S k u + χ k (u+1) := by
  have eq : Icc 1 (u+1) = insert (u+1) (Icc 1 u) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  unfold S
  rw [eq,sum_insert (by simp), add_comm]

theorem negative_prefix_of_five_residue {k : ℕ} (hbig : 165 < k) (hk : k % 8 = 5)
    (h3 : k % 3 ≠ 0) (h5 : jacobiSym 5 k = 1) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k-1)/2 ∧ S k u < 0 := by
  by_contra! none
  have hs := sixth_identity hk h3
  have sa := none (k/6) (by omega) (by omega)
  have sh := none (k/2) (by omega) (by omega)
  have hz : S k (k/6) = 0 := by omega
  have prod (j : ℕ) : χ k (6*j) = jacobiSym 6 k * χ k j := by
    simp only [χ, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left]
  by_cases h : k%3 = 1
  · let j := k/6 + 1
    have hm : (↑(6*j) : ℤ) % k = (5 : ℤ) % k := by
      have : (↑(6*j) : ℤ) = (5 : ℤ) + k := by dsimp [j]; omega
      rw [this, Int.add_emod_right]
    have he : χ k (6*j) = jacobiSym 5 k := jacobiSym.mod_left' hm
    rw [prod, symbol_six hk h3, if_pos h, h5] at he
    have sn := sum_next k (k/6)
    have hn := none j (by dsimp [j]; omega) (by dsimp [j]; omega)
    change S k j = S k (k/6) + χ k j at sn
    omega
  · let j := k/6
    have hm : (↑(6*j) : ℤ) % k = (-5 : ℤ) % k := by
      have : (↑(6*j) : ℤ) = (-5 : ℤ) + k := by dsimp [j]; omega
      rw [this, Int.add_emod_right]
    have he : χ k (6*j) = jacobiSym (-5) k := jacobiSym.mod_left' hm
    rw [prod, symbol_six hk h3, if_neg h, jacobiSym.neg 5 (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_one_mod_four (by omega), h5] at he
    have sn := sum_next k (j-1)
    rw [show j-1+1 = j by dsimp [j]; omega] at sn
    have hn := none (j-1) (by dsimp [j]; omega) (by dsimp [j]; omega)
    change S k j = 0 at hz
    omega

/-- The cases covered by character cancellation or an imprimitive character. -/
def H1 : Prop :=
  ∀ k : ℕ, 165 < k → k % 4 = 1 → ¬ IsSquare k → (k % 8 = 1 ∨ ¬ Squarefree k) →
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k-1)/2 ∧ ∑ i ∈ Icc 1 u, jacobiSym (i : ℤ) k < 0

/-- In the squarefree class, only multiples of 3 or nonresidue/ramified 5 remain. -/
def H2 : Prop :=
  ∀ k : ℕ, 165 < k → k % 8 = 5 → Squarefree k →
    (k % 3 = 0 ∨ jacobiSym 5 k ≠ 1) →
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k-1)/2 ∧ ∑ i ∈ Icc 1 u, jacobiSym (i : ℤ) k < 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a166051.main := by
  intro h₁ h₂ k hk h4 hs
  by_cases he : k % 8 = 1 ∨ ¬ Squarefree k
  · exact h₁ k hk h4 hs he
  push Not at he
  have h8 : k % 8 = 5 := by omega
  by_cases hard : k % 3 = 0 ∨ jacobiSym 5 k ≠ 1
  · exact h₂ k hk h8 he.2 hard
  push Not at hard
  exact negative_prefix_of_five_residue hk h8 hard.1 hard.2

end OMA.R_oeis_a166051_R2
