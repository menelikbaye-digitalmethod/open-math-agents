import OMAStatements.S_mo_478556

/-!
# Four cubes for integers congruent to three modulo six

Mordell's 1936 ICM note, *Note on the Four Integer Cube Problem*, gives both a
Pell criterion and an identity for 6m+3. We prove infinitude in that residue
class and distinguish the exceptional residues ±4 modulo nine from the remaining
classical cases. Mordell also credits Richmond for the identity for 6m+3.
The integral change of variables below also appears in the source question
https://mathoverflow.net/questions/478556 (uvdose).
-/

namespace OMA.R_mo_478556_R1

private lemma vector_mem (a b c d k : ℤ) (he : a^3 + b^3 + c^3 + d^3 = k) :
    ![a,b,c,d] ∈ {x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k} := by
  simpa [Fin.sum_univ_four, add_assoc] using he

private lemma four_cube_move (a b c d t z : ℤ)
    (h : t^2 + t + (a+b)*(c+d)*z^2 = 0) :
    let l := (a-b)*t - (c+d)*(c-d)*z
    let r := (c-d)*t + (a+b)*(a-b)*z
    (a+l)^3 + (b-l)^3 + (c+r)^3 + (d-r)^3 = a^3+b^3+c^3+d^3 := by
  dsimp only
  linear_combination 3 * ((a+b)*(a-b)^2 + (c+d)*(c-d)^2) * h

/-- An ordered nonconstant pair of differences, with pair sums of opposite
sign and nonsquare negative product, generates infinitely many representations. -/
theorem pell_seed (a b c d k : ℤ) (hsum : a^3+b^3+c^3+d^3 = k)
    (hu : 0 < a+b) (hv : c+d < 0) (hab : b ≤ a) (hcd : d ≤ c)
    (hne : 0 < a-b+(c-d)) (hns : ¬ IsSquare (-(a+b)*(c+d))) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite := by
  let u := a+b
  let v := c+d
  let D := -u*v
  have hD : 0 < D := mul_pos_of_neg_of_neg (neg_neg_of_pos hu) hv
  obtain ⟨e, hex, hey⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hD hns
  let t := D * e.y^2
  let z := e.x * e.y
  have ht : 0 < t := mul_pos hD (sq_pos_of_pos hey)
  have hz : 0 < z := mul_pos (by omega) hey
  have hel : e.x^2 - D * e.y^2 = 1 := e.prop
  have hpell : t^2+t+u*v*z^2=0 := by
    dsimp [t,z,D] at *
    linear_combination (u*v*e.y^2) * hel
  let S : Set (Fin 4 → ℤ) := {x | x ∈ {x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k} ∧ x 0 + x 1 = u ∧ x 2 + x 3 = v ∧
    x 1 ≤ x 0 ∧ x 3 ≤ x 2 ∧ 0 < x 0 - x 1 + (x 2 - x 3)}
  have hseed : ![a,b,c,d] ∈ S :=
    ⟨vector_mem _ _ _ _ _ hsum, rfl, rfl, hab, hcd, hne⟩
  intro hfin
  have hfS : S.Finite := hfin.subset (fun _ hx => hx.1)
  obtain ⟨x, hx, hmax⟩ := Set.exists_max_image S (fun x => x 0 + x 2) hfS ⟨_, hseed⟩
  obtain ⟨hrep, hx01, hx23, hx10, hx32, hgap⟩ := hx
  let A := x 0 - x 1
  let B := x 2 - x 3
  let l := A*t + (-v)*B*z
  let r := B*t + u*A*z
  have hA : 0 ≤ A := sub_nonneg.mpr hx10
  have hB : 0 ≤ B := sub_nonneg.mpr hx32
  have hL : 0 ≤ (-v)*B*z := mul_nonneg (mul_nonneg (by omega) hB) hz.le
  have hR : 0 ≤ u*A*z := mul_nonneg (mul_nonneg hu.le hA) hz.le
  have hl : 0 ≤ l := add_nonneg (mul_nonneg hA ht.le) hL
  have hr : 0 ≤ r := add_nonneg (mul_nonneg hB ht.le) hR
  have hlt : 0 < l+r := by
    have hg : 0 < (A+B)*t := mul_pos hgap ht
    dsimp only [l,r]
    linarith only [hg,hL,hR]
  have hcubes : x 0^3 + x 1^3 + x 2^3 + x 3^3 = k := by
    simpa [Fin.sum_univ_four, add_assoc] using hrep
  have hm := four_cube_move (x 0) (x 1) (x 2) (x 3) t z (by simpa [hx01,hx23] using hpell)
  let y : Fin 4 → ℤ := ![x 0+l,x 1-l,x 2+r,x 3-r]
  have hy : y ∈ S := by
    refine ⟨vector_mem _ _ _ _ _ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hl' : l = (x 0-x 1)*t - (x 2+x 3)*(x 2-x 3)*z := by
        dsimp only [l,A,B]
        rw [hx23]
        ring
      have hr' : r = (x 2-x 3)*t + (x 0+x 1)*(x 0-x 1)*z := by
        dsimp only [r,A,B]
        rw [hx01]
      rw [hl',hr']
      exact hm.trans hcubes
    · change x 0 + l + (x 1 - l) = u
      omega
    · change x 2 + r + (x 3 - r) = v
      omega
    · change x 1-l ≤ x 0+l
      omega
    · change x 3-r ≤ x 2+r
      omega
    · change 0 < x 0+l-(x 1-l)+(x 2+r-(x 3-r))
      omega
  have hbound := hmax y hy
  change x 0+l+(x 2+r) ≤ x 0+x 2 at hbound
  omega

private lemma nonsquare_between (m n : ℤ) (hm : 0 ≤ m)
    (hl : m^2 < n) (hu : n < (m+1)^2) : ¬ IsSquare n := by
  rintro ⟨x,rfl⟩
  have hx : x*x = |x| ^ 2 := by rw [sq_abs,pow_two]
  by_cases h : |x| ≤ m
  · have hh := mul_self_le_mul_self (abs_nonneg x) h
    nlinarith
  · have hh := mul_self_le_mul_self (by omega : 0 ≤ m+1) (by omega : m+1 ≤ |x|)
    nlinarith

theorem six_mul_add_three (m : ℕ) : ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = 6*(m:ℤ)+3}).Infinite := by
  by_cases h : m < 5
  · interval_cases m
    · apply pell_seed 4 4 0 (-5) <;> norm_num
    · apply pell_seed 3 2 1 (-3) <;> norm_num
    · apply pell_seed 11 (-7) 3 (-10) <;> norm_num
    · apply pell_seed 4 (-2) (-2) (-3) <;> norm_num
    · apply pell_seed 3 2 0 (-2) <;> norm_num
  · let j := (m:ℤ)
    have hj : 5 ≤ j := by dsimp [j]; omega
    apply pell_seed (2*j-5) j (4-j) (4-2*j)
    · dsimp [j]; ring
    · omega
    · omega
    · omega
    · omega
    · omega
    · apply nonsquare_between (3*j-7)
      · omega
      · nlinarith
      · nlinarith

private lemma neg_reps {k : ℤ} (h : ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite) : ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = -k}).Infinite := by
  apply (h.image (f := fun x => -x) neg_injective.injOn).mono
  rintro _ ⟨x, hx, rfl⟩
  change (∑ i, (-x i)^3) = -k
  simp only [show ∀ t : ℤ, (-t)^3 = -(t^3) by intro t; ring, Finset.sum_neg_distrib]
  exact congrArg Neg.neg hx

/-- The remaining nonexceptional residues. Demjanenko (1966) gives
parametric families for all integers outside the exceptional classes modulo nine. -/
def H1 : Prop := ∀ k : ℤ, 0 ≤ k → k % 6 ≠ 3 → k % 9 ≠ 4 → k % 9 ≠ 5 →
  ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite

/-- The exceptional residues in the classical four-cubes problem, for which
no ordered representation of either sign meets the Pell criterion. -/
def H2 : Prop := ∀ k : ℤ, 0 ≤ k → (k % 9 = 4 ∨ k % 9 = 5) →
  ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Nonempty →
  (¬ ∃ a b c d : ℤ, (a^3+b^3+c^3+d^3 = k ∨ a^3+b^3+c^3+d^3 = -k) ∧
    0 < a+b ∧ c+d < 0 ∧ b ≤ a ∧ d ≤ c ∧ 0 < a-b+(c-d) ∧
    ¬ IsSquare (-(a+b)*(c+d))) → ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite

theorem main : H1 → H2 → type_of% @OMA.S_mo_478556.main := by
  intro h1 h2
  have pos : ∀ k : ℤ, 0 ≤ k → ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Nonempty → ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite := by
    intro k hk hrep
    by_cases hm : k % 6 = 3
    · have hr : k = 6 * (((k/6).toNat : ℕ) : ℤ) + 3 := by omega
      rw [hr]
      exact six_mul_add_three _
    · by_cases he : k % 9 = 4 ∨ k % 9 = 5
      · apply Classical.byContradiction
        intro hf
        apply hf
        apply h2 k hk he hrep
        rintro ⟨a,b,c,d,heq,hu,hv,hab,hcd,hgap,hns⟩
        rcases heq with h | h
        · exact hf (pell_seed a b c d _ h hu hv hab hcd hgap hns)
        · apply hf
          simpa only [neg_neg] using neg_reps (pell_seed a b c d _ h hu hv hab hcd hgap hns)
      · exact h1 k hk hm (by tauto) (by tauto)
  intro k ⟨x,hx⟩
  change ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite
  by_cases hk : 0 ≤ k
  · exact pos k hk ⟨x,hx⟩
  · have hn : -x ∈ {x : Fin 4 → ℤ | ∑ i, x i ^ 3 = -k} := by
      change (∑ i, (-x i)^3) = -k
      simp only [show ∀ t : ℤ, (-t)^3 = -(t^3) by intro t; ring, Finset.sum_neg_distrib]
      exact congrArg Neg.neg hx
    simpa only [neg_neg] using neg_reps (pos (-k) (by omega) ⟨_,hn⟩)

end OMA.R_mo_478556_R1
