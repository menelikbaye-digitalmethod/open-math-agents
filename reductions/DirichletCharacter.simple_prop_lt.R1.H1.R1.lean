import OMAReductions.R_DirichletCharacter_simple_prop_lt_R1

-- Reduction DirichletCharacter.simple_prop_lt.R1.H1.R1 of step DirichletCharacter.simple_prop_lt.R1.H1
-- Credit: @csjune

namespace OMA.R_DirichletCharacter_simple_prop_lt_R1_H1_R1

open ZetaZeros Filter Classical
open scoped BigOperators Topology


theorem triple_bound (K : ℝ → ℝ) (even : ∀ z, K (-z) = K z) (Y : Finset ℝ) (R : ℝ)
    {n : ℕ} (x : Fin n → Fin 3 → ℝ) (mem : ∀ i j, x i j ∈ Y)
    (inj : Function.Injective (fun v : Fin n × Fin 3 => x v.1 v.2))
    (diam : ∀ i j k, |x i j-x i k| ≤ R) :
    2 * (∑ i, ((K (x i 0 - x i 1))^2 + (K (x i 1-x i 2))^2 + (K (x i 0-x i 2))^2)) ≤
      ∑ q ∈ ((Y ×ˢ Y).filter (fun q : ℝ × ℝ => q.1 ≠ q.2 ∧ |q.1-q.2| ≤ R)), (K (q.1-q.2))^2 := by
  classical
  let oriented : Finset (Fin 3 × Fin 3) := {(0,1),(1,0),(1,2),(2,1),(0,2),(2,0)}
  let src := (Finset.univ : Finset (Fin n)) ×ˢ oriented
  let send (p : Fin n × (Fin 3 × Fin 3)) := (x p.1 p.2.1,x p.1 p.2.2)
  have unique : Function.Injective send := by
    rintro ⟨i,j,k⟩ ⟨a,b,c⟩ eq
    have ab : (i,j) = (a,b) := inj (congrArg Prod.fst eq)
    have ac : (i,k) = (a,c) := inj (congrArg Prod.snd eq)
    grind
  have sub : src.image send ⊆ ((Y ×ˢ Y).filter (fun q : ℝ × ℝ => q.1 ≠ q.2 ∧ |q.1-q.2| ≤ R)) := by
    intro q hq
    obtain ⟨⟨i,j,k⟩,h,rfl⟩ := Finset.mem_image.mp hq
    have hjk : j ≠ k := by
      have hm := (Finset.mem_product.mp h).2
      have distinct : ∀ e ∈ oriented, e.1 ≠ e.2 := by decide
      exact distinct _ hm
    have ne : x i j ≠ x i k := fun he => hjk (congrArg Prod.snd (inj (a₁ := (i,j)) (a₂ := (i,k)) he))
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem i j,mem i k⟩,ne,diam i j k⟩
  have symm (a b : ℝ) : K (b-a) = K (a-b) := by rw [← even (a-b),neg_sub]
  calc
    _ = ∑ p ∈ src, (K ((send p).1-(send p).2))^2 := by
      rw [Finset.mul_sum, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro i _
      simp +decide [oriented,send]
      rw [symm (x i 0) (x i 1),symm (x i 1) (x i 2),symm (x i 0) (x i 2)]
      ring
    _ = ∑ q ∈ src.image send, (K (q.1-q.2))^2 := by rw [Finset.sum_image unique.injOn]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => sq_nonneg _)

theorem kernel_even (x c : ℝ) :
    (Real.sinc (Real.pi * (-x) - c) + Real.sinc (Real.pi * (-x) + c)) / (2 * Real.sinc c) =
    (Real.sinc (Real.pi * x - c) + Real.sinc (Real.pi * x + c)) / (2 * Real.sinc c) := by
  rw [show Real.pi * (-x)-c = -(Real.pi*x+c) by ring,
      show Real.pi * (-x)+c = -(Real.pi*x-c) by ring,Real.sinc_neg,Real.sinc_neg,add_comm]

private theorem diagonal_bound (Z : Finset ℂ) (m : ℂ → ℕ)
    (partner : ∀ z ∈ Z, z.re ≠ 1/2 → m z = 1 → ∃ w ∈ Z, w ≠ z ∧ w.im = z.im ∧ 0 < m w) :
    2 * (∑ z ∈ Z, m z) ≤ (∑ z ∈ Z, m z * ∑ w ∈ Z with w.im = z.im, m w) + (Z.filter fun z => z.re = 1/2 ∧ m z = 1).card := by
  classical
  let fiber (z : ℂ) := Z.filter fun w => w.im = z.im
  have point (z : ℂ) (hz : z ∈ Z) :
      2*m z ≤ m z * (∑ w ∈ fiber z, m w) + (if z.re = 1/2 ∧ m z = 1 then 1 else 0) := by
    have hz' : z ∈ fiber z := Finset.mem_filter.mpr ⟨hz,rfl⟩
    have own : m z ≤ ∑ w ∈ fiber z, m w := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hz'
    by_cases zero : m z = 0
    · simp [zero]
    by_cases one : m z = 1
    · by_cases line : z.re = 1/2
      · simp [line,one] at *; omega
      · obtain ⟨w,hw,ne,im,pos⟩ := partner z hz line one
        have hw' : w ∈ fiber z := Finset.mem_filter.mpr ⟨hw,im⟩
        have sub : ({z,w} : Finset ℂ) ⊆ fiber z := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact hz'
          · exact hw'
        have two : (∑ v ∈ ({z,w} : Finset ℂ), m v) ≤ ∑ v ∈ fiber z, m v :=
          Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
        simp [ne.symm,one] at two
        simp [line,one]; omega
    · have two : 2 ≤ ∑ w ∈ fiber z, m w := by omega
      have prod := Nat.mul_le_mul_left (m z) two
      simpa [one,Nat.mul_comm 2] using prod
  have all := Finset.sum_le_sum point
  rwa [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at all

/-- Off-critical simple zeros have a distinct zero of positive order at the same height.
The reflected zero `1 - conj z` is the natural candidate from the functional equation. -/
def H1 : Prop := ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
  ∀ (T : ℝ), 0 < T → ∀ Z : Finset ℂ,
  (Z : Set ℂ) = nontrivialZeros (DirichletCharacter.LFunction χ) T (2*T) →
  let m := analyticOrderNatAt (DirichletCharacter.LFunction χ)
  ∀ z ∈ Z, z.re ≠ 1/2 → m z = 1 → ∃ w ∈ Z, w ≠ z ∧ w.im = z.im ∧ 0 < m w

/-- Two-point energy upper bound on all ordinates in a dyadic window. The diagonal counts
multiplicity. Off the diagonal each ordered pair of distinct heights appears once. -/
def H2 : Prop := ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ Z : Finset ℂ,
  (Z : Set ℂ) = nontrivialZeros (DirichletCharacter.LFunction χ) T (2*T) →
  let U := Z.image fun z => z.im*(Real.log T/(2*Real.pi))
  let m := analyticOrderNatAt (DirichletCharacter.LFunction χ)
  let kernel := (fun x : ℝ => (Real.sinc (Real.pi*x-1/Real.sqrt 2)+Real.sinc (Real.pi*x+1/Real.sqrt 2))/(2*Real.sinc (1/Real.sqrt 2)))
  ((∑ z ∈ Z, m z * ∑ w ∈ Z with w.im = z.im, m w) : ℕ) +
    (∑ q ∈ ((U ×ˢ U).filter (fun q : ℝ × ℝ => q.1 ≠ q.2 ∧ |q.1-q.2| ≤ 100)), (kernel (q.1-q.2))^2)/8 ≤
    (montgomeryTaylorConst⁻¹+ε)*N (DirichletCharacter.LFunction χ) T (2*T)

theorem main : H1 → H2 → OMA.R_DirichletCharacter_simple_prop_lt_R1.H1 := by
  intro reflection budget M _ χ hp ε hε
  filter_upwards [budget M χ hp ε hε, eventually_gt_atTop (0 : ℝ)] with T hbudget hT
  intro Z hZ
  dsimp only
  intro n x mem inj diam
  let m := analyticOrderNatAt (DirichletCharacter.LFunction χ)
  let U := Z.image fun z => z.im*(Real.log T/(2*Real.pi))
  let kernel := (fun x : ℝ => (Real.sinc (Real.pi*x-1/Real.sqrt 2)+Real.sinc (Real.pi*x+1/Real.sqrt 2))/(2*Real.sinc (1/Real.sqrt 2)))
  have memU (i j) : x i j ∈ U := by
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp (mem i j)
    exact Finset.mem_image.mpr ⟨z,(Finset.mem_filter.mp hz).1,eq⟩
  have pairs := triple_bound kernel (fun u => kernel_even u (1/Real.sqrt 2)) U 100 x memU inj diam
  have count : N (DirichletCharacter.LFunction χ) T (2*T) = ∑ z ∈ Z, m z := by
    rw [N,Complex.zeroCountOn,← hZ]
    exact finsum_mem_finset_eq_sum m Z
  have hdiag := diagonal_bound Z m (reflection M χ hp T hT Z hZ)
  rw [← count] at hdiag
  have castdiag : 2*(N (DirichletCharacter.LFunction χ) T (2*T) : ℝ) ≤
      ((∑ z ∈ Z, m z * ∑ w ∈ Z with w.im = z.im, m w : ℕ) : ℝ) + ((Z.filter fun z => z.re = 1/2 ∧ m z = 1).card : ℝ) := by exact_mod_cast hdiag
  have b := hbudget Z hZ
  change ((∑ z ∈ Z, m z * ∑ w ∈ Z with w.im = z.im, m w : ℕ) : ℝ)+(∑ q ∈ ((U ×ˢ U).filter (fun q : ℝ × ℝ => q.1 ≠ q.2 ∧ |q.1-q.2| ≤ 100)), (kernel (q.1-q.2))^2)/8 ≤ _ at b
  change (2*(N (DirichletCharacter.LFunction χ) T (2*T) : ℝ) - ((Z.filter fun z => z.re=1/2 ∧ m z=1).card : ℝ))+
    (∑ i, ((kernel (x i 0-x i 1))^2+(kernel (x i 1-x i 2))^2+(kernel (x i 0-x i 2))^2))/4 ≤ _
  linarith only [pairs,castdiag,b]

end OMA.R_DirichletCharacter_simple_prop_lt_R1_H1_R1
