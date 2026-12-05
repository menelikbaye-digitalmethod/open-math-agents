import OMAStatements.S_mo_253899

/-!
A conductor reduction for the multiplicative independence of the positive numbers
`2 cos(π/n)`. Jeremy Rouse's comment at https://mathoverflow.net/questions/253899
suggests cyclotomic units (Bass, *Generators and relations for cyclotomic units*).
We use the Fourier coefficients of `log |1 - ζᵃ|` at primitive even characters.
At an odd conductor m the two generators m,2m have multipliers χ(2)−1,χ(2)⁻¹.
The Möbius sums below are twice the primitive-even character sums by orthogonality.
The proposed proof of H1 uses the primitive Gauss sum and nonvanishing of L(1,χ).
H2 is separate integer arithmetic: for odd m, S₁=P(m)+μ(m), |S₂|≤4,
|S₄−S₂|≤4, where P is the number of primitive characters. The small cases
m=7,9,15 have determinants 48,48,16. At 4|m merely one primitive even
character is needed. For H3, squaring and taking the absolute quadratic norm
in ℚ(√5) distinguishes the primes 2,3,5; the remaining generator is the golden ratio.
-/
namespace OMA.R_mo_253899_R1
open OMA.S_mo_253899 hiding main

/-- Top-conductor Fourier projections, pairing against the two conjugate column vectors.
Contributions at strictly higher conductors have already canceled. -/
def H1 : Prop :=
  let level := fun n : ℕ => if n % 4 = 2 then n / 2 else n
  let S := fun (m j : ℕ) => ∑ d ∈ m.divisors, ArithmeticFunction.moebius (m/d) * (d.totient : ℤ) *
    ((if j % d = 1 % d then 1 else 0) + (if (j+1) % d = 0 then 1 else 0))
  let delta := fun (M N : Multiset ℕ) (j : ℕ) => (M.count j : ℤ) - N.count j
  ∀ M N : Multiset ℕ, (∀ n ∈ M, 4 ≤ n) → (∀ n ∈ N, 4 ≤ n) →
    prod M = prod N → ∀ m ≥ 7, (∀ j, m < level j → M.count j = N.count j) →
    (4 ∣ m → S m 1 * delta M N m = 0) ∧
    (Odd m → 2*(S m 1-S m 2)*delta M N m + (S m 4-S m 2)*delta M N (2*m) = 0 ∧
      (S m 4-S m 2)*delta M N m + S m 1*delta M N (2*m) = 0)

/-- Arithmetic nonsingularity, entirely independent of cosines and product relations. -/
def H2 : Prop :=
  let S := fun (m j : ℕ) => ∑ d ∈ m.divisors, ArithmeticFunction.moebius (m/d) * (d.totient : ℤ) *
    ((if j % d = 1 % d then 1 else 0) + (if (j+1) % d = 0 then 1 else 0))
  ∀ m ≥ 7, (4 ∣ m → S m 1 ≠ 0) ∧
    (Odd m → 2*(S m 1-S m 2)*S m 1-(S m 4-S m 2)^2 ≠ 0)

/-- The four exceptional generators, in the compositum of quadratic fields. -/
def H3 : Prop := ∀ M N : Multiset ℕ, (∀ n ∈ M, n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 10) →
    (∀ n ∈ N, n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 10) → prod M = prod N → M = N

private lemma prod_add' (M N : Multiset ℕ) : prod (M+N) = prod M * prod N := by
  simp [prod]

private lemma prod_pos' (M : Multiset ℕ) (h : ∀ n ∈ M, 4 ≤ n) : 0 < prod M := by
  induction M using Multiset.induction_on with
  | empty => simp [prod]
  | cons n T ih =>
    have hn : 4 ≤ n := h _ (by simp)
    have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
    have hc : 0 < Real.cos (Real.pi / n) := Real.cos_pos_of_mem_Ioo ⟨by
      linarith [div_pos Real.pi_pos (by linarith : (0 : ℝ) < n), Real.pi_pos], by
      apply (div_lt_iff₀ (by linarith : (0 : ℝ) < n)).mpr
      nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hn')]⟩
    simpa [prod] using mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hc)
      (ih (fun i hi => h i (by simp [hi])))

private lemma invert {a b c x y : ℤ} (hd : a*c-b^2 ≠ 0)
    (hx : a*x+b*y=0) (hy : b*x+c*y=0) : x=0 ∧ y=0 := by
  constructor
  · apply (mul_eq_zero.mp (show (a*c-b^2)*x=0 by linear_combination c*hx-b*hy)).resolve_left hd
  · apply (mul_eq_zero.mp (show (a*c-b^2)*y=0 by linear_combination a*hy-b*hx)).resolve_left hd

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_253899.main := by
  classical
  intro proj nonsing small M N hm hn hprod
  let level := fun n : ℕ => if n % 4 = 2 then n / 2 else n
  let bad := ((M+N).toFinset.filter (fun j => M.count j ≠ N.count j)).image level
  have memBad (j : ℕ) (hd : M.count j ≠ N.count j) : level j ∈ bad := by
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_filter.mpr ⟨?_, hd⟩, rfl⟩
    by_contra habs
    have hno : j ∉ M ∧ j ∉ N := by simpa using habs
    exact hd (by simp [Multiset.count_eq_zero.mpr hno.1, Multiset.count_eq_zero.mpr hno.2])
  have agree (j : ℕ) (hj : 7 ≤ level j) : M.count j = N.count j := by
    by_contra hj'
    have hne : bad.Nonempty := ⟨_, memBad j hj'⟩
    let m := bad.max' hne
    have hm7 : 7 ≤ m := hj.trans (Finset.le_max' _ _ (memBad j hj'))
    have higher (i : ℕ) (hi : m < level i) : M.count i = N.count i := by
      by_contra hd
      exact (not_le.mpr hi) (Finset.le_max' _ _ (memBad i hd))
    obtain ⟨i, hi, hil⟩ := Finset.mem_image.mp (Finset.max'_mem bad hne : m ∈ bad)
    have hdi := (Finset.mem_filter.mp hi).2
    have hp := proj M N hm hn hprod m hm7 higher
    have hs := nonsing m hm7
    have hiCases : (4 ∣ m ∧ i=m) ∨ (Odd m ∧ (i=m ∨ i=2*m)) := by
      unfold level at hil
      rw [Nat.odd_iff]
      split at hil <;> omega
    rcases hiCases with ⟨h4, rfl⟩ | ⟨ho, he⟩
    · have hz := (mul_eq_zero.mp (hp.1 h4)).resolve_left (hs.1 h4)
      change (M.count _ : ℤ) - N.count _ = 0 at hz
      omega
    · obtain ⟨hx,hy⟩ := invert (hs.2 ho) (hp.2 ho).1 (hp.2 ho).2
      change (M.count m : ℤ) - N.count m = 0 at hx
      change (M.count (2*m) : ℤ) - N.count (2*m) = 0 at hy
      rcases he with he | he <;> rw [he] at hdi <;> omega
  let P := fun j => 7 ≤ level j
  have eqHigh : M.filter P = N.filter P := by
    apply Multiset.ext.mpr
    intro j
    by_cases hj : P j
    · simpa [Multiset.count_filter, hj] using agree j hj
    · simp [Multiset.count_filter, hj]
  have splitM := Multiset.filter_add_not P M
  have splitN := Multiset.filter_add_not P N
  have lowProd : prod (M.filter (fun j => ¬ P j)) = prod (N.filter (fun j => ¬ P j)) := by
    rw [← splitM, ← splitN, prod_add', prod_add', eqHigh] at hprod
    exact mul_left_cancel₀ (prod_pos' _ (fun j hj => hn j (Multiset.mem_filter.mp hj).1)).ne' hprod
  have exc (j : ℕ) (hj : 4 ≤ j) (hl : ¬ P j) : j=4 ∨ j=5 ∨ j=6 ∨ j=10 := by
    dsimp [P,level] at hl
    split at hl <;> omega
  have eqLow := small _ _ (fun j hj => exc j (hm j (Multiset.mem_filter.mp hj).1) (Multiset.mem_filter.mp hj).2)
    (fun j hj => exc j (hn j (Multiset.mem_filter.mp hj).1) (Multiset.mem_filter.mp hj).2) lowProd
  exact splitM.symm.trans ((congrArg₂ (·+·) eqHigh eqLow).trans splitN)

end OMA.R_mo_253899_R1
