import OMAReductions.R_mse_2751881_R2

namespace OMA.R_mse_2751881_R2_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, 10000000 < n → n % 9 = 5 → n % 2 = 1 →
    (¬ ∃ a b k : ℕ, n = (3*a+2)^3 + (3*b+2)^3 + 27*k*(k+1) + 7) →
    (¬ ∃ center norm : ℕ, center % 3 = 1 ∧ center % 2 = 1 ∧
      4*n = 65*center^3 + 27*center*norm ∧ norm % 8 = 1 ∧
      ∀ prime ∈ norm.primeFactors, prime % 4 = 3 → Even (padicValNat prime norm)) →
    ∃ sum spread center : ℤ, sum % 3 = 1 ∧ sum % 2 = 1 ∧ spread % 2 = 1 ∧ center % 3 = 2 ∧
      let total := 4*(n : ℤ) - sum^3 - 27*sum*spread^2
      8*center ∣ total ∧ 27 ∣ total / (8*center) - center^2 ∧
        IsSquare ((total / (8*center) - center^2) / 27)

def H2 : Prop :=
  ∀ n : ℕ, 10000000 < n → n % 9 = 5 → n % 2 = 0 →
    (¬ ∃ a b k : ℕ, n = (3*a+2)^3 + (3*b+2)^3 + 27*k*(k+1) + 7) →
    (¬ ∃ center norm : ℕ, center % 3 = 1 ∧ center % 2 = 0 ∧
      4*n = 65*center^3 + 108*center*norm ∧ norm % 4 ≠ 2 ∧
      ∀ prime ∈ norm.primeFactors, prime % 4 = 3 → Even (padicValNat prime norm)) →
    ∃ first spread center : ℤ, first % 3 = 2 ∧ center % 3 = 2 ∧
      let total := (n : ℤ)/2 - first^3 - 27*first*spread^2
      center ∣ total ∧ 27 ∣ total / center - center^2 ∧ IsSquare ((total / center - center^2) / 27)

theorem oddCoordinates {norm : ℕ} (residue : norm % 8 = 1)
    (factors : ∀ prime ∈ norm.primeFactors, prime % 4 = 3 → Even (padicValNat prime norm)) :
    ∃ first second : ℕ, norm = first^2 + second^2 ∧ first % 2 = 1 ∧ second % 4 = 0 := by
  obtain ⟨first, second, equality⟩ := Nat.eq_sq_add_sq_iff.mpr factors
  have table : ∀ left right : Fin 8, (left.val^2 + right.val^2) % 8 = 1 →
      (left.val % 2 = 1 ∧ right.val % 4 = 0) ∨ (right.val % 2 = 1 ∧ left.val % 4 = 0) := by decide
  have congruent := ((Nat.mod_modEq first 8).pow 2).add ((Nat.mod_modEq second 8).pow 2)
  have reduced : ((first % 8)^2 + (second % 8)^2) % 8 = 1 := Eq.trans congruent (equality ▸ residue)
  have bits := table ⟨first % 8, by omega⟩ ⟨second % 8, by omega⟩ reduced
  change ((first%8)%2=1 ∧ (second%8)%4=0) ∨ ((second%8)%2=1 ∧ (first%8)%4=0) at bits
  simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8), Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)] at bits
  rcases bits with forward | backward
  · exact ⟨first, second, equality, forward⟩
  · exact ⟨second, first, equality.trans (Nat.add_comm ..), backward⟩

theorem evenCoordinates {norm : ℕ} (residue : norm % 4 ≠ 2)
    (factors : ∀ prime ∈ norm.primeFactors, prime % 4 = 3 → Even (padicValNat prime norm)) :
    ∃ first second : ℕ, norm = first^2 + second^2 ∧ second % 2 = 0 := by
  obtain ⟨first, second, equality⟩ := Nat.eq_sq_add_sq_iff.mpr factors
  have table : ∀ left right : Fin 4, (left.val^2 + right.val^2) % 4 ≠ 2 →
      right.val % 2 = 0 ∨ left.val % 2 = 0 := by decide
  have congruent := ((Nat.mod_modEq first 4).pow 2).add ((Nat.mod_modEq second 4).pow 2)
  have reduced : ((first % 4)^2 + (second % 4)^2) % 4 ≠ 2 := fun eq => residue (Eq.trans (congrArg (· % 4) equality) (Eq.trans (Eq.symm congruent) eq))
  have bits := table ⟨first % 4, by omega⟩ ⟨second % 4, by omega⟩ reduced
  change (second%4)%2=0 ∨ (first%4)%2=0 at bits
  simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] at bits
  rcases bits with forward | backward
  · exact ⟨first, second, equality, forward⟩
  · exact ⟨second, first, equality.trans (Nat.add_comm ..), backward⟩

theorem oddNorm {n center norm : ℕ} (third : center % 3 = 1) (parity : center % 2 = 1)
    (equation : 4*n = 65*center^3 + 27*center*norm) (residue : norm % 8 = 1)
    (factors : ∀ prime ∈ norm.primeFactors, prime % 4 = 3 → Even (padicValNat prime norm)) :
    ∃ s t u v : ℤ, s % 3 = 2 ∧ t % 3 = 2 ∧ 2 ∣ s-3*u ∧ 2 ∣ t-3*v ∧
      4*(-(n:ℤ)) = s^3+t^3+27*(s*u^2+t*v^2) := by
  obtain ⟨first, second, sum, odd, multiple⟩ := oddCoordinates residue factors
  rw [sum] at equation
  have full : 4*(n:ℤ) = 65*(center:ℤ)^3 + 27*(center:ℤ)*((first:ℤ)^2+(second:ℤ)^2) := by exact_mod_cast equation
  let half : ℤ := (second:ℤ)/2
  have twice : (second:ℤ) = 2*half := by dsimp [half]; omega
  rw [twice] at full
  refine ⟨-(center:ℤ), -4*(center:ℤ), first, half, by omega, by omega, by omega, ?_, ?_⟩
  · dsimp [half]; omega
  · linear_combination -full

theorem evenNorm {n center norm : ℕ} (third : center % 3 = 1) (parity : center % 2 = 0)
    (equation : 4*n = 65*center^3 + 108*center*norm) (residue : norm % 4 ≠ 2)
    (factors : ∀ prime ∈ norm.primeFactors, prime % 4 = 3 → Even (padicValNat prime norm)) :
    ∃ s t u v : ℤ, s % 3 = 2 ∧ t % 3 = 2 ∧ 2 ∣ s-3*u ∧ 2 ∣ t-3*v ∧
      4*(-(n:ℤ)) = s^3+t^3+27*(s*u^2+t*v^2) := by
  obtain ⟨first, second, sum, even⟩ := evenCoordinates residue factors
  rw [sum] at equation
  have full : 4*(n:ℤ) = 65*(center:ℤ)^3 + 108*(center:ℤ)*((first:ℤ)^2+(second:ℤ)^2) := by exact_mod_cast equation
  refine ⟨-(center:ℤ), -4*(center:ℤ), 2*(first:ℤ), second, by omega, by omega, by omega, by omega, ?_⟩
  linear_combination -full

theorem oddParam (index shift : ℤ) :
    ∃ s t u v : ℤ, s % 3 = 2 ∧ t % 3 = 2 ∧ 2 ∣ s-3*u ∧ 2 ∣ t-3*v ∧
      4*(-(23+27*index*(index+1)+108*shift^2)) = s^3+t^3+27*(s*u^2+t*v^2) :=
  ⟨-1, -4, 2*index+1, 2*shift, by decide, by decide, by omega, by omega, by ring⟩

theorem evenParam (index shift : ℤ) :
    ∃ s t u v : ℤ, s % 3 = 2 ∧ t % 3 = 2 ∧ 2 ∣ s-3*u ∧ 2 ∣ t-3*v ∧
      4*(-(1040+108*(index^2+4*shift^2))) = s^3+t^3+27*(s*u^2+t*v^2) :=
  ⟨-4, -16, 2*index, 2*shift, by decide, by decide, by omega, by omega, by ring⟩

theorem divisorSquare {total divisor center : ℤ} (divides : divisor ∣ total)
    (integral : 27 ∣ total / divisor - center^2) (square : IsSquare ((total / divisor - center^2) / 27)) :
    ∃ spread : ℤ, total = divisor*(center^2 + 27*spread^2) := by
  obtain ⟨spread, value⟩ := square
  have exactQuotient := Int.mul_ediv_cancel' integral
  rw [value] at exactQuotient
  have expression : total/divisor = center^2+27*spread^2 := by linear_combination -exactQuotient
  exact ⟨spread, (Int.mul_ediv_cancel' divides).symm.trans (by rw [expression])⟩

theorem quotientCriterion {total divisor center : ℤ} (nonzero : divisor ≠ 0) :
    (divisor ∣ total ∧ 27 ∣ total/divisor-center^2 ∧ IsSquare ((total/divisor-center^2)/27)) ↔
      ∃ spread : ℤ, total = divisor*(center^2+27*spread^2) := by
  constructor
  · rintro ⟨divides, integral, square⟩; exact divisorSquare divides integral square
  · rintro ⟨spread, rfl⟩
    have quotient : divisor*(center^2+27*spread^2)/divisor-center^2 = 27*spread^2 := by
      rw [Int.mul_ediv_cancel_left _ nonzero]; ring
    rw [quotient, Int.mul_ediv_cancel_left _ (by decide : (27:ℤ) ≠ 0)]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨spread, pow_two _⟩⟩

theorem searchBound {total divisor first spread : ℤ} (different : total % 3 ≠ first % 3)
    (divides : divisor ∣ total-first^3-27*first*spread^2) :
    divisor.natAbs ≤ (total-first^3-27*first*spread^2).natAbs := by
  apply Nat.le_of_dvd _ (Int.natAbs_dvd_natAbs.mpr divides)
  apply Int.natAbs_pos.mpr
  intro zero
  have modCube : first^3 % 3 = first % 3 := by
    have congruent : first ≡ first % 3 [ZMOD 3] := by simp [Int.ModEq]
    have digits : first%3=0 ∨ first%3=1 ∨ first%3=2 := by omega
    refine Eq.trans (congruent.pow 3) ?_
    rcases digits with digit | digit | digit <;> rw [digit] <;> decide
  have product : 27*first*spread^2 = 3*(9*first*spread^2) := by ring
  rw [product] at zero
  omega

theorem beyondGap {n : ℕ} (cap : n ≤ 10006268)
    (screen : ∀ first second : Fin 72, let base := (3*first.val+2)^3 + (3*second.val+2)^3 + 7
      base ≤ n → (n-base) % 27 = 0 → (Nat.sqrt (4*((n-base)/27)+1))^2 ≠ 4*((n-base)/27)+1) :
    ¬ ∃ a b k : ℕ, n = (3*a+2)^3 + (3*b+2)^3 + 27*k*(k+1) + 7 := by
  rintro ⟨first, second, step, representation⟩
  let base := (3*first+2)^3 + (3*second+2)^3 + 7
  have equation : n = base + 27*(step*(step+1)) := by rw [representation]; dsimp [base]; ring
  have bounded (index : ℕ) (size : (3*index+2)^3 ≤ n) : index < 72 := by
    by_contra! large
    have lower : (218:ℕ)^3 ≤ (3*index+2)^3 := Nat.pow_le_pow_left (by omega) 3
    norm_num1 at lower
    omega
  have firstBound := bounded first (by dsimp [base] at equation; omega)
  have secondBound := bounded second (by dsimp [base] at equation; omega)
  have delta : n-base = 27*(step*(step+1)) := by omega
  have multiple : (n-base) % 27 = 0 := by rw [delta]; simp
  have quotient : (n-base)/27 = step*(step+1) := by rw [delta]; simp
  have square : 4*((n-base)/27)+1 = (2*step+1)^2 := by rw [quotient]; ring
  have denied := screen ⟨first, firstBound⟩ ⟨second, secondBound⟩ (show base ≤ n by omega) multiple
  change (Nat.sqrt (4*((n-base)/27)+1))^2 ≠ 4*((n-base)/27)+1 at denied
  exact denied (by rw [square, Nat.sqrt_eq'])

set_option maxRecDepth 12000 in
theorem oddExample : (¬ ∃ a b k : ℕ, 10003955 = (3*a+2)^3 + (3*b+2)^3 + 27*k*(k+1) + 7) ∧
    ∃ s t u v : ℤ, s % 3 = 2 ∧ t % 3 = 2 ∧ 2 ∣ s-3*u ∧ 2 ∣ t-3*v ∧
      4*(-10003955) = s^3+t^3+27*(s*u^2+t*v^2) := by
  refine ⟨beyondGap (by decide) (by decide +kernel), ?_⟩
  exact oddNorm (n := 10003955) (center := 1) (norm := 1482065) (by decide) (by decide) (by decide) (by decide)
    (Nat.eq_sq_add_sq_iff.mp ⟨151, 1208, by decide⟩)

set_option maxRecDepth 12000 in
theorem evenExample : (¬ ∃ a b k : ℕ, 10006268 = (3*a+2)^3 + (3*b+2)^3 + 27*k*(k+1) + 7) ∧
    ∃ s t u v : ℤ, s % 3 = 2 ∧ t % 3 = 2 ∧ 2 ∣ s-3*u ∧ 2 ∣ t-3*v ∧
      4*(-10006268) = s^3+t^3+27*(s*u^2+t*v^2) := by
  refine ⟨beyondGap (by decide) (by decide +kernel), ?_⟩
  exact evenNorm (n := 10006268) (center := 4) (norm := 92641) (by decide) (by decide) (by decide) (by decide)
    (Nat.eq_sq_add_sq_iff.mp ⟨15, 304, by decide⟩)

theorem main : H1 → H2 → OMA.R_mse_2751881_R2.H2 := by
  intro odd even n large residue gap
  by_cases parity : n % 2 = 1
  · by_cases norm : ∃ center norm : ℕ, center % 3 = 1 ∧ center % 2 = 1 ∧
        4*n = 65*center^3 + 27*center*norm ∧ norm % 8 = 1 ∧
        ∀ prime ∈ norm.primeFactors, prime % 4 = 3 → Even (padicValNat prime norm)
    · obtain ⟨_, _, third, parity, equation, residue, factors⟩ := norm
      exact oddNorm third parity equation residue factors
    · obtain ⟨sum, spread, center, third, oddSum, oddSpread, centerThird, divides, integral, square⟩ :=
        odd n large residue parity gap norm
      obtain ⟨other, equation⟩ := divisorSquare divides integral square
      refine ⟨-sum, -2*center, spread, 2*other, by omega, by omega, by omega, by omega, ?_⟩
      linear_combination -equation
  · have parity' : n % 2 = 0 := by omega
    by_cases norm : ∃ center norm : ℕ, center % 3 = 1 ∧ center % 2 = 0 ∧
        4*n = 65*center^3 + 108*center*norm ∧ norm % 4 ≠ 2 ∧
        ∀ prime ∈ norm.primeFactors, prime % 4 = 3 → Even (padicValNat prime norm)
    · obtain ⟨_, _, third, parity, equation, residue, factors⟩ := norm
      exact evenNorm third parity equation residue factors
    · obtain ⟨first, spread, center, third, centerThird, divides, integral, square⟩ :=
        even n large residue parity' gap norm
      obtain ⟨other, equation⟩ := divisorSquare divides integral square
      have twice : (n:ℤ) = 2*((n:ℤ)/2) := by omega
      refine ⟨-2*first, -2*center, 2*spread, 2*other, by omega, by omega, by omega, by omega, ?_⟩
      linear_combination -8*equation - 4*twice

end OMA.R_mse_2751881_R2_H2_R2
