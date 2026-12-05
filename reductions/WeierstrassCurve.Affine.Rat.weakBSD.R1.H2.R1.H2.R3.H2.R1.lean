import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2
-- Credit: @perturbedmuffin

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1

-- A finite descent level leaves at most one nonzero order-two class that still lifts.
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∀ p : ℕ, p.Prime → p % 8 = 3 → ∀ v : WeierstrassCurve.VariableChange ℚ,
      E ≠ v • (⟨0, 0, 0, -(p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) ∧
      E ≠ v • (⟨0, 0, 0, 4 * (p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ)) →
    ∃ n : ℕ,
      let S := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∃ y : E.tateShafarevich, (2 ^ n : ℕ) • y = x}
      0 < Nat.card S ∧ Nat.card S ≤ 2

-- Parity of the dimension of the first Sha layer, the Sha parity conjecture at 2.
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∀ p : ℕ, p.Prime → p % 8 = 3 → ∀ v : WeierstrassCurve.VariableChange ℚ,
      E ≠ v • (⟨0, 0, 0, -(p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) ∧
      E ≠ v • (⟨0, 0, 0, 4 * (p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ)) →
    ∃ r : ℕ, 0 < r ∧ Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0} = r ^ 2

-- The finite quotient by the divisible subgroup has paired elementary divisors
-- under the alternating Cassels–Tate pairing. The index of each liftable subgroup is a square.
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ), ∃ t : ℕ,
    Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0} = t ^ 2 *
      Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∃ y : E.tateShafarevich, (2 ^ n : ℕ) • y = x}

lemma square_ne_twice_square {r t : ℕ} (hr : 0 < r) : r^2 ≠ t^2 * 2 := by
  intro he
  have ht : t ≠ 0 := by rintro rfl; simp at he; omega
  have hv := congrArg (fun k : ℕ => k.factorization 2) he
  simp only [Nat.factorization_mul (pow_ne_zero 2 ht) (by decide : (2 : ℕ) ≠ 0),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul,
    Nat.Prime.factorization_self Nat.prime_two] at hv
  omega

theorem square_descent_no_tower {A : Type*} [AddCommGroup A]
    (hs : ∃ n : ℕ, Nat.card {x : A // (2:ℕ) • x = 0 ∧ ∃ y : A, (2^n:ℕ) • y = x} ≤ 2)
    (hr : ∃ r : ℕ, 0 < r ∧ Nat.card {x : A // (2:ℕ) • x = 0} = r^2)
    (hi : ∀ n : ℕ, ∃ t : ℕ, Nat.card {x : A // (2:ℕ) • x = 0} =
      t^2 * Nat.card {x : A // (2:ℕ) • x = 0 ∧ ∃ y : A, (2^n:ℕ) • y = x}) :
    ¬ ∃ x : ℕ → A, x 0 ≠ 0 ∧ (2:ℕ) • x 0 = 0 ∧ ∀ n, (2:ℕ) • x (n+1) = x n := by
  rintro ⟨x, hx, h2, hstep⟩
  obtain ⟨n, hn⟩ := hs
  obtain ⟨r, hpos, hcard⟩ := hr
  obtain ⟨t, hindex⟩ := hi n
  let D := {a : A // (2:ℕ) • a = 0}
  let S := {a : A // (2:ℕ) • a = 0 ∧ ∃ y : A, (2^n:ℕ) • y = a}
  have hD : 0 < Nat.card D := hcard.symm ▸ pow_pos hpos 2
  let _ : Finite D := (Nat.card_pos_iff.mp hD).2
  let emb : S → D := fun a => ⟨a.val, a.property.1⟩
  let _ : Finite S := Finite.of_injective emb (fun _ _ h => Subtype.ext (congrArg (fun d : D => d.val) h))
  have down (k : ℕ) : (2^k:ℕ) • x k = x 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, hstep, ih]
  let z : S := ⟨0, nsmul_zero _, 0, nsmul_zero _⟩
  let u : S := ⟨x 0, h2, x n, down n⟩
  have hzu : z ≠ u := fun h => hx (congrArg Subtype.val h).symm
  let f : Bool → S := fun b => if b then u else z
  have hinj : Function.Injective f := by
    intro b c h
    cases b <;> cases c
    · rfl
    · exact (hzu h).elim
    · exact (hzu h.symm).elim
    · rfl
  have hlo : 2 ≤ Nat.card S := by simpa using Nat.card_le_card_of_injective f hinj
  change Nat.card S ≤ 2 at hn
  change Nat.card D = t^2 * Nat.card S at hindex
  rw [le_antisymm hn hlo] at hindex
  exact square_ne_twice_square hpos (hcard.symm.trans hindex)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3.H2 := by
  intro hsmall hparity hindex E _ hcurve
  obtain ⟨n, hn⟩ := hsmall E hcurve
  exact square_descent_no_tower ⟨n, hn.2⟩ (hparity E hcurve) (hindex E)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1
