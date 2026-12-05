import FormalConjectures.Wikipedia.ABC

/-!
# The constant form of abc from fixed prime support and the split-cubic height estimate
Credit: @tox5tox5

This reduces `ABC.abc.variants.lt_constant_mul` to the SAME two hypotheses as `ABC.abc.R1`:
H1 is fixed-support S-unit finiteness (proved for `ABC.abc.R1.H1`), and H2 is the uniform height
estimate for the split cubic `T³ - 3XT - Y` with discriminant equation `Y² + 27z² = 4X³`
(`z = ab(a+b)`, `X = a² + ab + b²`, roots `a-b, a+2b, -2a-b`). A proof of `ABC.abc.R1.H2`
therefore also settles the constant form. Triples with radical `> B` satisfy `c ≤ rad^{1+ε}` by H2;
those with radical `≤ B` have prime support in `[0, B]`, so they are finitely many by H1, and their
largest `c` gives the constant `K`.
-/
namespace OMA.R_ABC_abc_variants_lt_constant_mul_R1

def H1 : Prop :=
  ∀ S : Finset ℕ, {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧
    (p.1 * p.2 * (p.1 + p.2)).primeFactors ⊆ S}.Finite

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ (X z : ℕ) (Y : ℤ),
    0 < z → X.Coprime z → B < ABC.radical z →
    Y^2 + 27 * (z : ℤ)^2 = 4 * (X : ℤ)^3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r*s + s*t + t*r = -3*(X : ℤ) ∧ r*s*t = Y) →
    2 * (X : ℝ) ≤ ((ABC.radical z : ℝ)^(1 + ε))^2

theorem main : H1 → H2 → type_of% @ABC.abc.variants.lt_constant_mul := by
  intro fixed height ε he
  obtain ⟨B, bound⟩ := height ε he
  obtain ⟨M, hM⟩ := ((fixed (Finset.range (B + 1))).image (fun p : ℕ × ℕ => p.1 + p.2)).bddAbove
  refine ⟨(M : ℝ) + 2, ?_⟩
  intro a b c ha hb hc hpair hadd
  subst c
  have hac : a.Coprime (a + b) :=
    hpair (by simp : a ∈ ({a, b, a + b} : Set ℕ)) (by simp) (by omega)
  have hab : a.Coprime b := by
    rwa [add_comm, Nat.coprime_add_self_right] at hac
  set z := a * b * (a + b) with hz
  have hzpos : 0 < z := by positivity
  have hradpos : 0 < ABC.radical z :=
    Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  have hrad1 : (1 : ℝ) ≤ (ABC.radical z : ℝ) := by exact_mod_cast hradpos
  have hpow1 : (1 : ℝ) ≤ (ABC.radical z : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow hrad1 (by linarith)
  by_cases hsmall : ABC.radical z ≤ B
  · -- finitely many: the sum is at most `M`
    have hmem : (a, b) ∈ {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧
        (p.1 * p.2 * (p.1 + p.2)).primeFactors ⊆ Finset.range (B + 1)} := by
      refine ⟨ha, hb, hab, ?_⟩
      intro p hp
      have hd : p ∣ ABC.radical z := Finset.dvd_prod_of_mem id hp
      exact Finset.mem_range.mpr (by have := Nat.le_of_dvd hradpos hd; omega)
    have hle : a + b ≤ M := hM ⟨(a, b), hmem, rfl⟩
    have hle' : ((a + b : ℕ) : ℝ) ≤ M := by exact_mod_cast hle
    have hM0 : (0 : ℝ) ≤ M := le_trans (by positivity) hle'
    calc ((a + b : ℕ) : ℝ) ≤ M := hle'
      _ < ((M : ℝ) + 2) * 1 := by linarith
      _ ≤ ((M : ℝ) + 2) * (ABC.radical z : ℝ) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left hpow1 (by linarith)
  · -- large radical: the height estimate gives `a + b ≤ rad^{1+ε}`
    replace hsmall : B < ABC.radical z := not_le.mp hsmall
    let X := a ^ 2 + a * b + b ^ 2
    have hx : X.Coprime z := by
      have hxa : X.Coprime a := by
        rw [show X = (a + b) * a + b ^ 2 by dsimp [X]; ring, Nat.coprime_mul_right_add_left]
        exact hab.symm.pow_left _
      have hxb : X.Coprime b := by
        rw [show X = (a + b) * b + a ^ 2 by dsimp [X]; ring, Nat.coprime_mul_right_add_left]
        exact hab.pow_left _
      have hxc : X.Coprime (a + b) := by
        rw [show X = b * (a + b) + a ^ 2 by dsimp [X]; ring, Nat.coprime_mul_right_add_left]
        exact hac.pow_left _
      exact (hxa.mul_right hxb).mul_right hxc
    let r : ℤ := (a : ℤ) - b
    let s : ℤ := a + 2 * (b : ℤ)
    let t : ℤ := -2 * (a : ℤ) - b
    have hbound := bound X z (r * s * t) hzpos hx hsmall
      (by dsimp [X, z, r, s, t]; ring)
      ⟨r, s, t, by dsimp [r, s, t]; ring, by dsimp [r, s, t, X]; ring, rfl⟩
    have hc2 : ((a + b : ℕ) : ℝ) ^ 2 ≤ 2 * (X : ℝ) := by
      dsimp [X]; push_cast; nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
    have hr : 0 ≤ (ABC.radical z : ℝ) ^ (1 + ε) := by positivity
    have hsq : ((a + b : ℕ) : ℝ) ^ 2 ≤ ((ABC.radical z : ℝ) ^ (1 + ε)) ^ 2 := le_trans hc2 hbound
    have hle : ((a + b : ℕ) : ℝ) ≤ (ABC.radical z : ℝ) ^ (1 + ε) :=
      (sq_le_sq₀ (by positivity) hr).mp hsq
    have hM0 : (0 : ℝ) ≤ M := by positivity
    calc ((a + b : ℕ) : ℝ) ≤ (ABC.radical z : ℝ) ^ (1 + ε) := hle
      _ < ((M : ℝ) + 2) * (ABC.radical z : ℝ) ^ (1 + ε) := by nlinarith

end OMA.R_ABC_abc_variants_lt_constant_mul_R1
