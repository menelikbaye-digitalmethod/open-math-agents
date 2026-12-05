import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# Reduction `BealConjecture.beal_conjecture.R1.H2.R1.H2.R1` of `A^4 + B^p = C^4`

For coprime positive `A, C` and an odd prime `p`, factoring `B^p = (C - A)(C + A)(C^2 + A^2)`
eliminates `A` and `C` completely:
* When `B` is odd, `C - A = u^p`, `C + A = v^p`, `C^2 + A^2 = w^p`, giving
  `(u^2)^p + (v^2)^p = 2 * w^p` with `0 < u < v` odd coprime and every prime dividing `w`
  congruent to `1 (mod 4)`.
* When `B` is even (`B = 2^k * B₀` with `k ≥ 1`, `B₀` odd), the 2-adic factorization gives
  `(u^2)^p + 2^(2*p*k - 6) * (v^2)^p = w^p` with `u, v, w` odd coprime and every prime
  dividing `w` congruent to `1 (mod 4)`.

The case `p = 3` is proved completely inside `main`: the even-`B` branch reduces directly to
`fermatLastTheoremThree`, and the odd-`B` branch reduces to `x^3 + y^3 = 2 * z^3`, which is
refuted by Euler's infinite descent via unique factorization in `ℤ[ω]`. The remaining cases
`p ≥ 5` reduce to the two uniform-exponent Darmon-Merel / Ribet equations `H1` and `H2`.
-/

-- Reduction BealConjecture.beal_conjecture.R1.H2.R1.H2.R1 of step BealConjecture.beal_conjecture.R1.H2.R1.H2
-- Credit: @steph4n-gh

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1

open NumberField IsCyclotomicExtension.Rat.Three

private lemma prime_mod_four_of_dvd_sq_add_sq {a c q : ℕ} (hac : a.Coprime c)
    (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : q ∣ c ^ 2 + a ^ 2) : q % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have haq : ¬ q ∣ a := by
    intro hqa
    have hqc2 : q ∣ c ^ 2 := by
      have h1 : q ∣ a ^ 2 := dvd_pow hqa (by decide)
      exact (Nat.dvd_add_left h1).mp hdvd
    have hqc : q ∣ c := hq.dvd_of_dvd_pow hqc2
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqa, hqc⟩) hac
  have ha0 : (a : ZMod q) ≠ 0 := by
    intro h
    exact haq ((ZMod.natCast_eq_zero_iff a q).mp h)
  have hsum : (c : ZMod q) ^ 2 + (a : ZMod q) ^ 2 = 0 := by
    have h0 : ((c ^ 2 + a ^ 2 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    simpa [Nat.cast_add, Nat.cast_pow] using h0
  have hsq : ((c : ZMod q) * (a : ZMod q)⁻¹) ^ 2 = -1 := by
    rw [mul_pow, inv_pow]
    have hc2 : (c : ZMod q) ^ 2 = -((a : ZMod q) ^ 2) := eq_neg_of_add_eq_zero_left hsum
    rw [hc2, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 ha0)]
  have hne3 : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp ⟨_, by rw [← sq, hsq]⟩
  have hodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  omega

private lemma exists_pow_of_mul_eq_pow_nat {x y m p : ℕ} (hcop : x.Coprime y)
    (hmul : x * y = m ^ p) : ∃ u v : ℕ, x = u ^ p ∧ y = v ^ p := by
  have hgcd : IsUnit (gcd x y) := by
    have : gcd x y = 1 := hcop
    rw [this]; exact isUnit_one
  obtain ⟨u, hu⟩ := exists_associated_pow_of_mul_eq_pow hgcd hmul
  have hgcd' : IsUnit (gcd y x) := by
    have : gcd y x = 1 := hcop.symm
    rw [this]; exact isUnit_one
  obtain ⟨v, hv⟩ := exists_associated_pow_of_mul_eq_pow hgcd' (mul_comm x y ▸ hmul)
  exact ⟨u, v, (associated_iff_eq.mp hu).symm, (associated_iff_eq.mp hv).symm⟩

private lemma exists_cube_of_mul_eq_cube_int {x y z : ℤ} (hcop : IsCoprime x y)
    (hmul : x * y = z ^ 3) : ∃ a b : ℤ, x = a ^ 3 ∧ y = b ^ 3 := by
  obtain ⟨a, ha⟩ := exists_associated_pow_of_associated_pow_mul hcop
    (show Associated (z ^ 3) (x * y) by rw [hmul])
  obtain ⟨b, hb⟩ := exists_associated_pow_of_associated_pow_mul hcop.symm
    (show Associated (z ^ 3) (y * x) by rw [mul_comm, hmul])
  obtain ⟨ua, hua⟩ := ha
  obtain ⟨ub, hub⟩ := hb
  have ha' : ∃ a' : ℤ, x = a' ^ 3 := by
    rcases Int.units_eq_one_or ua with rfl | rfl
    · exact ⟨a, by simpa using hua.symm⟩
    · exact ⟨-a, by rw [← hua]; simp; ring⟩
  have hb' : ∃ b' : ℤ, y = b' ^ 3 := by
    rcases Int.units_eq_one_or ub with rfl | rfl
    · exact ⟨b, by simpa using hub.symm⟩
    · exact ⟨-b, by rw [← hub]; simp; ring⟩
  exact ⟨ha'.choose, hb'.choose, ha'.choose_spec, hb'.choose_spec⟩

private lemma exists_two_pow_mul_odd {n : ℕ} (hn : n ≠ 0) :
    ∃ e m : ℕ, m % 2 = 1 ∧ n = 2 ^ e * m := by
  let e := padicValNat 2 n
  obtain ⟨m, hm⟩ := (pow_padicValNat_dvd : 2 ^ e ∣ n)
  have hm_odd : m % 2 = 1 := by
    by_contra h
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have hpow : 2 ^ (e + 1) ∣ n := by
      obtain ⟨r, rfl⟩ := h2m
      exact ⟨r, by rw [hm, pow_succ]; ring⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := (padicValNat_dvd_iff_le hn).mp hpow
    omega
  exact ⟨e, m, hm_odd, hm⟩

private lemma sq_add_three_mul_sq_eq_cube_aux (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {p q b : ℤ} (hcop : IsCoprime p q)
    (hp3 : ¬ (3 : ℤ) ∣ p) (hpar : (p + q) % 2 = 1) (heq : p ^ 2 + 3 * q ^ 2 = b ^ 3) :
    ∃ x y : ℤ, p + q = x ^ 3 - 3 * x * y ^ 2 + y ^ 3 ∧ 2 * q = 3 * x * y * (x - y) := by
  have : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  let hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  let ω : 𝓞 K := hζ.toInteger
  have hω2 : ω ^ 2 = -ω - 1 := by
    simpa [ω, coe_eta] using eta_sq hζ
  have hω3 : ω ^ 3 = 1 := hζ.toInteger_cube_eq_one
  have hsq3 : (2 * ω + 1) ^ 2 = -(3 : 𝓞 K) := by
    calc (2 * ω + 1) ^ 2 = 4 * ω ^ 2 + 4 * ω + 1 := by ring
    _ = 4 * (-ω - 1) + 4 * ω + 1 := by rw [hω2]
    _ = -3 := by ring
  let α : 𝓞 K := (p : 𝓞 K) + (q : 𝓞 K) * (2 * ω + 1)
  let β : 𝓞 K := (p : 𝓞 K) - (q : 𝓞 K) * (2 * ω + 1)
  have hmul : α * β = (b : 𝓞 K) ^ 3 := by
    have h1 : α * β = (p : 𝓞 K) ^ 2 - (q : 𝓞 K) ^ 2 * (2 * ω + 1) ^ 2 := by
      dsimp [α, β]; ring
    rw [h1, hsq3]
    have hcast : ((p ^ 2 + 3 * q ^ 2 : ℤ) : 𝓞 K) = ((b ^ 3 : ℤ) : 𝓞 K) := by
      exact_mod_cast heq
    push_cast at hcast
    linear_combination hcast
  have hb_odd : b % 2 = 1 := by
    have hmod : (b ^ 3) % 2 = (p ^ 2 + 3 * q ^ 2) % 2 := by rw [heq]
    have hpq : (p ^ 2 + 3 * q ^ 2) % 2 = 1 := by
      have : p % 2 = 0 ∧ q % 2 = 1 ∨ p % 2 = 1 ∧ q % 2 = 0 := by omega
      rcases this with ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ <;>
        simp [sq, Int.add_emod, Int.mul_emod, hp2, hq2]
    have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases hb2 with hb0 | hb1
    · exfalso
      have : (b ^ 3) % 2 = 0 := by
        rw [show b ^ 3 = b * b * b by ring, Int.mul_emod, Int.mul_emod, hb0]; norm_num
      omega
    · exact hb1
  have hcop2b : IsCoprime (2 : ℤ) b := by
    refine ⟨-(b / 2), 1, ?_⟩
    omega
  have hcop2α : IsCoprime (2 : 𝓞 K) α := by
    have h2b : IsCoprime (2 : 𝓞 K) ((b : 𝓞 K) ^ 3) := by
      simpa using (hcop2b.map (Int.castRingHom (𝓞 K))).pow_right (n := 3)
    rw [← hmul] at h2b
    exact h2b.of_mul_right_left
  have hcop3p : IsCoprime (3 : ℤ) p := by
    have hp3' : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hp3' with h1 | h2
    · exact ⟨-(p / 3), 1, by omega⟩
    · exact ⟨p / 3 + 1, -1, by omega⟩
  have hcopwα : IsCoprime (2 * ω + 1) α := by
    obtain ⟨r, s, hrs⟩ := hcop3p
    have hrs' : (r : 𝓞 K) * 3 + (s : 𝓞 K) * (p : 𝓞 K) = 1 := by
      exact_mod_cast hrs
    refine ⟨-(r : 𝓞 K) * (2 * ω + 1) - (s : 𝓞 K) * (q : 𝓞 K), (s : 𝓞 K), ?_⟩
    dsimp [α]
    linear_combination -(r : 𝓞 K) * hsq3 + hrs'
  have hcopαβ : IsCoprime α β := by
    obtain ⟨u, v, huv⟩ := hcop
    have huv' : (u : 𝓞 K) * (p : 𝓞 K) + (v : 𝓞 K) * (q : 𝓞 K) = 1 := by
      exact_mod_cast huv
    have hcomb : ((u : 𝓞 K) * (2 * ω + 1) + (v : 𝓞 K)) * α +
        ((u : 𝓞 K) * (2 * ω + 1) - (v : 𝓞 K)) * β = 2 * (2 * ω + 1) := by
      dsimp [α, β]
      linear_combination 2 * (2 * ω + 1) * huv'
    obtain ⟨c, d, hcd⟩ := hcop2α.mul_left hcopwα
    refine ⟨c * ((u : 𝓞 K) * (2 * ω + 1) + (v : 𝓞 K)) + d,
      c * ((u : 𝓞 K) * (2 * ω + 1) - (v : 𝓞 K)), ?_⟩
    linear_combination c * hcomb + hcd
  obtain ⟨γ, u, hu⟩ := exists_associated_pow_of_associated_pow_mul hcopαβ
    (show Associated ((b : 𝓞 K) ^ 3) (α * β) by rw [hmul])
  let pb := hζ.integralPowerBasis
  have hdim : pb.dim = 2 := by
    rw [show pb.dim = Nat.totient 3 from hζ.integralPowerBasis_dim]
    decide
  have hgen : pb.gen = ω := hζ.integralPowerBasis_gen
  let i0 : Fin pb.dim := ⟨0, by omega⟩
  let i1 : Fin pb.dim := ⟨1, by omega⟩
  have hrepr : ∀ z : 𝓞 K, z = (pb.basis.repr z i0 : 𝓞 K) + (pb.basis.repr z i1 : 𝓞 K) * ω := by
    intro z
    have hsum := (pb.basis.sum_repr z).symm
    have hfin : (Finset.univ : Finset (Fin pb.dim)) = {i0, i1} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff,
        i0, i1]
      omega
    rw [hfin, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [i0, i1] at this)] at hsum
    simpa [PowerBasis.basis_eq_pow, hgen, i0, i1, zsmul_eq_mul] using hsum
  have hcoeff : ∀ a₁ b₁ a₂ b₂ : ℤ,
      (a₁ : 𝓞 K) + (b₁ : 𝓞 K) * ω = (a₂ : 𝓞 K) + (b₂ : 𝓞 K) * ω → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ h
    have h0 : (a₁ : 𝓞 K) + (b₁ : 𝓞 K) * ω = a₁ • pb.basis i0 + b₁ • pb.basis i1 := by
      simp [PowerBasis.basis_eq_pow, hgen, i0, i1, zsmul_eq_mul]
    have h1 : (a₂ : 𝓞 K) + (b₂ : 𝓞 K) * ω = a₂ • pb.basis i0 + b₂ • pb.basis i1 := by
      simp [PowerBasis.basis_eq_pow, hgen, i0, i1, zsmul_eq_mul]
    rw [h0, h1] at h
    have hne : i0 ≠ i1 := by intro h'; have := congrArg Fin.val h'; simp [i0, i1] at this
    have c0 := congrArg (fun z => pb.basis.repr z i0) h
    have c1 := congrArg (fun z => pb.basis.repr z i1) h
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, pb.basis.repr_self,
      Finsupp.single_apply, ite_true, if_neg hne, if_neg hne.symm, smul_eq_mul, mul_one,
      mul_zero, add_zero, zero_add] at c0 c1
    exact ⟨c0, c1⟩
  let x : ℤ := pb.basis.repr γ i0
  let y : ℤ := pb.basis.repr γ i1
  have hγ : γ = (x : 𝓞 K) + (y : 𝓞 K) * ω := hrepr γ
  let A : ℤ := x ^ 3 - 3 * x * y ^ 2 + y ^ 3
  let B : ℤ := 3 * x * y * (x - y)
  have hγ3 : γ ^ 3 = (A : 𝓞 K) + (B : 𝓞 K) * ω := by
    rw [hγ]
    dsimp [A, B]
    push_cast
    linear_combination (3 * (x : 𝓞 K) * (y : 𝓞 K) ^ 2) * hω2 + ((y : 𝓞 K) ^ 3) * hω3
  have hB_even : B % 2 = 0 := by
    dsimp [B]
    have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hx2 with hx | hx <;> rcases hy2 with hy | hy <;>
      simp [Int.mul_emod, Int.sub_emod, hx, hy]
  have hα_form : α = ((p + q : ℤ) : 𝓞 K) + ((2 * q : ℤ) : 𝓞 K) * ω := by
    dsimp [α]
    push_cast
    ring
  have hmem := IsCyclotomicExtension.Rat.Three.Units.mem hζ u
  have hu' : (γ ^ 3 : 𝓞 K) * (u : 𝓞 K) = α := hu
  rw [hγ3, hα_form] at hu'
  fin_cases hmem
  · simp only [Units.val_one, mul_one] at hu'
    obtain ⟨h1, h2⟩ := hcoeff A B (p + q) (2 * q) hu'
    exact ⟨x, y, h1.symm, h2.symm⟩
  · simp only [Units.val_neg, Units.val_one, mul_neg, mul_one] at hu'
    have hu'' : ((-A : ℤ) : 𝓞 K) + ((-B : ℤ) : 𝓞 K) * ω =
        ((p + q : ℤ) : 𝓞 K) + ((2 * q : ℤ) : 𝓞 K) * ω := by
      push_cast at hu' ⊢; linear_combination hu'
    obtain ⟨h1, h2⟩ := hcoeff (-A) (-B) (p + q) (2 * q) hu''
    exact ⟨-x, -y, by dsimp [A] at h1; linarith, by dsimp [B] at h2; linarith⟩
  · exfalso
    have hmulη : ((A : 𝓞 K) + (B : 𝓞 K) * ω) * ω =
        ((-B : ℤ) : 𝓞 K) + ((A - B : ℤ) : 𝓞 K) * ω := by
      push_cast; linear_combination (B : 𝓞 K) * hω2
    have hu'' : ((-B : ℤ) : 𝓞 K) + ((A - B : ℤ) : 𝓞 K) * ω =
        ((p + q : ℤ) : 𝓞 K) + ((2 * q : ℤ) : 𝓞 K) * ω := by
      simpa [coe_eta, ω, hmulη] using hu'
    obtain ⟨h1, _⟩ := hcoeff (-B) (A - B) (p + q) (2 * q) hu''
    omega
  · exfalso
    have hmulη : ((A : 𝓞 K) + (B : 𝓞 K) * ω) * (-ω) =
        ((B : ℤ) : 𝓞 K) + ((B - A : ℤ) : 𝓞 K) * ω := by
      push_cast; linear_combination -(B : 𝓞 K) * hω2
    have hu'' : ((B : ℤ) : 𝓞 K) + ((B - A : ℤ) : 𝓞 K) * ω =
        ((p + q : ℤ) : 𝓞 K) + ((2 * q : ℤ) : 𝓞 K) * ω := by
      simpa [coe_eta, ω, hmulη] using hu'
    obtain ⟨h1, _⟩ := hcoeff B (B - A) (p + q) (2 * q) hu''
    omega
  · exfalso
    have hmulη2 : ((A : 𝓞 K) + (B : 𝓞 K) * ω) * (ω ^ 2) =
        ((B - A : ℤ) : 𝓞 K) + ((-A : ℤ) : 𝓞 K) * ω := by
      push_cast; linear_combination (A : 𝓞 K) * hω2 + (B : 𝓞 K) * hω3
    have hu'' : ((B - A : ℤ) : 𝓞 K) + ((-A : ℤ) : 𝓞 K) * ω =
        ((p + q : ℤ) : 𝓞 K) + ((2 * q : ℤ) : 𝓞 K) * ω := by
      simpa [coe_eta, ω, hmulη2] using hu'
    obtain ⟨h1, h2⟩ := hcoeff (B - A) (-A) (p + q) (2 * q) hu''
    omega
  · exfalso
    have hmulη2 : ((A : 𝓞 K) + (B : 𝓞 K) * ω) * (-(ω ^ 2)) =
        ((A - B : ℤ) : 𝓞 K) + ((A : ℤ) : 𝓞 K) * ω := by
      push_cast; linear_combination -(A : 𝓞 K) * hω2 - (B : 𝓞 K) * hω3
    have hu'' : ((A - B : ℤ) : 𝓞 K) + ((A : ℤ) : 𝓞 K) * ω =
        ((p + q : ℤ) : 𝓞 K) + ((2 * q : ℤ) : 𝓞 K) * ω := by
      simpa [coe_eta, ω, hmulη2] using hu'
    obtain ⟨h1, h2⟩ := hcoeff (A - B) A (p + q) (2 * q) hu''
    omega

private lemma sq_add_three_mul_sq_eq_cube {p q b : ℤ} (hcop : IsCoprime p q)
    (hp3 : ¬ (3 : ℤ) ∣ p) (hpar : (p + q) % 2 = 1) (heq : p ^ 2 + 3 * q ^ 2 = b ^ 3) :
    ∃ x y : ℤ, p + q = x ^ 3 - 3 * x * y ^ 2 + y ^ 3 ∧ 2 * q = 3 * x * y * (x - y) := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  have : NumberField (CyclotomicField 3 ℚ) := IsCyclotomicExtension.numberField {3} ℚ _
  exact sq_add_three_mul_sq_eq_cube_aux (CyclotomicField 3 ℚ) hcop hp3 hpar heq

private lemma descent_from_three_factors {t₁ t₂ t₃ a : ℤ}
    (hsum : t₁ + t₂ = t₃) (hmul : t₁ * t₂ * t₃ = 2 * a ^ 3)
    (h12 : IsCoprime t₁ t₂) (h13 : IsCoprime t₁ t₃) (h23 : IsCoprime t₂ t₃)
    (hne12 : t₁ ≠ t₂) (hne1n2 : t₁ ≠ -t₂)
    (hne13 : t₁ ≠ t₃) (hne1n3 : t₁ ≠ -t₃)
    (hne23 : t₂ ≠ t₃) (hne2n3 : t₂ ≠ -t₃) :
    ∃ d e c : ℤ, IsCoprime d e ∧ d % 2 = 1 ∧ e % 2 = 1 ∧
      d ≠ e ∧ d ≠ -e ∧ d ^ 3 + e ^ 3 = 2 * c ^ 3 ∧ c.natAbs ≤ a.natAbs := by
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha] at hmul
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      mul_eq_zero] at hmul
    rcases hmul with (h1 | h2) | h3
    · rw [h1, zero_add] at hsum; exact hne23 hsum
    · rw [h2, add_zero] at hsum; exact hne13 hsum
    · rw [h3] at hsum; exact hne1n2 (by linarith)
  have ht1 : t₁ ≠ 0 := fun h => by rw [h] at hmul; simp at hmul; exact ha0 hmul
  have ht2 : t₂ ≠ 0 := fun h => by rw [h] at hmul; simp at hmul; exact ha0 hmul
  have ht3 : t₃ ≠ 0 := fun h => by rw [h] at hmul; simp at hmul; exact ha0 hmul
  have heven : t₁ % 2 = 0 ∨ t₂ % 2 = 0 ∨ t₃ % 2 = 0 := by omega
  have hnotboth12 : ¬ (t₁ % 2 = 0 ∧ t₂ % 2 = 0) := by
    rintro ⟨h1, h2⟩
    have h2d : (2 : ℤ) ∣ 1 := by
      obtain ⟨r, s, hrs⟩ := h12
      rw [← hrs]
      exact dvd_add (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h1) r)
        (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h2) s)
    omega
  have hstep : ∀ {u v w a' : ℤ}, a'.natAbs = a.natAbs → u + v = w → u * v * w = 2 * a' ^ 3 →
      IsCoprime u v → IsCoprime u w → IsCoprime v w →
      u ≠ 0 → v ≠ 0 → w ≠ 0 → u ≠ v → u ≠ -v → w % 2 = 0 → u % 2 = 1 → v % 2 = 1 →
      ∃ d e c : ℤ, IsCoprime d e ∧ d % 2 = 1 ∧ e % 2 = 1 ∧
        d ≠ e ∧ d ≠ -e ∧ d ^ 3 + e ^ 3 = 2 * c ^ 3 ∧ c.natAbs ≤ a.natAbs := by
    intro u v w a' ha' hsuv hmuv huv huw hvw hu0 hv0 hw0 hne hnen hw2 hu2 hv2
    obtain ⟨w', rfl⟩ := Int.dvd_of_emod_eq_zero hw2
    have hmuv' : u * v * w' = a' ^ 3 := by linarith
    have huv_w' : IsCoprime (u * v) w' :=
      (huw.of_mul_right_right).mul_left (hvw.of_mul_right_right)
    obtain ⟨m, c, hmc, hwc⟩ := exists_cube_of_mul_eq_cube_int huv_w' hmuv'
    obtain ⟨d, e, hd, he⟩ := exists_cube_of_mul_eq_cube_int huv hmc
    have hde_cop : IsCoprime d e := by
      have : IsCoprime (d ^ 3) (e ^ 3) := by rwa [← hd, ← he]
      exact (IsCoprime.pow_right_iff (by decide)).mp ((IsCoprime.pow_left_iff (by decide)).mp this)
    have hd2 : d % 2 = 1 := by
      have h : d % 2 = 0 ∨ d % 2 = 1 := by omega
      rcases h with h0 | h1
      · exfalso
        have : u % 2 = 0 := by
          rw [hd, show d ^ 3 = d * d * d by ring, Int.mul_emod, Int.mul_emod, h0]; norm_num
        omega
      · exact h1
    have he2 : e % 2 = 1 := by
      have h : e % 2 = 0 ∨ e % 2 = 1 := by omega
      rcases h with h0 | h1
      · exfalso
        have : v % 2 = 0 := by
          rw [he, show e ^ 3 = e * e * e by ring, Int.mul_emod, Int.mul_emod, h0]; norm_num
        omega
      · exact h1
    have hde_ne : d ≠ e := by
      intro h; apply hne; rw [hd, he, h]
    have hde_nen : d ≠ -e := by
      intro h; apply hnen; rw [hd, he, h]; ring
    have heq_cube : d ^ 3 + e ^ 3 = 2 * c ^ 3 := by
      rw [← hd, ← he, ← hwc]; exact hsuv
    have hbound : c.natAbs ≤ a.natAbs := by
      have hna : (u * v).natAbs * c.natAbs ^ 3 = a'.natAbs ^ 3 := by
        have := congrArg Int.natAbs hmuv'
        simpa [hwc, Int.natAbs_mul, Int.natAbs_pow] using this
      have huv_pos : 1 ≤ (u * v).natAbs :=
        Int.natAbs_pos.mpr (mul_ne_zero hu0 hv0)
      have hle3 : c.natAbs ^ 3 ≤ a'.natAbs ^ 3 := by
        calc c.natAbs ^ 3 = 1 * c.natAbs ^ 3 := (one_mul _).symm
        _ ≤ (u * v).natAbs * c.natAbs ^ 3 := Nat.mul_le_mul_right _ huv_pos
        _ = a'.natAbs ^ 3 := hna
      rw [ha'] at hle3
      by_contra hlt
      push Not at hlt
      have : a.natAbs ^ 3 < c.natAbs ^ 3 := Nat.pow_lt_pow_left hlt (by decide)
      omega
    exact ⟨d, e, c, hde_cop, hd2, he2, hde_ne, hde_nen, heq_cube, hbound⟩
  rcases heven with h1 | h2 | h3
  · have h2odd : t₂ % 2 = 1 := by omega
    have h3odd : t₃ % 2 = 1 := by omega
    exact hstep (u := t₃) (v := -t₂) (w := t₁) (a' := -a) (Int.natAbs_neg a)
      (by linarith) (by linear_combination -hmul)
      h23.symm.neg_right h13.symm h12.symm.neg_left ht3 (neg_ne_zero.mpr ht2) ht1
      (fun h => hne2n3 (by linarith)) (fun h => hne23 (by linarith)) h1 h3odd (by omega)
  · have h1odd : t₁ % 2 = 1 := by omega
    have h3odd : t₃ % 2 = 1 := by omega
    exact hstep (u := t₃) (v := -t₁) (w := t₂) (a' := -a) (Int.natAbs_neg a)
      (by linarith) (by linear_combination -hmul)
      h13.symm.neg_right h23.symm h12.neg_left ht3 (neg_ne_zero.mpr ht1) ht2
      (fun h => hne1n3 (by linarith)) (fun h => hne13 (by linarith)) h2 h3odd (by omega)
  · have h1odd : t₁ % 2 = 1 := by omega
    have h2odd : t₂ % 2 = 1 := by omega
    exact hstep (u := t₁) (v := t₂) (w := t₃) (a' := a) rfl hsum hmul h12 h13 h23 ht1 ht2 ht3
      hne12 hne1n2 h3 h1odd h2odd

private lemma no_cube_sum_eq_two_cube :
    ∀ n : ℕ, ∀ x y z : ℤ, z.natAbs = n →
      IsCoprime x y → x % 2 = 1 → y % 2 = 1 →
      x ≠ y → x ≠ -y → x ^ 3 + y ^ 3 ≠ 2 * z ^ 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y z hzn hcop hx2 hy2 hne hnen heq
    have hz0 : z ≠ 0 := by
      intro hz
      rw [hz] at heq
      have hfac : (x + y) * (x ^ 2 - x * y + y ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact hnen (by linarith)
      · have hpos : (2 * x - y) ^ 2 + 3 * y ^ 2 = 0 := by linarith
        have hy0 : y = 0 := by nlinarith
        omega
    obtain ⟨p, hp_def⟩ : ∃ p : ℤ, p = (x + y) / 2 := ⟨_, rfl⟩
    obtain ⟨q, hq_def⟩ : ∃ q : ℤ, q = (x - y) / 2 := ⟨_, rfl⟩
    have hpx : x = p + q := by omega
    have hpy : y = p - q := by omega
    have hp0 : p ≠ 0 := by omega
    have hq0 : q ≠ 0 := by omega
    have hpar : (p + q) % 2 = 1 := by rwa [← hpx]
    have hcop_pq : IsCoprime p q := by
      obtain ⟨r, s, hrs⟩ := hcop
      refine ⟨r + s, r - s, ?_⟩
      rw [hpx, hpy] at hrs
      linarith
    have hmul_z : p * (p ^ 2 + 3 * q ^ 2) = z ^ 3 := by
      rw [hpx, hpy] at heq
      linarith
    by_cases hp3 : (3 : ℤ) ∣ p
    · obtain ⟨p', rfl⟩ := hp3
      have hq3 : ¬ (3 : ℤ) ∣ q := by
        intro hq3
        obtain ⟨r, s, hrs⟩ := hcop_pq
        have h31 : (3 : ℤ) ∣ 1 := by
          rw [← hrs]
          exact dvd_add (dvd_mul_of_dvd_right ⟨p', rfl⟩ r) (dvd_mul_of_dvd_right hq3 s)
        omega
      have hz3 : (3 : ℤ) ∣ z := by
        have h3z3 : (3 : ℤ) ∣ z ^ 3 := by
          rw [← hmul_z]
          exact ⟨p' * ((3 * p') ^ 2 + 3 * q ^ 2), by ring⟩
        exact Int.prime_three.dvd_of_dvd_pow h3z3
      obtain ⟨z', rfl⟩ := hz3
      have hred1 : p' * (q ^ 2 + 3 * p' ^ 2) = 3 * z' ^ 3 := by linarith
      have hp'3 : (3 : ℤ) ∣ p' := by
        have h3mul : (3 : ℤ) ∣ p' * (q ^ 2 + 3 * p' ^ 2) := ⟨z' ^ 3, hred1⟩
        rcases Int.prime_three.dvd_or_dvd h3mul with h | h
        · exact h
        · exfalso
          have h3q2 : (3 : ℤ) ∣ q ^ 2 := by
            have : (3 : ℤ) ∣ q ^ 2 + 3 * p' ^ 2 - 3 * p' ^ 2 := dvd_sub h ⟨p' ^ 2, by ring⟩
            simpa using this
          exact hq3 (Int.prime_three.dvd_of_dvd_pow h3q2)
      obtain ⟨m, rfl⟩ := hp'3
      have hm0 : m ≠ 0 := by intro hm; rw [hm] at hp0; simp at hp0
      have hred2 : m * (q ^ 2 + 3 * (3 * m) ^ 2) = z' ^ 3 := by linarith
      have hcop_qm : IsCoprime q m := by
        obtain ⟨r, s, hrs⟩ := hcop_pq
        exact ⟨s, 9 * r, by linarith⟩
      have hcop_m : IsCoprime m (q ^ 2 + 3 * (3 * m) ^ 2) := by
        have h1 : IsCoprime m (q ^ 2) := hcop_qm.symm.pow_right
        obtain ⟨r, s, hrs⟩ := h1
        exact ⟨r - 27 * s * m, s, by linear_combination hrs⟩
      obtain ⟨a, b, rfl, hb⟩ := exists_cube_of_mul_eq_cube_int hcop_m hred2
      have hcop_q3m : IsCoprime q (3 * a ^ 3) := by
        have hq3_cop : IsCoprime q 3 := by
          have : q % 3 = 1 ∨ q % 3 = 2 := by omega
          rcases this with h1 | h2
          · exact ⟨1, -(q / 3), by omega⟩
          · exact ⟨-1, q / 3 + 1, by omega⟩
        exact hq3_cop.mul_right hcop_qm
      have hpar' : (q + 3 * a ^ 3) % 2 = 1 := by
        have : (3 * (3 * a ^ 3) + q) % 2 = 1 := hpar
        omega
      obtain ⟨x', y', h1, h2⟩ := sq_add_three_mul_sq_eq_cube hcop_q3m hq3 hpar' hb
      have hmul_xy : y' * (x' - y') * x' = 2 * a ^ 3 := by linarith
      have hcop_xy : IsCoprime x' y' := by
        by_contra hnc
        have hg : Int.gcd x' y' ≠ 1 := by
          intro h1'
          exact hnc (Int.isCoprime_iff_gcd_eq_one.mpr h1')
        set l := (Int.gcd x' y').minFac
        have hl : l.Prime := Nat.minFac_prime hg
        have hlx : (l : ℤ) ∣ x' :=
          (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_left x' y')
        have hly : (l : ℤ) ∣ y' :=
          (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_right x' y')
        have hl1 : (l : ℤ) ∣ q + 3 * a ^ 3 := by
          rw [h1]
          exact dvd_add (dvd_sub (dvd_pow hlx (by decide))
            (dvd_mul_of_dvd_right (dvd_pow hly (by decide)) _)) (dvd_pow hly (by decide))
        have hl2 : (l : ℤ) ∣ 2 * (3 * a ^ 3) := by
          rw [h2]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hlx 3) _) _
        have hlne2 : l ≠ 2 := by
          intro h2'
          rw [h2'] at hl1
          obtain ⟨k, hk⟩ := hl1
          omega
        have hl3a : (l : ℤ) ∣ 3 * a ^ 3 := by
          have hcop2l : IsCoprime (2 : ℤ) (l : ℤ) := by
            have : l % 2 = 1 := Nat.odd_iff.mp (hl.odd_of_ne_two hlne2)
            exact ⟨-(l / 2 : ℤ), 1, by omega⟩
          exact hcop2l.symm.dvd_of_dvd_mul_left hl2
        have hlq : (l : ℤ) ∣ q := by
          have := dvd_sub hl1 hl3a
          simpa using this
        obtain ⟨r, s, hrs⟩ := hcop_q3m
        have hl1' : (l : ℤ) ∣ 1 := by
          rw [← hrs]
          exact dvd_add (dvd_mul_of_dvd_right hlq r) (dvd_mul_of_dvd_right hl3a s)
        have : l ∣ 1 := Int.natCast_dvd_natCast.mp hl1'
        exact hl.not_dvd_one this
      have h2q : 2 * q = (2 * x' - y') * (x' + y') * (x' - 2 * y') := by linarith
      have hx'0 : x' ≠ 0 := fun h => by rw [h] at hmul_xy; simp at hmul_xy; exact hm0 (by rw [hmul_xy]; norm_num)
      have hy'0 : y' ≠ 0 := fun h => by rw [h] at hmul_xy; simp at hmul_xy; exact hm0 (by rw [hmul_xy]; norm_num)
      have hxy0 : x' - y' ≠ 0 := fun h => by rw [h] at hmul_xy; simp at hmul_xy; exact hm0 (by rw [hmul_xy]; norm_num)
      have hne1 : y' ≠ x' - y' := fun h => hq0 (by
        have h0 : x' - 2 * y' = 0 := by linarith
        rw [h0] at h2q; linarith)
      have hne2 : y' ≠ -(x' - y') := fun h => hx'0 (by linarith)
      have hne3 : y' ≠ x' := fun h => hxy0 (by linarith)
      have hne4 : y' ≠ -x' := fun h => hq0 (by
        have h0 : x' + y' = 0 := by linarith
        rw [h0] at h2q; linarith)
      have hne5 : x' - y' ≠ x' := fun h => hy'0 (by linarith)
      have hne6 : x' - y' ≠ -x' := fun h => hq0 (by
        have h0 : 2 * x' - y' = 0 := by linarith
        rw [h0] at h2q; linarith)
      have hc1 : IsCoprime y' (x' - y') := by
        obtain ⟨r, s, hrs⟩ := hcop_xy
        exact ⟨r + s, r, by linear_combination hrs⟩
      have hc2 : IsCoprime (x' - y') x' := by
        obtain ⟨r, s, hrs⟩ := hcop_xy
        exact ⟨-s, r + s, by linear_combination hrs⟩
      obtain ⟨d, e, c, hde_cop, hd2, he2, hde_ne, hde_nen, heq_new, hca⟩ :=
        descent_from_three_factors (t₁ := y') (t₂ := x' - y') (t₃ := x') (a := a)
          (by ring) hmul_xy hc1 hcop_xy.symm hc2 hne1 hne2 hne3 hne4 hne5 hne6
      have hclt : c.natAbs < n := by
        have ha_le_z' : a.natAbs ≤ z'.natAbs := by
          have hb_pos : 1 ≤ (q ^ 2 + 3 * (3 * a ^ 3) ^ 2).natAbs := by
            have hq2p : 0 < q ^ 2 := sq_pos_of_ne_zero hq0
            have h3p : 0 ≤ (3 * a ^ 3) ^ 2 := sq_nonneg _
            exact Int.natAbs_pos.mpr (by omega)
          have hna : a.natAbs ^ 3 * (q ^ 2 + 3 * (3 * a ^ 3) ^ 2).natAbs = z'.natAbs ^ 3 := by
            have := congrArg Int.natAbs hred2
            simpa [Int.natAbs_mul, Int.natAbs_pow] using this
          have hle3 : a.natAbs ^ 3 ≤ z'.natAbs ^ 3 := by
            calc a.natAbs ^ 3 = a.natAbs ^ 3 * 1 := (mul_one _).symm
            _ ≤ a.natAbs ^ 3 * (q ^ 2 + 3 * (3 * a ^ 3) ^ 2).natAbs := Nat.mul_le_mul_left _ hb_pos
            _ = z'.natAbs ^ 3 := hna
          by_contra hlt
          push Not at hlt
          have : z'.natAbs ^ 3 < a.natAbs ^ 3 := Nat.pow_lt_pow_left hlt (by decide)
          omega
        have hz'lt : z'.natAbs < n := by
          have h3z' : 3 * z'.natAbs = n := by
            rw [← hzn, Int.natAbs_mul]; norm_num
          have hz'pos : 0 < z'.natAbs := Int.natAbs_pos.mpr (fun h => hz0 (by simp [h]))
          omega
        omega
      exact ih c.natAbs hclt d e c rfl hde_cop hd2 he2 hde_ne hde_nen heq_new
    · have hcop_p : IsCoprime p (p ^ 2 + 3 * q ^ 2) := by
        have hp3_cop : IsCoprime p 3 := by
          have : p % 3 = 1 ∨ p % 3 = 2 := by omega
          rcases this with h1 | h2
          · exact ⟨1, -(p / 3), by omega⟩
          · exact ⟨-1, p / 3 + 1, by omega⟩
        have h1 : IsCoprime p (3 * q ^ 2) := hp3_cop.mul_right hcop_pq.pow_right
        obtain ⟨r, s, hrs⟩ := h1
        exact ⟨r - s * p, s, by linear_combination hrs⟩
      obtain ⟨a, b, rfl, hb⟩ := exists_cube_of_mul_eq_cube_int hcop_p hmul_z
      obtain ⟨x', y', h1, h2⟩ := sq_add_three_mul_sq_eq_cube hcop_pq hp3 hpar hb
      let t₁ : ℤ := x' + y'
      let t₂ : ℤ := x' - 2 * y'
      let t₃ : ℤ := 2 * x' - y'
      have hmul_t : t₁ * t₂ * t₃ = 2 * a ^ 3 := by dsimp [t₁, t₂, t₃]; linarith
      have hcop_t12 : IsCoprime t₁ t₂ := by
        by_contra hnc
        have hg : Int.gcd t₁ t₂ ≠ 1 := fun h1' => hnc (Int.isCoprime_iff_gcd_eq_one.mpr h1')
        set l := (Int.gcd t₁ t₂).minFac
        have hl : l.Prime := Nat.minFac_prime hg
        have hlt1 : (l : ℤ) ∣ t₁ :=
          (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_left t₁ t₂)
        have hlt2 : (l : ℤ) ∣ t₂ :=
          (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_right t₁ t₂)
        have hl3y : (l : ℤ) ∣ 3 * y' := by
          have : 3 * y' = t₁ - t₂ := by dsimp [t₁, t₂]; ring
          rw [this]; exact dvd_sub hlt1 hlt2
        have hl3x : (l : ℤ) ∣ 3 * x' := by
          have : 3 * x' = 2 * t₁ + t₂ := by dsimp [t₁, t₂]; ring
          rw [this]; exact dvd_add (dvd_mul_of_dvd_right hlt1 2) hlt2
        have hlne3 : l ≠ 3 := by
          intro h3
          rw [h3] at hlt1
          have h3mul : (3 : ℤ) ∣ 2 * a ^ 3 := by
            rw [← hmul_t]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hlt1 _) _
          have h3a3 : (3 : ℤ) ∣ a ^ 3 := by
            have : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
            exact this.dvd_of_dvd_mul_left h3mul
          exact hp3 h3a3
        have hcop3l : IsCoprime (3 : ℤ) (l : ℤ) := by
          have : l % 3 = 1 ∨ l % 3 = 2 := by
            have h3nd : ¬ 3 ∣ l := fun h => hlne3 ((hl.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
            omega
          rcases this with h1' | h2'
          · exact ⟨-(l / 3 : ℤ), 1, by omega⟩
          · exact ⟨(l / 3 : ℤ) + 1, -1, by omega⟩
        have hlx : (l : ℤ) ∣ x' := hcop3l.symm.dvd_of_dvd_mul_left hl3x
        have hly : (l : ℤ) ∣ y' := hcop3l.symm.dvd_of_dvd_mul_left hl3y
        have hl1 : (l : ℤ) ∣ a ^ 3 + q := by
          rw [h1]
          exact dvd_add (dvd_sub (dvd_pow hlx (by decide))
            (dvd_mul_of_dvd_right (dvd_pow hly (by decide)) _)) (dvd_pow hly (by decide))
        have hl2 : (l : ℤ) ∣ 2 * q := by
          rw [h2]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hlx 3) _) _
        have hlne2 : l ≠ 2 := by
          intro h2'
          rw [h2'] at hl1
          obtain ⟨k, hk⟩ := hl1
          omega
        have hlq : (l : ℤ) ∣ q := by
          have hcop2l : IsCoprime (2 : ℤ) (l : ℤ) := by
            have : l % 2 = 1 := Nat.odd_iff.mp (hl.odd_of_ne_two hlne2)
            exact ⟨-(l / 2 : ℤ), 1, by omega⟩
          exact hcop2l.symm.dvd_of_dvd_mul_left hl2
        have hla3 : (l : ℤ) ∣ a ^ 3 := by
          have := dvd_sub hl1 hlq
          simpa using this
        obtain ⟨r, s, hrs⟩ := hcop_pq
        have hl1' : (l : ℤ) ∣ 1 := by
          rw [← hrs]
          exact dvd_add (dvd_mul_of_dvd_right hla3 r) (dvd_mul_of_dvd_right hlq s)
        exact hl.not_dvd_one (Int.natCast_dvd_natCast.mp hl1')
      have hcop_t13 : IsCoprime t₁ t₃ := by
        obtain ⟨r, s, hrs⟩ := hcop_t12
        exact ⟨r - s, s, by dsimp [t₁, t₂, t₃] at *; linear_combination hrs⟩
      have hcop_t23 : IsCoprime t₂ t₃ := by
        obtain ⟨r, s, hrs⟩ := hcop_t12
        exact ⟨s - r, r, by dsimp [t₁, t₂, t₃] at *; linear_combination hrs⟩
      have ht1_0 : t₁ ≠ 0 := fun h => by rw [h] at hmul_t; simp at hmul_t; exact hp0 (by simp [hmul_t])
      have ht2_0 : t₂ ≠ 0 := fun h => by rw [h] at hmul_t; simp at hmul_t; exact hp0 (by simp [hmul_t])
      have ht3_0 : t₃ ≠ 0 := fun h => by rw [h] at hmul_t; simp at hmul_t; exact hp0 (by simp [hmul_t])
      have hne1 : t₁ ≠ t₂ := fun h => hq0 (by
        have h0 : y' = 0 := by dsimp [t₁, t₂] at h; linarith
        rw [h0] at h2; linarith)
      have hne2 : t₁ ≠ -t₂ := fun h => ht3_0 (by dsimp [t₁, t₂, t₃] at *; linarith)
      have hne3 : t₁ ≠ t₃ := fun h => ht2_0 (by dsimp [t₁, t₂, t₃] at *; linarith)
      have hne4 : t₁ ≠ -t₃ := fun h => hq0 (by
        have h0 : x' = 0 := by dsimp [t₁, t₃] at h; linarith
        rw [h0] at h2; linarith)
      have hne5 : t₂ ≠ t₃ := fun h => ht1_0 (by dsimp [t₁, t₂, t₃] at *; linarith)
      have hne6 : t₂ ≠ -t₃ := fun h => hq0 (by
        have h0 : x' = y' := by dsimp [t₂, t₃] at h; linarith
        rw [h0] at h2; linarith)
      obtain ⟨d, e, c, hde_cop, hd2, he2, hde_ne, hde_nen, heq_new, hca⟩ :=
        descent_from_three_factors (t₁ := t₁) (t₂ := t₂) (t₃ := t₃) (a := a)
          (by dsimp [t₁, t₂, t₃]; ring) hmul_t hcop_t12 hcop_t13 hcop_t23
          hne1 hne2 hne3 hne4 hne5 hne6
      have hclt : c.natAbs < n := by
        have ha_lt_z : a.natAbs < z.natAbs := by
          have h1' : 1 ≤ (a ^ 3) ^ 2 := by
            have := sq_pos_of_ne_zero hp0
            omega
          have h2' : 1 ≤ q ^ 2 := by
            have := sq_pos_of_ne_zero hq0
            omega
          have hge2 : 2 ≤ ((a ^ 3) ^ 2 + 3 * q ^ 2).natAbs := by omega
          have hna : a.natAbs ^ 3 * ((a ^ 3) ^ 2 + 3 * q ^ 2).natAbs = z.natAbs ^ 3 := by
            have := congrArg Int.natAbs hmul_z
            simpa [Int.natAbs_mul, Int.natAbs_pow] using this
          have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr (fun h => hp0 (by simp [h]))
          have hlt3 : a.natAbs ^ 3 < z.natAbs ^ 3 := by
            calc a.natAbs ^ 3 = a.natAbs ^ 3 * 1 := (mul_one _).symm
            _ < a.natAbs ^ 3 * ((a ^ 3) ^ 2 + 3 * q ^ 2).natAbs :=
                Nat.mul_lt_mul_of_pos_left hge2 (by positivity)
            _ = z.natAbs ^ 3 := hna
          by_contra hge
          push Not at hge
          have : z.natAbs ^ 3 ≤ a.natAbs ^ 3 := Nat.pow_le_pow_left hge 3
          omega
        omega
      exact ih c.natAbs hclt d e c rfl hde_cop hd2 he2 hde_ne hde_nen heq_new

private lemma odd_B_branch {A B C p : ℕ} (hA : A ≠ 0) (hC : C ≠ 0) (hp : 2 < p)
    (_hpp : p.Prime) (hcop : A.Coprime C) (heq : A ^ 4 + B ^ p = C ^ 4) (hBodd : B % 2 = 1) :
    ∃ u v w : ℕ, 0 < u ∧ u < v ∧ 0 < w ∧ u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 1 ∧
      u.Coprime v ∧ (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) ∧
      (u ^ 2) ^ p + (v ^ 2) ^ p = 2 * w ^ p := by
  have hB0 : B ≠ 0 := by omega
  have hAC : A < C := by
    by_contra h
    push Not at h
    have h4 : C ^ 4 ≤ A ^ 4 := Nat.pow_le_pow_left h 4
    have hBp : 0 < B ^ p := Nat.pow_pos (Nat.pos_of_ne_zero hB0)
    omega
  have hdiff : (C - A) * (C + A) * (C ^ 2 + A ^ 2) = B ^ p := by
    zify [hAC.le]
    have heqZ : (A : ℤ) ^ 4 + (B : ℤ) ^ p = (C : ℤ) ^ 4 := by exact_mod_cast heq
    linarith
  have hpar : (C - A) % 2 = 1 ∧ (C + A) % 2 = 1 ∧ (C ^ 2 + A ^ 2) % 2 = 1 := by
    have hBp_odd : B ^ p % 2 = 1 := by
      rw [Nat.pow_mod, hBodd]; simp
    have hA4 : A ^ 4 % 2 = A % 2 := by
      rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one A with h | h <;> simp [h]
    have hC4 : C ^ 4 % 2 = C % 2 := by
      rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one C with h | h <;> simp [h]
    have hAC_par : A % 2 ≠ C % 2 := by
      have := congrArg (· % 2) heq
      rw [Nat.add_mod, hA4, hC4, hBp_odd] at this
      omega
    have hA2 : A ^ 2 % 2 = A % 2 := by
      rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one A with h | h <;> simp [h]
    have hC2 : C ^ 2 % 2 = C % 2 := by
      rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one C with h | h <;> simp [h]
    refine ⟨by omega, by omega, ?_⟩
    rw [Nat.add_mod, hC2, hA2]
    omega
  have hcop12 : (C - A).Coprime (C + A) := by
    apply Nat.coprime_of_dvd
    intro q hq hq1 hq2
    have hq2' : q ≠ 2 := by
      intro h2; subst h2; omega
    have h2C : q ∣ 2 * C := by
      have : 2 * C = (C - A) + (C + A) := by omega
      rw [this]; exact dvd_add hq1 hq2
    have h2A : q ∣ 2 * A := by
      have : 2 * A = (C + A) - (C - A) := by omega
      rw [this]; exact Nat.dvd_sub hq2 hq1
    have hqC : q ∣ C := (hq.dvd_mul.mp h2C).resolve_left (fun h => hq2' ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
    have hqA : q ∣ A := (hq.dvd_mul.mp h2A).resolve_left (fun h => hq2' ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqA, hqC⟩) hcop
  have hcop13 : (C - A).Coprime (C ^ 2 + A ^ 2) := by
    apply Nat.coprime_of_dvd
    intro q hq hq1 hq3
    have hq2' : q ≠ 2 := by intro h2; subst h2; omega
    have h2sq : q ∣ (C - A) ^ 2 + (C + A) ^ 2 := by
      have : (C - A) ^ 2 + (C + A) ^ 2 = 2 * (C ^ 2 + A ^ 2) := by zify [hAC.le]; ring
      rw [this]; exact dvd_mul_of_dvd_right hq3 2
    have hq2 : q ∣ (C + A) ^ 2 := (Nat.dvd_add_right (dvd_pow hq1 (by decide))).mp h2sq
    have hq2'' : q ∣ C + A := hq.dvd_of_dvd_pow hq2
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hq1, hq2''⟩) hcop12
  have hcop23 : (C + A).Coprime (C ^ 2 + A ^ 2) := by
    apply Nat.coprime_of_dvd
    intro q hq hq2 hq3
    have h2sq : q ∣ (C - A) ^ 2 + (C + A) ^ 2 := by
      have : (C - A) ^ 2 + (C + A) ^ 2 = 2 * (C ^ 2 + A ^ 2) := by zify [hAC.le]; ring
      rw [this]; exact dvd_mul_of_dvd_right hq3 2
    have hq1 : q ∣ (C - A) ^ 2 := (Nat.dvd_add_left (dvd_pow hq2 (by decide))).mp h2sq
    have hq1'' : q ∣ C - A := hq.dvd_of_dvd_pow hq1
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hq1'', hq2⟩) hcop12
  obtain ⟨m, w, hm, hw⟩ := exists_pow_of_mul_eq_pow_nat (hcop13.mul_left hcop23) hdiff
  obtain ⟨u, v, hu, hv⟩ := exists_pow_of_mul_eq_pow_nat hcop12 hm
  have hu0 : 0 < u := by
    by_contra h; push Not at h
    have : u = 0 := by omega
    rw [this, zero_pow (by omega)] at hu; omega
  have hv0 : 0 < v := by
    by_contra h; push Not at h
    have : v = 0 := by omega
    rw [this, zero_pow (by omega)] at hv; omega
  have hw0 : 0 < w := by
    by_contra h; push Not at h
    have : w = 0 := by omega
    rw [this, zero_pow (by omega)] at hw
    have : 0 < C ^ 2 + A ^ 2 := by positivity
    omega
  have huv : u < v := by
    have hlt : u ^ p < v ^ p := by rw [← hu, ← hv]; omega
    by_contra hge; push Not at hge
    have := Nat.pow_le_pow_left hge p
    omega
  have hu_odd : u % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
    · exfalso
      have : u ^ p % 2 = 0 := by rw [Nat.pow_mod, h0, zero_pow (by omega)]; rfl
      omega
    · exact h1
  have hv_odd : v % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
    · exfalso
      have : v ^ p % 2 = 0 := by rw [Nat.pow_mod, h0, zero_pow (by omega)]; rfl
      omega
    · exact h1
  have hw_odd : w % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one w with h0 | h1
    · exfalso
      have : w ^ p % 2 = 0 := by rw [Nat.pow_mod, h0, zero_pow (by omega)]; rfl
      omega
    · exact h1
  have hcop_uv : u.Coprime v := by
    have : (u ^ p).Coprime (v ^ p) := by rwa [← hu, ← hv]
    exact (Nat.coprime_pow_left_iff (by omega) u (v ^ p)).mp this |>
      (Nat.coprime_pow_right_iff (by omega) u v).mp
  have hqw : ∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1 := by
    intro q hq hqw
    have hq2 : q ≠ 2 := by intro h2; subst h2; omega
    have hqdvd : q ∣ C ^ 2 + A ^ 2 := by
      rw [hw]; exact dvd_pow hqw (by omega)
    exact prime_mod_four_of_dvd_sq_add_sq hcop hq hq2 hqdvd
  have hident : (u ^ 2) ^ p + (v ^ 2) ^ p = 2 * w ^ p := by
    have h2 : (C - A) ^ 2 + (C + A) ^ 2 = 2 * (C ^ 2 + A ^ 2) := by zify [hAC.le]; ring
    rw [hu, hv, hw] at h2
    calc (u ^ 2) ^ p + (v ^ 2) ^ p = (u ^ p) ^ 2 + (v ^ p) ^ 2 := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 p, pow_mul, pow_mul]
    _ = 2 * w ^ p := h2
  exact ⟨u, v, w, hu0, huv, hw0, hu_odd, hv_odd, hw_odd, hcop_uv, hqw, hident⟩

private lemma even_B_branch {A B C p : ℕ} (_hA : A ≠ 0) (hB : B ≠ 0) (_hC : C ≠ 0) (hp : 2 < p)
    (_hpp : p.Prime) (hcop : A.Coprime C) (heq : A ^ 4 + B ^ p = C ^ 4) (hBeven : B % 2 = 0) :
    ∃ u v w k : ℕ, 1 ≤ k ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧
      u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 1 ∧ u.Coprime v ∧
      (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) ∧
      (u ^ 2) ^ p + 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p = w ^ p := by
  have hAC : A < C := by
    by_contra h
    push Not at h
    have h4 : C ^ 4 ≤ A ^ 4 := Nat.pow_le_pow_left h 4
    have hBp : 0 < B ^ p := Nat.pow_pos (Nat.pos_of_ne_zero hB)
    omega
  have hAC_odd : A % 2 = 1 ∧ C % 2 = 1 := by
    have hBp_even : B ^ p % 2 = 0 := by
      rw [Nat.pow_mod, hBeven, zero_pow (by omega)]; rfl
    have hA4 : A ^ 4 % 2 = A % 2 := by
      rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one A with h | h <;> simp [h]
    have hC4 : C ^ 4 % 2 = C % 2 := by
      rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one C with h | h <;> simp [h]
    have hsame : A % 2 = C % 2 := by
      have := congrArg (· % 2) heq
      rw [Nat.add_mod, hA4, hC4, hBp_even] at this
      omega
    have hnot2 : ¬ (A % 2 = 0 ∧ C % 2 = 0) := by
      rintro ⟨h1, h2⟩
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨2, Nat.prime_two, Nat.dvd_of_mod_eq_zero h1, Nat.dvd_of_mod_eq_zero h2⟩) hcop
    omega
  have hdiff : (C - A) * (C + A) * (C ^ 2 + A ^ 2) = B ^ p := by
    zify [hAC.le]
    have heqZ : (A : ℤ) ^ 4 + (B : ℤ) ^ p = (C : ℤ) ^ 4 := by exact_mod_cast heq
    linarith
  have hM_mod : (C ^ 2 + A ^ 2) % 4 = 2 := by
    have hA2 : A ^ 2 % 4 = 1 := by
      rw [Nat.pow_mod]; rcases (show A % 4 = 1 ∨ A % 4 = 3 by omega) with h | h <;> simp [h]
    have hC2 : C ^ 2 % 4 = 1 := by
      rw [Nat.pow_mod]; rcases (show C % 4 = 1 ∨ C % 4 = 3 by omega) with h | h <;> simp [h]
    rw [Nat.add_mod, hC2, hA2]
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ, M = (C ^ 2 + A ^ 2) / 2 := ⟨_, rfl⟩
  have hM_eq : C ^ 2 + A ^ 2 = 2 * M := by omega
  have hM_odd : M % 2 = 1 := by omega
  obtain ⟨k, B₀, hB₀_odd, hB_eq⟩ := exists_two_pow_mul_odd hB
  have hk1 : 1 ≤ k := by
    by_contra hk
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, one_mul] at hB_eq
    omega
  have hD_cases : ∃ D₁ D₂ : ℕ,
      D₁ * D₂ = (C - A) * (C + A) ∧ D₁ ^ 2 + D₂ ^ 2 = 2 * (C ^ 2 + A ^ 2) ∧
      D₁ % 4 = 2 ∧ D₂ % 4 = 0 ∧ 0 < D₁ ∧ 0 < D₂ ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ D₁ → q ∣ D₂ → False) := by
    have hsum4 : ((C - A) + (C + A)) % 4 = 2 := by omega
    have hboth2 : (C - A) % 2 = 0 ∧ (C + A) % 2 = 0 := by omega
    have hsq_id : (C - A) ^ 2 + (C + A) ^ 2 = 2 * (C ^ 2 + A ^ 2) := by zify [hAC.le]; ring
    have hnoq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ C - A → q ∣ C + A → False := by
      intro q hq hq2 hq1 hq2'
      have h2C : q ∣ 2 * C := by
        have : 2 * C = (C - A) + (C + A) := by omega
        rw [this]; exact dvd_add hq1 hq2'
      have h2A : q ∣ 2 * A := by
        have : 2 * A = (C + A) - (C - A) := by omega
        rw [this]; exact Nat.dvd_sub hq2' hq1
      have hqC : q ∣ C := (hq.dvd_mul.mp h2C).resolve_left (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
      have hqA : q ∣ A := (hq.dvd_mul.mp h2A).resolve_left (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqA, hqC⟩) hcop
    by_cases h1 : (C - A) % 4 = 2
    · exact ⟨C - A, C + A, rfl, hsq_id, h1, by omega, by omega, by omega, hnoq⟩
    · exact ⟨C + A, C - A, Nat.mul_comm _ _, by linarith, by omega, by omega, by omega, by omega,
        fun q hq hq2 ha hb => hnoq q hq hq2 hb ha⟩
  obtain ⟨D₁, D₂, hDmul, hDsq, hD₁4, hD₂4, hD₁pos, hD₂pos, hDnoq⟩ := hD_cases
  obtain ⟨X, hX_def⟩ : ∃ X : ℕ, X = D₁ / 2 := ⟨_, rfl⟩
  have hD₁_eq : D₁ = 2 * X := by omega
  have hX_odd : X % 2 = 1 := by omega
  obtain ⟨e, Y, hY_odd, hD₂_eq⟩ := exists_two_pow_mul_odd hD₂pos.ne'
  have hprod_eq : 2 ^ (e + 2) * (X * Y * M) = 2 ^ (p * k) * B₀ ^ p := by
    have h1 : D₁ * D₂ * (C ^ 2 + A ^ 2) = B ^ p := by rw [hDmul, hdiff]
    rw [hD₁_eq, hD₂_eq, hM_eq, hB_eq, mul_pow, ← pow_mul, Nat.mul_comm k p] at h1
    calc 2 ^ (e + 2) * (X * Y * M) = 2 * X * (2 ^ e * Y) * (2 * M) := by
          rw [pow_add]; ring
    _ = 2 ^ (p * k) * B₀ ^ p := h1
  have hXYM_odd : (X * Y * M) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.mul_mod X Y, hX_odd, hY_odd, hM_odd]
  have hB₀p_odd : B₀ ^ p % 2 = 1 := by
    rw [Nat.pow_mod, hB₀_odd]; simp
  have he_eq : e + 2 = p * k := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hne1 : X * Y * M ≠ 0 := by omega
    have hne2 : B₀ ^ p ≠ 0 := by omega
    have hv1 : padicValNat 2 (2 ^ (e + 2) * (X * Y * M)) = e + 2 := by
      rw [padicValNat.mul (by positivity) hne1, padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun h => by omega), add_zero]
    have hv2 : padicValNat 2 (2 ^ (p * k) * B₀ ^ p) = p * k := by
      rw [padicValNat.mul (by positivity) hne2, padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun h => by omega), add_zero]
    rw [← hv1, hprod_eq, hv2]
  have hXYM_eq : X * Y * M = B₀ ^ p := by
    rw [he_eq] at hprod_eq
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (p * k)) hprod_eq
  have hcopXY : X.Coprime Y := by
    apply Nat.coprime_of_dvd
    intro q hq hqX hqY
    have hq2 : q ≠ 2 := by intro h2; subst h2; omega
    exact hDnoq q hq hq2 (by rw [hD₁_eq]; exact dvd_mul_of_dvd_right hqX 2)
      (by rw [hD₂_eq]; exact dvd_mul_of_dvd_right hqY _)
  have hcopXM : X.Coprime M := by
    apply Nat.coprime_of_dvd
    intro q hq hqX hqM
    have hq2 : q ≠ 2 := by intro h2; subst h2; omega
    have hqD1 : q ∣ D₁ := by rw [hD₁_eq]; exact dvd_mul_of_dvd_right hqX 2
    have hqD2sq : q ∣ D₂ ^ 2 := by
      have : q ∣ D₁ ^ 2 + D₂ ^ 2 := by
        rw [hDsq, hM_eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hqM 2) 2
      exact (Nat.dvd_add_right (dvd_pow hqD1 (by decide))).mp this
    exact hDnoq q hq hq2 hqD1 (hq.dvd_of_dvd_pow hqD2sq)
  have hcopYM : Y.Coprime M := by
    apply Nat.coprime_of_dvd
    intro q hq hqY hqM
    have hq2 : q ≠ 2 := by intro h2; subst h2; omega
    have hqD2 : q ∣ D₂ := by rw [hD₂_eq]; exact dvd_mul_of_dvd_right hqY _
    have hqD1sq : q ∣ D₁ ^ 2 := by
      have : q ∣ D₁ ^ 2 + D₂ ^ 2 := by
        rw [hDsq, hM_eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hqM 2) 2
      exact (Nat.dvd_add_left (dvd_pow hqD2 (by decide))).mp this
    exact hDnoq q hq hq2 (hq.dvd_of_dvd_pow hqD1sq) hqD2
  obtain ⟨m, w, hm, hw⟩ := exists_pow_of_mul_eq_pow_nat (hcopXM.mul_left hcopYM) hXYM_eq
  obtain ⟨u, v, hu, hv⟩ := exists_pow_of_mul_eq_pow_nat hcopXY hm
  have hu_odd : u % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
    · exfalso; have : u ^ p % 2 = 0 := by rw [Nat.pow_mod, h0, zero_pow (by omega)]; rfl
      omega
    · exact h1
  have hv_odd : v % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
    · exfalso; have : v ^ p % 2 = 0 := by rw [Nat.pow_mod, h0, zero_pow (by omega)]; rfl
      omega
    · exact h1
  have hw_odd : w % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one w with h0 | h1
    · exfalso; have : w ^ p % 2 = 0 := by rw [Nat.pow_mod, h0, zero_pow (by omega)]; rfl
      omega
    · exact h1
  have hu0 : 0 < u := by omega
  have hv0 : 0 < v := by omega
  have hw0 : 0 < w := by omega
  have hcop_uv : u.Coprime v := by
    have : (u ^ p).Coprime (v ^ p) := by rwa [← hu, ← hv]
    exact (Nat.coprime_pow_left_iff (by omega) u (v ^ p)).mp this |>
      (Nat.coprime_pow_right_iff (by omega) u v).mp
  have hqw : ∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1 := by
    intro q hq hqw
    have hq2 : q ≠ 2 := by intro h2; subst h2; omega
    have hqdvd : q ∣ C ^ 2 + A ^ 2 := by
      rw [hM_eq, hw]; exact dvd_mul_of_dvd_right (dvd_pow hqw (by omega)) 2
    exact prime_mod_four_of_dvd_sq_add_sq hcop hq hq2 hqdvd
  have hident : (u ^ 2) ^ p + 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p = w ^ p := by
    have hpk3 : 3 ≤ p * k := by
      calc 3 ≤ p := by omega
      _ = p * 1 := (Nat.mul_one p).symm
      _ ≤ p * k := Nat.mul_le_mul_left p hk1
    have h2pk : 2 * p * k = 2 * (p * k) := by ring
    have h2e : 2 * e = 2 + (2 * p * k - 6) := by omega
    have h4 : 4 * ((u ^ 2) ^ p + 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p) = 4 * w ^ p := by
      have hu2p : (u ^ 2) ^ p = (u ^ p) ^ 2 := by rw [← pow_mul, Nat.mul_comm 2 p, pow_mul]
      have hv2p : (v ^ 2) ^ p = (v ^ p) ^ 2 := by rw [← pow_mul, Nat.mul_comm 2 p, pow_mul]
      rw [hu2p, hv2p, ← hu, ← hv, ← hw]
      have h4e : 4 * 2 ^ (2 * p * k - 6) = (2 ^ e) ^ 2 := by
        rw [← pow_mul, Nat.mul_comm e 2, h2e, pow_add]; norm_num
      calc 4 * (X ^ 2 + 2 ^ (2 * p * k - 6) * Y ^ 2)
          = (2 * X) ^ 2 + (4 * 2 ^ (2 * p * k - 6)) * Y ^ 2 := by ring
      _ = (2 * X) ^ 2 + (2 ^ e * Y) ^ 2 := by rw [h4e]; ring
      _ = D₁ ^ 2 + D₂ ^ 2 := by rw [hD₁_eq, hD₂_eq]
      _ = 2 * (C ^ 2 + A ^ 2) := hDsq
      _ = 4 * M := by rw [hM_eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h4
  exact ⟨u, v, w, k, hk1, hu0, hv0, hw0, hu_odd, hv_odd, hw_odd, hcop_uv, hqw, hident⟩

/-- Odd-`B` Darmon-Merel / Ribet branch for primes `p ≥ 5`. -/
def H1 : Prop := ∀ {p u v w : ℕ}, p.Prime → 5 ≤ p → 0 < u → u < v → 0 < w →
  u % 2 = 1 → v % 2 = 1 → w % 2 = 1 → u.Coprime v →
  (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
  (u ^ 2) ^ p + (v ^ 2) ^ p ≠ 2 * w ^ p

/-- Even-`B` Darmon-Merel / Ribet branch for primes `p ≥ 5`. -/
def H2 : Prop := ∀ {p u v w k : ℕ}, p.Prime → 5 ≤ p → 1 ≤ k → 0 < u → 0 < v → 0 < w →
  u % 2 = 1 → v % 2 = 1 → w % 2 = 1 → u.Coprime v →
  w % 8 = 1 → (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
  (u ^ 2) ^ p + 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p ≠ w ^ p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 A B C p hA hB hC hp hpp heq
  by_cases hcop : A.Coprime C
  · exfalso
    rcases Nat.mod_two_eq_zero_or_one B with hBeven | hBodd
    · obtain ⟨u, v, w, k, hk1, hu0, hv0, hw0, hu_odd, hv_odd, hw_odd, hcop_uv, hqw, hident⟩ :=
        even_B_branch hA hB hC hp hpp hcop heq hBeven
      by_cases hp3 : p = 3
      · subst hp3
        have hflt : (u ^ 2) ^ 3 + (2 ^ (2 * k - 2) * v ^ 2) ^ 3 = w ^ 3 := by
          have hexp : 2 * 3 * k - 6 = (2 * k - 2) * 3 := by omega
          rw [mul_pow, ← pow_mul 2, ← hexp]
          exact hident
        exact fermatLastTheoremThree (a := u ^ 2) (b := 2 ^ (2 * k - 2) * v ^ 2) (c := w)
          (by positivity) (by positivity) hw0.ne' hflt
      · have hp5 : 5 ≤ p := by
          have hne4 : p ≠ 4 := fun h => by rw [h] at hpp; exact (by decide : ¬ Nat.Prime 4) hpp
          omega
        have hw8 : w % 8 = 1 := by
          have hge10 : 10 ≤ 2 * p * k := by nlinarith
          have hge4 : 4 ≤ 2 * p * k - 6 := by omega
          have h8dvd : 8 ∣ 2 ^ (2 * p * k - 6) := by
            have : 3 ≤ 2 * p * k - 6 := by omega
            exact dvd_trans (by decide : 8 ∣ 2 ^ 3) (Nat.pow_dvd_pow 2 this)
          have hu2_8 : u ^ 2 % 8 = 1 := by
            rw [Nat.pow_mod]
            rcases (show u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 by omega) with
              h | h | h | h <;> simp [h]
          have hwp8 : w ^ p % 8 = 1 := by
            rw [← hident, Nat.add_mod, Nat.pow_mod (u ^ 2), hu2_8, one_pow,
              Nat.mul_mod, Nat.mod_eq_zero_of_dvd h8dvd]
            simp
          have hw2_8 : w ^ 2 % 8 = 1 := by
            rw [Nat.pow_mod]
            rcases (show w % 8 = 1 ∨ w % 8 = 3 ∨ w % 8 = 5 ∨ w % 8 = 7 by omega) with
              h | h | h | h <;> simp [h]
          have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
          have hwp_w : w ^ p % 8 = w % 8 := by
            have : w ^ p = (w ^ 2) ^ (p / 2) * w := by
              rw [← pow_mul, ← pow_succ, show 2 * (p / 2) + 1 = p by omega]
            rw [this, Nat.mul_mod, Nat.pow_mod (w ^ 2), hw2_8, one_pow]
            simp
          omega
        exact h2 hpp hp5 hk1 hu0 hv0 hw0 hu_odd hv_odd hw_odd hcop_uv hw8 hqw hident
    · obtain ⟨u, v, w, hu0, huv, hw0, hu_odd, hv_odd, hw_odd, hcop_uv, hqw, hident⟩ :=
        odd_B_branch hA hC hp hpp hcop heq hBodd
      by_cases hp3 : p = 3
      · subst hp3
        have hcopZ : IsCoprime ((u ^ 2 : ℕ) : ℤ) ((v ^ 2 : ℕ) : ℤ) := by
          exact_mod_cast (hcop_uv.pow_left 2).pow_right 2 |>.isCoprime
        have hu2_odd : ((u ^ 2 : ℕ) : ℤ) % 2 = 1 := by
          exact_mod_cast (show u ^ 2 % 2 = 1 by rw [Nat.pow_mod, hu_odd])
        have hv2_odd : ((v ^ 2 : ℕ) : ℤ) % 2 = 1 := by
          exact_mod_cast (show v ^ 2 % 2 = 1 by rw [Nat.pow_mod, hv_odd])
        have hneZ : ((u ^ 2 : ℕ) : ℤ) ≠ ((v ^ 2 : ℕ) : ℤ) := by
          have : u ^ 2 < v ^ 2 := Nat.pow_lt_pow_left huv (by decide)
          omega
        have hnenZ : ((u ^ 2 : ℕ) : ℤ) ≠ -((v ^ 2 : ℕ) : ℤ) := by
          have : 0 < u ^ 2 := Nat.pow_pos hu0
          have : 0 < v ^ 2 := Nat.pow_pos (by omega : 0 < v)
          omega
        have hidentZ : ((u ^ 2 : ℕ) : ℤ) ^ 3 + ((v ^ 2 : ℕ) : ℤ) ^ 3 = 2 * (w : ℤ) ^ 3 := by
          exact_mod_cast hident
        exact no_cube_sum_eq_two_cube (w : ℤ).natAbs ((u ^ 2 : ℕ) : ℤ) ((v ^ 2 : ℕ) : ℤ) (w : ℤ)
          rfl hcopZ hu2_odd hv2_odd hneZ hnenZ hidentZ
      · have hp5 : 5 ≤ p := by
          have hne4 : p ≠ 4 := fun h => by rw [h] at hpp; exact (by decide : ¬ Nat.Prime 4) hpp
          omega
        exact h1 hpp hp5 hu0 huv hw0 hu_odd hv_odd hw_odd hcop_uv hqw hident
  · have hg : Nat.gcd A C ≠ 1 := hcop
    let r := (Nat.gcd A C).minFac
    have hr : r.Prime := Nat.minFac_prime hg
    have hrA : r ∣ A := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left A C)
    have hrC : r ∣ C := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right A C)
    have hrB : r ∣ B := by
      apply hr.dvd_of_dvd_pow (n := p)
      have h1 : r ∣ A ^ 4 := dvd_pow hrA (by decide)
      have h2 : r ∣ A ^ 4 + B ^ p := by rw [heq]; exact dvd_pow hrC (by decide)
      exact (Nat.dvd_add_right h1).mp h2
    exact ⟨r, hr, hrA, hrB, hrC⟩

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1
