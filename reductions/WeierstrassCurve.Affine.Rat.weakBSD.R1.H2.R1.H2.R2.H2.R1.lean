import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2
-- Credit: @scott-cmd11

/-!
Splits the non-existence of infinitely 2-divisible nonzero 2-torsion classes in `E.tateShafarevich`
into three distinct arithmetic inputs:
1. `H1`: existence of a meromorphic continuation `L` of the Hasse–Weil L-function of `E / ℚ`.
2. `H2`: Gross–Zagier–Kolyvagin finiteness of `E.tateShafarevich` when `meromorphicOrderAt L 1 ∈ {0, 1}`.
3. `H3`: bounded 2-height in `E.tateShafarevich[2]` when `meromorphicOrderAt L 1 ∉ {0, 1}`.

The bridge lemma `no_inf_two_div_of_finite` proves unconditionally via Lagrange's theorem that no
nonzero 2-torsion element of a finite `AddCommGroup` is divisible by all powers of `2`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1

private theorem no_inf_two_div_of_finite {A : Type*} [AddCommGroup A] [Finite A] :
    ¬ ∃ x : A, x ≠ 0 ∧ 2 • x = 0 ∧ ∀ n : ℕ, ∃ y : A, 2 ^ n • y = x := by
  rintro ⟨x, hx0, hx2, hdiv⟩
  let N := Nat.card A
  obtain ⟨y, hy⟩ := hdiv N
  have hzero : 2 ^ (N + 1) • y = 0 := by
    rw [pow_succ', mul_smul, hy, hx2]
  have hord : addOrderOf y = 2 ^ (N + 1) := by
    refine addOrderOf_eq_of_nsmul_and_div_prime_nsmul (by positivity) hzero ?_
    intro p hp hd
    have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
    rw [hp2, pow_succ, Nat.mul_div_cancel _ (by decide), hy]
    exact hx0
  have hdvd : 2 ^ (N + 1) ∣ N := hord ▸ addOrderOf_dvd_natCard y
  have hpos : 0 < N := Nat.card_pos
  have hle : 2 ^ (N + 1) ≤ N := Nat.le_of_dvd hpos hdvd
  have hlt : N < 2 ^ N := Nat.lt_two_pow_self
  have hpow : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ N)
  omega

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1) →
    Finite E.tateShafarevich

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ 0 →
    meromorphicOrderAt L 1 ≠ 1 →
    ∀ x : E.tateShafarevich, x ≠ 0 → 2 • x = 0 →
      ∃ n : ℕ, ∀ y : E.tateShafarevich, 2 ^ n • y ≠ x

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 E hE
  obtain ⟨L, hL⟩ := h1 E
  by_cases hlow : meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1
  · have : Finite E.tateShafarevich := h2 E L hL hlow
    exact no_inf_two_div_of_finite
  · push_neg at hlow
    rintro ⟨x, hx0, hx2, hdiv⟩
    obtain ⟨n, hn⟩ := h3 E L hL hlow.1 hlow.2 x hx0 hx2
    obtain ⟨y, hy⟩ := hdiv n
    exact hn y hy

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1
