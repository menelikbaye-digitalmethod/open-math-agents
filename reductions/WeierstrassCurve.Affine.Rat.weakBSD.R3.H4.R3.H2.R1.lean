import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H2
-- Credit: @LiJiaHua1024

/-!
Reduces modularity of every elliptic curve `E` over `ℚ` (agreement of Fourier coefficients with
`E.LFunction` at every `n ≥ 1`) to two independent statements:

1. `H1`: multiplicativity of `E.LFunction` (`E.LFunction 1 = 1` and coprime multiplicativity).
2. `H2`: existence of a positive level `N` and a normalized, multiplicative weight-2 cusp form
   on `Γ₀(N)` whose width-one `q`-expansion agrees with `E.LFunction` on all prime powers `p ^ k`
   (`p` prime, `1 ≤ k`).

In `main`, `Nat.recOnPrimeCoprime` lifts agreement at `1` and all prime powers to every `n ≥ 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R1

/-- Multiplicativity of the elliptic L-function coefficients on coprime positive integers. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.LFunction 1 = 1 ∧
    ∀ m n : ℕ, m.Coprime n → E.LFunction (m * n) = E.LFunction m * E.LFunction n

/-- Existence of a normalized, multiplicative weight-2 cusp form on `Γ₀(N)` matching `E.LFunction`
on all prime powers. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m *
              (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

lemma eq_of_multiplicative_of_prime_pow {c g : ℕ → ℂ}
    (hc1 : c 1 = 1) (hg1 : g 1 = 1)
    (hcmul : ∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n)
    (hgmul : ∀ m n : ℕ, m.Coprime n → g (m * n) = g m * g n)
    (hpow : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → c (p ^ k) = g (p ^ k)) :
    ∀ n : ℕ, 1 ≤ n → c n = g n := by
  intro n hn
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    cases k with
    | zero => simpa using hc1.trans hg1.symm
    | succ k => exact hpow p hp (k + 1) (Nat.succ_pos k)
  | coprime a b ha hb hcop iha ihb =>
    rw [hcmul a b hcop, hgmul a b hcop, iha (by omega), ihb (by omega)]

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3.H2 := by
  intro hL hmod E hE
  obtain ⟨hL1, hLmul⟩ := hL E
  obtain ⟨N, hN, f, hf1, hfmul, hfpow⟩ := hmod E
  refine ⟨N, hN, f, ?_⟩
  exact eq_of_multiplicative_of_prime_pow
    (c := fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n)
    (g := fun n : ℕ ↦ (E.LFunction n : ℂ))
    hf1
    (by simp [hL1])
    hfmul
    (fun m n hcop ↦ by simp [hLmul m n hcop])
    hfpow

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R1
