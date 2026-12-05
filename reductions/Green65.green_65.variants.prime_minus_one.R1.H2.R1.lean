import OMAReductions.R_Green65_green_65_variants_prime_minus_one_R1

-- Reduction Green65.green_65.variants.prime_minus_one.R1.H2.R1 of step Green65.green_65.variants.prime_minus_one.R1.H2
-- Credit: @0jz

/-!
Split of Green's Theorem 2.2 (B. Green, On Sarkozy's theorem for shifted primes, arXiv:2206.08001,
J. Amer. Math. Soc. 37 (2024)) along Section 15 of the paper. Both hypotheses may assume the
conclusion of Proposition 12.1 (the hypothesis of the target, proved as step R1.H1).

Notation (paper, Definitions 4.1-4.4 and (3.3)), written out inline below for T > 0, m : ℕ:
* e(t) = exp(2 pi i t), c_q(m) = sum over a in (Z/qZ)^* of e(am/q) (Ramanujan sum).
* Lambda_T(m) = sum_{q <= T} mu(q)/phi(q) c_q(m).
* For a primitive character chi mod q, tau(chi) = sum_a chi(a) e(a/q),
  c_chi(b,r) = phi(r)^-1 chi(b) mu(r/q) conj(chi(r/q)) conj(tau(chi)) for q | r, and
  F_{chi,T}(m) = sum_{q | r, r/q <= T} sum_{b in (Z/rZ)^*} c_chi(b,r) e(bm/r).
* Xi_T = the zeros rho of L(s, chi), chi primitive of conductor q <= T, with Re rho >= 1 - 1/48 and
  |Im rho| <= T, counted with multiplicity (analytic order).
* Lambda_sharp(m) = Lambda_T(m) - sum_{rho in Xi_T} m^(rho - 1) F_{chi_rho,T}(m)   (= Lambda_{#,T,1/48}).
In the hypotheses, `Λs` is the real part of Lambda_sharp (it is real-valued, Lemma 4.5), `φ` is a real
trigonometric polynomial with coefficient l1-norm at most the stated bound, and `w` is the weight of
Proposition 12.1.

* H1 is Green's Proposition 15.3 ((15.10), (15.11)) for Psi'(n) = Lambda_sharp(n+1) phi(n) w(n) with
  phi = Lambda_{T^c1}(n-1) H_{T^c1}(n) D_{T^c2}(n) E(n), where T = N^tau0 comes from Proposition 7.7
  (c <= tau0 <= 1/120), and where ||phi^||_1 <= T^(2c1+c2+o(1)) <= T^(1/40) by (15.6). Exponents:
  c2/6 = 1/60000 and 2c3 = 1/500000 (c_i = 100^-i). This is Sections 7-11, 13-14 and 15.3-15.6.
* H2 is Green's Lemma 15.2 for an arbitrary trigonometric polynomial phi: the cost of replacing
  Lambda' (log p on primes) by Lambda_sharp. Its proof is Proposition 4.6 (Sections 4-6, with
  the zero-density input of Section 5) plus the decomposition w = w0 + w1 of Proposition 12.1 (6).
  Note: the paper's proof of Lemma 15.2 uses 0 <= w0 <= w pointwise for n <= N^(1/2); that is not
  part of Prop 12.1 (6). Instead bound the range n <= N^(1/2) first with the explicit w (sum of w(n)
  over n <= N^(1/2) is << N^(3/4)), and decompose w only for n > N^(1/2).
`main` transfers from Lambda_sharp to Lambda' and rescales Psi by T^(1/500000), which turns the
N-dependent exponents (T = N^tau0, tau0 varying with N) into fixed kappa, kappa'.
-/

namespace OMA.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1

open Real Finset Filter
open scoped FourierTransform ComplexConjugate Nat ArithmeticFunction.Moebius

/- Both hypotheses take as premise the part of Proposition 12.1 (step R1.H1) that their proofs use.
`𝐞 x = exp(2 pi i x)`, `μ` = Moebius, `φ` = Euler totient, `Λs` = Re Lambda_sharp (see above). -/

-- Green, Proposition 15.3 (with Proposition 7.7 choosing T), assuming Prop 12.1 (1)-(5).
def H1 : Prop := (∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
  let M : ℝ := N
  let Y := M / (2 * log M)
  let w : ℕ → ℝ := fun n => exp (-(n / Y)) / √(n / Y)
  let e : ℝ → ℂ := fun t => Complex.exp (2 * π * Complex.I * t)
  let S := Icc 1 N
  let R := C * M ^ (11 / 12 : ℝ)
  M / log M ≤ C * ∑ n ∈ S, w n ∧
  ∀ σ γ η : ℝ, 0 ≤ σ → σ ≤ 1 / 48 → |γ| ≤ M ^ (1 / 8 : ℝ) →
    let F : ℂ := ∑ n ∈ S, (n : ℂ) ^ (⟨-σ, γ⟩ : ℂ) * w n * e (η * n)
    let K := ∑ n ∈ S, w n * cos (2 * π * η * n)
    ∑ n ∈ S, (n : ℝ) ^ (-σ) * w n ≤ C * M ^ (1 - σ) ∧
    (M ^ (-(1 / 2) : ℝ) < |η - round η| → ‖F‖ ≤ R) ∧
    ‖F‖ ≤ 11 * M ^ (-σ / 4) * K + R ∧
    (γ = 0 → F.re ≤ M ^ (-σ / 4) * K + R)) →
  ∃ c : ℝ, 0 < c ∧ ∀ ε > (0 : ℝ), ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
    ∃ T : ℝ, (N : ℝ) ^ c ≤ T ∧ T ≤ (N : ℝ) ^ (1 / 120 : ℝ) ∧
    ∃ s : Finset ℝ, ∃ b : ℝ → ℂ, ∑ α ∈ s, ‖b α‖ ≤ T ^ (1 / 40 : ℝ) ∧
    ∀ Λs f w : ℕ → ℝ,
      (∀ m : ℕ, Λs m = ((∑ q ∈ Icc 1 ⌊T⌋₊, (μ q / φ q : ℂ) * ∑ a ∈ range q with a.Coprime q, (𝐞 (a * m / q) : ℂ)) -
        ∑ q ∈ range ⌊T⌋₊, ∑ᶠ χ ∈ {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive},
          ∑ᶠ ρ ∈ {ρ | χ.LFunction ρ = 0 ∧ 47 / 48 ≤ ρ.re ∧ |ρ.im| ≤ T},
            (analyticOrderAt χ.LFunction ρ).toNat * (m : ℂ) ^ (ρ - 1) *
            ∑ r ∈ Icc 1 ((q + 1) * ⌊T⌋₊) with q + 1 ∣ r, ∑ b ∈ range r with b.Coprime r,
              χ b * μ (r / (q + 1)) * conj (χ (r / (q + 1) : ℕ)) *
              conj (∑ a ∈ range (q + 1), χ a * (𝐞 (a / (q + 1)) : ℂ)) * 𝐞 (b * m / r) / φ r).re) →
      (∀ n : ℕ, f n = (∑ α ∈ s, b α * (𝐞 (α * n) : ℂ)).re) →
      (∀ n : ℕ, w n = exp (-(2 * n * log N / N)) / √(2 * n * log N / N)) →
      (∀ θ : ℝ, -(D * (N : ℝ) ^ (1 + ε) * T ^ (-(1 / 60000) : ℝ)) ≤
        ∑ n ∈ Icc 1 N, Λs (n + 1) * f n * w n * cos (2 * π * n * θ)) ∧
      (N : ℝ) ^ (1 - ε) * T ^ (-(1 / 500000) : ℝ) ≤ D * ∑ n ∈ Icc 1 N, Λs (n + 1) * f n * w n

-- Green, Lemma 15.2 (via Proposition 4.6) for any trigonometric polynomial f, assuming
-- Prop 12.1 (6).
def H2 : Prop := (∃ C : ℝ, ∀ ε > (0 : ℝ), ∃ D : ℝ, ∀ᶠ N : ℕ in atTop,
  let M : ℝ := N
  let Y := M / (2 * log M)
  let w : ℕ → ℝ := fun n => exp (-(n / Y)) / √(n / Y)
  let e : ℝ → ℂ := fun t => Complex.exp (2 * π * Complex.I * t)
  let S := Icc 1 N
  ∀ X : ℝ, 1 ≤ X → X ≤ M → ∃ v : ℕ → ℝ, ∃ a : ℝ → ℂ, MeasureTheory.Integrable a ∧
    ∑ n ∈ S, |v n| ≤ C * M / X ∧ ∫ ξ, ‖a ξ‖ ≤ D * M ^ ε * X ∧
    ∀ n ∈ S, ((w n - v n : ℝ) : ℂ) = ∫ ξ, a ξ * e (ξ * n / Y)) →
  ∀ ε > (0 : ℝ), ∃ D : ℝ, ∀ᶠ N : ℕ in atTop,
    ∀ T : ℝ, 1 ≤ T → T ≤ (N : ℝ) ^ (1 / 120 : ℝ) →
    ∀ s : Finset ℝ, ∀ b : ℝ → ℂ, ∀ Λs f w : ℕ → ℝ,
      (∀ m : ℕ, Λs m = ((∑ q ∈ Icc 1 ⌊T⌋₊, (μ q / φ q : ℂ) * ∑ a ∈ range q with a.Coprime q, (𝐞 (a * m / q) : ℂ)) -
        ∑ q ∈ range ⌊T⌋₊, ∑ᶠ χ ∈ {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive},
          ∑ᶠ ρ ∈ {ρ | χ.LFunction ρ = 0 ∧ 47 / 48 ≤ ρ.re ∧ |ρ.im| ≤ T},
            (analyticOrderAt χ.LFunction ρ).toNat * (m : ℂ) ^ (ρ - 1) *
            ∑ r ∈ Icc 1 ((q + 1) * ⌊T⌋₊) with q + 1 ∣ r, ∑ b ∈ range r with b.Coprime r,
              χ b * μ (r / (q + 1)) * conj (χ (r / (q + 1) : ℕ)) *
              conj (∑ a ∈ range (q + 1), χ a * (𝐞 (a / (q + 1)) : ℂ)) * 𝐞 (b * m / r) / φ r).re) →
      (∀ n : ℕ, f n = (∑ α ∈ s, b α * (𝐞 (α * n) : ℂ)).re) →
      (∀ n : ℕ, w n = exp (-(2 * n * log N / N)) / √(2 * n * log N / N)) →
      ∀ θ : ℝ, |∑ n ∈ Icc 1 N, ((if (n + 1).Prime then log ((n + 1 : ℕ) : ℝ) else 0) - Λs (n + 1)) *
          f n * w n * cos (2 * π * n * θ)| ≤
        D * (N : ℝ) ^ (1 + ε) * T ^ (-(1 / 12) : ℝ) * ∑ α ∈ s, ‖b α‖

/-- Pure exponent bookkeeping: from the two estimates for one N, build Ψ. -/
lemma assemble (N : ℕ) (c T DA DB B : ℝ) (Λs f w : ℕ → ℝ)
    (hN : 1 ≤ N) (hc : 0 < c) (hT1 : (N : ℝ) ^ c ≤ T) (hB0 : 0 ≤ B) (hB : B ≤ T ^ (1 / 40 : ℝ))
    (hDA : 0 < DA)
    (hcos : ∀ θ : ℝ, -(DA * (N : ℝ) ^ (1 + c * (11 / 750000) / 8) * T ^ (-(1 / 60000) : ℝ)) ≤
        ∑ n ∈ Icc 1 N, Λs (n + 1) * f n * w n * cos (2 * π * n * θ))
    (hmass : (N : ℝ) ^ (1 - c * (11 / 750000) / 8) * T ^ (-(1 / 500000) : ℝ) ≤
        DA * ∑ n ∈ Icc 1 N, Λs (n + 1) * f n * w n)
    (herr : ∀ θ : ℝ, |∑ n ∈ Icc 1 N,
        ((if (n + 1).Prime then log ((n + 1 : ℕ) : ℝ) else 0) - Λs (n + 1)) *
          f n * w n * cos (2 * π * n * θ)| ≤
        DB * (N : ℝ) ^ (1 + c * (11 / 750000) / 8) * T ^ (-(1 / 12) : ℝ) * B)
    (h1 : (|DA| + |DB| + 1) * (N : ℝ) ^ (-(3 * (c * (11 / 750000)) / 8)) ≤ 1)
    (h2 : 1 + |DB| * (N : ℝ) ^ (-(5 * (c * (11 / 750000)) / 8)) ≤
        (N : ℝ) ^ (c * (11 / 750000) / 8) / DA) :
    ∃ Ψ : ℕ → ℝ,
      (∀ n ∈ Icc 1 N, Ψ n ≠ 0 → (n + 1).Prime) ∧
      (∀ θ : ℝ, -(N : ℝ) ^ (1 - c * (11 / 750000) / 2) ≤
        ∑ n ∈ Icc 1 N, Ψ n * cos (2 * π * n * θ)) ∧
      (N : ℝ) ^ (1 - c * (11 / 750000) / 4) ≤ ∑ n ∈ Icc 1 N, Ψ n := by
  set k := c * (11 / 750000) with hk
  have hk0 : 0 < k := by positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT0 : 0 < T := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos c) hT1
  set Λ' : ℕ → ℝ := fun n => if (n + 1).Prime then log ((n + 1 : ℕ) : ℝ) else 0 with hΛ'
  set L : ℝ := T ^ (1 / 500000 : ℝ) with hL
  have hL0 : 0 < L := Real.rpow_pos_of_pos hT0 _
  -- T^x ≤ N^(c x) for x ≤ 0
  have hTpow : ∀ x : ℝ, x ≤ 0 → T ^ x ≤ (N : ℝ) ^ (c * x) := by
    intro x hx
    rw [Real.rpow_mul hNpos.le]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos c) hT1 hx
  -- the two decay factors
  have hdA : L * T ^ (-(1 / 60000) : ℝ) ≤ (N : ℝ) ^ (-k) := by
    rw [hL, ← Real.rpow_add hT0]
    refine (hTpow _ (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le hN1 ?_)
    rw [hk]; nlinarith
  have hdB : L * T ^ (-(1 / 12) : ℝ) * B ≤ (N : ℝ) ^ (-k) := by
    calc L * T ^ (-(1 / 12) : ℝ) * B ≤ L * T ^ (-(1 / 12) : ℝ) * T ^ (1 / 40 : ℝ) := by
          gcongr
      _ = T ^ ((1 / 500000 : ℝ) + (-(1 / 12)) + 1 / 40) := by
          rw [hL, Real.rpow_add hT0, Real.rpow_add hT0]
      _ ≤ (N : ℝ) ^ (c * ((1 / 500000 : ℝ) + (-(1 / 12)) + 1 / 40)) := hTpow _ (by norm_num)
      _ ≤ (N : ℝ) ^ (-k) := Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hk]; nlinarith)
  -- splitting the sum with Λ' into the Λs part and the error part
  have hsplit : ∀ θ : ℝ, ∑ n ∈ Icc 1 N, L * (Λ' n * f n * w n) * cos (2 * π * n * θ) =
      L * (∑ n ∈ Icc 1 N, Λs (n + 1) * f n * w n * cos (2 * π * n * θ) +
        ∑ n ∈ Icc 1 N, (Λ' n - Λs (n + 1)) * f n * w n * cos (2 * π * n * θ)) := by
    intro θ
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  have hNk : ∀ x y : ℝ, (N : ℝ) ^ x * (N : ℝ) ^ y = (N : ℝ) ^ (x + y) := fun x y =>
    (Real.rpow_add hNpos x y).symm
  have hNnn : ∀ x : ℝ, 0 ≤ (N : ℝ) ^ x := fun x => (Real.rpow_pos_of_pos hNpos x).le
  -- bound on the error term after scaling by L
  have herrL : ∀ θ : ℝ, |L * ∑ n ∈ Icc 1 N, (Λ' n - Λs (n + 1)) * f n * w n * cos (2 * π * n * θ)| ≤
      |DB| * (N : ℝ) ^ (1 - 7 * k / 8) := by
    intro θ
    rw [abs_mul, abs_of_pos hL0]
    have h := herr θ
    have hDBle : DB * (N : ℝ) ^ (1 + k / 8) * T ^ (-(1 / 12) : ℝ) * B ≤
        |DB| * (N : ℝ) ^ (1 + k / 8) * (T ^ (-(1 / 12) : ℝ) * B) := by
      have : 0 ≤ (N : ℝ) ^ (1 + k / 8) * (T ^ (-(1 / 12) : ℝ) * B) :=
        mul_nonneg (hNnn _) (mul_nonneg (Real.rpow_pos_of_pos hT0 _).le hB0)
      calc DB * (N : ℝ) ^ (1 + k / 8) * T ^ (-(1 / 12) : ℝ) * B
          = DB * ((N : ℝ) ^ (1 + k / 8) * (T ^ (-(1 / 12) : ℝ) * B)) := by ring
        _ ≤ |DB| * ((N : ℝ) ^ (1 + k / 8) * (T ^ (-(1 / 12) : ℝ) * B)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) this
        _ = |DB| * (N : ℝ) ^ (1 + k / 8) * (T ^ (-(1 / 12) : ℝ) * B) := by ring
    calc L * |∑ n ∈ Icc 1 N, (Λ' n - Λs (n + 1)) * f n * w n * cos (2 * π * n * θ)|
        ≤ L * (|DB| * (N : ℝ) ^ (1 + k / 8) * (T ^ (-(1 / 12) : ℝ) * B)) :=
          mul_le_mul_of_nonneg_left (h.trans hDBle) hL0.le
      _ = |DB| * (N : ℝ) ^ (1 + k / 8) * (L * T ^ (-(1 / 12) : ℝ) * B) := by ring
      _ ≤ |DB| * (N : ℝ) ^ (1 + k / 8) * (N : ℝ) ^ (-k) :=
          mul_le_mul_of_nonneg_left hdB (mul_nonneg (abs_nonneg _) (hNnn _))
      _ = |DB| * (N : ℝ) ^ (1 - 7 * k / 8) := by
          rw [mul_assoc, hNk]; congr 2; ring
  refine ⟨fun n => L * (Λ' n * f n * w n), ?_, ?_, ?_⟩
  · intro n _ hne
    by_contra hp
    apply hne
    simp [hΛ', hp]
  · intro θ
    rw [hsplit θ, mul_add]
    have hA : -(|DA| * (N : ℝ) ^ (1 - 7 * k / 8)) ≤
        L * ∑ n ∈ Icc 1 N, Λs (n + 1) * f n * w n * cos (2 * π * n * θ) := by
      have h := hcos θ
      have hstep : L * (DA * (N : ℝ) ^ (1 + k / 8) * T ^ (-(1 / 60000) : ℝ)) ≤
          |DA| * (N : ℝ) ^ (1 - 7 * k / 8) := by
        calc L * (DA * (N : ℝ) ^ (1 + k / 8) * T ^ (-(1 / 60000) : ℝ))
            = DA * (N : ℝ) ^ (1 + k / 8) * (L * T ^ (-(1 / 60000) : ℝ)) := by ring
          _ ≤ DA * (N : ℝ) ^ (1 + k / 8) * (N : ℝ) ^ (-k) :=
              mul_le_mul_of_nonneg_left hdA (mul_nonneg hDA.le (hNnn _))
          _ = DA * (N : ℝ) ^ (1 - 7 * k / 8) := by rw [mul_assoc, hNk]; congr 2; ring
          _ ≤ |DA| * (N : ℝ) ^ (1 - 7 * k / 8) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (hNnn _)
      nlinarith [mul_le_mul_of_nonneg_left h hL0.le]
    have hE := neg_abs_le (L * ∑ n ∈ Icc 1 N, (Λ' n - Λs (n + 1)) * f n * w n *
      cos (2 * π * n * θ))
    have hE' := herrL θ
    have hfin : (|DA| + |DB| + 1) * (N : ℝ) ^ (1 - 7 * k / 8) ≤ (N : ℝ) ^ (1 - k / 2) := by
      have : (N : ℝ) ^ (1 - 7 * k / 8) = (N : ℝ) ^ (-(3 * k / 8)) * (N : ℝ) ^ (1 - k / 2) := by
        rw [hNk]; congr 1; ring
      rw [this, ← mul_assoc]
      calc (|DA| + |DB| + 1) * (N : ℝ) ^ (-(3 * k / 8)) * (N : ℝ) ^ (1 - k / 2)
          ≤ 1 * (N : ℝ) ^ (1 - k / 2) := mul_le_mul_of_nonneg_right h1 (hNnn _)
        _ = (N : ℝ) ^ (1 - k / 2) := one_mul _
    nlinarith [hNnn (1 - 7 * k / 8)]
  · have h0 := hsplit 0
    simp only [mul_zero, Real.cos_zero, mul_one] at h0
    rw [h0, mul_add]
    have hM : (N : ℝ) ^ (1 - k / 8) / DA ≤ L * ∑ n ∈ Icc 1 N, Λs (n + 1) * f n * w n := by
      rw [div_le_iff₀ hDA]
      have hLT : L * T ^ (-(1 / 500000) : ℝ) = 1 := by
        rw [hL, ← Real.rpow_add hT0]; norm_num
      calc (N : ℝ) ^ (1 - k / 8) = L * ((N : ℝ) ^ (1 - k / 8) * T ^ (-(1 / 500000) : ℝ)) := by
            rw [mul_left_comm, hLT, mul_one]
        _ ≤ L * (DA * ∑ n ∈ Icc 1 N, Λs (n + 1) * f n * w n) :=
            mul_le_mul_of_nonneg_left hmass hL0.le
        _ = L * (∑ n ∈ Icc 1 N, Λs (n + 1) * f n * w n) * DA := by ring
    have hE := neg_abs_le (L * ∑ n ∈ Icc 1 N, (Λ' n - Λs (n + 1)) * f n * w n *
      cos (2 * π * n * 0))
    have hE' := herrL 0
    simp only [mul_zero, Real.cos_zero, mul_one] at hE hE'
    have hfin : (N : ℝ) ^ (1 - k / 4) ≤
        (N : ℝ) ^ (1 - k / 8) / DA - |DB| * (N : ℝ) ^ (1 - 7 * k / 8) := by
      have e1 : (N : ℝ) ^ (1 - k / 8) / DA = (N : ℝ) ^ (k / 8) / DA * (N : ℝ) ^ (1 - k / 4) := by
        rw [div_mul_eq_mul_div, hNk]; congr 2; ring
      have e2 : (N : ℝ) ^ (1 - 7 * k / 8) = (N : ℝ) ^ (-(5 * k / 8)) * (N : ℝ) ^ (1 - k / 4) := by
        rw [hNk]; congr 1; ring
      rw [e1, e2]
      nlinarith [mul_le_mul_of_nonneg_right h2 (hNnn (1 - k / 4))]
    linarith

/-- Instantiate two statements that share the same specifications of `Λs`, `f`, `w` with
variables (keeps elaboration of `main` cheap). -/
lemma combine {PΛ Pf Pw : (ℕ → ℝ) → Prop} {A B : (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → Prop}
    (hA : ∀ Λs f w, PΛ Λs → Pf f → Pw w → A Λs f w)
    (hB : ∀ Λs f w, PΛ Λs → Pf f → Pw w → B Λs f w)
    (hΛ : ∃ f, PΛ f) (hf : ∃ f, Pf f) (hw : ∃ f, Pw f) :
    ∃ Λs f w, A Λs f w ∧ B Λs f w := by
  obtain ⟨Λs, h1⟩ := hΛ
  obtain ⟨f, h2⟩ := hf
  obtain ⟨w, h3⟩ := hw
  exact ⟨Λs, f, w, hA _ _ _ h1 h2 h3, hB _ _ _ h1 h2 h3⟩

theorem main : H1 → H2 → OMA.R_Green65_green_65_variants_prime_minus_one_R1.H2 := by
  intro hA hB hH1
  have p1 := hA (by
    obtain ⟨C, hC⟩ := hH1
    obtain ⟨D, hD⟩ := hC 1 one_pos
    refine ⟨C, ?_⟩
    filter_upwards [hD] with N hN
    exact ⟨hN.1, hN.2.1⟩)
  obtain ⟨c, hc, hAc⟩ := p1
  set k := c * (11 / 750000) with hk
  have hk0 : 0 < k := by positivity
  obtain ⟨DA, hDA, hevA⟩ := hAc (k / 8) (by positivity)
  obtain ⟨DB, hevB⟩ := hB (by
    obtain ⟨C, hC⟩ := hH1
    refine ⟨C, fun ε hε => ?_⟩
    obtain ⟨D, hD⟩ := hC ε hε
    refine ⟨D, ?_⟩
    filter_upwards [hD] with N hN
    exact hN.2.2) (k / 8) (by positivity)
  refine ⟨k / 2, k / 4, by linarith, ?_⟩
  have hlim : ∀ x : ℝ, 0 < x → Tendsto (fun N : ℕ => (N : ℝ) ^ x) atTop atTop := fun x hx =>
    (tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop
  have hlim0 : ∀ x : ℝ, 0 < x → Tendsto (fun N : ℕ => (N : ℝ) ^ (-x)) atTop (nhds 0) := fun x hx =>
    (tendsto_rpow_neg_atTop hx).comp tendsto_natCast_atTop_atTop
  have ev1 : ∀ᶠ N : ℕ in atTop, (|DA| + |DB| + 1) * (N : ℝ) ^ (-(3 * k / 8)) ≤ 1 := by
    have h := (hlim0 (3 * k / 8) (by positivity)).const_mul (|DA| + |DB| + 1)
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds one_pos)
  have ev2 : ∀ᶠ N : ℕ in atTop, 1 + |DB| * (N : ℝ) ^ (-(5 * k / 8)) ≤ (N : ℝ) ^ (k / 8) / DA := by
    have h0 := (hlim0 (5 * k / 8) (by positivity)).const_mul (|DB|)
    rw [mul_zero] at h0
    have hsmall := h0.eventually (ge_mem_nhds one_pos)
    have hbig := ((hlim (k / 8) (by positivity)).atTop_div_const hDA).eventually
      (eventually_ge_atTop (2 : ℝ))
    filter_upwards [hsmall, hbig] with N h1 h2
    linarith
  filter_upwards [hevA, hevB, ev1, ev2, eventually_ge_atTop 1] with N hA' hB' h1 h2 hN
  obtain ⟨T, hT1, hT2, s, b, hbs, hAT⟩ := hA'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hT0 : 1 ≤ T := le_trans (Real.one_le_rpow (by exact_mod_cast hN) hc.le) hT1
  obtain ⟨Λs, f, w, ⟨hcos, hmass⟩, herr⟩ := combine hAT (hB' T hT0 hT2 s b)
    ⟨_, fun _ => rfl⟩ ⟨_, fun _ => rfl⟩ ⟨_, fun _ => rfl⟩
  exact assemble N c T DA DB _ Λs f w hN hc hT1 (Finset.sum_nonneg fun _ _ => norm_nonneg _) hbs
    hDA hcos hmass herr h1 h2

end OMA.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1
