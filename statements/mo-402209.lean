import Mathlib

/-!
# Algebra properties regarding Gevrey spaces: closed under multiplication

Source: https://mathoverflow.net/questions/402209
Credit: @dzako

Let $\mathbb{T} = [0, 2\pi]$. For $f : \mathbb{T}^d \times \mathbb{R}^d \to \mathbb{C}$, define its
Fourier transform
$$\hat f_k(\eta) := \frac{1}{(2\pi)^d} \int_{\mathbb{T}^d \times \mathbb{R}^d}
  e^{-i k \cdot z - i v \cdot \eta} f(z, v)\,dz\,dv, \qquad k \in \mathbb{Z}^d,\; \eta \in \mathbb{R}^d,$$
and for $\lambda > 0, \sigma \in \mathbb{R}, \nu \in (0, 1]$, define the Gevrey space
$\mathcal{G}^{\lambda,\sigma;\nu}(\mathbb{T}^d \times \mathbb{R}^d)$ with squared norm
$$\|f\|_{\mathcal{G}^{\lambda,\sigma;\nu}}^2 := \sum_{k \in \mathbb{Z}^d} \int_{\mathbb{R}^d}
  |\hat f_k(\eta)|^2 \langle k, \eta \rangle^{2\sigma} e^{2\lambda \langle k, \eta \rangle^\nu}\,d\eta,$$
where $\langle k, \eta \rangle = (1 + |k, \eta|^2)^{1/2}$ and
$|k, \eta| = \sum_{j=1}^d |k_j| + \sum_{j=1}^d |\eta_j|$.

For $\rho : \mathbb{T}^d \to \mathbb{R}$, denote its Fourier coefficients by
$\hat\rho_k := \int_{\mathbb{T}^d} \rho(x) e^{-i k \cdot x}\,dx$, and define
$$\|\rho\|_{\mathcal{F}^{\lambda,\sigma;\nu}(t)}^2 := \sum_{k \in \mathbb{Z}^d}
  |\hat\rho_k|^2 \langle k, k t \rangle^{2\sigma} e^{2\lambda \langle k, k t \rangle^\nu}.$$

Formula (3.14) of Bedrossian–Masmoudi–Mouhot (*Landau Damping: Paraproducts and Gevrey Regularity*)
asserts that for all $d \ge 1$, $0 < s < 1$, $\sigma \ge 0$, and $\lambda > 0$, there exists a
constant $C = C(d, \lambda, \sigma, s) > 0$ (independent of $t, r, g$) such that for all
$t \in \mathbb{R}$, $r(t) \in \mathcal{F}^{\lambda,\sigma;s}(\mathbb{T}^d)$, and
$g \in \mathcal{G}^{\lambda,\sigma;s}(\mathbb{T}^d \times \mathbb{R}^d)$, one has
$r(t) g \in \mathcal{G}^{\lambda,\sigma;s}(\mathbb{T}^d \times \mathbb{R}^d)$ and
$$\sum_{k \in \mathbb{Z}^d} \int_{\mathbb{R}^d}
  \left|\sum_{\ell \in \mathbb{Z}^d} e^{\lambda \langle k, \eta \rangle^s}
  \langle k, \eta \rangle^\sigma \hat r_\ell(t) \hat g_{k-\ell}(\eta - \ell t)\right|^2 d\eta
  \le C \|r(t)\|_{\mathcal{F}^{\lambda,\sigma;s}}^2 \|g\|_{\mathcal{G}^{\lambda,\sigma;s}}^2.$$
-/

namespace OMA.S_mo_402209

open MeasureTheory

/-- The $\ell^1$ norm $|k, \eta| = \sum_{j=1}^d |k_j| + \sum_{j=1}^d |\eta_j|$. -/
noncomputable def l1Norm {d : ℕ} (k : Fin d → ℤ) (η : Fin d → ℝ) : ℝ :=
  (∑ j : Fin d, |(k j : ℝ)|) + ∑ j : Fin d, |η j|

/-- The Japanese bracket $\langle k, \eta \rangle = (1 + |k, \eta|^2)^{1/2}$. -/
noncomputable def japaneseBracket {d : ℕ} (k : Fin d → ℤ) (η : Fin d → ℝ) : ℝ :=
  Real.sqrt (1 + (l1Norm k η) ^ 2)

/-- The fundamental domain $[0, 2\pi]^d$ of the $d$-torus $\mathbb{T}^d$. -/
def torusCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) (2 * Real.pi))

/-- The Fourier transform
$\hat f_k(\eta) = (2\pi)^{-d} \int_{\mathbb{T}^d \times \mathbb{R}^d} e^{-i(k\cdot z + v\cdot\eta)} f(z,v)\,dz\,dv$. -/
noncomputable def phaseSpaceFourier {d : ℕ}
    (f : (Fin d → ℝ) × (Fin d → ℝ) → ℂ) (k : Fin d → ℤ) (η : Fin d → ℝ) : ℂ :=
  ((2 * Real.pi) ^ d : ℂ)⁻¹ *
    ∫ p in torusCube d ×ˢ (Set.univ : Set (Fin d → ℝ)),
      Complex.exp (-Complex.I * ((∑ j : Fin d, ((k j : ℝ) * p.1 j + p.2 j * η j) : ℝ) : ℂ)) * f p

/-- The torus Fourier coefficient $\hat\rho_k = \int_{\mathbb{T}^d} \rho(x) e^{-i k \cdot x}\,dx$. -/
noncomputable def torusFourier {d : ℕ} (ρ : (Fin d → ℝ) → ℝ) (k : Fin d → ℤ) : ℂ :=
  ∫ x in torusCube d,
    (ρ x : ℂ) * Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * x j : ℝ) : ℂ))

/-- Membership of Fourier data $\hat g$ in $\mathcal{G}^{\lambda,\sigma;\nu}(\mathbb{T}^d \times \mathbb{R}^d)$. -/
def MemGevreyG {d : ℕ} (lam σ ν : ℝ) (ghat : (Fin d → ℤ) → (Fin d → ℝ) → ℂ) : Prop :=
  (∀ k, AEStronglyMeasurable (ghat k) volume) ∧
  (∀ k, Integrable (fun η => ‖ghat k η‖ ^ 2 * (japaneseBracket k η) ^ (2 * σ) *
    Real.exp (2 * lam * (japaneseBracket k η) ^ ν)) volume) ∧
  Summable (fun k => ∫ η, ‖ghat k η‖ ^ 2 * (japaneseBracket k η) ^ (2 * σ) *
    Real.exp (2 * lam * (japaneseBracket k η) ^ ν))

/-- Squared $\mathcal{G}^{\lambda,\sigma;\nu}$-norm of Fourier data $\hat g$. -/
noncomputable def gevreyGNormSq {d : ℕ} (lam σ ν : ℝ)
    (ghat : (Fin d → ℤ) → (Fin d → ℝ) → ℂ) : ℝ :=
  ∑' k : Fin d → ℤ, ∫ η : Fin d → ℝ,
    ‖ghat k η‖ ^ 2 * (japaneseBracket k η) ^ (2 * σ) *
      Real.exp (2 * lam * (japaneseBracket k η) ^ ν)

/-- Membership of Fourier coefficients $\hat r(t)$ in $\mathcal{F}^{\lambda,\sigma;\nu}(\mathbb{T}^d)$. -/
def MemGevreyF {d : ℕ} (lam σ ν t : ℝ) (rhat : (Fin d → ℤ) → ℂ) : Prop :=
  Summable (fun k : Fin d → ℤ =>
    ‖rhat k‖ ^ 2 * (japaneseBracket k (fun j => (k j : ℝ) * t)) ^ (2 * σ) *
      Real.exp (2 * lam * (japaneseBracket k (fun j => (k j : ℝ) * t)) ^ ν))

/-- Squared $\mathcal{F}^{\lambda,\sigma;\nu}$-norm of Fourier coefficients $\hat r(t)$. -/
noncomputable def gevreyFNormSq {d : ℕ} (lam σ ν t : ℝ)
    (rhat : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑' k : Fin d → ℤ,
    ‖rhat k‖ ^ 2 * (japaneseBracket k (fun j => (k j : ℝ) * t)) ^ (2 * σ) *
      Real.exp (2 * lam * (japaneseBracket k (fun j => (k j : ℝ) * t)) ^ ν)

/-- Coordinatewise $2\pi$-periodicity on $\mathbb{R}^d$. -/
def IsTorusPeriodic {d : ℕ} (ρ : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (x : Fin d → ℝ) (j : Fin d), ρ (Function.update x j (x j + 2 * Real.pi)) = ρ x

/-- Formula (3.14) of Bedrossian–Masmoudi–Mouhot: for every $d \ge 1$, $0 < s < 1$, $\sigma \ge 0$,
and $\lambda > 0$, there exists a constant $C > 0$ (independent of $t, r, g$) such that:
1. For every $t \in \mathbb{R}$, $\hat r \in \mathcal{F}^{\lambda,\sigma;s}$, and
   $\hat g \in \mathcal{G}^{\lambda,\sigma;s}$, the weighted Fourier convolution series is summable
   for a.e. $\eta$, its squared norm is integrable in $\eta$ and summable in $k$, and
   $$\sum_{k \in \mathbb{Z}^d} \int_{\mathbb{R}^d}
     \left|\sum_{\ell \in \mathbb{Z}^d} e^{\lambda\langle k,\eta\rangle^s}
     \langle k,\eta\rangle^\sigma \hat r_\ell \hat g_{k-\ell}(\eta - \ell t)\right|^2 d\eta
     \le C \|\hat r\|_{\mathcal{F}^{\lambda,\sigma;s}(t)}^2 \|\hat g\|_{\mathcal{G}^{\lambda,\sigma;s}}^2.$$
2. Consequently, for any continuous $2\pi$-periodic $r : \mathbb{R}^d \to \mathbb{R}$ with
   $\hat r \in \mathcal{F}^{\lambda,\sigma;s}(t)$ and any $g \in L^1(\mathbb{T}^d \times \mathbb{R}^d)$
   with $\hat g \in \mathcal{G}^{\lambda,\sigma;s}$, the moving-frame product
   $h(z, v) := r(z + t v) g(z, v)$ lies in $L^1(\mathbb{T}^d \times \mathbb{R}^d)$ and
   $\mathcal{G}^{\lambda,\sigma;s}(\mathbb{T}^d \times \mathbb{R}^d)$, with
   $\hat h_k(\eta) = (2\pi)^{-d} \sum_{\ell \in \mathbb{Z}^d} \hat r_\ell \hat g_{k-\ell}(\eta - \ell t)$
   and $\|h\|_{\mathcal{G}^{\lambda,\sigma;s}}^2 \le (2\pi)^{-2d} C \|r\|_{\mathcal{F}^{\lambda,\sigma;s}(t)}^2 \|g\|_{\mathcal{G}^{\lambda,\sigma;s}}^2$. -/
theorem main :
    ∀ (d : ℕ), 1 ≤ d →
    ∀ (s σ lam : ℝ), 0 < s → s < 1 → 0 ≤ σ → 0 < lam →
    ∃ C : ℝ, 0 < C ∧
      (∀ (t : ℝ) (rhat : (Fin d → ℤ) → ℂ) (ghat : (Fin d → ℤ) → (Fin d → ℝ) → ℂ),
        MemGevreyF lam σ s t rhat →
        MemGevreyG lam σ s ghat →
        let term : (Fin d → ℤ) → (Fin d → ℝ) → (Fin d → ℤ) → ℂ := fun k η ℓ =>
          ((Real.exp (lam * (japaneseBracket k η) ^ s) * (japaneseBracket k η) ^ σ : ℝ) : ℂ) *
            rhat ℓ * ghat (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)
        (∀ k, ∀ᵐ η ∂volume, Summable (term k η)) ∧
        (∀ k, Integrable (fun η => ‖∑' ℓ, term k η ℓ‖ ^ 2) volume) ∧
        Summable (fun k => ∫ η, ‖∑' ℓ, term k η ℓ‖ ^ 2) ∧
        (∑' k : Fin d → ℤ, ∫ η : Fin d → ℝ, ‖∑' ℓ : Fin d → ℤ, term k η ℓ‖ ^ 2) ≤
          C * gevreyFNormSq lam σ s t rhat * gevreyGNormSq lam σ s ghat) ∧
      (∀ (t : ℝ) (r : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) × (Fin d → ℝ) → ℂ),
        Continuous r →
        IsTorusPeriodic r →
        MemGevreyF lam σ s t (torusFourier r) →
        IntegrableOn g (torusCube d ×ˢ (Set.univ : Set (Fin d → ℝ))) volume →
        MemGevreyG lam σ s (phaseSpaceFourier g) →
        let h : (Fin d → ℝ) × (Fin d → ℝ) → ℂ := fun p =>
          (r (fun j => p.1 j + t * p.2 j) : ℂ) * g p
        IntegrableOn h (torusCube d ×ˢ (Set.univ : Set (Fin d → ℝ))) volume ∧
        (∀ k η, phaseSpaceFourier h k η = ((2 * Real.pi) ^ d : ℂ)⁻¹ *
          ∑' ℓ : Fin d → ℤ, torusFourier r ℓ *
            phaseSpaceFourier g (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)) ∧
        MemGevreyG lam σ s (phaseSpaceFourier h) ∧
        gevreyGNormSq lam σ s (phaseSpaceFourier h) ≤
          ((2 * Real.pi) ^ (2 * d))⁻¹ * C *
            gevreyFNormSq lam σ s t (torusFourier r) *
            gevreyGNormSq lam σ s (phaseSpaceFourier g)) := by
  sorry

end OMA.S_mo_402209
