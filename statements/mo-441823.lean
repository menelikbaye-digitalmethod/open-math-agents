import Mathlib

/-!
# Fisher information for a small-noise Poisson–Gaussian observation

Aaron Hendrickson asked for an asymptotic error estimate for the observed
Fisher matrix of a photon-counting sensor. Here X=b+Y/a+eZ, with Y Poisson
of mean l and Z an independent standard Gaussian. Rows and columns are in
parameter order (l,a,b,e). The marginal density is the full countable mixture.
The ordinary Fisher information is defined by products of derivatives of
the marginal log likelihood. The approximation uses the explicit matrix
from the question. Its absolute error tends to zero entry by entry. Its
sharp logarithmic rate in the sum of absolute values of all entries is
−1/(8a²). This also treats all zero entries of the displayed matrix.

Source: https://mathoverflow.net/questions/441823
Prior work: Aaron Hendrickson proposed comparing with complete-data
information by controlling the missing conditional information. Hendrickson
et al. use the approximation in arXiv:2403.04498, section V, equation (38).
Alvarado, Brännström, Agrell and Koch studied high-SNR MMSE for finite
constellations in arXiv:1212.6526. Formalized with AI assistance for Felix Graeber.
-/

noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace OMA.S_mo_441823

def prior (lam : ℝ) (k : ℕ) : ℝ := Real.exp (-lam) * (lam^k / k.factorial)

def gauss (e m x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * e)⁻¹ * Real.exp (-(x-m)^2/(2*e^2))

def center (a b : ℝ) (k : ℕ) : ℝ := b + k/a

def joint (lam a b e : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  prior lam k * gauss e (center a b k) x

def marginal (lam a b e x : ℝ) : ℝ := ∑' k, joint lam a b e k x

def coord (r s : Fin 4) : ℝ := if r = s then 1 else 0

def obsPartial (l a b e x : ℝ) (r : Fin 4) : ℝ :=
  deriv (fun t => log (marginal (l+t*coord r 0) (a+t*coord r 1) (b+t*coord r 2) (e+t*coord r 3) x)) 0

def obsFisher (l a b e : ℝ) (r s : Fin 4) : ℝ :=
  ∫ x, marginal l a b e x * (obsPartial l a b e x r * obsPartial l a b e x s)

def fullMatrix (lam a e : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/lam,0,0,0;0,(lam^2+lam)/(a^4*e^2),-lam/(a^2*e^2),0;
     0,-lam/(a^2*e^2),1/e^2,0;0,0,0,2/e^2]

theorem main : ∀ (l a b : ℝ), 0 < l → a ≠ 0 →
    (∀ r s : Fin 4, Tendsto (fun e => fullMatrix l a e r s - obsFisher l a b e r s)
      (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun e : ℝ => e^2 * Real.log
      (∑ r : Fin 4, ∑ s : Fin 4, |fullMatrix l a e r s - obsFisher l a b e r s|))
      (𝓝[>] 0) (𝓝 (-((1/a)^2)/8)) := by
  sorry

end OMA.S_mo_441823
