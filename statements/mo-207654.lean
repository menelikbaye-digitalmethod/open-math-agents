import Mathlib

/-!
# Four factorial series and their hypergeometric transformations

Source: https://mathoverflow.net/questions/207654
Credit: @marcusbuffett
-/

namespace OMA.S_mo_207654

noncomputable section

def fac (n : ℕ) : ℝ := n.factorial
def rising (r : ℝ) (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, (r + j)

def alpha (i : Fin 4) : ℝ := ![1/6, 1/4, 1/3, 1/2] i
def scale (i : Fin 4) : ℝ := ![1728, 256, 108, 64] i
def A (i : Fin 4) : ℝ := ![6541681608, 85840, 28302, 48] i
def B (i : Fin 4) : ℝ := ![163096908, 4492, 1654, 8] i
def C (i : Fin 4) : ℝ := ![-640320^3, -14112^2, -300^3, -2^9] i

def factorialRatio (i : Fin 4) (n : ℕ) : ℝ :=
  ![fac (6*n) / (fac (3*n) * fac n ^ 3),
    fac (4*n) / fac n ^ 4,
    fac (2*n) * fac (3*n) / fac n ^ 5,
    fac (2*n) ^ 3 / fac n ^ 6] i

def coeff (r s t b c : ℝ) (n : ℕ) : ℝ :=
  rising r n * rising s n * rising t n / (rising b n * rising c n * fac n)

def hypergeom (r s t b c z : ℝ) : ℝ := ∑' n : ℕ, coeff r s t b c n * z^n

/-- The transformation holds for the sum itself. Thus whenever the
original evaluation is `1 / π`, the displayed hypergeometric expression
immediately gives its reciprocal, exactly as in the question. -/
theorem main :
    ∀ i : Fin 4,
      let r := alpha i
      let z := scale i / C i
      HasSum (fun n : ℕ => factorialRatio i n * (1 / C i)^n *
        (A i * n + B i) / Real.sqrt (-C i))
        ((B i * hypergeom r (1-r) (1/2) 1 1 z +
          (A i * (scale i * r * (1-r) * (1/2)) / C i) *
            hypergeom (r+1) (2-r) (3/2) 2 2 z) / Real.sqrt (-C i)) := by
  sorry

end
end OMA.S_mo_207654
