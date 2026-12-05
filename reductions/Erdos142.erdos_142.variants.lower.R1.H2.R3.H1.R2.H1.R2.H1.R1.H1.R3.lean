import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quadratic-prime exact Bohr elimination and color-class lower bound reduction

Eliminates the entire quadratic-prime regime `p ≤ q ^ 2` unconditionally via the single-character
exact indicator (`m = 1`, `ξ 0 = 1`, `f 0 = 1_A`, `F v = v 0`) for `4 ≤ K`, `1 ≤ D` (`H3`),
together with color-class pigeonhole (`H1`) and strict color-class complement positivity (`H2`),
reducing the Bohr approximation target to the super-quadratic prime regime `q ^ 2 < p` (`H4`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3

def H1 : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] (g : ZMod p → ℕ), (∀ x, g x < q) →
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → g (a + (i : ZMod p) * d) = g a) →
    2 ≤ q ∧ ∃ s < q, p ≤ q * (Finset.univ.filter (fun x : ZMod p => g x = s)).card

def H2 : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] (g : ZMod p → ℕ),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → g (a + (i : ZMod p) * d) = g a) →
    ∀ s : ℕ, (Finset.univ.filter (fun x : ZMod p => g x = s)).card < p

def H3 : Prop :=
  ∀ (K : ℝ) (D p q : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
    4 ≤ K → 0 < D → 2 ≤ q → p ≤ q ^ 2 →
    ∃ (m : ℕ) (ξ : Fin m → ZMod p) (f : Fin m → ZMod p → ℕ) (F : (Fin m → ℕ) → ℕ),
      let V := ∑ i, hammingDist (f i) (fun x => f i (x + 1))
      12 * q * hammingDist (fun x : ZMod p => if x ∈ A then 1 else 0)
        (fun x => F (fun i => f i (ξ i * x))) ≤ p ∧
      (m : ℝ) + 1 ≤ K * (2 + Real.log (q : ℝ)) ^ D ∧
      Real.log ((12 * q * (V + 1) : ℕ) : ℝ) ≤ K * (2 + Real.log (q : ℝ)) ^ D

def H4 : Prop :=
  ∃ (K : ℝ) (D : ℕ), 4 ≤ K ∧ 0 < D ∧ ∀ (p q : ℕ) [Fact p.Prime] (g : ZMod p → ℕ),
    2 ≤ q → q ^ 2 < p → (∀ x, g x < q) →
    (∀ s : ℕ, (Finset.univ.filter (fun x : ZMod p => g x = s)).card < p) →
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → g (a + (i : ZMod p) * d) = g a) →
    ∃ s m : ℕ, ∃ (ξ : Fin m → ZMod p) (f : Fin m → ZMod p → ℕ) (F : (Fin m → ℕ) → ℕ),
      let A := Finset.univ.filter (fun x => g x = s)
      let V := ∑ i, hammingDist (f i) (fun x => f i (x + 1))
      p ≤ q * A.card ∧
      12 * q * hammingDist (fun x : ZMod p => if x ∈ A then 1 else 0)
        (fun x => F (fun i => f i (ξ i * x))) ≤ p ∧
      (m : ℝ) + 1 ≤ K * (2 + Real.log (q : ℝ)) ^ D ∧
      Real.log ((12 * q * (V + 1) : ℕ) : ℝ) ≤ K * (2 + Real.log (q : ℝ)) ^ D

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1.H1 := by
  intro h1 h2 h3 h4
  rcases h4 with ⟨K, D, hK, hD, hmain⟩
  refine ⟨K, D, by linarith, hD, ?_⟩
  intro p q _ g hg hfree
  obtain ⟨hq2, s, _hs, hdense⟩ := h1 p q g hg hfree
  have hltp := h2 p q g hfree
  by_cases hbig : q ^ 2 < p
  · exact hmain p q g hq2 hbig hg hltp hfree
  · have hple : p ≤ q ^ 2 := Nat.le_of_not_lt hbig
    let A := Finset.univ.filter (fun x : ZMod p => g x = s)
    obtain ⟨m, ξ, f, F, herr, hm, hV⟩ := h3 K D p q A hK hD hq2 hple
    exact ⟨s, m, ξ, f, F, hdense, herr, hm, hV⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3
