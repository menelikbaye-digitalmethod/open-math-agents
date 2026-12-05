import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1_H1_R1

-- Kolyvagin's rank-zero Euler system supplies a uniform annihilator
-- for Sha and trivial descent at almost all primes (exact-bsd:Theorem 2.3).
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
  (∃ n : ℕ, 0 < n ∧ ∀ x : E.tateShafarevich, n • x = 0) ∧
  ∃ p : ℕ, p.Prime ∧ Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) p).range) = 1

-- Weak Mordell–Weil descent: finite n-Selmer and the Kummer sequence bound Sha[n].
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ), 0 < n →
  Finite {x : E.tateShafarevich // n • x = 0}

-- A trivial quotient at one prime eliminates the free Mordell–Weil part.
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ),
  p.Prime → Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) p).range) = 1 →
  Finite E.Point

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1.H1 := by
  intro hs htor hfg E _ L hL ho
  obtain ⟨⟨n,hn,he⟩,⟨p,hp,hi⟩⟩ := hs E L hL ho
  letI := htor E n hn
  exact ⟨hfg E p hp hi, Finite.of_injective (fun x : E.tateShafarevich =>
    (⟨x, he x⟩ : {x : E.tateShafarevich // n • x = 0})) (fun x y h => congrArg Subtype.val h)⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1_H1_R1
