import Mathlib
/-! # Descending chain condition on finitely generated ideals and coherent rings
https://mathoverflow.net/questions/421740

The proposed Hopkins–Levitzki-style implication without a coherence assumption: does DCC on finitely generated ideals imply Artinianity? We disprove it even for commutative unital rings. -/
namespace OMA.S_mo_421740
theorem main : ∀ (R : Type) [CommRing R],
    (∀ I : ℕ → Ideal R, Antitone I → (∀ n, (I n).FG) → ∃ n, ∀ m ≥ n, I m = I n) → IsArtinianRing R := by sorry
end OMA.S_mo_421740
