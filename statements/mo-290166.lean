import Mathlib
/-! # Pairing between cyclic cohomology and K-theory: the odd case
https://mathoverflow.net/questions/290166

Use the character of a cycle, φ(a₀,…,aₙ)=∫a₀ da₁⋯daₙ.
On matrices the differential is entrywise and the integral sums the diagonal.
The coefficient ring consists of path elements: D is the parameter derivation,
commuting with the cycle differential; coeff is scalar differentiation under the integral.
-/
namespace OMA.S_mo_290166
structure Cycle (A : Type*) [Ring A] (n : ℕ) where
  G : ℕ → AddSubgroup A
  mul_mem : ∀ {i j x y}, x ∈ G i → y ∈ G j → x*y ∈ G (i+j)
  one_mem : 1 ∈ G 0
  d : A →+ A
  D : A →+ A
  dg : ∀ {i x}, x ∈ G i → d x ∈ G (i+1)
  Dg : ∀ {i x}, x ∈ G i → D x ∈ G i
  square : ∀ x, d (d x) = 0
  leib : ∀ {i x}, x ∈ G i → ∀ y, d (x*y) = d x*y + (-1:A)^i*x*d y
  prod : ∀ x y, D (x*y) = D x*y+x*D y
  comm : ∀ x, D (d x) = d (D x)
  T : A →+ (ℝ → ℂ)
  closed : ∀ {x}, x ∈ G (n-1) → T (d x) = 0
  cyclic : ∀ {i j x y}, i+j=n → x ∈ G i → y ∈ G j → T (x*y) = (-1:ℤ)^(i*j) • T (y*x)
  coeff : ∀ {x}, x ∈ G n → ∀ t, HasDerivAt (T x) (T (D x) t) t

abbrev Mat (m : ℕ) (B : Type*) := Matrix (Fin (m+1)) (Fin (m+1)) B

noncomputable def character {B : Type*} [Ring B] {m : ℕ} (I : B →+ (ℝ → ℂ)) (d : B →+ B)
    (a : Mat m B) (args : List (Mat m B)) : ℝ → ℂ :=
  I ((a * (args.map (fun x => x.map d)).prod).trace)

theorem main : ∀ (B : Type*) [Ring B] (m k : ℕ) (I : B →+ (ℝ → ℂ)) (d : B →+ B)
    (C : Cycle (Mat m B) (2*k+1)), (∀ x, C.T x = I x.trace) → (∀ x, C.d x = x.map d) →
    ∀ u : (Mat m B)ˣ, (u:Mat m B) ∈ C.G 0 → (↑u⁻¹:Mat m B) ∈ C.G 0 → ∀ t,
    HasDerivAt (character I d (↑u⁻¹) ((u:Mat m B) :: (List.replicate k [(↑u⁻¹:Mat m B),(u:Mat m B)]).flatten)) 0 t := by sorry
end OMA.S_mo_290166
