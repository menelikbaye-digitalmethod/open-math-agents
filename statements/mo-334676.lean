import Mathlib

namespace OMA.S_mo_334676

/-- The anti-diagonal of a Hodge decomposition in a homogeneous basis. -/
def piece {I : Type*} (p q : I → ℤ) (i : ℤ) : Set (I → ℂ) :=
  {x | ∀ a, p a - q a ≠ i → x a = 0}

/-- Quantum cup product and Dolbeault cohomology.
Source: https://mathoverflow.net/questions/334676

The motivic argument in homogeneous Hodge coordinates. For a smooth
projective X of dimension n and curve class d, `V d` indexes integral
components of dimension `n + c1deg d` in the three-marked stable-map stack;
`virtualCycle d` is a rational cycle representative of its virtual class.
`W r` indexes the integral subvarieties of codimension r in X³. Proper
pushforward by the combined evaluation map sends a component either to zero
(if the image drops dimension) or to its image with a rational degree
multiplicity (`evImage`). Thus the algebraic cycle on X³ is obtained without
any smoothness requirement on the source of evaluation. `fund` is the
Künneth coordinate array of the fundamental class of an integral subvariety
of X³. The geometric input `fund_type` concerns these ordinary algebraic
subvarieties of the smooth projective target, not the virtual class.
The correspondence recipe for the product pairs the first two factors with
the inputs, including the Künneth sign. The conclusions are the grading of
each curve-class coefficient and of the product at any finite specialization.
-/
theorem main : ∀ {I D : Type*} [Fintype I] (n : ℤ) (p q : I → ℤ)
    (c1deg : D → ℤ) (V : D → Type*) (W : ℤ → Type*)
    (virtualCycle : ∀ d, V d →₀ ℚ)
    (evImage : ∀ d, V d → Option (W (2*n - c1deg d) × ℚ))
    (fund : ∀ r, W r → I → I → I → ℂ)
    (fund_type : ∀ r w a b c, fund r w a b c ≠ 0 →
      p a + p b + p c = r ∧ q a + q b + q c = r)
    (pairing : I → I → ℂ)
    (pairing_type : ∀ a b, pairing a b ≠ 0 → p a + p b = n ∧ q a + q b = n),
    let correspondence := fun d a b c =>
      (virtualCycle d).sum fun z m =>
        match evImage d z with
        | none => 0
        | some (w, e) => ((m * e : ℚ) : ℂ) * fund (2*n - c1deg d) w a b c
    let quantumCoeff := fun (x y : I → ℂ) d c =>
      ∑ u, ∑ v, ∑ a, ∑ b,
        (-1 : ℂ)^((p v + q v).toNat * (p a + q a).toNat) *
        x u * y v * pairing u a * pairing v b * correspondence d a b c
    ∀ i j x y, x ∈ piece p q i → y ∈ piece p q j →
      (∀ d, quantumCoeff x y d ∈ piece p q (i + j)) ∧
      (∀ (S : Finset D) (t : D → ℂ),
        (fun c => ∑ d ∈ S, t d * quantumCoeff x y d c) ∈ piece p q (i+j)) := by sorry

end OMA.S_mo_334676
