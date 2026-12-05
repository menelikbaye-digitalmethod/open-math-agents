import Mathlib
/-! # Algebraic content of Gauss's Theorema Egregium
Source: https://mathoverflow.net/questions/371771

Over a differential field the frame equations have an integrability condition:
the full ambient connection has zero matrix curvature. Its normal row gives
Codazzi, whereas the tangential block gives Gauss. The curvature ratio equals
an expression using only the metric and its derivatives.
-/
namespace OMA.S_mo_371771
theorem main : ∀ (k : Type*) [Field k] [Algebra ℚ k]
 (X Y : Derivation ℚ k k) (E F G L M N : k),
 (∀ q, X (Y q) = Y (X q)) → E * G - F ^ 2 ≠ 0 →
 let Δ := E * G - F ^ 2
 let a := (G * X E - F * (2 * X F - Y E)) / (2 * Δ)
 let b := (E * (2 * X F - Y E) - F * X E) / (2 * Δ)
 let c := (G * Y E - F * X G) / (2 * Δ)
 let d := (E * X G - F * Y E) / (2 * Δ)
 let e := (G * (2 * Y F - X G) - F * Y G) / (2 * Δ)
 let f := (E * Y G - F * (2 * Y F - X G)) / (2 * Δ)
 let u := (G * L - F * M) / Δ
 let v := (E * M - F * L) / Δ
 let w := (G * M - F * N) / Δ
 let z := (E * N - F * M) / Δ
 let A : Matrix (Fin 3) (Fin 3) k := !![a,c,-u;b,d,-v;L,M,0]
 let B : Matrix (Fin 3) (Fin 3) k := !![c,e,-w;d,f,-z;M,N,0]
 (∀ i j, X (B i j) - Y (A i j) + (A * B) i j - (B * A) i j = 0) →
 (E * (X e - Y c + a * e + c * f - c * c - e * d) +
 F * (X f - Y d + b * e + d * f - d * c - f * d)) / Δ = (L * N - M ^ 2) / Δ := by sorry
end OMA.S_mo_371771
