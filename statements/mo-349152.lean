import Mathlib

/-! # GL(∞) group action through the boson-fermion correspondence
https://mathoverflow.net/questions/349152

Vertex-coefficient form in the power-sum convention α₋ₖ=pₖ, αₖ=k∂/∂pₖ.
`Poly` presents polynomials, without requiring canonical expressions.
`vertex` is [z^d] exp(s∑pₖ zᵏ/k) P(pₖ-s z⁻ᵏ), s=±1. `complete` computes
the coefficients of the first exponential by Newton recursion. All indices of
A range over ℤ. Sums need only exist pointwise in the chosen realization.
-/
namespace OMA.S_mo_349152
noncomputable section
inductive Poly where
| vac
| zero
| plus (a b : Poly)
| scale (c : ℂ) (a : Poly)
| mulP (k : ℕ) (a : Poly) -- k indexes α₋₍ₖ₊₁₎

def evalP {V : Type*} [AddCommGroup V] [Module ℂ V] (p : ℕ → Module.End ℂ V) (v : V) : Poly → V
| .vac => v
| .zero => 0
| .plus a b => evalP p v a + evalP p v b
| .scale c a => c • evalP p v a
| .mulP k a => p k (evalP p v a)

def total : List Poly → Poly
| [] => .zero
| x :: xs => .plus x (total xs)

def complete (s : ℂ) : ℕ → Poly
| 0 => .vac
| n+1 => .scale (s / (n+1 : ℂ)) (total ((List.finRange (n+1)).map fun k => .mulP k.val (complete s (n-k.val))))
termination_by n => n

def sign (dual : Bool) : ℂ := if dual then -1 else 1

def initial (dual : Bool) (d : ℤ) : Poly := if d < 0 then .zero else complete (sign dual) d.toNat

def vertex (dual : Bool) (d : ℤ) : Poly → Poly
| .vac => initial dual d
| .zero => .zero
| .plus a b => .plus (vertex dual d a) (vertex dual d b)
| .scale c a => .scale c (vertex dual d a)
| .mulP k a => .plus (.mulP k (vertex dual d a)) (.scale (- sign dual) (vertex dual (d + (k:ℤ) + 1) a))

def dest (b : Bool) (q : ℤ) := if b then q-1 else q+1
def deg (b : Bool) (q i : ℤ) := if b then q-1-i else i-q
def shifted (b : Bool) (i : ℤ) (k : ℕ) := if b then i-(k:ℤ)-1 else i+(k:ℤ)+1

def pairVertex (q i j : ℤ) (P : Poly) := vertex false (deg false (q-1) i) (vertex true (deg true q j) P)

/-- The coefficient prescription determines the bosonic matrix units on a
dense polynomial domain. Their A-weighted sum exponentiates to σ U σ⁻¹.
Inputs on single fermions are only the vacuum rule and current commutator. -/
theorem main : ∀ (V W : Type*) [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace ℂ V] [NormedSpace ℂ W] (σ : V ≃L[ℂ] W)
    (v : ℤ → V) (p : ℕ → Module.End ℂ V) (a : ℕ → Module.End ℂ W)
    (f : Bool → ℤ → V →L[ℂ] V),
    (∀ k x, σ (p k x) = a k (σ x)) →
    Dense (↑(Submodule.span ℂ (Set.range (fun t : ℤ × Poly => evalP a (σ (v t.1)) t.2))) : Set W) →
    (∀ b q i, f b i (v q) = evalP p (v (dest b q)) (initial b (deg b q i))) →
    (∀ b i k x, f b i (p k x) = p k (f b i x) + (- sign b) • f b (shifted b i k) x) →
    ∀ (A : ℤ → ℤ → ℂ) (G U : V →L[ℂ] V),
    (∀ x, HasSum (fun t : ℤ × ℤ => A t.1 t.2 • f false t.1 (f true t.2 x)) (G x)) →
    (∀ x, HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (G^n) x) (U x)) →
    ∃ E : ℤ → ℤ → W →L[ℂ] W,
      (∀ i j, ∃! T : W →L[ℂ] W, ∀ q P, T (evalP a (σ (v q)) P) = evalP a (σ (v q)) (pairVertex q i j P)) ∧
      (∀ i j q P, E i j (evalP a (σ (v q)) P) = evalP a (σ (v q)) (pairVertex q i j P)) ∧
      ∃ H : W →L[ℂ] W,
        (∀ y, HasSum (fun t : ℤ × ℤ => A t.1 t.2 • E t.1 t.2 y) (H y)) ∧
        (∀ y, HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (H^n) y) (σ (U (σ.symm y)))) := by sorry
end
end OMA.S_mo_349152
