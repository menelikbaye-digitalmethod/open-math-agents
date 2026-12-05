import Mathlib

/-!
# When weighted connected data have a double-Schur content-product expansion

Source: https://mathoverflow.net/questions/382503
Credit: @NOELOO6

After replacing each second power sum qᵣ by h times the power sum of an
independent alphabet, each bidegree is evaluated on two finite alphabets.
Schur functions use Jacobi–Trudi, the coefficient field is the Laurent series
in h, and contents use column minus row. A connected input of positive first
degree has a well-defined coefficientwise exponential. Recording one example
by its sole nonzero one-point auxiliary polynomial gives a pole-free input.
-/

namespace OMA.S_mo_382503
open Finset PowerSeries Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def rows {n : ℕ} (p : Nat.Partition n) : List ℕ := p.parts.sort (· ≥ ·)

def content (G : PowerSeries K) (i : ℕ) : List ℕ → PowerSeries K
  | [] => 1
  | k::ks => (∏ j ∈ range k, rescale ((j : K)-i) G) * content G (i+1) ks

abbrev Laurent (K : Type*) [Field K] := HahnSeries ℤ K

def embed (F : PowerSeries K) : Laurent K := HahnSeries.ofPowerSeries ℤ K F

def reconstruct (v w : Laurent K) : PowerSeries K :=
  PowerSeries.mk fun n => w.coeff (n:ℤ) / v.coeff 0

def complete {R : Type*} [CommRing R] : List R → ℕ → R
  | [], n => if n=0 then 1 else 0
  | a::as, n => ∑ j ∈ range (n+1), a^j * complete as (n-j)

def schur {R : Type*} [CommRing R] (x : List R) (s : List ℕ) : R :=
  (Matrix.of fun i j : Fin s.length =>
    if i.val ≤ s.get i + j.val then complete x (s.get i + j.val - i.val) else 0).det

abbrev Series (K : Type*) [Field K] :=
  ℕ → ℕ → List (Laurent K) → List (Laurent K) → Laurent K

def model (G : PowerSeries K) : Series K := fun d e x y =>
  if d=e then ∑ p : Nat.Partition d,
    schur x (rows p) * schur y (rows p) * (embed (content G 0 (rows p)))
  else 0

def candidate (F : Series K) : PowerSeries K :=
  reconstruct (F 1 1 [1] [1]) (F 2 2 [1] [1])

def mulSlice (A B : Series K) : Series K := fun d e x y =>
  ∑ i ∈ range (d+1), ∑ j ∈ range (e+1), A i j x y * B (d-i) (e-j) x y

def convolutionPower (A : Series K) : ℕ → Series K
  | 0 => fun d e _ _ => if d=0 ∧ e=0 then 1 else 0
  | r+1 => mulSlice A (convolutionPower A r)

def expSlices (A : Series K) : Series K := fun d e x y =>
  ∑ r ∈ range (d+1), embed (C ((r.factorial : K)⁻¹)) * convolutionPower A r d e x y

def parameter : Laurent K := embed (X : PowerSeries K)

def numerator (g : ℕ) (q : K) : Polynomial K :=
  if g=0 then Polynomial.C (q^2) * Polynomial.X^2 else 0

def counterInput (d e : ℕ) (x y : List (Laurent K)) : Laurent K :=
  if d=2 ∧ e=2 then parameter * (x.map (·^2)).sum * y.sum^2 else 0

def realize (F : Series K) (x y : List (Laurent K)) : PowerSeries (PowerSeries (Laurent K)) :=
  mk fun d => mk fun e => F d e x y

def scalarHom : K →+* PowerSeries (Laurent K) :=
  PowerSeries.C.comp ((HahnSeries.ofPowerSeries ℤ K).comp PowerSeries.C)

def exponentialKernel : PowerSeries (PowerSeries (Laurent K)) :=
  (PowerSeries.exp K).map scalarHom

theorem main :
    (∀ A : Series ℂ, (∃ G : PowerSeries ℂ, expSlices A = model G) ↔
       expSlices A = model (candidate (expSlices A))) ∧
    (∀ (A : Series ℂ) (x y : List (Laurent ℂ)), (∀ e, A 0 e x y=0) →
       realize (expSlices A) x y = (exponentialKernel (K:=ℂ)).subst (realize A x y)) ∧
    (∀ (g d : ℕ) (q : ℂ),
       (numerator g q).coeff d = if g=0 ∧ d=2 then q^2 else 0) ∧
    (∀ (g : ℕ) (q : ℂ), Differentiable ℂ (fun z : ℂ => (numerator g q).eval z)) ∧
    (¬ ∃ G : PowerSeries ℂ, expSlices counterInput = model G) := by
  sorry

end
end OMA.S_mo_382503
