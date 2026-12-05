import Mathlib

/-!
# Isometry groups of prime-factor boxes
Source: https://mathoverflow.net/questions/294407
Credit: @RGerhardt-Pressmind.

A list of positive side lengths (a prime repeated once per exponent in the
original box) defines a Euclidean box. On its vertices, the following weighted
Hamming metric is the squared Euclidean distance. Every ambient isometry
preserving the box permutes its vertices, which affinely span the space.
Conversely all signed coordinate permutations in the conclusion extend to
ambient isometries. This formalizes the geometric classification that reduces
the requested counting function to finitely many prime-exponent signatures.
-/
namespace OMA.S_mo_294407

def sqDist {d : ℕ} (width : Fin d → ℕ) (u v : Fin d → Bool) : ℕ :=
  ∑ i, if u i = v i then 0 else (width i)^2

def Geometry : Prop := ∀ {d : ℕ} (width : Fin d → ℕ), (∀ i, 0 < width i) →
    ∀ e : Equiv.Perm (Fin d → Bool),
    (∀ x y, sqDist width (e x) (e y) = sqDist width x y) ↔
    ∃ (π : Equiv.Perm (Fin d)) (flip : Fin d → Bool),
      (∀ i, width (π i) = width i) ∧
      ∀ x i, e x (π i) = Bool.xor (x i) (flip (π i)) 

open Finset Asymptotics Filter

/-- Subgroup of all vertex permutations preserving the Euclidean distances. -/
def boxGroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n.primeFactorsList.length → Bool)) where
  carrier := {e | ∀ x y, sqDist n.primeFactorsList.get (e x) (e y) = sqDist n.primeFactorsList.get x y}
  one_mem' := fun _ _ => rfl
  mul_mem' {e f} he hf := fun x y => (he (f x) (f y)).trans (hf x y)
  inv_mem' {e} he := fun x y => by simpa using (he (e.symm x) (e.symm y)).symm

def signature (n : ℕ) : List ℕ :=
  (n.primeFactors.val.map (fun p => n.factorization p)).sort (· ≤ ·)

noncomputable def candidates (G : Type) [Group G] [Fintype G] : Finset (List ℕ) := by
  classical
  let g := Fintype.card G
  exact ((Icc 1 ((Nat.nth Nat.Prime g)^g)).filter (fun n => Nonempty (boxGroup n ≃* G))).image signature

noncomputable def groupCount (G : Type) [Group G] (X : ℕ) : ℝ := by
  classical
  exact (Nat.cast (((Icc 1 X).filter (fun n => Nonempty (boxGroup n ≃* G))).card) : ℝ)

noncomputable def term (a : List ℕ) (X : ℕ) : ℝ :=
  if a = [] then 1 else
    let d := a.headD 1
    let h := a.count d
    let rest := a.filter (· != d)
    let coeff : ℝ := ∑' v : ℕ, if v ≠ 0 ∧ signature v = rest then (v : ℝ) ^ (-(1/(d : ℝ))) else 0
    (d : ℝ) / ((h-1).factorial : ℝ) * coeff * (X : ℝ) ^ (1/(d : ℝ)) *
      (Real.log (Real.log X))^(h-1) / Real.log X

/-- The arithmetic question for every finite abstract group, including the
trivial group and groups that do not occur. -/
def Counting : Prop := ∀ (G : Type) [Group G] [Fintype G],
  groupCount G ~[atTop] (fun X => ∑ a ∈ candidates G, term a X)

theorem main : Geometry ∧ Counting := by
  sorry

end OMA.S_mo_294407
