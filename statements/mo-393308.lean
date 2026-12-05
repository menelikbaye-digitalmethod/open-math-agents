import Mathlib

/-!
# Zonal polynomials under the substitution x ↦ x/(1-x)

Source: https://mathoverflow.net/questions/393308
Credit: @NOELOO6

A profile lists the coefficients of the power sums indexed by partitions of
a fixed degree. Row and column are the integral Jack power-sum profiles at α=2.
Orthogonal projection uses their usual Jack scalar product. Increasing the
i-th part by aᵢ encodes the corresponding term of the substituted power sum.
-/

namespace OMA.S_mo_393308
open Finset PowerSeries
noncomputable section

def factor (r a : ℕ) : ℚ := (r : ℚ)^a * a.factorial

def z (N : ℕ) (s : Multiset ℕ) : ℚ :=
  ∏ r ∈ Icc 1 N, factor r (s.count r)

abbrev Idx {n : ℕ} (p : Nat.Partition n) := Fin p.parts.toList.length

def part {n : ℕ} (p : Nat.Partition n) (i : Idx p) := p.parts.toList.get i

def allocations {n : ℕ} (p : Nat.Partition n) (d : ℕ) := (univ : Finset (Idx p)).finsuppAntidiag d

abbrev Alloc {n : ℕ} (p : Nat.Partition n) (d : ℕ) := ↥(allocations p d)

def weight {n d : ℕ} (p : Nat.Partition n) (a : Alloc p d) : ℚ :=
  ∏ i, ((part p i - 1 + a.val i).choose (part p i-1) : ℚ)

def shape {n d : ℕ} (p : Nat.Partition n) (a : Alloc p d) : Nat.Partition (n+d) where
  parts := (List.ofFn fun i => part p i + a.val i : List ℕ)
  parts_pos := by
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hj)
    have : 0 < part p i := p.parts_pos (Multiset.mem_toList.mp (List.get_mem ..))
    omega
  parts_sum := by
    have hparts : ∑ i, part p i = n := by
      rw [← List.sum_ofFn]
      change (List.ofFn p.parts.toList.get).sum = n
      rw [List.ofFn_get,← Multiset.sum_coe,Multiset.coe_toList,p.parts_sum]
    rw [Multiset.sum_coe,List.sum_ofFn,Finset.sum_add_distrib,hparts]
    rw [(Finset.mem_finsuppAntidiag.mp a.property).1]

abbrev Profile (n : ℕ) := Nat.Partition n → ℚ

def transform {n : ℕ} (d : ℕ) (f : Profile n) : Profile (n+d) := fun q =>
  ∑ p : Nat.Partition n, f p * ∑ a : Alloc p d, if shape p a = q then weight p a else 0

def rowScale (n : ℕ) : ℚ := (2:ℚ)^n * n.factorial

def row (n : ℕ) : Profile n := fun p => rowScale n / (2^p.parts.card * z n p.parts)

def col (n : ℕ) : Profile n := fun p => (-1:ℚ)^(n+p.parts.card) * n.factorial / z n p.parts

def hall {n : ℕ} (f g : Profile n) : ℚ :=
  ∑ p : Nat.Partition n, f p * g p * (2^p.parts.card * z n p.parts)

def projection {n : ℕ} (f g : Profile n) : ℚ := hall f g / hall g g

def mobius : PowerSeries ℚ := X * (invOneSubPow ℚ 1).val

def density {n : ℕ} (p : Nat.Partition n) : ℚ := 2^p.parts.card * z n p.parts

theorem main :
    mobius * (1-X) = X ∧
    (∀ r j : ℕ, 0 < r → coeff j (mobius^r) =
      if r ≤ j then ((j-1).choose (r-1) : ℚ) else 0) ∧
    (∀ n d : ℕ, ∀ f : Profile n, ∀ g : Profile (n+d),
      projection (transform d f) g =
        (∑ p : Nat.Partition n, f p * ∑ a : Alloc p d,
          weight p a * g (shape p a) * density (shape p a)) / hall g g) ∧
    (∀ n d : ℕ, 0 < n →
      projection (transform d (row n)) (row (n+d)) =
        ((n+d-1).choose (n-1) : ℚ) * Nat.doubleFactorial (2*n-1) /
          Nat.doubleFactorial (2*(n+d)-1)) ∧
    (∀ n d : ℕ, 0 < n →
      projection (transform d (col n)) (col (n+d)) =
        (-1:ℚ)^(n+(n+d)) * ((n+d-1).choose (n-1) : ℚ) * (n+1).factorial /
          (n+d+1).factorial) := by
  sorry

end
end OMA.S_mo_393308
