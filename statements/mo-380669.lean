import Mathlib

namespace OMA.S_mo_380669

open MvPolynomial
noncomputable section

variable (k : Type*) [Field k]
abbrev Coordinates (n : ℕ) := MvPolynomial (Fin n ⊕ Fin 2) k
abbrev Base (n : ℕ) := MvPolynomial (Fin n) k

def project (n : ℕ) : Coordinates k n →ₐ[k] Base k n :=
  aeval (Sum.elim X (fun _ => 0))

def hypersurfaceMap {n : ℕ} (r : Coordinates k n) (hr : project k n r = 0) :
    (Coordinates k n ⧸ Ideal.span {r}) →ₐ[k] Base k n :=
  Ideal.Quotient.liftₐ _ (project k n) (by
    have h : Ideal.span {r} ≤ RingHom.ker (project k n).toRingHom :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hr)
    exact fun _ ha => h ha)

def conormalInjective {A S : Type*} [CommRing A] [CommRing S] [Algebra k A] [Algebra k S]
    (p : A →ₐ[k] S) : Prop :=
  letI := p.toRingHom.toAlgebra
  letI : IsScalarTower k A S := IsScalarTower.of_algHom p
  Function.Injective (KaehlerDifferential.kerCotangentToTensor k A S)

def retained (n : ℕ) (i : Fin n) : Coordinates k n := X (.inl i)

def killed (n : ℕ) (i : Fin 2) : Coordinates k n := X (.inr i)

def node : Coordinates k 2 :=
  killed k 2 0 * retained k 2 0 - killed k 2 1 * retained k 2 1

def quadric : Coordinates k 1 :=
  killed k 1 0 * retained k 1 0 - killed k 1 1 ^ 2

theorem main : ∀ (k : Type*) [Field k],
    conormalInjective k (hypersurfaceMap k (node k) (by simp [node, project, killed, retained])) ∧
    conormalInjective k (hypersurfaceMap k (quadric k) (by simp [quadric, project, killed, retained])) := by
  sorry

end
end OMA.S_mo_380669
