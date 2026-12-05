import Mathlib

namespace OMA.S_arxiv_2001_00389

/-- The entries away from the diagonal of an adjacency matrix. -/
abbrev Edge (n : ℕ) := { e : Fin n × Fin n // e.1 ≠ e.2 }

/-- An asymmetric input selects one source for each receiving cell. -/
def inputVector {R : Type*} [Zero R] [One R] {n : ℕ} (f : Fin n → Fin n) :
    Edge n → R := fun e => if f e.1.1 = e.1.2 then 1 else 0

/-- Minimal networks, represented by their input maps. Independence of the
off-diagonal columns is equivalent to independence of the full adjacency matrices
together with the identity: every adjacency matrix has constant row sum one. -/
def MinimalNetwork (n k : ℕ) :=
  { f : Fin k → Fin n → Fin n // LinearIndependent ℝ
    (fun i => (inputVector (f i) : Edge n → ℝ)) }

def edgeMap {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  ⟨(σ e.1.1, σ e.1.2), fun h => e.2 (σ.injective h)⟩

def relabel {R : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Edge n → R) : Edge n → R :=
  fun e => v (edgeMap σ e)

def networkSpan {n k : ℕ} (f : MinimalNetwork n k) : Submodule ℝ (Edge n → ℝ) :=
  Submodule.span ℝ (Set.range fun i => inputVector (f.1 i))

/-- ODE-equivalence by the linear-equivalence criterion, allowing cell relabeling. -/
def odeSetoid (n k : ℕ) : Setoid (MinimalNetwork n k) where
  r f g := ∃ σ : Equiv.Perm (Fin n), ∀ v,
    v ∈ networkSpan f ↔ relabel σ v ∈ networkSpan g
  iseqv := by
    constructor
    · intro f
      exact ⟨Equiv.refl _, fun _ => Iff.rfl⟩
    · rintro f g ⟨σ, hσ⟩
      refine ⟨σ.symm, fun v => ?_⟩
      have hv : relabel σ (relabel σ.symm v) = v := by
        funext e
        change v (edgeMap σ.symm (edgeMap σ e)) = v e
        congr 1
        apply Subtype.ext
        exact Prod.ext (σ.symm_apply_apply _) (σ.symm_apply_apply _)
      simpa only [hv] using (hσ (relabel σ.symm v)).symm
    · rintro f g h ⟨σ, hσ⟩ ⟨τ, hτ⟩
      exact ⟨τ.trans σ, fun v => (hσ v).trans (hτ (relabel σ v))⟩

abbrev ODEClass (n k : ℕ) := Quotient (odeSetoid n k)

/--
Manuela Aguiar, Ana Dias, and Pedro Soares, *Classification of Networks with
Asymmetric Inputs*, arXiv:2001.00389v1, §9 (https://arxiv.org/abs/2001.00389).

The two conjectured estimates for the number of ODE-classes of minimal networks
are the binomial lower bound and symmetry under replacing the number of inputs
by its complement in the maximum possible number.
-/
theorem main : ∀ (n k : ℕ), 0 < n → k ≤ n * (n - 1) →
    (n * (n - 1)).choose k ≤ Nat.card (ODEClass n k) ∧
    Nat.card (ODEClass n k) = Nat.card (ODEClass n (n * (n - 1) - k)) := by sorry

end OMA.S_arxiv_2001_00389
