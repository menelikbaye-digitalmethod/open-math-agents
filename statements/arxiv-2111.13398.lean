import Mathlib

/-!
# Tate cohomology of the integral Tate twist at a real place

Alexey Beshenov, *Zeta-values of one-dimensional arithmetic schemes at
strictly negative integers*, Proposition 4.1, proof, case 1.
https://arxiv.org/abs/2111.13398

On ℤ(n), complex conjugation acts by the sign determined by n. In the
two-periodic resolution of the order-two Galois group, the even cycles are
the kernel of the difference map and the odd cycles are the kernel of the
norm. The resulting groups have order two when the degree and twist have
the same parity and are trivial otherwise.
-/

namespace OMA.S_arxiv_2111_13398

def conjugationSign (n : ℤ) : ℤ := if Even n then 1 else -1

/-- Homology of two consecutive maps in the periodic resolution.
The comap regards the image of the incoming map as a subgroup of cycles. -/
def periodicHomology (incoming outgoing : ℤ) : Type :=
  (AddMonoidHom.mulLeft outgoing).ker ⧸
    (AddMonoidHom.mulLeft incoming).range.comap
      (AddMonoidHom.mulLeft outgoing).ker.subtype

instance (incoming outgoing : ℤ) : AddCommGroup (periodicHomology incoming outgoing) :=
  inferInstanceAs (AddCommGroup
    ((AddMonoidHom.mulLeft outgoing).ker ⧸
      (AddMonoidHom.mulLeft incoming).range.comap
        (AddMonoidHom.mulLeft outgoing).ker.subtype))

def periodicHomologyIs (incoming outgoing : ℤ) (m : ℕ) : Prop :=
  Nonempty (periodicHomology incoming outgoing ≃+ ZMod m)

def tateRealPlaceIs (n i : ℤ) (m : ℕ) : Prop :=
  periodicHomologyIs
    (if Even i then 1 + conjugationSign n else 1 - conjugationSign n)
    (if Even i then 1 - conjugationSign n else 1 + conjugationSign n) m

theorem main : ∀ n : ℤ,
    tateRealPlaceIs n 0 (if Even n then 2 else 1) ∧
    tateRealPlaceIs n (-1) (if Even n then 1 else 2) := by
  sorry

end OMA.S_arxiv_2111_13398
