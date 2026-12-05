import Mathlib

/-! # Interpretation of homology of "non-commutative Koszul complex"
https://mathoverflow.net/questions/165691

In a basis `ι` of V, tensor chains are finite sums of words with coefficients in M;
word length is homological degree. The answer is Leibniz (Loday) homology of the
abelian Lie algebra V with the symmetric coefficient module associated to M.
We use the convention of the right-module action on the leading coefficient.
-/
namespace OMA.S_mo_165691
noncomputable section

variable {ι M : Type*} [AddCommGroup M]

def prepend (i : ι) : (List ι →₀ M) →+ (List ι →₀ M) :=
  Finsupp.embDomain.addMonoidHom ⟨List.cons i, List.cons_injective⟩

def differential (act : ι → M →+ M) : List ι → M → (List ι →₀ M)
  | [], _ => 0
  | i :: w, m => Finsupp.single w (act i m) - prepend i (differential act w m)

variable {k : Type*} [Field k] [Module k M]

/-- The summand in the Loday boundary that deletes letter `j`. Act by `j` on the
coefficient and bracket each preceding letter with `j`, using structure constants
`b a j` for `[a,j]`. Letters in the suffix `s` are unaffected. -/
def lodayFace (b : ι → ι → ι →₀ k) (act : ι → M →+ M) (j : ι) (s : List ι) :
    List ι → M → (List ι →₀ M)
  | [], m => Finsupp.single s (act j m)
  | a :: p, m => prepend a (lodayFace b act j s p m) +
      (b a j).sum (fun t c => Finsupp.single (t :: (p ++ s)) (c • m))

/-- Alternating sum of Loday faces of a Lie algebra with right module coefficients
(symmetric Leibniz coefficients), scanning the word with processed letters `p`.
The full Leibniz boundary starts with `p = []`. -/
def lodayBoundary (b : ι → ι → ι →₀ k) (act : ι → M →+ M) (p : List ι) :
    List ι → M → (List ι →₀ M)
  | [], _ => 0
  | j :: s, m => lodayFace b act j s p m - lodayBoundary b act (p ++ [j]) s m
termination_by w _ => w.length

/-- Chain-level identification in all degrees with Leibniz chains for the abelian
bracket, hence identification of their homologies. Moreover the variables act by zero
on these homologies, via explicit prepend homotopies. -/
theorem main : ∀ {k ι M : Type} [Field k] [AddCommGroup M] [Module k M]
    (action : ι → M →ₗ[k] M) (comm : ∀ i j m, action i (action j m) = action j (action i m)),
    let act := fun i => (action i).toAddMonoidHom
    ∃ D : (List ι →₀ M) →+ (List ι →₀ M),
      (∀ w m, D (Finsupp.single w m) = differential act w m) ∧
      (∀ w m, D (Finsupp.single w m) = lodayBoundary (fun _ _ => (0 : ι →₀ k)) act [] w m) ∧
      (∀ z, D (D z) = 0) ∧
      (∀ i z, D (prepend i z) + prepend i (D z) = Finsupp.mapRange (act i) (map_zero _) z) := by sorry

end
end OMA.S_mo_165691
