import Mathlib
/-! # Surveys of relational algebra and calculus
https://mathoverflow.net/questions/73611

Full-domain set semantics. Contexts are lists of columns represented by finite indices.
-/
namespace OMA.S_mo_73611
universe u v
abbrev Row (D : Type u) (n : ℕ) := Fin n → D
inductive Formula (R : ℕ → Type v) : ℕ → Type v where
| atom {n k} : R k → (Fin k → Fin n) → Formula R n
| equal {n} : Fin n → Fin n → Formula R n
| conj {n} : Formula R n → Formula R n → Formula R n
| neg {n} : Formula R n → Formula R n
| ex {n} : Formula R (n+1) → Formula R n
inductive Alg (D : Type u) (R : ℕ → Type v) : ℕ → Type (max u v) where
| table {k} : R k → Alg D R k
| diag : Alg D R 2
| pull {k n} : (Fin k → Fin n) → Alg D R k → Alg D R n
| meet {n} : Alg D R n → Alg D R n → Alg D R n
| compl {n} : Alg D R n → Alg D R n
| project {n} : Alg D R (n+1) → Alg D R n
variable {D : Type u} {R : ℕ → Type v}
def holds (I : ∀ k, R k → Set (Row D k)) : ∀ {n}, Formula R n → Row D n → Prop
| _, .atom r s, x => (x ∘ s) ∈ I _ r
| _, .equal i j, x => x i = x j
| _, .conj p q, x => holds I p x ∧ holds I q x
| _, .neg p, x => ¬ holds I p x
| _, .ex p, x => ∃ d : D, holds I p (Fin.cons d x)
def evalAlg (I : ∀ k, R k → Set (Row D k)) : ∀ {n}, Alg D R n → Set (Row D n)
| _, .table r => I _ r
| _, .diag => {x | x 0 = x 1}
| _, .pull s a => (fun x => x ∘ s) ⁻¹' evalAlg I a
| _, .meet a b => evalAlg I a ∩ evalAlg I b
| _, .compl a => (evalAlg I a)ᶜ
| _, .project a => (fun x => x ∘ Fin.succ) '' evalAlg I a
def compile : ∀ {n}, Formula R n → Alg D R n
| _, .atom r s => .pull s (.table r)
| _, .equal i j => .pull ![i,j] .diag
| _, .conj p q => .meet (compile p) (compile q)
| _, .neg p => .compl (compile p)
| _, .ex p => .project (compile p)
theorem main : (∀ (X Y : Type u) (f : X → Y), GaloisConnection (Set.image f) (Set.preimage f)) ∧
    ∀ (D : Type u) (R : ℕ → Type v) (I : ∀ k, R k → Set (Row D k)) (n) (p : Formula R n) (x : Row D n), holds I p x ↔ x ∈ evalAlg I (compile p) := by sorry
end OMA.S_mo_73611
