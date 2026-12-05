import Mathlib
/-! # Almost elementary equivalence
https://mathoverflow.net/questions/267289

Uniform length cutoffs with an exponential counting bound and bounded overhead for a fixed context. Take V = Empty for sentences.
-/
namespace OMA.S_mo_267289
open FirstOrder Language Filter
variable {L : Language} {V : Type*}
noncomputable def common (M N : Type*) [L.Structure M] [L.Structure N] (s : Finset (L.Formula V)) := by
  classical
  exact s.filter (fun p => (∀ v : V → M, p.Realize v) ∧ (∀ v : V → N, p.Realize v))
def wrap (p : L.Formula V) : L.Formula V := ((BoundedFormula.falsum.imp p).imp .falsum)
theorem main : ∀ (M N : Type*) [Nonempty M] [L.Structure M] [L.Structure N]
    (len : L.Formula V → ℕ) (s : ℕ → Finset (L.Formula V))
    (hs : ∀ n p, p ∈ s n ↔ len p ≤ n) (b d : ℕ) (hb : 0 < b)
    (bound : ∀ n, (s n).card ≤ b^(n+1)) (overhead : ∀ p, len (wrap p) ≤ len p + d),
    ¬ Tendsto (fun n => ((common M N (s n)).card : ℝ) / (s n).card) atTop (nhds 1) := by sorry
end OMA.S_mo_267289
