import Mathlib

namespace OMA.S_mo_237401

def valid (E : Finset (Fin 2 × Fin 2)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2

instance (E : Finset (Fin 2 × Fin 2)) : Decidable (valid E) := by
  unfold valid
  infer_instance

/-- Source: https://mathoverflow.net/questions/237401
On two labeled vertices per side, exactly six nonempty bipartite edge sets have
maximum degree at most one, and none contains all four possible edges. These
are the six nonempty matchings, with no 4-cycle; the embedding and graph-cycle
interpretation are not formalized. This is only the n=2, k=1 case. -/
theorem main :
    (Finset.univ.powerset.filter (fun E => valid E ∧ E.Nonempty)).card = 6 ∧
    ∀ E : Finset (Fin 2 × Fin 2), valid E → E ≠ Finset.univ := by
  sorry

end OMA.S_mo_237401