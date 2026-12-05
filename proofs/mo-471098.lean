import OMAStatements.S_mo_471098

open OMA.S_mo_471098

def x : Fin 12 → Bool := fun i => i = 0
def u : Fin 12 → Bool := fun i => i = 1
def w : Fin 12 → Bool := fun i => i = 2

set_option maxRecDepth 100000 in
lemma F : ∀ a ∈ [u, w], ∀ b : Fin 12 → Bool, 20 < 2 * cnt b true →
    (∀ i, a i ≠ b i → a i = x i) → b = fun i : Fin 12 => i ≠ 0 := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471098.main) := fun h => by
  have m (a) (e : 12 + 2 * 4 < 2 * cnt a false) : a ∈ SetA 12 4 := e
  obtain ⟨f, hB, hinj, hflip⟩ := h 12 4 (by omega) (by omega) x (m x (by decide))
  have A (a) (k : a ∈ [u, w]) (e) := F a k _ (hB a (m a e)) (hflip a (m a e))
  exact absurd (hinj (m u (by decide)) (m w (by decide))
    ((A u (by simp) (by decide)).trans (A w (by simp) (by decide)).symm)) (by decide)
