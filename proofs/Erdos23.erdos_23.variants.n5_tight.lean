import FormalConjectures.ErdosProblems.«23»
import Mathlib.Logic.Equiv.Fin.Basic

open SimpleGraph

theorem OMA.solution : type_of% @Erdos23.erdos_23.variants.n5_tight := by
  classical
  let e : Fin 5 × Fin 5 ≃ Fin 25 := finProdFinEquiv
  let G : SimpleGraph (Fin 25) := fromRel fun x y => (e.symm x).1 + 1 = (e.symm y).1
  let v (p : Fin 5 × Fin 5) (i : Fin 5) : Fin 25 := e (i, ![p.1, p.2, p.1, p.2, p.1 + p.2] i)
  refine ⟨G, fun t ht => ?_, fun H _ ⟨c⟩ => ?_⟩
  · obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.mp ht
    simp only [G, fromRel_adj] at hxy hxz hyz
    exact (by decide +kernel : ∀ a b c : Fin 5, (a + 1 = b ∨ b + 1 = a) →
      (a + 1 = c ∨ c + 1 = a) → ¬(b + 1 = c ∨ c + 1 = b)) _ _ _ hxy.2 hxz.2 hyz.2
  · have hadj : ∀ p i, G.Adj (v p i) (v p (i + 1)) := by
      simp only [G, fromRel_adj, v, e]; decide +kernel
    have hrec {p q : Fin 5 × Fin 5} {i j : Fin 5}
        (h : s(v p i, v p (i + 1)) = s(v q j, v q (j + 1))) : p = q := by
      rcases Sym2.eq_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        (have := e.injective hx; have := e.injective hy
         fin_cases i <;> fin_cases j <;> simp_all [v, Prod.ext_iff])
    have om (p : Fin 5 × Fin 5) : ∃ i, s(v p i, v p (i + 1)) ∈ G.edgeFinset \ H.edgeFinset := by
      obtain ⟨i, hi⟩ := (by decide +kernel : ∀ f : Fin 5 → Fin 2, ∃ i, f i = f (i + 1)) (c ∘ v p)
      exact ⟨i, Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr (hadj p i), fun h => c.valid (mem_edgeFinset.mp h) hi⟩⟩
    choose idx hidx using om
    convert (by
      simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
        Fintype.card_le_of_injective
          (fun p => (⟨s(v p (idx p), v p (idx p + 1)), hidx p⟩ : ↥(G.edgeFinset \ H.edgeFinset)))
          fun _ _ h => hrec (congrArg Subtype.val h))
