import OMAReductions.R_opg_seymours_self_minor_conjecture_R1
import Mathlib

namespace A9SeyH2

open OMA.S_opg_seymours_self_minor_conjecture

theorem twins (V : Type) [Infinite V] (G : SimpleGraph V) (F : Finset V)
    (hF : ∀ u v : V, G.Adj u v → u ∈ F ∨ v ∈ F) :
    ∃ t : ℕ → V, Function.Injective t ∧ (∀ i, t i ∉ F) ∧
      ∀ i j x, G.Adj (t i) x → G.Adj (t j) x := by
  classical
  have : Infinite {v : V // v ∉ F} := by
    have : (↑F : Set V)ᶜ.Infinite := F.finite_toSet.infinite_compl
    exact this.to_subtype
  let f : {v : V // v ∉ F} → Finset F := fun v => Finset.univ.filter (fun x : F => G.Adj v.1 x.1)
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  let e := Infinite.natEmbedding (f ⁻¹' {y})
  have hfe : ∀ i, f (e i).1 = y := by
    intro i
    exact Set.mem_singleton_iff.mp (Set.mem_preimage.mp (e i).2)
  refine ⟨fun i => (e i).1.1, ?_, fun i => (e i).1.2, ?_⟩
  · intro i j h
    exact e.injective (Subtype.ext (Subtype.ext h))
  · intro i j x hx
    have hxF : x ∈ F := by
      rcases hF _ _ hx with h | h
      · exact absurd h (e i).1.2
      · exact h
    have hmem : (⟨x, hxF⟩ : F) ∈ f (e i).1 := by
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx
    rw [hfe i, ← hfe j] at hmem
    simpa [f] using hmem

theorem singleton_connected {V : Type} (G : SimpleGraph V) (a : V) :
    (G.induce ({a} : Set V)).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun x y => ?_, ⟨⟨a, rfl⟩⟩⟩
  have hx : x.1 = a := Set.mem_singleton_iff.mp x.2
  have hy : y.1 = a := Set.mem_singleton_iff.mp y.2
  have : x = y := Subtype.ext (by rw [hx, hy])
  subst this
  exact SimpleGraph.Reachable.refl _

theorem solution : ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    (∃ F : Finset V, ∀ u v : V, G.Adj u v → u ∈ F ∨ v ∈ F) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  intro V _ _ G ⟨F, hF⟩
  obtain ⟨t, ht, htF, htw⟩ := twins V G F hF
  let σ : V → V := fun v => if v ∈ Set.range t then t (Function.invFun t v + 1) else v
  have hσt : ∀ i, σ (t i) = t (i + 1) := by
    intro i
    simp only [σ, Set.mem_range_self, if_true, Function.leftInverse_invFun ht i]
  have hσo : ∀ v, v ∉ Set.range t → σ v = v := by
    intro v hv
    simp only [σ, if_neg hv]
  have hnoedge : ∀ i j, ¬ G.Adj (t i) (t j) := by
    intro i j h
    rcases hF _ _ h with h' | h'
    · exact htF i h'
    · exact htF j h'
  have hσinj : Function.Injective σ := by
    intro a b hab
    by_cases ha : a ∈ Set.range t <;> by_cases hb : b ∈ Set.range t
    · obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, rfl⟩ := hb
      rw [hσt, hσt] at hab
      have := ht hab
      rw [show i = j by omega]
    · obtain ⟨i, rfl⟩ := ha
      rw [hσt, hσo b hb] at hab
      exact absurd ⟨i + 1, hab⟩ hb
    · obtain ⟨j, rfl⟩ := hb
      rw [hσt, hσo a ha] at hab
      exact absurd ⟨j + 1, hab.symm⟩ ha
    · rw [hσo a ha, hσo b hb] at hab
      exact hab
  have hσadj : ∀ u v, G.Adj u v → G.Adj (σ u) (σ v) := by
    intro u v huv
    by_cases hu : u ∈ Set.range t <;> by_cases hv : v ∈ Set.range t
    · obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      exact absurd huv (hnoedge i j)
    · obtain ⟨i, rfl⟩ := hu
      rw [hσt, hσo v hv]
      exact htw i (i + 1) v huv
    · obtain ⟨j, rfl⟩ := hv
      rw [hσt, hσo u hu]
      exact (htw j (j + 1) u huv.symm).symm
    · rw [hσo u hu, hσo v hv]
      exact huv
  refine ⟨fun v => {σ v}, ⟨fun v => singleton_connected G (σ v), ?_, ?_⟩, ?_⟩
  · intro u v huv
    exact Set.disjoint_singleton.mpr (fun h => huv (hσinj h))
  · intro u v huv
    exact ⟨σ u, rfl, σ v, rfl, hσadj u v huv⟩
  · left
    refine ⟨t 0, fun v hv => ?_⟩
    have h0 : t 0 = σ v := Set.mem_singleton_iff.mp hv
    by_cases hvr : v ∈ Set.range t
    · obtain ⟨i, rfl⟩ := hvr
      rw [hσt] at h0
      have := ht h0
      omega
    · rw [hσo v hvr] at h0
      exact hvr ⟨0, h0⟩

end A9SeyH2

theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R1.H2 := A9SeyH2.solution
