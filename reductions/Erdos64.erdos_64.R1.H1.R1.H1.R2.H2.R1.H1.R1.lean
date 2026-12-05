import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R1
open SimpleGraph

/-- Rooted square case: a 4-cycle exists, every dyadic cycle passes through r. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c) →
    cycleGraph 4 ⊑ G →
    (∀ k : ℕ, 2 ≤ k → ∀ c : (cycleGraph (2^k)).Copy G, r ∈ Set.range c) →
    ∃ (n k : ℕ) (c : (cycleGraph n).Copy G),
      3 ≤ n ∧ 2 ≤ k ∧ r ∈ Set.range c ∧ (n+1=2^k ∨ n+2=2^k)

/-- Rooted square-free case: the shortest dyadic cycle has length at least 8. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c) →
    (¬ cycleGraph 4 ⊑ G) →
    (∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2^k) ⊑ G) →
    (∀ k : ℕ, 3 ≤ k → ∀ c : (cycleGraph (2^k)).Copy G, r ∈ Set.range c) →
    ∃ (n k : ℕ) (c : (cycleGraph n).Copy G),
      7 ≤ n ∧ 3 ≤ k ∧ r ∈ Set.range c ∧ (n+1=2^k ∨ n+2=2^k)

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 V G _ _ r conn deg nb _ h36 hex hall
  have h36r : ∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c :=
    fun n hn c => h36 n hn c Iso.refl
  by_cases h4 : cycleGraph 4 ⊑ G
  · obtain ⟨n, k, c, a, b, m, e⟩ :=
      h1 V G r conn deg nb h36r h4 (fun k hk c => hall k hk c Iso.refl)
    exact ⟨n, k, c, Iso.refl, a, b, m, e⟩
  · obtain ⟨k, hk, hc⟩ := hex
    have hk3 : 3 ≤ k := by
      by_contra h
      have e : k = 2 := by omega
      subst e
      exact h4 hc
    obtain ⟨n, j, c, a, b, m, e⟩ :=
      h2 V G r conn deg nb h36r h4 ⟨k, hk3, hc⟩
        (fun k hk c => hall k (by omega) c Iso.refl)
    exact ⟨n, j, c, Iso.refl, by omega, by omega, m, e⟩

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R1