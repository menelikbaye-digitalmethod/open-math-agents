import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R1

open Filter Real

/-- A half-dense interval set covers the interval by logarithmically many
translates. Signed shifts are represented as differences of naturals.
Greedy covering removes a fixed fraction of the remaining points at each step. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → N ≤ 2 * A.card →
    ∃ s t : Fin ⌈8 * log (N : ℝ)⌉₊ → ℕ, ∀ x ∈ Finset.Icc 1 N,
      ∃ u, ∃ b ∈ A, x + s u = b + t u

/-- Full-interval van der Waerden estimate with a logarithmic factor
reserved for the translate labels. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 0 < k → ∀ᶠ N : ℕ in atTop,
    ∀ c : ℕ → Fin ⌈8 * log (N : ℝ)⌉₊ × Fin ⌈2 * log (N : ℝ) ^ (1 + ε)⌉₊,
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d ∈ Finset.Icc 1 N ∧ c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1.H2 := by
  classical
  rintro cover ⟨ε, hε, ram⟩
  refine ⟨ε, hε, ?_⟩
  intro j hj
  filter_upwards [cover, ram (5 ^ j) (by positivity), eventually_ge_atTop (1 : ℕ)]
    with N hc hr hN
  intro c A hA hhalf
  obtain ⟨s, t, hs⟩ := hc A hA hhalf
  have hone : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  let label (x : ℕ) := if h : x ∈ Finset.Icc 1 N then (hs x h).choose
    else (hs 1 hone).choose
  let point (x : ℕ) := if h : x ∈ Finset.Icc 1 N then (hs x h).choose_spec.choose else 0
  have spec (x : ℕ) (hx : x ∈ Finset.Icc 1 N) :
      point x ∈ A ∧ x + s (label x) = point x + t (label x) := by
    simpa only [point, label, dif_pos hx] using (hs x hx).choose_spec.choose_spec
  obtain ⟨a, d, hd, hm⟩ := hr (fun x => (label x, c (point x)))
  have ha : a ∈ Finset.Icc 1 N := by simpa using (hm 0 (by positivity)).1
  refine ⟨point a, d, hd, ?_⟩
  intro i hi
  obtain ⟨hx, he⟩ := hm i hi
  have hl := congrArg Prod.fst he
  change label (a + i * d) = label a at hl
  have hsx := (spec _ hx).2
  rw [hl] at hsx
  have hsa := (spec a ha).2
  have hp : point a + i * d = point (a + i * d) := by omega
  rw [hp]
  exact ⟨(spec _ hx).1, congrArg Prod.snd he⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R1
