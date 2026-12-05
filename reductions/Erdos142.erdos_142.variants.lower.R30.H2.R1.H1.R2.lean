import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R1

/-! Embed a large color class in the cyclic group of order 4N+1.
A cyclic progression confined to the initial quarter lifts to an ordinary
progression, possibly in reverse order. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R2

open Filter Real

/-- A quantitative cyclic density theorem, with residues represented by naturals. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → (k % 3 = 1 ∨ k % 3 = 2) → ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.range (4*N+1) →
      (N : ℝ) ≤ (log N)^4 * A.card →
      ∃ b s : ℕ, 0 < s ∧ s < 4*N+1 ∧
        ∀ j < k, (b+j*s) % (4*N+1) ∈ A

/-- Rectify a modular progression confined to a short interval. Consecutive
integer differences are congruent and lie in an interval shorter than the modulus. -/
def H2 : Prop :=
  ∀ N k b s : ℕ, 2 ≤ k → 0 < s → s < 4*N+1 →
    (∀ j < k, (b+j*s) % (4*N+1) ∈ Finset.Icc 1 N) →
    ∃ a d : ℕ, 0 < d ∧ ∀ j < k, ∃ i < k, a+j*d = (b+i*s) % (4*N+1)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R1.H1 := by
  classical
  intro hcyc hlift k hk hmod
  filter_upwards [hcyc k hk hmod, eventually_ge_atTop (1 : ℕ)] with N hN hpos
  intro m hm B hcover
  let A (c : Fin m) := (Finset.Icc 1 N).filter fun x => x ∈ B c
  have hsub : Finset.Icc 1 N ⊆ Finset.univ.biUnion A := by
    intro x hx
    obtain ⟨c, hc⟩ := hcover x hx
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx,hc⟩⟩
  have hsum : N ≤ ∑ c, (A c).card := by
    simpa using (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
  obtain ⟨c₀, _⟩ := hcover 1 (Finset.mem_Icc.mpr ⟨le_rfl,hpos⟩)
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ (fun c => (A c).card)
    ⟨c₀, Finset.mem_univ _⟩
  have hcard : N ≤ m * (A c).card := by
    apply hsum.trans
    simpa using Finset.sum_le_sum hc
  have hmem {x} (hx : x ∈ A c) := (Finset.mem_filter.mp hx).1
  obtain ⟨b,s,hs,hlt,hterms⟩ := hN (A c) (by
    intro x hx
    have := (Finset.mem_Icc.mp (hmem hx)).2
    exact Finset.mem_range.mpr (by omega)) ((by exact_mod_cast hcard :
      (N : ℝ) ≤ m * (A c).card).trans (mul_le_mul_of_nonneg_right hm (by positivity)))
  obtain ⟨a,d,hd,ha⟩ := hlift N k b s (by omega) hs hlt fun j hj => hmem (hterms j hj)
  refine ⟨c,a,d,hd,?_⟩
  intro j hj
  obtain ⟨i,hi,he⟩ := ha j hj
  rw [he]
  exact (Finset.mem_filter.mp (hterms i hi)).2

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R2
