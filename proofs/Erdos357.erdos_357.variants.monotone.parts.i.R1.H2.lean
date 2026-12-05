import OMAReductions.R_Erdos357_erdos_357_variants_monotone_parts_i_R1

-- Problem: Erdos357.erdos_357.variants.monotone.parts.i.R1.H2
-- Distinct sums over singletons force a monotone sequence to be injective, hence strictly
-- monotone, so the two extremal sets defining h and f coincide.

theorem OMA.solution : OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R1.H2 := by
  intro n
  unfold Erdos357.h Erdos357.f
  congr 1
  ext k
  constructor
  · rintro ⟨a, hr, hm, hd⟩
    refine ⟨a, hr, hm.strictMono_of_injective fun i j hij => ?_, hd⟩
    have h := hd (x₁ := {i}) (x₂ := {j}) (by simp [Set.ordConnected_singleton]) (by simp [Set.ordConnected_singleton]) (by simpa using hij)
    simpa using h
  · rintro ⟨a, hr, hm, hd⟩
    exact ⟨a, hr, hm.monotone, hd⟩
