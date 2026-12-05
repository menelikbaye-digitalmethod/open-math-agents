import OMAStatements.S_oeis_a259488

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a259488_R1

open OMA.S_oeis_a259488

/-- A lower count for the nested prime condition when the first candidate is
prime or has smallest prime factor close to its square root. The constant is
uniform in the closeness parameter. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ m B : ℕ, 1 ≤ m → ∃ N : ℕ, B ≤ N ∧
    N ≤ ((Finset.Ico N (2 * N)).filter fun k =>
      (pr (pr k) + 2).Prime ∧
      m ^ 2 * (pr k + 2) ≤ (m + 1) ^ 2 * (pr k + 2).minFac ^ 2).card *
      (C * (N.log2 + 1) ^ 2)

/-- The first candidate's almost-square composite exceptions can be made
arbitrarily sparse at the lower count's scale. This bound ignores the nested
prime condition. -/
def H2 : Prop :=
  ∀ C : ℕ, 0 < C → ∃ m B : ℕ, 1 ≤ m ∧ ∀ N : ℕ, B ≤ N →
    ((Finset.Ico N (2 * N)).filter fun k =>
      ¬(pr k + 2).Prime ∧
      m ^ 2 * (pr k + 2) ≤ (m + 1) ^ 2 * (pr k + 2).minFac ^ 2).card *
      (C * (N.log2 + 1) ^ 2) < N

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259488.main := by
  intro hlower hupper
  apply Set.infinite_of_not_bddAbove
  rintro ⟨K, hK⟩
  obtain ⟨C, hC, hlarge⟩ := hlower
  obtain ⟨m, B, hm, hsmall⟩ := hupper C hC
  obtain ⟨N, hN, hgood⟩ := hlarge m (max B (K + 1)) hm
  let candidates := (Finset.Ico N (2 * N)).filter fun k =>
    (pr (pr k) + 2).Prime ∧
      m ^ 2 * (pr k + 2) ≤ (m + 1) ^ 2 * (pr k + 2).minFac ^ 2
  let exceptions := (Finset.Ico N (2 * N)).filter fun k =>
    ¬(pr k + 2).Prime ∧
      m ^ 2 * (pr k + 2) ≤ (m + 1) ^ 2 * (pr k + 2).minFac ^ 2
  have hbad : exceptions.card * (C * (N.log2 + 1) ^ 2) < N := hsmall N (by omega)
  have hcard : exceptions.card < candidates.card := by
    by_contra! h
    exact (not_lt_of_ge (hgood.trans (Nat.mul_le_mul_right _ h))) hbad
  obtain ⟨k, hk, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hinterval, hsecond, hrough⟩ := Finset.mem_filter.mp hk
  have hfirst : (pr k + 2).Prime :=
    not_not.mp (fun h => hnot (Finset.mem_filter.mpr ⟨hinterval, h, hrough⟩))
  have hlate := (Finset.mem_Ico.mp hinterval).1
  have hmem : k ∈ {k : ℕ | T k} := ⟨by omega, hfirst, hsecond⟩
  exact (not_lt_of_ge (hK hmem)) (by omega)

end OMA.R_oeis_a259488_R1
