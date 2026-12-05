import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R1

/-!
# Dyadic Golomb rulers for Erdos 1191(ii), hypothesis H1

The hypothesis asks for d and K such that every horizon N carries a set of
integers in [1,N] whose prefixes are square-root dense up to a power of the
logarithm, and in which two ordered pairs drawn from dyadic blocks never make
the same difference.

The split is the block-by-block construction and the assembly. The first
hypothesis builds a family of rulers, one in each dyadic block: each has
distinct internal differences, shares no positive difference with an earlier
ruler, and has square-root size in its block up to a polynomial. The second
assembles such a family into the finite set at each horizon with the prefix
estimate. The difference condition of the target compares pairs that share a
dyadic block, so the rulers settle it once the two pairs are placed in one
ruler or in two.
-/

-- Credit: @DataCraftsmanAU

namespace OMA.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1
open Finset Set

/-- One ruler per dyadic block: a set inside `Ico (2^j) (2^(j+1))` whose
ordered pairs give distinct differences, sharing no positive difference with
an earlier ruler, of square-root size in the block up to a polynomial. -/
def H1 : Prop :=
  ∃ d J : ℕ, ∃ B : ℕ → Finset ℕ,
    (∀ j, B j ⊆ Finset.Ico (2^j) (2^(j+1))) ∧
    (∀ j, ∀ a ∈ B j, ∀ b ∈ B j, ∀ u ∈ B j, ∀ v ∈ B j,
      b < a → v < u → a - b = u - v → a = u ∧ b = v) ∧
    (∀ i j, i < j → ∀ a ∈ B i, ∀ b ∈ B i, ∀ u ∈ B j, ∀ v ∈ B j,
      b < a → v < u → a - b = u - v → False) ∧
    ∀ j, J ≤ j → 2^j ≤ (B j).card^2 * (j+1)^(2*(d+1))

/-- A family of rulers assembles: at each horizon the truncated union is a
subset of `[1,N]`, its prefixes meet the counting estimate with two extra
logarithms, and every one of its points comes from a ruler. -/
def H2 : Prop :=
  ∀ B : ℕ → Finset ℕ, ∀ d J : ℕ,
    (∀ j, B j ⊆ Finset.Ico (2^j) (2^(j+1))) →
    (∀ j, J ≤ j → 2^j ≤ (B j).card^2 * (j+1)^(2*(d+1))) →
    ∃ K : ℕ, ∀ N, ∃ S ∈ (Finset.Icc 1 N).powerset,
      (∀ k ∈ Finset.Icc K N,
        k ≤ (S.filter (fun x => x ≤ k)).card^2 * (1 + Nat.log 2 k)^(2*(d+2))) ∧
      ∀ a ∈ S, ∃ j, a ∈ (B j : Set ℕ)

/-- A point of a ruler sits in the block that indexes it, so its log is that
index. -/
lemma rulerLog (B : ℕ → Finset ℕ)
    (hloc : ∀ j, B j ⊆ Finset.Ico (2^j) (2^(j+1)))
    {a : ℕ} (h : ∃ j, a ∈ (B j : Set ℕ)) :
    ∃ j, a ∈ B j ∧ Nat.log 2 a = j := by
  obtain ⟨j, hj⟩ := h
  have hmem := Finset.mem_coe.mp hj
  have hIco := Finset.mem_Ico.mp (hloc j hmem)
  exact ⟨j, hmem, Nat.log_eq_of_pow_le_of_lt_pow hIco.1 hIco.2⟩

/-- The rulers of H1, assembled as H2, give the finite packing hypothesis. -/
theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_ii_R1.H1 := by
  intro hRulers hBuild
  obtain ⟨d, J, B, hloc, hSame, hCross, hDens⟩ := hRulers
  obtain ⟨K, hAt⟩ := hBuild B d J hloc hDens
  refine ⟨2*(d+2), K, fun N => ?_⟩
  obtain ⟨S, hS, hCount, hFrom⟩ := hAt N
  refine ⟨S, hS, hCount, ?_⟩
  intro a ha b hb u hu v hv hab huv hla hlu hdif
  obtain ⟨i, hai, hli⟩ := rulerLog B hloc (hFrom a ha)
  obtain ⟨j, hbj, hlj⟩ := rulerLog B hloc (hFrom b hb)
  obtain ⟨l, hul, hll⟩ := rulerLog B hloc (hFrom u hu)
  obtain ⟨m, hvm, hlm⟩ := rulerLog B hloc (hFrom v hv)
  have hij : i = j := by rw [← hli, ← hlj, hla]
  have hmid : l = m := by rw [← hll, ← hlm, hlu]
  have hb_i : b ∈ B i := by rwa [hij]
  have hv_l : v ∈ B l := by rwa [hmid]
  rcases Nat.lt_trichotomy i l with hil | hie | hli
  · exact (hCross i l hil a hai b hb_i u hul v hv_l hab huv hdif).elim
  · subst hie
    exact hSame i a hai b hb_i u hul v hv_l hab huv hdif
  · exact (hCross l i hli u hul v hv_l a hai b hb_i huv hab hdif.symm).elim

end OMA.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1
