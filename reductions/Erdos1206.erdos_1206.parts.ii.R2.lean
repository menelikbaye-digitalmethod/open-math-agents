import FormalConjectures.ErdosProblems.«1206»

-- Reduction Erdos1206.erdos_1206.parts.ii.R2 of Erdős Problem 1206 — ii
-- Credit: @palvimaki
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Finitary core and compactness for Erdős Problem 1206 (part ii)

The target asks for one infinite set `A` of positive lower density whose cubes form a Sidon set.

* `H1` is purely finitary. There are `K ≥ 1` and `N0` such that for every bound `N1` some finite cube-Sidon set `S`
  is `K`-dense on every initial segment: `M ≤ K * |S ∩ [0, M)|` for all `M` with `N0 ≤ M ≤ N` for some `N ≥ N1`.
  Only one finite set per bound is required. Different bounds give unrelated sets.
* `H2` is the compactness step: a sequence of such finite sets gives one infinite set with the same Sidon property
  and the same counting bound `N ≤ K * |A ∩ [0, N)|` for all `N ≥ N0`.
-/

namespace OMA.R_Erdos1206_erdos_1206_parts_ii_R2

open Filter
open scoped Classical

/-- Finitary core: there are `K ≥ 1` and `N0` such that for every bound `N1` there is a finite cube-Sidon set `S`
that is `K`-dense on every initial segment `[0, M)` with `N0 ≤ M ≤ N` for some `N ≥ N1`. -/
def H1 : Prop :=
  ∃ K N0 : ℕ, 1 ≤ K ∧ ∀ N1 : ℕ, ∃ N : ℕ, ∃ S : Finset ℕ, N1 ≤ N ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
    ∀ M : ℕ, N0 ≤ M → M ≤ N → M ≤ K * ((Finset.range M).filter (· ∈ S)).card

/-- Compactness: a sequence of finite cube-Sidon sets `(S n)`, where `S n` is `K`-dense on every initial segment
`[0, M)` with `M ≤ g n` and `n ≤ g n`, gives one infinite set `A` that is cube-Sidon and satisfies
`N ≤ K * |A ∩ [0, N)|` for all `N ≥ N0`. -/
def H2 : Prop :=
  ∀ K N0 : ℕ, 1 ≤ K → ∀ g : ℕ → ℕ, ∀ S : ℕ → Finset ℕ,
    (∀ n : ℕ, n ≤ g n ∧
      (∀ a ∈ S n, ∀ b ∈ S n, ∀ c ∈ S n, ∀ d ∈ S n,
        a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
      ∀ M : ℕ, N0 ≤ M → M ≤ g n → M ≤ K * ((Finset.range M).filter (· ∈ S n)).card) →
    ∃ A : Set ℕ,
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
      ∀ N : ℕ, N0 ≤ N → N ≤ K * ((Finset.range N).filter (· ∈ A)).card

private lemma partialDensity_eq_range_div (A : Set ℕ) (N : ℕ) :
    A.partialDensity Set.univ N = (((Finset.range N).filter (· ∈ A)).card : ℝ) / (N : ℝ) := by
  unfold Set.partialDensity
  have h1 : ((A ∩ Set.univ) ∩ Set.Iio N).ncard = ((Finset.range N).filter (· ∈ A)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [Set.mem_Iio, Finset.mem_range]
    tauto
  have h2 : (Set.univ ∩ Set.Iio N).ncard = N := by
    rw [Set.univ_inter]
    have : Set.Iio N = ((Finset.range N : Finset ℕ) : Set ℕ) := by
      ext x
      simp [Set.mem_Iio]
    rw [this, Set.ncard_coe_finset, Finset.card_range]
  rw [h1, h2]

theorem main : H1 → H2 → type_of% @Erdos1206.erdos_1206.parts.ii := by
  rintro ⟨K, N0, hK1, hK⟩ h2
  choose g S hg1 hg2 using hK
  obtain ⟨A, hAsid, hcount⟩ := h2 K N0 hK1 g S fun n => ⟨hg1 n, hg2 n⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · intro hfin
    obtain ⟨M, hM⟩ := hfin.bddAbove
    set N : ℕ := max N0 (K * (M + 1) + 1)
    have hN0 : N0 ≤ N := le_max_left _ _
    have hsub : (Finset.range N).filter (· ∈ A) ⊆ Finset.range (M + 1) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_range]
      have hxM : x ≤ M := hM hx.2
      omega
    have hcard_le : ((Finset.range N).filter (· ∈ A)).card ≤ M + 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_range (M + 1))
    have hNle := hcount N hN0
    have hKmul : K * ((Finset.range N).filter (· ∈ A)).card ≤ K * (M + 1) :=
      Nat.mul_le_mul_left K hcard_le
    have hbig : K * (M + 1) + 1 ≤ N := le_max_right _ _
    omega
  · unfold Set.lowerDensity
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hinv_pos : (0 : ℝ) < 1 / (K : ℝ) := by positivity
    have hle_liminf : 1 / (K : ℝ) ≤ atTop.liminf (fun N : ℕ => A.partialDensity Set.univ N) := by
      refine Filter.le_liminf_of_le ?_ ?_
      · exact Filter.IsBoundedUnder.isCoboundedUnder_ge
          ⟨(1 : ℝ), Filter.eventually_map.mpr (Filter.Eventually.of_forall fun N => Set.partialDensity_le_one A Set.univ N)⟩
      · filter_upwards [eventually_ge_atTop (max N0 1)] with N hN
        have hN0 : N0 ≤ N := (le_max_left _ _).trans hN
        have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
        rw [partialDensity_eq_range_div, div_le_div_iff₀ hK_pos hN_pos, one_mul]
        have hmul : N ≤ ((Finset.range N).filter (· ∈ A)).card * K := by
          simpa [Nat.mul_comm] using hcount N hN0
        exact_mod_cast hmul
    exact hinv_pos.trans_le hle_liminf
  · unfold IsSidon
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq
    obtain ⟨a, ha, rfl⟩ := hi₁
    obtain ⟨c, hc, rfl⟩ := hj₁
    obtain ⟨b, hb, rfl⟩ := hi₂
    obtain ⟨d, hd, rfl⟩ := hj₂
    rcases hAsid a ha b hb c hc d hd heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

end OMA.R_Erdos1206_erdos_1206_parts_ii_R2
