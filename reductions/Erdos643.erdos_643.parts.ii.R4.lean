import FormalConjectures.ErdosProblems.«643»

/-!
# Erdős 643 (ii): unique-shadow peeling and the 2-core

For a family `H` of `t`-sets call an edge *peelable* when one of its `(t - 1)`-subsets lies in no
other edge of `H`, and call the remaining edges the *2-core*: every `(t - 1)`-subset of a core
edge lies in at least two edges of `H`.

* Theorem A (`star_lower`, proved here): the `C(n - 1, t - 1)` sets of size `t` through a fixed
  vertex pairwise intersect, so they avoid repeated disjoint unions.
* Theorem B (`card_le_choose_add_core`, proved here): sending a peelable edge to a private
  `(t - 1)`-subset is injective, so `|H| ≤ C(n, t - 1) + |2-core of H|` for every family.
* `H1` (`t = 3`) and `H2` (`t ≥ 4`): the 2-core of an avoiding family is `o(C(n, t - 1))`.

With an extremal avoiding family these give `C(n-1,t-1) ≤ e(n) ≤ (1 + ε) C(n, t - 1)` eventually,
and the forcing threshold `e(n) + 1` is asymptotic to `C(n, t - 1)`.
-/

namespace OMA.R_Erdos643_erdos_643_parts_ii_R4

open Filter Asymptotics
open scoped Classical

/-- `t = 3`: the 2-core of a triple system without repeated disjoint unions has `o(n^2)` edges. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = 3) → ¬ H.HasRepeatedDisjointUnion →
      ((H.filter fun e => ∀ p ∈ e.powersetCard 2,
        2 ≤ (H.filter fun e' => p ⊆ e').card).card : ℝ) ≤ ε * (n.choose 2 : ℝ)

/-- `t ≥ 4`: the 2-core of an avoiding `t`-uniform family has `o(C(n, t - 1))` edges. -/
def H2 : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = t) → ¬ H.HasRepeatedDisjointUnion →
      ((H.filter fun e => ∀ p ∈ e.powersetCard (t - 1),
        2 ≤ (H.filter fun e' => p ⊆ e').card).card : ℝ) ≤ ε * (n.choose (t - 1) : ℝ)

/-- Theorem A: the star through a vertex avoids repeated disjoint unions. -/
theorem star_lower (t n : ℕ) (ht : 1 ≤ t) (htn : t ≤ n) :
    (n - 1).choose (t - 1) ≤
      Hypergraph.extremalNumber n t (fun H ↦ ¬ H.HasRepeatedDisjointUnion) := by
  have hn : 0 < n := by omega
  set v : Fin n := ⟨0, hn⟩ with hv
  set H : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard t).filter (fun e => v ∈ e) with hH
  have hfree : ¬ H.HasRepeatedDisjointUnion := by
    rintro ⟨A, hA, B, hB, -, -, -, -, hAB, -⟩
    simp only [hH, Finset.mem_filter] at hA hB
    exact Finset.disjoint_left.1 hAB hA.2 hB.2
  have hcard : H.card = (n - 1).choose (t - 1) := by
    have hbij : H.card = ((Finset.univ.erase v).powersetCard (t - 1)).card := by
      refine Finset.card_bij (fun e _ => e.erase v) ?_ ?_ ?_
      · intro e he
        simp only [hH, Finset.mem_filter, Finset.mem_powersetCard] at he
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.erase_subset_erase v (Finset.subset_univ e), ?_⟩
        rw [Finset.card_erase_of_mem he.2, he.1.2]
      · intro e₁ he₁ e₂ he₂ h
        simp only [hH, Finset.mem_filter] at he₁ he₂
        rw [← Finset.insert_erase he₁.2, ← Finset.insert_erase he₂.2, h]
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        have hvs : v ∉ s := fun h => by simpa using hs.1 h
        refine ⟨insert v s, ?_, ?_⟩
        · simp only [hH, Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self v s⟩
          rw [Finset.card_insert_of_notMem hvs, hs.2]
          omega
        · exact Finset.erase_insert hvs
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  have hsub : H ⊆ (Finset.univ : Finset (Fin n)).powersetCard t := Finset.filter_subset _ _
  unfold Hypergraph.extremalNumber
  refine Finset.le_sup (f := Finset.card) ?_
  convert (Finset.mem_filter (p := fun H : Finset (Finset (Fin n)) ↦ ¬ H.HasRepeatedDisjointUnion)).2
    ⟨Finset.mem_powerset.2 hsub, hfree⟩

/-- The peelable edges inject into the `k`-subsets of the ground set. -/
theorem card_peelable_le (n k : ℕ) (H : Finset (Finset (Fin n))) :
    (H.filter fun e => ∃ p ∈ e.powersetCard k,
      (H.filter fun e' => p ⊆ e').card = 1).card ≤ n.choose k := by
  set U := H.filter fun e => ∃ p ∈ e.powersetCard k,
    (H.filter fun e' => p ⊆ e').card = 1 with hU
  let f : Finset (Fin n) → Finset (Fin n) := fun e =>
    if h : ∃ p ∈ e.powersetCard k, (H.filter fun e' => p ⊆ e').card = 1 then h.choose else ∅
  have hf : ∀ e ∈ U, f e ∈ e.powersetCard k ∧ (H.filter fun e' => f e ⊆ e').card = 1 := by
    intro e he
    have h := (Finset.mem_filter.1 he).2
    simp only [f, dif_pos h]
    exact h.choose_spec
  have hmaps : ∀ e ∈ U, f e ∈ (Finset.univ : Finset (Fin n)).powersetCard k := by
    intro e he
    have h1 := Finset.mem_powersetCard.1 (hf e he).1
    exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, h1.2⟩
  have hinj : Set.InjOn f U := by
    intro e₁ he₁ e₂ he₂ heq
    have he₁' : e₁ ∈ U := he₁
    have he₂' : e₂ ∈ U := he₂
    obtain ⟨hp₁, hc₁⟩ := hf e₁ he₁'
    obtain ⟨hp₂, -⟩ := hf e₂ he₂'
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc₁
    have m₁ : e₁ ∈ H.filter fun e' => f e₁ ⊆ e' :=
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 he₁').1, (Finset.mem_powersetCard.1 hp₁).1⟩
    have m₂ : e₂ ∈ H.filter fun e' => f e₁ ⊆ e' := by
      refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 he₂').1, ?_⟩
      rw [heq]
      exact (Finset.mem_powersetCard.1 hp₂).1
    rw [ha, Finset.mem_singleton] at m₁ m₂
    rw [m₁, m₂]
  have := Finset.card_le_card_of_injOn f hmaps hinj
  rwa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at this

/-- Theorem B: every family has at most `C(n, k)` edges outside its 2-core. -/
theorem card_le_choose_add_core (n k : ℕ) (H : Finset (Finset (Fin n))) :
    H.card ≤ n.choose k + (H.filter fun e => ∀ p ∈ e.powersetCard k,
      2 ≤ (H.filter fun e' => p ⊆ e').card).card := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := H) (fun e => ∃ p ∈ e.powersetCard k, (H.filter fun e' => p ⊆ e').card = 1)
  have hneg : (H.filter fun e => ¬ ∃ p ∈ e.powersetCard k,
      (H.filter fun e' => p ⊆ e').card = 1) ⊆
      H.filter fun e => ∀ p ∈ e.powersetCard k, 2 ≤ (H.filter fun e' => p ⊆ e').card := by
    intro e he
    rw [Finset.mem_filter] at he ⊢
    refine ⟨he.1, fun p hp => ?_⟩
    have hne : (H.filter fun e' => p ⊆ e').card ≠ 1 := fun h1 => he.2 ⟨p, hp, h1⟩
    have hpos : 0 < (H.filter fun e' => p ⊆ e').card :=
      Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he.1, (Finset.mem_powersetCard.1 hp).1⟩⟩
    omega
  have h1 := card_peelable_le n k H
  have h2 := Finset.card_le_card hneg
  omega

/-- The 2-core hypotheses give the asymptotic upper bound on the extremal number. -/
theorem upper (h1 : H1) (h2 : H2) (t : ℕ) (ht : 3 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Hypergraph.extremalNumber n t (fun H ↦ ¬ H.HasRepeatedDisjointUnion) : ℝ) ≤
        (1 + ε) * (n.choose (t - 1) : ℝ) := by
  have hcore : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = t) → ¬ H.HasRepeatedDisjointUnion →
        ((H.filter fun e => ∀ p ∈ e.powersetCard (t - 1),
          2 ≤ (H.filter fun e' => p ⊆ e').card).card : ℝ) ≤ ε * (n.choose (t - 1) : ℝ) := by
    rcases (show t = 3 ∨ 4 ≤ t by omega) with rfl | h4
    · exact h1 ε hε
    · exact h2 t h4 ε hε
  filter_upwards [hcore] with n hn
  obtain ⟨H, hHt, hfree, hcard⟩ := Erdos643.exists_avoiding_maximizer n t
  have hext : Hypergraph.extremalNumber n t (fun H ↦ ¬ H.HasRepeatedDisjointUnion) = H.card := by
    unfold Erdos643.forcingThreshold at hcard
    omega
  have hB := card_le_choose_add_core n (t - 1) H
  have hBR : (H.card : ℝ) ≤ (n.choose (t - 1) : ℝ) +
      ((H.filter fun e => ∀ p ∈ e.powersetCard (t - 1),
        2 ≤ (H.filter fun e' => p ⊆ e').card).card : ℝ) := by
    exact_mod_cast hB
  have hC := hn H hHt hfree
  rw [hext]
  linarith

/-- `C(m + k, k) ≥ m + 1` for `k ≥ 1`. -/
lemma choose_ge_of_add (m k : ℕ) (hk : 1 ≤ k) : m + 1 ≤ (m + k).choose k := by
  rw [← Nat.choose_symm_add]
  have h1 : (m + 1).choose m = m + 1 := Nat.choose_succ_self_right m
  calc m + 1 = (m + 1).choose m := h1.symm
    _ ≤ (m + k).choose m := Nat.choose_le_choose m (by omega)

theorem main : H1 → H2 → type_of% @Erdos643.erdos_643.parts.ii := by
  intro h1 h2 t ht
  set k := t - 1 with hkdef
  have hk1 : 1 ≤ k := by omega
  apply isEquivalent_of_tendsto_one
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hE := upper h1 h2 t ht (ε / 2) (by positivity)
  have hbig := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    ((t : ℝ) + 2 * k / ε + 2 / ε + 1)
  filter_upwards [hE, hbig] with n hn hnb
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have h2e : (0 : ℝ) < 2 * k / ε := by positivity
  have h2e' : (0 : ℝ) < 2 / ε := by positivity
  have htn : t ≤ n := by
    have : (t : ℝ) < n := by linarith
    exact_mod_cast this.le
  have hkn : k < n := by omega
  have hid : (n - 1).choose k * n = n.choose k * (n - k) := by
    have := Nat.choose_mul_succ_eq (n - 1) k
    rwa [show n - 1 + 1 = n by omega] at this
  have hcge : n - k + 1 ≤ n.choose k := by
    have := choose_ge_of_add (n - k) k hk1
    rwa [show n - k + k = n by omega] at this
  set c : ℕ := n.choose k with hc
  set e : ℕ := Hypergraph.extremalNumber n t (fun H ↦ ¬ H.HasRepeatedDisjointUnion) with he
  have hlow : (n - 1).choose k ≤ e := star_lower t n (by omega) htn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcR : ((n : ℝ) - k) + 1 ≤ (c : ℝ) := by
    have : ((n - k + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast hcge
    push_cast [Nat.cast_sub hkn.le] at this
    linarith
  have hknR : (k : ℝ) < n := by exact_mod_cast hkn
  have hktR : (k : ℝ) + 1 = t := by
    have : k + 1 = t := by omega
    exact_mod_cast this
  have hcpos : (0 : ℝ) < c := by linarith
  have hlowR : ((n - 1).choose k : ℝ) ≤ e := by exact_mod_cast hlow
  have hidR : ((n - 1).choose k : ℝ) * n = (c : ℝ) * ((n : ℝ) - k) := by
    have : (((n - 1).choose k * n : ℕ) : ℝ) = ((c * (n - k) : ℕ) : ℝ) := by
      rw [hid]
    push_cast [Nat.cast_sub hkn.le] at this
    linarith
  have hthr : ((Erdos643.forcingThreshold n t : ℕ) : ℝ) = (e : ℝ) + 1 := by
    simp [Erdos643.forcingThreshold, he]
  show dist ((Erdos643.forcingThreshold n t : ℝ) / (n.choose (t - 1) : ℝ)) 1 < ε
  rw [hthr, ← hkdef, ← hc, Real.dist_eq, abs_sub_lt_iff]
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hcpos]
    have hc2 : 2 / ε < c := by linarith
    have : 1 < ε / 2 * c := by
      have := (div_lt_iff₀ hε).1 hc2
      linarith
    nlinarith
  · rw [sub_lt_comm, lt_div_iff₀ hcpos]
    have hk_n : k / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hnR]
      have : 2 * k / ε < n := by linarith
      have := (div_lt_iff₀ hε).1 this
      nlinarith
    have : (1 - ε) * (n : ℝ) < (n : ℝ) - k := by
      have := (div_lt_iff₀ hnR).1 hk_n
      nlinarith
    have hmul : (1 - ε) * c * n < (e : ℝ) * n := by
      nlinarith
    have : (1 - ε) * c < e := lt_of_mul_lt_mul_right hmul hnR.le
    linarith

end OMA.R_Erdos643_erdos_643_parts_ii_R4
