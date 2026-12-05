import OMAReductions.R_Erdos544_erdos_544_parts_ii_R1

-- Reduction Erdos544.erdos_544.parts.ii.R1.H2.R1 of step Erdos544.erdos_544.parts.ii.R1.H2

/-!
# Degree-Bounded Reduction for Triangle-Free Ramsey Step (`Erdos544.erdos_544.parts.ii.R1.H2`)

Reduces `OMA.R_Erdos544_erdos_544_parts_ii_R1.H2` by discharging high-degree vertices
(`deg(v) ≥ k + 1`, whose neighborhood is an independent set) and low-degree vertices
(`deg(v) < k / m`, by deleting `v` and its neighbors and applying the `Fin n` hypothesis),
leaving the cases `m = 1` (`k`-regular) and `2 ≤ m` (`k / m ≤ deg(v) ≤ k`).
-/

namespace OMA.R_Erdos544_erdos_544_parts_ii_R1_H2_R1

open Classical

private lemma high_deg_indep {N k : ℕ} (H : SimpleGraph (Fin N))
    (htf : ∀ u v w : Fin N, ¬ (H.Adj u v ∧ H.Adj v w ∧ H.Adj u w))
    {v : Fin N} (hdeg : k + 1 ≤ (Finset.univ.filter (fun u => H.Adj v u)).card) :
    ∃ S : Finset (Fin N), S.card = k + 1 ∧ ∀ u ∈ S, ∀ w ∈ S, ¬ H.Adj u w := by
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hdeg
  refine ⟨S, hScard, fun u hu w hw hadj => ?_⟩
  have hvu : H.Adj v u := (Finset.mem_filter.mp (hSsub hu)).2
  have hvw : H.Adj v w := (Finset.mem_filter.mp (hSsub hw)).2
  exact htf v u w ⟨hvu, hadj, hvw⟩

private lemma low_deg_indep {n r k : ℕ}
    (hG : ∀ G : SimpleGraph (Fin n),
      (∀ u v w : Fin n, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) →
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (H : SimpleGraph (Fin (n + r)))
    (htf : ∀ u v w : Fin (n + r), ¬ (H.Adj u v ∧ H.Adj v w ∧ H.Adj u w))
    {v : Fin (n + r)} (hdeg : (Finset.univ.filter (fun u => H.Adj v u)).card < r) :
    ∃ S : Finset (Fin (n + r)), S.card = k + 1 ∧ ∀ u ∈ S, ∀ w ∈ S, ¬ H.Adj u w := by
  let Nv : Finset (Fin (n + r)) := Finset.univ.filter (fun u => H.Adj v u)
  let B : Finset (Fin (n + r)) := insert v Nv
  let T : Finset (Fin (n + r)) := Finset.univ \ B
  have hBcard : B.card ≤ r := by
    have hNv : Nv.card < r := hdeg
    have h1 : B.card ≤ Nv.card + 1 := Finset.card_insert_le v Nv
    omega
  have hTcard : n ≤ T.card := by
    have hsum : T.card + B.card = (Finset.univ : Finset (Fin (n + r))).card := by
      simpa [T] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    have huniv : (Finset.univ : Finset (Fin (n + r))).card = n + r := Finset.card_fin (n + r)
    omega
  obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hTcard
  let e : Fin n ≃ T' := (Fintype.equivFinOfCardEq (by simp [hT'card])).symm
  let f : Fin n ↪ Fin (n + r) :=
    ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
  have hf_mem : ∀ i : Fin n, f i ∈ T := fun i => hT'sub (e i).2
  have htf' : ∀ a b c : Fin n,
      ¬ ((H.comap f).Adj a b ∧ (H.comap f).Adj b c ∧ (H.comap f).Adj a c) := by
    intro a b c ⟨hab, hbc, hac⟩
    exact htf (f a) (f b) (f c) ⟨hab, hbc, hac⟩
  obtain ⟨S₀, hS₀card, hS₀ind⟩ := hG (H.comap f) htf'
  let S₁ : Finset (Fin (n + r)) := S₀.map f
  have hv_not_mem : v ∉ S₁ := by
    intro hv
    rw [Finset.mem_map] at hv
    obtain ⟨i, _, hi⟩ := hv
    have hiT := hf_mem i
    rw [hi] at hiT
    exact (Finset.mem_sdiff.mp hiT).2 (Finset.mem_insert_self v Nv)
  refine ⟨insert v S₁, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hv_not_mem, Finset.card_map, hS₀card]
  · intro u hu w hw hadj
    rcases Finset.mem_insert.mp hu with hu_eq | hu₁ <;>
      rcases Finset.mem_insert.mp hw with hw_eq | hw₁
    · rw [hu_eq, hw_eq] at hadj
      exact H.loopless.irrefl v hadj
    · rw [hu_eq] at hadj
      rw [Finset.mem_map] at hw₁
      obtain ⟨j, _, rfl⟩ := hw₁
      have hjT := (Finset.mem_sdiff.mp (hf_mem j)).2
      exact hjT (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩))
    · rw [hw_eq] at hadj
      rw [Finset.mem_map] at hu₁
      obtain ⟨i, _, rfl⟩ := hu₁
      have hiT := (Finset.mem_sdiff.mp (hf_mem i)).2
      exact hiT (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩))
    · rw [Finset.mem_map] at hu₁ hw₁
      obtain ⟨i, hiS₀, rfl⟩ := hu₁
      obtain ⟨j, hjS₀, rfl⟩ := hw₁
      exact hS₀ind i hiS₀ j hjS₀ hadj

def H1 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ,
    (∀ G : SimpleGraph (Fin n),
      (∀ u v w : Fin n, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) →
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) →
    ∀ H : SimpleGraph (Fin (n + k)),
      (∀ u v w : Fin (n + k), ¬ (H.Adj u v ∧ H.Adj v w ∧ H.Adj u w)) →
      (∀ v : Fin (n + k), (Finset.univ.filter (fun u => H.Adj v u)).card = k) →
      ∃ S : Finset (Fin (n + k)), S.card = k + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v

def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ,
    (∀ G : SimpleGraph (Fin n),
      (∀ u v w : Fin n, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) →
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) →
    ∀ H : SimpleGraph (Fin (n + k / m)),
      (∀ u v w : Fin (n + k / m), ¬ (H.Adj u v ∧ H.Adj v w ∧ H.Adj u w)) →
      (∀ v : Fin (n + k / m),
        k / m ≤ (Finset.univ.filter (fun u => H.Adj v u)).card ∧
        (Finset.univ.filter (fun u => H.Adj v u)).card ≤ k) →
      ∃ S : Finset (Fin (n + k / m)), S.card = k + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v

theorem main : H1 → H2 → OMA.R_Erdos544_erdos_544_parts_ii_R1.H2 := by
  intro h1 h2 m hm
  by_cases hm1 : m = 1
  · subst hm1
    obtain ⟨K, hK⟩ := h1
    refine ⟨K, fun k hk n hG => ?_⟩
    have aux : ∀ r : ℕ, r = k →
        ∀ H : SimpleGraph (Fin (n + r)),
          (∀ u v w : Fin (n + r), ¬ (H.Adj u v ∧ H.Adj v w ∧ H.Adj u w)) →
          ∃ S : Finset (Fin (n + r)), S.card = k + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v := by
      intro r hr
      subst r
      intro H htf
      by_cases hhi : ∃ v : Fin (n + k), k + 1 ≤ (Finset.univ.filter (fun u => H.Adj v u)).card
      · obtain ⟨v, hv⟩ := hhi
        exact high_deg_indep H htf hv
      · by_cases hlo : ∃ v : Fin (n + k), (Finset.univ.filter (fun u => H.Adj v u)).card < k
        · obtain ⟨v, hv⟩ := hlo
          exact low_deg_indep hG H htf hv
        · refine hK k hk n hG H htf fun v => ?_
          have h1' : ¬ k + 1 ≤ (Finset.univ.filter (fun u => H.Adj v u)).card := fun h => hhi ⟨v, h⟩
          have h2' : ¬ (Finset.univ.filter (fun u => H.Adj v u)).card < k := fun h => hlo ⟨v, h⟩
          omega
    exact aux (k / 1) (Nat.div_one k)
  · have hm2 : 2 ≤ m := by omega
    obtain ⟨K, hK⟩ := h2 m hm2
    refine ⟨K, fun k hk n hG H htf => ?_⟩
    by_cases hhi : ∃ v : Fin (n + k / m), k + 1 ≤ (Finset.univ.filter (fun u => H.Adj v u)).card
    · obtain ⟨v, hv⟩ := hhi
      exact high_deg_indep H htf hv
    · by_cases hlo : ∃ v : Fin (n + k / m), (Finset.univ.filter (fun u => H.Adj v u)).card < k / m
      · obtain ⟨v, hv⟩ := hlo
        exact low_deg_indep hG H htf hv
      · refine hK k hk n hG H htf fun v => ?_
        have h1' : ¬ k + 1 ≤ (Finset.univ.filter (fun u => H.Adj v u)).card := fun h => hhi ⟨v, h⟩
        have h2' : ¬ (Finset.univ.filter (fun u => H.Adj v u)).card < k / m := fun h => hlo ⟨v, h⟩
        omega

end OMA.R_Erdos544_erdos_544_parts_ii_R1_H2_R1
