import OMAReductions.R_Erdos544_erdos_544_parts_i_R1
import Mathlib

open Filter SimpleGraph

namespace OMAE544

lemma T_iff {α : Type*} (G : SimpleGraph α) :
    (∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) ↔ G.CliqueFree 3 := by
  classical
  constructor
  · intro h t ht
    rw [is3Clique_iff] at ht
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := ht
    exact h a b c ⟨hab, hbc, hac⟩
  · rintro h u v w ⟨huv, hvw, huw⟩
    exact h {u, v, w} (is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩)

lemma I_iff {α : Type*} (G : SimpleGraph α) (k : ℕ) :
    (∀ S : Finset α, S.card = k → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v) ↔ Gᶜ.CliqueFree k := by
  classical
  constructor
  · intro h S hS
    obtain ⟨u, hu, v, hv, huv⟩ := h S hS.card_eq
    have hc := hS.isClique (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) (G.ne_of_adj huv)
    rw [compl_adj] at hc
    exact hc.2 huv
  · intro h S hS
    by_contra hno
    push_neg at hno
    apply h S
    refine ⟨?_, hS⟩
    intro u hu v hv huv
    rw [compl_adj]
    exact ⟨huv, hno u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv)⟩

def Good (n k : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), (∀ u v w : Fin n, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) ∧
    (∀ S : Finset (Fin n), S.card = k → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v)

def P (n k : ℕ) : Prop :=
  ∀ C : SimpleGraph (Fin n), completeGraph (Fin 3) ⊑ C ∨ completeGraph (Fin k) ⊑ Cᶜ

lemma good_iff (n k : ℕ) : Good n k ↔ ¬ P n k := by
  constructor
  · rintro ⟨G, hT, hI⟩ hall
    rcases hall G with h | h
    · exact (not_cliqueFree_iff_top_isContained 3).mpr h ((T_iff G).mp hT)
    · exact (not_cliqueFree_iff_top_isContained k).mpr h ((I_iff G k).mp hI)
  · intro hn
    unfold P at hn
    obtain ⟨C, hC⟩ := not_forall.mp hn
    rw [not_or] at hC
    obtain ⟨h1, h2⟩ := hC
    refine ⟨C, (T_iff C).mpr ?_, (I_iff C k).mpr ?_⟩
    · by_contra h; exact h1 ((not_cliqueFree_iff_top_isContained 3).mp h)
    · by_contra h; exact h2 ((not_cliqueFree_iff_top_isContained k).mp h)

lemma good_mono {n n' k : ℕ} (hle : n ≤ n') (h : Good n' k) : Good n k := by
  obtain ⟨G, hT, hI⟩ := h
  let e : Fin n ↪ Fin n' := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  refine ⟨G.comap e, fun u v w h => hT (e u) (e v) (e w) h, fun S hS => ?_⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hI (S.map e) (by rw [Finset.card_map, hS])
  rw [Finset.mem_map] at hu hv
  obtain ⟨u', hu', rfl⟩ := hu
  obtain ⟨v', hv', rfl⟩ := hv
  exact ⟨u', hu', v', hv', huv⟩

lemma pair_sub {α : Type*} [DecidableEq α] {S : Finset α} {u v : α} (hu : u ∈ S) (hv : v ∈ S) :
    ({u, v} : Finset α) ⊆ S := by
  intro x hx
  rw [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hu
  · exact hv

lemma P_choose (k : ℕ) : P (Nat.choose (3 + k) 3) k := by
  classical
  intro C
  let c : Finset (Fin (Nat.choose (3 + k) 3)) → Bool := fun e =>
    if (∀ x ∈ e, ∀ y ∈ e, x ≠ y → C.Adj x y) then false else true
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose 3 k c Finset.univ
      (by rw [Finset.card_univ, Fintype.card_fin]) with ⟨S, -, hS3, hS⟩ | ⟨S, -, hSk, hS⟩
  · left
    rw [← not_cliqueFree_iff_top_isContained]
    intro hcf
    apply hcf S
    refine ⟨?_, hS3⟩
    intro u hu v hv huv
    have hu' := Finset.mem_coe.mp hu
    have hv' := Finset.mem_coe.mp hv
    have he := hS {u, v} (pair_sub hu' hv') (Finset.card_pair huv)
    by_cases hc : ∀ x ∈ ({u, v} : Finset (Fin (Nat.choose (3 + k) 3))),
        ∀ y ∈ ({u, v} : Finset (Fin (Nat.choose (3 + k) 3))), x ≠ y → C.Adj x y
    · exact hc u (by simp) v (by simp) huv
    · have : c {u, v} = true := if_neg hc
      rw [this] at he
      exact absurd he (by decide)
  · right
    rw [← not_cliqueFree_iff_top_isContained]
    intro hcf
    apply hcf S
    refine ⟨?_, hSk⟩
    intro u hu v hv huv
    have hu' := Finset.mem_coe.mp hu
    have hv' := Finset.mem_coe.mp hv
    have he := hS {u, v} (pair_sub hu' hv') (Finset.card_pair huv)
    by_cases hc : ∀ x ∈ ({u, v} : Finset (Fin (Nat.choose (3 + k) 3))),
        ∀ y ∈ ({u, v} : Finset (Fin (Nat.choose (3 + k) 3))), x ≠ y → C.Adj x y
    · have : c {u, v} = false := if_pos hc
      rw [this] at he
      exact absurd he (by decide)
    · rw [compl_adj]
      refine ⟨huv, fun hadj => hc ?_⟩
      intro x hx y hy hxy
      rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hxy

lemma R_def (k : ℕ) : SimpleGraph.classicalRamsey 3 k = sInf {n : ℕ | P n k} := rfl

lemma key (k : ℕ) (hk : 1 ≤ k) :
    Good (SimpleGraph.classicalRamsey 3 k - 1) k ∧ P (SimpleGraph.classicalRamsey 3 k) k ∧
      1 ≤ SimpleGraph.classicalRamsey 3 k := by
  have hne : Nat.choose (3 + k) 3 ∈ {n : ℕ | P n k} := by
    rw [Set.mem_setOf_eq]; exact P_choose k
  have hmem := Nat.sInf_mem ⟨_, hne⟩
  rw [Set.mem_setOf_eq, ← R_def] at hmem
  have h0 : ¬ P 0 k := by
    rw [← good_iff]
    refine ⟨⊥, fun u => u.elim0, fun S hS => ?_⟩
    have := Finset.card_le_univ S
    simp only [Fintype.card_fin] at this
    omega
  have hR1 : 1 ≤ SimpleGraph.classicalRamsey 3 k := by
    by_contra h
    have h' : SimpleGraph.classicalRamsey 3 k = 0 := by omega
    rw [h'] at hmem
    exact h0 hmem
  refine ⟨?_, hmem, hR1⟩
  rw [good_iff]
  intro hP
  have hlt : SimpleGraph.classicalRamsey 3 k - 1 < sInf {n : ℕ | P n k} := by
    rw [← R_def]; omega
  exact Nat.notMem_of_lt_sInf hlt (by rw [Set.mem_setOf_eq]; exact hP)

end OMAE544

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_i_R1.H1 := by
  intro h
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨M, hM⟩ := exists_nat_ge b
  obtain ⟨K, hK⟩ := h M
  filter_upwards [eventually_ge_atTop (max K 1)] with k hk
  have hk1 : 1 ≤ k := le_of_max_le_right hk
  have hKk : K ≤ k := le_of_max_le_left hk
  obtain ⟨hgood, -, hR1⟩ := OMAE544.key k hk1
  have hgood' : OMAE544.Good (SimpleGraph.classicalRamsey 3 k - 1 + M) (k + 1) :=
    hK k hKk _ hgood
  obtain ⟨-, hP', -⟩ := OMAE544.key (k + 1) (by omega)
  have hlt : SimpleGraph.classicalRamsey 3 k - 1 + M < SimpleGraph.classicalRamsey 3 (k + 1) := by
    by_contra hle
    push_neg at hle
    exact (OMAE544.good_iff _ _).mp (OMAE544.good_mono hle hgood') hP'
  have hN : SimpleGraph.classicalRamsey 3 k + M ≤ SimpleGraph.classicalRamsey 3 (k + 1) := by
    omega
  have hNR : (SimpleGraph.classicalRamsey 3 k : ℝ) + M ≤ SimpleGraph.classicalRamsey 3 (k + 1) := by
    exact_mod_cast hN
  show b ≤ (SimpleGraph.classicalRamsey 3 (k + 1) : ℝ) - SimpleGraph.classicalRamsey 3 k
  linarith
