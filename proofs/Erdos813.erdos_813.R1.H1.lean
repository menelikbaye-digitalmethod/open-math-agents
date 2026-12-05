import OMAReductions.R_Erdos813_erdos_813_R1
import Mathlib

namespace OMA.Aux_Erdos813_erdos_813_R1_H1

open Filter Asymptotics

/-- The catalogue's seven-vertex condition is the explicit three-vertex form. -/
lemma seven_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    Erdos813.EverySevenHasTriangle G ↔
    (∀ S : Finset (Fin n), S.card = 7 → ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
      G.Adj u v ∧ G.Adj v w ∧ G.Adj u w) := by
  unfold Erdos813.EverySevenHasTriangle
  constructor
  · intro h S hS
    obtain ⟨t, htS, ht⟩ := h S hS
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 ht.card_eq
    have h3 := SimpleGraph.is3Clique_triple_iff.1 ht
    exact ⟨x, htS (by simp), y, htS (by simp), z, htS (by simp), h3.1, h3.2.2, h3.2.1⟩
  · intro h S hS
    obtain ⟨u, hu, v, hv, w, hw, huv, hvw, huw⟩ := h S hS
    refine ⟨{u, v, w}, ?_, SimpleGraph.is3Clique_triple_iff.2 ⟨huv, huw, hvw⟩⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption

/-- The infimum defining `h n` is attained. -/
lemma h_mem (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), Erdos813.EverySevenHasTriangle G ∧ G.cliqueNum = Erdos813.h n := by
  have hne : {k : ℕ | ∃ G : SimpleGraph (Fin n),
      Erdos813.EverySevenHasTriangle G ∧ G.cliqueNum = k}.Nonempty := by
    refine ⟨(⊤ : SimpleGraph (Fin n)).cliqueNum, ⊤, ?_, rfl⟩
    intro S hS
    obtain ⟨t, htS, ht⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
    exact ⟨t, htS, ⟨(SimpleGraph.isClique_univ.2 rfl).subset (Set.subset_univ _), ht⟩⟩
  exact Nat.sInf_mem hne

lemma low_real (n a m : ℕ) (ha : 1 ≤ a) (h : n ^ (a + 3) ≤ m ^ (3 * a)) :
    (n : ℝ) ^ (1 / 3 + 1 / (a : ℝ) : ℝ) ≤ (m : ℝ) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have e : ((n : ℝ) ^ (1 / 3 + 1 / (a : ℝ) : ℝ)) ^ (3 * a) = (n : ℝ) ^ (a + 3) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 + 1 / (a : ℝ) : ℝ)) (3 * a),
      ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_natCast (n : ℝ) (a + 3)]
    congr 1
    push_cast
    field_simp
  have h' : (n : ℝ) ^ (a + 3) ≤ (m : ℝ) ^ (3 * a) := by exact_mod_cast h
  rw [← e] at h'
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg m)
    (by omega)).1 h'

lemma up_real (n b K c : ℕ) (hb : 3 ≤ b) (h : c ^ (2 * b) ≤ K ^ (2 * b) * n ^ (b - 2)) :
    (c : ℝ) ≤ (K : ℝ) * (n : ℝ) ^ (1 / 2 - 1 / (b : ℝ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have e : ((n : ℝ) ^ (1 / 2 - 1 / (b : ℝ) : ℝ)) ^ (2 * b) = (n : ℝ) ^ (b - 2) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 - 1 / (b : ℝ) : ℝ)) (2 * b),
      ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_natCast (n : ℝ) (b - 2)]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
  have h' : (c : ℝ) ^ (2 * b) ≤ (K : ℝ) ^ (2 * b) * (n : ℝ) ^ (b - 2) := by exact_mod_cast h
  rw [← e, ← mul_pow] at h'
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg c)
    (mul_nonneg (Nat.cast_nonneg K) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (by omega)).1 h'

end OMA.Aux_Erdos813_erdos_813_R1_H1

open Filter Asymptotics OMA.Aux_Erdos813_erdos_813_R1_H1 in
theorem OMA.solution : OMA.R_Erdos813_erdos_813_R1.H1 := by
  rintro ⟨⟨a, K₁, N₁, ha, hK₁, h1⟩, ⟨b, K₂, N₂, hb, hK₂, h2⟩⟩
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  refine ⟨1 / (a : ℝ), by positivity, 1 / (b : ℝ), by positivity, ?_, ?_⟩
  · refine IsBigO.of_bound (K₁ : ℝ) ?_
    filter_upwards [eventually_ge_atTop N₁] with n hn
    obtain ⟨G, hG, hGk⟩ := h_mem n
    obtain ⟨C, hC, hCb⟩ := h1 n hn G ((seven_iff G).1 hG)
    have hCl : G.IsClique (C : Set (Fin n)) :=
      fun u hu v hv huv => hC u (Finset.mem_coe.1 hu) v (Finset.mem_coe.1 hv) huv
    have hCc : C.card ≤ Erdos813.h n := by
      rw [← hGk]; exact SimpleGraph.IsClique.card_le_cliqueNum (tc := hCl)
    have hlow := low_real n a (K₁ * C.card) ha hCb
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc (n : ℝ) ^ (1 / 3 + 1 / (a : ℝ) : ℝ) ≤ ((K₁ * C.card : ℕ) : ℝ) := hlow
      _ ≤ (K₁ : ℝ) * (Erdos813.h n : ℝ) := by
        push_cast
        gcongr
  · refine IsBigO.of_bound (K₂ : ℝ) ?_
    filter_upwards [eventually_ge_atTop N₂] with n hn
    obtain ⟨G, hG, hGb⟩ := h2 n hn
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    have hle : Erdos813.h n ≤ G.cliqueNum := Nat.sInf_le ⟨G, (seven_iff G).2 hG, rfl⟩
    have hb2 := hGb s (fun u hu v hv huv =>
      hs.isClique (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv) huv)
    rw [hs.card_eq] at hb2
    have hup := up_real n b K₂ G.cliqueNum hb hb2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc (Erdos813.h n : ℝ) ≤ (G.cliqueNum : ℝ) := by exact_mod_cast hle
      _ ≤ (K₂ : ℝ) * (n : ℝ) ^ (1 / 2 - 1 / (b : ℝ) : ℝ) := hup
