import OMAReductions.R_Erdos917_erdos_917_parts_ii_R1
import Mathlib

namespace OMA.Aux_Erdos917_erdos_917_parts_ii_R1_H1

open SimpleGraph Filter Asymptotics
open scoped Classical

lemma pairs_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card = 2 * G.edgeSet.ncard := by
  have h2 : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  rw [h2, SimpleGraph.two_mul_card_edgeFinset]

lemma col_of_fun {V : Type} {G : SimpleGraph V} {k : ℕ} (f : V → Fin k)
    (hf : ∀ u v, G.Adj u v → f u ≠ f v) : G.Colorable k :=
  ⟨Coloring.mk f (fun {u v} h => hf u v h)⟩

lemma lt_six_of_col {V : Type} {G : SimpleGraph V} (h : G.Colorable 5) :
    G.chromaticNumber < ((6 : ℕ) : ℕ∞) :=
  lt_of_le_of_lt h.chromaticNumber_le (by exact_mod_cast (by norm_num : (5 : ℕ) < 6))

lemma col_of_lt_six {V : Type} {G : SimpleGraph V} (h : G.chromaticNumber < ((6 : ℕ) : ℕ∞)) :
    G.Colorable 5 := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h)
  rw [← hk] at h
  have hk6 : k < 6 := by exact_mod_cast h
  apply chromaticNumber_le_iff_colorable.mp
  rw [← hk]
  exact_mod_cast (by omega : k ≤ 5)

lemma of_crit {n : ℕ} {G : SimpleGraph (Fin n)} (hG : Erdos917.IsKCritical G 6) :
    (¬ ∃ f : Fin n → Fin 5, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
    (∃ f : Fin n → Fin 6, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
    (∀ u v : Fin n, G.Adj u v →
      ∃ f : Fin n → Fin 5, ∀ x y : Fin n, G.Adj x y → s(x, y) ≠ s(u, v) → f x ≠ f y) := by
  obtain ⟨⟨hchi, -⟩, hedge⟩ := hG
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have := lt_six_of_col (col_of_fun f hf)
    rw [hchi] at this
    exact lt_irrefl _ this
  · have : G.Colorable 6 := chromaticNumber_le_iff_colorable.mp hchi.le
    obtain ⟨C⟩ := this
    exact ⟨C, fun u v h => C.valid h⟩
  · intro u v huv
    have h := hedge s(u, v) ((mem_edgeSet G).mpr huv)
    unfold IsCriticalEdge IsCriticalEdges at h
    rw [hchi] at h
    obtain ⟨C⟩ := col_of_lt_six h
    refine ⟨C, fun x y hxy hne => C.valid ?_⟩
    rw [deleteEdges_adj]
    exact ⟨hxy, by simpa using hne⟩

lemma to_crit {n : ℕ} {G : SimpleGraph (Fin n)}
    (hiso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (h5 : ¬ ∃ f : Fin n → Fin 5, ∀ u v : Fin n, G.Adj u v → f u ≠ f v)
    (h6 : ∃ f : Fin n → Fin 6, ∀ u v : Fin n, G.Adj u v → f u ≠ f v)
    (he : ∀ u v : Fin n, G.Adj u v →
      ∃ f : Fin n → Fin 5, ∀ x y : Fin n, G.Adj x y → s(x, y) ≠ s(u, v) → f x ≠ f y) :
    Erdos917.IsKCritical G 6 := by
  have hchi : G.chromaticNumber = ((6 : ℕ) : ℕ∞) := by
    apply le_antisymm
    · obtain ⟨f, hf⟩ := h6
      exact (col_of_fun f hf).chromaticNumber_le
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨C⟩ := col_of_lt_six hlt
      exact h5 ⟨C, fun u v h => C.valid h⟩
  refine ⟨⟨hchi, fun v => ?_⟩, ?_⟩
  · obtain ⟨w, hvw⟩ := hiso v
    obtain ⟨f, hf⟩ := he v w hvw
    unfold Subgraph.IsCriticalVertex Subgraph.IsCriticalVerts
    have hcol : ((⊤ : G.Subgraph).deleteVerts {v}).coe.Colorable 5 := by
      refine col_of_fun (fun x => f x.1) ?_
      intro x y hxy
      have hadj : ((⊤ : G.Subgraph).deleteVerts {v}).Adj x.1 y.1 := hxy
      obtain ⟨-, hx, -, hy, hG⟩ := Subgraph.deleteVerts_adj.mp hadj
      refine hf x.1 y.1 (by simpa using hG) ?_
      intro heq
      have hmem : v ∈ s(x.1, y.1) := heq ▸ Sym2.mem_mk_left v w
      rcases Sym2.mem_iff.mp hmem with h | h
      · exact hx (by simp [h])
      · exact hy (by simp [h])
    refine lt_of_lt_of_le (lt_six_of_col hcol) ?_
    rw [← hchi]
    exact chromaticNumber_mono_of_hom Subgraph.topIso.symm.toHom
  · intro e
    induction e using Sym2.ind with
    | _ u v =>
      intro huv
      obtain ⟨f, hf⟩ := he u v ((mem_edgeSet G).mp huv)
      unfold IsCriticalEdge IsCriticalEdges
      rw [hchi]
      apply lt_six_of_col
      refine col_of_fun f ?_
      intro x y hxy
      rw [deleteEdges_adj] at hxy
      exact hf x y hxy.1 (by simpa using hxy.2)

end OMA.Aux_Erdos917_erdos_917_parts_ii_R1_H1

open OMA.Aux_Erdos917_erdos_917_parts_ii_R1_H1 Filter Asymptotics in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos917_erdos_917_parts_ii_R1.H1 := by
  rintro ⟨hU, hLo⟩
  have hup : ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      4 * m * Erdos917.f 6 n ≤ (m + 4) * n ^ 2 := by
    intro m hm
    obtain ⟨N, hN⟩ := hU m hm
    refine ⟨N, fun n hn => ?_⟩
    have hb : Erdos917.f 6 n ≤ ((m + 4) * n ^ 2) / (4 * m) := by
      unfold Erdos917.f
      apply csSup_le'
      rintro e ⟨G, hG, rfl⟩
      obtain ⟨a, b, c⟩ := of_crit hG
      have := hN n hn G a b c
      rw [pairs_eq] at this
      rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    calc 4 * m * Erdos917.f 6 n ≤ 4 * m * (((m + 4) * n ^ 2) / (4 * m)) :=
          Nat.mul_le_mul_left _ hb
      _ ≤ (m + 4) * n ^ 2 := Nat.mul_div_le _ _
  have hlo : ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      m * n ^ 2 ≤ 4 * m * Erdos917.f 6 n + 4 * n ^ 2 := by
    intro m hm
    obtain ⟨N, hN⟩ := hLo m hm
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨G, h0, h5, h6, he, hcnt⟩ := hN n hn
    have hle := Erdos917.edgeSet_ncard_le_f (to_crit h0 h5 h6 he)
    rw [pairs_eq] at hcnt
    nlinarith [Nat.mul_le_mul_left (4 * m) hle]
  rw [isEquivalent_iff_tendsto_one]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (4 / ε)
    have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
    have hm1 : 1 ≤ m := by
      have : 0 < m := by exact_mod_cast hmpos
      omega
    obtain ⟨N1, hN1⟩ := hup m hm1
    obtain ⟨N2, hN2⟩ := hlo m hm1
    refine ⟨max (max N1 N2) 1, fun n hn => ?_⟩
    have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hnN2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have h1 := hN1 n hnN1
    have h2 := hN2 n hnN2
    have h1r : 4 * (m : ℝ) * (Erdos917.f 6 n : ℝ) ≤ ((m : ℝ) + 4) * (n : ℝ) ^ 2 := by
      exact_mod_cast h1
    have h2r : (m : ℝ) * (n : ℝ) ^ 2 ≤ 4 * (m : ℝ) * (Erdos917.f 6 n : ℝ) + 4 * (n : ℝ) ^ 2 := by
      exact_mod_cast h2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hx : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hmε : 4 < (m : ℝ) * ε := by
      rw [div_lt_iff₀ hε] at hm
      exact hm
    simp only [Pi.div_apply]
    rw [Real.dist_eq, abs_lt]
    generalize (Erdos917.f 6 n : ℝ) = F at *
    generalize (n : ℝ) ^ 2 = x at *
    have hx4 : 0 < x / 4 := by positivity
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hx4]
      have : (m : ℝ) * ((-ε + 1) * (x / 4)) < m * F := by
        nlinarith [mul_pos (sub_pos.mpr hmε) hx]
      exact lt_of_mul_lt_mul_left this hmpos.le
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hx4]
      have : (m : ℝ) * F < m * ((ε + 1) * (x / 4)) := by
        nlinarith [mul_pos (sub_pos.mpr hmε) hx]
      exact lt_of_mul_lt_mul_left this hmpos.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    show (n : ℝ) ^ 2 / 4 ≠ 0
    positivity
