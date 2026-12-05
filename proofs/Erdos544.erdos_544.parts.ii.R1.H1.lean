import OMAReductions.R_Erdos544_erdos_544_parts_ii_R1

open SimpleGraph Asymptotics Filter

namespace OpusB544

theorem tri_of {n : ℕ} (C : SimpleGraph (Fin n)) (h : completeGraph (Fin 3) ⊑ C) :
    ∃ u v w : Fin n, C.Adj u v ∧ C.Adj v w ∧ C.Adj u w := by
  obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp h
  refine ⟨f 0, f 1, f 2, ?_, ?_, ?_⟩
  · exact hf (show (completeGraph (Fin 3)).Adj 0 1 by simp)
  · exact hf (show (completeGraph (Fin 3)).Adj 1 2 by simp)
  · exact hf (show (completeGraph (Fin 3)).Adj 0 2 by simp)

theorem of_tri {n : ℕ} (C : SimpleGraph (Fin n)) (u v w : Fin n)
    (h1 : C.Adj u v) (h2 : C.Adj v w) (h3 : C.Adj u w) : completeGraph (Fin 3) ⊑ C := by
  have huv := C.ne_of_adj h1
  have hvw := C.ne_of_adj h2
  have huw := C.ne_of_adj h3
  let g : Fin 3 → Fin n := ![u, v, w]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  refine isContained_iff_exists_le_comap.mpr ⟨⟨g, hg⟩, ?_⟩
  intro i j hij
  simp only [comap_adj, Function.Embedding.coeFn_mk]
  fin_cases i <;> fin_cases j <;> simp_all [g, C.adj_comm]

theorem indep_of {n k : ℕ} (C : SimpleGraph (Fin n)) (h : completeGraph (Fin k) ⊑ Cᶜ) :
    ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ C.Adj u v := by
  obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp h
  refine ⟨Finset.univ.map f, by simp, ?_⟩
  intro u hu v hv
  simp only [Finset.mem_map, Finset.mem_univ, true_and] at hu hv
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨j, rfl⟩ := hv
  by_cases hij : i = j
  · subst hij; exact SimpleGraph.irrefl C
  · have := hf (show (completeGraph (Fin k)).Adj i j by simpa using hij)
    simp only [comap_adj, compl_adj] at this
    exact this.2

theorem of_indep {n k : ℕ} (C : SimpleGraph (Fin n)) (S : Finset (Fin n)) (hS : S.card = k)
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ C.Adj u v) : completeGraph (Fin k) ⊑ Cᶜ := by
  let e := S.orderEmbOfFin hS
  refine isContained_iff_exists_le_comap.mpr ⟨e.toEmbedding, ?_⟩
  intro i j hij
  have hne : i ≠ j := by simpa using hij
  simp only [comap_adj, compl_adj, RelEmbedding.coe_toEmbedding]
  refine ⟨fun h => hne (e.injective h), hind _ (S.orderEmbOfFin_mem hS i) _ (S.orderEmbOfFin_mem hS j)⟩

theorem mono_k {n k : ℕ} (C : SimpleGraph (Fin n)) (h : completeGraph (Fin (k + 1)) ⊑ Cᶜ) :
    completeGraph (Fin k) ⊑ Cᶜ :=
  (isContained_top_iff.mpr ⟨Fin.castSuccEmb⟩).trans h

end OpusB544

open OpusB544 in
theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos544_erdos_544_parts_ii_R1.H1
  intro h2
  let s : ℕ → Set ℕ := fun k =>
    { n : ℕ | ∀ (C : SimpleGraph (Fin n)), completeGraph (Fin 3) ⊑ C ∨ completeGraph (Fin k) ⊑ Cᶜ }
  have hR : ∀ k, SimpleGraph.classicalRamsey 3 k = sInf (s k) := fun k => rfl
  have hsub : ∀ k, s (k + 1) ⊆ s k := by
    intro k n hn C
    rcases hn C with h | h
    · exact Or.inl h
    · exact Or.inr (mono_k C h)
  have key : ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      sInf (s k) ≤ sInf (s (k + 1)) ∧ sInf (s (k + 1)) ≤ sInf (s k) + k / m := by
    intro m hm
    obtain ⟨K, hK⟩ := h2 m hm
    refine ⟨K, fun k hk => ?_⟩
    rcases (s k).eq_empty_or_nonempty with he | hne
    · have he' : s (k + 1) = ∅ := Set.subset_eq_empty (hsub k) he
      rw [he, he', Nat.sInf_empty]
      simp
    · have hmem : sInf (s k) ∈ s k := Nat.sInf_mem hne
      have hP : ∀ G : SimpleGraph (Fin (sInf (s k))),
          (∀ u v w : Fin (sInf (s k)), ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) →
          ∃ S : Finset (Fin (sInf (s k))), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
        intro G hG
        rcases hmem G with h | h
        · obtain ⟨u, v, w, h1, h2', h3⟩ := tri_of G h
          exact absurd ⟨h1, h2', h3⟩ (hG u v w)
        · exact indep_of G h
      have hQ := hK k hk (sInf (s k)) hP
      have hmem' : sInf (s k) + k / m ∈ s (k + 1) := by
        intro C
        by_cases ht : ∃ u v w, C.Adj u v ∧ C.Adj v w ∧ C.Adj u w
        · obtain ⟨u, v, w, h1, h2', h3⟩ := ht
          exact Or.inl (of_tri C u v w h1 h2' h3)
        · push_neg at ht
          obtain ⟨S, hS, hind⟩ := hQ C (fun u v w ⟨h1, h2', h3⟩ => ht u v w h1 h2' h3)
          exact Or.inr (of_indep C S hS hind)
      have hne' : (s (k + 1)).Nonempty := ⟨_, hmem'⟩
      exact ⟨csInf_le_csInf (OrderBot.bddBelow _) hne' (hsub k), Nat.sInf_le hmem'⟩
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m0, hm0⟩ := exists_nat_one_div_lt hc
  obtain ⟨K, hK⟩ := key (m0 + 1) (by omega)
  filter_upwards [eventually_ge_atTop K] with k hk
  obtain ⟨h1, h2'⟩ := hK k hk
  rw [hR, hR]
  generalize sInf (s k) = a at h1 h2' ⊢
  generalize sInf (s (k + 1)) = b at h1 h2' ⊢
  have hpos : (0 : ℝ) < (m0 : ℝ) + 1 := by positivity
  have hdiv : ((k / (m0 + 1) : ℕ) : ℝ) ≤ (k : ℝ) / ((m0 : ℝ) + 1) := by
    have := Nat.cast_div_le (α := ℝ) (m := k) (n := m0 + 1)
    simpa using this
  have hab : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h1
  have hA : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by linarith
  have hB : (b : ℝ) ≤ (a : ℝ) + ((k / (m0 + 1) : ℕ) : ℝ) := by exact_mod_cast h2'
  rw [Real.norm_of_nonneg hA, Real.norm_of_nonneg (Nat.cast_nonneg k)]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h' : 1 / ((m0 : ℝ) + 1) < c := hm0
  have : (k : ℝ) / ((m0 : ℝ) + 1) ≤ c * k := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right h'.le hk0
  linarith
