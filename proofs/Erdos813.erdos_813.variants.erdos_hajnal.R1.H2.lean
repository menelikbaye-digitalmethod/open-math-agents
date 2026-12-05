import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R1

/-!
# Elementary Ramsey proof of the Erdős–Hajnal lower bound `n^(1/3) ≪ h(n)`

Credit: @SSJ2024

If every 7 vertices of a graph `G` contain a triangle, then `G` cannot contain two disjoint
independent sets of sizes `4` and `3` (their union is bipartite of size `7`, hence triangle-free).
Applying the Erdős–Szekeres Ramsey bound `R(4, k + 1) ≤ (k + 3).choose 3` and
`R(3, k + 1) ≤ (k + 2).choose 2` gives `n < (k + 3).choose 3 + 4`, where `k = G.cliqueNum`.
Thus `n ≤ 27 * h(n)^3` for all `n ≥ 7`, yielding `n^(1/3) = O(h(n))`.
-/

open Finset Filter Asymptotics

namespace E813Ramsey

private lemma choose_two_le_sq (m : ℕ) : Nat.choose m 2 ≤ m ^ 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private lemma choose_three_le_cube (m : ℕ) : Nat.choose m 3 ≤ m ^ 3 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.choose_succ_succ]
    have h2 := choose_two_le_sq m
    nlinarith

private lemma ramsey_choose {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ m r s : ℕ, r + s = m → 1 ≤ r → 1 ≤ s → ∀ U : Finset V,
      Nat.choose (r + s - 2) (r - 1) ≤ U.card →
      (∃ I ⊆ U, I.card = r ∧ ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.Adj u v) ∨
      (∃ C ⊆ U, G.IsNClique s C) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro r s hm hr hs U hU
    by_cases hr1 : r = 1
    · subst hr1
      have hne : U.Nonempty := Finset.card_pos.mp (by simpa using hU)
      obtain ⟨v, hv⟩ := hne
      left
      refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton v, ?_⟩
      intro u hu w hw hne
      simp only [Finset.mem_singleton] at hu hw
      exact (hne (hu.trans hw.symm)).elim
    · by_cases hs1 : s = 1
      · subst hs1
        have hpos : 1 ≤ U.card := by
          have : Nat.choose (r + 1 - 2) (r - 1) = 1 := by
            have : r + 1 - 2 = r - 1 := by omega
            rw [this, Nat.choose_self]
          omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        right
        exact ⟨{v}, Finset.singleton_subset_iff.mpr hv, SimpleGraph.isNClique_singleton.mpr rfl⟩
      · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        have hr' : 1 ≤ r' := by omega
        have hs' : 1 ≤ s' := by omega
        have hpascal : Nat.choose (r' + 1 + (s' + 1) - 2) (r' + 1 - 1) =
            Nat.choose (r' + (s' + 1) - 2) (r' - 1) + Nat.choose (r' + 1 + s' - 2) r' := by
          have h1 : r' + 1 + (s' + 1) - 2 = (r' + s' - 1) + 1 := by omega
          have h2 : r' + 1 - 1 = (r' - 1) + 1 := by omega
          have h3 : r' + (s' + 1) - 2 = r' + s' - 1 := by omega
          have h4 : r' + 1 + s' - 2 = r' + s' - 1 := by omega
          rw [h1, h2, h3, h4, Nat.choose_succ_succ]
          have : (r' - 1).succ = r' := by omega
          rw [this]
        have hpos : 0 < U.card := by
          have hc : 0 < Nat.choose (r' + 1 + (s' + 1) - 2) (r' + 1 - 1) :=
            Nat.choose_pos (by omega)
          omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        classical
        set U' := U.erase v
        set A := U'.filter (G.Adj v)
        set B := U'.filter (fun w => ¬ G.Adj v w)
        have hsum : A.card + B.card = U'.card :=
          Finset.card_filter_add_card_filter_not (s := U') (p := G.Adj v)
        have hcard' : U'.card + 1 = U.card := Finset.card_erase_add_one hv
        by_cases hB : Nat.choose (r' + (s' + 1) - 2) (r' - 1) ≤ B.card
        · rcases ih (r' + (s' + 1)) (by omega) r' (s' + 1) rfl hr' (by omega) B hB with
            ⟨I, hIB, hIcard, hIind⟩ | ⟨C, hCB, hC⟩
          · left
            have hvB : v ∉ B := by simp [B, U']
            have hvI : v ∉ I := fun h => hvB (hIB h)
            refine ⟨insert v I, ?_, ?_, ?_⟩
            · exact Finset.insert_subset_iff.mpr
                ⟨hv, hIB.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))⟩
            · rw [Finset.card_insert_of_notMem hvI, hIcard]
            · intro x hx y hy hxy
              simp only [Finset.mem_insert] at hx hy
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · exact (hxy rfl).elim
              · exact (Finset.mem_filter.mp (hIB hy)).2
              · intro hadj; exact (Finset.mem_filter.mp (hIB hx)).2 ((G.adj_comm _ _).mp hadj)
              · exact hIind x hx y hy hxy
          · right
            exact ⟨C, hCB.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hC⟩
        · have hA : Nat.choose (r' + 1 + s' - 2) r' ≤ A.card := by omega
          rcases ih (r' + 1 + s') (by omega) (r' + 1) s' rfl (by omega) hs' A hA with
            ⟨I, hIA, hIcard, hIind⟩ | ⟨C, hCA, hC⟩
          · left
            exact ⟨I, hIA.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)),
              hIcard, hIind⟩
          · right
            have hvA : v ∉ A := by simp [A, U']
            have hvC : v ∉ C := fun h => hvA (hCA h)
            refine ⟨insert v C, ?_, ?_⟩
            · exact Finset.insert_subset_iff.mpr
                ⟨hv, hCA.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))⟩
            · refine ⟨?_, by rw [Finset.card_insert_of_notMem hvC, hC.card_eq]⟩
              intro x hx y hy hxy
              simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · exact (hxy rfl).elim
              · exact (Finset.mem_filter.mp (hCA hy)).2
              · exact (G.adj_comm _ _).mp (Finset.mem_filter.mp (hCA hx)).2
              · exact hC.isClique hx hy hxy

private lemma card_lt_of_everySevenHasTriangle {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : Erdos813.EverySevenHasTriangle G) :
    n < Nat.choose (G.cliqueNum + 3) 3 + 4 := by
  by_contra hle
  push Not at hle
  set k := G.cliqueNum
  have hno : ∀ C : Finset (Fin n), ¬ G.IsNClique (k + 1) C := by
    intro C hC
    have := hC.isClique.card_le_cliqueNum
    rw [hC.card_eq] at this
    omega
  have h1 : Nat.choose (4 + (k + 1) - 2) (4 - 1) ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [show 4 + (k + 1) - 2 = k + 3 by omega, show (4 : ℕ) - 1 = 3 by rfl,
      Finset.card_univ, Fintype.card_fin]
    omega
  rcases ramsey_choose G (4 + (k + 1)) 4 (k + 1) rfl (by omega) (by omega) Finset.univ h1 with
    ⟨I₁, -, hI₁c, hI₁i⟩ | ⟨C, -, hC⟩
  · set U' := (Finset.univ : Finset (Fin n)) \ I₁
    have hU'c : U'.card = n - 4 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI₁c]
    have hchoose : Nat.choose (k + 2) 2 ≤ Nat.choose (k + 3) 3 := by
      have hsucc : Nat.choose (k + 3) 3 = Nat.choose (k + 2) 2 + Nat.choose (k + 2) 3 :=
        Nat.choose_succ_succ (k + 2) 2
      omega
    have h2 : Nat.choose (3 + (k + 1) - 2) (3 - 1) ≤ U'.card := by
      rw [show 3 + (k + 1) - 2 = k + 2 by omega, show (3 : ℕ) - 1 = 2 by rfl]
      omega
    rcases ramsey_choose G (3 + (k + 1)) 3 (k + 1) rfl (by omega) (by omega) U' h2 with
      ⟨I₂, hI₂U, hI₂c, hI₂i⟩ | ⟨C, -, hC⟩
    · have hdisj : Disjoint I₁ I₂ :=
        Finset.disjoint_left.mpr fun x hx₁ hx₂ => (Finset.mem_sdiff.mp (hI₂U hx₂)).2 hx₁
      have h7 : (I₁ ∪ I₂).card = 7 := by
        rw [Finset.card_union_of_disjoint hdisj, hI₁c, hI₂c]
      obtain ⟨t, htU, ht⟩ := hG (I₁ ∪ I₂) h7
      have hsub : t ⊆ (t ∩ I₁) ∪ (t ∩ I₂) := by
        intro x hx
        rcases Finset.mem_union.mp (htU hx) with hx₁ | hx₂
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hx₁⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hx₂⟩)
      have hsum : 3 ≤ (t ∩ I₁).card + (t ∩ I₂).card := by
        calc 3 = t.card := ht.card_eq.symm
          _ ≤ ((t ∩ I₁) ∪ (t ∩ I₂)).card := Finset.card_le_card hsub
          _ ≤ (t ∩ I₁).card + (t ∩ I₂).card := Finset.card_union_le _ _
      by_cases hA : 2 ≤ (t ∩ I₁).card
      · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (t ∩ I₁).card)
        exact hI₁i x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2 hxy
          (ht.isClique (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hxy)
      · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (t ∩ I₂).card)
        exact hI₂i x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2 hxy
          (ht.isClique (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hxy)
    · exact hno C hC
  · exact hno C hC

private lemma nat_bound_of_ge_seven {n : ℕ} (hn : 7 ≤ n) :
    n ≤ 27 * (Erdos813.h n) ^ 3 := by
  have hne : {k : ℕ | ∃ G : SimpleGraph (Fin n), Erdos813.EverySevenHasTriangle G ∧
      G.cliqueNum = k}.Nonempty :=
    ⟨(⊤ : SimpleGraph (Fin n)).cliqueNum, ⊤, Erdos813.everySevenHasTriangle_top n, rfl⟩
  obtain ⟨G, hG, hGk⟩ := Nat.sInf_mem hne
  have hGk' : G.cliqueNum = Erdos813.h n := hGk
  have hk3 : 3 ≤ Erdos813.h n := by
    obtain ⟨S, -, hSc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (by simpa [Fintype.card_fin] using hn)
    obtain ⟨t, -, ht⟩ := hG S hSc
    have := ht.isClique.card_le_cliqueNum
    rw [ht.card_eq, hGk'] at this
    exact this
  have hlt : n < Nat.choose (Erdos813.h n + 3) 3 + 4 := by
    simpa [hGk'] using card_lt_of_everySevenHasTriangle G hG
  set k := Erdos813.h n
  have hch : Nat.choose (k + 3) 3 ≤ (k + 3) ^ 3 := choose_three_le_cube (k + 3)
  have hle2k : k + 3 ≤ 2 * k := by omega
  have hpow1 : (k + 3) ^ 3 ≤ (2 * k) ^ 3 := Nat.pow_le_pow_left hle2k 3
  have hpow2 : 4 ≤ k ^ 3 := by
    have : 3 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk3 3
    omega
  have hpow : (k + 3) ^ 3 + 4 ≤ 27 * k ^ 3 := by
    calc (k + 3) ^ 3 + 4 ≤ (2 * k) ^ 3 + k ^ 3 := by omega
      _ = 9 * k ^ 3 := by ring
      _ ≤ 27 * k ^ 3 := by omega
  omega

end E813Ramsey

theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R1.H2 := by
  refine Asymptotics.IsBigO.of_bound 3 ?_
  filter_upwards [Filter.eventually_ge_atTop 7] with n hn
  have hnat : (n : ℝ) ≤ (3 * (Erdos813.h n : ℝ)) ^ 3 := by
    have h := E813Ramsey.nat_bound_of_ge_seven hn
    have h' : (n : ℝ) ≤ 27 * (Erdos813.h n : ℝ) ^ 3 := by exact_mod_cast h
    linarith
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hh0 : (0 : ℝ) ≤ 3 * (Erdos813.h n : ℝ) := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn0 _),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (Erdos813.h n : ℝ))]
  calc (n : ℝ) ^ (1 / 3 : ℝ)
      ≤ ((3 * (Erdos813.h n : ℝ)) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow hn0 hnat (by positivity)
    _ = ((3 * (Erdos813.h n : ℝ)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by norm_cast
    _ = (3 * (Erdos813.h n : ℝ)) ^ ((3 : ℝ) * (1 / 3 : ℝ)) :=
        (Real.rpow_mul hh0 3 (1 / 3)).symm
    _ = 3 * (Erdos813.h n : ℝ) := by norm_num
