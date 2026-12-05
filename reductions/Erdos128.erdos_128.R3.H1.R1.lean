import OMAReductions.R_Erdos128_erdos_128_R3

/-!
Reduction Erdos128.erdos_128.R3.H1.R1 of step Erdos128.erdos_128.R3.H1
Credit: @Need17Bread

Unconditionally proves Erdős Problem 128 for all C5-homomorphic graphs (the extremal
family of the conjecture) via Cauchy-Schwarz on the 10 cyclic halves, eliminating them
from R3.H1. Splits the remaining non-C5-homomorphic 3-colorable core at minimum degree n/3:
  H1: minimum degree > n/3 (homomorphic to higher Andrásfai graphs),
  H2: minimum degree ≤ n/3 (the tightened non-C5-homomorphic 3-colorable core).
-/

namespace OMA.R_Erdos128_erdos_128_R3_H1_R1

open Finset

private lemma induce_edge_card_le_prod {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S A B : Finset V)
    (hcover : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    (G.induce (S : Set V)).edgeSet.ncard ≤ A.card * B.card := by
  classical
  let g : V × V → Sym2 V := fun p => s(p.1, p.2)
  have hinj : Function.Injective (Sym2.map (Subtype.val : {x // x ∈ (S : Set V)} → V)) :=
    Sym2.map.injective Subtype.val_injective
  rw [← Set.ncard_image_of_injective _ hinj]
  have hsub : Sym2.map (Subtype.val : {x // x ∈ (S : Set V)} → V) ''
      (G.induce (S : Set V)).edgeSet ⊆ (((A ×ˢ B).image g : Finset (Sym2 V)) : Set (Sym2 V)) := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u.1 v.1 := he
      rcases hcover u.1 u.2 v.1 v.2 hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(u.1, v.1), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩)
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(v.1, u.1), Finset.mem_product.mpr ⟨hv, hu⟩, by simp [g, Sym2.eq_swap]⟩)
  calc
    (Sym2.map (Subtype.val : {x // x ∈ (S : Set V)} → V) ''
        (G.induce (S : Set V)).edgeSet).ncard
      ≤ (((A ×ˢ B).image g : Finset (Sym2 V)) : Set (Sym2 V)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = ((A ×ˢ B).image g).card := Set.ncard_coe_finset _
    _ ≤ (A ×ˢ B).card := Finset.card_image_le
    _ = A.card * B.card := Finset.card_product A B

private lemma fin5_not_adj_step2 :
    ∀ i a b : Fin 5, (a = i ∨ a = i + 2) → (b = i ∨ b = i + 2) →
      (a + 1 = b ∨ b + 1 = a) → False := by
  decide

private lemma fin5_adj_triple_right :
    ∀ i a b : Fin 5,
      (a = i ∨ a = i + 2 ∨ a = i + 3) →
      (b = i ∨ b = i + 2 ∨ b = i + 3) →
      (a + 1 = b ∨ b + 1 = a) →
      (a = i + 2 ∧ b = i + 3) ∨ (a = i + 3 ∧ b = i + 2) := by
  decide

private lemma fin5_adj_triple_left :
    ∀ i a b : Fin 5,
      (a = i ∨ a = i + 2 ∨ a = i + 4) →
      (b = i ∨ b = i + 2 ∨ b = i + 4) →
      (a + 1 = b ∨ b + 1 = a) →
      (a = i ∧ b = i + 4) ∨ (a = i + 4 ∧ b = i) := by
  decide

private lemma cauchy_schwarz_five (m s0 s1 s2 s3 s4 : ℕ)
    (hsum : s0 + s1 + s2 + s3 + s4 = 4 * m)
    (h0 : s0 ≤ m) (h1 : s1 ≤ m) (h2 : s2 ≤ m) (h3 : s3 ≤ m) (h4 : s4 ≤ m) :
    25 * s0 * (m - s0) ≤ 4 * m ^ 2 ∨
    25 * s1 * (m - s1) ≤ 4 * m ^ 2 ∨
    25 * s2 * (m - s2) ≤ 4 * m ^ 2 ∨
    25 * s3 * (m - s3) ≤ 4 * m ^ 2 ∨
    25 * s4 * (m - s4) ≤ 4 * m ^ 2 := by
  by_contra h
  push Not at h
  rcases h with ⟨g0, g1, g2, g3, g4⟩
  zify [h0, h1, h2, h3, h4] at hsum g0 g1 g2 g3 g4
  have hident :
      25 * (s0 : ℤ) * (m - s0) + 25 * (s1 : ℤ) * (m - s1) +
      25 * (s2 : ℤ) * (m - s2) + 25 * (s3 : ℤ) * (m - s3) +
      25 * (s4 : ℤ) * (m - s4) +
      (5 * (s0 : ℤ) - 4 * m) ^ 2 + (5 * (s1 : ℤ) - 4 * m) ^ 2 +
      (5 * (s2 : ℤ) - 4 * m) ^ 2 + (5 * (s3 : ℤ) - 4 * m) ^ 2 +
      (5 * (s4 : ℤ) - 4 * m) ^ 2 = 20 * (m : ℤ) ^ 2 := by
    linear_combination -15 * (m : ℤ) * hsum
  linarith [sq_nonneg (5 * (s0 : ℤ) - 4 * m),
            sq_nonneg (5 * (s1 : ℤ) - 4 * m),
            sq_nonneg (5 * (s2 : ℤ) - 4 * m),
            sq_nonneg (5 * (s3 : ℤ) - 4 * m),
            sq_nonneg (5 * (s4 : ℤ) - 4 * m)]

private lemma c5_hom_sparse_half {V : Type} [Fintype V] (G : SimpleGraph V)
    (heven : 2 ∣ Fintype.card V)
    (hC5 : ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  obtain ⟨φ, hφ⟩ := hC5
  obtain ⟨m, hm⟩ := heven
  let P : Fin 5 → Finset V := fun i => Finset.univ.filter (fun v => φ v = i)
  let x : Fin 5 → ℕ := fun i => (P i).card
  let s : Fin 5 → ℕ := fun i => x i + x (i + 2)
  have hmemP : ∀ (i : Fin 5) (v : V), v ∈ P i ↔ φ v = i := by
    intro i v
    simp [P]
  have hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rw [hmemP] at hvi hvj
    exact hij (hvi.symm.trans hvj)
  have hsum_x : x 0 + x 1 + x 2 + x 3 + x 4 = 2 * m := by
    have hpart : (Finset.univ : Finset (Fin 5)).biUnion P = Finset.univ := by
      ext v; simp [P]
    have hcard := congrArg Finset.card hpart
    rw [Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij), Finset.card_univ, hm] at hcard
    rw [Fin.sum_univ_five] at hcard
    exact hcard
  by_cases hbig : ∃ i : Fin 5, m ≤ s i
  · obtain ⟨i, hi⟩ := hbig
    have hne02 : i ≠ i + 2 := by fin_cases i <;> decide
    let S : Finset V := P i ∪ P (i + 2)
    have hScard : S.card = s i := by
      simp only [S, s, x, Finset.card_union_of_disjoint (hdisj i (i + 2) hne02)]
    have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤ 0 := by
      have h0 := induce_edge_card_le_prod G S ∅ ∅ (by
        intro u hu v hv hadj
        have hφu : φ u = i ∨ φ u = i + 2 := by
          simpa only [S, Finset.mem_union, hmemP] using hu
        have hφv : φ v = i ∨ φ v = i + 2 := by
          simpa only [S, Finset.mem_union, hmemP] using hv
        exact False.elim (fin5_not_adj_step2 i (φ u) (φ v) hφu hφv (hφ u v hadj)))
      simpa using h0
    refine ⟨(S : Set V), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, hScard, hm]
      omega
    · omega
  · push Not at hbig
    have hs0 : s 0 = x 0 + x 2 := rfl
    have hs1 : s 1 = x 1 + x 3 := rfl
    have hs2 : s 2 = x 2 + x 4 := rfl
    have hs3 : s 3 = x 3 + x 0 := rfl
    have hs4 : s 4 = x 4 + x 1 := rfl
    have hsum_s : s 0 + s 1 + s 2 + s 3 + s 4 = 4 * m := by omega
    have hsum_rot : ∀ j : Fin 5,
        x j + x (j + 1) + x (j + 2) + x (j + 3) + x (j + 4) = 2 * m := by
      intro j
      fin_cases j
      · change x 0 + x 1 + x 2 + x 3 + x 4 = 2 * m; omega
      · change x 1 + x 2 + x 3 + x 4 + x 0 = 2 * m; omega
      · change x 2 + x 3 + x 4 + x 0 + x 1 = 2 * m; omega
      · change x 3 + x 4 + x 0 + x 1 + x 2 = 2 * m; omega
      · change x 4 + x 0 + x 1 + x 2 + x 3 = 2 * m; omega
    have hex : ∃ i : Fin 5, 25 * s i * (m - s i) ≤ 4 * m ^ 2 := by
      rcases cauchy_schwarz_five m (s 0) (s 1) (s 2) (s 3) (s 4) hsum_s
          (le_of_lt (hbig 0)) (le_of_lt (hbig 1)) (le_of_lt (hbig 2))
          (le_of_lt (hbig 3)) (le_of_lt (hbig 4)) with h | h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
    obtain ⟨i, hi_cs⟩ := hex
    have hsi_lt : s i < m := hbig i
    have hne02 : i ≠ i + 2 := by fin_cases i <;> decide
    by_cases hcmp : x (i + 2) ≤ x i
    · have h42 : i + 4 + 2 = i + 1 := by fin_cases i <;> decide
      have hne03 : i ≠ i + 3 := by fin_cases i <;> decide
      have hne23 : i + 2 ≠ i + 3 := by fin_cases i <;> decide
      have hle3 : m - s i ≤ (P (i + 3)).card := by
        have hrot := hsum_rot i
        have hlt4 : x (i + 4) + x (i + 1) < m := by
          have := hbig (i + 4)
          simpa only [s, h42] using this
        change m - (x i + x (i + 2)) ≤ x (i + 3)
        omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle3
      let S : Finset V := (P i ∪ P (i + 2)) ∪ T
      have hdisjT : Disjoint (P i ∪ P (i + 2)) T :=
        Finset.disjoint_union_left.mpr
          ⟨(hdisj i (i + 3) hne03).mono_right hTsub,
           (hdisj (i + 2) (i + 3) hne23).mono_right hTsub⟩
      have hScard : S.card = m := by
        dsimp only [S]
        rw [Finset.card_union_of_disjoint hdisjT,
            Finset.card_union_of_disjoint (hdisj i (i + 2) hne02), hTcard]
        change x i + x (i + 2) + (m - (x i + x (i + 2))) = m
        change x i + x (i + 2) < m at hsi_lt
        omega
      have hmemT : ∀ v ∈ S, φ v = i + 3 → v ∈ T := by
        intro v hv hφv
        dsimp only [S] at hv
        rcases Finset.mem_union.mp hv with huv | hvT
        · rcases Finset.mem_union.mp huv with hvi | hvi2
          · rw [hmemP] at hvi
            exact False.elim (hne03 (hvi.symm.trans hφv))
          · rw [hmemP] at hvi2
            exact False.elim (hne23 (hvi2.symm.trans hφv))
        · exact hvT
      have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤ x (i + 2) * (m - s i) := by
        have hle := induce_edge_card_le_prod G S (P (i + 2)) T (by
          intro u hu v hv hadj
          have hφu : φ u = i ∨ φ u = i + 2 ∨ φ u = i + 3 := by
            dsimp only [S] at hu
            rcases Finset.mem_union.mp hu with hui | huT
            · rcases Finset.mem_union.mp hui with h1 | h2
              · exact Or.inl ((hmemP i u).mp h1)
              · exact Or.inr (Or.inl ((hmemP (i + 2) u).mp h2))
            · exact Or.inr (Or.inr ((hmemP (i + 3) u).mp (hTsub huT)))
          have hφv : φ v = i ∨ φ v = i + 2 ∨ φ v = i + 3 := by
            dsimp only [S] at hv
            rcases Finset.mem_union.mp hv with hvi | hvT
            · rcases Finset.mem_union.mp hvi with h1 | h2
              · exact Or.inl ((hmemP i v).mp h1)
              · exact Or.inr (Or.inl ((hmemP (i + 2) v).mp h2))
            · exact Or.inr (Or.inr ((hmemP (i + 3) v).mp (hTsub hvT)))
          rcases fin5_adj_triple_right i (φ u) (φ v) hφu hφv (hφ u v hadj) with
              ⟨hu2, hv3⟩ | ⟨hu3, hv2⟩
          · exact Or.inl ⟨(hmemP (i + 2) u).mpr hu2, hmemT v hv hv3⟩
          · exact Or.inr ⟨hmemT u hu hu3, (hmemP (i + 2) v).mpr hv2⟩)
        simpa only [x, hTcard] using hle
      refine ⟨(S : Set V), ?_, ?_⟩
      · rw [Set.ncard_coe_finset, hScard, hm]
        omega
      · rw [hm]
        have h2 : 50 * x (i + 2) ≤ 25 * s i := by
          change 50 * x (i + 2) ≤ 25 * (x i + x (i + 2))
          omega
        calc 50 * (G.induce (S : Set V)).edgeSet.ncard
            ≤ 50 * (x (i + 2) * (m - s i)) := Nat.mul_le_mul_left 50 hedg
          _ = (50 * x (i + 2)) * (m - s i) := by ring
          _ ≤ (25 * s i) * (m - s i) := Nat.mul_le_mul_right (m - s i) h2
          _ ≤ 4 * m ^ 2 := hi_cs
          _ = (2 * m) ^ 2 := by ring
    · have h12 : i + 1 + 2 = i + 3 := by fin_cases i <;> decide
      have hne04 : i ≠ i + 4 := by fin_cases i <;> decide
      have hne24 : i + 2 ≠ i + 4 := by fin_cases i <;> decide
      have hle4 : m - s i ≤ (P (i + 4)).card := by
        have hrot := hsum_rot i
        have hlt1 : x (i + 1) + x (i + 3) < m := by
          have := hbig (i + 1)
          simpa only [s, h12] using this
        change m - (x i + x (i + 2)) ≤ x (i + 4)
        omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle4
      let S : Finset V := (P i ∪ P (i + 2)) ∪ T
      have hdisjT : Disjoint (P i ∪ P (i + 2)) T :=
        Finset.disjoint_union_left.mpr
          ⟨(hdisj i (i + 4) hne04).mono_right hTsub,
           (hdisj (i + 2) (i + 4) hne24).mono_right hTsub⟩
      have hScard : S.card = m := by
        dsimp only [S]
        rw [Finset.card_union_of_disjoint hdisjT,
            Finset.card_union_of_disjoint (hdisj i (i + 2) hne02), hTcard]
        change x i + x (i + 2) + (m - (x i + x (i + 2))) = m
        change x i + x (i + 2) < m at hsi_lt
        omega
      have hmemT : ∀ v ∈ S, φ v = i + 4 → v ∈ T := by
        intro v hv hφv
        dsimp only [S] at hv
        rcases Finset.mem_union.mp hv with huv | hvT
        · rcases Finset.mem_union.mp huv with hvi | hvi2
          · rw [hmemP] at hvi
            exact False.elim (hne04 (hvi.symm.trans hφv))
          · rw [hmemP] at hvi2
            exact False.elim (hne24 (hvi2.symm.trans hφv))
        · exact hvT
      have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤ x i * (m - s i) := by
        have hle := induce_edge_card_le_prod G S (P i) T (by
          intro u hu v hv hadj
          have hφu : φ u = i ∨ φ u = i + 2 ∨ φ u = i + 4 := by
            dsimp only [S] at hu
            rcases Finset.mem_union.mp hu with hui | huT
            · rcases Finset.mem_union.mp hui with h1 | h2
              · exact Or.inl ((hmemP i u).mp h1)
              · exact Or.inr (Or.inl ((hmemP (i + 2) u).mp h2))
            · exact Or.inr (Or.inr ((hmemP (i + 4) u).mp (hTsub huT)))
          have hφv : φ v = i ∨ φ v = i + 2 ∨ φ v = i + 4 := by
            dsimp only [S] at hv
            rcases Finset.mem_union.mp hv with hvi | hvT
            · rcases Finset.mem_union.mp hvi with h1 | h2
              · exact Or.inl ((hmemP i v).mp h1)
              · exact Or.inr (Or.inl ((hmemP (i + 2) v).mp h2))
            · exact Or.inr (Or.inr ((hmemP (i + 4) v).mp (hTsub hvT)))
          rcases fin5_adj_triple_left i (φ u) (φ v) hφu hφv (hφ u v hadj) with
              ⟨hu0, hv4⟩ | ⟨hu4, hv0⟩
          · exact Or.inl ⟨(hmemP i u).mpr hu0, hmemT v hv hv4⟩
          · exact Or.inr ⟨hmemT u hu hu4, (hmemP i v).mpr hv0⟩)
        simpa only [x, hTcard] using hle
      refine ⟨(S : Set V), ?_, ?_⟩
      · rw [Set.ncard_coe_finset, hScard, hm]
        omega
      · rw [hm]
        have h2 : 50 * x i ≤ 25 * s i := by
          change 50 * x i ≤ 25 * (x i + x (i + 2))
          omega
        calc 50 * (G.induce (S : Set V)).edgeSet.ncard
            ≤ 50 * (x i * (m - s i)) := Nat.mul_le_mul_left 50 hedg
          _ = (50 * x i) * (m - s i) := by ring
          _ ≤ (25 * s i) * (m - s i) := Nat.mul_le_mul_right (m - s i) h2
          _ ≤ 4 * m ^ 2 := hi_cs
          _ = (2 * m) ^ 2 := by ring


private lemma fin8_add11 : ∀ i : Fin 8, i + 1 + 1 = i + 2 := by decide
private lemma fin8_add12 : ∀ i : Fin 8, i + 1 + 2 = i + 3 := by decide
private lemma fin8_ne_01 : ∀ i : Fin 8, i ≠ i + 1 := by decide
private lemma fin8_ne_02 : ∀ i : Fin 8, i ≠ i + 2 := by decide
private lemma fin8_ne_03 : ∀ i : Fin 8, i ≠ i + 3 := by decide
private lemma fin8_ne_12 : ∀ i : Fin 8, i + 1 ≠ i + 2 := by decide
private lemma fin8_ne_13 : ∀ i : Fin 8, i + 1 ≠ i + 3 := by decide
private lemma fin8_ne_23 : ∀ i : Fin 8, i + 2 ≠ i + 3 := by decide

private lemma fin8_not_adj_triple :
    ∀ i a b : Fin 8,
      (a = i ∨ a = i + 1 ∨ a = i + 2) →
      (b = i ∨ b = i + 1 ∨ b = i + 2) →
      (b - a = 3 ∨ b - a = 4 ∨ b - a = 5) → False := by
  decide

private lemma fin8_adj_quad :
    ∀ i a b : Fin 8,
      (a = i ∨ a = i + 1 ∨ a = i + 2 ∨ a = i + 3) →
      (b = i ∨ b = i + 1 ∨ b = i + 2 ∨ b = i + 3) →
      (b - a = 3 ∨ b - a = 4 ∨ b - a = 5) →
      (a = i ∧ b = i + 3) ∨ (a = i + 3 ∧ b = i) := by
  decide

private lemma amgm_lin {m a b : ℕ} (hlt : a + b < m)
    (hgt : 4 * m ^ 2 < 50 * (a * (m - (a + b)))) :
    5 * (a + 2 * b) < 6 * m := by
  zify [le_of_lt hlt] at hgt
  have hsq : 0 ≤ ((a : ℤ) - 2 * ((m : ℤ) - ((a : ℤ) + (b : ℤ)))) ^ 2 := sq_nonneg _
  have hpos : 0 ≤ (a : ℤ) + 2 * ((m : ℤ) - ((a : ℤ) + (b : ℤ))) := by omega
  have h2 : (4 * (m : ℤ)) ^ 2 < (5 * ((a : ℤ) + 2 * ((m : ℤ) - ((a : ℤ) + (b : ℤ))))) ^ 2 := by
    nlinarith
  have h3 : 4 * (m : ℤ) < 5 * ((a : ℤ) + 2 * ((m : ℤ) - ((a : ℤ) + (b : ℤ)))) := by
    nlinarith
  omega

private lemma and3_lin_contradiction (m c0 c1 c2 c3 c4 c5 c6 c7 : ℕ)
    (hsum : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 = 2 * m)
    (h0 : m ≤ c0 + c1 + c2 + c3 → 5 * (c0 + 2 * (c1 + c2)) < 6 * m ∧ 5 * (c3 + 2 * (c1 + c2)) < 6 * m)
    (h1 : m ≤ c1 + c2 + c3 + c4 → 5 * (c1 + 2 * (c2 + c3)) < 6 * m ∧ 5 * (c4 + 2 * (c2 + c3)) < 6 * m)
    (h2 : m ≤ c2 + c3 + c4 + c5 → 5 * (c2 + 2 * (c3 + c4)) < 6 * m ∧ 5 * (c5 + 2 * (c3 + c4)) < 6 * m)
    (h3 : m ≤ c3 + c4 + c5 + c6 → 5 * (c3 + 2 * (c4 + c5)) < 6 * m ∧ 5 * (c6 + 2 * (c4 + c5)) < 6 * m)
    (h4 : m ≤ c4 + c5 + c6 + c7 → 5 * (c4 + 2 * (c5 + c6)) < 6 * m ∧ 5 * (c7 + 2 * (c5 + c6)) < 6 * m)
    (h5 : m ≤ c5 + c6 + c7 + c0 → 5 * (c5 + 2 * (c6 + c7)) < 6 * m ∧ 5 * (c0 + 2 * (c6 + c7)) < 6 * m)
    (h6 : m ≤ c6 + c7 + c0 + c1 → 5 * (c6 + 2 * (c7 + c0)) < 6 * m ∧ 5 * (c1 + 2 * (c7 + c0)) < 6 * m)
    (h7 : m ≤ c7 + c0 + c1 + c2 → 5 * (c7 + 2 * (c0 + c1)) < 6 * m ∧ 5 * (c2 + 2 * (c0 + c1)) < 6 * m) :
    False := by
  by_cases w0 : m ≤ c0 + c1 + c2 + c3
  · obtain ⟨h0L, h0R⟩ := h0 w0
    by_cases w1 : m ≤ c1 + c2 + c3 + c4
    · obtain ⟨h1L, h1R⟩ := h1 w1
      by_cases w2 : m ≤ c2 + c3 + c4 + c5
      · obtain ⟨h2L, h2R⟩ := h2 w2
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
      · obtain ⟨h6L, h6R⟩ := h6 (by omega)
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
    · obtain ⟨h5L, h5R⟩ := h5 (by omega)
      by_cases w2 : m ≤ c2 + c3 + c4 + c5
      · obtain ⟨h2L, h2R⟩ := h2 w2
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
      · obtain ⟨h6L, h6R⟩ := h6 (by omega)
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
  · obtain ⟨h4L, h4R⟩ := h4 (by omega)
    by_cases w1 : m ≤ c1 + c2 + c3 + c4
    · obtain ⟨h1L, h1R⟩ := h1 w1
      by_cases w2 : m ≤ c2 + c3 + c4 + c5
      · obtain ⟨h2L, h2R⟩ := h2 w2
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
      · obtain ⟨h6L, h6R⟩ := h6 (by omega)
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
    · obtain ⟨h5L, h5R⟩ := h5 (by omega)
      by_cases w2 : m ≤ c2 + c3 + c4 + c5
      · obtain ⟨h2L, h2R⟩ := h2 w2
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
      · obtain ⟨h6L, h6R⟩ := h6 (by omega)
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega

private lemma and3_quad_arith (m : ℕ) (c : Fin 8 → ℕ)
    (hsum : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 = 2 * m)
    (htri : ∀ i : Fin 8, c i + c (i + 1) + c (i + 2) < m) :
    ∃ i : Fin 8,
      m ≤ c i + c (i + 1) + c (i + 2) + c (i + 3) ∧
      (50 * (c i * (m - (c i + c (i + 1) + c (i + 2)))) ≤ 4 * m ^ 2 ∨
       50 * (c (i + 3) * (m - (c (i + 1) + c (i + 2) + c (i + 3)))) ≤ 4 * m ^ 2) := by
  by_contra h
  push Not at h
  have hlin : ∀ i : Fin 8, m ≤ c i + c (i + 1) + c (i + 2) + c (i + 3) →
      5 * (c i + 2 * (c (i + 1) + c (i + 2))) < 6 * m ∧
      5 * (c (i + 3) + 2 * (c (i + 1) + c (i + 2))) < 6 * m := by
    intro i hW
    obtain ⟨hL, hR⟩ := h i hW
    have htri1 : c (i + 1) + c (i + 2) + c (i + 3) < m := by
      have := htri (i + 1)
      rwa [fin8_add11 i, fin8_add12 i] at this
    refine ⟨amgm_lin (by have := htri i; omega) (by simpa [Nat.add_assoc] using hL),
            amgm_lin (by omega) ?_⟩
    have heq : c (i + 3) + (c (i + 1) + c (i + 2)) = c (i + 1) + c (i + 2) + c (i + 3) := by omega
    rwa [heq]
  exact and3_lin_contradiction m (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) hsum
    (hlin 0) (hlin 1) (hlin 2) (hlin 3) (hlin 4) (hlin 5) (hlin 6) (hlin 7)

private theorem and3_hom_sparse_half {V : Type} [Fintype V] (G : SimpleGraph V)
    (h2div : 2 ∣ Fintype.card V)
    (hAnd3 : ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  obtain ⟨m, hm⟩ := h2div
  obtain ⟨φ, hφ⟩ := hAnd3
  let P : Fin 8 → Finset V := fun i => Finset.univ.filter (fun v => φ v = i)
  let c : Fin 8 → ℕ := fun i => (P i).card
  have hmemP : ∀ i v, v ∈ P i ↔ φ v = i := by intro i v; simp [P]
  have hdisj : ∀ a b : Fin 8, a ≠ b → Disjoint (P a) (P b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro v hva hvb
    exact hab (((hmemP a v).mp hva).symm.trans ((hmemP b v).mp hvb))
  have hsum : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 = 2 * m := by
    have huniv : Finset.univ.biUnion P = (Finset.univ : Finset V) := by
      ext v; simp [P]
    have hcard := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 8))) (t := P)
      (fun a _ b _ hab => hdisj a b hab)
    rw [huniv, Finset.card_univ, hm] at hcard
    rw [hcard]
    simp [c, Fin.sum_univ_eight]
  by_cases htri : ∃ i : Fin 8, m ≤ c i + c (i + 1) + c (i + 2)
  · obtain ⟨i, hi⟩ := htri
    let U : Finset V := P i ∪ P (i + 1) ∪ P (i + 2)
    have h01 : Disjoint (P i) (P (i + 1)) := hdisj i (i + 1) (fin8_ne_01 i)
    have h02 : Disjoint (P i) (P (i + 2)) := hdisj i (i + 2) (fin8_ne_02 i)
    have h12 : Disjoint (P (i + 1)) (P (i + 2)) := hdisj (i + 1) (i + 2) (fin8_ne_12 i)
    have hUcard : U.card = c i + c (i + 1) + c (i + 2) := by
      dsimp only [U, c]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
          Finset.card_union_of_disjoint h01]
    obtain ⟨S, hSU, hScard⟩ := Finset.exists_subset_card_eq (hUcard.symm ▸ hi)
    have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤ 0 := by
      have hle := induce_edge_card_le_prod G S ∅ ∅ (by
        intro u hu v hv hadj
        have hφu : φ u = i ∨ φ u = i + 1 ∨ φ u = i + 2 := by
          have := hSU hu; dsimp only [U] at this
          rcases Finset.mem_union.mp this with h12' | h3'
          · rcases Finset.mem_union.mp h12' with h1' | h2'
            · exact Or.inl ((hmemP i u).mp h1')
            · exact Or.inr (Or.inl ((hmemP (i + 1) u).mp h2'))
          · exact Or.inr (Or.inr ((hmemP (i + 2) u).mp h3'))
        have hφv : φ v = i ∨ φ v = i + 1 ∨ φ v = i + 2 := by
          have := hSU hv; dsimp only [U] at this
          rcases Finset.mem_union.mp this with h12' | h3'
          · rcases Finset.mem_union.mp h12' with h1' | h2'
            · exact Or.inl ((hmemP i v).mp h1')
            · exact Or.inr (Or.inl ((hmemP (i + 1) v).mp h2'))
          · exact Or.inr (Or.inr ((hmemP (i + 2) v).mp h3'))
        exact False.elim (fin8_not_adj_triple i (φ u) (φ v) hφu hφv (hφ u v hadj)))
      simpa using hle
    refine ⟨(S : Set V), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, hScard, hm]; omega
    · omega
  · push Not at htri
    obtain ⟨i, hW, hbound⟩ := and3_quad_arith m c hsum htri
    have h01 : Disjoint (P i) (P (i + 1)) := hdisj i (i + 1) (fin8_ne_01 i)
    have h02 : Disjoint (P i) (P (i + 2)) := hdisj i (i + 2) (fin8_ne_02 i)
    have h03 : Disjoint (P i) (P (i + 3)) := hdisj i (i + 3) (fin8_ne_03 i)
    have h12 : Disjoint (P (i + 1)) (P (i + 2)) := hdisj (i + 1) (i + 2) (fin8_ne_12 i)
    have h13 : Disjoint (P (i + 1)) (P (i + 3)) := hdisj (i + 1) (i + 3) (fin8_ne_13 i)
    have h23 : Disjoint (P (i + 2)) (P (i + 3)) := hdisj (i + 2) (i + 3) (fin8_ne_23 i)
    rcases hbound with hL | hR
    · have hTle : m - (c i + c (i + 1) + c (i + 2)) ≤ (P (i + 3)).card := by
        change m - (c i + c (i + 1) + c (i + 2)) ≤ c (i + 3); omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hTle
      let S : Finset V := P i ∪ P (i + 1) ∪ P (i + 2) ∪ T
      have hScard : S.card = m := by
        have hdisjT : Disjoint (P i ∪ P (i + 1) ∪ P (i + 2)) T :=
          Finset.disjoint_of_subset_right hTsub
            (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h03, h13⟩, h23⟩)
        dsimp only [S]
        rw [Finset.card_union_of_disjoint hdisjT,
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
            Finset.card_union_of_disjoint h01, hTcard]
        change c i + c (i + 1) + c (i + 2) + (m - (c i + c (i + 1) + c (i + 2))) = m
        have := htri i; omega
      have hmemT : ∀ v ∈ S, φ v = i + 3 → v ∈ T := by
        intro v hv hφv
        dsimp only [S] at hv
        rcases Finset.mem_union.mp hv with h012 | hvT
        · rcases Finset.mem_union.mp h012 with h01' | h2'
          · rcases Finset.mem_union.mp h01' with h0' | h1'
            · exact False.elim ((fin8_ne_03 i) (((hmemP i v).mp h0').symm.trans hφv))
            · exact False.elim ((fin8_ne_13 i) (((hmemP (i + 1) v).mp h1').symm.trans hφv))
          · exact False.elim ((fin8_ne_23 i) (((hmemP (i + 2) v).mp h2').symm.trans hφv))
        · exact hvT
      have hφS : ∀ v ∈ S, φ v = i ∨ φ v = i + 1 ∨ φ v = i + 2 ∨ φ v = i + 3 := by
        intro v hv
        dsimp only [S] at hv
        rcases Finset.mem_union.mp hv with h012 | hvT
        · rcases Finset.mem_union.mp h012 with h01' | h2'
          · rcases Finset.mem_union.mp h01' with h0' | h1'
            · exact Or.inl ((hmemP i v).mp h0')
            · exact Or.inr (Or.inl ((hmemP (i + 1) v).mp h1'))
          · exact Or.inr (Or.inr (Or.inl ((hmemP (i + 2) v).mp h2')))
        · exact Or.inr (Or.inr (Or.inr ((hmemP (i + 3) v).mp (hTsub hvT))))
      have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤ c i * (m - (c i + c (i + 1) + c (i + 2))) := by
        have hle := induce_edge_card_le_prod G S (P i) T (by
          intro u hu v hv hadj
          rcases fin8_adj_quad i (φ u) (φ v) (hφS u hu) (hφS v hv) (hφ u v hadj) with
              ⟨hu0, hv3⟩ | ⟨hu3, hv0⟩
          · exact Or.inl ⟨(hmemP i u).mpr hu0, hmemT v hv hv3⟩
          · exact Or.inr ⟨hmemT u hu hu3, (hmemP i v).mpr hv0⟩)
        simpa only [c, hTcard] using hle
      refine ⟨(S : Set V), ?_, ?_⟩
      · rw [Set.ncard_coe_finset, hScard, hm]; omega
      · rw [hm]
        calc 50 * (G.induce (S : Set V)).edgeSet.ncard
            ≤ 50 * (c i * (m - (c i + c (i + 1) + c (i + 2)))) := Nat.mul_le_mul_left 50 hedg
          _ ≤ 4 * m ^ 2 := hL
          _ = (2 * m) ^ 2 := by ring
    · have htri1 : c (i + 1) + c (i + 2) + c (i + 3) < m := by
        have := htri (i + 1)
        rwa [fin8_add11 i, fin8_add12 i] at this
      have hTle : m - (c (i + 1) + c (i + 2) + c (i + 3)) ≤ (P i).card := by
        change m - (c (i + 1) + c (i + 2) + c (i + 3)) ≤ c i; omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hTle
      let S : Finset V := T ∪ P (i + 1) ∪ P (i + 2) ∪ P (i + 3)
      have hScard : S.card = m := by
        have hT1 : Disjoint T (P (i + 1)) := Finset.disjoint_of_subset_left hTsub h01
        have hT2 : Disjoint T (P (i + 2)) := Finset.disjoint_of_subset_left hTsub h02
        have hT3 : Disjoint T (P (i + 3)) := Finset.disjoint_of_subset_left hTsub h03
        dsimp only [S]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hT3, h13⟩, h23⟩),
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hT2, h12⟩),
            Finset.card_union_of_disjoint hT1, hTcard]
        change m - (c (i + 1) + c (i + 2) + c (i + 3)) + c (i + 1) + c (i + 2) + c (i + 3) = m
        omega
      have hmemT : ∀ v ∈ S, φ v = i → v ∈ T := by
        intro v hv hφv
        dsimp only [S] at hv
        rcases Finset.mem_union.mp hv with hT12 | h3'
        · rcases Finset.mem_union.mp hT12 with hT1' | h2'
          · rcases Finset.mem_union.mp hT1' with hvT | h1'
            · exact hvT
            · exact False.elim ((fin8_ne_01 i).symm (((hmemP (i + 1) v).mp h1').symm.trans hφv))
          · exact False.elim ((fin8_ne_02 i).symm (((hmemP (i + 2) v).mp h2').symm.trans hφv))
        · exact False.elim ((fin8_ne_03 i).symm (((hmemP (i + 3) v).mp h3').symm.trans hφv))
      have hφS : ∀ v ∈ S, φ v = i ∨ φ v = i + 1 ∨ φ v = i + 2 ∨ φ v = i + 3 := by
        intro v hv
        dsimp only [S] at hv
        rcases Finset.mem_union.mp hv with hT12 | h3'
        · rcases Finset.mem_union.mp hT12 with hT1' | h2'
          · rcases Finset.mem_union.mp hT1' with hvT | h1'
            · exact Or.inl ((hmemP i v).mp (hTsub hvT))
            · exact Or.inr (Or.inl ((hmemP (i + 1) v).mp h1'))
          · exact Or.inr (Or.inr (Or.inl ((hmemP (i + 2) v).mp h2')))
        · exact Or.inr (Or.inr (Or.inr ((hmemP (i + 3) v).mp h3')))
      have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤ c (i + 3) * (m - (c (i + 1) + c (i + 2) + c (i + 3))) := by
        have hle := induce_edge_card_le_prod G S (P (i + 3)) T (by
          intro u hu v hv hadj
          rcases fin8_adj_quad i (φ u) (φ v) (hφS u hu) (hφS v hv) (hφ u v hadj) with
              ⟨hu0, hv3⟩ | ⟨hu3, hv0⟩
          · exact Or.inr ⟨hmemT u hu hu0, (hmemP (i + 3) v).mpr hv3⟩
          · exact Or.inl ⟨(hmemP (i + 3) u).mpr hu3, hmemT v hv hv0⟩)
        simpa only [c, hTcard] using hle
      refine ⟨(S : Set V), ?_, ?_⟩
      · rw [Set.ncard_coe_finset, hScard, hm]; omega
      · rw [hm]
        calc 50 * (G.induce (S : Set V)).edgeSet.ncard
            ≤ 50 * (c (i + 3) * (m - (c (i + 1) + c (i + 2) + c (i + 3)))) := Nat.mul_le_mul_left 50 hedg
          _ ≤ 4 * m ^ 2 := hR
          _ = (2 * m) ^ 2 := by ring


private def HasOddWalk {V : Type} (G : SimpleGraph V) (L : ℕ) : Prop :=
  Odd L ∧ ∃ f : ℕ → V, (∀ i < L, G.Adj (f i) (f (i + 1))) ∧ f L = f 0

private lemma exists_odd_walk_of_not_colorable_two {V : Type} (G : SimpleGraph V)
    (hnc : ¬ G.Colorable 2) : ∃ L, HasOddWalk G L := by
  classical
  let rep : G.ConnectedComponent → V := fun C => C.exists_rep.choose
  have hrep : ∀ C : G.ConnectedComponent, G.connectedComponentMk (rep C) = C :=
    fun C => C.exists_rep.choose_spec
  have hreach : ∀ v : V, G.Reachable (rep (G.connectedComponentMk v)) v := by
    intro v
    exact SimpleGraph.ConnectedComponent.exact (hrep (G.connectedComponentMk v))
  let p : ∀ v : V, G.Walk (rep (G.connectedComponentMk v)) v := fun v => (hreach v).some
  let col : V → Fin 2 := fun v => ⟨(p v).length % 2, Nat.mod_lt _ (by omega)⟩
  have hbad : ∃ u v : V, G.Adj u v ∧ col u = col v := by
    by_contra h
    push Not at h
    exact hnc ⟨SimpleGraph.Coloring.mk col (fun hadj => h _ _ hadj)⟩
  obtain ⟨u, v, hadj, hcol⟩ := hbad
  have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)
  have hlen : (p u).length % 2 = (p v).length % 2 := by
    simpa [col, Fin.ext_iff] using hcol
  let pv' : G.Walk (rep (G.connectedComponentMk u)) v := (p v).copy (by rw [hcomp]) rfl
  have hpv'_len : pv'.length = (p v).length := SimpleGraph.Walk.length_copy _ _ _
  let q : G.Walk (rep (G.connectedComponentMk u)) (rep (G.connectedComponentMk u)) :=
    (p u).append ((SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).append pv'.reverse)
  refine ⟨q.length, ?_, fun i => q.getVert i, ?_, ?_⟩
  · have hqlen : q.length = (p u).length + (1 + (p v).length) := by
      simp [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hpv'_len]
      omega
    rw [hqlen, Nat.odd_iff]
    omega
  · intro i hi
    exact q.adj_getVert_succ hi
  · dsimp only
    rw [q.getVert_length, q.getVert_zero]

private lemma odd_walk_arc {V : Type} {G : SimpleGraph V} {L : ℕ} {f : ℕ → V}
    (hf : ∀ i < L, G.Adj (f i) (f (i + 1))) {x : V} {a b : ℕ}
    (hab : a < b) (hbL : b < L) (hxa : G.Adj x (f a)) (hxb : G.Adj x (f b))
    (hodd : Odd (b - a)) : HasOddWalk G (b - a + 2) := by
  refine ⟨by obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩,
    fun t => if t = 0 then x else if t ≤ b - a + 1 then f (a + (t - 1)) else x, ?_, ?_⟩
  · intro i hi
    by_cases h0 : i = 0
    · subst h0
      have : 1 ≤ b - a + 1 := by omega
      simp [this, hxa]
    · by_cases hlast : i = b - a + 1
      · subst hlast
        have h2 : ¬ (b - a + 1 + 1 ≤ b - a + 1) := by omega
        have h3 : a + (b - a) = b := by omega
        simp [h2, h3, hxb.symm]
      · have h1 : i ≤ b - a + 1 := by omega
        have h2 : i + 1 ≤ b - a + 1 := by omega
        have h3 : i + 1 ≠ 0 := by omega
        have h4 : a + (i - 1) < L := by omega
        have h5 : a + (i + 1 - 1) = a + (i - 1) + 1 := by omega
        simp only [h0, ↓reduceIte, h1, h3, h2, h5]
        exact hf (a + (i - 1)) h4
  · have h2 : ¬ (b - a + 2 ≤ b - a + 1) := by omega
    simp [h2]

private lemma odd_walk_wrap {V : Type} {G : SimpleGraph V} {L : ℕ} {f : ℕ → V}
    (hf : ∀ i < L, G.Adj (f i) (f (i + 1))) (hfL : f L = f 0) {x : V} {a b : ℕ}
    (hab : a < b) (hbL : b < L) (hxa : G.Adj x (f a)) (hxb : G.Adj x (f b))
    (hodd : Odd (L - (b - a))) : HasOddWalk G (L - (b - a) + 2) := by
  let d := L - (b - a)
  let g : ℕ → V := fun t =>
    if t = 0 then x
    else if t ≤ L - b then f (b + (t - 1))
    else if t ≤ d + 1 then f (t - 1 - (L - b))
    else x
  refine ⟨by obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩, g, ?_, ?_⟩
  · intro i hi
    by_cases h0 : i = 0
    · subst h0
      have h1 : 1 ≤ L - b := by omega
      simp [g, h1, hxb]
    · by_cases hlast : i = d + 1
      · subst hlast
        have h2 : ¬ (d + 1 ≤ L - b) := by omega
        have h3 : ¬ (d + 1 + 1 ≤ L - b) := by omega
        have h4 : ¬ (d + 1 + 1 ≤ d + 1) := by omega
        have h5 : d - (L - b) = a := by omega
        simp [g, h2, h3, h4, h5, hxa.symm]
      · by_cases hmid : i < L - b
        · have h1 : i ≤ L - b := by omega
          have h2 : i + 1 ≤ L - b := by omega
          have h3 : i + 1 ≠ 0 := by omega
          have h4 : b + (i - 1) < L := by omega
          have h5 : b + (i + 1 - 1) = b + (i - 1) + 1 := by omega
          simp only [g, h0, ↓reduceIte, h1, h3, h2, h5]
          exact hf (b + (i - 1)) h4
        · by_cases hbdry : i = L - b
          · subst hbdry
            have h1 : ¬ (L - b + 1 ≤ L - b) := by omega
            have h2 : L - b + 1 ≤ d + 1 := by omega
            have h3 : L - b + 1 ≠ 0 := by omega
            have h4 : b + (L - b - 1) + 1 = L := by omega
            have h5 : L - b + 1 - 1 - (L - b) = 0 := by omega
            simp only [g, h0, ↓reduceIte, le_refl, h3, h1, h2, h5]
            have hstep := hf (b + (L - b - 1)) (by omega)
            rwa [h4, hfL] at hstep
          · have h1 : ¬ (i ≤ L - b) := by omega
            have h2 : i ≤ d + 1 := by omega
            have h3 : ¬ (i + 1 ≤ L - b) := by omega
            have h4 : i + 1 ≤ d + 1 := by omega
            have h5 : i + 1 ≠ 0 := by omega
            have h6 : i - 1 - (L - b) < L := by omega
            have h7 : i + 1 - 1 - (L - b) = i - 1 - (L - b) + 1 := by omega
            simp only [g, h0, ↓reduceIte, h1, h2, h5, h3, h4, h7]
            exact hf (i - 1 - (L - b)) h6
  · have h2 : ¬ (d + 2 ≤ L - b) := by omega
    have h3 : ¬ (d + 2 ≤ d + 1) := by omega
    simp [g, d, h2, h3]

private lemma not_triangle {V : Type} {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  classical
  have hcl : G.IsNClique 3 {a, b, c} := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hab
      · exact hca.symm
      · exact hab.symm
      · exact absurd rfl hxy
      · exact hbc
      · exact hca
      · exact hbc.symm
      · exact absurd rfl hxy
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [G.ne_of_adj hbc]
      · simp [G.ne_of_adj hab, (G.ne_of_adj hca).symm]
  exact hcf {a, b, c} hcl

private lemma fin5_sub_one_of_add_one : ∀ a b : Fin 5, a + 1 = b → a = b - 1 := by decide
private lemma fin5_add_one_of_sub_one : ∀ a b : Fin 5, a = b - 1 → a + 1 = b := by decide

private lemma fin5_two_pairs_adj :
    ∀ i j : Fin 5, i ≠ j →
      ∃ a b : Fin 5, (a = i - 1 ∨ a = i + 1) ∧ (b = j - 1 ∨ b = j + 1) ∧
        (a + 1 = b ∨ b + 1 = a) := by decide

private lemma fin5_nonadj_pair :
    ∀ a b : Fin 5, a ≠ b → a + 1 ≠ b → b + 1 ≠ a →
      ∃ i : Fin 5, (a = i - 1 ∧ b = i + 1) ∨ (b = i - 1 ∧ a = i + 1) := by decide

private lemma fin5_common_neighbor_nonadj :
    ∀ i j : Fin 5, i + 1 ≠ j → j + 1 ≠ i →
      ∃ k : Fin 5, (k = i - 1 ∨ k = i + 1) ∧ (k = j - 1 ∨ k = j + 1) := by decide

private lemma fin5_adj_pair_disj :
    ∀ i k : Fin 5,
      ¬ ((k = i - 1 ∨ k = i + 1) ∧ (k = (i + 1) - 1 ∨ k = (i + 1) + 1)) := by decide

private lemma fin5_not_in_triple_of_ne :
    ∀ i j : Fin 5, j ≠ i →
      ¬ ((j - 1 = i - 1 ∨ j - 1 = i ∨ j - 1 = i + 1) ∧
         (j + 1 = i - 1 ∨ j + 1 = i ∨ j + 1 = i + 1)) := by decide

private lemma fin5_indep_subset :
    ∀ P : Fin 5 → Bool, (∀ i : Fin 5, ¬ (P i = true ∧ P (i + 1) = true)) →
      ∃ i : Fin 5, ∀ j : Fin 5, P j = true → j = i - 1 ∨ j = i + 1 := by decide

private lemma fin5_nonadj_two_missed :
    ∀ i j : Fin 5, i + 1 ≠ j → j + 1 ≠ i →
      ∃ k1 k2 : Fin 5, k1 ≠ k2 ∧
        k1 ≠ i - 1 ∧ k1 ≠ i + 1 ∧ k1 ≠ j - 1 ∧ k1 ≠ j + 1 ∧
        k2 ≠ i - 1 ∧ k2 ≠ i + 1 ∧ k2 ≠ j - 1 ∧ k2 ≠ j + 1 := by decide

private theorem jin_min_deg_le_three_eighths {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcf : G.CliqueFree 3)
    (hC5 : ¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) :
    ∃ v : V, 8 * (G.neighborSet v).ncard ≤ 3 * Fintype.card V := by
  classical
  by_contra hdeg
  push Not at hdeg
  have hnc : ¬ G.Colorable 2 := by
    rintro ⟨col⟩
    apply hC5
    refine ⟨fun v => if col v = 0 then 0 else 1, ?_⟩
    intro u v hadj
    have hne : col u ≠ col v := col.valid hadj
    match hcu : col u, hcv : col v with
    | 0, 0 => exact absurd (hcu.trans hcv.symm) hne
    | 0, 1 => simp [hcu, hcv]
    | 1, 0 => simp [hcu, hcv]
    | 1, 1 => exact absurd (hcu.trans hcv.symm) hne
  have hex : ∃ L, HasOddWalk G L := exists_odd_walk_of_not_colorable_two G hnc
  let L := Nat.find hex
  obtain ⟨hLodd, f, hf, hfL⟩ := Nat.find_spec hex
  have hLmin : ∀ L' < L, ¬ HasOddWalk G L' := fun L' hlt => Nat.find_min hex hlt
  have hLge5 : 5 ≤ L := by
    obtain ⟨k, hk⟩ := hLodd
    by_contra hlt
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · have hadj : G.Adj (f 0) (f 1) := hf 0 (by omega)
      have heq : f 1 = f 0 := by simpa [hk] using hfL
      rw [heq] at hadj
      exact G.loopless.irrefl (f 0) hadj
    · have h01 : G.Adj (f 0) (f 1) := hf 0 (by omega)
      have h12 : G.Adj (f 1) (f 2) := hf 1 (by omega)
      have h20 : G.Adj (f 2) (f 0) := by
        have := hf 2 (by omega)
        rwa [show (2 + 1 : ℕ) = L by omega, hfL] at this
      exact not_triangle hcf h01 h12 h20
  have hinj_lt : ∀ i j : ℕ, i < j → j < L → f i = f j → False := by
    intro i j hlt hj hij
    by_cases hodd : Odd (j - i)
    · apply hLmin (j - i) (by omega)
      refine ⟨hodd, fun t => f (i + t), ?_, ?_⟩
      · intro t ht
        dsimp only
        rw [show i + (t + 1) = i + t + 1 by omega]
        exact hf (i + t) (by omega)
      · dsimp only
        rw [show i + (j - i) = j by omega, Nat.add_zero, hij]
    · have hodd2 : Odd (L - (j - i)) := by
        rw [Nat.odd_iff] at hLodd hodd ⊢; omega
      apply hLmin (L - (j - i)) (by omega)
      let d := L - (j - i)
      refine ⟨hodd2, fun t => if t < L - j then f (j + t) else f (t - (L - j)), ?_, ?_⟩
      · intro t ht
        dsimp only
        by_cases h1 : t + 1 < L - j
        · have h2 : t < L - j := by omega
          have h3 : j + (t + 1) = j + t + 1 := by omega
          simp only [h2, ↓reduceIte, h1, h3]
          exact hf (j + t) (by omega)
        · by_cases h2 : t < L - j
          · have h3 : j + t + 1 = L := by omega
            have h4 : t + 1 - (L - j) = 0 := by omega
            simp only [h2, ↓reduceIte, h1, h4]
            have hstep := hf (j + t) (by omega)
            rwa [h3, hfL] at hstep
          · have h3 : t + 1 - (L - j) = t - (L - j) + 1 := by omega
            simp only [h2, ↓reduceIte, h1, h3]
            exact hf (t - (L - j)) (by omega)
      · dsimp only
        have h1 : ¬ (d < L - j) := by omega
        have h2 : 0 < L - j := by omega
        have h3 : d - (L - j) = i := by omega
        simp [d, h1, h2, h3, hij]
  have hinj : Set.InjOn f (Finset.range L : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hinj_lt i j hlt hj hij
    · exact hinj_lt j i hlt hi hij.symm
  let S : Finset V := (Finset.range L).image f
  have hScard : S.card = L := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hdeg_le2 : ∀ x : V, (S.filter (G.Adj x)).card ≤ 2 := by
    intro x
    by_contra hgt
    have hge3 : 3 ≤ ((Finset.range L).filter (fun i => G.Adj x (f i))).card := by
      have hsub : S.filter (G.Adj x) ⊆ ((Finset.range L).filter (fun i => G.Adj x (f i))).image f := by
        intro v hv
        simp only [Finset.mem_filter, S, Finset.mem_image, Finset.mem_range] at hv ⊢
        obtain ⟨⟨i, hi, rfl⟩, hadj⟩ := hv
        exact ⟨i, ⟨hi, hadj⟩, rfl⟩
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge3
    obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.mp hTcard
    have ha : a < L ∧ G.Adj x (f a) := by
      have := hTsub (hTeq.symm ▸ (by simp : a ∈ ({a, b, c} : Finset ℕ)))
      simpa [Finset.mem_filter, Finset.mem_range] using this
    have hb : b < L ∧ G.Adj x (f b) := by
      have := hTsub (hTeq.symm ▸ (by simp : b ∈ ({a, b, c} : Finset ℕ)))
      simpa [Finset.mem_filter, Finset.mem_range] using this
    have hc : c < L ∧ G.Adj x (f c) := by
      have := hTsub (hTeq.symm ▸ (by simp : c ∈ ({a, b, c} : Finset ℕ)))
      simpa [Finset.mem_filter, Finset.mem_range] using this
    have h3 : ∀ i j k : ℕ, i < j → j < k → k < L →
        G.Adj x (f i) → G.Adj x (f j) → G.Adj x (f k) → False := by
      intro i j k hij hjk hkL hi hj hk
      have hsum : (j - i) + (k - j) + (L - (k - i)) = L := by omega
      by_cases o1 : Odd (j - i)
      · by_cases s1 : j - i + 2 < L
        · exact hLmin _ s1 (odd_walk_arc hf hij (by omega) hi hj o1)
        · by_cases o2 : Odd (k - j)
          · exact hLmin _ (by omega) (odd_walk_arc hf hjk hkL hj hk o2)
          · have o3 : Odd (L - (k - i)) := by rw [Nat.odd_iff] at hLodd o1 o2 ⊢; omega
            have s3 : L - (k - i) + 2 < L := by
              have : k - j ≥ 2 := by rw [Nat.odd_iff] at o2; omega
              omega
            exact hLmin _ s3 (odd_walk_wrap hf hfL (by omega) hkL hi hk o3)
      · by_cases o2 : Odd (k - j)
        · have s2 : k - j + 2 < L := by
            by_cases o3 : Odd (L - (k - i))
            · have : j - i ≥ 2 := by rw [Nat.odd_iff] at o1; omega
              by_cases s3 : L - (k - i) + 2 < L
              · exact absurd (odd_walk_wrap hf hfL (by omega) hkL hi hk o3) (hLmin _ s3)
              · omega
            · have : j - i ≥ 2 := by rw [Nat.odd_iff] at o1; omega
              have : L - (k - i) ≥ 2 := by rw [Nat.odd_iff] at o3; omega
              omega
          exact hLmin _ s2 (odd_walk_arc hf hjk hkL hj hk o2)
        · have o3 : Odd (L - (k - i)) := by rw [Nat.odd_iff] at hLodd o1 o2 ⊢; omega
          have : j - i ≥ 2 := by rw [Nat.odd_iff] at o1; omega
          have : k - j ≥ 2 := by rw [Nat.odd_iff] at o2; omega
          exact hLmin _ (by omega) (odd_walk_wrap hf hfL (by omega) hkL hi hk o3)
    rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3' | h3'
    · exact h3 a b c h1 h3' hc.1 ha.2 hb.2 hc.2
    · exact h3 a c b h2 h3' hb.1 ha.2 hc.2 hb.2
    · omega
    · exact h3 c a b h2 h1 hb.1 hc.2 ha.2 hb.2
    · exact h3 b a c h1 h2 hc.1 hb.2 ha.2 hc.2
    · omega
    · exact h3 b c a h3' h2 ha.1 hb.2 hc.2 ha.2
    · exact h3 c b a h3' h1 ha.1 hc.2 hb.2 ha.2
  have hdeg_finset : ∀ v : V, 3 * Fintype.card V < 8 * (G.neighborFinset v).card := by
    intro v
    have hv := hdeg v
    have hncard : (G.neighborSet v).ncard = (G.neighborFinset v).card := by
      rw [← Set.ncard_coe_finset (G.neighborFinset v), SimpleGraph.coe_neighborFinset]
    omega
  have hsum_eq : ∑ v ∈ S, (G.neighborFinset v).card =
      ∑ x ∈ (Finset.univ : Finset V), (S.filter (G.Adj x)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    trans ∑ v ∈ S, ∑ x ∈ (Finset.univ : Finset V), if G.Adj v x then 1 else 0
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_filter]
      congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => ?_
      simp [G.adj_comm]
  have hL5 : L = 5 := by
    have hupper : ∑ v ∈ S, (G.neighborFinset v).card ≤ 2 * Fintype.card V := by
      rw [hsum_eq]
      calc ∑ x ∈ (Finset.univ : Finset V), (S.filter (G.Adj x)).card
          ≤ ∑ _x ∈ (Finset.univ : Finset V), 2 := Finset.sum_le_sum fun x _ => hdeg_le2 x
        _ = 2 * Fintype.card V := by simp [mul_comm]
    have hlower : L * (3 * Fintype.card V + 1) ≤ 8 * ∑ v ∈ S, (G.neighborFinset v).card := by
      rw [Finset.mul_sum, ← hScard]
      calc S.card * (3 * Fintype.card V + 1)
          = ∑ _v ∈ S, (3 * Fintype.card V + 1) := by simp
        _ ≤ ∑ v ∈ S, 8 * (G.neighborFinset v).card :=
            Finset.sum_le_sum fun v _ => hdeg_finset v
    have hn_pos : 0 < Fintype.card V := by
      have : 0 < S.card := by omega
      exact Fintype.card_pos_iff.mpr (let ⟨v, _⟩ := Finset.card_pos.mp this; ⟨v⟩)
    nlinarith
  -- Now L = 5: work with the 5-cycle v : Fin 5 → V
  let v : Fin 5 → V := fun i => f i.val
  have hv_inj : Function.Injective v := by
    intro i j hij
    have hi : i.val ∈ (Finset.range L : Set ℕ) := by simp [hL5]
    have hj : j.val ∈ (Finset.range L : Set ℕ) := by simp [hL5]
    exact Fin.ext (hinj hi hj hij)
  have hv_adj : ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) := by
    intro i
    fin_cases i
    · exact hf 0 (by omega)
    · exact hf 1 (by omega)
    · exact hf 2 (by omega)
    · exact hf 3 (by omega)
    · have := hf 4 (by omega)
      rwa [show (4 + 1 : ℕ) = L by omega, hfL] at this
  have hv_adj_symm : ∀ a b : Fin 5, a + 1 = b ∨ b + 1 = a → G.Adj (v a) (v b) := by
    rintro a b (rfl | rfl)
    · exact hv_adj a
    · exact (hv_adj b).symm
  have hS_eq : S = (Finset.univ : Finset (Fin 5)).image v := by
    ext x
    simp only [S, Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and, hL5]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i.val, i.isLt, rfl⟩
  let A : Fin 5 → Finset V := fun i =>
    Finset.univ.filter (fun x => G.Adj x (v (i - 1)) ∧ G.Adj x (v (i + 1)))
  let R : Finset V :=
    Finset.univ.filter (fun x => ∀ i : Fin 5, ¬ (G.Adj x (v (i - 1)) ∧ G.Adj x (v (i + 1))))
  have hA_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    obtain ⟨a, b, ha, hb, hab⟩ := fin5_two_pairs_adj i j hij
    have hxa : G.Adj x (v a) := by rcases ha with rfl | rfl <;> [exact hxi.1; exact hxi.2]
    have hxb : G.Adj x (v b) := by rcases hb with rfl | rfl <;> [exact hxj.1; exact hxj.2]
    exact not_triangle hcf hxa (hv_adj_symm a b hab) hxb.symm
  have hR_le1 : ∀ x ∈ R, (S.filter (G.Adj x)).card ≤ 1 := by
    intro x hx
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_contra hgt
    have hge2 : 2 ≤ (S.filter (G.Adj x)).card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge2
    obtain ⟨u1, u2, hu12, hTeq⟩ := Finset.card_eq_two.mp hTcard
    have hu1 : u1 ∈ S ∧ G.Adj x u1 := by
      have := hTsub (hTeq.symm ▸ (by simp : u1 ∈ ({u1, u2} : Finset V)))
      simpa [Finset.mem_filter] using this
    have hu2 : u2 ∈ S ∧ G.Adj x u2 := by
      have := hTsub (hTeq.symm ▸ (by simp : u2 ∈ ({u1, u2} : Finset V)))
      simpa [Finset.mem_filter] using this
    rw [hS_eq] at hu1 hu2
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hu1.1
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hu2.1
    have hab : a ≠ b := fun h => hu12 (congrArg v h)
    have hna1 : a + 1 ≠ b := fun h => not_triangle hcf hu1.2 (hv_adj_symm a b (Or.inl h)) hu2.2.symm
    have hna2 : b + 1 ≠ a := fun h => not_triangle hcf hu1.2 (hv_adj_symm a b (Or.inr h)) hu2.2.symm
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := fin5_nonadj_pair a b hab hna1 hna2
    · exact hx i ⟨hu1.2, hu2.2⟩
    · exact hx i ⟨hu2.2, hu1.2⟩
  -- Step 1: 8 * R.card < Fintype.card V
  have hR_lt : 8 * R.card < Fintype.card V := by
    have hupper : ∑ w ∈ S, (G.neighborFinset w).card ≤ 2 * Fintype.card V - R.card := by
      rw [hsum_eq]
      have hsplit : ∑ x ∈ (Finset.univ : Finset V), (S.filter (G.Adj x)).card =
          ∑ x ∈ R, (S.filter (G.Adj x)).card + ∑ x ∈ Finset.univ \ R, (S.filter (G.Adj x)).card := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff)]
        congr 1; ext x; simp
      rw [hsplit]
      have h1 : ∑ x ∈ R, (S.filter (G.Adj x)).card ≤ R.card := by
        calc ∑ x ∈ R, (S.filter (G.Adj x)).card
            ≤ ∑ _x ∈ R, 1 := Finset.sum_le_sum fun x hx => hR_le1 x hx
          _ = R.card := by simp
      have h2 : ∑ x ∈ Finset.univ \ R, (S.filter (G.Adj x)).card ≤ 2 * (Fintype.card V - R.card) := by
        calc ∑ x ∈ Finset.univ \ R, (S.filter (G.Adj x)).card
            ≤ ∑ _x ∈ Finset.univ \ R, 2 := Finset.sum_le_sum fun x _ => hdeg_le2 x
          _ = 2 * (Finset.univ \ R).card := by simp [mul_comm]
          _ = 2 * (Fintype.card V - R.card) := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      have hRle : R.card ≤ Fintype.card V := Finset.card_le_univ R
      omega
    have hlower : 5 * (3 * Fintype.card V + 1) ≤ 8 * ∑ w ∈ S, (G.neighborFinset w).card := by
      rw [Finset.mul_sum, ← hL5, ← hScard]
      calc S.card * (3 * Fintype.card V + 1)
          = ∑ _w ∈ S, (3 * Fintype.card V + 1) := by simp
        _ ≤ ∑ w ∈ S, 8 * (G.neighborFinset w).card :=
            Finset.sum_le_sum fun w _ => hdeg_finset w
    have hRle : R.card ≤ Fintype.card V := Finset.card_le_univ R
    omega
  -- Step 2: Fintype.card V < 8 * (A i).card for all i : Fin 5
  have hA_gt : ∀ i : Fin 5, Fintype.card V < 8 * (A i).card := by
    intro i
    let T : Finset V := {v (i - 1), v i, v (i + 1)}
    have hTcard : T.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hv_inj.ne (by fin_cases i <;> decide : i ≠ i + 1)]
      · simp [hv_inj.ne (by fin_cases i <;> decide : i - 1 ≠ i),
              hv_inj.ne (by fin_cases i <;> decide : i - 1 ≠ i + 1)]
    have hTsub : T ⊆ S := by
      intro x hx
      rw [hS_eq]
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem v (Finset.mem_univ _)
    have hT_deg : ∀ x : V, (T.filter (G.Adj x)).card ≤ if x ∈ A i then 2 else 1 := by
      intro x
      split_ifs with hxA
      · exact (Finset.card_le_card (Finset.filter_subset_filter _ hTsub)).trans (hdeg_le2 x)
      · by_cases hxR : x ∈ R
        · exact (Finset.card_le_card (Finset.filter_subset_filter _ hTsub)).trans (hR_le1 x hxR)
        · -- x is in some A j with j ≠ i
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hxR
          obtain ⟨j, hj1, hj2⟩ := hxR
          have hji : j ≠ i := fun h => hxA (by simp [A, h ▸ hj1, h ▸ hj2])
          by_contra hgt
          have hge2 : 2 ≤ (T.filter (G.Adj x)).card := by omega
          obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hge2
          obtain ⟨u1, u2, hu12, hUeq⟩ := Finset.card_eq_two.mp hUcard
          have hu1 : u1 ∈ T ∧ G.Adj x u1 := by
            have := hUsub (hUeq.symm ▸ (by simp : u1 ∈ ({u1, u2} : Finset V)))
            simpa [Finset.mem_filter] using this
          have hu2 : u2 ∈ T ∧ G.Adj x u2 := by
            have := hUsub (hUeq.symm ▸ (by simp : u2 ∈ ({u1, u2} : Finset V)))
            simpa [Finset.mem_filter] using this
          -- Both u1, u2 must be in {v (j - 1), v (j + 1)} since x has ≤ 2 neighbors in S
          have hmem_j : ∀ w ∈ T, G.Adj x w → w = v (j - 1) ∨ w = v (j + 1) := by
            intro w hwT hxw
            by_contra hne
            push Not at hne
            have h3sub : ({v (j - 1), v (j + 1), w} : Finset V) ⊆ S.filter (G.Adj x) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hS_eq ▸ Finset.mem_image_of_mem v (Finset.mem_univ _), hj1⟩
              · exact Finset.mem_filter.mpr ⟨hS_eq ▸ Finset.mem_image_of_mem v (Finset.mem_univ _), hj2⟩
              · exact Finset.mem_filter.mpr ⟨hTsub hwT, hxw⟩
            have h3card : ({v (j - 1), v (j + 1), w} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [Ne.symm hne.2]
              · simp [hv_inj.ne (by fin_cases j <;> decide : j - 1 ≠ j + 1), Ne.symm hne.1]
            have := hdeg_le2 x
            have := Finset.card_le_card h3sub
            omega
          have h1 := hmem_j u1 hu1.1 hu1.2
          have h2 := hmem_j u2 hu2.1 hu2.2
          have hboth : v (j - 1) ∈ T ∧ v (j + 1) ∈ T := by
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact absurd rfl hu12
            · exact ⟨hu1.1, hu2.1⟩
            · exact ⟨hu2.1, hu1.1⟩
            · exact absurd rfl hu12
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hboth
          have hboth' : (j - 1 = i - 1 ∨ j - 1 = i ∨ j - 1 = i + 1) ∧
              (j + 1 = i - 1 ∨ j + 1 = i ∨ j + 1 = i + 1) :=
            ⟨by rcases hboth.1 with h | h | h <;> [exact Or.inl (hv_inj h); exact Or.inr (Or.inl (hv_inj h)); exact Or.inr (Or.inr (hv_inj h))],
             by rcases hboth.2 with h | h | h <;> [exact Or.inl (hv_inj h); exact Or.inr (Or.inl (hv_inj h)); exact Or.inr (Or.inr (hv_inj h))]⟩
          exact fin5_not_in_triple_of_ne i j hji hboth'
    have hsumT : ∑ w ∈ T, (G.neighborFinset w).card =
        ∑ x ∈ (Finset.univ : Finset V), (T.filter (G.Adj x)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      trans ∑ w ∈ T, ∑ x ∈ (Finset.univ : Finset V), if G.Adj w x then 1 else 0
      · refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Finset.sum_filter]; congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
        simp [G.adj_comm]
    have hupperT : ∑ w ∈ T, (G.neighborFinset w).card ≤ (A i).card + Fintype.card V := by
      rw [hsumT]
      calc ∑ x ∈ (Finset.univ : Finset V), (T.filter (G.Adj x)).card
          ≤ ∑ x ∈ (Finset.univ : Finset V), (if x ∈ A i then 2 else 1) :=
            Finset.sum_le_sum fun x _ => hT_deg x
        _ = (A i).card + Fintype.card V := by
            have hrewrite : ∀ x : V, (if x ∈ A i then (2 : ℕ) else 1) = (if x ∈ A i then 1 else 0) + 1 := by
              intro x; split_ifs <;> rfl
            simp_rw [hrewrite, Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
              Finset.univ_inter, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Nat.cast_id]
    have hlowerT : 3 * (3 * Fintype.card V + 1) ≤ 8 * ∑ w ∈ T, (G.neighborFinset w).card := by
      rw [Finset.mul_sum]
      calc 3 * (3 * Fintype.card V + 1)
          = T.card * (3 * Fintype.card V + 1) := by rw [hTcard]
        _ = ∑ _w ∈ T, (3 * Fintype.card V + 1) := by simp
        _ ≤ ∑ w ∈ T, 8 * (G.neighborFinset w).card :=
            Finset.sum_le_sum fun w _ => hdeg_finset w
    omega
  -- Step 3: Edges inside A only go between A i and A (i ± 1)
  have hA_adj_only : ∀ i j : Fin 5, ∀ a ∈ A i, ∀ b ∈ A j, G.Adj a b → i + 1 = j ∨ j + 1 = i := by
    intro i j a ha b hb hab
    by_contra hna
    push Not at hna
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    obtain ⟨k, hki, hkj⟩ := fin5_common_neighbor_nonadj i j hna.1 hna.2
    have hka : G.Adj a (v k) := by rcases hki with rfl | rfl <;> [exact ha.1; exact ha.2]
    have hkb : G.Adj b (v k) := by rcases hkj with rfl | rfl <;> [exact hb.1; exact hb.2]
    exact not_triangle hcf hab hkb hka.symm
  -- Step 4: No vertex x is adjacent to both a ∈ A i and b ∈ A (i + 1)
  have hno_adj_pair : ∀ (x : V) (i : Fin 5) (a : V) (b : V),
      a ∈ A i → b ∈ A (i + 1) → G.Adj x a → G.Adj x b → False := by
    intro x i a b ha hb hxa hxb
    have hpt : ∀ y : V,
        (if G.Adj x y then (1 : ℕ) else 0) + (if G.Adj a y then 1 else 0) + (if G.Adj b y then 1 else 0) ≤
          if y ∈ R then 2 else 1 := by
      intro y
      by_cases hxy : G.Adj x y
      · have hnay : ¬ G.Adj a y := fun h => not_triangle hcf hxa h hxy.symm
        have hnby : ¬ G.Adj b y := fun h => not_triangle hcf hxb h hxy.symm
        simp only [hxy, hnay, hnby, ↓reduceIte]; split_ifs <;> omega
      · by_cases hyR : y ∈ R
        · simp only [hxy, hyR, ↓reduceIte]; split_ifs <;> omega
        · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hyR
          obtain ⟨k, hk1, hk2⟩ := hyR
          have hyAk : y ∈ A k := by simp [A, hk1, hk2]
          by_cases hay : G.Adj a y
          · have hnby : ¬ G.Adj b y := by
              intro hby
              have h1 := hA_adj_only i k a ha y hyAk hay
              have h2 := hA_adj_only (i + 1) k b hb y hyAk hby
              have h1' : k = i - 1 ∨ k = i + 1 := by
                rcases h1 with rfl | h
                · exact Or.inr rfl
                · exact Or.inl (fin5_sub_one_of_add_one _ _ h)
              have h2' : k = (i + 1) - 1 ∨ k = (i + 1) + 1 := by
                rcases h2 with rfl | h
                · exact Or.inr rfl
                · exact Or.inl (fin5_sub_one_of_add_one _ _ h)
              exact fin5_adj_pair_disj i k ⟨h1', h2'⟩
            simp only [hxy, hay, hnby, ↓reduceIte]
            split_ifs <;> omega
          · simp only [hxy, hay, ↓reduceIte]; split_ifs <;> omega
    have hsum3 : (G.neighborFinset x).card + (G.neighborFinset a).card + (G.neighborFinset b).card ≤
        Fintype.card V + R.card := by
      have hcard_eq : ∀ w : V, (G.neighborFinset w).card =
          ∑ y ∈ (Finset.univ : Finset V), if G.Adj w y then 1 else 0 := by
        intro w
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
      rw [hcard_eq x, hcard_eq a, hcard_eq b, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      calc ∑ y ∈ (Finset.univ : Finset V),
              ((if G.Adj x y then 1 else 0) + (if G.Adj a y then 1 else 0) + (if G.Adj b y then 1 else 0))
          ≤ ∑ y ∈ (Finset.univ : Finset V), (if y ∈ R then 2 else 1) :=
            Finset.sum_le_sum fun y _ => hpt y
        _ = Fintype.card V + R.card := by
            have hrewrite : ∀ y : V, (if y ∈ R then (2 : ℕ) else 1) = 1 + (if y ∈ R then 1 else 0) := by
              intro y; split_ifs <;> rfl
            simp_rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
              mul_one, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
    have hx := hdeg_finset x
    have ha' := hdeg_finset a
    have hb' := hdeg_finset b
    omega
  -- Step 5: Every vertex x ∈ R has a valid C5 color whose neighbors cover N(x) ∩ A
  have hR_color : ∀ x : V, ∃ i : Fin 5, ∀ y : V, G.Adj x y → ∀ j : Fin 5, y ∈ A j → j = i - 1 ∨ j = i + 1 := by
    intro x
    let P : Fin 5 → Bool := fun j => decide (∃ y ∈ A j, G.Adj x y)
    have hP : ∀ i : Fin 5, ¬ (P i = true ∧ P (i + 1) = true) := by
      intro i ⟨h1, h2⟩
      simp only [P, decide_eq_true_eq] at h1 h2
      obtain ⟨a, ha, hxa⟩ := h1
      obtain ⟨b, hb, hxb⟩ := h2
      exact hno_adj_pair x i a b ha hb hxa hxb
    obtain ⟨i, hi⟩ := fin5_indep_subset P hP
    refine ⟨i, fun y hxy j hyj => hi j ?_⟩
    simp only [P, decide_eq_true_eq]
    exact ⟨y, hyj, hxy⟩
  -- Step 6: Construct the C5 homomorphism φ : V → Fin 5
  let φ : V → Fin 5 := fun x =>
    if h : ∃ i : Fin 5, x ∈ A i then h.choose else (hR_color x).choose
  have hφ_A : ∀ x : V, ∀ i : Fin 5, x ∈ A i → φ x = i := by
    intro x i hxi
    have hexA : ∃ j : Fin 5, x ∈ A j := ⟨i, hxi⟩
    dsimp only [φ]
    rw [dif_pos hexA]
    by_contra hne
    exact Finset.disjoint_left.mp (hA_disj hexA.choose i hne) hexA.choose_spec hxi
  have hφ_R : ∀ x : V, x ∈ R → ∀ y : V, G.Adj x y → ∀ j : Fin 5, y ∈ A j →
      j = φ x - 1 ∨ j = φ x + 1 := by
    intro x hxR y hxy j hyj
    have hnotA : ¬ ∃ i : Fin 5, x ∈ A i := by
      rintro ⟨i, hxi⟩
      simp only [A, R, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxR
      exact hxR i hxi
    dsimp only [φ]
    rw [dif_neg hnotA]
    exact (hR_color x).choose_spec y hxy j hyj
  apply hC5
  refine ⟨φ, fun x y hxy => ?_⟩
  by_cases hxA : ∃ i : Fin 5, x ∈ A i
  · obtain ⟨i, hxi⟩ := hxA
    by_cases hyA : ∃ j : Fin 5, y ∈ A j
    · obtain ⟨j, hyj⟩ := hyA
      rw [hφ_A x i hxi, hφ_A y j hyj]
      exact hA_adj_only i j x hxi y hyj hxy
    · have hyR : y ∈ R := by
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j hj; exact hyA ⟨j, by simp [A, hj]⟩
      have hji := hφ_R y hyR x hxy.symm i hxi
      rw [hφ_A x i hxi]
      rcases hji with h | h
      · exact Or.inl (fin5_add_one_of_sub_one _ _ h)
      · exact Or.inr (by rw [h])
  · have hxR : x ∈ R := by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi; exact hxA ⟨i, by simp [A, hi]⟩
    by_cases hyA : ∃ j : Fin 5, y ∈ A j
    · obtain ⟨j, hyj⟩ := hyA
      have hij := hφ_R x hxR y hxy j hyj
      rw [hφ_A y j hyj]
      rcases hij with h | h
      · exact Or.inr (fin5_add_one_of_sub_one _ _ h)
      · exact Or.inl (by rw [h])
    · have hyR : y ∈ R := by
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j hj; exact hyA ⟨j, by simp [A, hj]⟩
      -- Both x, y ∈ R: disjoint neighborhoods in V, and missing two parts A k1, A k2
      by_contra hna
      push Not at hna
      obtain ⟨k1, k2, hk12, hk1x1, hk1x2, hk1y1, hk1y2, hk2x1, hk2x2, hk2y1, hk2y2⟩ :=
        fin5_nonadj_two_missed (φ x) (φ y) hna.1 hna.2
      have hdisj_xy : Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
        rw [Finset.disjoint_left]
        intro w hwx hwy
        simp only [SimpleGraph.mem_neighborFinset] at hwx hwy
        exact not_triangle hcf hxy hwy hwx.symm
      have hdisj_k : Disjoint (A k1) (A k2) := hA_disj k1 k2 hk12
      have hdisj_uk : Disjoint (G.neighborFinset x ∪ G.neighborFinset y) (A k1 ∪ A k2) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset] at hw1 hw2
        rcases hw1 with hwx | hwy <;> rcases hw2 with hwk1 | hwk2
        · rcases hφ_R x hxR w hwx k1 hwk1 with h | h <;> contradiction
        · rcases hφ_R x hxR w hwx k2 hwk2 with h | h <;> contradiction
        · rcases hφ_R y hyR w hwy k1 hwk1 with h | h <;> contradiction
        · rcases hφ_R y hyR w hwy k2 hwk2 with h | h <;> contradiction
      have htot : (G.neighborFinset x).card + (G.neighborFinset y).card + (A k1).card + (A k2).card ≤
          Fintype.card V := by
        have h1 : ((G.neighborFinset x ∪ G.neighborFinset y) ∪ (A k1 ∪ A k2)).card ≤ Fintype.card V :=
          Finset.card_le_univ _
        rw [Finset.card_union_of_disjoint hdisj_uk,
            Finset.card_union_of_disjoint hdisj_xy,
            Finset.card_union_of_disjoint hdisj_k] at h1
        omega
      have hx := hdeg_finset x
      have hy := hdeg_finset y
      have hk1 := hA_gt k1
      have hk2 := hA_gt k2
      omega

/-- Any 3-colorable graph on even `n` with an independent set `I` satisfying
    `n ≤ 4 * |I|` and `25 * |I| * (n - 2 * |I|) ≤ n ^ 2` (e.g. `11 * n ≤ 24 * |I|`)
    has a half-sized induced subgraph with at most `n ^ 2 / 50` edges. -/
private theorem indep_large_sparse_half {V : Type} [Fintype V] (G : SimpleGraph V)
    (h2div : 2 ∣ Fintype.card V) (hcol : G.Colorable 3)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hge : Fintype.card V ≤ 4 * I.card)
    (hquad : 25 * I.card * (Fintype.card V - 2 * I.card) ≤ Fintype.card V ^ 2) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  obtain ⟨m, hm⟩ := h2div
  by_cases hIm : m ≤ I.card
  · obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq hIm
    have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤ 0 := by
      have hle := induce_edge_card_le_prod G S ∅ ∅ (fun u hu v hv hadj =>
        False.elim (hI (hSI hu) (hSI hv) (G.ne_of_adj hadj) hadj))
      simpa using hle
    refine ⟨(S : Set V), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, hScard, hm]; omega
    · omega
  · obtain ⟨col⟩ := hcol
    let Y : Fin 3 → Finset V := fun c => (Finset.univ \ I).filter (fun v => col v = c)
    have hdisj : ∀ a b : Fin 3, a ≠ b → Disjoint (Y a) (Y b) := by
      intro a b hab
      rw [Finset.disjoint_left]
      intro v hva hvb
      simp only [Y, Finset.mem_filter] at hva hvb
      exact hab (hva.2.symm.trans hvb.2)
    have hsum : (Y 0).card + (Y 1).card + (Y 2).card = Fintype.card V - I.card := by
      have huniv : Finset.univ.biUnion Y = Finset.univ \ I := by
        ext v; simp [Y]
      have hcard := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 3))) (t := Y)
        (fun a _ b _ hab => hdisj a b hab)
      rw [huniv, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at hcard
      rw [hcard]
      simp [Fin.sum_univ_three]
    have hex_c : ∃ c : Fin 3, m - I.card ≤ (Y c).card := by
      by_contra h
      push Not at h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      omega
    obtain ⟨c, hc⟩ := hex_c
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hc
    have hdisjIT : Disjoint I T := by
      rw [Finset.disjoint_left]
      intro v hvI hvT
      have := hTsub hvT
      simp only [Y, Finset.mem_filter, Finset.mem_sdiff] at this
      exact this.1.2 hvI
    let S : Finset V := I ∪ T
    have hScard : S.card = m := by
      dsimp only [S]
      rw [Finset.card_union_of_disjoint hdisjIT, hTcard]
      omega
    have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤ I.card * (m - I.card) := by
      have hle := induce_edge_card_le_prod G S I T (by
        intro u hu v hv hadj
        dsimp only [S] at hu hv
        rcases Finset.mem_union.mp hu with huI | huT <;>
        rcases Finset.mem_union.mp hv with hvI | hvT
        · exact False.elim (hI huI hvI (G.ne_of_adj hadj) hadj)
        · exact Or.inl ⟨huI, hvT⟩
        · exact Or.inr ⟨huT, hvI⟩
        · have hcu := (Finset.mem_filter.mp (hTsub huT)).2
          have hcv := (Finset.mem_filter.mp (hTsub hvT)).2
          exact False.elim (col.valid hadj (hcu.trans hcv.symm)))
      simpa only [hTcard] using hle
    refine ⟨(S : Set V), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, hScard, hm]; omega
    · have hmul : 50 * (I.card * (m - I.card)) = 25 * I.card * (Fintype.card V - 2 * I.card) := by
        rw [hm]
        have : 2 * m - 2 * I.card = 2 * (m - I.card) := by omega
        rw [this]; ring
      calc 50 * (G.induce (S : Set V)).edgeSet.ncard
          ≤ 50 * (I.card * (m - I.card)) := Nat.mul_le_mul_left 50 hedg
        _ = 25 * I.card * (Fintype.card V - 2 * I.card) := hmul
        _ ≤ Fintype.card V ^ 2 := hquad

/-- Any graph on even `n` with `25 * e(G) ≤ 2 * n ^ 2` has a half-sized induced
    subgraph with at most `n ^ 2 / 50` edges (by averaging over all `n/2`-subsets). -/
private theorem sparse_edges_sparse_half {V : Type} [Fintype V] (G : SimpleGraph V)
    (h2div : 2 ∣ Fintype.card V)
    (he : 25 * G.edgeSet.ncard ≤ 2 * Fintype.card V ^ 2) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  obtain ⟨m, hm⟩ := h2div
  by_cases hm0 : m = 0
  · have hedg : (G.induce ((∅ : Finset V) : Set V)).edgeSet.ncard ≤ 0 := by
      have hle := induce_edge_card_le_prod G ∅ ∅ ∅ (fun u hu => False.elim (Finset.notMem_empty u hu))
      simpa using hle
    refine ⟨((∅ : Finset V) : Set V), ?_, ?_⟩
    · simp [hm, hm0]
    · omega
  by_cases hm1 : m = 1
  · have hcard2 : Fintype.card V = 2 := by omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    refine ⟨({v} : Finset V), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, Finset.card_singleton, hcard2]; omega
    · have hedg : (G.induce (({v} : Finset V) : Set V)).edgeSet.ncard ≤ 0 := by
        have hle := induce_edge_card_le_prod G {v} ∅ ∅ (fun u hu w hw hadj => by
          simp only [Finset.mem_singleton] at hu hw
          rw [hu, hw] at hadj; exact False.elim (G.loopless.irrefl v hadj))
        simpa using hle
      omega
  -- Now m ≥ 2, so n = 2*m ≥ 4.
  let F : Finset (Finset V) := Finset.powersetCard m (Finset.univ : Finset V)
  have hFcard : F.card = Nat.choose (2 * m) m := by
    simp [F, Finset.card_powersetCard, Finset.card_univ, hm]
  have hFpos : 0 < F.card := by
    rw [hFcard]; exact Nat.choose_pos (by omega)
  let E : Finset (Sym2 V) := G.edgeFinset
  have hEcard : E.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset E, SimpleGraph.coe_edgeFinset]
  -- Count pairs (S ∈ F, e ∈ E) with both endpoints of e in S
  have hmem_induce : ∀ S : Finset V,
      (G.induce (S : Set V)).edgeSet.ncard ≤ (E.filter (fun e => ∀ x ∈ e, x ∈ S)).card := by
    intro S
    let f : Sym2 {x // x ∈ (S : Set V)} → Sym2 V := Sym2.map Subtype.val
    have hinj : Function.Injective f := Sym2.map.injective Subtype.val_injective
    rw [← Set.ncard_image_of_injective _ hinj]
    have hsub : f '' (G.induce (S : Set V)).edgeSet ⊆
        ((E.filter (fun e => ∀ x ∈ e, x ∈ S) : Finset (Sym2 V)) : Set (Sym2 V)) := by
      rintro _ ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
        simp only [f, Sym2.map_mk, Finset.mem_coe, Finset.mem_filter, E,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        refine ⟨he, fun x hx => ?_⟩
        simp only [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> [exact u.2; exact v.2]
    calc (f '' (G.induce (S : Set V)).edgeSet).ncard
        ≤ ((E.filter (fun e => ∀ x ∈ e, x ∈ S) : Finset (Sym2 V)) : Set (Sym2 V)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = (E.filter (fun e => ∀ x ∈ e, x ∈ S)).card := Set.ncard_coe_finset _
  have hpair_count : ∀ e ∈ E,
      (F.filter (fun S => ∀ x ∈ e, x ∈ S)).card = Nat.choose (2 * m - 2) (m - 2) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have huv : u ≠ v := G.ne_of_adj hadj
      let uv : Finset V := {u, v}
      have huv_card : uv.card = 2 := Finset.card_pair huv
      let rest : Finset V := Finset.univ \ uv
      have hrest_card : rest.card = 2 * m - 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hm, huv_card]
      have hbij : (F.filter (fun S => ∀ x ∈ s(u, v), x ∈ S)).card =
          (rest.powersetCard (m - 2)).card := by
        refine Finset.card_bij (fun S _ => S \ uv) ?_ ?_ ?_
        · intro S hS
          simp only [Finset.mem_filter, F, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
          have huvS : uv ⊆ S := by
            intro x hx
            simp only [uv, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hxu | hxv
            · rw [hxu]; exact hS.2 u (Sym2.mem_mk_left u v)
            · rw [hxv]; exact hS.2 v (Sym2.mem_mk_right u v)
          rw [Finset.mem_powersetCard]
          refine ⟨fun x hx => ?_, ?_⟩
          · simp only [Finset.mem_sdiff] at hx
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx.2⟩
          · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr huvS, hS.1, huv_card]
        · intro S1 hS1 S2 hS2 heq
          simp only [Finset.mem_filter, F, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS1 hS2
          ext x
          by_cases hx : x ∈ uv
          · have h1 : x ∈ S1 := by
              simp only [uv, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hxu | hxv
              · rw [hxu]; exact hS1.2 u (Sym2.mem_mk_left u v)
              · rw [hxv]; exact hS1.2 v (Sym2.mem_mk_right u v)
            have h2 : x ∈ S2 := by
              simp only [uv, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hxu | hxv
              · rw [hxu]; exact hS2.2 u (Sym2.mem_mk_left u v)
              · rw [hxv]; exact hS2.2 v (Sym2.mem_mk_right u v)
            exact ⟨fun _ => h2, fun _ => h1⟩
          · have := Finset.ext_iff.mp heq x
            simp only [Finset.mem_sdiff, hx, not_false_eq_true, and_true] at this
            exact this
        · intro T hT
          rw [Finset.mem_powersetCard] at hT
          have hdisj : Disjoint T uv := by
            rw [Finset.disjoint_left]
            intro x hxT hxuv
            exact (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxuv
          refine ⟨T ∪ uv, ?_, ?_⟩
          · simp only [Finset.mem_filter, F, Finset.mem_powersetCard, Finset.subset_univ, true_and]
            refine ⟨by rw [Finset.card_union_of_disjoint hdisj, hT.2, huv_card]; omega, fun x hx => ?_⟩
            simp only [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_union_right T (by simp [uv])
            · exact Finset.mem_union_right T (by simp [uv])
          · ext x
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hxT | hxuv, hnot⟩
              · exact hxT
              · exact absurd hxuv hnot
            · intro hxT
              exact ⟨Or.inl hxT, Finset.disjoint_left.mp hdisj hxT⟩
      rw [hbij, Finset.card_powersetCard, hrest_card]
  have hsum_eq : ∑ S ∈ F, (E.filter (fun e => ∀ x ∈ e, x ∈ S)).card =
      E.card * Nat.choose (2 * m - 2) (m - 2) := by
    calc ∑ S ∈ F, (E.filter (fun e => ∀ x ∈ e, x ∈ S)).card
        = ∑ S ∈ F, ∑ e ∈ E, if (∀ x ∈ e, x ∈ S) then 1 else 0 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ e ∈ E, ∑ S ∈ F, if (∀ x ∈ e, x ∈ S) then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ E, (F.filter (fun S => ∀ x ∈ e, x ∈ S)).card := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ _e ∈ E, Nat.choose (2 * m - 2) (m - 2) :=
          Finset.sum_congr rfl fun e he => hpair_count e he
      _ = E.card * Nat.choose (2 * m - 2) (m - 2) := by simp
  -- Identity: 4 * choose (2*m - 2) (m - 2) ≤ choose (2*m) m
  have hchoose_le : 4 * Nat.choose (2 * m - 2) (m - 2) ≤ Nat.choose (2 * m) m := by
    have hf1 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    have hf2 := Nat.choose_mul_factorial_mul_factorial (by omega : m - 2 ≤ 2 * m - 2)
    rw [show 2 * m - m = m by omega] at hf1
    rw [show 2 * m - 2 - (m - 2) = m by omega] at hf2
    have hm_fac : m.factorial = m * (m - 1) * (m - 2).factorial := by
      have a := Nat.mul_factorial_pred (by omega : m ≠ 0)
      have b := Nat.mul_factorial_pred (by omega : m - 1 ≠ 0)
      rw [show m - 1 - 1 = m - 2 by omega] at b
      nlinarith
    have h2m_fac : (2 * m).factorial = (2 * m) * (2 * m - 1) * (2 * m - 2).factorial := by
      have a := Nat.mul_factorial_pred (by omega : 2 * m ≠ 0)
      have b := Nat.mul_factorial_pred (by omega : 2 * m - 1 ≠ 0)
      rw [show 2 * m - 1 - 1 = 2 * m - 2 by omega] at b
      nlinarith
    have hfac_pos : 0 < (m - 2).factorial * m.factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have hprod : Nat.choose (2 * m) m * m * (m - 1) =
        Nat.choose (2 * m - 2) (m - 2) * (2 * m) * (2 * m - 1) := by
      have hmul : (Nat.choose (2 * m) m * m * (m - 1)) * ((m - 2).factorial * m.factorial) =
          (Nat.choose (2 * m - 2) (m - 2) * (2 * m) * (2 * m - 1)) * ((m - 2).factorial * m.factorial) := by
        calc (Nat.choose (2 * m) m * m * (m - 1)) * ((m - 2).factorial * m.factorial)
            = Nat.choose (2 * m) m * (m * (m - 1) * (m - 2).factorial) * m.factorial := by ring
          _ = Nat.choose (2 * m) m * m.factorial * m.factorial := by rw [← hm_fac]
          _ = (2 * m).factorial := hf1
          _ = (2 * m) * (2 * m - 1) * (2 * m - 2).factorial := h2m_fac
          _ = (2 * m) * (2 * m - 1) * (Nat.choose (2 * m - 2) (m - 2) * (m - 2).factorial * m.factorial) := by rw [← hf2]
          _ = (Nat.choose (2 * m - 2) (m - 2) * (2 * m) * (2 * m - 1)) * ((m - 2).factorial * m.factorial) := by ring
      exact Nat.eq_of_mul_eq_mul_right hfac_pos hmul
    have h4 : 4 * (m - 1) ≤ 2 * (2 * m - 1) := by omega
    have hpos : 0 < m * (m - 1) := Nat.mul_pos (by omega) (by omega)
    have hc_pos : 0 ≤ Nat.choose (2 * m - 2) (m - 2) := Nat.zero_le _
    nlinarith [Nat.mul_le_mul_left (Nat.choose (2 * m - 2) (m - 2) * m) h4]
  -- By pigeonhole, some S ∈ F has 50 * edges(S) ≤ n^2
  by_contra hnone
  push Not at hnone
  have hgt_all : ∀ S ∈ F, Fintype.card V ^ 2 + 1 ≤
      50 * (E.filter (fun e => ∀ x ∈ e, x ∈ S)).card := by
    intro S hS
    have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
    have hSbad := hnone (S : Set V) (by rw [Set.ncard_coe_finset, hScard, hm]; omega)
    have hle := hmem_induce S
    omega
  have hsum_lb : F.card * (Fintype.card V ^ 2 + 1) ≤
      50 * ∑ S ∈ F, (E.filter (fun e => ∀ x ∈ e, x ∈ S)).card := by
    rw [Finset.mul_sum]
    calc F.card * (Fintype.card V ^ 2 + 1)
        = ∑ _S ∈ F, (Fintype.card V ^ 2 + 1) := by simp
      _ ≤ ∑ S ∈ F, 50 * (E.filter (fun e => ∀ x ∈ e, x ∈ S)).card :=
          Finset.sum_le_sum fun S hS => hgt_all S hS
  rw [hsum_eq, hFcard, hEcard] at hsum_lb
  -- 50 * G.edgeSet.ncard * choose(2m-2, m-2) ≤ 4 * n^2 * choose(2m-2, m-2) ≤ n^2 * choose(2m, m)
  have h50 : 50 * G.edgeSet.ncard ≤ 4 * Fintype.card V ^ 2 := by omega
  have hub : 50 * (G.edgeSet.ncard * Nat.choose (2 * m - 2) (m - 2)) ≤
      Fintype.card V ^ 2 * Nat.choose (2 * m) m := by
    calc 50 * (G.edgeSet.ncard * Nat.choose (2 * m - 2) (m - 2))
        = (50 * G.edgeSet.ncard) * Nat.choose (2 * m - 2) (m - 2) := by ring
      _ ≤ (4 * Fintype.card V ^ 2) * Nat.choose (2 * m - 2) (m - 2) :=
          Nat.mul_le_mul_right _ h50
      _ = Fintype.card V ^ 2 * (4 * Nat.choose (2 * m - 2) (m - 2)) := by ring
      _ ≤ Fintype.card V ^ 2 * Nat.choose (2 * m) m :=
          Nat.mul_le_mul_left _ hchoose_le
  have hch_pos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
  nlinarith


def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∀ v : V, Fintype.card V < 3 * (G.neighborSet v).ncard) →
    (∃ v : V, 8 * (G.neighborSet v).ncard ≤ 3 * Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3.H1 := by
  intro h1 h2 V _ G hcf h4 hcol hexp hmatch hdel
  have h2div : 2 ∣ Fintype.card V := dvd_trans (by norm_num) h4
  by_cases hC5 : ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u
  · exact c5_hom_sparse_half G h2div hC5
  · by_cases hAnd3 : ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
        φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5
    · exact and3_hom_sparse_half G h2div hAnd3
    · by_cases hedge : 25 * G.edgeSet.ncard ≤ 2 * Fintype.card V ^ 2
      · exact sparse_edges_sparse_half G h2div hedge
      · push Not at hedge
        by_cases hindep : ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ Fintype.card V ≤ 4 * I.card ∧
            25 * I.card * (Fintype.card V - 2 * I.card) ≤ Fintype.card V ^ 2
        · obtain ⟨I, hI, hge, hquad⟩ := hindep
          exact indep_large_sparse_half G h2div hcol I hI hge hquad
        · push Not at hindep
          by_cases hdeg : ∀ v : V, Fintype.card V < 3 * (G.neighborSet v).ncard
          · have hjin := jin_min_deg_le_three_eighths G hcf hC5
            exact h1 V G hcf h4 hcol hC5 hAnd3 hdeg hjin hedge hindep hexp hmatch hdel
          · push Not at hdeg
            exact h2 V G hcf h4 hcol hC5 hAnd3 hdeg hedge hindep hexp hmatch hdel

end OMA.R_Erdos128_erdos_128_R3_H1_R1
