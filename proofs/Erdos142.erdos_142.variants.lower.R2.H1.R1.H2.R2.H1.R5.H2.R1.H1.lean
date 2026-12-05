import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5_H2_R1

namespace OMA.S142ss

/-- An AP-free subset of `[1, N]` has at most `r k N` elements. -/
lemma card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)) : S.card ≤ Erdos142.r k N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

/-- The positive-step 3-term progressions of `X` with step in `[1, N]`, as pairs
(first term, step). -/
def aps (N : ℕ) (X : Finset ℕ) : Finset (ℕ × ℕ) :=
  (X ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X)

lemma mem_aps {N : ℕ} {X : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ aps N X ↔ (p.1 ∈ X ∧ 1 ≤ p.2 ∧ p.2 ≤ N) ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X := by
  unfold aps
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

/-- Deleting the first term of every positive-step 3-term progression leaves a 3-AP-free set. -/
lemma free_of_delete {N : ℕ} {X : Finset ℕ} (hX : X ⊆ Finset.Icc 1 N) :
    ((X \ (aps N X).image Prod.fst : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := by
  intro T hT hAP
  obtain ⟨a, d, hcard, hterms⟩ := hAP
  exfalso
  have m0 : a ∈ T := by
    rw [hterms]
    exact ⟨0, by norm_num, by simp⟩
  have m1 : a + d ∈ T := by
    rw [hterms]
    exact ⟨1, by norm_num, by simp⟩
  have m2 : a + 2 * d ∈ T := by
    rw [hterms]
    exact ⟨2, by norm_num, by simp⟩
  have hd : 0 < d := by
    by_contra! h
    have he : d = 0 := Nat.eq_zero_of_le_zero h
    have hs : T = {a} := by
      apply Set.Subset.antisymm
      · rw [hterms, he]
        rintro _ ⟨i, -, rfl⟩
        simp
      · exact Set.singleton_subset_iff.mpr m0
    rw [hs] at hcard
    simp at hcard
  have h0 := Finset.mem_sdiff.mp (Finset.mem_coe.mp (hT m0))
  have h1 := Finset.mem_sdiff.mp (Finset.mem_coe.mp (hT m1))
  have h2 := Finset.mem_sdiff.mp (Finset.mem_coe.mp (hT m2))
  have b0 := Finset.mem_Icc.mp (hX h0.1)
  have b1 := Finset.mem_Icc.mp (hX h1.1)
  apply h0.2
  refine Finset.mem_image.mpr ⟨(a, d), ?_, rfl⟩
  rw [mem_aps]
  exact ⟨⟨h0.1, hd, by omega⟩, h1.1, h2.1⟩

/-- Deletion bound: a subset of `[1, N]` has at most `r 3 N` plus (number of its 3-APs)
elements. -/
lemma card_le_add_aps {N : ℕ} {X : Finset ℕ} (hX : X ⊆ Finset.Icc 1 N) :
    X.card ≤ Erdos142.r 3 N + (aps N X).card := by
  have hsub : X \ (aps N X).image Prod.fst ⊆ Finset.Icc 1 N := Finset.sdiff_subset.trans hX
  have hr := card_le_maxCard hsub (free_of_delete hX)
  have hc : X.card ≤ (X \ (aps N X).image Prod.fst).card + ((aps N X).image Prod.fst).card :=
    Finset.card_le_card_sdiff_add_card
  have hi : ((aps N X).image Prod.fst).card ≤ (aps N X).card := Finset.card_image_le
  omega

/-- `r 3 N` is positive for `N ≥ 1`. -/
lemma one_le_r {N : ℕ} (hN : 1 ≤ N) : 1 ≤ Erdos142.r 3 N := by
  have hsub : ({1} : Finset ℕ) ⊆ Finset.Icc 1 N := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  have hfree : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := by
    intro T hT hAP
    obtain ⟨a, d, hcard, -⟩ := hAP
    exfalso
    have hle : T.encard ≤ (({1} : Finset ℕ) : Set ℕ).encard := Set.encard_le_encard hT
    have h1 : (({1} : Finset ℕ) : Set ℕ).encard = 1 := by
      rw [Finset.coe_singleton, Set.encard_singleton]
    have hT3 : T.encard = ((3 : ℕ) : ℕ∞) := hcard
    rw [hT3, h1] at hle
    norm_num at hle
  have h := card_le_maxCard hsub hfree
  simpa using h

/-- The number of `m`-subsets of `S` containing three given distinct elements. -/
lemma card_filter_le {S : Finset ℕ} {m a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((S.powersetCard m).filter (fun X => a ∈ X ∧ b ∈ X ∧ c ∈ X)).card ≤
      (S.card - 3).choose (m - 3) := by
  have hE : ({a, b, c} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hES : ({a, b, c} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ((S \ {a, b, c}).powersetCard (m - 3)).card = (S.card - 3).choose (m - 3) := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hES, hE]
  rw [← hcard]
  have hmem : ∀ X ∈ (S.powersetCard m).filter (fun X => a ∈ X ∧ b ∈ X ∧ c ∈ X),
      (X ⊆ S ∧ X.card = m) ∧ ({a, b, c} : Finset ℕ) ⊆ X := by
    intro X hX
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hX
    obtain ⟨hXS, haX, hbX, hcX⟩ := hX
    refine ⟨hXS, ?_⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  apply Finset.card_le_card_of_injOn (fun X => X \ {a, b, c})
  · intro X hX
    obtain ⟨⟨hXS, hXm⟩, hEX⟩ := hmem X (Finset.mem_coe.mp hX)
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff hXS (le_refl _), ?_⟩
    rw [Finset.card_sdiff_of_subset hEX, hE, hXm]
  · intro X hX Y hY hXY
    obtain ⟨-, hEX⟩ := hmem X (Finset.mem_coe.mp hX)
    obtain ⟨-, hEY⟩ := hmem Y (Finset.mem_coe.mp hY)
    have hXY' : X \ {a, b, c} = Y \ {a, b, c} := hXY
    calc X = X \ {a, b, c} ∪ {a, b, c} := (Finset.sdiff_union_of_subset hEX).symm
      _ = Y \ {a, b, c} ∪ {a, b, c} := by rw [hXY']
      _ = Y := Finset.sdiff_union_of_subset hEY

/-- Double counting of (m-subset, 3-AP inside it) pairs. -/
lemma double_count {N m L : ℕ} {S : Finset ℕ}
    (hL : ∀ X ∈ S.powersetCard m, L ≤ (aps N X).card) :
    S.card.choose m * L ≤ (aps N S).card * (S.card - 3).choose (m - 3) := by
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S.powersetCard m) (t := aps N S)
    (r := fun (X : Finset ℕ) (p : ℕ × ℕ) => p.1 ∈ X ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X)
  have h1 : S.card.choose m * L ≤ ∑ X ∈ S.powersetCard m,
      ((aps N S).bipartiteAbove
        (fun (X : Finset ℕ) (p : ℕ × ℕ) => p.1 ∈ X ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X) X).card := by
    rw [← Finset.card_powersetCard m S, ← smul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro X hX
    refine (hL X hX).trans (Finset.card_le_card ?_)
    intro p hp
    have hXS := (Finset.mem_powersetCard.mp hX).1
    rw [Finset.mem_bipartiteAbove]
    rw [mem_aps] at hp ⊢
    exact ⟨⟨⟨hXS hp.1.1, hp.1.2⟩, hXS hp.2.1, hXS hp.2.2⟩, hp.1.1, hp.2.1, hp.2.2⟩
  have h2 : ∑ p ∈ aps N S,
      ((S.powersetCard m).bipartiteBelow
        (fun (X : Finset ℕ) (p : ℕ × ℕ) => p.1 ∈ X ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X) p).card ≤
      (aps N S).card * (S.card - 3).choose (m - 3) := by
    rw [← smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p hp
    rw [mem_aps] at hp
    exact card_filter_le (m := m) hp.1.1 hp.2.1 hp.2.2 (by omega) (by omega) (by omega)
  rw [key] at h1
  exact h1.trans h2

/-- Three applications of the absorption identity for binomial coefficients. -/
lemma choose_three (n k : ℕ) :
    (n + 3).choose (k + 3) * ((k + 3) * (k + 2) * (k + 1)) =
      n.choose k * ((n + 3) * (n + 2) * (n + 1)) := by
  have h1 : (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq n k
  have h2 : (n + 2) * (n + 1).choose (k + 1) = (n + 2).choose (k + 2) * (k + 2) :=
    Nat.add_one_mul_choose_eq (n + 1) (k + 1)
  have h3 : (n + 3) * (n + 2).choose (k + 2) = (n + 3).choose (k + 3) * (k + 3) :=
    Nat.add_one_mul_choose_eq (n + 2) (k + 2)
  calc (n + 3).choose (k + 3) * ((k + 3) * (k + 2) * (k + 1))
      = ((n + 3).choose (k + 3) * (k + 3)) * ((k + 2) * (k + 1)) := by ring
    _ = ((n + 3) * (n + 2).choose (k + 2)) * ((k + 2) * (k + 1)) := by rw [← h3]
    _ = (n + 3) * ((n + 2).choose (k + 2) * (k + 2)) * (k + 1) := by ring
    _ = (n + 3) * ((n + 2) * (n + 1).choose (k + 1)) * (k + 1) := by rw [← h2]
    _ = (n + 3) * (n + 2) * ((n + 1).choose (k + 1) * (k + 1)) := by ring
    _ = (n + 3) * (n + 2) * ((n + 1) * n.choose k) := by rw [← h1]
    _ = n.choose k * ((n + 3) * (n + 2) * (n + 1)) := by ring

/-- The final arithmetic: from the double-counting inequality to the cubic bound. -/
lemma final_arith {n R T : ℕ} (hR : 1 ≤ R) (hn : 8 * R < n)
    (hT : n.choose (3 * R) * (2 * R) ≤ T * (n - 3).choose (3 * R - 3)) :
    n ^ 3 ≤ 27 * T * R ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, R = q + 1 := ⟨R - 1, by omega⟩
  have e1 : 3 * (q + 1) = 3 * q + 3 := by ring
  have e2 : k + 3 - 3 = k := by omega
  have e3 : 3 * q + 3 - 3 = 3 * q := by omega
  rw [e1, e2, e3] at hT
  have hid := choose_three k (3 * q)
  have hpos : 0 < k.choose (3 * q) := Nat.choose_pos (by omega)
  have hmain : ((k + 3) * (k + 2) * (k + 1)) * (2 * (q + 1)) ≤
      T * ((3 * q + 3) * (3 * q + 2) * (3 * q + 1)) := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc k.choose (3 * q) * (((k + 3) * (k + 2) * (k + 1)) * (2 * (q + 1)))
        = (k.choose (3 * q) * ((k + 3) * (k + 2) * (k + 1))) * (2 * (q + 1)) := by ring
      _ = ((k + 3).choose (3 * q + 3) * ((3 * q + 3) * (3 * q + 2) * (3 * q + 1))) *
            (2 * (q + 1)) := by rw [hid]
      _ = ((k + 3).choose (3 * q + 3) * (2 * (q + 1))) *
            ((3 * q + 3) * (3 * q + 2) * (3 * q + 1)) := by ring
      _ ≤ (T * k.choose (3 * q)) * ((3 * q + 3) * (3 * q + 2) * (3 * q + 1)) :=
          Nat.mul_le_mul_right _ hT
      _ = k.choose (3 * q) * (T * ((3 * q + 3) * (3 * q + 2) * (3 * q + 1))) := by ring
  have hk : 3 ≤ k := by omega
  have hA : (k + 3) ^ 3 ≤ 2 * ((k + 3) * (k + 2) * (k + 1)) := by
    have hsq : (k + 3) ^ 2 ≤ 2 * ((k + 2) * (k + 1)) := by nlinarith [Nat.mul_le_mul hk hk]
    calc (k + 3) ^ 3 = (k + 3) * (k + 3) ^ 2 := by ring
      _ ≤ (k + 3) * (2 * ((k + 2) * (k + 1))) := Nat.mul_le_mul_left _ hsq
      _ = 2 * ((k + 3) * (k + 2) * (k + 1)) := by ring
  have hB : (3 * q + 3) * (3 * q + 2) * (3 * q + 1) ≤ 27 * (q + 1) ^ 3 := by
    calc (3 * q + 3) * (3 * q + 2) * (3 * q + 1)
        ≤ (3 * q + 3) * (3 * q + 3) * (3 * q + 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = 27 * (q + 1) ^ 3 := by ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q + 1 by omega)
  calc (k + 3) ^ 3 * (q + 1)
      ≤ 2 * ((k + 3) * (k + 2) * (k + 1)) * (q + 1) := Nat.mul_le_mul_right _ hA
    _ = ((k + 3) * (k + 2) * (k + 1)) * (2 * (q + 1)) := by ring
    _ ≤ T * ((3 * q + 3) * (3 * q + 2) * (3 * q + 1)) := hmain
    _ ≤ T * (27 * (q + 1) ^ 3) := Nat.mul_le_mul_left _ hB
    _ = 27 * T * (q + 1) ^ 2 * (q + 1) := by ring

end OMA.S142ss

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5_H2_R1.H1 := by
  intro N S hN hS
  change S.card ^ 3 ≤ 64 * max S.card (OMA.S142ss.aps N S).card * (Erdos142.r 3 N) ^ 2
  have hR := OMA.S142ss.one_le_r hN
  by_cases hc : S.card ≤ 8 * Erdos142.r 3 N
  · calc S.card ^ 3 = S.card * S.card ^ 2 := by ring
      _ ≤ max S.card (OMA.S142ss.aps N S).card * (8 * Erdos142.r 3 N) ^ 2 :=
          Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_left hc 2)
      _ = 64 * max S.card (OMA.S142ss.aps N S).card * (Erdos142.r 3 N) ^ 2 := by ring
  · have hc' : 8 * Erdos142.r 3 N < S.card := Nat.lt_of_not_le hc
    have hL : ∀ X ∈ S.powersetCard (3 * Erdos142.r 3 N),
        2 * Erdos142.r 3 N ≤ (OMA.S142ss.aps N X).card := by
      intro X hX
      obtain ⟨hXS, hXc⟩ := Finset.mem_powersetCard.mp hX
      have hdel := OMA.S142ss.card_le_add_aps (hXS.trans hS)
      omega
    have hdc := OMA.S142ss.double_count hL
    have hfin := OMA.S142ss.final_arith hR hc' hdc
    calc S.card ^ 3 ≤ 27 * (OMA.S142ss.aps N S).card * (Erdos142.r 3 N) ^ 2 := hfin
      _ ≤ 64 * max S.card (OMA.S142ss.aps N S).card * (Erdos142.r 3 N) ^ 2 := by
        apply Nat.mul_le_mul_right
        have hmx := le_max_right S.card (OMA.S142ss.aps N S).card
        omega
