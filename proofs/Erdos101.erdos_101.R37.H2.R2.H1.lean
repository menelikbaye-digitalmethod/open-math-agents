import OMAReductions.R_Erdos101_erdos_101_R37_H2_R2

namespace OMA.P_Erdos101_erdos_101_R37_H2_R2_H1

open scoped Classical Finset BigOperators

-- Partition any finset R into strictly x-ordered blocks of size ≤ M + 4, with all but the last having size ≥ M
private lemma exists_block_partition {V : Type} (x : V → ℝ) (M : ℕ) (hM : 1 ≤ M)
    (htie : ∀ r : ℝ, ∀ R' : Finset V, (R'.filter (fun p => x p = r)).card ≤ 4 → True) :
    ∀ k : ℕ, ∀ R : Finset V, R.card = k →
      (∀ r : ℝ, (R.filter (fun p => x p = r)).card ≤ 4) →
      ∃ L : List (Finset V),
        (∀ C ∈ L, C ⊆ R ∧ C.card ≤ M + 4) ∧
        (∀ i : ℕ, (hi : i + 1 < L.length) → M ≤ (L[i]'(by omega)).card) ∧
        (∀ i j : ℕ, (hi : i < L.length) → (hj : j < L.length) → i < j →
          ∀ p ∈ L[i], ∀ q ∈ L[j], x p < x q) ∧
        (∀ p ∈ R, ∃ i : ℕ, ∃ hi : i < L.length, p ∈ L[i]) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro R hRk hRtie
    by_cases hsmall : R.card ≤ M + 4
    · by_cases hRe : R = ∅
      · refine ⟨[], by simp, by simp, by simp, fun p hp => by rw [hRe] at hp; exact absurd hp (Finset.notMem_empty _)⟩
      · refine ⟨[R], ?_, ?_, ?_, ?_⟩
        · intro C hC; simp only [List.mem_singleton] at hC; subst hC; exact ⟨Finset.Subset.refl _, hsmall⟩
        · intro i hi; simp at hi
        · intro i j hi hj hij; simp at hi hj; omega
        · intro p hp; exact ⟨0, by simp, by simpa using hp⟩
    · have hbig : M + 4 < R.card := not_le.mp hsmall
      have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
      set X : Finset ℝ := R.image x
      have hXne : X.Nonempty := hRne.image x
      set goodX : Finset ℝ := X.filter (fun r => M ≤ (R.filter (fun p => x p ≤ r)).card)
      have hgood_ne : goodX.Nonempty := by
        set rmax := X.max' hXne
        have hrmax : rmax ∈ X := Finset.max'_mem X hXne
        refine ⟨rmax, Finset.mem_filter.mpr ⟨hrmax, ?_⟩⟩
        have heq : R.filter (fun p => x p ≤ rmax) = R :=
          Finset.filter_true_of_mem (fun p hp => Finset.le_max' X (x p) (Finset.mem_image_of_mem x hp))
        rw [heq]; omega
      set r0 := goodX.min' hgood_ne
      have hr0_mem : r0 ∈ goodX := Finset.min'_mem goodX hgood_ne
      have hr0_M : M ≤ (R.filter (fun p => x p ≤ r0)).card := (Finset.mem_filter.mp hr0_mem).2
      set C0 := R.filter (fun p => x p ≤ r0)
      set R' := R.filter (fun p => r0 < x p)
      have hC0_le : C0.card ≤ M + 4 := by
        set Clt := R.filter (fun p => x p < r0)
        set Ceq := R.filter (fun p => x p = r0)
        have hpart : C0 = Clt ∪ Ceq := by
          ext p; simp only [C0, Clt, Ceq, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hp, hle⟩; rcases lt_or_eq_of_le hle with h | h <;> [left; right] <;> exact ⟨hp, h⟩
          · rintro (⟨hp, h⟩ | ⟨hp, h⟩) <;> exact ⟨hp, by linarith⟩
        have hClt_lt : Clt.card < M := by
          by_cases hlt_ne : Clt.Nonempty
          · set Xlt := Clt.image x
            have hXlt_ne : Xlt.Nonempty := hlt_ne.image x
            set r1 := Xlt.max' hXlt_ne
            have hr1_mem : r1 ∈ Xlt := Finset.max'_mem Xlt hXlt_ne
            obtain ⟨p1, hp1, hr1_eq⟩ := Finset.mem_image.mp hr1_mem
            have hr1_lt : r1 < r0 := hr1_eq ▸ (Finset.mem_filter.mp hp1).2
            have hr1_X : r1 ∈ X := Finset.mem_image.mpr ⟨p1, (Finset.mem_filter.mp hp1).1, hr1_eq⟩
            have hClt_eq : Clt = R.filter (fun p => x p ≤ r1) := by
              ext p; simp only [Clt, Finset.mem_filter]
              constructor
              · rintro ⟨hp, hlt⟩
                exact ⟨hp, Finset.le_max' Xlt (x p) (Finset.mem_image_of_mem x (Finset.mem_filter.mpr ⟨hp, hlt⟩))⟩
              · rintro ⟨hp, hle⟩
                exact ⟨hp, lt_of_le_of_lt hle hr1_lt⟩
            rw [hClt_eq]
            by_contra hge
            have hge' : M ≤ (R.filter (fun p => x p ≤ r1)).card := not_lt.mp hge
            have hmin := Finset.min'_le goodX r1 (Finset.mem_filter.mpr ⟨hr1_X, hge'⟩)
            linarith
          · rw [Finset.not_nonempty_iff_eq_empty.mp hlt_ne, Finset.card_empty]; omega
        have hCeq_le : Ceq.card ≤ 4 := hRtie r0
        have hu := Finset.card_union_le Clt Ceq
        rw [← hpart] at hu
        omega
      have hdisj : Disjoint C0 R' := by
        rw [Finset.disjoint_filter]; intro p _ h1 h2; linarith
      have hunion : C0 ∪ R' = R := by
        ext p; simp only [C0, R', Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
        · intro hp; rcases le_or_gt (x p) r0 with h | h <;> [left; right] <;> exact ⟨hp, h⟩
      have hcard_add : C0.card + R'.card = R.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hR'_lt : R'.card < k := by omega
      have hR'_tie : ∀ r : ℝ, (R'.filter (fun p => x p = r)).card ≤ 4 := by
        intro r
        have hsub : R'.filter (fun p => x p = r) ⊆ R.filter (fun p => x p = r) :=
          Finset.filter_subset_filter _ (Finset.filter_subset _ _)
        exact (Finset.card_le_card hsub).trans (hRtie r)
      obtain ⟨L', hL'sub, hL'M, hL'ord, hL'cov⟩ := ih R'.card hR'_lt R' rfl hR'_tie
      refine ⟨C0 :: L', ?_, ?_, ?_, ?_⟩
      · intro C hC
        rcases List.mem_cons.mp hC with rfl | hCL'
        · exact ⟨Finset.filter_subset _ _, hC0_le⟩
        · have h1 := hL'sub C hCL'
          exact ⟨h1.1.trans (Finset.filter_subset _ _), h1.2⟩
      · intro i hi
        cases i with
        | zero => simpa using hr0_M
        | succ i' =>
          have hi' : i' + 1 < L'.length := by simp at hi; omega
          simpa using hL'M i' hi'
      · intro i j hi hj hij p hp q hq
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            have hp_le : x p ≤ r0 := (Finset.mem_filter.mp hp).2
            have hj' : j' < L'.length := by simp at hj; omega
            have hqR' : q ∈ R' := (hL'sub (L'[j']) (List.getElem_mem hj')).1 (by simpa using hq)
            have hq_gt : r0 < x q := (Finset.mem_filter.mp hqR').2
            linarith
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            have hi' : i' < L'.length := by simp at hi; omega
            have hj' : j' < L'.length := by simp at hj; omega
            exact hL'ord i' j' hi' hj' (by omega) p (by simpa using hp) q (by simpa using hq)
      · intro p hp
        rcases le_or_gt (x p) r0 with hle | hgt
        · exact ⟨0, by simp, by simpa [C0] using ⟨hp, hle⟩⟩
        · obtain ⟨i', hi', hpi'⟩ := hL'cov p (Finset.mem_filter.mpr ⟨hp, hgt⟩)
          exact ⟨i' + 1, by simp; omega, by simpa using hpi'⟩

private theorem h1_proof :
    ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ,
      ∀ (V I : Type) (S : Finset V) (A : Finset I) (E : I → Finset V) (x : V → ℝ),
        N ≤ S.card → (∀ r : ℝ, (S.filter (fun p => x p = r)).card ≤ 4) →
        (∀ i ∈ A, E i ⊆ S ∧ (E i).card = 4) →
        (∀ i ∈ A, ∀ j ∈ A, ∀ p ∈ E i, ∀ q ∈ E i,
          p ≠ q → p ∈ E j → q ∈ E j → i = j) →
        ρ * (S.card : ℝ) ^ 2 ≤ A.card →
        ∃ B : Fin 4 → Finset V, (∀ i, B i ⊆ S) ∧
          (∀ i j, i < j → ∀ p ∈ B i, ∀ q ∈ B j, x p < x q) ∧
          ∃ F : Finset I, (ρ ^ 5 / 512) * (S.card : ℝ) ^ 2 ≤ F.card ∧
            ∀ e ∈ F, e ∈ A ∧ ∀ i, ∃ p ∈ B i, p ∈ E e := by
  intro ρ hρ
  refine ⟨Nat.ceil (16 / ρ) + 10, ?_⟩
  intro V I S A E x hSN htie hE hlin hAcard
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hSbig : 16 / ρ ≤ (S.card : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (16 / ρ) ≤ S.card by omega))
  -- First note ρ ≤ 1/12 (since 12 * |A| ≤ |S|^2 by linearity!)
  have hρ_le : ρ ≤ 1 / 12 := by
    have hpack : 12 * A.card ≤ S.card * S.card := by
      have hbiU : (A.biUnion (fun e => (E e).offDiag)).card ≤ S.offDiag.card := by
        apply Finset.card_le_card
        intro pq hpq
        obtain ⟨e, he, hpq'⟩ := Finset.mem_biUnion.mp hpq
        have h1 := Finset.mem_offDiag.mp hpq'
        exact Finset.mem_offDiag.mpr ⟨(hE e he).1 h1.1, (hE e he).1 h1.2.1, h1.2.2⟩
      have hdisj : (A : Set I).PairwiseDisjoint (fun e => (E e).offDiag) := by
        intro e1 he1 e2 he2 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro pq hp1 hp2
        have h1 := Finset.mem_offDiag.mp hp1
        have h2 := Finset.mem_offDiag.mp hp2
        exact hne (hlin e1 he1 e2 he2 pq.1 h1.1 pq.2 h1.2.1 h1.2.2 h2.1 h2.2.1)
      rw [Finset.card_biUnion hdisj] at hbiU
      have hsum12 : ∑ e ∈ A, (E e).offDiag.card = 12 * A.card := by
        have h1 : ∀ e ∈ A, (E e).offDiag.card = 12 := by
          intro e he; rw [Finset.offDiag_card, (hE e he).2]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]; ring
      have hoff : S.offDiag.card ≤ S.card * S.card := by rw [Finset.offDiag_card]; omega
      omega
    have hR : 12 * (A.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      have : 12 * A.card ≤ S.card ^ 2 := by simpa [sq] using hpack
      exact_mod_cast this
    nlinarith [show (0 : ℝ) < (S.card : ℝ) ^ 2 by positivity]
  -- Block threshold M = ⌊ρ * |S| / 2⌋ ≥ 8
  set M : ℕ := Nat.floor (ρ * (S.card : ℝ) / 2)
  have hρS_ge16 : 16 ≤ ρ * (S.card : ℝ) := by
    have := (div_le_iff₀ hρ).mp hSbig; linarith
  have hM_ge8 : 8 ≤ M := Nat.le_floor (by norm_num; linarith)
  have hM_le_half : (M : ℝ) ≤ ρ * (S.card : ℝ) / 2 := Nat.floor_le (by positivity)
  have hM_ge_quarter : ρ * (S.card : ℝ) / 4 ≤ (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one (ρ * (S.card : ℝ) / 2)
    linarith
  obtain ⟨L, hLsub, hLM, hLord, hLcov⟩ :=
    exists_block_partition x M (by omega) (fun _ _ _ => trivial) S.card S rfl htie
  set m := L.length
  let blk : Fin m → Finset V := fun i => L[i.1]'i.2
  have hblk_disj : Pairwise (fun i j : Fin m => Disjoint (blk i) (blk j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · linarith [hLord i.1 j.1 i.2 j.2 hlt p hpi p hpj]
    · linarith [hLord j.1 i.1 j.2 i.2 hgt p hpj p hpi]
  have hblk_sum : ∑ i : Fin m, (blk i).card = S.card := by
    have hbiU : (Finset.univ : Finset (Fin m)).biUnion blk = S := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hpi⟩; exact (hLsub (blk i) (List.getElem_mem i.2)).1 hpi
      · intro hp; obtain ⟨i, hi, hpi⟩ := hLcov p hp; exact ⟨⟨i, hi⟩, hpi⟩
    rw [← hbiU, Finset.card_biUnion (fun i _ j _ hij => hblk_disj hij)]
  -- Bound m ≤ 4 / ρ + 1 ≤ 5 / ρ
  have hm_le : (m : ℝ) ≤ 5 / ρ := by
    by_cases hm0 : m = 0
    · rw [hm0]; simp; positivity
    · have hsum_first : (m - 1) * M ≤ S.card := by
        have hsub : (Finset.univ.filter (fun i : Fin m => i.1 + 1 < m)).card = m - 1 := by
          have heq : (Finset.univ.filter (fun i : Fin m => i.1 + 1 < m)).card =
              (Finset.range (m - 1)).card := by
            refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
            · intro i hi; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega)
            · intro i1 _ i2 _ h; exact Fin.ext h
            · intro a ha; have ha' := Finset.mem_range.mp ha
              have ha_lt : a < L.length := by change a < L.length - 1 at ha'; omega
              exact ⟨⟨a, ha_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
          rw [heq, Finset.card_range]
        calc (m - 1) * M = ∑ _i ∈ Finset.univ.filter (fun i : Fin m => i.1 + 1 < m), M := by
              rw [Finset.sum_const, smul_eq_mul, hsub]
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 + 1 < m), (blk i).card :=
              Finset.sum_le_sum (fun i hi => hLM i.1 (Finset.mem_filter.mp hi).2)
          _ ≤ ∑ i : Fin m, (blk i).card :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = S.card := hblk_sum
      have hR : ((m - 1 : ℕ) : ℝ) * (M : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hsum_first
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero hm0)]; simp
      rw [hm1] at hR
      have h1 : ((m : ℝ) - 1) * (ρ * (S.card : ℝ) / 4) ≤ (S.card : ℝ) :=
        (mul_le_mul_of_nonneg_left hM_ge_quarter (by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
          linarith)).trans hR
      have h2 : ((m : ℝ) - 1) * ρ ≤ 4 := by nlinarith [hSpos]
      rw [le_div_iff₀ hρ]; linarith
  -- Bound bad edges (having ≥ 2 vertices in some single block blk i) by (ρ / 2) * |S|^2
  let badAt : Fin m → Finset I := fun i => A.filter (fun e => 2 ≤ (E e ∩ blk i).card)
  have hbadAt_le : ∀ i : Fin m, 2 * (badAt i).card ≤ (blk i).card * (blk i).card := by
    intro i
    have hbiU : ((badAt i).biUnion (fun e => (E e ∩ blk i).offDiag)).card ≤ (blk i).offDiag.card := by
      apply Finset.card_le_card
      intro pq hpq
      obtain ⟨e, _, hpq'⟩ := Finset.mem_biUnion.mp hpq
      have h1 := Finset.mem_offDiag.mp hpq'
      exact Finset.mem_offDiag.mpr ⟨(Finset.mem_inter.mp h1.1).2, (Finset.mem_inter.mp h1.2.1).2, h1.2.2⟩
    have hdisj : (badAt i : Set I).PairwiseDisjoint (fun e => (E e ∩ blk i).offDiag) := by
      intro e1 he1 e2 he2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro pq hp1 hp2
      have h1 := Finset.mem_offDiag.mp hp1
      have h2 := Finset.mem_offDiag.mp hp2
      exact hne (hlin e1 (Finset.mem_filter.mp he1).1 e2 (Finset.mem_filter.mp he2).1
        pq.1 (Finset.mem_inter.mp h1.1).1 pq.2 (Finset.mem_inter.mp h1.2.1).1 h1.2.2
        (Finset.mem_inter.mp h2.1).1 (Finset.mem_inter.mp h2.2.1).1)
    rw [Finset.card_biUnion hdisj] at hbiU
    have hge2 : 2 * (badAt i).card ≤ ∑ e ∈ badAt i, (E e ∩ blk i).offDiag.card := by
      calc 2 * (badAt i).card = ∑ _e ∈ badAt i, 2 := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ ∑ e ∈ badAt i, (E e ∩ blk i).offDiag.card := by
            apply Finset.sum_le_sum
            intro e he
            have hc := (Finset.mem_filter.mp he).2
            rw [Finset.offDiag_card]
            have : 2 ≤ (E e ∩ blk i).card * (E e ∩ blk i).card - (E e ∩ blk i).card := by
              have hsq : (E e ∩ blk i).card + 2 ≤ (E e ∩ blk i).card * (E e ∩ blk i).card := by nlinarith
              omega
            exact this
    have hoff : (blk i).offDiag.card ≤ (blk i).card * (blk i).card := by rw [Finset.offDiag_card]; omega
    omega
  set Bad : Finset I := Finset.univ.biUnion badAt
  have hBad_le : (Bad.card : ℝ) ≤ (ρ / 2) * (S.card : ℝ) ^ 2 := by
    have h1 : Bad.card ≤ ∑ i : Fin m, (badAt i).card := Finset.card_biUnion_le
    have h2 : 2 * (Bad.card : ℝ) ≤ ∑ i : Fin m, ((blk i).card : ℝ) * ((blk i).card : ℝ) := by
      have hnat : 2 * Bad.card ≤ ∑ i : Fin m, (blk i).card * (blk i).card := by
        calc 2 * Bad.card ≤ 2 * ∑ i : Fin m, (badAt i).card := Nat.mul_le_mul_left 2 h1
          _ = ∑ i : Fin m, 2 * (badAt i).card := by rw [Finset.mul_sum]
          _ ≤ ∑ i : Fin m, (blk i).card * (blk i).card := Finset.sum_le_sum (fun i _ => hbadAt_le i)
      exact_mod_cast hnat
    have hblk_cap : ∀ i : Fin m, ((blk i).card : ℝ) ≤ ρ * (S.card : ℝ) := by
      intro i
      have hle := (hLsub (blk i) (List.getElem_mem i.2)).2
      have hR : ((blk i).card : ℝ) ≤ (M : ℝ) + 4 := by exact_mod_cast hle
      linarith
    have h3 : ∑ i : Fin m, ((blk i).card : ℝ) * ((blk i).card : ℝ) ≤ ρ * (S.card : ℝ) ^ 2 := by
      calc ∑ i : Fin m, ((blk i).card : ℝ) * ((blk i).card : ℝ)
          ≤ ∑ i : Fin m, ((blk i).card : ℝ) * (ρ * (S.card : ℝ)) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hblk_cap i) (Nat.cast_nonneg _))
        _ = (∑ i : Fin m, ((blk i).card : ℝ)) * (ρ * (S.card : ℝ)) := by rw [Finset.sum_mul]
        _ = (S.card : ℝ) * (ρ * (S.card : ℝ)) := by rw [← Nat.cast_sum, hblk_sum]
        _ = ρ * (S.card : ℝ) ^ 2 := by ring
    linarith
  set Good : Finset I := A \ Bad
  have hGood_ge : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ (Good.card : ℝ) := by
    have hsub : A ⊆ Good ∪ Bad := fun e he => by
      by_cases hb : e ∈ Bad
      · exact Finset.mem_union_right _ hb
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, hb⟩)
    have hR : (A.card : ℝ) ≤ (Good.card : ℝ) + (Bad.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    linarith
  -- Every e ∈ Good hits 4 DISTINCT blocks, so belongs to F(T) for some T ∈ (univ : Finset (Fin m)).powersetCard 4!
  set QuadIdx : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard 4
  let edgesOf : Finset (Fin m) → Finset I := fun T =>
    Good.filter (fun e => ∀ i ∈ T, ∃ p ∈ blk i, p ∈ E e)
  have hGood_cover : Good ⊆ QuadIdx.biUnion edgesOf := by
    intro e he
    have heA : e ∈ A := (Finset.mem_sdiff.mp he).1
    have heNotBad : e ∉ Bad := (Finset.mem_sdiff.mp he).2
    let hit : Finset (Fin m) := Finset.univ.filter (fun i => (E e ∩ blk i).Nonempty)
    have hhit_card : hit.card = 4 := by
      have hsum_inter : ∑ i ∈ hit, (E e ∩ blk i).card = (E e).card := by
        have hbiU : hit.biUnion (fun i => E e ∩ blk i) = E e := by
          ext p
          simp only [hit, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
          constructor
          · rintro ⟨_, _, hpE, _⟩; exact hpE
          · intro hpE
            obtain ⟨i, hi, hpi⟩ := hLcov p ((hE e heA).1 hpE)
            exact ⟨⟨i, hi⟩, ⟨p, Finset.mem_inter.mpr ⟨hpE, hpi⟩⟩, hpE, hpi⟩
        calc ∑ i ∈ hit, (E e ∩ blk i).card
            = (hit.biUnion (fun i => E e ∩ blk i)).card := (Finset.card_biUnion (fun i _ j _ hij =>
              (hblk_disj hij).mono Finset.inter_subset_right Finset.inter_subset_right)).symm
          _ = (E e).card := by rw [hbiU]
      have heach1 : ∀ i ∈ hit, (E e ∩ blk i).card = 1 := by
        intro i hi
        have hpos : 1 ≤ (E e ∩ blk i).card := Finset.card_pos.mpr (Finset.mem_filter.mp hi).2
        have hlt2 : ¬ 2 ≤ (E e ∩ blk i).card := fun h2 =>
          heNotBad (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨heA, h2⟩⟩)
        omega
      rw [Finset.sum_congr rfl heach1, Finset.sum_const, smul_eq_mul, mul_one] at hsum_inter
      rw [hsum_inter, (hE e heA).2]
    refine Finset.mem_biUnion.mpr ⟨hit, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hhit_card⟩,
      Finset.mem_filter.mpr ⟨he, fun i hi => ?_⟩⟩
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨p, (Finset.mem_inter.mp hp).2, (Finset.mem_inter.mp hp).1⟩
  have hQuad_ne : QuadIdx.Nonempty := by
    by_contra hqe
    have he : QuadIdx = ∅ := Finset.not_nonempty_iff_eq_empty.mp hqe
    rw [he, Finset.biUnion_empty] at hGood_cover
    have hGe : Good = ∅ := Finset.subset_empty.mp hGood_cover
    rw [hGe, Finset.card_empty] at hGood_ge
    have : (0 : ℝ) < (ρ / 2) * (S.card : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨T0, hT0_mem, hT0_max⟩ := Finset.exists_max_image QuadIdx (fun T => ((edgesOf T).card : ℝ)) hQuad_ne
  have hT0_card : T0.card = 4 := (Finset.mem_powersetCard.mp hT0_mem).2
  have hF_ge : (ρ ^ 5 / 512) * (S.card : ℝ) ^ 2 ≤ ((edgesOf T0).card : ℝ) := by
    have hsum_le : (Good.card : ℝ) ≤ (QuadIdx.card : ℝ) * ((edgesOf T0).card : ℝ) := by
      have hnat : Good.card ≤ ∑ T ∈ QuadIdx, (edgesOf T).card :=
        (Finset.card_le_card hGood_cover).trans Finset.card_biUnion_le
      have hR : (Good.card : ℝ) ≤ ∑ T ∈ QuadIdx, ((edgesOf T).card : ℝ) := by exact_mod_cast hnat
      calc (Good.card : ℝ) ≤ ∑ T ∈ QuadIdx, ((edgesOf T).card : ℝ) := hR
        _ ≤ ∑ _T ∈ QuadIdx, ((edgesOf T0).card : ℝ) := Finset.sum_le_sum (fun T hT => hT0_max T hT)
        _ = (QuadIdx.card : ℝ) * ((edgesOf T0).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hQcard_le : (QuadIdx.card : ℝ) ≤ (m : ℝ) ^ 4 / 24 := by
      have hnat : 24 * QuadIdx.card ≤ m ^ 4 := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        have h1 := Nat.descFactorial_le_pow m 4
        rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
        simpa [Nat.factorial] using h1
      have hR : 24 * (QuadIdx.card : ℝ) ≤ (m : ℝ) ^ 4 := by exact_mod_cast hnat
      linarith
    have hQcard_rho : (QuadIdx.card : ℝ) ≤ 256 / ρ ^ 4 := by
      have hm4 : (m : ℝ) ^ 4 ≤ (5 / ρ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 4
      have hcalc : (5 / ρ) ^ 4 / 24 = 625 / (24 * ρ ^ 4) := by ring
      have hcmp : 625 / (24 * ρ ^ 4) ≤ 256 / ρ ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) < ρ ^ 4 by positivity]
      linarith
    have h1 : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ (256 / ρ ^ 4) * ((edgesOf T0).card : ℝ) :=
      hGood_ge.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hQcard_rho (Nat.cast_nonneg _)))
    have h2 : (ρ ^ 5 / 512) * (S.card : ℝ) ^ 2 = (ρ ^ 4 / 256) * ((ρ / 2) * (S.card : ℝ) ^ 2) := by ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ ρ ^ 4 / 256 by positivity)
    have hcancel : (ρ ^ 4 / 256) * ((256 / ρ ^ 4) * ((edgesOf T0).card : ℝ)) = ((edgesOf T0).card : ℝ) := by
      field_simp [ne_of_gt hρ]
    linarith
  -- Order the 4 elements of T0 via Finset.orderEmbOfFin!
  let emb : Fin 4 ↪o Fin m := T0.orderEmbOfFin hT0_card
  refine ⟨fun i => blk (emb i), ?_, ?_, edgesOf T0, hF_ge, ?_⟩
  · intro i; exact (hLsub (blk (emb i)) (List.getElem_mem (emb i).2)).1
  · intro i j hij p hp q hq
    have hlt : (emb i).1 < (emb j).1 := emb.strictMono hij
    exact hLord (emb i).1 (emb j).1 (emb i).2 (emb j).2 hlt p hp q hq
  · intro e he
    have heG := (Finset.mem_filter.mp he).1
    have hehit := (Finset.mem_filter.mp he).2
    refine ⟨(Finset.mem_sdiff.mp heG).1, fun i => ?_⟩
    exact hehit (emb i) (Finset.orderEmbOfFin_mem T0 hT0_card i)


end OMA.P_Erdos101_erdos_101_R37_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R37_H2_R2.H1 :=
  OMA.P_Erdos101_erdos_101_R37_H2_R2_H1.h1_proof
