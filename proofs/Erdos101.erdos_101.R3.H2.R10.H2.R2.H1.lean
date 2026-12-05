import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R2

-- Step Erdos101.erdos_101.R3.H2.R10.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R10.H2.R2
-- Credit: @josusanmartin
-- Fix x; counting paths x - p - y through two different lines gives 9 D0 (D0 - 1) paths with D0 = n / d, so some y has |C| >= 9 D0 (D0 - 1) / n common neighbours; a maximal subfamily of C with pairwise disjoint private zones covers C with at most 64 points per member, and it is then trimmed to n / (4 d) points.

lemma oma_two_lines_eq {P D : Type*} (join : P → P → D) (r : P → D → Prop) (V : Finset P)
    (A : Finset D) (hjoin : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → ∀ L ∈ A, r p L → r q L → join p q = L)
    {p q : P} {L L' : D} (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≠ q) (hL : L ∈ A) (hL' : L' ∈ A)
    (h1 : r p L) (h2 : r q L) (h3 : r p L') (h4 : r q L') : L = L' :=
  (hjoin p hp q hq hpq L hL h1 h2).symm.trans (hjoin p hp q hq hpq L' hL' h3 h4)

lemma oma_fan_four {P D : Type*} (join : P → P → D) (r : P → D → Prop) (V : Finset P)
    (A : Finset D) (hjoin : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → ∀ L ∈ A, r p L → r q L → join p q = L)
    (F : D → Finset P) (hFmem : ∀ L p, p ∈ F L ↔ p ∈ V ∧ r p L) (hF4 : ∀ L ∈ A, (F L).card = 4)
    (a z : P) (ha : a ∈ V) (hz : z ∈ V) (hza : z ≠ a) (G : Finset P)
    (hG : ∀ q ∈ G, q ∈ V ∧ join a q ∈ A ∧ r a (join a q) ∧ r q (join a q) ∧ r z (join a q)) :
    G.card ≤ 4 := by
  rcases G.eq_empty_or_nonempty with h | ⟨q0, hq0⟩
  · simp [h]
  obtain ⟨-, hA0, ha0, -, hz0⟩ := hG q0 hq0
  rw [← hF4 _ hA0]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hqV, hAq, haq, hqq, hzq⟩ := hG q hq
  have e := oma_two_lines_eq join r V A hjoin hz ha hza hAq hA0 hzq haq hz0 ha0
  rw [← e]
  exact (hFmem _ _).mpr ⟨hqV, hqq⟩

lemma oma_pencil_match {P D : Type*} (join : P → P → D) (r : P → D → Prop) (V : Finset P)
    (A : Finset D) (n d : ℕ) (hd : 0 < d) (hn : 8 * d ≤ n) (hV : V.Nonempty) (hVn : V.card ≤ n)
    (F : D → Finset P) (hFmem : ∀ L p, p ∈ F L ↔ p ∈ V ∧ r p L) (hF4 : ∀ L ∈ A, (F L).card = 4)
    (hjoin : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → ∀ L ∈ A, r p L → r q L → join p q = L)
    (Ap : P → Finset D) (hAmem : ∀ p L, L ∈ Ap p ↔ L ∈ A ∧ r p L)
    (hdeg : ∀ p ∈ V, n ≤ d * (Ap p).card) :
    ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ ∃ W ⊆ V, n ≤ (64 * d * d) * W.card ∧ 4 * d * W.card ≤ n ∧
      (∀ p ∈ W, p ≠ x ∧ p ≠ y ∧ join x p ≠ join y p ∧ join x p ∈ A ∧ join y p ∈ A ∧
        r x (join x p) ∧ r p (join x p) ∧ r y (join y p) ∧ r p (join y p)) ∧
      (∀ p ∈ W, ∀ q ∈ W, p ≠ q → ∀ z ∈ V, z ≠ x → z ≠ y → (r z (join x p) ∨ r z (join y p)) →
        ¬ r z (join x q) ∧ ¬ r z (join y q)) := by
  classical
  obtain ⟨x, hx⟩ := hV
  have hdm := Nat.div_add_mod n d
  have hml := Nat.mod_lt n hd
  set D0 := n / d with hD0def
  have hD0 : 8 ≤ D0 := by
    have h1 : d * 8 < d * (D0 + 1) := by nlinarith
    have := Nat.lt_of_mul_lt_mul_left h1
    omega
  have hdegD : ∀ p ∈ V, D0 ≤ (Ap p).card := by
    intro p hp
    have h1 : d * D0 ≤ d * (Ap p).card := by have := hdeg p hp; omega
    exact Nat.le_of_mul_le_mul_left h1 hd
  let cnd : P → P → Prop := fun p y => p ≠ x ∧ p ≠ y ∧ join x p ≠ join y p ∧ join x p ∈ A ∧
    join y p ∈ A ∧ r x (join x p) ∧ r p (join x p) ∧ r y (join y p) ∧ r p (join y p)
  -- neighbours of x
  let Nx := (Ap x).biUnion (fun L => (F L).erase x)
  have hNxV : Nx ⊆ V := by
    intro p hp
    obtain ⟨L, -, hpL⟩ := Finset.mem_biUnion.mp hp
    exact ((hFmem _ _).mp (Finset.mem_erase.mp hpL).2).1
  have hNx : 3 * D0 ≤ Nx.card := by
    have hdisj : ((Ap x : Finset D) : Set D).PairwiseDisjoint (fun L => (F L).erase x) := by
      intro L hL L' hL' hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp hp'
      obtain ⟨hpx, hpF⟩ := Finset.mem_erase.mp hp
      obtain ⟨-, hpF'⟩ := Finset.mem_erase.mp hp'
      obtain ⟨hpV, hpL⟩ := (hFmem _ _).mp hpF
      obtain ⟨-, hpL'⟩ := (hFmem _ _).mp hpF'
      obtain ⟨hLA, hxL⟩ := (hAmem _ _).mp (Finset.mem_coe.mp hL)
      obtain ⟨hLA', hxL'⟩ := (hAmem _ _).mp (Finset.mem_coe.mp hL')
      exact hne (oma_two_lines_eq join r V A hjoin hpV hx hpx hLA hLA' hpL hxL hpL' hxL')
    rw [Finset.card_biUnion hdisj]
    rw [Finset.sum_congr rfl (g := fun _ => 3)]
    · simp only [Finset.sum_const, smul_eq_mul]
      have := hdegD x hx
      omega
    intro L hL
    obtain ⟨hLA, hxL⟩ := (hAmem _ _).mp hL
    rw [Finset.card_erase_of_mem ((hFmem _ _).mpr ⟨hx, hxL⟩), hF4 L hLA]
  have hper : ∀ p ∈ Nx, 3 * (D0 - 1) ≤ (V.filter (fun y => cnd p y)).card := by
    intro p hp
    obtain ⟨L1, hL1, hpL1⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpx, hpF⟩ := Finset.mem_erase.mp hpL1
    obtain ⟨hpV, hpr1⟩ := (hFmem _ _).mp hpF
    obtain ⟨hL1A, hxr1⟩ := (hAmem _ _).mp hL1
    have hj1 : join x p = L1 := hjoin x hx p hpV (Ne.symm hpx) L1 hL1A hxr1 hpr1
    let T := ((Ap p).erase L1).biUnion (fun L2 => (F L2).erase p)
    have hsub : T ⊆ V.filter (fun y => cnd p y) := by
      intro y hy
      obtain ⟨L2, hL2, hyL2⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨hL21, hL2p⟩ := Finset.mem_erase.mp hL2
      obtain ⟨hL2A, hpr2⟩ := (hAmem _ _).mp hL2p
      obtain ⟨hyp, hyF⟩ := Finset.mem_erase.mp hyL2
      obtain ⟨hyV, hyr2⟩ := (hFmem _ _).mp hyF
      have hj2 : join y p = L2 := hjoin y hyV p hpV hyp L2 hL2A hyr2 hpr2
      have hyx : y ≠ x := by
        rintro rfl
        exact hL21 (oma_two_lines_eq join r V A hjoin hyV hpV (Ne.symm hpx) hL2A hL1A hyr2 hpr2
          hxr1 hpr1)
      refine Finset.mem_filter.mpr ⟨hyV, hpx, fun h => hyp h.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hj1, hj2]; exact fun h => hL21 h.symm
      · rw [hj1]; exact hL1A
      · rw [hj2]; exact hL2A
      · rw [hj1]; exact hxr1
      · rw [hj1]; exact hpr1
      · rw [hj2]; exact hyr2
      · rw [hj2]; exact hpr2
    have hdisj : (((Ap p).erase L1 : Finset D) : Set D).PairwiseDisjoint
        (fun L2 => (F L2).erase p) := by
      intro L hL L' hL' hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq hq'
      obtain ⟨hqp, hqF⟩ := Finset.mem_erase.mp hq
      obtain ⟨-, hqF'⟩ := Finset.mem_erase.mp hq'
      obtain ⟨hqV, hqL⟩ := (hFmem _ _).mp hqF
      obtain ⟨-, hqL'⟩ := (hFmem _ _).mp hqF'
      obtain ⟨hLA, hpL⟩ := (hAmem _ _).mp (Finset.mem_erase.mp (Finset.mem_coe.mp hL)).2
      obtain ⟨hLA', hpL'⟩ := (hAmem _ _).mp (Finset.mem_erase.mp (Finset.mem_coe.mp hL')).2
      exact hne (oma_two_lines_eq join r V A hjoin hqV hpV hqp hLA hLA' hqL hpL hqL' hpL')
    have hT : T.card = ((Ap p).erase L1).card * 3 := by
      rw [Finset.card_biUnion hdisj, Finset.sum_const_nat]
      intro L hL
      obtain ⟨hLA, hpL⟩ := (hAmem _ _).mp (Finset.mem_erase.mp hL).2
      rw [Finset.card_erase_of_mem ((hFmem _ _).mpr ⟨hpV, hpL⟩), hF4 L hLA]
    have hL1p : L1 ∈ Ap p := (hAmem _ _).mpr ⟨hL1A, hpr1⟩
    rw [Finset.card_erase_of_mem hL1p] at hT
    have := hdegD p hpV
    have := Finset.card_le_card hsub
    have : 3 * (D0 - 1) ≤ ((Ap p).card - 1) * 3 := by omega
    omega
  have hswap : ∑ y ∈ V, (V.filter (fun p => cnd p y)).card =
      ∑ p ∈ V, (V.filter (fun y => cnd p y)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : (3 * D0) * (3 * (D0 - 1)) ≤ ∑ y ∈ V, (V.filter (fun p => cnd p y)).card := by
    rw [hswap]
    calc (3 * D0) * (3 * (D0 - 1)) ≤ Nx.card * (3 * (D0 - 1)) := Nat.mul_le_mul_right _ hNx
      _ = ∑ _p ∈ Nx, 3 * (D0 - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ Nx, (V.filter (fun y => cnd p y)).card := Finset.sum_le_sum hper
      _ ≤ ∑ p ∈ V, (V.filter (fun y => cnd p y)).card :=
        Finset.sum_le_sum_of_subset_of_nonneg hNxV (fun _ _ _ => Nat.zero_le _)
  have hle : ∑ _y ∈ V, (3 * D0) * (3 * (D0 - 1)) ≤
      ∑ y ∈ V, V.card * (V.filter (fun p => cnd p y)).card := by
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ hlow
  obtain ⟨y, hyV, hyle⟩ := Finset.exists_le_of_sum_le ⟨x, hx⟩ hle
  set C := V.filter (fun p => cnd p y) with hCdef
  have hCV : C ⊆ V := Finset.filter_subset _ _
  have hCmem : ∀ p ∈ C, p ∈ V ∧ cnd p y := fun p hp => Finset.mem_filter.mp hp
  have hpos : 0 < (3 * D0) * (3 * (D0 - 1)) := Nat.mul_pos (by omega) (by omega)
  have hxy : x ≠ y := by
    rintro rfl
    have hC0 : C = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      exact (hCmem p hp).2.2.2.1 rfl
    rw [hC0, Finset.card_empty, mul_zero] at hyle
    omega
  -- the private zones
  let Z : P → Finset P := fun p =>
    V.filter (fun z => z ≠ x ∧ z ≠ y ∧ (r z (join x p) ∨ r z (join y p)))
  have hZ8 : ∀ p ∈ C, (Z p).card ≤ 8 := by
    intro p hp
    obtain ⟨-, -, -, hA1, hA2, -⟩ := (hCmem p hp).2
    have hsub : Z p ⊆ F (join x p) ∪ F (join y p) := by
      intro z hz
      obtain ⟨hzV, -, -, hor⟩ := Finset.mem_filter.mp hz
      rcases hor with h | h
      · exact Finset.mem_union_left _ ((hFmem _ _).mpr ⟨hzV, h⟩)
      · exact Finset.mem_union_right _ ((hFmem _ _).mpr ⟨hzV, h⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [hF4 _ hA1, hF4 _ hA2] at this
    exact this
  let B : P → Finset P := fun p =>
    (Z p).biUnion (fun z => C.filter (fun q => r z (join x q) ∨ r z (join y q)))
  have hB : ∀ p ∈ C, (B p).card ≤ 64 := by
    intro p hp
    have h1 : ∀ z ∈ Z p, (C.filter (fun q => r z (join x q) ∨ r z (join y q))).card ≤ 8 := by
      intro z hz
      obtain ⟨hzV, hzx, hzy, -⟩ := Finset.mem_filter.mp hz
      have hs : C.filter (fun q => r z (join x q) ∨ r z (join y q)) ⊆
          C.filter (fun q => r z (join x q)) ∪ C.filter (fun q => r z (join y q)) := by
        intro q hq
        obtain ⟨hqC, hor⟩ := Finset.mem_filter.mp hq
        rcases hor with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqC, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqC, h⟩)
      have g1 := oma_fan_four join r V A hjoin F hFmem hF4 x z hx hzV hzx
        (C.filter (fun q => r z (join x q))) (by
          intro q hq
          obtain ⟨hqC, h⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqV, c⟩ := hCmem q hqC
          exact ⟨hqV, c.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, h⟩)
      have g2 := oma_fan_four join r V A hjoin F hFmem hF4 y z hyV hzV hzy
        (C.filter (fun q => r z (join y q))) (by
          intro q hq
          obtain ⟨hqC, h⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqV, c⟩ := hCmem q hqC
          exact ⟨hqV, c.2.2.2.2.1, c.2.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2.2, h⟩)
      have := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
      omega
    calc (B p).card ≤ ∑ z ∈ Z p, (C.filter (fun q => r z (join x q) ∨ r z (join y q))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ Z p, 8 := Finset.sum_le_sum h1
      _ = (Z p).card * 8 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 64 := by have := hZ8 p hp; omega
  -- a maximal family with disjoint zones
  obtain ⟨fam, hfammem⟩ : ∃ fam : Finset (Finset P), ∀ W, W ∈ fam ↔
      W ⊆ C ∧ (∀ p ∈ W, ∀ q ∈ W, p ≠ q → Disjoint (Z p) (Z q)) :=
    ⟨C.powerset.filter (fun W => ∀ p ∈ W, ∀ q ∈ W, p ≠ q → Disjoint (Z p) (Z q)),
      fun W => by rw [Finset.mem_filter, Finset.mem_powerset]⟩
  have hfam : fam.Nonempty := ⟨∅, (hfammem _).mpr ⟨Finset.empty_subset _,
    fun p hp => absurd hp (Finset.notMem_empty p)⟩⟩
  obtain ⟨W, hWf, hWmax⟩ := Finset.exists_max_image fam Finset.card hfam
  obtain ⟨hWC, hWdisj⟩ := (hfammem W).mp hWf
  have hcover : C ⊆ W.biUnion B := by
    intro q hq
    obtain ⟨hqV, c⟩ := hCmem q hq
    have hqZ : q ∈ Z q := Finset.mem_filter.mpr ⟨hqV, c.1, c.2.1, Or.inl c.2.2.2.2.2.2.1⟩
    by_cases hqW : q ∈ W
    · refine Finset.mem_biUnion.mpr ⟨q, hqW, Finset.mem_biUnion.mpr ⟨q, hqZ, ?_⟩⟩
      exact Finset.mem_filter.mpr ⟨hq, Or.inl c.2.2.2.2.2.2.1⟩
    · have hnot : insert q W ∉ fam := by
        intro hin
        have := hWmax _ hin
        rw [Finset.card_insert_of_notMem hqW] at this
        omega
      have hex : ∃ p ∈ W, ¬ Disjoint (Z p) (Z q) := by
        by_contra hall
        push_neg at hall
        apply hnot
        refine (hfammem _).mpr ⟨Finset.insert_subset hq hWC, ?_⟩
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact absurd rfl hab
          · exact (hall b hb').symm
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact hall a ha'
          · exact hWdisj a ha' b hb' hab
      obtain ⟨p, hpW, hpq⟩ := hex
      rw [Finset.not_disjoint_iff] at hpq
      obtain ⟨z, hzp, hzq⟩ := hpq
      obtain ⟨-, -, -, hor⟩ := Finset.mem_filter.mp hzq
      exact Finset.mem_biUnion.mpr ⟨p, hpW, Finset.mem_biUnion.mpr ⟨z, hzp,
        Finset.mem_filter.mpr ⟨hq, hor⟩⟩⟩
  have hCW : C.card ≤ 64 * W.card := by
    calc C.card ≤ (W.biUnion B).card := Finset.card_le_card hcover
      _ ≤ ∑ p ∈ W, (B p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ W, 64 := Finset.sum_le_sum (fun p hp => hB p (hWC hp))
      _ = 64 * W.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- trimming
  obtain ⟨W', hW'W, hW'card⟩ := Finset.exists_subset_card_eq (min_le_left W.card (n / (4 * d)))
  refine ⟨x, hx, y, hyV, hxy, W', hW'W.trans (hWC.trans hCV), ?_, ?_, ?_, ?_⟩
  · rw [hW'card]
    rcases le_total W.card (n / (4 * d)) with hmin | hmin
    · rw [min_eq_left hmin]
      -- 9 D0 (D0 - 1) ≤ n * C ≤ n * 64 W, and n ≤ d (D0 + 1)
      have h1 : (3 * D0) * (3 * (D0 - 1)) ≤ n * (64 * W.card) :=
        hyle.trans (Nat.mul_le_mul hVn hCW)
      obtain ⟨E, hE⟩ : ∃ E, D0 = E + 2 := ⟨D0 - 2, by omega⟩
      have hn2 : n ≤ d * (E + 3) := by rw [hE] at hdm; nlinarith
      rw [hE] at h1
      have h1' : 9 * ((E + 2) * (E + 1)) ≤ n * (64 * W.card) := by
        have : E + 2 - 1 = E + 1 := by omega
        rw [this] at h1
        nlinarith
      by_contra hlt
      push_neg at hlt
      have hnpos : 0 < n := by omega
      have k1 : n * (64 * d * d * W.card) < n * n := Nat.mul_lt_mul_of_pos_left hlt hnpos
      have k2 : n * n ≤ (d * (E + 3)) * (d * (E + 3)) := Nat.mul_le_mul hn2 hn2
      have k3 : (E + 3) * (E + 3) ≤ 9 * ((E + 2) * (E + 1)) := by nlinarith
      have k4 : (d * (E + 3)) * (d * (E + 3)) ≤ (d * d) * (n * (64 * W.card)) := by
        calc (d * (E + 3)) * (d * (E + 3)) = (d * d) * ((E + 3) * (E + 3)) := by ring
          _ ≤ (d * d) * (9 * ((E + 2) * (E + 1))) := Nat.mul_le_mul_left _ k3
          _ ≤ (d * d) * (n * (64 * W.card)) := Nat.mul_le_mul_left _ h1'
      have k5 : (d * d) * (n * (64 * W.card)) = n * (64 * d * d * W.card) := by ring
      omega
    · rw [min_eq_right hmin]
      have h4d : 0 < 4 * d := by omega
      have hq := Nat.div_add_mod n (4 * d)
      have hr := Nat.mod_lt n h4d
      set m := n / (4 * d)
      have : 64 * d * d * m = 16 * d * (4 * d * m) := by ring
      have hd1 : 16 * (4 * d * m) ≤ 16 * d * (4 * d * m) := by
        apply Nat.mul_le_mul_right; omega
      omega
  · have : W'.card ≤ n / (4 * d) := by rw [hW'card]; exact min_le_right _ _
    calc 4 * d * W'.card ≤ 4 * d * (n / (4 * d)) := Nat.mul_le_mul_left _ this
      _ ≤ n := Nat.mul_div_le n (4 * d)
  · intro p hp
    exact (hCmem p (hWC (hW'W hp))).2
  · intro p hp q hq hpq z hzV hzx hzy hor
    have hd := hWdisj p (hW'W hp) q (hW'W hq) hpq
    have hzp : z ∈ Z p := Finset.mem_filter.mpr ⟨hzV, hzx, hzy, hor⟩
    have hzq : z ∉ Z q := Finset.disjoint_left.mp hd hzp
    refine ⟨fun h => hzq (Finset.mem_filter.mpr ⟨hzV, hzx, hzy, Or.inl h⟩),
      fun h => hzq (Finset.mem_filter.mpr ⟨hzV, hzx, hzy, Or.inr h⟩)⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R2.H1 := by
  classical
  intro d hd
  refine ⟨64 * d * d, 8 * d, ?_⟩
  intro P D join r V A n hn hV hVn h4 hjoin hdeg
  obtain ⟨F, hF4, hFmem⟩ : ∃ F : D → Finset P, (∀ L ∈ A, (F L).card = 4) ∧
      ∀ L p, p ∈ F L ↔ p ∈ V ∧ r p L := ⟨_, h4, fun L p => Finset.mem_filter⟩
  obtain ⟨Ap, hAdeg, hAmem⟩ : ∃ Ap : P → Finset D, (∀ p ∈ V, n ≤ d * (Ap p).card) ∧
      ∀ p L, L ∈ Ap p ↔ L ∈ A ∧ r p L := ⟨_, hdeg, fun p L => Finset.mem_filter⟩
  exact oma_pencil_match join r V A n d hd hn hV hVn F hFmem hF4 hjoin Ap hAmem hAdeg
