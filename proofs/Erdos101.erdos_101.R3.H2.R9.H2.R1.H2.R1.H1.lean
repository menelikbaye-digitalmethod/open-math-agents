import OMAReductions.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R1

namespace OMA.S101rs

open scoped Classical

/-- Conflict neighbours of `p` inside `U`: other points whose label set meets that of `p`. -/
noncomputable def nb {X Y : Type} (U : Finset X) (labels : X → Finset Y) (p : X) : Finset X :=
  U.filter (fun q => q ≠ p ∧ ¬ Disjoint (labels p) (labels q))

lemma mem_nb {X Y : Type} {U : Finset X} {labels : X → Finset Y} {p q : X} :
    q ∈ nb U labels p ↔ q ∈ U ∧ q ≠ p ∧ ¬ Disjoint (labels p) (labels q) := by
  unfold nb
  rw [Finset.mem_filter]

/-- Every point has at most `D` conflict neighbours: one per label at most. -/
lemma nb_card_le {X Y : Type} {D : ℕ} {U : Finset X} {labels : X → Finset Y}
    (hD : ∀ p ∈ U, (labels p).card ≤ D)
    (h2 : ∀ m, (U.filter (fun p => m ∈ labels p)).card ≤ 2)
    {p : X} (hp : p ∈ U) : (nb U labels p).card ≤ D := by
  have hsub : nb U labels p ⊆
      (labels p).biUnion (fun m => (U.filter (fun x => m ∈ labels x)).erase p) := by
    intro q hq
    obtain ⟨hqU, hqp, hnd⟩ := mem_nb.mp hq
    obtain ⟨m, hm1, hm2⟩ := Finset.not_disjoint_iff.mp hnd
    exact Finset.mem_biUnion.mpr
      ⟨m, hm1, Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨hqU, hm2⟩⟩⟩
  have hone : ∀ m ∈ labels p, ((U.filter (fun x => m ∈ labels x)).erase p).card ≤ 1 := by
    intro m hm
    have hpm : p ∈ U.filter (fun x => m ∈ labels x) := Finset.mem_filter.mpr ⟨hp, hm⟩
    rw [Finset.card_erase_of_mem hpm]
    have := h2 m
    omega
  calc (nb U labels p).card
      ≤ ((labels p).biUnion (fun m => (U.filter (fun x => m ∈ labels x)).erase p)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ m ∈ labels p, ((U.filter (fun x => m ∈ labels x)).erase p).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _m ∈ labels p, 1 := Finset.sum_le_sum hone
    _ = (labels p).card := by simp
    _ ≤ D := hD p hp

/-- The points of `W` without a conflict neighbour in `W`. -/
noncomputable def sel {X Y : Type} (labels : X → Finset Y) (W : Finset X) : Finset X :=
  W.filter (fun p => ∀ q ∈ W, q ≠ p → Disjoint (labels p) (labels q))

lemma mem_sel {X Y : Type} {labels : X → Finset Y} {W : Finset X} {p : X} :
    p ∈ sel labels W ↔ p ∈ W ∧ ∀ q ∈ W, q ≠ p → Disjoint (labels p) (labels q) := by
  unfold sel
  rw [Finset.mem_filter]

lemma sel_subset {X Y : Type} (labels : X → Finset Y) (W : Finset X) : sel labels W ⊆ W := by
  intro p hp
  exact (mem_sel.mp hp).1

lemma sel_free {X Y : Type} (labels : X → Finset Y) (W : Finset X) :
    ∀ p ∈ sel labels W, ∀ q ∈ sel labels W, p ≠ q → Disjoint (labels p) (labels q) := by
  intro p hp q hq hpq
  exact (mem_sel.mp hp).2 q (mem_sel.mp hq).1 (Ne.symm hpq)

/-- Survival criterion: a set `I` inside `W` survives when `W` avoids all conflict neighbours
of the points of `I`. -/
lemma survive {X Y : Type} {U : Finset X} {labels : X → Finset Y} {I W : Finset X}
    (hWU : W ⊆ U) (hIW : I ⊆ W) (hdis : Disjoint W (I.biUnion (nb U labels))) :
    I ⊆ sel labels W := by
  intro p hp
  refine mem_sel.mpr ⟨hIW hp, ?_⟩
  intro q hq hqp
  by_contra hnd
  exact Finset.disjoint_left.mp hdis hq
    (Finset.mem_biUnion.mpr ⟨p, hp, mem_nb.mpr ⟨hWU hq, hqp, hnd⟩⟩)

/-- The subset count: a conflict-free four-set survives in at least a `2 ^ -(4 + 4 * D)`
fraction of all subsets of `U`. -/
lemma count_le {X Y : Type} {D : ℕ} {U : Finset X} {labels : X → Finset Y} {I : Finset X}
    (hD : ∀ p ∈ U, (labels p).card ≤ D)
    (h2 : ∀ m, (U.filter (fun p => m ∈ labels p)).card ≤ 2)
    (hIU : I ⊆ U) (hI4 : I.card = 4)
    (hpw : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → Disjoint (labels p) (labels q)) :
    2 ^ U.card ≤ 2 ^ (4 + 4 * D) * (U.powerset.filter (fun W => I ⊆ sel labels W)).card := by
  have hOcard : (I.biUnion (nb U labels)).card ≤ 4 * D := by
    calc (I.biUnion (nb U labels)).card ≤ ∑ p ∈ I, (nb U labels p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ I, D := Finset.sum_le_sum (fun p hp => nb_card_le hD h2 (hIU hp))
      _ = 4 * D := by rw [Finset.sum_const, hI4, smul_eq_mul]
  have hIO : Disjoint I (I.biUnion (nb U labels)) := by
    rw [Finset.disjoint_left]
    intro p hp hpO
    obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.mp hpO
    obtain ⟨-, hne, hnd⟩ := mem_nb.mp hpq
    exact hnd (hpw q hq p hp (Ne.symm hne))
  have hRcard : U.card ≤ (U \ (I ∪ I.biUnion (nb U labels))).card + (4 + 4 * D) := by
    have h1 : U.card - (I ∪ I.biUnion (nb U labels)).card
        ≤ (U \ (I ∪ I.biUnion (nb U labels))).card :=
      Finset.le_card_sdiff (I ∪ I.biUnion (nb U labels)) U
    have h3 : (I ∪ I.biUnion (nb U labels)).card ≤ I.card + (I.biUnion (nb U labels)).card :=
      Finset.card_union_le I (I.biUnion (nb U labels))
    omega
  have hinj : (U \ (I ∪ I.biUnion (nb U labels))).powerset.card
      ≤ (U.powerset.filter (fun W => I ⊆ sel labels W)).card := by
    apply Finset.card_le_card_of_injOn (fun T => T ∪ I)
    · intro T hT
      have hTR : T ⊆ U \ (I ∪ I.biUnion (nb U labels)) :=
        Finset.mem_powerset.mp (Finset.mem_coe.mp hT)
      have hTU : T ⊆ U := hTR.trans Finset.sdiff_subset
      have hWU : T ∪ I ⊆ U := Finset.union_subset hTU hIU
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hWU, ?_⟩)
      refine survive hWU Finset.subset_union_right ?_
      rw [Finset.disjoint_union_left]
      refine ⟨?_, hIO⟩
      rw [Finset.disjoint_left]
      intro x hx hxO
      exact (Finset.mem_sdiff.mp (hTR hx)).2 (Finset.mem_union_right I hxO)
    · intro T1 hT1 T2 hT2 heq
      have hT1R : T1 ⊆ U \ (I ∪ I.biUnion (nb U labels)) :=
        Finset.mem_powerset.mp (Finset.mem_coe.mp hT1)
      have hT2R : T2 ⊆ U \ (I ∪ I.biUnion (nb U labels)) :=
        Finset.mem_powerset.mp (Finset.mem_coe.mp hT2)
      have key : ∀ T : Finset X, T ⊆ U \ (I ∪ I.biUnion (nb U labels)) → (T ∪ I) \ I = T := by
        intro T hTR
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hn⟩
          · exact h
          · exact absurd h hn
        · intro hx
          exact ⟨Or.inl hx, fun hxI =>
            (Finset.mem_sdiff.mp (hTR hx)).2 (Finset.mem_union_left _ hxI)⟩
      have heq' : T1 ∪ I = T2 ∪ I := heq
      calc T1 = (T1 ∪ I) \ I := (key T1 hT1R).symm
        _ = (T2 ∪ I) \ I := by rw [heq']
        _ = T2 := key T2 hT2R
  calc 2 ^ U.card
      ≤ 2 ^ ((U \ (I ∪ I.biUnion (nb U labels))).card + (4 + 4 * D)) :=
        Nat.pow_le_pow_right (by norm_num) hRcard
    _ = 2 ^ (4 + 4 * D) * 2 ^ (U \ (I ∪ I.biUnion (nb U labels))).card := by
        rw [pow_add, mul_comm]
    _ = 2 ^ (4 + 4 * D) * (U \ (I ∪ I.biUnion (nb U labels))).powerset.card := by
        rw [Finset.card_powerset]
    _ ≤ 2 ^ (4 + 4 * D) * (U.powerset.filter (fun W => I ⊆ sel labels W)).card :=
        Nat.mul_le_mul_left _ hinj

/-- Double counting of the pairs (subset `W`, surviving edge `z`). -/
lemma swap_count {X Y Z : Type} (U : Finset X) (A : Finset Z)
    (labels : X → Finset Y) (edge : Z → Finset X) :
    ∑ W ∈ U.powerset, (A.filter (fun z => edge z ⊆ sel labels W)).card
      = ∑ z ∈ A, (U.powerset.filter (fun W => edge z ⊆ sel labels W)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- The averaging step over all subsets of `U`. -/
lemma main {X Y Z : Type} (D : ℕ) (U : Finset X) (A : Finset Z)
    (labels : X → Finset Y) (edge : Z → Finset X)
    (hD : ∀ p ∈ U, (labels p).card ≤ D)
    (h2 : ∀ m, (U.filter (fun p => m ∈ labels p)).card ≤ 2)
    (hE : ∀ z ∈ A, edge z ⊆ U ∧ (edge z).card = 4 ∧
      ∀ p ∈ edge z, ∀ q ∈ edge z, p ≠ q → Disjoint (labels p) (labels q)) :
    ∃ V ⊆ U, (∀ p ∈ V, ∀ q ∈ V, p ≠ q → Disjoint (labels p) (labels q)) ∧
      ∃ F ⊆ A, (∀ z ∈ F, edge z ⊆ V) ∧ A.card ≤ 2 ^ (4 + 4 * D) * F.card := by
  have hsum : ∑ _W ∈ U.powerset, A.card
      ≤ ∑ W ∈ U.powerset,
          2 ^ (4 + 4 * D) * (A.filter (fun z => edge z ⊆ sel labels W)).card := by
    calc ∑ _W ∈ U.powerset, A.card = ∑ _z ∈ A, 2 ^ U.card := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_powerset, smul_eq_mul,
            smul_eq_mul, mul_comm]
      _ ≤ ∑ z ∈ A,
            2 ^ (4 + 4 * D) * (U.powerset.filter (fun W => edge z ⊆ sel labels W)).card :=
          Finset.sum_le_sum
            (fun z hz => count_le hD h2 (hE z hz).1 (hE z hz).2.1 (hE z hz).2.2)
      _ = 2 ^ (4 + 4 * D)
            * ∑ z ∈ A, (U.powerset.filter (fun W => edge z ⊆ sel labels W)).card :=
          (Finset.mul_sum _ _ _).symm
      _ = 2 ^ (4 + 4 * D)
            * ∑ W ∈ U.powerset, (A.filter (fun z => edge z ⊆ sel labels W)).card := by
          rw [swap_count]
      _ = ∑ W ∈ U.powerset,
            2 ^ (4 + 4 * D) * (A.filter (fun z => edge z ⊆ sel labels W)).card :=
          Finset.mul_sum _ _ _
  obtain ⟨W, hW, hle⟩ :=
    Finset.exists_le_of_sum_le ⟨∅, Finset.empty_mem_powerset U⟩ hsum
  refine ⟨sel labels W, (sel_subset labels W).trans (Finset.mem_powerset.mp hW),
    sel_free labels W, A.filter (fun z => edge z ⊆ sel labels W), Finset.filter_subset _ _,
    ?_, hle⟩
  intro z hz
  exact (Finset.mem_filter.mp hz).2

end OMA.S101rs

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R1.H1 := by
  intro X Y Z D U A labels edge hD h2 hE
  exact OMA.S101rs.main D U A labels edge hD h2 hE
