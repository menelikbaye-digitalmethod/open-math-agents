import OMAStatements.S_mo_138313

open OMA.S_mo_138313 Finset

private theorem stopped {N n : ℕ} (hn : 0 < n) (S : Finset ℕ) :
    redFirst N n S ↔ n ≤ (S ∩ range (min N (2*n-1))).card := by
  let w := min N (2*n-1)
  have hw : (range w \ S).card + (S ∩ range w).card = w := by
    simpa [inter_comm] using card_sdiff_add_card_inter (range w) S
  constructor
  · rintro ⟨m, hm, hr, hb⟩
    by_cases h : m ≤ w
    · exact hr.trans (card_le_card (fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, range_mono h (mem_inter.mp hx).2⟩))
    · have hblack : (range w \ S).card ≤ (range m \ S).card :=
        card_le_card (sdiff_subset_sdiff (range_mono (by omega)) (Subset.rfl))
      change n ≤ (S ∩ range w).card
      dsimp [w] at *
      omega
  · intro h
    exact ⟨w, min_le_left .., h, by dsimp [w] at *; omega⟩

private theorem fiber {U P : Finset ℕ} (hP : P ⊆ U) {R j : ℕ} (hj : j ≤ R) :
    ((U.powersetCard R).filter fun S => (S ∩ P).card = j).card =
      P.card.choose j * (U.card - P.card).choose (R-j) := by
  classical
  let L := P.powersetCard j
  let T := (U \ P).powersetCard (R-j)
  have hset {a b : Finset ℕ} (ha : a ∈ L) (hb : b ∈ T) :
      a ⊆ P ∧ b ⊆ U \ P ∧ a.card = j ∧ b.card = R-j :=
    ⟨(mem_powersetCard.mp ha).1, (mem_powersetCard.mp hb).1,
      (mem_powersetCard.mp ha).2, (mem_powersetCard.mp hb).2⟩
  have rebuild {a b : Finset ℕ} (ha : a ∈ L) (hb : b ∈ T) :
      (a ∪ b) ∩ P = a ∧ (a ∪ b) \ P = b ∧ Disjoint a b := by
    obtain ⟨has,hbs,_,_⟩ := hset ha hb
    have no (x : ℕ) (hx : x ∈ b) : x ∉ P := (mem_sdiff.mp (hbs hx)).2
    refine ⟨?_, ?_, ?_⟩
    · ext x; simp only [mem_inter, mem_union]; grind
    · ext x; simp only [mem_sdiff, mem_union]; grind
    · exact disjoint_left.mpr fun _ hx hy => no _ hy (has hx)
  calc
    _ = (L ×ˢ T).card := by
      apply card_nbij' (fun S => (S ∩ P, S \ P)) (fun ab => ab.1 ∪ ab.2)
      · intro S hS
        obtain ⟨hS, he⟩ := mem_filter.mp hS
        obtain ⟨hSU, hc⟩ := mem_powersetCard.mp hS
        apply mem_product.mpr
        refine ⟨mem_powersetCard.mpr ⟨inter_subset_right, he⟩,
          mem_powersetCard.mpr ⟨sdiff_subset_sdiff hSU Subset.rfl, ?_⟩⟩
        change (S \ P).card = R-j
        have := card_sdiff_add_card_inter S P
        omega
      · rintro ⟨a,b⟩ hab
        obtain ⟨ha,hb⟩ := mem_product.mp hab
        obtain ⟨has,hbs,hca,hcb⟩ := hset ha hb
        obtain ⟨he,_,hd⟩ := rebuild ha hb
        exact mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨union_subset (has.trans hP) (hbs.trans sdiff_subset),
            by rw [card_union_of_disjoint hd, hca, hcb]; omega⟩, he ▸ hca⟩
      · intro S _
        simpa [union_comm] using sdiff_union_inter S P
      · rintro ⟨a,b⟩ hab
        obtain ⟨ha,hb⟩ := mem_product.mp hab
        exact Prod.ext (rebuild ha hb).1 (rebuild ha hb).2.1
    _ = _ := by simp [L, T, card_sdiff_of_subset hP]

theorem OMA.solution : type_of% @OMA.S_mo_138313.main := by
  classical
  intro R B n hn
  dsimp only
  let N := R+B
  let w := min N (2*n-1)
  let U := range N
  let P := range w
  have hP : P ⊆ U := range_mono (min_le_left ..)
  have hj (S : Finset ℕ) (hS : S ∈ U.powersetCard R) :
      redFirst N n S ↔ (S ∩ P).card ∈ Icc n (min w R) := by
    rw [stopped hn, mem_Icc]
    have hL := card_le_card (inter_subset_left (s₁:=S) (s₂:=P))
    have hR := card_le_card (inter_subset_right (s₁:=S) (s₂:=P))
    have hs := (mem_powersetCard.mp hS).2
    have hpc : P.card = w := card_range _
    change n ≤ (S ∩ P).card ↔ _
    omega
  unfold probability
  change (((U.powersetCard R).filter (redFirst N n)).card : ℚ) / _ = _
  congr 1
  · congr 1
    calc
      _ = ((U.powersetCard R).filter fun S => (S ∩ P).card ∈ Icc n (min w R)).card :=
        congrArg card (filter_congr fun S hS => hj S hS)
      _ = _ := by
        rw [← sum_card_fiberwise_eq_card_filter (U.powersetCard R) (Icc n (min w R))
          (fun S => (S ∩ P).card)]
        apply sum_congr rfl
        intro j h
        have hjR := (mem_Icc.mp h).2.trans (min_le_right w R)
        simpa [U, P, N, w] using fiber (R:=R) (j:=j) hP hjR
  · simp
