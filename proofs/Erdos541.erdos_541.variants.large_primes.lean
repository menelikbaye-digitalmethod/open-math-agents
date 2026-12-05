import FormalConjectures.ErdosProblems.«541»

open Finset Pointwise

variable {p : ℕ} [hp : Fact p.Prime] (f : Fin p → ZMod p)

def e541S (W : Finset (Fin p)) (k : ℕ) : Finset (ZMod p) :=
  {x | ∃ I ⊆ W, #I ≤ k ∧ ∑ i ∈ I, f i = x}

theorem e541P (k : ℕ) : ∀ W : Finset (Fin p), (∀ i ∈ W, f i ≠ 0) → (∀ y, #{i ∈ W | f i = y} ≤ k) →
    min p (#W + 1) ≤ #(e541S f W k) ∧
    (p ≤ #W → ∃ I ⊆ W, I.Nonempty ∧ #I ≤ k ∧ ∑ i ∈ I, f i = 0) := by
  induction k with
  | zero =>
    intro W _ h
    have : W = ∅ := eq_empty_of_forall_notMem fun i hi =>
      filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.le_zero.1 (h (f i)))) hi rfl
    subst this
    exact ⟨(min_le_right _ _).trans (card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, ∅, by simp⟩⟩),
      fun h => absurd h (by simp [hp.out.ne_zero])⟩
  | succ k ih =>
    intro W h0 h
    obtain ⟨A, hA, hi, hAW⟩ := exists_subset_injOn_image_eq_of_surjOn (W : Set (Fin p))
      (W.image f) (by rw [coe_image]; exact Set.surjOn_image f _)
    have hA : A ⊆ W := by exact_mod_cast hA
    have h' : ∀ y, #{i ∈ W \ A | f i = y} ≤ k := fun y => by
      by_cases hy : y ∈ A.image f
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
        have := card_le_card (show {i ∈ W \ A | f i = f j} ⊆ {i ∈ W | f i = f j}.erase j from
          fun i hi => by
            simp only [mem_filter, mem_sdiff, mem_erase] at hi ⊢
            exact ⟨fun e => hi.1.2 (e ▸ hj), hi.1.1, hi.2⟩)
        rw [card_erase_of_mem (by simp [hA hj])] at this
        have := h (f j); omega
      · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun i hi e =>
          hy (hAW ▸ mem_image.2 ⟨i, (mem_sdiff.1 hi).1, e⟩))]; omega
    have h1 := (ih (W \ A) (fun i hi => h0 i (mem_sdiff.1 hi).1) h').1
    have hc : #(A.image f) = #A := card_image_of_injOn hi
    have hW : #(W \ A) = #W - #A := card_sdiff_of_subset hA
    have hle := card_le_card hA
    have hcW : #(W.image f) = #A := hAW ▸ hc
    have hS : (e541S f (W \ A) k).Nonempty := ⟨0, mem_filter.2 ⟨mem_univ _, ∅, by simp⟩⟩
    have ins : ∀ j ∈ A, ∀ I ⊆ W \ A, #I ≤ k → insert j I ⊆ W ∧ (insert j I).Nonempty ∧ #(insert j I) ≤ k + 1 ∧
         ∑ i ∈ insert j I, f i = f j + ∑ i ∈ I, f i :=
      fun j hj I hI hk => by
        have hjI : j ∉ I := fun h => (mem_sdiff.1 (hI h)).2 hj
        exact ⟨insert_subset (hA hj) (hI.trans sdiff_subset), insert_nonempty _ _,
          by rw [card_insert_of_notMem hjI]; omega, sum_insert hjI⟩
    refine ⟨le_trans ?_ (card_le_card (s := insert 0 (A.image f) +
      e541S f (W \ A) k) fun x hx => ?_), fun hpW => ?_⟩
    · have := ZMod.cauchy_davenport hp.out (insert_nonempty 0 (A.image f)) hS
      rw [card_insert_of_notMem (by simp; exact fun i hi => h0 i (hA hi)), hc] at this
      omega
    · obtain ⟨b, hb, s, hs, rfl⟩ := mem_add.1 hx
      obtain ⟨I, hI, hk, rfl⟩ := (mem_filter.1 hs).2
      rcases mem_insert.1 hb with rfl | hb
      · exact mem_filter.2 ⟨mem_univ _, I, hI.trans sdiff_subset, by omega, by simp⟩
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hb
        obtain ⟨a1, -, a3, a4⟩ := ins j hj I hI hk
        exact mem_filter.2 ⟨mem_univ _, _, a1, a3, a4⟩
    · have hAne : (A.image f).Nonempty := card_pos.1 (by
        have := card_pos.2 ((card_pos.1 (by have := hp.out.pos; omega : 0 < #W)).image f); omega)
      have := ZMod.cauchy_davenport hp.out hAne hS
      have := hAne.card_pos
      have hu := card_le_univ (A.image f + e541S f (W \ A) k)
      rw [ZMod.card] at hu
      have := eq_univ_of_card _ (by rw [ZMod.card]; omega : #(A.image f +
        e541S f (W \ A) k) = Fintype.card (ZMod p))
      obtain ⟨b, hb, s, hs, e⟩ := mem_add.1 (this ▸ mem_univ (0 : ZMod p))
      obtain ⟨I, hI, hk, rfl⟩ := (mem_filter.1 hs).2
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hb
      obtain ⟨a1, a2, a3, a4⟩ := ins j hj I hI hk
      exact ⟨_, a1, a2, a3, a4.trans e⟩

theorem e541E {r : ℕ} (H : ∀ S : Finset (Fin p), S ≠ ∅ → ∑ i ∈ S, f i = 0 → #S = r) (i₀ : Fin p)
    (k : ℕ) (hk : k + r < p) (h0 : ∀ i ≠ i₀, f i ≠ 0)
    (h : ∀ y, #{i ∈ univ.erase i₀ | f i = y} ≤ k) : False := by
  have h1 := (e541P f k (univ.erase i₀) (fun i hi => h0 i (ne_of_mem_erase hi)) h).1
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1
  have hu := card_le_univ (e541S f (univ.erase i₀) k)
  rw [ZMod.card] at hu
  have := eq_univ_of_card _ (by rw [ZMod.card]; omega : #(e541S f (univ.erase i₀) k) =
    Fintype.card (ZMod p))
  obtain ⟨I, hI, hIk, e⟩ := (mem_filter.1 (this ▸ mem_univ (∑ i, f i))).2
  have := H Iᶜ (ne_empty_of_mem (mem_compl.2 fun h => (mem_erase.1 (hI h)).1 rfl))
    (by have := sum_compl_add_sum I f; rw [e] at this; simpa using this)
  rw [card_compl, Fintype.card_fin] at this; omega

theorem e541M1 {r : ℕ} (H : ∀ S : Finset (Fin p), S ≠ ∅ → ∑ i ∈ S, f i = 0 → #S = r)
    (h0 : ∀ i, f i ≠ 0) (hm : ∀ y, #{j | f j = y} ≤ #{j | f j = 1}) :
    ∃ q, ∀ i, f i = 1 ∨ f i = q := by
  have p2 := hp.out.two_le
  have po := hp.out.eq_two_or_odd
  obtain ⟨I, -, hI, hIk, hI0⟩ := (e541P f _ univ (fun i _ => h0 i) hm).2 (by simp)
  have hr := H I hI.ne_empty hI0
  have r1 : r ≠ 1 := fun e => by
    obtain ⟨a, rfl⟩ := card_eq_one.1 (hr.trans e)
    exact h0 a (by simpa using hI0)
  have r0 := hI.card_pos
  set F : Finset (Fin p) := {j | f j = 1} with hF
  have hl : p + 1 ≤ #F + r := by
    by_contra hc
    obtain ⟨i₀, hi₀⟩ : F.Nonempty := card_pos.1 (by omega)
    refine e541E f H i₀ (p - r - 1) (by omega) (fun i _ => h0 i) fun y => ?_
    by_cases hy : y = 1
    · have := card_le_card (show {i ∈ univ.erase i₀ | f i = y} ⊆ F.erase i₀ from
        fun i hi => by simp_all [F])
      rw [card_erase_of_mem hi₀] at this; omega
    · have h1 := card_le_card (show {i ∈ univ.erase i₀ | f i = y} ⊆ ({j | f j = y} : Finset (Fin p)) from
        filter_subset_filter _ (subset_univ _))
      have h2 := hm y
      have h3 := card_le_univ (({j | f j = y} : Finset (Fin p)) ∪ F)
      rw [card_union_of_disjoint (disjoint_filter.2 fun j _ e1 e2 => hy (e1.symm.trans e2)),
        Fintype.card_fin, ← hF] at h3
      omega
  set v : Fin p → ℕ := fun i => (f i).val with hv
  have vc : ∀ i, ((v i : ℕ) : ZMod p) = f i := fun i => ZMod.natCast_zmod_val _
  have v0 : ∀ i, f i ≠ 1 → 2 ≤ v i := fun i hi => by
    have a := vc i
    have b : v i ≠ 0 := fun e => h0 i (by simpa [e] using a.symm)
    have c : v i ≠ 1 := fun e => hi (by simpa [e] using a.symm)
    omega
  have key : ∀ U : Finset (Fin p), (∀ i ∈ U, f i ≠ 1) → U.Nonempty → p ≤ #F + ∑ i ∈ U, v i →
      ∑ i ∈ U, v i ≤ p → ∑ i ∈ U, v i + r = #U + p := fun U hU hne h1 h2 => by
    obtain ⟨J, hJF, hJc⟩ := exists_subset_card_eq (n := p - ∑ i ∈ U, v i) (s := F) (by omega)
    have hd : Disjoint U J := disjoint_left.2 fun i hi hj => hU i hi (mem_filter.1 (hJF hj)).2
    have := H (U ∪ J) (by simpa using fun h => (hne.ne_empty h).elim) (by
      rw [sum_union hd, sum_congr rfl fun i hi => (mem_filter.1 (hJF hi)).2,
        ← sum_congr rfl fun i _ => vc i, ← Nat.cast_sum]
      simp only [sum_const, nsmul_eq_mul, mul_one, hJc]
      rw [← Nat.cast_add, Nat.add_sub_cancel' h2, ZMod.natCast_self])
    rw [card_union_of_disjoint hd] at this; omega
  have hT : #F + #({j | ¬f j = 1} : Finset (Fin p)) = p := by
    simpa using card_filter_add_card_filter_not (s := (univ : Finset (Fin p))) (fun j => f j = 1)
  by_cases hs : ∃ i₁, f i₁ ≠ 1 ∧ p ≤ #F + v i₁
  · obtain ⟨i₁, h1, h2⟩ := hs
    have A : ∀ i, f i ≠ 1 → p ≤ #F + v i → v i + r = 1 + p := fun i hi h => by
      have := key {i} (by simpa using hi) (by simp) (by simpa using h)
        (by simpa using (ZMod.val_lt (f i)).le)
      simpa using this
    refine ⟨((p + 1 - r : ℕ) : ZMod p), fun i => or_iff_not_imp_left.2 fun hi => ?_⟩
    have : v i + r = 1 + p := by
      by_cases h : p ≤ #F + v i
      · exact A i hi h
      · have hne : i₁ ≠ i := fun e => h (e ▸ h2)
        have a1 := A i₁ h1 h2
        by_cases h3 : v i₁ + v i ≤ p
        · have := key {i₁, i} (by simp [h1, hi]) (by simp) (by rw [sum_pair hne]; omega)
            (by rw [sum_pair hne]; exact h3)
          rw [sum_pair hne, card_pair hne] at this
          have := v0 i hi; omega
        · omega
    rw [← vc i]; congr 1; omega
  · push Not at hs
    refine ⟨0, fun i => Or.inl (by_contra fun hi => ?_)⟩
    set T : Finset (Fin p) := {j | ¬f j = 1} with hTd
    have mT : ∀ j, j ∈ T ↔ f j ≠ 1 := fun j => by simp [T]
    obtain ⟨i₀, hi₀, hmx⟩ := exists_max_image T v ⟨i, (mT i).2 hi⟩
    obtain ⟨V, hV, hVm⟩ := exists_max_image
      (T.powerset.filter fun V => i₀ ∈ V ∧ #F + ∑ j ∈ V, v j < p) card
      ⟨{i₀}, by simpa using ⟨hi₀, hs i₀ ((mT _).1 hi₀)⟩⟩
    simp only [mem_filter, mem_powerset] at hV hVm
    obtain ⟨hVT, hiV, hVs⟩ := hV
    have t2 : ∀ W ⊆ T, 2 * #W ≤ ∑ j ∈ W, v j := fun W hW => by
      simpa [mul_comm] using card_nsmul_le_sum W v 2 fun j hj => v0 j ((mT j).1 (hW hj))
    have b1 := t2 V hVT
    have b0 := v0 i₀ ((mT _).1 hi₀)
    have b2 := sum_le_sum_of_subset (f := v) (singleton_subset_iff.2 hiV)
    rw [sum_singleton] at b2
    obtain ⟨i₁, hi₁, hi₁V⟩ := exists_mem_notMem_of_card_lt_card (by omega : #V < #T)
    have c1 : p ≤ #F + ∑ j ∈ insert i₁ V, v j := by
      by_contra hc
      have := hVm (insert i₁ V) ⟨insert_subset hi₁ hVT, mem_insert_of_mem hiV, by omega⟩
      rw [card_insert_of_notMem hi₁V] at this; omega
    have c2 := hs i₁ ((mT _).1 hi₁)
    have c3 := key (insert i₁ V) (fun j hj => (mT j).1 (insert_subset hi₁ hVT hj))
      (insert_nonempty _ _) c1 (by rw [sum_insert hi₁V]; omega)
    rw [sum_insert hi₁V] at c1 c3
    rw [card_insert_of_notMem hi₁V] at c3
    obtain ⟨i₂, hi₂, hi₂U⟩ := exists_mem_notMem_of_card_lt_card
      (by rw [card_insert_of_notMem hi₁V]; omega : #(insert i₁ V) < #T)
    have d0 := v0 i₂ ((mT _).1 hi₂)
    have d1 := hmx i₂ hi₂
    have d2 := add_sum_erase V v hiV
    have d3 := t2 (V.erase i₀) ((erase_subset _ _).trans hVT)
    rw [card_erase_of_mem hiV] at d3
    have d4 : p < v i₂ + (v i₁ + ∑ j ∈ V, v j) := by
      by_contra hc
      have := key (insert i₂ (insert i₁ V))
        (fun j hj => (mT j).1 (insert_subset hi₂ (insert_subset hi₁ hVT) hj))
        (insert_nonempty _ _) (by rw [sum_insert hi₂U, sum_insert hi₁V]; omega)
        (by rw [sum_insert hi₂U, sum_insert hi₁V]; omega)
      rw [sum_insert hi₂U, sum_insert hi₁V, card_insert_of_notMem hi₂U,
        card_insert_of_notMem hi₁V] at this
      omega
    have := hI.card_pos
    have : 0 < #V := card_pos.2 ⟨i₀, hiV⟩
    omega

theorem e541M {r : ℕ} (H : ∀ S : Finset (Fin p), S ≠ ∅ → ∑ i ∈ S, f i = 0 → #S = r) :
    ∃ x y, ∀ i, f i = x ∨ f i = y := by
  have p2 := hp.out.two_le
  by_cases hz : ∃ z, f z = 0
  · obtain ⟨z, hz⟩ := hz
    obtain rfl : 1 = r := H {z} (by simp) (by simpa)
    have h0 : ∀ i ≠ z, f i ≠ 0 := fun i hi e => by
      have := H {i, z} (by simp) (by simp [sum_pair hi, e, hz])
      rw [card_pair hi] at this; omega
    by_contra hc; push Not at hc
    refine e541E f H z (p - 2) (by omega) h0 fun y => ?_
    obtain ⟨i, hi0, hiy⟩ := hc 0 y
    have := card_le_card (show {j ∈ univ.erase z | f j = y} ⊆ (univ.erase z).erase i from
      fun j hj => by
        simp at hj ⊢; exact ⟨fun e => hiy (e ▸ hj.2), hj.1⟩)
    rw [card_erase_of_mem (by simp; exact fun e => hi0 (e ▸ hz)),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    omega
  · push Not at hz
    obtain ⟨c, -, hc⟩ := exists_max_image (univ : Finset (ZMod p)) (fun y => #{j | f j = y})
      ⟨0, mem_univ _⟩
    have c0 : c ≠ 0 := fun e => by
      have := hc (f ⟨0, hp.out.pos⟩) (mem_univ _)
      rw [e, card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ => hz j)] at this
      exact filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.le_zero.1 this)) (mem_univ _) rfl
    obtain ⟨q, hq⟩ := e541M1 (fun i => c⁻¹ * f i) (r := r)
      (fun S hS h => H S hS (by rw [← mul_sum] at h; simpa [c0] using h))
      (fun i => mul_ne_zero (inv_ne_zero c0) (hz i)) (fun y => by
        simpa [inv_mul_eq_iff_eq_mul₀ c0] using hc (c * y) (mem_univ _))
    exact ⟨c, c * q, fun i => (hq i).imp (fun h => by simpa using (inv_mul_eq_iff_eq_mul₀ c0).1 h)
      (inv_mul_eq_iff_eq_mul₀ c0).1⟩

theorem OMA.solution : type_of% @Erdos541.erdos_541.variants.large_primes :=
  Filter.Eventually.of_forall fun p hp a ⟨r, hr⟩ => by
    have := Fact.mk hp
    obtain ⟨x, y, h⟩ := e541M a hr
    exact (Set.ncard_le_ncard (Set.range_subset_iff.2 fun i => by simpa using h i)
      (Set.toFinite {x, y})).trans ((Set.ncard_insert_le x {y}).trans (by simp))
