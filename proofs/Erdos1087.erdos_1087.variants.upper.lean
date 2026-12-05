import FormalConjectures.ErdosProblems.«1087»

/-! `O(n^(7/2))` upper bound on degenerate 4-point sets via Kővári–Sós–Turán on circles. -/

open Filter Asymptotics Finset Erdos1087
open scoped EuclideanGeometry

namespace OMA.E1087

private lemma two_circles (P : Finset ℝ²) {c₁ c₂ : ℝ²} (hc : c₁ ≠ c₂) (r₁ r₂ : ℝ) :
    #(P.filter fun p => dist p c₁ = r₁ ∧ dist p c₂ = r₂) ≤ 2 := by
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := two_lt_card.1 h
  simp only [mem_filter] at ha hb hc'
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
    hc hab ha.2.1 hb.2.1 hc'.2.1 ha.2.2 hb.2.2 hc'.2.2 with h1 | h1
  · exact hac h1.symm
  · exact hbc h1.symm

private lemma card_fp {α β : Type*} (Y : Finset β) (X : Finset α) (q : β → α → Prop)
    [∀ b a, Decidable (q b a)] :
    #((Y ×ˢ X).filter fun p => q p.1 p.2) = ∑ y ∈ Y, #(X.filter fun x => q y x) := by
  rw [card_filter, sum_product]; exact sum_congr rfl fun _ _ => (card_filter _ _).symm

private lemma kst {α β : Type*} [DecidableEq α] (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] (k : ℕ)
    (h : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → #(Y.filter fun y => R x y ∧ R x' y) ≤ k) :
    (∑ y ∈ Y, #(X.filter fun x => R x y)) ^ 2 ≤
      #Y * (∑ y ∈ Y, #(X.filter fun x => R x y) + #X * #X * k) := by
  refine sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_left _ ?_)
  have key : ∑ y ∈ Y, #(X.filter fun x => R x y) ^ 2 =
      ∑ x ∈ X, ∑ x' ∈ X, #(Y.filter fun y => R x y ∧ R x' y) := by
    simp only [card_filter, sq, sum_mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_; rw [sum_comm]
    exact sum_congr rfl fun x' _ => sum_congr rfl fun y _ => by
      by_cases h1 : R x y <;> by_cases h2 : R x' y <;> simp [h1, h2]
  have hswap : ∑ y ∈ Y, #(X.filter fun x => R x y) = ∑ x ∈ X, #(Y.filter fun y => R x y) := by
    simp only [card_filter]; rw [sum_comm]
  rw [key, hswap]
  calc _ ≤ ∑ x ∈ X, (#(Y.filter fun y => R x y) + #X * k) := sum_le_sum fun x hx => by
        rw [← add_sum_erase X _ hx]
        refine Nat.add_le_add (le_of_eq (by simp)) ?_
        calc _ ≤ ∑ _ ∈ X.erase x, k := sum_le_sum fun x' hx' => h x hx x' (mem_of_mem_erase hx') (ne_of_mem_erase hx').symm
          _ ≤ #X * k := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ card_erase_le
    _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_assoc]

private lemma quad_bound (a b c : ℕ) (hb : b ≤ c) (h : a ^ 2 ≤ b * (a + 2 * c)) : a ^ 2 ≤ 9 * b * c := by
  by_contra! hc
  have h1 : (3 * b) ^ 2 < a ^ 2 := by nlinarith
  have h2 : 3 * b < a := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h1
  nlinarith

private noncomputable def isoS (P : Finset ℝ²) : Finset ((ℝ² × ℝ²) × ℝ²) :=
  (((P ×ˢ P).filter fun yz => yz.1 ≠ yz.2) ×ˢ P).filter fun t => dist t.2 t.1.1 = dist t.2 t.1.2

private noncomputable def eqS (P : Finset ℝ²) : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) :=
  ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun t => dist t.2.1 t.2.2 = dist t.1.1 t.1.2

private lemma iso_bound (P : Finset ℝ²) : #(isoS P) ^ 2 ≤ 9 * #P ^ 5 := by
  classical
  have hle : #(isoS P) ^ 2 ≤ 9 * #P ^ 2 * #P ^ 3 := by
    refine quad_bound _ (#P ^ 2) (#P ^ 3)
      ((Nat.eq_zero_or_pos #P).elim (fun h => by simp [h]) fun h => Nat.pow_le_pow_right h (by norm_num)) ?_
    set Y := (P ×ˢ P).filter fun yz : ℝ² × ℝ² => yz.1 ≠ yz.2
    have hcard : #(isoS P) = ∑ yz ∈ Y, #(P.filter fun x => dist x yz.1 = dist x yz.2) :=
      card_fp Y P fun yz x => dist x yz.1 = dist x yz.2
    have hYc : #Y ≤ #P ^ 2 := by rw [sq, ← card_product]; exact card_filter_le _ _
    have hk := kst P Y (fun x yz => dist x yz.1 = dist x yz.2) (2 * #P) fun x _ x' _ hxx' => by
      calc _ ≤ #((P ×ˢ P).filter fun yz : ℝ² × ℝ² => dist yz.2 x = dist yz.1 x ∧ dist yz.2 x' = dist yz.1 x') :=
            card_le_card fun yz hyz => by
              simp only [Y, mem_filter] at hyz ⊢
              exact ⟨hyz.1.1, by rw [dist_comm yz.2, dist_comm yz.1]; exact hyz.2.1.symm,
                by rw [dist_comm yz.2, dist_comm yz.1]; exact hyz.2.2.symm⟩
        _ = ∑ y ∈ P, #(P.filter fun z => dist z x = dist y x ∧ dist z x' = dist y x') :=
            card_fp P P fun y z => dist z x = dist y x ∧ dist z x' = dist y x'
        _ ≤ ∑ _ ∈ P, 2 := sum_le_sum fun _ _ => two_circles P hxx' _ _
        _ = 2 * #P := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [hcard]
    exact (hk.trans (Nat.mul_le_mul_right _ hYc)).trans (le_of_eq (by ring))
  linarith [show 9 * #P ^ 2 * #P ^ 3 = 9 * #P ^ 5 by ring]

private lemma eq_bound (P : Finset ℝ²) : #(eqS P) ^ 2 ≤ 9 * #P ^ 7 := by
  classical
  have hm (d : ℝ) : #((P ×ˢ P).filter fun xy : ℝ² × ℝ² => dist xy.1 xy.2 = d) ^ 2 ≤ 9 * #P ^ 3 := by
    have hle : #((P ×ˢ P).filter fun xy : ℝ² × ℝ² => dist xy.1 xy.2 = d) ^ 2 ≤ 9 * #P * #P ^ 2 := by
      refine quad_bound _ #P (#P ^ 2)
        ((Nat.eq_zero_or_pos #P).elim (fun h => by simp [h]) fun _ => Nat.le_self_pow (by norm_num) _) ?_
      rw [card_fp P P fun y x => dist y x = d]
      exact (kst P P (fun x y => dist y x = d) 2 fun x _ x' _ hxx' => two_circles P hxx' d d).trans (le_of_eq (by ring))
    linarith [show 9 * #P * #P ^ 2 = 9 * #P ^ 3 by ring]
  rw [show #(eqS P) = ∑ zw ∈ P ×ˢ P, #((P ×ˢ P).filter fun xy : ℝ² × ℝ² => dist xy.1 xy.2 = dist zw.1 zw.2) from
    card_fp (P ×ˢ P) (P ×ˢ P) fun zw xy => dist xy.1 xy.2 = dist zw.1 zw.2]
  refine sq_sum_le_card_mul_sum_sq.trans ((Nat.mul_le_mul_left _ (sum_le_sum fun _ _ => hm _)).trans ?_)
  exact le_of_eq (by rw [Finset.sum_const, smul_eq_mul, Finset.card_product]; dsimp; ring)

private lemma eq_insert4 {S : Finset ℝ²} (hS : #S = 4) {x y z w : ℝ²} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (hw : w ∈ S) (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z)
    (hyw : y ≠ w) (hzw : z ≠ w) : ({x, y, z, w} : Finset ℝ²) = S := by
  classical
  refine eq_of_subset_of_card_le (fun p hp => by
    simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) ?_
  rw [hS, card_insert_of_notMem (by simp [hxy, hxz, hxw]), card_insert_of_notMem (by simp [hyz, hyw]), card_pair hzw]

private lemma degenerate_sq (P : Finset ℝ²) : degenerateCount P ^ 2 ≤ 36 * #P ^ 7 := by
  classical
  let g1 : ((ℝ² × ℝ²) × ℝ²) × ℝ² → Finset ℝ² := fun t => {t.1.2, t.1.1.1, t.1.1.2, t.2}
  let g2 : (ℝ² × ℝ²) × (ℝ² × ℝ²) → Finset ℝ² := fun t => {t.2.1, t.2.2, t.1.1, t.1.2}
  have hsub : (P.powersetCard 4).filter HasRepeatedDistance ⊆ ((isoS P ×ˢ P).image g1) ∪ ((eqS P).image g2) := fun S hS => by
    obtain ⟨h1, hrep⟩ := mem_filter.1 hS
    obtain ⟨hSP, hS4⟩ := mem_powersetCard.1 h1
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, hdist⟩ :
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, a ≠ b ∧ c ≠ d ∧ s(a, b) ≠ s(c, d) ∧ dist a b = dist c d := by
      by_contra! hcon
      refine lt_irrefl (S.card.choose 2) (lt_of_le_of_lt ?_ hrep)
      rw [← Sym2.card_image_offDiag]; unfold distinctDistances distanceSet
      refine card_le_card_of_injOn (Sym2.lift ⟨dist, dist_comm⟩) (fun e he => by
        simp only [coe_image, Set.mem_image, mem_coe] at he ⊢
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := he; exact ⟨(u, v), huv, rfl⟩) (fun e₁ he₁ e₂ he₂ heq => by
        simp only [coe_image, Set.mem_image, mem_coe] at he₁ he₂
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := he₁; obtain ⟨⟨w, z⟩, hwz, rfl⟩ := he₂
        simp only [mem_offDiag] at huv hwz
        by_contra hne; exact hcon u huv.1 v huv.2.1 w hwz.1 z hwz.2.1 huv.2.2 hwz.2.2 hne heq)
    have hiso : ∀ x y z, x ∈ S → y ∈ S → z ∈ S → y ≠ z → dist x y = dist x z →
        S ∈ ((isoS P ×ˢ P).image g1) ∪ ((eqS P).image g2) := fun x y z hx hy hz hyz hxyz => by
      have hxy : x ≠ y := fun h => by subst h; rw [dist_self] at hxyz; exact hyz (dist_eq_zero.1 hxyz.symm)
      have hxz : x ≠ z := fun h => by subst h; rw [dist_self] at hxyz; exact hyz (dist_eq_zero.1 hxyz).symm
      obtain ⟨w, hwS, hw⟩ := exists_mem_notMem_of_card_lt_card (show #({x, y, z} : Finset ℝ²) < #S by
        rw [hS4]; exact card_le_three.trans_lt (by norm_num))
      simp only [mem_insert, mem_singleton, not_or] at hw
      refine mem_union_left _ (mem_image.2 ⟨(((y, z), x), w), ?_,
        eq_insert4 hS4 hx hy hz hwS hxy hxz (Ne.symm hw.1) hyz (Ne.symm hw.2.1) (Ne.symm hw.2.2)⟩)
      simp [isoS, hSP hx, hSP hy, hSP hz, hSP hwS, hyz, hxyz]
    by_cases hac : a = c
    · subst hac; exact hiso a b d ha hb hd (fun h => by subst h; exact hne rfl) hdist
    by_cases had : a = d
    · subst had; exact hiso a b c ha hb hc (fun h => by subst h; exact hne Sym2.eq_swap) (by rw [hdist, dist_comm])
    by_cases hbc : b = c
    · subst hbc; exact hiso b a d hb ha hd had (by rw [dist_comm, hdist])
    by_cases hbd : b = d
    · subst hbd; exact hiso b a c hb ha hc hac (by rw [dist_comm, hdist, dist_comm])
    exact mem_union_right _ (mem_image.2 ⟨((c, d), (a, b)), by simp [eqS, hSP ha, hSP hb, hSP hc, hSP hd, hdist],
      eq_insert4 hS4 ha hb hc hd hab hac had hbc hbd hcd⟩)
  have h1 : degenerateCount P ≤ #(isoS P) * #P + #(eqS P) :=
    ((card_le_card hsub).trans (card_union_le _ _)).trans
      ((Nat.add_le_add card_image_le card_image_le).trans (by rw [card_product]))
  have h2 := iso_bound P; have h3 := eq_bound P
  have h4 : (#(isoS P) * #P) ^ 2 ≤ 9 * #P ^ 7 := by
    calc _ = #(isoS P) ^ 2 * #P ^ 2 := by ring
      _ ≤ 9 * #P ^ 5 * #P ^ 2 := Nat.mul_le_mul_right _ h2
      _ = _ := by ring
  have h5 : degenerateCount P ^ 2 ≤ (#(isoS P) * #P + #(eqS P)) ^ 2 := Nat.pow_le_pow_left h1 2
  have h6 : (#(isoS P) * #P + #(eqS P)) ^ 2 ≤ 2 * ((#(isoS P) * #P) ^ 2 + #(eqS P) ^ 2) := by
    zify; nlinarith [sq_nonneg ((#(isoS P) : ℤ) * (#P : ℤ) - #(eqS P))]
  omega

end OMA.E1087

open OMA.E1087 in
theorem OMA.solution : type_of% @Erdos1087.erdos_1087.variants.upper := by
  refine IsBigO.of_bound 6 (Eventually.of_forall fun n => ?_)
  have hfs : f n ≤ Nat.sqrt (36 * n ^ 7) := csSup_le' <| by
    rintro m ⟨P, hP, rfl⟩; exact Nat.le_sqrt'.2 (hP ▸ degenerate_sq P)
  have hf : f n ^ 2 ≤ 36 * n ^ 7 := (Nat.pow_le_pow_left hfs 2).trans (Nat.sqrt_le' _)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpow : ((n : ℝ) ^ (7 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 7 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn]; norm_num
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Real.rpow_nonneg hn _)]
  refine (pow_le_pow_iff_left₀ (n := 2) (Nat.cast_nonneg _) (by positivity) (by norm_num)).1 ?_
  rw [mul_pow, hpow]; exact_mod_cast (by norm_num [hf] : f n ^ 2 ≤ 36 * n ^ 7)
