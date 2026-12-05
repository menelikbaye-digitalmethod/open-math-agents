import OMAStatements.S_oeis_a397501

/-! Counting odd Pascal-row partitions by splitting each balanced block against
its reflection. The equality criterion records exactly when both lower bounds are tight. -/

namespace OMA.R_oeis_a397501_R1
open Finset OMA.S_oeis_a397501
open Classical

/-- No sum on a left half-row has three different subset representations. -/
def H1 : Prop := ∀ m σ : ℕ, (((Finset.range (m+1)).powerset).filter
    (fun S => ssum (2*m+1) S = σ)).card ≤ 2

/-- A partition of an odd row into blocks of power-of-two weight has at most two blocks. -/
def H2 : Prop := ∀ (m : ℕ) (P : Finpartition (Finset.range (2*m+1+1))),
    (∀ p ∈ P.parts, ∃ e : ℕ, ssum (2*m+1) p = 2^e) → P.parts.card ≤ 2

set_option maxHeartbeats 1600000 in
theorem row_criterion (m : ℕ) :
    a (2*m+1) = 2^m + 1 + A397551 (2*m+1) ↔
    (∀ σ : ℕ, (((range (m+1)).powerset).filter
       (fun S => ssum (2*m+1) S = σ)).card ≤ 2) ∧
    (∀ P : Finpartition (range (2*m+1+1)),
       (∀ p ∈ P.parts, ∃ e : ℕ, ssum (2*m+1) p = 2^e) → P.parts.card ≤ 2) := by
  classical
  let row (n : ℕ) := range (n+1)
  let half (m : ℕ) := range (m+1)
  let fiber (m σ : ℕ) := (half m).powerset.filter (fun S => ssum (2*m+1) S = σ)
  let values (m : ℕ) := (half m).powerset.image (ssum (2*m+1))
  let pairs (m : ℕ) := ((half m).powerset ×ˢ (half m).powerset).filter
    (fun p => ssum (2*m+1) p.1 = ssum (2*m+1) p.2)

  have pairs_card (m : ℕ) : (pairs m).card = ∑ σ ∈ values m, (fiber m σ).card ^ 2 := by
    classical
    have maps : ∀ p ∈ pairs m, ssum (2*m+1) p.1 ∈ values m := by
      intro p hp
      exact mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1
    rw [card_eq_sum_card_fiberwise maps]
    apply sum_congr rfl
    intro σ _
    have h : (pairs m).filter (fun p => ssum (2*m+1) p.1 = σ) =
        fiber m σ ×ˢ fiber m σ := by
      ext p
      simp only [pairs, fiber, mem_filter, mem_product]
      grind
    rw [h, card_product, sq]

  let minimumCount (c : ℕ) : ℕ := c + 2 * (if 2 ≤ c then 1 else 0)

  have minimum_le (c : ℕ) : minimumCount c ≤ c^2 := by
    unfold minimumCount
    split_ifs with h
    · nlinarith [Nat.mul_le_mul_right c h]
    · interval_cases c <;> decide

  have minimum_eq (c : ℕ) : minimumCount c = c^2 ↔ c ≤ 2 := by
    by_cases h : c ≤ 2
    · interval_cases c <;> decide
    · have hc : 3 ≤ c := by omega
      simp [minimumCount, show 2 ≤ c by omega, h]
      nlinarith [Nat.mul_le_mul_right c hc]

  have multiplicity_bound (m : ℕ) :
      2^(m+1) + 2 * A397551 (2*m+1) ≤ (pairs m).card ∧
      (2^(m+1) + 2 * A397551 (2*m+1) = (pairs m).card ↔
         ∀ σ ∈ values m, (fiber m σ).card ≤ 2) := by
    classical
    have hc : (half m).powerset.card = ∑ σ ∈ values m, (fiber m σ).card :=
      card_eq_sum_card_image _ _
    have hm : (2*m+1-1)/2 = m := by omega
    have hs : ∑ σ ∈ values m, minimumCount (fiber m σ).card =
        2^(m+1) + 2 * A397551 (2*m+1) := by
      have hc' : 2^(m+1) = ∑ σ ∈ values m, (fiber m σ).card := by
        simpa only [card_powerset, half, card_range] using hc
      have ha : A397551 (2*m+1) = ∑ σ ∈ values m, (if 2 ≤ (fiber m σ).card then 1 else 0) := by
        simp only [A397551, hm, values, fiber, half, card_filter]
      simp only [minimumCount, sum_add_distrib, ← mul_sum, ← hc', ← ha]
    rw [← hs, pairs_card]
    exact ⟨sum_le_sum fun _ _ => minimum_le _, (sum_eq_sum_iff_of_le
      (fun (σ : ℕ) (_ : σ ∈ values m) => minimum_le (fiber m σ).card)).trans
      (by simp only [minimum_eq])⟩




  let balanced (m : ℕ) := (row (2*m+1)).powerset.filter (fun S => ssum (2*m+1) S = 4^m)
  let reflect (m : ℕ) (S : Finset ℕ) := S.image (fun i => 2*m+1-i)
  let encode (m : ℕ) (p : Finset ℕ × Finset ℕ) :=
    p.1 ∪ reflect m (half m \ p.2)
  let decode (m : ℕ) (A : Finset ℕ) :=
    (A ∩ half m, (half m).filter (fun i => 2*m+1-i ∉ A))

  have mem_reflect {m i : ℕ} {S : Finset ℕ} (hS : S ⊆ half m) :
      i ∈ reflect m S ↔ i ≤ 2*m+1 ∧ 2*m+1-i ∈ S := by
    constructor
    · rintro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have := mem_range.mp (hS hj)
      exact ⟨by omega, by rwa [show 2*m+1-(2*m+1-j)=j by omega]⟩
    · rintro ⟨hi,h⟩
      exact mem_image.mpr ⟨_,h,by omega⟩

  have decode_encode {m : ℕ} {p : Finset ℕ × Finset ℕ}
      (hS : p.1 ⊆ half m) (hT : p.2 ⊆ half m) : decode m (encode m p) = p := by
    have ht : half m \ p.2 ⊆ half m := sdiff_subset
    apply Prod.ext <;> ext i
    · simp only [decode, encode, mem_inter, mem_union, mem_reflect ht, mem_sdiff, mem_range, half]
      constructor
      · rintro ⟨h,hi⟩
        rcases h with h|h
        · exact h
        · omega
      · intro hi
        exact ⟨Or.inl hi, mem_range.mp (hS hi)⟩
    · simp only [decode, encode, mem_filter, mem_range, half, mem_union, mem_reflect ht, mem_sdiff]
      constructor
      · rintro ⟨hi,h⟩
        by_contra he
        apply h
        right
        have hflip : 2*m+1-(2*m+1-i)=i := by omega
        rw [hflip]
        exact ⟨by omega,hi,he⟩
      · intro hi
        have hi' := mem_range.mp (hT hi)
        refine ⟨hi', ?_⟩
        rintro (h|⟨_,_,h⟩)
        · have := mem_range.mp (hS h)
          omega
        · rw [show 2*m+1-(2*m+1-i)=i by omega] at h
          exact h hi

  have encode_decode {m : ℕ} {A : Finset ℕ} (hA : A ⊆ row (2*m+1)) :
      encode m (decode m A) = A := by
    ext i
    simp only [encode, decode, mem_union, mem_inter, mem_reflect (sdiff_subset (t := _)),
      mem_filter, mem_sdiff, half, mem_range, not_and, not_not]
    constructor
    · rintro (⟨hi,_⟩|⟨hi,hj,h⟩)
      · exact hi
      · simpa only [show 2*m+1-(2*m+1-i)=i by omega] using h hj
    · intro hi
      have hi' := mem_range.mp (hA hi)
      by_cases h : i < m+1
      · exact Or.inl ⟨hi,h⟩
      · refine Or.inr ⟨by omega, by omega, ?_⟩
        intro _
        rwa [show 2*m+1-(2*m+1-i)=i by omega]

  have encode_subset {m : ℕ} {p : Finset ℕ × Finset ℕ}
      (hS : p.1 ⊆ half m) : encode m p ⊆ row (2*m+1) := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · have := mem_range.mp (hS h)
      exact mem_range.mpr (by omega)
    · have := (mem_reflect sdiff_subset).mp h
      exact mem_range.mpr (by omega)

  have encode_weight {m : ℕ} {p : Finset ℕ × Finset ℕ}
      (hS : p.1 ⊆ half m) (hT : p.2 ⊆ half m) :
      ssum (2*m+1) (encode m p) + ssum (2*m+1) p.2 = ssum (2*m+1) p.1 + 4^m := by
    let n := 2*m+1
    have hd : Disjoint p.1 (reflect m (half m \ p.2)) := by
      apply disjoint_left.mpr
      intro i hi hj
      have := mem_range.mp (hS hi)
      have hh := (mem_reflect sdiff_subset).mp hj
      have := mem_range.mp (mem_sdiff.mp hh.2).1
      omega
    have hw : ssum n (reflect m (half m \ p.2)) = ssum n (half m \ p.2) := by
      unfold reflect ssum
      rw [sum_image]
      · apply sum_congr rfl
        intro i hi
        have := mem_range.mp (mem_sdiff.mp hi).1
        exact Nat.choose_symm (by dsimp [n]; omega)
      · intro i hi j hj h
        have := mem_range.mp (mem_sdiff.mp hi).1
        have := mem_range.mp (mem_sdiff.mp hj).1
        dsimp at h
        omega
    have hc := Finset.sum_sdiff (f := Nat.choose n) hT
    change ssum n (half m \ p.2) + ssum n p.2 = _ at hc
    rw [Nat.sum_range_choose_halfway] at hc
    change (∑ i ∈ p.1 ∪ reflect m (half m \ p.2), n.choose i) + _ = _
    rw [sum_union hd]
    change ssum n p.1 + ssum n (reflect m (half m \ p.2)) + _ = _
    rw [hw, Nat.add_assoc, hc]

  have balanced_card (m : ℕ) : (balanced m).card = (pairs m).card := by
    classical
    symm
    apply card_nbij' (encode m) (decode m)
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hS,hT⟩ := mem_product.mp hp
      have hS := mem_powerset.mp hS
      have hT := mem_powerset.mp hT
      have := encode_weight hS hT
      exact mem_filter.mpr ⟨mem_powerset.mpr (encode_subset hS),by omega⟩
    · intro A hA
      obtain ⟨hA,he⟩ := mem_filter.mp hA
      have hA := mem_powerset.mp hA
      have hS : (decode m A).1 ⊆ half m := inter_subset_right
      have hT : (decode m A).2 ⊆ half m := filter_subset _ _
      have hw := encode_weight hS hT
      rw [encode_decode hA] at hw
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hS, mem_powerset.mpr hT⟩,by omega⟩
    · intro p hp
      obtain ⟨hS,hT⟩ := mem_product.mp (mem_filter.mp hp).1
      exact decode_encode (mem_powerset.mp hS) (mem_powerset.mp hT)
    · intro A hA
      exact encode_decode (mem_powerset.mp (mem_filter.mp hA).1)

  let Part (n : ℕ) := Finpartition (row n)
  let Good (n : ℕ) (P : Part n) := ∀ p ∈ P.parts, ∃ e : ℕ, ssum n p = 2^e
  let goods (n : ℕ) := univ.filter (Good n)
  let twos (m : ℕ) := (goods (2*m+1)).filter (fun P => P.parts.card = 2)
  let many (m : ℕ) := (goods (2*m+1)).filter (fun P => 3 ≤ P.parts.card)

  have row_nonempty (n : ℕ) : (row n).Nonempty :=
    ⟨0, mem_range.mpr (by omega)⟩

  have two_parts {n : ℕ} {P : Part n} (hP : P.parts.card = 2) {p : Finset ℕ}
      (hp : p ∈ P.parts) : P.parts = {p, row n \ p} := by
    obtain ⟨x,y,hxy,hparts⟩ := card_eq_two.mp hP
    have hx : x ∈ P.parts := by simp [hparts]
    have hy : y ∈ P.parts := by simp [hparts]
    have hd : Disjoint x y := P.disjoint hx hy hxy
    have hu : x ∪ y = row n := by simpa [hparts] using P.biUnion_parts
    have pair : ∀ {a b : Finset ℕ}, Disjoint a b → a ∪ b = row n → row n \ a = b := by
      intro a b hab hun
      rw [← hun]
      ext i
      have hd : i ∈ a → i ∉ b := fun hi => disjoint_left.mp hab hi
      simp only [mem_sdiff, mem_union]
      tauto
    rw [hparts] at hp ⊢
    rcases (by simpa only [mem_insert, mem_singleton] using hp : p = x ∨ p = y) with rfl|rfl
    · rw [pair hd hu]
    · rw [pair hd.symm (by simpa [union_comm] using hu)]
      ext i
      simp only [mem_insert, mem_singleton, or_comm]

  have equal_halves {e f k : ℕ} (h : 2^e + 2^f = 2^(k+1)) :
      2^e = 2^k := by
    have le_of_lt : ∀ j : ℕ, 2^j < 2^(k+1) → 2^j ≤ 2^k := by
      intro j hj
      exact Nat.pow_le_pow_right (by decide) (by
        by_contra! h'
        have := Nat.pow_le_pow_right (by decide : 0 < 2) h'
        omega)
    have h1 := le_of_lt e (by have := Nat.two_pow_pos f; omega)
    have h2 := le_of_lt f (by have := Nat.two_pow_pos e; omega)
    rw [pow_succ] at h
    omega

  have total (m : ℕ) : ssum (2*m+1) (row (2*m+1)) = 4^m + 4^m := by
    rw [ssum, Nat.sum_range_choose, pow_succ, pow_mul]
    norm_num
    omega

  have two_weight {m : ℕ} {P : Part (2*m+1)} (hP : P ∈ twos m)
      {p : Finset ℕ} (hp : p ∈ P.parts) : ssum (2*m+1) p = 4^m := by
    obtain ⟨hg,hc⟩ := mem_filter.mp hP
    have hg : Good (2*m+1) P := (mem_filter.mp hg).2
    obtain ⟨e,he⟩ := hg p hp
    have hp' : row (2*m+1) \ p ∈ P.parts := by simp [two_parts hc hp]
    obtain ⟨f,hf⟩ := hg _ hp'
    have hs := sum_sdiff (f := Nat.choose (2*m+1)) (P.subset hp)
    change ssum _ _ + ssum _ _ = ssum _ _ at hs
    rw [he, hf, ssum, Nat.sum_range_choose] at hs
    have := equal_halves (k := 2*m) (by rw [add_comm]; exact hs : 2^e+2^f=2^(2*m+1))
    simpa [he, pow_mul] using this

  have exists_two {m : ℕ} {p : Finset ℕ} (h : p ∈ balanced m) :
      ∃ P ∈ twos m, p ∈ P.parts := by
    obtain ⟨hp, hw⟩ := mem_filter.mp h
    have hp := mem_powerset.mp hp
    let q := row (2*m+1) \ p
    have hs := sum_sdiff (f := Nat.choose (2*m+1)) hp
    change ssum (2*m+1) q + ssum (2*m+1) p = ssum _ _ at hs
    rw [total] at hs
    have hq : ssum (2*m+1) q = 4^m := by omega
    have hp0 : p ≠ ∅ := by
      rintro rfl
      simp [ssum] at hw
      exact (Nat.pow_pos (by decide : 0 < 4)).ne hw
    have hq0 : q ≠ ∅ := by
      rintro h
      simp [h, ssum] at hq
      exact (Nat.pow_pos (by decide : 0 < 4)).ne hq
    have hd : Disjoint p q := disjoint_sdiff
    have hpq : p ≠ q := by
      rintro he
      rw [← he] at hd
      exact hp0 (by simpa using hd)
    let P : Part (2*m+1) := Finpartition.ofExistsUnique {p,q} (by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact hp
      · exact sdiff_subset) (by
      intro i hi
      by_cases hip : i ∈ p
      · refine ⟨p, ⟨by simp, hip⟩, ?_⟩
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with ⟨rfl|rfl, ht⟩
        · rfl
        · exact False.elim ((mem_sdiff.mp ht).2 hip)
      · refine ⟨q, ⟨by simp,mem_sdiff.mpr ⟨hi,hip⟩⟩, ?_⟩
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        exact ht.1.resolve_left (fun he => hip (he ▸ ht.2))) (by simpa [eq_comm] using And.intro hp0 hq0)
    have hp' : P.parts = {p,q} := rfl
    refine ⟨P, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,by simp [hp',hpq]⟩,
      by simp [hp']⟩
    intro t ht
    simp only [hp',mem_insert,mem_singleton] at ht
    use 2*m
    rcases ht with rfl|rfl <;> simpa [pow_mul] using ‹ssum (2*m+1) _ = 4^m›

  have twice_twos (m : ℕ) : (balanced m).card = 2 * (twos m).card := by
    have he : balanced m = (twos m).biUnion Finpartition.parts := by
      ext p
      rw [mem_biUnion]
      constructor
      · exact exists_two
      · rintro ⟨P,hP,hp⟩
        exact mem_filter.mpr ⟨mem_powerset.mpr (P.subset hp), two_weight hP hp⟩
    rw [he, card_biUnion]
    · calc
        _ = ∑ _P ∈ twos m, 2 := sum_congr rfl (fun P hP => (mem_filter.mp hP).2)
        _ = _ := by simp [mul_comm]
    · intro P hP Q hQ hPQ
      apply disjoint_left.mpr
      intro p hp hq
      exact hPQ (Finpartition.ext ((two_parts (mem_filter.mp hP).2 hp).trans
        (two_parts (mem_filter.mp hQ).2 hq).symm))

  have split_card (m : ℕ) : a (2*m+1) = 1 + (twos m).card + (many m).card := by
    let n := 2*m+1
    let I : Part n := Finpartition.indiscrete (row_nonempty n).ne_empty
    have hi : I.parts = {row n} := rfl
    have hio : I.parts.card = 1 := by simp [hi]
    have hig : I ∈ goods n := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      intro p hp
      have h : p = row n := by simpa [hi] using hp
      exact ⟨n,by rw [h, ssum, Nat.sum_range_choose]⟩
    have singleton : ∀ P : Part n, P.parts.card = 1 → P = I := by
      intro P hP
      obtain ⟨x,hx⟩ := card_eq_one.mp hP
      have hu : x = row n := by simpa [hx] using P.biUnion_parts
      exact Finpartition.ext (by simp [hi,hx,hu])
    have hall : goods n = insert I (twos m ∪ many m) := by
      ext P
      simp only [mem_insert, mem_union, twos, many, mem_filter]
      constructor
      · intro hg
        have hpos := (P.parts_nonempty (row_nonempty n).ne_empty).card_pos
        by_cases h : P.parts.card = 1
        · exact Or.inl (singleton P h)
        · by_cases h2 : P.parts.card = 2
          · exact Or.inr (Or.inl ⟨hg,h2⟩)
          · exact Or.inr (Or.inr ⟨hg,by omega⟩)
      · rintro (rfl|⟨hg,_⟩|⟨hg,_⟩)
        · exact hig
        · exact hg
        · exact hg
    have hd : Disjoint (twos m) (many m) := by
      apply disjoint_left.mpr
      intro P hP hQ
      have := (mem_filter.mp hP).2
      have := (mem_filter.mp hQ).2
      omega
    have hIn : I ∉ twos m ∪ many m := by simp [twos, many, hio]
    have ha : a n = (goods n).card := by
      unfold a goods
      congr 1
    rw [show a (2*m+1) = (goods n).card from ha]
    rw [hall, card_insert_of_notMem hIn, card_union_of_disjoint hd]
    omega

  change _ ↔ (∀ σ, (fiber m σ).card ≤ 2) ∧ (∀ P : Part (2*m+1), Good (2*m+1) P → P.parts.card ≤ 2)
  have hcount := split_card m
  have htwo := twice_twos m
  rw [balanced_card] at htwo
  obtain ⟨bound, equality⟩ := multiplicity_bound m
  rw [pow_succ] at bound equality
  have noparts : (many m).card = 0 ↔
      ∀ P : Part (2*m+1), Good (2*m+1) P → P.parts.card ≤ 2 := by
    simp only [card_eq_zero, eq_empty_iff_forall_notMem, many, goods, mem_filter,
      mem_univ, true_and, not_and, not_le]
    constructor <;> intro h P hP <;> have := h P hP <;> omega
  have allvalues : (∀ σ ∈ values m, (fiber m σ).card ≤ 2) ↔
      ∀ σ, (fiber m σ).card ≤ 2 := by
    constructor
    · intro h σ
      by_cases hv : σ ∈ values m
      · exact h _ hv
      · have emp : fiber m σ = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro S hS
          have hs : S ∈ (half m).powerset := (mem_filter.mp hS).1
          have he : ssum (2*m+1) S = σ := (mem_filter.mp hS).2
          exact hv (he ▸ mem_image_of_mem _ hs)
        simp [emp]
    · exact fun h σ _ => h σ
  rw [← allvalues, ← equality, ← noparts]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397501.main := by
  intro hm hp n hn
  obtain ⟨m,rfl⟩ := hn
  have e := (row_criterion m).mpr ⟨hm m, hp m⟩
  rwa [show (2*m+1-1)/2 = m by omega]

end OMA.R_oeis_a397501_R1
