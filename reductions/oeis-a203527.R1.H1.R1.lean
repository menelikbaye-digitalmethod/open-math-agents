import OMAReductions.R_oeis_a203527_R1

-- Credit: @wesleyfei1
-- The prime-pair obstruction in desk note #848928 motivated the large-cutoff split.

/-!
Pairing against the complete even residue block proves the first modular
layer through n = 2p + floor(p/2). Beyond that range, deleting primes from
the full interval reduces the required estimate to prime-prime incidences.
For p congruent to 3 modulo 4, an opposite-residue pair of distinct primes
has exactly one prime in the quadratic-residue class.
-/

namespace OMA.R_oeis_a203527_R1_H1_R1
open Finset
open OMA.S_oeis_a203527 OMA.R_oeis_a203527_R1

private theorem mem_pairs {S : Finset ℕ} {p x y : ℕ} :
    (x,y) ∈ ((S.product S).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2) ↔ (x ∈ S ∧ y ∈ S) ∧ x < y ∧ p ∣ x + y := by
  simp

private theorem ordered_mem {S : Finset ℕ} {p x y : ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (hd : p ∣ x+y) :
    (min x y, max x y) ∈ ((S.product S).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2) := by
  rcases lt_or_gt_of_ne hne with h | h
  · simpa [min_eq_left h.le, max_eq_right h.le, mem_pairs] using
      (show (x ∈ S ∧ y ∈ S) ∧ x < y ∧ p ∣ x+y from ⟨⟨hx,hy⟩,h,hd⟩)
  · simpa [min_eq_right h.le, max_eq_left h.le, mem_pairs] using
      (show (y ∈ S ∧ x ∈ S) ∧ y < x ∧ p ∣ y+x from ⟨⟨hy,hx⟩,h,by simpa [Nat.add_comm]⟩)

private theorem external_ordered {B : Finset ℕ} {x y : ℕ} (hx : x ∉ B) (hy : y ∈ B) :
    (if min x y ∈ B then max x y else min x y) = x := by
  rcases le_total x y with h | h
  · simp [min_eq_left h, hx]
  · simp [min_eq_right h, max_eq_left h, hy]

private theorem external_mem {B : Finset ℕ} {p : ℕ} {e : ℕ × ℕ}
    (he : e ∈ ((B.product B).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2)) : (if e.1 ∈ B then e.2 else e.1) ∈ B := by
  rcases e with ⟨x,y⟩
  have h := mem_pairs.mp he
  simp [h.1.1,h.1.2]

private theorem pair_lower_bound {S B : Finset ℕ} {p : ℕ} (hB : B ⊆ S)
    (T : Finset ℕ) (hT : T ⊆ S \ B)
    (hcover : ∀ x ∈ T, ∃ y ∈ B, p ∣ x+y) :
    T.card + ((B.product B).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2).card ≤
      ((S.product S).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2).card := by
  classical
  let partner (x : ℕ) := if h : x ∈ T then (hcover x h).choose else 0
  have hp (x : ℕ) (hx : x ∈ T) : partner x ∈ B ∧ p ∣ x + partner x := by
    simpa [partner, hx] using (hcover x hx).choose_spec
  let f : ℕ ⊕ (ℕ × ℕ) → ℕ × ℕ :=
    Sum.elim (fun x => (min x (partner x), max x (partner x))) id
  rw [← card_disjSum]
  apply card_le_card_of_injOn f
  · intro e he
    rcases e with x | e
    · have hx : x ∈ T := by simpa using he
      obtain ⟨hxS,hxB⟩ := mem_sdiff.mp (hT hx)
      have h := hp x hx
      exact ordered_mem hxS (hB h.1) (fun heq => hxB (heq ▸ h.1)) h.2
    · have he' : e ∈ ((B.product B).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2) := by simpa using he
      rcases e with ⟨x,y⟩
      obtain ⟨⟨hx,hy⟩,hlt,hd⟩ := mem_pairs.mp he'
      exact mem_pairs.mpr ⟨⟨hB hx,hB hy⟩,hlt,hd⟩
  · intro u hu v hv he
    rcases u with u | u <;> rcases v with v | v
    · have hu' : u ∈ T := by simpa using hu
      have hv' : v ∈ T := by simpa using hv
      have eq := congrArg (fun e : ℕ × ℕ => if e.1 ∈ B then e.2 else e.1) he
      change (if min u (partner u) ∈ B then max u (partner u) else min u (partner u)) = (if min v (partner v) ∈ B then max v (partner v) else min v (partner v)) at eq
      rw [external_ordered (mem_sdiff.mp (hT hu')).2 (hp u hu').1,
          external_ordered (mem_sdiff.mp (hT hv')).2 (hp v hv').1] at eq
      exact congrArg Sum.inl eq
    · have hu' : u ∈ T := by simpa using hu
      have hv' : v ∈ ((B.product B).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2) := by simpa using hv
      have hn := (mem_sdiff.mp (hT hu')).2
      have eq := congrArg (fun e : ℕ × ℕ => if e.1 ∈ B then e.2 else e.1) he
      change (if min u (partner u) ∈ B then max u (partner u) else min u (partner u)) = (if v.1 ∈ B then v.2 else v.1) at eq
      rw [external_ordered hn (hp u hu').1] at eq
      exact (hn (eq ▸ external_mem hv')).elim
    · have hu' : u ∈ ((B.product B).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2) := by simpa using hu
      have hv' : v ∈ T := by simpa using hv
      have hn := (mem_sdiff.mp (hT hv')).2
      have eq := congrArg (fun e : ℕ × ℕ => if e.1 ∈ B then e.2 else e.1) he
      change (if u.1 ∈ B then u.2 else u.1) = (if min v (partner v) ∈ B then max v (partner v) else min v (partner v)) at eq
      rw [external_ordered hn (hp v hv').1] at eq
      exact (hn (eq ▸ external_mem hu')).elim
    · exact congrArg Sum.inr he


private theorem mem_evenBlock {x b : ℕ} :
    x ∈ ((Icc 2 b).image (fun k => 2*k)) ↔ ∃ k, 2 ≤ k ∧ k ≤ b ∧ x = 2*k := by
  simp [Finset.mem_image, and_assoc, eq_comm]

private theorem card_evenBlock (b : ℕ) : (((Icc 2 b).image (fun k => 2*k))).card = b+1-2 := by
  rw [Finset.card_image_of_injective, Nat.card_Icc]
  intro a b h
  change 2*a = 2*b at h
  omega

private theorem fullBlock_cover {p : ℕ} (hp : p.Prime) (p5 : 5 ≤ p) (x : ℕ) :
    ∃ y ∈ ((Icc 2 (p+1)).image (fun k => 2*k)), p ∣ x+y := by
  let : Fact p.Prime := ⟨hp⟩
  let z : ZMod p := -(x : ZMod p) / 2
  have two_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hmul : 2*z = -(x : ZMod p) := by
    dsimp [z]
    rw [mul_comm, div_mul_cancel₀ _ two_ne]
  have hz := ZMod.val_lt z
  have cast_val : (z.val : ZMod p) = z := by simp
  let k := if z.val ≤ 1 then z.val+p else z.val
  have hcast : (k : ZMod p) = z := by
    dsimp [k]
    split_ifs <;> simp [cast_val]
  refine ⟨2*k,mem_evenBlock.mpr ⟨k,?_,?_,rfl⟩,?_⟩
  · dsimp [k]
    split_ifs <;> omega
  · dsimp [k]
    split_ifs <;> omega
  · rw [← ZMod.natCast_eq_zero_iff (x+2*k) p]
    push_cast
    rw [hcast, hmul, add_neg_cancel]

private theorem internalPairs {p : ℕ} (p5 : 5 ≤ p) (odd : p % 2 = 1) :
    p/2 ≤ ((((((Icc 2 (p+1)).image (fun k => 2*k))).product (((Icc 2 (p+1)).image (fun k => 2*k)))).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2)).card := by
  let f (k : ℕ) : ℕ × ℕ :=
    if k = 1 then (2*(p-1), 2*(p+1)) else (2*k, 2*(p-k))
  have h : (Icc 1 (p/2)).card ≤ ((((((Icc 2 (p+1)).image (fun k => 2*k))).product (((Icc 2 (p+1)).image (fun k => 2*k)))).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2)).card := by
    apply card_le_card_of_injOn f
    · intro k hk
      obtain ⟨h1,h2⟩ := mem_Icc.mp hk
      dsimp [f]
      split_ifs with hk1
      · apply mem_pairs.mpr
        refine ⟨⟨mem_evenBlock.mpr ⟨p-1,by omega,by omega,rfl⟩,
          mem_evenBlock.mpr ⟨p+1,by omega,by omega,rfl⟩⟩,by omega,?_⟩
        refine ⟨4,?_⟩
        omega
      · apply mem_pairs.mpr
        refine ⟨⟨mem_evenBlock.mpr ⟨k,by omega,by omega,rfl⟩,
          mem_evenBlock.mpr ⟨p-k,by omega,by omega,rfl⟩⟩,?_,?_⟩
        · omega
        · exact ⟨2, by omega⟩
    · intro k hk l hl hkl
      obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
      obtain ⟨hl1,hl2⟩ := mem_Icc.mp hl
      dsimp [f] at hkl
      split_ifs at hkl with h1 h2
      · omega
      · have e := congrArg Prod.snd hkl
        dsimp at e
        omega
      · have e := congrArg Prod.snd hkl
        dsimp at e
        omega
      · have e := congrArg Prod.fst hkl
        dsimp at e
        omega
  simpa [Nat.card_Icc] using h


private theorem nonprimePrefix_card (n : ℕ) : (((range n).image c)).card = n := by
  rw [card_image_of_injective _ increasing.injective, card_range]

private theorem prefix_contains {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k)
    (hc : ¬ k.Prime) (hmax : k ≤ c (n-1)) : k ∈ ((range n).image c) := by
  let j := Nat.count (fun x => 0 < x ∧ ¬x.Prime) k
  have hj : c j = k := Nat.nth_count ⟨hk,hc⟩
  have hidx : j ≤ n-1 := increasing.le_iff_le.mp (hj ▸ hmax)
  exact mem_image.mpr ⟨j,mem_range.mpr (by omega),hj⟩

private theorem pair_count_indexed (n p : ℕ) :
    ((((((range n).image c)).product (((range n).image c))).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2)).card ≤
      ∑ j ∈ range n, ((range j).filter fun i => p ∣ c i+c j).card := by
  let E : Finset (ℕ × ℕ) := ((range n).product (range n)).filter
    fun e => e.2 < e.1 ∧ p ∣ c e.2+c e.1
  have he : E.card = ∑ j ∈ range n, ((range j).filter fun i => p ∣ c i+c j).card := by
    simp only [E,card_filter]
    change (∑ e ∈ range n ×ˢ range n, if e.2 < e.1 ∧ p ∣ c e.2+c e.1 then 1 else 0) = _
    rw [Finset.sum_product]
    apply sum_congr rfl
    intro j hj
    symm
    calc
      _ = ∑ i ∈ range j, (if i<j ∧ p ∣ c i+c j then 1 else 0) := by
        apply sum_congr rfl
        intro i hi
        simp [mem_range.mp hi]
      _ = _ := by
        apply sum_subset
        · exact range_mono (Nat.le_of_lt (mem_range.mp hj))
        · intro i _ hi
          simp [show ¬ i<j by simpa using hi]
  rw [← he]
  let idx (k : ℕ) := Nat.count (fun x => 0 < x ∧ ¬x.Prime) k
  have spec (k : ℕ) (hk : k ∈ ((range n).image c)) : idx k < n ∧ c (idx k) = k := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have eq : idx (c i) = i := Nat.count_nth_of_infinite nonprimes_infinite i
    simp [eq,mem_range.mp hi]
  apply card_le_card_of_injOn (fun e : ℕ × ℕ => (idx e.2,idx e.1))
  · intro e he
    obtain ⟨x,y⟩ := e
    obtain ⟨⟨hx,hy⟩,hxy,hd⟩ := mem_pairs.mp he
    obtain ⟨ix,ex⟩ := spec x hx
    obtain ⟨iy,ey⟩ := spec y hy
    have hh : idx x < idx y := increasing.lt_iff_lt.mp (by simpa [ex,ey] using hxy)
    simp [E,ix,iy,hh,ex,ey,hd]
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ hy eq
    obtain ⟨⟨hxA,hxB⟩,_,_⟩ := mem_pairs.mp hx
    obtain ⟨⟨hyA,hyB⟩,_,_⟩ := mem_pairs.mp hy
    simp only [Prod.mk.injEq] at eq ⊢
    exact ⟨by simpa [(spec x hxA).2,(spec u hyA).2] using congrArg c eq.2,
      by simpa [(spec y hxB).2,(spec v hyB).2] using congrArg c eq.1⟩

private theorem sum_floor_below_three {n p : ℕ} (_hp : 0 < p) (hn : n ≤ 3*p) :
    ∑ j ∈ range n, j/p = (n-p)+(n-2*p) := by
  calc
    _ = ∑ j ∈ range n, ((if p≤j then 1 else 0)+(if 2*p≤j then 1 else 0)) := by
      apply sum_congr rfl
      intro j hj
      have h := mem_range.mp hj
      by_cases h₂ : 2*p≤j
      · have hd : j/p = 2 := Nat.div_eq_of_lt_le h₂ (by omega)
        simp [hd,h₂,show p≤j by omega]
      · by_cases h₁ : p≤j
        · have hd : j/p = 1 := Nat.div_eq_of_lt_le (by simpa using h₁) (by omega)
          simp [hd,h₂,h₁]
        · simp [Nat.div_eq_of_lt (by omega : j<p),h₁,h₂]
    _ = _ := by
      rw [sum_add_distrib,← card_filter,← card_filter]
      have eq (a : ℕ) : ((range n).filter fun j => a ≤ j) = Ico a n := by
        ext j
        simp [and_comm]
      simp [eq]

/-- The first modular layer holds whenever the cutoff includes a full even
residue block and the length is at most two and a half prime lengths. -/
theorem complete_even_block {n p : ℕ} (hp : p.Prime) (p5 : 5 ≤ p) (hn : 1 ≤ n)
    (hcut : 2*p+2 ≤ c (n-1)) (hshort : n ≤ 2*p+p/2) :
    ∑ j ∈ range n, j/p ≤ ∑ j ∈ range n, ((range j).filter fun i => p ∣ c i+c j).card := by
  let S := ((range n).image c)
  let B := ((Icc 2 (p+1)).image (fun k => 2*k))
  have hb : B ⊆ S := by
    intro x hx
    obtain ⟨k,hk1,hk2,rfl⟩ := mem_evenBlock.mp hx
    exact prefix_contains hn (by omega) (Nat.not_prime_mul (by decide) (by omega)) (by omega)
  have hcard : B.card = p := by simp only [B,card_evenBlock]; omega
  have odd : p % 2 = 1 := by obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega); omega
  have hpair := pair_lower_bound hb (S \ B) (fun _ h => h) (fun x _ => fullBlock_cover hp p5 x)
  rw [card_sdiff_of_subset hb, hcard] at hpair
  change _ - p + _ ≤ ((((((range n).image c)).product (((range n).image c))).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2)).card at hpair
  rw [nonprimePrefix_card] at hpair
  have hint := internalPairs p5 odd
  have hcounts := pair_count_indexed n p
  change p/2 ≤ (((B.product B).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2)).card at hint
  rw [sum_floor_below_three (by omega) (by omega)]
  omega

private theorem prefix_limits {n x : ℕ} (hx : x ∈ ((range n).image c)) :
    0 < x ∧ ¬x.Prime ∧ x ≤ c (n-1) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  refine ⟨term_pos j, (Nat.nth_mem_of_infinite nonprimes_infinite j).2, ?_⟩
  exact increasing.monotone (by have := mem_range.mp hj; omega)

/-- The two cutoffs just before the complete block have only one potentially
unmatched odd entry. The internal pair (4, 2(p-2)) compensates for it. -/
theorem incomplete_even_block {n p : ℕ} (hp : p.Prime) (p5 : 5 ≤ p) (hn : 1 ≤ n)
    (hcut : 2*p ≤ c (n-1)) (hcut' : c (n-1) ≤ 2*p+1) :
    ∑ j ∈ range n, j/p ≤ ∑ j ∈ range n, ((range j).filter fun i => p ∣ c i+c j).card := by
  let S := ((range n).image c)
  let B := ((Icc 2 p).image (fun k => 2*k))
  let T := (S \ B).erase (p-2)
  have odd : p % 2 = 1 := by obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega); omega
  have hB : B ⊆ S := by
    intro x hx
    obtain ⟨k,hk1,hk2,rfl⟩ := mem_evenBlock.mp hx
    exact prefix_contains hn (by omega) (Nat.not_prime_mul (by decide) (by omega)) (by omega)
  have ht : T ⊆ S \ B := erase_subset _ _
  have hcover (x : ℕ) (hx : x ∈ T) : ∃ y ∈ B, p ∣ x+y := by
    obtain ⟨hne,hxm⟩ := mem_erase.mp hx
    obtain ⟨hxS,hxB⟩ := mem_sdiff.mp hxm
    obtain ⟨hpos,hnp,hxmax⟩ := prefix_limits hxS
    have hodd : x%2 = 1 := by
      by_contra h
      have e : x=2*(x/2) := by omega
      have hx2 : x ≠ 2 := fun he => hnp (he ▸ Nat.prime_two)
      exact hxB (mem_evenBlock.mpr ⟨x/2,by omega,by omega,e⟩)
    obtain ⟨y,hy,hdiv⟩ := fullBlock_cover hp p5 x
    obtain ⟨k,hk1,hk2,rfl⟩ := mem_evenBlock.mp hy
    by_cases hk : k≤p
    · exact ⟨2*k,mem_evenBlock.mpr ⟨k,hk1,hk,rfl⟩,hdiv⟩
    · have eqk : k=p+1 := by omega
      subst k
      have hd2 : p ∣ x+2 := by
        have d : p ∣ p*2 := dvd_mul_right p 2
        have eq : x + 2*(p+1) = (x+2)+p*2 := by omega
        rw [eq] at hdiv
        exact (Nat.dvd_add_iff_left d).mpr hdiv
      obtain ⟨q,hq⟩ := hd2
      have q3 : q < 3 := by
        by_contra! e
        have h := Nat.mul_le_mul_left p e
        omega
      interval_cases q <;> simp_all <;> omega
  have hT : n-p ≤ T.card := by
    have bb : B.card = p-1 := by simp [B,card_evenBlock]
    have sd := card_sdiff_of_subset hB
    change (S \ B).card = S.card-B.card at sd
    have sc : S.card = n := nonprimePrefix_card n
    by_cases hh : p-2 ∈ S \ B
    · have e : T.card = (S \ B).card - 1 := card_erase_of_mem hh
      omega
    · have e : T.card = (S \ B).card := by simp [T,erase_eq_of_notMem hh]
      omega
  have epos : 1 ≤ (((B.product B).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2)).card := by
    apply Nat.succ_le_of_lt
    apply card_pos.mpr
    refine ⟨(4,2*(p-2)),mem_pairs.mpr ⟨⟨?_,?_⟩,by omega,?_⟩⟩
    · exact mem_evenBlock.mpr ⟨2,by omega,by omega,rfl⟩
    · exact mem_evenBlock.mpr ⟨p-2,by omega,by omega,rfl⟩
    · exact ⟨2,by omega⟩
  have nshort : n ≤ 2*p := by
    have hs : S ⊆ (Icc 1 (2*p+1)).erase 2 := by
      intro x hx
      obtain ⟨hpos,hnp,hm⟩ := prefix_limits hx
      exact mem_erase.mpr ⟨fun e => hnp (e ▸ Nat.prime_two),mem_Icc.mpr ⟨hpos,by omega⟩⟩
    have hcard := card_le_card hs
    rw [show S.card = n from nonprimePrefix_card n,card_erase_of_mem (mem_Icc.mpr ⟨by omega,by omega⟩ : 2 ∈ Icc 1 (2*p+1)),
      Nat.card_Icc] at hcard
    omega
  have e := pair_lower_bound hB T ht hcover
  have ec := pair_count_indexed n p
  change _ ≤ ((((((range n).image c)).product (((range n).image c))).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2)).card at e
  rw [sum_floor_below_three (by omega) (by omega)]
  omega

theorem near_range {n p : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hcut : 2*p ≤ c (n-1)) (hp2 : 2*c (n-1) < p^2) (hshort : n ≤ 2*p+p/2) :
    ∑ j ∈ range n, j/p ≤ ∑ j ∈ range n, ((range j).filter fun i => p ∣ c i+c j).card := by
  have p5 : 5 ≤ p := by
    by_contra! h
    have h₂ := hp.two_le
    have eq : p=2 ∨ p=3 ∨ p=4 := by omega
    rcases eq with rfl | rfl | rfl
    · norm_num at hp2
      omega
    · norm_num at hp2
      omega
    · exact (by decide : ¬Nat.Prime 4) hp
  by_cases h : 2*p+2 ≤ c (n-1)
  · exact complete_even_block hp p5 hn h hshort
  · exact incomplete_even_block hp p5 hn hcut (by omega)

private theorem incidence_symm (p : ℕ) (A B : Finset ℕ) :
    (∑ x ∈ A, ∑ y ∈ B, if x ≠ y ∧ p ∣ x+y then 1 else 0) = (∑ x ∈ B, ∑ y ∈ A, if x ≠ y ∧ p ∣ x+y then 1 else 0) := by
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  simp only [ne_comm, Nat.add_comm]

private theorem incidence_split (p : ℕ) {U P : Finset ℕ} (hPU : P ⊆ U) (B : Finset ℕ) :
    (∑ x ∈ (U \ P), ∑ y ∈ B, if x ≠ y ∧ p ∣ x+y then 1 else 0) + (∑ x ∈ P, ∑ y ∈ B, if x ≠ y ∧ p ∣ x+y then 1 else 0) = (∑ x ∈ U, ∑ y ∈ B, if x ≠ y ∧ p ∣ x+y then 1 else 0) :=
  Finset.sum_sdiff hPU

private theorem prime_deletion (p : ℕ) {U P : Finset ℕ} (hPU : P ⊆ U) :
    (∑ x ∈ U, ∑ y ∈ U, if x ≠ y ∧ p ∣ x+y then 1 else 0) + (∑ x ∈ P, ∑ y ∈ P, if x ≠ y ∧ p ∣ x+y then 1 else 0) =
      (∑ x ∈ (U \ P), ∑ y ∈ (U \ P), if x ≠ y ∧ p ∣ x+y then 1 else 0) + 2*(∑ x ∈ P, ∑ y ∈ U, if x ≠ y ∧ p ∣ x+y then 1 else 0) := by
  have h1 := incidence_split p hPU U
  have h2 := incidence_split p hPU (U \ P)
  have h3 := incidence_split p hPU P
  rw [incidence_symm p U (U \ P)] at h2
  rw [incidence_symm p U P] at h3
  rw [incidence_symm p (U \ P) P] at h3
  omega

private theorem incidence_double (p : ℕ) (N : Finset ℕ) :
    (∑ x ∈ N, ∑ y ∈ N, if x ≠ y ∧ p ∣ x+y then 1 else 0) =
      2 * ((N.product N).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2).card := by
  let forward (x y : ℕ) : ℕ := if x<y ∧ p ∣ x+y then 1 else 0
  have hsum : ((N.product N).filter fun e => e.1<e.2 ∧ p ∣ e.1+e.2).card =
      ∑ x ∈ N, ∑ y ∈ N, forward x y := by
    simp only [card_filter]
    change (∑ e ∈ N ×ˢ N, forward e.1 e.2) = _
    rw [Finset.sum_product]
  have hfun (x y : ℕ) :
      (if x ≠ y ∧ p ∣ x+y then (1 : ℕ) else 0) = forward x y + forward y x := by
    rcases lt_trichotomy x y with h | rfl | h
    · simp [forward, h, h.ne, h.not_gt, Nat.add_comm]
    · simp [forward]
    · simp [forward, h, h.ne', h.not_gt, Nat.add_comm]
  simp_rw [hfun, sum_add_distrib]
  rw [hsum]
  have hs :
      (∑ x ∈ N, ∑ y ∈ N, forward y x) = ∑ x ∈ N, ∑ y ∈ N, forward x y :=
    Finset.sum_comm
  omega


private theorem opposite_sign {p a b : ℕ} [Fact p.Prime] (p3 : p%4=3)
    (ha : a.Prime) (hb : b.Prime) (hne : a ≠ b) (hd : p ∣ a+b) :
    (legendreSym p a = 1 ∧ legendreSym p b = -1) ∨
    (legendreSym p a = -1 ∧ legendreSym p b = 1) := by
  have hh := (ZMod.natCast_eq_zero_iff (a+b) p).mpr hd
  push_cast at hh
  have hbn : (b : ZMod p) = -(a : ZMod p) := eq_neg_of_add_eq_zero_right hh
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro ha'
    have hb' : (b : ZMod p) = 0 := by simp [hbn,ha']
    have p2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have e1 := (Nat.dvd_prime_two_le ha p2).mp ((ZMod.natCast_eq_zero_iff a p).mp ha')
    have e2 := (Nat.dvd_prime_two_le hb p2).mp ((ZMod.natCast_eq_zero_iff b p).mp hb')
    omega
  have hn : legendreSym p b = legendreSym p (- (a : ℤ)) := by
    unfold legendreSym
    simp only [Int.cast_natCast, Int.cast_neg, hbn]
  rw [legendreSym.at_neg (by omega), ZMod.χ₄_nat_three_mod_four p3] at hn
  have sg := legendreSym.eq_one_or_neg_one p (a := (a : ℤ)) (by simpa using ha0)
  omega

private theorem incidence_quadratic {p : ℕ} [Fact p.Prime] (p3 : p%4=3)
    (P : Finset ℕ) (hprime : ∀ x ∈ P, x.Prime) :
    (∑ x ∈ P, ∑ y ∈ P, if x ≠ y ∧ p ∣ x+y then 1 else 0) = 2 * (∑ x ∈ (P.filter fun x : ℕ => legendreSym p x = 1), ∑ y ∈ P, if x ≠ y ∧ p ∣ x+y then 1 else 0) := by
  let f : ℕ → ℕ → ℕ := fun x y => if x ≠ y ∧ p ∣ x+y then 1 else 0
  let g : ℕ → ℕ → ℕ := fun x y => if legendreSym p x = 1 then f x y else 0
  have symm (x y : ℕ) : f x y = f y x := by
    simp only [f, ne_comm, Nat.add_comm]
  have split (x y : ℕ) (hx : x ∈ P) (hy : y ∈ P) : f x y = g x y + g y x := by
    change (if x ≠ y ∧ p ∣ x+y then 1 else 0) = _
    by_cases e : x ≠ y ∧ p ∣ x+y
    · have o := opposite_sign p3 (hprime x hx) (hprime y hy) e.1 e.2
      rcases o with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · simp [g,hl,hr,f,e]
      · simp [g,hl,hr,← symm x y,f,e]
    · simp [g, f, e, ne_comm, Nat.add_comm]
  have hs : (∑ x ∈ P, ∑ y ∈ P,g y x) = ∑ x ∈ P, ∑ y ∈ P,g x y :=
    Finset.sum_comm
  have hG : (∑ x ∈ (P.filter fun x : ℕ => legendreSym p x = 1), ∑ y ∈ P, if x ≠ y ∧ p ∣ x+y then 1 else 0) =
      ∑ x ∈ P, ∑ y ∈ P,g x y := by
    rw [sum_filter]
    apply sum_congr rfl
    intro x hx
    by_cases h : legendreSym p x = 1 <;> simp [g,f,h]
  have hsums : (∑ x ∈ P, ∑ y ∈ P, if x ≠ y ∧ p ∣ x+y then 1 else 0) = ∑ x ∈ P, ∑ y ∈ P,(g x y + g y x) := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    exact split x y hx hy
  simp only [sum_add_distrib,hs] at hsums
  omega


private theorem prefix_as_deletion (n : ℕ) (hn : 1 ≤ n) :
    ((range n).image c) = Icc 1 (c (n-1)) \ ((Icc 1 (c (n-1))).filter Nat.Prime) := by
  ext k
  constructor
  · intro h
    obtain ⟨hpos,hnp,hmax⟩ := prefix_limits h
    simp [mem_Icc, show 1 ≤ k by omega, hmax, hnp]
  · intro hk
    simp only [mem_sdiff,mem_filter,mem_Icc] at hk
    exact prefix_contains hn (by omega) (fun hp => hk.2 ⟨hk.1,hp⟩) hk.1.2

/-- Opposite-residue prime incidences for moduli where −1 is a square. -/
def H1 : Prop := ∀ M p : ℕ, p.Prime → ¬ M.Prime → 2*p ≤ M →
    2*M < p^2 → p%4=1 →
    let U := Icc 1 M
    let P := U.filter Nat.Prime
    let n := U.card-P.card
    let W := fun A B : Finset ℕ => ∑ x ∈ A, ∑ y ∈ B, if x ≠ y ∧ p ∣ x+y then 1 else 0
    2*p+p/2 < n →
    2*((∑ j ∈ range n,j/p)+W P U) ≤ W U U + W P P

/-- For moduli where −1 is a nonsquare, use only incidences starting at a prime
quadratic residue. Each prime pair is then counted just once. -/
def H2 : Prop := ∀ (M p : ℕ) (hp : p.Prime), ¬ M.Prime → 2*p ≤ M →
    2*M < p^2 → p%4=3 →
    let _ : Fact p.Prime := ⟨hp⟩
    let U := Icc 1 M
    let P := U.filter Nat.Prime
    let n := U.card-P.card
    let W := fun A B : Finset ℕ => ∑ x ∈ A, ∑ y ∈ B, if x ≠ y ∧ p ∣ x+y then 1 else 0
    2*p+p/2 < n →
    2*((∑ j ∈ range n,j/p)+W P U) ≤ W U U + 2*W (P.filter fun x : ℕ => legendreSym p x = 1) P

theorem main : H1 → H2 → OMA.R_oeis_a203527_R1.H1 := by
  intro h1 h2 n p hn hp _ hm hpp
  by_cases hshort : n ≤ 2*p+p/2
  · exact near_range hp hn hm hpp hshort
  let M := c (n-1)
  let U := Icc 1 M
  let P := U.filter Nat.Prime
  have p_ne2 : p ≠ 2 := by
    rintro rfl
    norm_num at hpp
    omega
  have odd : p%2=1 := by obtain ⟨k,hk⟩ := hp.odd_of_ne_two p_ne2; omega
  have hM : ¬ M.Prime := (Nat.nth_mem_of_infinite nonprimes_infinite (n-1)).2
  have hPU : P ⊆ U := filter_subset _ _
  have hN : ((range n).image c) = U \ P := prefix_as_deletion n hn
  have hsize : U.card-P.card = n := by
    rw [← card_sdiff_of_subset hPU,← hN,nonprimePrefix_card]
  have outcome : 2*((∑ j ∈ range n,j/p)+(∑ x ∈ P, ∑ y ∈ U, if x ≠ y ∧ p ∣ x+y then 1 else 0)) ≤
      (∑ x ∈ U, ∑ y ∈ U, if x ≠ y ∧ p ∣ x+y then 1 else 0) + (∑ x ∈ P, ∑ y ∈ P, if x ≠ y ∧ p ∣ x+y then 1 else 0) := by
    rcases (show p%4=1 ∨ p%4=3 by omega) with om | om
    · have h := h1 M p hp hM hm hpp om
      change 2*p+p/2 < U.card-P.card → _ at h
      rw [hsize] at h
      exact h (by omega)
    · let : Fact p.Prime := ⟨hp⟩
      have h := h2 M p hp hM hm hpp om
      change 2*p+p/2 < U.card-P.card → 2*((∑ j ∈ range (U.card-P.card),j/p)+(∑ x ∈ P, ∑ y ∈ U, if x ≠ y ∧ p ∣ x+y then 1 else 0)) ≤
        (∑ x ∈ U, ∑ y ∈ U, if x ≠ y ∧ p ∣ x+y then 1 else 0) + 2*(∑ x ∈ (P.filter fun x : ℕ => legendreSym p x = 1), ∑ y ∈ P, if x ≠ y ∧ p ∣ x+y then 1 else 0) at h
      rw [hsize,← incidence_quadratic om P (fun x hx => (mem_filter.mp hx).2)] at h
      exact h (by omega)
  have hD := prime_deletion p hPU
  rw [← hN, incidence_double p (((range n).image c))] at hD
  change _ = 2*((((((range n).image c)).product (((range n).image c))).filter fun e => e.1 < e.2 ∧ p ∣ e.1+e.2)).card + _ at hD
  have hi := pair_count_indexed n p
  change 2*((∑ j ∈ range n,j/p)+(∑ x ∈ P, ∑ y ∈ U, if x ≠ y ∧ p ∣ x+y then 1 else 0)) ≤ _ at outcome
  omega

end OMA.R_oeis_a203527_R1_H1_R1

