import OMAReductions.R_oeis_a397501_R1

/-!
A partition with at least three power-of-two blocks exists precisely when
there are two disjoint quarter subsets. Odd prime-power rows are covered
by endpoint divisibility. Lucas compression gives necessary quarter
congruences in smaller rows and propagates the obstruction when the prime
is large enough. Strong induction leaves two cases according to whether the
union of a proposed pair contains an endpoint.
-/

namespace OMA.R_oeis_a397501_R1_H2_R1

open Finset

private abbrev row (n : ℕ) := range (n + 1)
private def weight (n : ℕ) (S : Finset ℕ) := ∑ j ∈ S, n.choose j

private def IsQuarterPair (n : ℕ) (A B : Finset ℕ) : Prop :=
  A ⊆ row n ∧ B ⊆ row n ∧ Disjoint A B ∧
    weight n A = 2 ^ (n - 2) ∧ weight n B = 2 ^ (n - 2)

private def QuarterPair (n : ℕ) : Prop := ∃ A B, IsQuarterPair n A B

private def PowerBlocks {n : ℕ} (P : Finpartition (row n)) : Prop :=
  ∀ S ∈ P.parts, ∃ e : ℕ, weight n S = 2 ^ e

private theorem slice {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℕ)
    (hp : ∀ x ∈ s, ∃ e : ℕ, w x = 2 ^ e) (k : ℕ)
    (hmax : ∀ x ∈ s, w x ≤ 2 ^ k) (hsum : 2 ^ k ≤ ∑ x ∈ s, w x) :
    ∃ t ⊆ s, ∑ x ∈ t, w x = 2 ^ k := by
  induction k generalizing s with
  | zero =>
    have hne : s.Nonempty := by
      by_contra! h
      rw [h, sum_empty] at hsum
      omega
    obtain ⟨x, hx⟩ := hne
    have hw : 0 < w x := by obtain ⟨e, he⟩ := hp x hx; rw [he]; positivity
    have hle := hmax x hx
    exact ⟨{x}, singleton_subset_iff.mpr hx, by simpa using (show w x = 1 by omega)⟩
  | succ k ih =>
    by_cases he : ∃ x ∈ s, w x = 2 ^ (k+1)
    · obtain ⟨x, hx, hw⟩ := he
      exact ⟨{x}, singleton_subset_iff.mpr hx, by simpa only [sum_singleton] using hw⟩
    · have hb : ∀ x ∈ s, w x ≤ 2 ^ k := by
        intro x hx
        have hl := lt_of_le_of_ne (hmax x hx) (fun h => he ⟨x,hx,h⟩)
        obtain ⟨e, hw⟩ := hp x hx
        rw [hw] at hl ⊢
        exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mpr
          (Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hl))
      have hd : 2 ^ (k+1) = (2:ℕ)^k + 2^k := by rw [pow_succ, Nat.mul_two]
      obtain ⟨u, hu, hw⟩ := ih s hp hb (by rw [hd] at hsum; omega)
      have hrest := sum_sdiff (f := w) hu
      have hsmall : 2 ^ k ≤ ∑ x ∈ s \ u, w x := by rw [hw] at hrest; rw [hd] at hsum; omega
      obtain ⟨v, hv, hvw⟩ := ih (s \ u) (fun x hx => hp x (sdiff_subset hx))
        (fun x hx => hb x (sdiff_subset hx)) hsmall
      refine ⟨u ∪ v, union_subset hu (hv.trans sdiff_subset), ?_⟩
      have huv : Disjoint u v := by
        rw [disjoint_left]
        exact fun x hx hy => (mem_sdiff.mp (hv hy)).2 hx
      rw [sum_union huv, hw, hvw, hd]

private theorem weight_lt_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (w : ι → ℕ) (hcard : 2 ≤ s.card) (hpos : ∀ x ∈ s, 0 < w x)
    {x : ι} (hx : x ∈ s) : w x < ∑ j ∈ s, w j := by
  have hne : (s.erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx]
    omega
  obtain ⟨y, hy⟩ := hne
  have hpositive := (hpos y (mem_of_mem_erase hy)).trans_le
    (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hy)
  rw [← sum_erase_add _ _ hx]
  omega

private theorem weight_of_biUnion {n : ℕ} {P : Finpartition (row n)} {S : Finset (Finset ℕ)}
    (hS : S ⊆ P.parts) : weight n (S.biUnion id) = ∑ T ∈ S, weight n T := by
  unfold weight
  apply sum_biUnion
  intro x hx y hy hne
  exact P.disjoint (hS hx) (hS hy) hne

private theorem quarter_pair_of_three {n : ℕ} (hn : 2 ≤ n) (P : Finpartition (row n))
    (hw : PowerBlocks P) (hcard : 2 < P.parts.card) : QuarterPair n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  let w := weight (k+2)
  have hpos : ∀ S ∈ P.parts, 0 < w S := by
    intro S hS
    obtain ⟨e, he⟩ := hw S hS
    change 0 < weight (k+2) S
    rw [he]
    positivity
  have htotal : ∑ S ∈ P.parts, w S = 2 ^ (k+2) := by
    rw [← weight_of_biUnion (P := P) Subset.rfl, P.biUnion_parts]
    exact Nat.sum_range_choose _
  have htwo (j : ℕ) : (2:ℕ) ^ (j+1) = 2^j + 2^j := by rw [pow_succ, Nat.mul_two]
  have hhalf : ∀ S ∈ P.parts, w S ≤ 2 ^ (k+1) := by
    intro S hS
    have hlt := weight_lt_sum P.parts w (by omega) hpos hS
    rw [htotal] at hlt
    obtain ⟨e, he⟩ := hw S hS
    change w S = 2^e at he
    rw [he] at hlt ⊢
    exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mpr (by
      have := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hlt
      omega)
  obtain ⟨U, hU, hmU⟩ := slice P.parts w hw (k+1) hhalf (by
    rw [htotal]
    exact pow_le_pow_right₀ (by decide) (by omega))
  let V := P.parts \ U
  have hmV : ∑ S ∈ V, w S = 2 ^ (k+1) := by
    have h := sum_sdiff (f := w) hU
    rw [hmU, htotal, htwo (k+1)] at h
    exact Nat.add_right_cancel h
  have hcounts := card_sdiff_add_card_eq_card hU
  have hchoose : ∃ T ⊆ P.parts, 2 ≤ T.card ∧ ∑ S ∈ T, w S = 2 ^ (k+1) := by
    by_cases hu : 2 ≤ U.card
    · exact ⟨U, hU, hu, hmU⟩
    · exact ⟨V, sdiff_subset, by dsimp [V]; omega, hmV⟩
  obtain ⟨T, hT, htc, htm⟩ := hchoose
  have hquarter : ∀ S ∈ T, w S ≤ 2 ^ k := by
    intro S hS
    have hl := weight_lt_sum T w htc (fun S h => hpos S (hT h)) hS
    rw [htm] at hl
    obtain ⟨e, he⟩ := hw S (hT hS)
    change w S = 2^e at he
    rw [he] at hl ⊢
    exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mpr
      (Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hl))
  obtain ⟨A, hA, ha⟩ := slice T w (fun S h => hw S (hT h)) k hquarter (by
    rw [htm]; exact pow_le_pow_right₀ (by decide) (by omega))
  let B := T \ A
  have hb : ∑ S ∈ B, w S = 2 ^ k := by
    have h := sum_sdiff (f := w) hA
    rw [ha, htm, htwo k] at h
    exact Nat.add_right_cancel h
  have hx : A ⊆ P.parts := hA.trans hT
  have hy : B ⊆ P.parts := sdiff_subset.trans hT
  have subset_union (C : Finset (Finset ℕ)) (hC : C ⊆ P.parts) :
      C.biUnion id ⊆ row (k+2) := by
    intro j hj
    obtain ⟨S, hS, hjS⟩ := mem_biUnion.mp hj
    exact P.le (hC hS) hjS
  refine ⟨A.biUnion id, B.biUnion id, subset_union A hx, subset_union B hy, ?_, ?_, ?_⟩
  · rw [disjoint_left]
    intro j hj hj'
    obtain ⟨S, hS, hjS⟩ := mem_biUnion.mp hj
    obtain ⟨R, hR, hjR⟩ := mem_biUnion.mp hj'
    have h := P.eq_of_mem_parts (hx hS) (hy hR) hjS hjR
    exact (mem_sdiff.mp hR).2 (h ▸ hS)
  · rw [weight_of_biUnion hx, ha, Nat.add_sub_cancel]
  · rw [weight_of_biUnion hy, hb, Nat.add_sub_cancel]

private theorem part_bound_prime_power {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (P : Finpartition (row (p ^ k))) (hw : PowerBlocks P) : P.parts.card ≤ 2 := by
  have hends : ∀ S ∈ P.parts, 0 ∈ S ∨ p ^ k ∈ S := by
    intro S hS
    by_contra! hh
    have hd : p ∣ weight (p ^ k) S := Finset.dvd_sum fun j hj => by
      have hjp : j < p ^ k + 1 := mem_range.1 (P.le hS hj)
      have h0 : j ≠ 0 := by rintro rfl; exact hh.1 hj
      have h1 : j ≠ p ^ k := by rintro rfl; exact hh.2 hj
      exact hp.dvd_choose_pow (by omega) (by omega)
    obtain ⟨e, he⟩ := hw S hS
    rw [he] at hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
  have hs : P.parts ⊆ {P.part 0, P.part (p ^ k)} := by
    intro S hS
    rcases hends S hS with hh | hh
    · rw [← P.part_eq_of_mem hS hh]; simp
    · rw [← P.part_eq_of_mem hS hh]; simp
  exact (card_le_card hs).trans (by by_cases h : P.part 0 = P.part (p ^ k) <;> simp [h])


private theorem three_of_quarter_pair {n : ℕ} (hn : 2 ≤ n) (h : QuarterPair n) :
    ∃ P : Finpartition (row n), PowerBlocks P ∧ 2 < P.parts.card := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  obtain ⟨A, B, hA, hB, hd, wa, wb⟩ := h
  simp only [Nat.add_sub_cancel] at wa wb
  let C := row (k+2) \ (A ∪ B)
  have hcA : Disjoint A C := by
    rw [disjoint_left]
    exact fun x hx hC => (mem_sdiff.mp hC).2 (mem_union_left _ hx)
  have hcB : Disjoint B C := by
    rw [disjoint_left]
    exact fun x hx hC => (mem_sdiff.mp hC).2 (mem_union_right _ hx)
  have wc : weight (k+2) C = 2^(k+1) := by
    have hu : weight (k+2) (A ∪ B) = 2^k + 2^k := by
      rw [weight, sum_union hd]
      exact congrArg₂ (· + ·) wa wb
    have hs := sum_sdiff (f := (k+2).choose) (union_subset hA hB)
    change weight (k+2) C + weight (k+2) (A ∪ B) = ∑ i ∈ row (k+2), (k+2).choose i at hs
    rw [hu, Nat.sum_range_choose, show (2:ℕ)^(k+2) = (2^k+2^k)+(2^k+2^k) by
      rw [pow_succ, pow_succ, Nat.mul_two, Nat.mul_two]] at hs
    rw [pow_succ, Nat.mul_two]
    omega
  have ne_weight {S : Finset ℕ} {e : ℕ} (hS : weight (k+2) S = 2^e) : S.Nonempty := by
    by_contra! hz
    simp [hz, weight] at hS
    have : 0 < (2 : ℕ)^e := by positivity
    omega
  have hNA := ne_weight wa
  have hNB := ne_weight wb
  have hNC := ne_weight wc
  have neAB : A ≠ B := fun He => hNA.ne_empty (disjoint_self.mp (He ▸ hd))
  have neAC : A ≠ C := fun He => hNA.ne_empty (disjoint_self.mp (He ▸ hcA))
  have neBC : B ≠ C := fun He => hNB.ne_empty (disjoint_self.mp (He ▸ hcB))
  let P : Finpartition (row (k+2)) := {
    parts := {A, B, C}
    supIndep := by
      rw [supIndep_iff_pairwiseDisjoint]
      intro x hx y hy hxy
      change x ∈ ({A,B,C} : Finset (Finset ℕ)) at hx
      change y ∈ ({A,B,C} : Finset (Finset ℕ)) at hy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals
        first
        | exact False.elim (hxy rfl)
        | exact hd
        | exact hd.symm
        | exact hcA
        | exact hcA.symm
        | exact hcB
        | exact hcB.symm
    sup_parts := by
      simp only [sup_insert, sup_singleton, id_eq, sup_eq_union]
      rw [← union_assoc]
      dsimp [C]
      exact union_sdiff_of_subset (union_subset hA hB)
    bot_notMem := by
      simp only [mem_insert, mem_singleton, bot_eq_empty, not_or]
      exact ⟨hNA.ne_empty.symm, hNB.ne_empty.symm, hNC.ne_empty.symm⟩ }
  refine ⟨P, ?_, ?_⟩
  · intro S hS
    change S ∈ ({A,B,C} : Finset (Finset ℕ)) at hS
    simp only [mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · exact ⟨k,wa⟩
    · exact ⟨k,wb⟩
    · exact ⟨k+1,wc⟩
  · change 2 < ({A,B,C} : Finset (Finset ℕ)).card
    simp [neAB, neAC, neBC]

private theorem stable_iff_no_quarter_pair {n : ℕ} (hn : 2 ≤ n) :
    (∀ P : Finpartition (row n), PowerBlocks P → P.parts.card ≤ 2) ↔ ¬ QuarterPair n := by
  constructor
  · intro h hq
    obtain ⟨P, hw, hc⟩ := three_of_quarter_pair hn hq
    exact (not_lt_of_ge (h P hw)) hc
  · intro h P hw
    by_contra! hc
    exact h (quarter_pair_of_three hn P hw hc)

/-- Compress a row divisible by a prime power to its nonzero base positions modulo p. -/
private theorem choose_compressed {p : ℕ} (hp : p.Prime) (b e i : ℕ) :
    (p^e*b).choose i ≡ (if p^e ∣ i then b.choose (i/p^e) else 0) [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction e generalizing i with
  | zero => simp [Nat.ModEq]
  | succ e ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p) (n := p * (p^e*b)) (k := i)
    have hmod : (p * (p^e*b)) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
    rw [hmod, Nat.mul_div_cancel_left _ hp.pos] at h
    rw [pow_succ', mul_assoc]
    by_cases hd : p ∣ i
    · have hd' : p * p^e ∣ i ↔ p^e ∣ i/p := (Nat.dvd_div_iff_mul_dvd hd).symm
      have hx : (p * (p^e*b)).choose i ≡ (p^e*b).choose (i/p) [MOD p] := by
        simpa only [Nat.mod_eq_zero_of_dvd hd, Nat.choose_zero_right, one_mul] using h
      apply hx.trans
      simpa only [Nat.div_div_eq_div_mul, ← hd'] using ih (i/p)
    · have hz : 0 < i % p := Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h))
      have hv : ¬ p * p^e ∣ i := fun h => hd (dvd_trans (dvd_mul_right _ _) h)
      rw [if_neg hv]
      simpa only [Nat.choose_eq_zero_of_lt hz, zero_mul] using h

private def compressed (p e b : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (row b).filter (fun j => p^e*j ∈ A)

private theorem weight_compressed {p : ℕ} (hp : p.Prime) (e b : ℕ) {A : Finset ℕ}
    (hA : A ⊆ row (p^e*b)) : weight (p^e*b) A ≡ weight b (compressed p e b A) [MOD p] := by
  have hpos : 0 < p^e := pow_pos hp.pos _
  have heq : (A.filter (fun i => p^e ∣ i)) = (compressed p e b A).image (fun j => p^e*j) := by
    ext i
    simp only [mem_filter, mem_image, compressed, mem_range]
    constructor
    · rintro ⟨hi, k, rfl⟩
      have hle : p^e*k ≤ p^e*b := Nat.lt_succ_iff.mp (mem_range.mp (hA hi))
      exact ⟨k, ⟨Nat.lt_succ_iff.mpr (Nat.le_of_mul_le_mul_left hle hpos), hi⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hka⟩, rfl⟩
      exact ⟨hka, dvd_mul_right _ _⟩
  unfold weight
  have hf := Nat.ModEq.sum (s := A) (fun i _ => choose_compressed hp b e i)
  rw [← Finset.sum_filter, heq, Finset.sum_image] at hf
  · simpa only [Nat.mul_div_cancel_left _ hpos] using hf
  · intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left hpos hxy

private theorem quarter_power_modEq {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (e k : ℕ) :
    (2:ℕ)^(p^e*(k+2)-2) ≡ 2^k [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  push_cast
  have hn : 2 ≤ p^e * (k+2) := by
    have hp_pos : 0 < p^e := pow_pos hp.pos _
    nlinarith
  have h2 : (2:ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hd)
  apply mul_right_cancel₀ (pow_ne_zero 2 h2)
  rw [← pow_add, ← pow_add, Nat.sub_add_cancel hn, pow_mul, ZMod.pow_card_pow]

private def ModularQuarterPair (p b : ℕ) : Prop :=
  ∃ U V : Finset ℕ, U ⊆ row b ∧ V ⊆ row b ∧ Disjoint U V ∧
    weight b U ≡ 2 ^ (b-2) [MOD p] ∧ weight b V ≡ 2 ^ (b-2) [MOD p]

private theorem compress_quarter_pair {p b : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hb : 2 ≤ b) (e : ℕ) (h : QuarterPair (p^e*b)) : ModularQuarterPair p b := by
  obtain ⟨k,rfl⟩ : ∃ k, b = k+2 := ⟨b-2, by omega⟩
  obtain ⟨A, B, hA, hB, hd, wa, wb⟩ := h
  let U := compressed p e (k+2) A
  let V := compressed p e (k+2) B
  have hU : U ⊆ row (k+2) := filter_subset _ _
  have hV : V ⊆ row (k+2) := filter_subset _ _
  have hdis : Disjoint U V := by
    rw [disjoint_left]
    intro j hj hj'
    exact disjoint_left.mp hd (mem_filter.mp hj).2 (mem_filter.mp hj').2
  have hpow := quarter_power_modEq hp hp2 e k
  refine ⟨U, V, hU, hV, hdis, ?_, ?_⟩
  · rw [Nat.add_sub_cancel]
    exact (weight_compressed hp e (k+2) hA).symm.trans (wa.symm ▸ hpow)
  · rw [Nat.add_sub_cancel]
    exact (weight_compressed hp e (k+2) hB).symm.trans (wb.symm ▸ hpow)

private theorem no_quarter_pair_lift {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b)
    (hlarge : 2^(b-1) < p) (e : ℕ) (hbase : ¬ QuarterPair b) :
    ¬ QuarterPair (p^e*b) := by
  obtain ⟨k,rfl⟩ : ∃ k, b = k+2 := ⟨b-2, by omega⟩
  have hlarge' : 2^k+2^k < p := by
    rwa [show k+2-1=k+1 by omega, pow_succ, Nat.mul_two] at hlarge
  have hk0 : 0 < (2:ℕ)^k := by positivity
  have hp2 : 2 < p := by omega
  intro h
  obtain ⟨U, V, hU, hV, hdis, hmU, hmV⟩ :=
    compress_quarter_pair hp hp2 hb e h
  simp only [Nat.add_sub_cancel] at hmU hmV
  have hsum : weight (k+2) U + weight (k+2) V ≤ 2 ^ (k+2) := by
    unfold weight
    rw [← sum_union hdis, ← Nat.sum_range_choose]
    exact sum_le_sum_of_subset (union_subset hU hV)
  have hsmall : 2^k < p := by omega
  have mod_value {u : ℕ} (hu : u ≡ 2^k [MOD p]) : u % p = 2^k :=
    (show u % p = 2^k % p from hu).trans (Nat.mod_eq_of_lt hsmall)
  have bound_or {u : ℕ} (hu : u % p = 2^k) : u = 2^k ∨ p+2^k ≤ u := by
    by_cases ht : u < p
    · left
      simpa only [Nat.mod_eq_of_lt ht] using hu
    · right
      have hd : 1 ≤ u/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
      have hprod := Nat.mul_le_mul_left p hd
      have hsum := Nat.div_add_mod u p
      omega
  have hpow2 : (2:ℕ)^(k+2) = (2^k+2^k)+(2^k+2^k) := by
    rw [pow_succ, pow_succ, Nat.mul_two, Nat.mul_two]
  rw [hpow2] at hsum
  rcases bound_or (mod_value hmU) with hu | hu <;>
    rcases bound_or (mod_value hmV) with hv | hv
  · exact hbase ⟨U, V, hU, hV, hdis, by simpa using hu, by simpa using hv⟩
  all_goals omega

/-- Rows left by prime-power lifting and by the necessary tests modulo prime factors. -/
private def RemainingRow (n : ℕ) : Prop :=
  2 ≤ n ∧ Odd n ∧ ¬ IsPrimePow n ∧
    ∀ p e b : ℕ, p.Prime → 0 < e → 2 ≤ b → n = p^e*b →
      p ≤ 2^(b-1) ∧ ModularQuarterPair p b

/-- A quarter pair whose union contains a row endpoint. -/
def H1 : Prop :=
  ∀ n : ℕ, RemainingRow n → ∀ A B : Finset ℕ, IsQuarterPair n A B →
    (0 ∈ A ∪ B ∨ n ∈ A ∪ B) → False

/-- A quarter pair whose two subsets lie in the interior of the row. -/
def H2 : Prop :=
  ∀ n : ℕ, RemainingRow n → ∀ A B : Finset ℕ, IsQuarterPair n A B →
    0 ∉ A ∪ B → n ∉ A ∪ B → False

theorem main : H1 → H2 → OMA.R_oeis_a397501_R1.H2 := by
  intro h1 h2
  have no_quarter_pair : ∀ n : ℕ, 2 ≤ n → Odd n → ¬ QuarterPair n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn ho hq
      by_cases hpp : IsPrimePow n
      · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
        have hp2 : p ≠ 2 := by
          rintro rfl
          have he : Even (2^k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
          exact (Nat.not_even_iff_odd.mpr ho) he
        have hno := (stable_iff_no_quarter_pair hn).mp
          (fun (P : Finpartition (row (p^k))) hw => part_bound_prime_power hp hp2 P hw)
        exact hno hq
      have hr : RemainingRow n := by
        refine ⟨hn, ho, hpp, ?_⟩
        intro p e b hp he hb hnb
        have hob : Odd (p^e*b) := hnb ▸ ho
        have hp2 : 2 < p := by
          have h2le := hp.two_le
          by_contra! h
          have h2eq : p = 2 := by omega
          subst p
          have hEven : Even (2^e*b) :=
            even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
          exact (Nat.not_even_iff_odd.mpr hob) hEven
        refine ⟨le_of_not_gt (fun hlarge => ?_), compress_quarter_pair hp hp2 hb e (hnb ▸ hq)⟩
        have hpe : 1 < p^e := by simpa using (pow_lt_pow_iff_right₀ hp.one_lt).mpr he
        have hlt : b < n := by
          rw [hnb]
          simpa using Nat.mul_lt_mul_of_pos_right hpe (by omega : 0 < b)
        exact no_quarter_pair_lift hp hb hlarge e
          (ih b hlt hb (Nat.Odd.of_mul_right hob)) (hnb ▸ hq)
      obtain ⟨A,B,hab⟩ := hq
      by_cases hh : 0 ∈ A ∪ B ∨ n ∈ A ∪ B
      · exact h1 n hr A B hab hh
      · exact h2 n hr A B hab (fun h => hh (Or.inl h)) (fun h => hh (Or.inr h))
  intro m P hw
  cases m with
  | zero => exact part_bound_prime_power (p := 3) (k := 0) Nat.prime_three (by decide) P hw
  | succ m =>
    have hb : 2 ≤ 2*(m+1)+1 := by omega
    have ho : Odd (2*(m+1)+1) := ⟨m+1, rfl⟩
    exact (stable_iff_no_quarter_pair hb).mpr (no_quarter_pair _ hb ho) P hw

end OMA.R_oeis_a397501_R1_H2_R1
