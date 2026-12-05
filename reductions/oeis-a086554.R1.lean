import OMAStatements.S_oeis_a086554

/-!
The catalogue defines the least previously unused term. After 1,2,6 this
gives 3, while the published data starts 1,2,6,23. Imposing a strictly
increasing term reproduces all nine data values. This file follows the
catalogue definition. It also supplies a separate Lucas-certified extension
of the published nine-term set. We use the binary Lucas verifier developed
in the earlier Erdős 1052 repeated-prime work.

H1 identifies the first six terms in the kernel. H2 consists only of four
finite exclusions, with upper endpoints 13835, 3921848, 49154869 and
49802952513. All four positive endpoint witnesses are proved here.
H3 isolates the remaining finiteness question above that ten-term prefix as
the simultaneous failure of explicit affine prime conditions.
-/

namespace OMA.R_oeis_a086554_R1
open OMA.S_oeis_a086554 Finset

private theorem good_iff_erasures (S : Finset ℕ) (hne : S.Nonempty) :
    good S ↔ ∀ t ∈ S, Nat.Prime ((∏ a ∈ S.erase t, a)+1) := by
  constructor
  · intro h t ht
    exact h _ (mem_powersetCard.mpr ⟨erase_subset _ _,card_erase_of_mem ht⟩)
  · intro h s hs
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
    have hpos := card_pos.mpr hne
    have hstrict : s ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun e => by
      subst s
      omega⟩
    obtain ⟨t,ht,hinc⟩ := ssubset_iff_exists_subset_erase.mp hstrict
    have heq : s = S.erase t := eq_of_subset_of_card_le hinc
      (by rw [card_erase_of_mem ht,hcard])
    exact heq ▸ h t ht

theorem candidate_test (S : Finset ℕ) (k : ℕ) :
    k ∈ cand S ↔ k ∉ S ∧ Nat.Prime ((∏ a ∈ S,a)+1) ∧
      ∀ t ∈ S, Nat.Prime (k*(∏ a ∈ S.erase t,a)+1) := by
  change (k ∉ S ∧ good (insert k S)) ↔ _
  rw [good_iff_erasures _ (insert_nonempty _ _)]
  constructor
  · rintro ⟨hk,h⟩
    refine ⟨hk,by simpa [hk] using h k (mem_insert_self k S),?_⟩
    intro t ht
    have htk : t ≠ k := fun e => hk (e ▸ ht)
    simpa [erase_insert_of_ne htk.symm, prod_insert (notMem_mono (erase_subset _ _) hk)] using
      h t (mem_insert_of_mem ht)
  · rintro ⟨hk,hp,h⟩
    refine ⟨hk,?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · simpa [hk] using hp
    · have htk : t ≠ k := fun e => hk (e ▸ ht)
      simpa [erase_insert_of_ne htk.symm, prod_insert (notMem_mono (erase_subset _ _) hk)] using h t ht

private theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)


private theorem p2 : Nat.Prime 2 := by
  decide +kernel

private theorem p3 : Nat.Prime 3 := by
  decide +kernel

private theorem p5 : Nat.Prime 5 := by
  decide +kernel

private theorem p7 : Nat.Prime 7 := by
  decide +kernel

private theorem p11 : Nat.Prime 11 := by
  decide +kernel

private theorem p13 : Nat.Prime 13 := by
  decide +kernel

private theorem p17 : Nat.Prime 17 := by
  decide +kernel

private theorem p19 : Nat.Prime 19 := by
  decide +kernel

private theorem p23 : Nat.Prime 23 := by
  decide +kernel

private theorem p29 : Nat.Prime 29 := by
  decide +kernel

private theorem p31 : Nat.Prime 31 := by
  decide +kernel

private theorem p37 : Nat.Prime 37 := by
  decide +kernel

private theorem p41 : Nat.Prime 41 := by
  decide +kernel

private theorem p53 : Nat.Prime 53 := by
  decide +kernel

private theorem p59 : Nat.Prime 59 := by
  decide +kernel

private theorem p67 : Nat.Prime 67 := by
  decide +kernel

private theorem p149 : Nat.Prime 149 := by
  decide +kernel

private theorem p179 : Nat.Prime 179 := by
  decide +kernel

private theorem p223 : Nat.Prime 223 := by
  decide +kernel

private theorem p229 : Nat.Prime 229 := by
  decide +kernel

private theorem p271 : Nat.Prime 271 := by
  decide +kernel

private theorem p379 : Nat.Prime 379 := by
  decide +kernel

private theorem p461 : Nat.Prime 461 := by
  decide +kernel

private theorem p541 : Nat.Prime 541 := by
  decide +kernel

private theorem p719 : Nat.Prime 719 := by
  decide +kernel

private theorem p811 : Nat.Prime 811 := by
  decide +kernel

private theorem p1087 : Nat.Prime 1087 := by
  decide +kernel

private theorem p1187 : Nat.Prime 1187 := by
  decide +kernel

private theorem p1621 : Nat.Prime 1621 := by
  decide +kernel

private theorem p2179 : Nat.Prime 2179 := by
  apply prime_of_cert 2179 7 [2, 3, 3, 11, 11] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p11

private theorem p2749 : Nat.Prime 2749 := by
  apply prime_of_cert 2749 6 [2, 2, 3, 229] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p229

private theorem p2767 : Nat.Prime 2767 := by
  apply prime_of_cert 2767 3 [2, 3, 461] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p461

private theorem p7583 : Nat.Prime 7583 := by
  apply prime_of_cert 7583 5 [2, 17, 223] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first
    | exact p2
    | exact p17
    | exact p223

private theorem p9109 : Nat.Prime 9109 := by
  apply prime_of_cert 9109 10 [2, 2, 3, 3, 11, 23] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p11
    | exact p23

private theorem p17881 : Nat.Prime 17881 := by
  apply prime_of_cert 17881 7 [2, 2, 2, 3, 5, 149] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p149

private theorem p38861 : Nat.Prime 38861 := by
  apply prime_of_cert 38861 14 [2, 2, 5, 29, 67] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p5
    | exact p29
    | exact p67

private theorem p68311 : Nat.Prime 68311 := by
  apply prime_of_cert 68311 6 [2, 3, 3, 3, 5, 11, 23] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p11
    | exact p23

private theorem p115223 : Nat.Prime 115223 := by
  apply prime_of_cert 115223 5 [2, 53, 1087] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first
    | exact p2
    | exact p53
    | exact p1087

private theorem p136621 : Nat.Prime 136621 := by
  apply prime_of_cert 136621 2 [2, 2, 3, 3, 3, 5, 11, 23] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p11
    | exact p23

private theorem p204931 : Nat.Prime 204931 := by
  apply prime_of_cert 204931 2 [2, 3, 3, 3, 3, 5, 11, 23] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p11
    | exact p23

private theorem p310889 : Nat.Prime 310889 := by
  apply prime_of_cert 310889 3 [2, 2, 2, 38861] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p38861

private theorem p409861 : Nat.Prime 409861 := by
  apply prime_of_cert 409861 14 [2, 2, 3, 3, 3, 3, 5, 11, 23] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p11
    | exact p23

private theorem p621779 : Nat.Prime 621779 := by
  apply prime_of_cert 621779 2 [2, 310889] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> first
    | exact p2
    | exact p310889

private theorem p22412701 : Nat.Prime 22412701 := by
  apply prime_of_cert 22412701 10 [2, 2, 3, 3, 3, 3, 5, 5, 2767] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p2767

private theorem p126009181 : Nat.Prime 126009181 := by
  apply prime_of_cert 126009181 2 [2, 2, 3, 3, 5, 11, 23, 2767] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p11
    | exact p23
    | exact p2767

private theorem p407342261 : Nat.Prime 407342261 := by
  apply prime_of_cert 407342261 2 [2, 2, 5, 13, 719, 2179] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p5
    | exact p13
    | exact p719
    | exact p2179

private theorem p945068851 : Nat.Prime 945068851 := by
  apply prime_of_cert 945068851 3 [2, 3, 3, 3, 5, 5, 11, 23, 2767] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p11
    | exact p23
    | exact p2767

private theorem p1890137701 : Nat.Prime 1890137701 := by
  apply prime_of_cert 1890137701 2 [2, 2, 3, 3, 3, 5, 5, 11, 23, 2767] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p11
    | exact p23
    | exact p2767

private theorem p2835206551 : Nat.Prime 2835206551 := by
  apply prime_of_cert 2835206551 3 [2, 3, 3, 3, 3, 5, 5, 11, 23, 2767] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p11
    | exact p23
    | exact p2767

private theorem p5670413101 : Nat.Prime 5670413101 := by
  apply prime_of_cert 5670413101 2 [2, 2, 3, 3, 3, 3, 5, 5, 11, 23, 2767] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p11
    | exact p23
    | exact p2767

private theorem p1607408621281 : Nat.Prime 1607408621281 := by
  apply prime_of_cert 1607408621281 17 [2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 7, 11, 23, 59, 1187] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p59
    | exact p1187

private theorem p87899202669601 : Nat.Prime 87899202669601 := by
  apply prime_of_cert 87899202669601 39 [2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 59, 1187, 2767] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p59
    | exact p1187
    | exact p2767

private theorem p494188850564641 : Nat.Prime 494188850564641 := by
  apply prime_of_cert 494188850564641 34 [2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 23, 59, 1187, 2767] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p59
    | exact p1187
    | exact p2767

private theorem p3706416379234801 : Nat.Prime 3706416379234801 := by
  apply prime_of_cert 3706416379234801 37 [2, 2, 2, 2, 3, 3, 3, 5, 5, 7, 11, 23, 59, 1187, 2767] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p59
    | exact p1187
    | exact p2767

private theorem p7412832758469601 : Nat.Prime 7412832758469601 := by
  apply prime_of_cert 7412832758469601 13 [2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 7, 11, 23, 59, 1187, 2767] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p59
    | exact p1187
    | exact p2767

private theorem p11119249137704401 : Nat.Prime 11119249137704401 := by
  apply prime_of_cert 11119249137704401 26 [2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 11, 23, 59, 1187, 2767] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p59
    | exact p1187
    | exact p2767

private theorem p22238498275408801 : Nat.Prime 22238498275408801 := by
  apply prime_of_cert 22238498275408801 34 [2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 11, 23, 59, 1187, 2767] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p59
    | exact p1187
    | exact p2767

private theorem p278728413106383901 : Nat.Prime 278728413106383901 := by
  apply prime_of_cert 278728413106383901 2 [2, 2, 3, 3, 3, 3, 5, 5, 11, 23, 2749, 2767, 17881] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p11
    | exact p23
    | exact p2749
    | exact p2767
    | exact p17881

private theorem p79011960208489012321 : Nat.Prime 79011960208489012321 := by
  apply prime_of_cert 79011960208489012321 13 [2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 7, 11, 23, 59, 1187, 2749, 17881] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p59
    | exact p1187
    | exact p2749
    | exact p17881

private theorem p4320673792428638282401 : Nat.Prime 4320673792428638282401 := by
  apply prime_of_cert 4320673792428638282401 23 [2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 59, 1187, 2749, 2767, 17881] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p59
    | exact p1187
    | exact p2749
    | exact p2767
    | exact p17881

private theorem p24291788210765455232161 : Nat.Prime 24291788210765455232161 := by
  apply prime_of_cert 24291788210765455232161 19 [2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 23, 59, 1187, 2749, 2767, 17881] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p59
    | exact p1187
    | exact p2749
    | exact p2767
    | exact p17881

private theorem p182188411580740914241201 : Nat.Prime 182188411580740914241201 := by
  apply prime_of_cert 182188411580740914241201 34 [2, 2, 2, 2, 3, 3, 3, 5, 5, 7, 11, 23, 59, 1187, 2749, 2767, 17881] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p59
    | exact p1187
    | exact p2749
    | exact p2767
    | exact p17881

private theorem p364376823161481828482401 : Nat.Prime 364376823161481828482401 := by
  apply prime_of_cert 364376823161481828482401 19 [2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 7, 11, 23, 59, 1187, 2749, 2767, 17881] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p59
    | exact p1187
    | exact p2749
    | exact p2767
    | exact p17881

private theorem p546565234742222742723601 : Nat.Prime 546565234742222742723601 := by
  apply prime_of_cert 546565234742222742723601 17 [2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 11, 23, 59, 1187, 2749, 2767, 17881] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p59
    | exact p1187
    | exact p2749
    | exact p2767
    | exact p17881

private theorem p1093130469484445485447201 : Nat.Prime 1093130469484445485447201 := by
  apply prime_of_cert 1093130469484445485447201 41 [2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 11, 23, 59, 1187, 2749, 2767, 17881] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p59
    | exact p1187
    | exact p2749
    | exact p2767
    | exact p17881

private theorem p44785073668087489698086401 : Nat.Prime 44785073668087489698086401 := by
  apply prime_of_cert 44785073668087489698086401 29 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 11, 11, 23, 37, 37, 41, 59, 179, 379, 621779] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p11
    | exact p23
    | exact p37
    | exact p41
    | exact p59
    | exact p179
    | exact p379
    | exact p621779

private theorem p1107542873570616862062314401 : Nat.Prime 1107542873570616862062314401 := by
  apply prime_of_cert 1107542873570616862062314401 17 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 7, 11, 19, 23, 59, 1187, 2767, 7583, 115223] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p19
    | exact p23
    | exact p59
    | exact p1187
    | exact p2767
    | exact p7583
    | exact p115223

private theorem p13881497921961084188847740701 : Nat.Prime 13881497921961084188847740701 := by
  apply prime_of_cert 13881497921961084188847740701 7 [2, 2, 3, 3, 3, 3, 3, 5, 5, 11, 19, 23, 2749, 2767, 7583, 17881, 115223] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p11
    | exact p19
    | exact p23
    | exact p2749
    | exact p2767
    | exact p7583
    | exact p17881
    | exact p115223

private theorem p172073789198553765586951641601 : Nat.Prime 172073789198553765586951641601 := by
  apply prime_of_cert 172073789198553765586951641601 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 11, 11, 23, 31, 37, 41, 59, 179, 379, 407342261] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p31
    | exact p37
    | exact p41
    | exact p59
    | exact p179
    | exact p379
    | exact p407342261

private theorem p3935028902222423860055231960161 : Nat.Prime 3935028902222423860055231960161 := by
  apply prime_of_cert 3935028902222423860055231960161 39 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 7, 11, 19, 23, 59, 1187, 2749, 7583, 17881, 115223] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p19
    | exact p23
    | exact p59
    | exact p1187
    | exact p2749
    | exact p7583
    | exact p17881
    | exact p115223

private theorem p8047085097920567439000737030401 : Nat.Prime 8047085097920567439000737030401 := by
  apply prime_of_cert 8047085097920567439000737030401 97 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 11, 23, 31, 37, 37, 41, 179, 621779, 407342261] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p31
    | exact p37
    | exact p41
    | exact p179
    | exact p621779
    | exact p407342261

private theorem p107881159210825447256490000714241 : Nat.Prime 107881159210825447256490000714241 := by
  apply prime_of_cert 107881159210825447256490000714241 19 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 11, 23, 31, 37, 37, 59, 379, 621779, 407342261] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p31
    | exact p37
    | exact p59
    | exact p379
    | exact p621779
    | exact p407342261

private theorem p215182311708487091319621083671201 : Nat.Prime 215182311708487091319621083671201 := by
  apply prime_of_cert 215182311708487091319621083671201 13 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 7, 19, 59, 1187, 2749, 2767, 7583, 17881, 115223] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p19
    | exact p59
    | exact p1187
    | exact p2749
    | exact p2767
    | exact p7583
    | exact p17881
    | exact p115223

private theorem p1209802774716605202308091870418081 : Nat.Prime 1209802774716605202308091870418081 := by
  apply prime_of_cert 1209802774716605202308091870418081 13 [2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 11, 19, 23, 59, 1187, 2749, 2767, 7583, 17881, 115223] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p19
    | exact p23
    | exact p59
    | exact p1187
    | exact p2749
    | exact p2767
    | exact p7583
    | exact p17881
    | exact p115223

private theorem p3748768122387537677156155848682801 : Nat.Prime 3748768122387537677156155848682801 := by
  apply prime_of_cert 3748768122387537677156155848682801 13 [2, 2, 2, 2, 3, 5, 5, 7, 11, 23, 31, 37, 37, 41, 59, 179, 379, 621779, 407342261] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p31
    | exact p37
    | exact p41
    | exact p59
    | exact p179
    | exact p379
    | exact p621779
    | exact p407342261

private theorem p9073520810374539017310689028135601 : Nat.Prime 9073520810374539017310689028135601 := by
  apply prime_of_cert 9073520810374539017310689028135601 37 [2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 11, 19, 23, 59, 1187, 2749, 2767, 7583, 17881, 115223] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p19
    | exact p23
    | exact p59
    | exact p1187
    | exact p2749
    | exact p2767
    | exact p7583
    | exact p17881
    | exact p115223

private theorem p10699186857408756181288920476240641 : Nat.Prime 10699186857408756181288920476240641 := by
  apply prime_of_cert 10699186857408756181288920476240641 43 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 11, 23, 31, 37, 41, 59, 179, 379, 621779, 407342261] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p31
    | exact p37
    | exact p41
    | exact p59
    | exact p179
    | exact p379
    | exact p621779
    | exact p407342261

private theorem p18147041620749078034621378056271201 : Nat.Prime 18147041620749078034621378056271201 := by
  apply prime_of_cert 18147041620749078034621378056271201 37 [2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 11, 19, 23, 59, 1187, 2749, 2767, 7583, 17881, 115223] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p19
    | exact p23
    | exact p59
    | exact p1187
    | exact p2749
    | exact p2767
    | exact p7583
    | exact p17881
    | exact p115223

private theorem p27220562431123617051932067084406801 : Nat.Prime 27220562431123617051932067084406801 := by
  apply prime_of_cert 27220562431123617051932067084406801 34 [2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 7, 11, 19, 23, 59, 1187, 2749, 2767, 7583, 17881, 115223] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p19
    | exact p23
    | exact p59
    | exact p1187
    | exact p2749
    | exact p2767
    | exact p7583
    | exact p17881
    | exact p115223

private theorem p54441124862247234103864134168813601 : Nat.Prime 54441124862247234103864134168813601 := by
  apply prime_of_cert 54441124862247234103864134168813601 37 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 7, 11, 19, 23, 59, 1187, 2749, 2767, 7583, 17881, 115223] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p19
    | exact p23
    | exact p59
    | exact p1187
    | exact p2749
    | exact p2767
    | exact p7583
    | exact p17881
    | exact p115223

private theorem p172117353793097382046821764183001601 : Nat.Prime 172117353793097382046821764183001601 := by
  apply prime_of_cert 172117353793097382046821764183001601 26 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 11, 11, 31, 37, 37, 41, 59, 179, 379, 621779, 407342261] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p31
    | exact p37
    | exact p41
    | exact p59
    | exact p179
    | exact p379
    | exact p621779
    | exact p407342261

private theorem p659783189540206631179483429368172801 : Nat.Prime 659783189540206631179483429368172801 := by
  apply prime_of_cert 659783189540206631179483429368172801 38 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 7, 11, 11, 23, 31, 37, 37, 41, 59, 179, 379, 621779, 407342261] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p31
    | exact p37
    | exact p41
    | exact p59
    | exact p179
    | exact p379
    | exact p621779
    | exact p407342261

private theorem p1979349568620619893538450288104518401 : Nat.Prime 1979349568620619893538450288104518401 := by
  apply prime_of_cert 1979349568620619893538450288104518401 29 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 11, 11, 23, 31, 37, 37, 41, 59, 179, 379, 621779, 407342261] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p31
    | exact p37
    | exact p41
    | exact p59
    | exact p179
    | exact p379
    | exact p621779
    | exact p407342261

private theorem p3958699137241239787076900576209036801 : Nat.Prime 3958699137241239787076900576209036801 := by
  apply prime_of_cert 3958699137241239787076900576209036801 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 11, 11, 23, 31, 37, 37, 41, 59, 179, 379, 621779, 407342261] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact p2
    | exact p3
    | exact p5
    | exact p7
    | exact p11
    | exact p23
    | exact p31
    | exact p37
    | exact p41
    | exact p59
    | exact p179
    | exact p379
    | exact p621779
    | exact p407342261

theorem extends_2 : 2 ∈ cand ({1} : Finset ℕ) := by
  apply (candidate_test _ _).mpr
  refine ⟨by decide, p2, ?_⟩
  intro t ht
  simp only [Finset.mem_singleton] at ht
  rcases ht with rfl
  · exact p3

theorem extends_3 : 6 ∈ cand ({1,2} : Finset ℕ) := by
  apply (candidate_test _ _).mpr
  refine ⟨by decide, p3, ?_⟩
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact p13
  · exact p7

theorem extends_4 : 3 ∈ cand ({1,2,6} : Finset ℕ) := by
  apply (candidate_test _ _).mpr
  refine ⟨by decide, p13, ?_⟩
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact p37
  · exact p19
  · exact p7

theorem extends_5 : 45 ∈ cand ({1,2,6,3} : Finset ℕ) := by
  apply (candidate_test _ _).mpr
  refine ⟨by decide, p37, ?_⟩
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact p1621
  · exact p811
  · exact p271
  · exact p541

theorem extends_6 : 253 ∈ cand ({1,2,6,3,45} : Finset ℕ) := by
  apply (candidate_test _ _).mpr
  refine ⟨by decide, p1621, ?_⟩
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact p409861
  · exact p204931
  · exact p68311
  · exact p136621
  · exact p9109

theorem extends_7 : 13835 ∈ cand ({1,2,6,3,45,253} : Finset ℕ) := by
  apply (candidate_test _ _).mpr
  refine ⟨by decide, p409861, ?_⟩
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact p5670413101
  · exact p2835206551
  · exact p945068851
  · exact p1890137701
  · exact p126009181
  · exact p22412701

theorem extends_8 : 3921848 ∈ cand ({1,2,6,3,45,253,13835} : Finset ℕ) := by
  apply (candidate_test _ _).mpr
  refine ⟨by decide, p5670413101, ?_⟩
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p22238498275408801
  · exact p11119249137704401
  · exact p3706416379234801
  · exact p7412832758469601
  · exact p494188850564641
  · exact p87899202669601
  · exact p1607408621281

theorem extends_9 : 49154869 ∈ cand ({1,2,6,3,45,253,13835,3921848} : Finset ℕ) := by
  apply (candidate_test _ _).mpr
  refine ⟨by decide, p22238498275408801, ?_⟩
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p1093130469484445485447201
  · exact p546565234742222742723601
  · exact p182188411580740914241201
  · exact p364376823161481828482401
  · exact p24291788210765455232161
  · exact p4320673792428638282401
  · exact p79011960208489012321
  · exact p278728413106383901

theorem extends_10 : 49802952513 ∈ cand ({1,2,6,3,45,253,13835,3921848,49154869} : Finset ℕ) := by
  apply (candidate_test _ _).mpr
  refine ⟨by decide, p1093130469484445485447201, ?_⟩
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p54441124862247234103864134168813601
  · exact p27220562431123617051932067084406801
  · exact p9073520810374539017310689028135601
  · exact p18147041620749078034621378056271201
  · exact p1209802774716605202308091870418081
  · exact p215182311708487091319621083671201
  · exact p3935028902222423860055231960161
  · exact p13881497921961084188847740701
  · exact p1107542873570616862062314401

theorem published_seed_extension : 88393270637 ∈ cand ({1,2,6,23,370,1056,36695,491942,23005823} : Finset ℕ) := by
  apply (candidate_test _ _).mpr
  refine ⟨by decide, p44785073668087489698086401, ?_⟩
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p3958699137241239787076900576209036801
  · exact p1979349568620619893538450288104518401
  · exact p659783189540206631179483429368172801
  · exact p172117353793097382046821764183001601
  · exact p10699186857408756181288920476240641
  · exact p3748768122387537677156155848682801
  · exact p107881159210825447256490000714241
  · exact p8047085097920567439000737030401
  · exact p172073789198553765586951641601

private theorem excluded_block (S : Finset ℕ) (lo len : ℕ) (cert : Array (ℕ × ℕ))
    (hc : (List.range len).all (fun i =>
      let j := lo+i
      let w := cert[i]?.getD (0,0)
      let v := j*(∏ a ∈ S.erase w.1,a)+1
      decide (j ∈ S ∨ (w.1 ∈ S ∧ (v = 1 ∨ (2 ≤ w.2 ∧ w.2 < v ∧ w.2 ∣ v))))) = true) :
    ∀ j, lo ≤ j → j < lo+len → j ∉ cand S := by
  intro j hlo hhi hj
  have check := of_decide_eq_true
    (List.all_eq_true.mp hc (j-lo) (List.mem_range.mpr (by omega)))
  rw [show lo+(j-lo)=j by omega] at check
  obtain ⟨hnew,_,hforms⟩ := (candidate_test S j).mp hj
  rcases check with hold | ⟨ht,hone | ⟨hd,hlt,hdvd⟩⟩
  · exact hnew hold
  · have hp := hforms _ ht
    rw [hone] at hp
    exact Nat.not_prime_one hp
  · exact Nat.not_prime_of_dvd_of_lt hdvd hd hlt (hforms _ ht)

/-- The positive-slope, constant-one special case of Dickson's conjecture
would make the entire catalogue sequence infinite. These families are
locally admissible at every prime, since every form takes value one at zero. -/
theorem infinite_under_prime_tuples
    (tuples : ∀ (A : Finset ℕ), (∀ a ∈ A, 0 < a) → ∀ B : ℕ,
      ∃ k > B, ∀ a ∈ A, Nat.Prime (k*a+1)) :
    ¬(∃ n, cand (T n) = ∅) := by
  classical
  have extend (S : Finset ℕ) (hpos : ∀ t ∈ S, 0 < t)
      (hp : Nat.Prime ((∏ a ∈ S,a)+1)) : (cand S).Nonempty := by
    let slope := fun t : ℕ => ∏ a ∈ S.erase t, a
    obtain ⟨k,hk,hs⟩ := tuples (S.image slope) (by
      intro c hc
      obtain ⟨t,_,rfl⟩ := mem_image.mp hc
      exact Finset.prod_pos fun a ha => hpos a (mem_of_mem_erase ha)) (S.sup id)
    refine ⟨k,(candidate_test S k).mpr ⟨?_,hp,fun t ht => hs _ (mem_image_of_mem _ ht)⟩⟩
    intro hmem
    exact (not_lt_of_ge (Finset.le_sup (f := id) hmem)) hk
  have inv (n : ℕ) : 1 ∈ T n ∧ (∀ t ∈ T n, 0 < t) ∧ Nat.Prime ((∏ a ∈ T n,a)+1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      obtain ⟨hone,hpos,hp⟩ := ih
      let k := sInf (cand (T n))
      have hc : k ∈ cand (T n) := Nat.sInf_mem (extend _ hpos hp)
      obtain ⟨hnew,_,hforms⟩ := (candidate_test _ _).mp hc
      have hprod : (∏ a ∈ (T n).erase 1,a) = ∏ a ∈ T n,a := by
        simpa using Finset.mul_prod_erase (T n) (fun a => a) hone
      have hnext := hforms 1 hone
      rw [hprod] at hnext
      change 1 ∈ insert k (T n) ∧ (∀ t ∈ insert k (T n), 0 < t) ∧ _
      refine ⟨mem_insert_of_mem hone,?_,?_⟩
      · intro t ht
        rcases mem_insert.mp ht with rfl | hold
        · by_contra! hz
          have hk0 : k = 0 := by omega
          exact Nat.not_prime_one (by simpa only [hk0,zero_mul,zero_add] using hnext)
        · exact hpos t hold
      · change Nat.Prime ((∏ a ∈ insert k (T n),a)+1)
        simpa only [prod_insert hnew] using hnext
  rintro ⟨n,hn⟩
  obtain ⟨_,hpos,hp⟩ := inv n
  exact (extend _ hpos hp).ne_empty hn

private theorem block_1_0 : ∀ j, 0 ≤ j → j < 0+2 → j ∉ cand ({1} : Finset ℕ) :=
  excluded_block _ 0 2 #[(1,0),(1,0)] (by decide +kernel)

private theorem block_2_0 : ∀ j, 0 ≤ j → j < 0+6 → j ∉ cand ({1,2} : Finset ℕ) :=
  excluded_block _ 0 6 #[(1,0),(1,0),(1,0),(2,2),(1,3),(2,2)] (by decide +kernel)

private theorem block_3_0 : ∀ j, 0 ≤ j → j < 0+3 → j ∉ cand ({1,2,6} : Finset ℕ) :=
  excluded_block _ 0 3 #[(1,0),(1,0),(1,0)] (by decide +kernel)

private theorem block_4_0 : ∀ j, 0 ≤ j → j < 0+12 → j ∉ cand ({1,2,6,3} : Finset ℕ) :=
  excluded_block _ 0 12 #[(1,0),(1,0),(1,0),(1,0),(1,5),(2,7),(1,0),(1,11),(1,17),(1,5),(1,19),(3,7)] (by decide +kernel)

private theorem block_4_12 : ∀ j, 12 ≤ j → j < 12+12 → j ∉ cand ({1,2,6,3} : Finset ℕ) :=
  excluded_block _ 12 12 #[(2,7),(1,7),(1,5),(6,7),(2,17),(3,5),(1,11),(1,5),(1,7),(3,11),(1,13),(2,5)] (by decide +kernel)

private theorem block_4_24 : ∀ j, 24 ≤ j → j < 24+12 → j ∉ cand ({1,2,6,3} : Finset ℕ) :=
  excluded_block _ 24 12 #[(1,5),(1,17),(2,7),(1,7),(2,5),(1,5),(1,23),(2,13),(3,5),(1,29),(1,5),(1,13)] (by decide +kernel)

private theorem block_4_36 : ∀ j, 36 ≤ j → j < 36+9 → j ∉ cand ({1,2,6,3} : Finset ℕ) :=
  excluded_block _ 36 9 #[(2,11),(1,31),(1,37),(1,5),(1,11),(1,7),(1,17),(2,5),(1,5)] (by decide +kernel)

private theorem block_5_0 : ∀ j, 0 ≤ j → j < 0+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 0 12 #[(1,0),(1,0),(1,0),(1,0),(2,7),(6,7),(1,0),(1,11),(1,13),(1,7),(1,17),(1,71)] (by decide +kernel)

private theorem block_5_12 : ∀ j, 12 ≤ j → j < 12+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 12 12 #[(6,7),(3,7),(1,37),(1,19),(1,7),(2,47),(1,11),(6,7),(2,17),(1,13),(1,29),(1,7)] (by decide +kernel)

private theorem block_5_24 : ∀ j, 24 ≤ j → j < 24+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 24 12 #[(1,59),(1,101),(1,73),(1,17),(2,37),(1,11),(1,7),(6,11),(1,47),(1,193),(1,13),(6,13)] (by decide +kernel)

private theorem block_5_36 : ∀ j, 36 ≤ j → j < 36+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 36 12 #[(2,11),(1,7),(6,31),(1,23),(1,11),(1,127),(2,13),(2,61),(1,7),(1,0),(2,7),(1,13)] (by decide +kernel)

private theorem block_5_48 : ∀ j, 48 ≤ j → j < 48+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 48 12 #[(2,59),(1,163),(2,101),(1,7),(1,61),(1,19),(2,17),(2,13),(1,257),(1,107),(1,7),(6,89)] (by decide +kernel)

private theorem block_5_60 : ∀ j, 60 ≤ j → j < 60+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 60 12 #[(1,13),(1,17),(1,11),(3,13),(2,47),(1,7),(2,193),(2,7),(2,13),(2,11),(1,151),(2,17)] (by decide +kernel)

private theorem block_5_72 : ∀ j, 72 ≤ j → j < 72+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 72 12 #[(1,7),(1,11),(2,7),(2,79),(3,7),(1,79),(1,17),(1,7),(1,29),(2,7),(1,71),(1,43)] (by decide +kernel)

private theorem block_5_84 : ∀ j, 84 ≤ j → j < 84+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 84 12 #[(1,11),(1,23),(1,7),(1,97),(1,37),(1,31),(1,211),(1,19),(1,103),(1,7),(1,197),(1,11)] (by decide +kernel)

private theorem block_5_96 : ∀ j, 96 ≤ j → j < 96+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 96 12 #[(6,7),(6,11),(2,163),(1,13),(1,7),(2,23),(1,149),(6,7),(2,61),(2,17),(1,11),(1,7)] (by decide +kernel)

private theorem block_5_108 : ∀ j, 108 ≤ j → j < 108+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 108 12 #[(1,23),(1,29),(1,19),(2,47),(1,13),(1,61),(1,7),(3,13),(2,7),(1,11),(6,151),(2,41)] (by decide +kernel)

private theorem block_5_120 : ∀ j, 120 ≤ j → j < 120+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 120 12 #[(1,31),(1,7),(2,17),(2,7),(2,11),(1,13),(1,43),(1,283),(1,7),(1,17),(2,7),(1,23)] (by decide +kernel)

private theorem block_5_132 : ∀ j, 132 ≤ j → j < 132+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 132 12 #[(1,281),(2,13),(6,97),(1,7),(1,53),(2,7),(1,13),(1,11),(1,337),(2,181),(1,7),(3,31)] (by decide +kernel)

private theorem block_5_144 : ∀ j, 144 ≤ j → j < 144+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 144 12 #[(1,263),(1,467),(1,17),(2,23),(1,19),(1,7),(1,11),(1,13),(6,7),(1,71),(1,23),(1,293)] (by decide +kernel)

private theorem block_5_156 : ∀ j, 156 ≤ j → j < 156+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 156 12 #[(1,7),(1,167),(2,7),(1,179),(2,29),(1,11),(1,37),(1,7),(1,13),(2,7),(2,43),(1,19)] (by decide +kernel)

private theorem block_5_168 : ∀ j, 168 ≤ j → j < 168+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 168 12 #[(1,127),(1,43),(1,7),(3,107),(1,11),(1,47),(1,61),(2,229),(2,37),(1,7),(2,31),(1,409)] (by decide +kernel)

private theorem block_5_180 : ∀ j, 180 ≤ j → j < 180+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 180 12 #[(1,17),(2,271),(1,31),(1,11),(1,7),(2,13),(1,19),(6,7),(2,197),(1,53),(1,13),(1,7)] (by decide +kernel)

private theorem block_5_192 : ∀ j, 192 ≤ j → j < 192+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 192 12 #[(6,47),(1,83),(1,11),(1,103),(1,29),(1,17),(1,7),(1,37),(1,23),(1,59),(1,229),(1,13)] (by decide +kernel)

private theorem block_5_204 : ∀ j, 204 ≤ j → j < 204+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 204 12 #[(1,563),(1,7),(3,13),(2,7),(6,7),(2,31),(3,151),(2,13),(1,7),(1,31),(1,17),(1,379)] (by decide +kernel)

private theorem block_5_216 : ∀ j, 216 ≤ j → j < 216+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 216 12 #[(1,11),(1,419),(2,29),(1,7),(1,47),(1,151),(6,7),(1,23),(1,19),(1,29),(1,7),(1,11)] (by decide +kernel)

private theorem block_5_228 : ∀ j, 228 ≤ j → j < 228+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 228 12 #[(2,7),(1,13),(1,239),(1,17),(6,37),(1,7),(2,11),(1,61),(1,37),(2,13),(1,11),(1,313)] (by decide +kernel)

private theorem block_5_240 : ∀ j, 240 ≤ j → j < 240+12 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 240 12 #[(1,7),(2,17),(1,13),(1,19),(1,31),(1,73),(1,23),(1,7),(1,17),(1,11),(2,13),(1,149)] (by decide +kernel)

private theorem block_5_252 : ∀ j, 252 ≤ j → j < 252+1 → j ∉ cand ({1,2,6,3,45} : Finset ℕ) :=
  excluded_block _ 252 1 #[(2,43)] (by decide +kernel)

private theorem greedy_step {i k : ℕ} {S : Finset ℕ}
    (hs : T i = S) (hm : sInf (cand S) = k) : T (i+1) = insert k S := by
  simp only [T,hs,hm]

def H1 : Prop := T 5 = ({1,2,6,3,45,253} : Finset ℕ)

def H2 : Prop := ∀ S k, (S,k) ∈ ([(({1,2,6,3,45,253} : Finset ℕ), 13835), (({1,2,6,3,45,253,13835} : Finset ℕ), 3921848), (({1,2,6,3,45,253,13835,3921848} : Finset ℕ), 49154869), (({1,2,6,3,45,253,13835,3921848,49154869} : Finset ℕ), 49802952513)] : List (Finset ℕ × ℕ)) →
  ∀ j : ℕ, j < k → j ∉ cand S

def H3 : Prop := ∃ j : ℕ, let S := (fun S : Finset ℕ => insert (sInf (cand S)) S)^[j] ({1,2,6,3,45,253,13835,3921848,49154869,49802952513} : Finset ℕ)
  ∀ k : ℕ, k ∉ S → ∃ t ∈ S, ¬(k*(∏ x ∈ S.erase t,x)+1).Prime

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem first_six : H1 := by
  have s1 : T 0 = ({1} : Finset ℕ) := rfl
  have m2 : sInf (cand ({1} : Finset ℕ)) = 2 := by
    apply le_antisymm (Nat.sInf_le extends_2) (le_csInf ⟨2,extends_2⟩ ?_)
    intro j hj
    by_cases h0 : j < 2
    · exact False.elim (block_1_0 j (by omega) (by omega) hj)
    omega
  have s2 : T 1 = ({1,2} : Finset ℕ) := (greedy_step s1 m2).trans (by decide)
  have m3 : sInf (cand ({1,2} : Finset ℕ)) = 6 := by
    apply le_antisymm (Nat.sInf_le extends_3) (le_csInf ⟨6,extends_3⟩ ?_)
    intro j hj
    by_cases h0 : j < 6
    · exact False.elim (block_2_0 j (by omega) (by omega) hj)
    omega
  have s3 : T 2 = ({1,2,6} : Finset ℕ) := (greedy_step s2 m3).trans (by decide)
  have m4 : sInf (cand ({1,2,6} : Finset ℕ)) = 3 := by
    apply le_antisymm (Nat.sInf_le extends_4) (le_csInf ⟨3,extends_4⟩ ?_)
    intro j hj
    by_cases h0 : j < 3
    · exact False.elim (block_3_0 j (by omega) (by omega) hj)
    omega
  have s4 : T 3 = ({1,2,6,3} : Finset ℕ) := (greedy_step s3 m4).trans (by decide)
  have m5 : sInf (cand ({1,2,6,3} : Finset ℕ)) = 45 := by
    apply le_antisymm (Nat.sInf_le extends_5) (le_csInf ⟨45,extends_5⟩ ?_)
    intro j hj
    by_cases h0 : j < 12
    · exact False.elim (block_4_0 j (by omega) (by omega) hj)
    by_cases h12 : j < 24
    · exact False.elim (block_4_12 j (by omega) (by omega) hj)
    by_cases h24 : j < 36
    · exact False.elim (block_4_24 j (by omega) (by omega) hj)
    by_cases h36 : j < 45
    · exact False.elim (block_4_36 j (by omega) (by omega) hj)
    omega
  have s5 : T 4 = ({1,2,6,3,45} : Finset ℕ) := (greedy_step s4 m5).trans (by decide)
  have m6 : sInf (cand ({1,2,6,3,45} : Finset ℕ)) = 253 := by
    apply le_antisymm (Nat.sInf_le extends_6) (le_csInf ⟨253,extends_6⟩ ?_)
    intro j hj
    by_cases h0 : j < 12
    · exact False.elim (block_5_0 j (by omega) (by omega) hj)
    by_cases h12 : j < 24
    · exact False.elim (block_5_12 j (by omega) (by omega) hj)
    by_cases h24 : j < 36
    · exact False.elim (block_5_24 j (by omega) (by omega) hj)
    by_cases h36 : j < 48
    · exact False.elim (block_5_36 j (by omega) (by omega) hj)
    by_cases h48 : j < 60
    · exact False.elim (block_5_48 j (by omega) (by omega) hj)
    by_cases h60 : j < 72
    · exact False.elim (block_5_60 j (by omega) (by omega) hj)
    by_cases h72 : j < 84
    · exact False.elim (block_5_72 j (by omega) (by omega) hj)
    by_cases h84 : j < 96
    · exact False.elim (block_5_84 j (by omega) (by omega) hj)
    by_cases h96 : j < 108
    · exact False.elim (block_5_96 j (by omega) (by omega) hj)
    by_cases h108 : j < 120
    · exact False.elim (block_5_108 j (by omega) (by omega) hj)
    by_cases h120 : j < 132
    · exact False.elim (block_5_120 j (by omega) (by omega) hj)
    by_cases h132 : j < 144
    · exact False.elim (block_5_132 j (by omega) (by omega) hj)
    by_cases h144 : j < 156
    · exact False.elim (block_5_144 j (by omega) (by omega) hj)
    by_cases h156 : j < 168
    · exact False.elim (block_5_156 j (by omega) (by omega) hj)
    by_cases h168 : j < 180
    · exact False.elim (block_5_168 j (by omega) (by omega) hj)
    by_cases h180 : j < 192
    · exact False.elim (block_5_180 j (by omega) (by omega) hj)
    by_cases h192 : j < 204
    · exact False.elim (block_5_192 j (by omega) (by omega) hj)
    by_cases h204 : j < 216
    · exact False.elim (block_5_204 j (by omega) (by omega) hj)
    by_cases h216 : j < 228
    · exact False.elim (block_5_216 j (by omega) (by omega) hj)
    by_cases h228 : j < 240
    · exact False.elim (block_5_228 j (by omega) (by omega) hj)
    by_cases h240 : j < 252
    · exact False.elim (block_5_240 j (by omega) (by omega) hj)
    by_cases h252 : j < 253
    · exact False.elim (block_5_252 j (by omega) (by omega) hj)
    omega
  have s6 : T 5 = ({1,2,6,3,45,253} : Finset ℕ) := (greedy_step s5 m6).trans (by decide)
  exact s6

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a086554.main := by
  intro s6 exclude tail
  have least {S : Finset ℕ} {k : ℕ} (hk : k ∈ cand S)
      (hl : ∀ j : ℕ, j < k → j ∉ cand S) : sInf (cand S) = k := by
    apply le_antisymm (Nat.sInf_le hk)
    apply le_csInf ⟨k,hk⟩
    intro j hj
    exact le_of_not_gt (fun hjk => hl j hjk hj)
  have m7 := least extends_7 (exclude _ _ (by decide))
  have s7 : T 6 = ({1,2,6,3,45,253,13835} : Finset ℕ) := (greedy_step s6 m7).trans (by decide)
  have m8 := least extends_8 (exclude _ _ (by decide))
  have s8 : T 7 = ({1,2,6,3,45,253,13835,3921848} : Finset ℕ) := (greedy_step s7 m8).trans (by decide)
  have m9 := least extends_9 (exclude _ _ (by decide))
  have s9 : T 8 = ({1,2,6,3,45,253,13835,3921848,49154869} : Finset ℕ) := (greedy_step s8 m9).trans (by decide)
  have m10 := least extends_10 (exclude _ _ (by decide))
  have s10 : T 9 = ({1,2,6,3,45,253,13835,3921848,49154869,49802952513} : Finset ℕ) := (greedy_step s9 m10).trans (by decide)
  have shifted (j : ℕ) : T (9+j) = (fun S : Finset ℕ => insert (sInf (cand S)) S)^[j] ({1,2,6,3,45,253,13835,3921848,49154869,49802952513} : Finset ℕ) := by
    induction j with
    | zero => exact s10
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      change insert (sInf (cand (T (9+j)))) (T (9+j)) = _
      rw [ih]
  obtain ⟨j,hj⟩ := tail
  refine ⟨9+j,Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro k hk
  have hp := (candidate_test _ _).mp hk
  rw [shifted j] at hp
  obtain ⟨t,ht,hbad⟩ := hj k hp.1
  exact hbad (hp.2.2 t ht)

end OMA.R_oeis_a086554_R1
