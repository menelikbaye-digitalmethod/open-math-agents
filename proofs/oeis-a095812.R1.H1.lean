import OMAReductions.R_oeis_a095812_R1
import Mathlib

-- Step oeis-a095812.R1.H1: hypothesis H1 of reduction oeis-a095812.R1
-- Credit: @grigiq
-- H1 := ∀ i : ℕ, i < vals.length → (vals.getD i 0) ∈ {m : ℕ | ¬ 4 ∣ m ∧ r m = i + 1}

namespace A095812P

open OMA.S_oeis_a095812 Finset

noncomputable def pc (l : ℕ) : ℕ → ℕ :=
  Nat.rec (fun x => x % 2) (fun l ih x => cond (Nat.beq x 0) 0 (ih (x % 2^(2^l)) + ih (x >>> 2^l))) l

theorem pc_eq (l : ℕ) : ∀ x, pc l x = ∑ i ∈ range (2^l), if x.testBit i then 1 else 0 := by
  induction l with
  | zero =>
    intro x
    simp only [pow_zero, range_one, sum_singleton, Nat.testBit_zero]
    show x % 2 = _
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
  | succ l ih =>
    intro x
    have e : pc (l+1) x = cond (Nat.beq x 0) 0 (pc l (x % 2^(2^l)) + pc l (x >>> 2^l)) := rfl
    rw [e]
    by_cases hx : x = 0
    · subst hx; simp
    · have : Nat.beq x 0 = false := Bool.eq_false_iff.mpr (fun h => hx (Nat.eq_of_beq_eq_true h))
      rw [this, cond_false, ih, ih, pow_succ, mul_two, sum_range_add]
      congr 1
      · apply sum_congr rfl
        intro i hi
        rw [mem_range] at hi
        simp [Nat.testBit_mod_two_pow, hi]
      · apply sum_congr rfl
        intro i _
        rw [Nat.testBit_shiftRight]

def SQ : ℕ := ((List.range 1024).map (fun k => 2 ^ (k * k))).sum
def RV : ℕ := ((List.range 1024).reverse.map (fun k => 2 ^ (1048576 - k * k))).sum

theorem bits (L : List ℕ) (hL : L.SortedLT) (j : ℕ) :
    ((L.map (fun i => 2 ^ i)).sum).testBit j ↔ j ∈ L := by
  rw [← Nat.mem_bitIndices, Nat.bitIndices_sum_map_two_pow hL]

theorem SQ_bit (j : ℕ) : SQ.testBit j ↔ ∃ k < 1024, k * k = j := by
  have e : SQ = (((List.range 1024).map (fun k => k * k)).map (fun i => 2 ^ i)).sum := by
    simp [SQ, List.map_map, Function.comp_def]
  have hs : ((List.range 1024).map (fun k => k * k)).SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => Nat.mul_self_lt_mul_self h)
  rw [e, bits _ hs]
  simp

theorem RV_bit (j : ℕ) : RV.testBit j ↔ ∃ k < 1024, 1048576 - k * k = j := by
  have e : RV = (((List.range 1024).reverse.map (fun k => 1048576 - k * k)).map
      (fun i => 2 ^ i)).sum := by
    simp [RV, List.map_map, Function.comp_def]
  have hs : ((List.range 1024).reverse.map (fun k => 1048576 - k * k)).SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_map, List.pairwise_reverse]
    refine List.pairwise_lt_range.imp_of_mem (fun {a b} _ hb h => ?_)
    rw [List.mem_range] at hb
    have h1 := Nat.mul_self_lt_mul_self h
    have h2 : b * b ≤ 1023 * 1023 := Nat.mul_self_le_mul_self (by omega)
    omega
  rw [e, bits _ hs]
  simp

noncomputable def Wd (m x : ℕ) : ℕ :=
  ((((RV >>> (1048576 - (m - x * x))) &&& SQ) >>> ((m - x * x + 1) / 2)) %
    2 ^ (m - x * x - x * x + 1 - (m - x * x + 1) / 2))

def T (m x : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 m ×ˢ Icc 1 m).filter (fun q => x ≤ q.1 ∧ q.1 ≤ q.2 ∧ x ^ 2 + q.1 ^ 2 + q.2 ^ 2 = m)

theorem Wd_bit (m x i : ℕ) :
    (Wd m x).testBit i ↔ i < m - x * x - x * x + 1 - (m - x * x + 1) / 2 ∧
      (∃ k < 1024, 1048576 - k * k = 1048576 - (m - x * x) + ((m - x * x + 1) / 2 + i)) ∧
      (∃ k < 1024, k * k = (m - x * x + 1) / 2 + i) := by
  simp only [Wd, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_land,
    Bool.and_eq_true, decide_eq_true_eq, RV_bit, SQ_bit]

theorem sq_lt (k m : ℕ) (hm : m < 1048576) (h : k * k ≤ m) : k < 1024 := by
  by_contra hc
  have : 1024 * 1024 ≤ k * k := Nat.mul_self_le_mul_self (by omega)
  omega

theorem card_T (m x : ℕ) (hm : m < 1048576) (h1 : 1 ≤ x) (hx : 3 * (x * x) ≤ m) :
    pc 20 (Wd m x) = (T m x).card := by
  rw [pc_eq, ← card_filter]
  symm
  apply Finset.card_nbij' (fun q => q.2 * q.2 - (m - x * x + 1) / 2)
    (fun i => (Nat.sqrt (m - x * x - ((m - x * x + 1) / 2 + i)),
      Nat.sqrt ((m - x * x + 1) / 2 + i)))
  · intro q hq
    simp only [T, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hq
    obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, c1, c2, c3⟩ := hq
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq, Wd_bit m x _]
    rw [sq, sq, sq] at c3
    have u1 := Nat.mul_self_le_mul_self c1
    have u2 := Nat.mul_self_le_mul_self c2
    refine ⟨by omega, by omega, ⟨q.1, sq_lt _ m hm (by omega), by omega⟩,
      ⟨q.2, sq_lt _ m hm (by omega), by omega⟩⟩
  · intro i hi
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq, Wd_bit m x _] at hi
    obtain ⟨_, w, ⟨l, hl, hl2⟩, ⟨k, hk, hk2⟩⟩ := hi
    have hl1 : l * l ≤ 1048576 := by
      have : l * l ≤ 1023 * 1023 := Nat.mul_self_le_mul_self (by omega)
      omega
    have el : m - x * x - ((m - x * x + 1) / 2 + i) = l * l := by omega
    dsimp only
    rw [el, ← hk2, Nat.sqrt_eq, Nat.sqrt_eq]
    simp only [T, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq]
    have xl : x ≤ l := Nat.mul_self_le_mul_self_iff.1 (by omega)
    have lk : l ≤ k := Nat.mul_self_le_mul_self_iff.1 (by omega)
    have := Nat.le_mul_self l
    have := Nat.le_mul_self k
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, xl, lk, ?_⟩
    rw [sq, sq, sq]
    omega
  · intro q hq
    simp only [T, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hq
    obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, c1, c2, c3⟩ := hq
    rw [sq, sq, sq] at c3
    have u2 := Nat.mul_self_le_mul_self c2
    have e1 : (m - x * x + 1) / 2 + (q.2 * q.2 - (m - x * x + 1) / 2) = q.2 * q.2 := by omega
    have e2 : m - x * x - q.2 * q.2 = q.1 * q.1 := by omega
    simp only [e1, e2, Nat.sqrt_eq]
  · intro i hi
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq, Wd_bit m x _] at hi
    obtain ⟨_, _, _, ⟨k, hk, hk2⟩⟩ := hi
    simp only [← hk2, Nat.sqrt_eq]
    omega

theorem r_eq (m A : ℕ) (hA1 : 3 * (A * A) ≤ m) (hA2 : m < 3 * ((A + 1) * (A + 1))) :
    r m = ∑ x ∈ Icc 1 A, (T m x).card := by
  rw [r, card_filter, sum_product]
  have hAm : A ≤ m := by have := Nat.le_mul_self A; omega
  rw [← sum_subset (s₁ := Icc 1 A) (Icc_subset_Icc le_rfl hAm)]
  · apply sum_congr rfl
    intro x _
    rw [T, card_filter]
  · intro x hx hxA
    simp only [mem_Icc, not_and, not_le] at hx hxA
    rw [← card_filter, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨y, z⟩ _ ⟨c1, c2, c3⟩
    dsimp only at c1 c2 c3
    have := hxA hx.1
    have u1 := Nat.mul_self_le_mul_self c1
    have u2 := Nat.mul_self_le_mul_self (c1.trans c2)
    have u3 := Nat.mul_self_le_mul_self (show A + 1 ≤ x by omega)
    simp only [sq] at c3
    omega

noncomputable def cntB (m A : ℕ) : ℕ := ∑ x ∈ Finset.Icc 1 A, pc 20 (Wd m x)

def As : List ℕ := [16, 25, 35, 45, 67, 73, 84, 107, 127, 135, 168, 173, 193, 185, 235, 213, 272, 265,
  310, 290, 314, 326, 392, 353, 362, 426, 409, 421, 453, 443, 470, 574, 484, 565]

theorem allok : (List.range 34).all (fun i => Nat.beq (cntB (vals.getD i 0) (As.getD i 0)) (i + 1) &&
    Nat.blt (3 * (As.getD i 0 * As.getD i 0)) (vals.getD i 0 + 1) &&
    Nat.blt (vals.getD i 0) (3 * ((As.getD i 0 + 1) * (As.getD i 0 + 1))) &&
    Nat.blt (vals.getD i 0) 1048576 && !(Nat.beq (vals.getD i 0 % 4) 0)) = true := by
  decide +kernel

end A095812P

theorem OMA.solution : OMA.R_oeis_a095812_R1.H1 := by
  intro i hi
  have hl : OMA.S_oeis_a095812.vals.length = 34 := rfl
  have h := List.all_eq_true.1 A095812P.allok i (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun hd => ?_, ?_⟩
  · exact Nat.ne_of_beq_eq_false h5 (Nat.mod_eq_zero_of_dvd hd)
  · rw [A095812P.r_eq _ _ (by omega) h3, ← h1, A095812P.cntB]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_Icc] at hx
    have := Nat.mul_self_le_mul_self hx.2
    rw [A095812P.card_T _ _ h4 hx.1 (by omega)]
