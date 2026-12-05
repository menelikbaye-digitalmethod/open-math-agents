import OMAReductions.R_Green14_W_3_14_R2
import Mathlib.Tactic

/-!
Reduction R1 of Green14.W_3_14.R2.H2 (Ahmed, Kullmann and Snevily, Experimental Mathematics /
INTEGERS, van der Waerden number W(3, 14) = 186):
1. Proves unconditionally from the block-extremal bound a_3(8) <= 4 (Fin 256 bitmask certificate)
   and 13 disjoint 14-blocks that any 2-coloring c of 0..185 avoiding red 3-APs and blue 14-APs
   satisfies the global red-count bounds 13 <= #red <= 94.
2. Extracts from the central palindromic intersection window (n = 184, o = 1, reflection x -> 185 - x)
   a 14-term progression a + i * d (1 <= a, a + 13 * d <= 184, 1 <= d <= 14) whose forward red index
   set A and reflected red index set B in Fin 14 are disjoint, nonempty, 3-AP-free, and obey the
   mirror-collision parity law 2 * a + (i + j) * d = 185 -> d % 2 = 1 /\ (i in A <-> j in B).
3. Proves unconditionally via W(3, 3) = 9 (Fin 512) and punctured Fin 14 \ {h} Ramsey certificates
   at h in {5, 6, 7, 8} (Fin 16384) that A.card + B.card <= 12, and that when A.card = 6 /\ B.card = 6
   the unique two blue-blue holes h1 < h2 satisfy h1 <= 8 /\ 5 <= h2 /\ h2 <= h1 + 9.
4. Splits the remaining 186-site search into 4 balanced regimes by (min(|A|, |B|) <= 5 vs (6, 6))
   and step size (1 <= d <= 6 vs 7 <= d <= 14).
-/

namespace OMA.R_Green14_W_3_14_R2_H2_R1

/-- Case 1 (sparse reflected support, small step 1 <= d <= 6): if a coloring c of 0..185 satisfies
the length-175 and length-184 sliding-window palindromic constraints, global red density 13..94,
and has a central reflected 14-progression with 1 <= d <= 6 and min(|A|, |B|) <= 5, then c contains
a monochromatic red 3-AP or blue 14-AP. -/
def H1 : Prop :=
  ∀ c : Nat → Bool,
    (∀ n o : Nat, n = 175 ∨ n = 184 → o + n ≤ 186 →
      (∃ a d : Nat, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : Nat, 0 < d ∧ a + 13 * d < n ∧ ∀ t ≤ 13,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    13 ≤ ((Finset.range 186).filter (fun k => c k = true)).card →
    ((Finset.range 186).filter (fun k => c k = true)).card ≤ 94 →
    (∃ (a d : Nat) (A B : Finset (Fin 14)),
      0 < a ∧ a + 13 * d ≤ 184 ∧ 1 ≤ d ∧ d ≤ 6 ∧
      (∀ i : Fin 14, i ∈ A ↔ c (a + i.val * d) = true) ∧
      (∀ i : Fin 14, i ∈ B ↔ c (185 - (a + i.val * d)) = true) ∧
      Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
      (∀ i j k : Fin 14, i.val < j.val → i.val + k.val = 2 * j.val →
        ¬ (i ∈ A ∧ j ∈ A ∧ k ∈ A) ∧ ¬ (i ∈ B ∧ j ∈ B ∧ k ∈ B)) ∧
      (∀ i j : Fin 14, 2 * a + (i.val + j.val) * d = 185 → d % 2 = 1 ∧ (i ∈ A ↔ j ∈ B)) ∧
      A.card + B.card ≤ 12 ∧ (A.card ≤ 5 ∨ B.card ≤ 5)) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13) * d < 186 ∧
      ∀ t ≤ (if b then 2 else 13), c (a + t * d) = b

/-- Case 2 (sparse reflected support, large step 7 <= d <= 14): same structural invariants as H1
with central progression step size 7 <= d <= 14 and min(|A|, |B|) <= 5. -/
def H2 : Prop :=
  ∀ c : Nat → Bool,
    (∀ n o : Nat, n = 175 ∨ n = 184 → o + n ≤ 186 →
      (∃ a d : Nat, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : Nat, 0 < d ∧ a + 13 * d < n ∧ ∀ t ≤ 13,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    13 ≤ ((Finset.range 186).filter (fun k => c k = true)).card →
    ((Finset.range 186).filter (fun k => c k = true)).card ≤ 94 →
    (∃ (a d : Nat) (A B : Finset (Fin 14)),
      0 < a ∧ a + 13 * d ≤ 184 ∧ 7 ≤ d ∧ d ≤ 14 ∧
      (∀ i : Fin 14, i ∈ A ↔ c (a + i.val * d) = true) ∧
      (∀ i : Fin 14, i ∈ B ↔ c (185 - (a + i.val * d)) = true) ∧
      Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
      (∀ i j k : Fin 14, i.val < j.val → i.val + k.val = 2 * j.val →
        ¬ (i ∈ A ∧ j ∈ A ∧ k ∈ A) ∧ ¬ (i ∈ B ∧ j ∈ B ∧ k ∈ B)) ∧
      (∀ i j : Fin 14, 2 * a + (i.val + j.val) * d = 185 → d % 2 = 1 ∧ (i ∈ A ↔ j ∈ B)) ∧
      A.card + B.card ≤ 12 ∧ (A.card ≤ 5 ∨ B.card ≤ 5)) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13) * d < 186 ∧
      ∀ t ≤ (if b then 2 else 13), c (a + t * d) = b

/-- Case 3 (saturated (6, 6) two-hole reflected support, small step 1 <= d <= 6): A and B each have
cardinality 6 with unique shared blue-blue holes h1 < h2 obeying h1 <= 8, 5 <= h2, h2 <= h1 + 9. -/
def H3 : Prop :=
  ∀ c : Nat → Bool,
    (∀ n o : Nat, n = 175 ∨ n = 184 → o + n ≤ 186 →
      (∃ a d : Nat, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : Nat, 0 < d ∧ a + 13 * d < n ∧ ∀ t ≤ 13,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    13 ≤ ((Finset.range 186).filter (fun k => c k = true)).card →
    ((Finset.range 186).filter (fun k => c k = true)).card ≤ 94 →
    (∃ (a d : Nat) (A B : Finset (Fin 14)),
      0 < a ∧ a + 13 * d ≤ 184 ∧ 1 ≤ d ∧ d ≤ 6 ∧
      (∀ i : Fin 14, i ∈ A ↔ c (a + i.val * d) = true) ∧
      (∀ i : Fin 14, i ∈ B ↔ c (185 - (a + i.val * d)) = true) ∧
      Disjoint A B ∧ A.card = 6 ∧ B.card = 6 ∧
      (∀ i j k : Fin 14, i.val < j.val → i.val + k.val = 2 * j.val →
        ¬ (i ∈ A ∧ j ∈ A ∧ k ∈ A) ∧ ¬ (i ∈ B ∧ j ∈ B ∧ k ∈ B)) ∧
      (∀ i j : Fin 14, 2 * a + (i.val + j.val) * d = 185 → d % 2 = 1 ∧ (i ∈ A ↔ j ∈ B)) ∧
      (∃ h₁ h₂ : Fin 14, h₁ < h₂ ∧ h₁.val ≤ 8 ∧ 5 ≤ h₂.val ∧ h₂.val ≤ h₁.val + 9 ∧
        ∀ i : Fin 14, (i ∉ A ∧ i ∉ B) ↔ (i = h₁ ∨ i = h₂))) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13) * d < 186 ∧
      ∀ t ≤ (if b then 2 else 13), c (a + t * d) = b

/-- Case 4 (saturated (6, 6) two-hole reflected support, large step 7 <= d <= 14): A and B each have
cardinality 6 with unique shared blue-blue holes h1 < h2 obeying h1 <= 8, 5 <= h2, h2 <= h1 + 9. -/
def H4 : Prop :=
  ∀ c : Nat → Bool,
    (∀ n o : Nat, n = 175 ∨ n = 184 → o + n ≤ 186 →
      (∃ a d : Nat, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : Nat, 0 < d ∧ a + 13 * d < n ∧ ∀ t ≤ 13,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    13 ≤ ((Finset.range 186).filter (fun k => c k = true)).card →
    ((Finset.range 186).filter (fun k => c k = true)).card ≤ 94 →
    (∃ (a d : Nat) (A B : Finset (Fin 14)),
      0 < a ∧ a + 13 * d ≤ 184 ∧ 7 ≤ d ∧ d ≤ 14 ∧
      (∀ i : Fin 14, i ∈ A ↔ c (a + i.val * d) = true) ∧
      (∀ i : Fin 14, i ∈ B ↔ c (185 - (a + i.val * d)) = true) ∧
      Disjoint A B ∧ A.card = 6 ∧ B.card = 6 ∧
      (∀ i j k : Fin 14, i.val < j.val → i.val + k.val = 2 * j.val →
        ¬ (i ∈ A ∧ j ∈ A ∧ k ∈ A) ∧ ¬ (i ∈ B ∧ j ∈ B ∧ k ∈ B)) ∧
      (∀ i j : Fin 14, 2 * a + (i.val + j.val) * d = 185 → d % 2 = 1 ∧ (i ∈ A ↔ j ∈ B)) ∧
      (∃ h₁ h₂ : Fin 14, h₁ < h₂ ∧ h₁.val ≤ 8 ∧ 5 ≤ h₂.val ∧ h₂.val ≤ h₁.val + 9 ∧
        ∀ i : Fin 14, (i ∉ A ∧ i ∉ B) ↔ (i = h₁ ∨ i = h₂))) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13) * d < 186 ∧
      ∀ t ≤ (if b then 2 else 13), c (a + t * d) = b

section BitCertificates

private def packBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => (if f 0 then 1 else 0) + 2 * packBits k (fun i => f (i + 1))

private lemma packBits_lt : ∀ (n : Nat) (f : Nat → Bool), packBits n f < 2 ^ n
  | 0, _ => by simp [packBits]
  | k + 1, f => by
    have ih := packBits_lt k (fun i => f (i + 1))
    simp only [packBits, Nat.pow_succ]
    split_ifs <;> omega

private lemma testBit_packBits : ∀ (n : Nat) (f : Nat → Bool) (i : Nat),
    i < n → (packBits n f).testBit i = f i
  | 0, _, _, hi => by omega
  | k + 1, f, 0, _ => by
    simp only [packBits, Nat.testBit_zero]
    cases f 0 <;> simp
  | k + 1, f, j + 1, hi => by
    simp only [packBits]
    rw [Nat.testBit_succ]
    have hdiv : ((if f 0 then 1 else 0) + 2 * packBits k (fun r => f (r + 1))) / 2 =
        packBits k (fun r => f (r + 1)) := by
      split_ifs <;> omega
    rw [hdiv]
    exact testBit_packBits k (fun r => f (r + 1)) j (by omega)

private def apTriples (n : Nat) : List (Nat × Nat × Nat) :=
  (List.range n).flatMap fun u =>
    (List.range n).filterMap fun s =>
      let d := s + 1
      if u + 2 * d < n then some (u, u + d, u + 2 * d) else none

private lemma mem_apTriples {n u v w : Nat} (h : (u, v, w) ∈ apTriples n) :
    u < v ∧ u + w = 2 * v ∧ w < n := by
  simp only [apTriples, List.mem_flatMap, List.mem_range, List.mem_filterMap] at h
  rcases h with ⟨a, _, s, _, hif⟩
  split_ifs at hif with hlt
  simp only [Option.some.injEq, Prod.mk.injEq] at hif
  rcases hif with ⟨rfl, rfl, rfl⟩
  omega

private def allBits : Nat → Nat → (Nat → Bool) → Bool
  | 0, acc, p => p acc
  | k + 1, acc, p => allBits k (2 * acc) p && allBits k (2 * acc + 1) p

private lemma allBits_spec : ∀ (k acc : Nat) (p : Nat → Bool),
    allBits k acc p = true → ∀ x < 2 ^ k, p (acc * 2 ^ k + x) = true
  | 0, acc, p, h, x, hx => by
    have hx0 : x = 0 := by omega
    subst hx0
    simpa [allBits] using h
  | k + 1, acc, p, h, x, hx => by
    simp only [allBits, Bool.and_eq_true] at h
    by_cases hlt : x < 2 ^ k
    · have h1 := allBits_spec k (2 * acc) p h.1 x hlt
      have heq : 2 * acc * 2 ^ k + x = acc * 2 ^ (k + 1) + x := by ring
      rwa [heq] at h1
    · have hsub : x - 2 ^ k < 2 ^ k := by
        rw [Nat.pow_succ] at hx
        omega
      have h2 := allBits_spec k (2 * acc + 1) p h.2 (x - 2 ^ k) hsub
      have heq : (2 * acc + 1) * 2 ^ k + (x - 2 ^ k) = acc * 2 ^ (k + 1) + x := by
        have hge : 2 ^ k ≤ x := by omega
        calc (2 * acc + 1) * 2 ^ k + (x - 2 ^ k)
            = acc * (2 ^ k * 2) + (2 ^ k + (x - 2 ^ k)) := by ring
          _ = acc * 2 ^ (k + 1) + x := by rw [← Nat.pow_succ, Nat.add_sub_of_le hge]
      rwa [heq] at h2

private lemma allBits_zero {k : Nat} {p : Nat → Bool}
    (h : allBits k 0 p = true) {x : Nat} (hx : x < 2 ^ k) : p x = true := by
  simpa using allBits_spec k 0 p h x hx

private def hasTrueTriple8 (m : Nat) : Bool :=
  (apTriples 8).any fun (u, v, w) => m.testBit u && m.testBit v && m.testBit w

private def cardTrue8 (m : Nat) : Nat :=
  Bool.toNat (m.testBit 0) + Bool.toNat (m.testBit 1) +
  Bool.toNat (m.testBit 2) + Bool.toNat (m.testBit 3) +
  Bool.toNat (m.testBit 4) + Bool.toNat (m.testBit 5) +
  Bool.toNat (m.testBit 6) + Bool.toNat (m.testBit 7)

private lemma a3_8_all :
    allBits 8 0 (fun m => hasTrueTriple8 m || Nat.ble (cardTrue8 m) 4) = true := rfl

private def mono9Check (m : Nat) : Bool :=
  (apTriples 9).any fun (u, v, w) =>
    (m.testBit u && m.testBit v && m.testBit w) ||
    (!m.testBit u && !m.testBit v && !m.testBit w)

private lemma w33_9_all : allBits 9 0 mono9Check = true := rfl

private def punc14Check (h : Nat) (m : Nat) : Bool :=
  (apTriples 14).any fun (u, v, w) =>
    !(u == h) && !(v == h) && !(w == h) &&
      ((m.testBit u && m.testBit v && m.testBit w) ||
       (!m.testBit u && !m.testBit v && !m.testBit w))

private lemma punc_5_all :
    allBits 14 0 (fun m => m.testBit 5 || punc14Check 5 m) = true := by decide +kernel

private lemma punc_6_all :
    allBits 14 0 (fun m => m.testBit 6 || punc14Check 6 m) = true := by decide +kernel

private lemma punc_7_all :
    allBits 14 0 (fun m => m.testBit 7 || punc14Check 7 m) = true := by decide +kernel

private lemma punc_8_all :
    allBits 14 0 (fun m => m.testBit 8 || punc14Check 8 m) = true := by decide +kernel

end BitCertificates

section CombinatorialReduction

open scoped Classical

private lemma card_filter_eq_sum_toNat (s : Finset Nat) (c : Nat → Bool) :
    (s.filter (fun k => c k = true)).card = ∑ k ∈ s, Bool.toNat (c k) := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases c k <;> simp

private lemma block8_sum_le_four (c : Nat → Bool)
    (hNoRed : ∀ a d : Nat, 0 < d → a + 2 * d < 186 → ¬ (∀ t ≤ 2, c (a + t * d) = true))
    (o : Nat) (ho : o + 8 ≤ 186) :
    ∑ r ∈ Finset.range 8, Bool.toNat (c (o + r)) ≤ 4 := by
  let f : Nat → Bool := fun r => c (o + r)
  let m : Nat := packBits 8 f
  have hm_lt : m < 2 ^ 8 := packBits_lt 8 f
  have hsum : ∑ r ∈ Finset.range 8, Bool.toNat (c (o + r)) = cardTrue8 m := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, cardTrue8]
    repeat' rw [testBit_packBits 8 f _ (by omega)]
  rw [hsum]
  have hcert := allBits_zero a3_8_all hm_lt
  simp only [Bool.or_eq_true, Nat.ble_eq] at hcert
  rcases hcert with htrue | hle
  · exfalso
    simp only [hasTrueTriple8, List.any_eq_true, Bool.and_eq_true] at htrue
    rcases htrue with ⟨⟨u, v, w⟩, hmem, ⟨hu, hv⟩, hw⟩
    obtain ⟨huv, huw, hw8⟩ := mem_apTriples hmem
    rw [testBit_packBits 8 f u (by omega)] at hu
    rw [testBit_packBits 8 f v (by omega)] at hv
    rw [testBit_packBits 8 f w (by omega)] at hw
    have hd : 0 < v - u := by omega
    apply hNoRed (o + u) (v - u) hd (by omega)
    intro t ht
    interval_cases t
    · simpa [f] using hu
    · have heq : o + u + 1 * (v - u) = o + v := by omega
      rw [heq]
      exact hv
    · have heq : o + u + 2 * (v - u) = o + w := by omega
      rw [heq]
      exact hw
  · exact hle

private lemma red_count_le_94 (c : Nat → Bool)
    (hNoRed : ∀ a d : Nat, 0 < d → a + 2 * d < 186 → ¬ (∀ t ≤ 2, c (a + t * d) = true)) :
    ((Finset.range 186).filter (fun k => c k = true)).card ≤ 94 := by
  rw [card_filter_eq_sum_toNat]
  have hblocks : ∀ K : Nat, K ≤ 23 →
      ∑ k ∈ Finset.range (8 * K), Bool.toNat (c k) ≤ 4 * K := by
    intro K
    induction K with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hsplit : 8 * (k + 1) = 8 * k + 8 := by omega
      rw [hsplit, Finset.sum_range_add]
      have hblk := block8_sum_le_four c hNoRed (8 * k) (by omega)
      omega
  have h184 : ∑ k ∈ Finset.range 184, Bool.toNat (c k) ≤ 92 := by
    simpa using hblocks 23 (by omega)
  have htail : ∑ r ∈ Finset.range 2, Bool.toNat (c (184 + r)) ≤ 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h0 : Bool.toNat (c (184 + 0)) ≤ 1 := Bool.toNat_le (c (184 + 0))
    have h1 : Bool.toNat (c (184 + 1)) ≤ 1 := Bool.toNat_le (c (184 + 1))
    omega
  rw [show (186 : Nat) = 184 + 2 from rfl, Finset.sum_range_add]
  omega

private lemma block14_sum_pos (c : Nat → Bool)
    (hNoBlue : ∀ a d : Nat, 0 < d → a + 13 * d < 186 → ¬ (∀ t ≤ 13, c (a + t * d) = false))
    (o : Nat) (ho : o + 14 ≤ 186) :
    1 ≤ ∑ r ∈ Finset.range 14, Bool.toNat (c (o + r)) := by
  by_contra hlt
  have hzero : ∑ r ∈ Finset.range 14, Bool.toNat (c (o + r)) = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at hzero
  apply hNoBlue o 1 (by omega) (by omega)
  intro t ht
  have hmem : t ∈ Finset.range 14 := Finset.mem_range.mpr (by omega)
  have ht0 := hzero t hmem
  rw [mul_one]
  cases hc : c (o + t)
  · rfl
  · simp [hc] at ht0

private lemma red_count_ge_13 (c : Nat → Bool)
    (hNoBlue : ∀ a d : Nat, 0 < d → a + 13 * d < 186 → ¬ (∀ t ≤ 13, c (a + t * d) = false)) :
    13 ≤ ((Finset.range 186).filter (fun k => c k = true)).card := by
  rw [card_filter_eq_sum_toNat]
  have hblocks : ∀ K : Nat, K ≤ 13 →
      K ≤ ∑ k ∈ Finset.range (14 * K), Bool.toNat (c k) := by
    intro K
    induction K with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hsplit : 14 * (k + 1) = 14 * k + 14 := by omega
      rw [hsplit, Finset.sum_range_add]
      have hpos := block14_sum_pos c hNoBlue (14 * k) (by omega)
      omega
  have h182 : 13 ≤ ∑ k ∈ Finset.range 182, Bool.toNat (c k) := by
    simpa using hblocks 13 (by omega)
  rw [show (186 : Nat) = 182 + 4 from rfl, Finset.sum_range_add]
  omega

private lemma w33_interval_contra (A B : Finset (Fin 14))
    (hNo3 : ∀ i j k : Fin 14, i.val < j.val → i.val + k.val = 2 * j.val →
      ¬ (i ∈ A ∧ j ∈ A ∧ k ∈ A) ∧ ¬ (i ∈ B ∧ j ∈ B ∧ k ∈ B))
    (o : Nat) (ho : o + 9 ≤ 14)
    (hcov : ∀ r : Nat, (hr : r < 9) → (⟨o + r, by omega⟩ : Fin 14) ∈ A ∪ B) :
    False := by
  let f : Nat → Bool := fun r =>
    if hr : r < 9 then decide ((⟨o + r, by omega⟩ : Fin 14) ∈ A) else false
  let m : Nat := packBits 9 f
  have hm := allBits_zero w33_9_all (packBits_lt 9 f)
  simp only [mono9Check, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true'] at hm
  rcases hm with ⟨⟨u, v, w⟩, hmem, hcol⟩
  obtain ⟨huv, huw, hw9⟩ := mem_apTriples hmem
  have hu_lt : u < 9 := by omega
  have hv_lt : v < 9 := by omega
  rw [testBit_packBits 9 f u hu_lt] at hcol
  rw [testBit_packBits 9 f v hv_lt] at hcol
  rw [testBit_packBits 9 f w hw9] at hcol
  simp only [f, dif_pos hu_lt, dif_pos hv_lt, dif_pos hw9,
    decide_eq_true_eq, decide_eq_false_iff_not] at hcol
  let iu : Fin 14 := ⟨o + u, by omega⟩
  let iv : Fin 14 := ⟨o + v, by omega⟩
  let iw : Fin 14 := ⟨o + w, by omega⟩
  have hno := hNo3 iu iv iw (by simp [iu, iv]; omega) (by simp [iu, iv, iw]; omega)
  rcases hcol with ⟨⟨huA, hvA⟩, hwA⟩ | ⟨⟨huNA, hvNA⟩, hwNA⟩
  · exact hno.1 ⟨huA, hvA, hwA⟩
  · have huB : iu ∈ B := by
      rcases Finset.mem_union.mp (hcov u hu_lt) with h | h
      · exact absurd h huNA
      · exact h
    have hvB : iv ∈ B := by
      rcases Finset.mem_union.mp (hcov v hv_lt) with h | h
      · exact absurd h hvNA
      · exact h
    have hwB : iw ∈ B := by
      rcases Finset.mem_union.mp (hcov w hw9) with h | h
      · exact absurd h hwNA
      · exact h
    exact hno.2 ⟨huB, hvB, hwB⟩

private lemma punctured_14_contra (A B : Finset (Fin 14))
    (hNo3 : ∀ i j k : Fin 14, i.val < j.val → i.val + k.val = 2 * j.val →
      ¬ (i ∈ A ∧ j ∈ A ∧ k ∈ A) ∧ ¬ (i ∈ B ∧ j ∈ B ∧ k ∈ B))
    (h : Fin 14)
    (hcov : ∀ i : Fin 14, i ≠ h → i ∈ A ∪ B) :
    False := by
  by_cases hh4 : h.val ≤ 4
  · refine w33_interval_contra A B hNo3 5 (by omega) ?_
    intro r hr
    apply hcov
    intro heq
    have hv : 5 + r = h.val := congrArg Fin.val heq
    omega
  · by_cases hh9 : 9 ≤ h.val
    · refine w33_interval_contra A B hNo3 0 (by omega) ?_
      intro r hr
      apply hcov
      intro heq
      have hv : 0 + r = h.val := congrArg Fin.val heq
      omega
    · let f : Nat → Bool := fun r =>
        if hr : r < 14 then
          if r = h.val then false else decide ((⟨r, hr⟩ : Fin 14) ∈ A)
        else false
      let m : Nat := packBits 14 f
      have hm_lt : m < 2 ^ 14 := packBits_lt 14 f
      have hbit_h : m.testBit h.val = false := by
        rw [testBit_packBits 14 f h.val h.isLt]
        simp [f, h.isLt]
      have hpunc : punc14Check h.val m = true := by
        have hlt9 : h.val < 9 := by omega
        have hge5 : 5 ≤ h.val := by omega
        interval_cases hval : h.val
        · have hc := allBits_zero punc_5_all hm_lt
          have hb : m.testBit 5 = false := by simpa [hval] using hbit_h
          simpa [hb] using hc
        · have hc := allBits_zero punc_6_all hm_lt
          have hb : m.testBit 6 = false := by simpa [hval] using hbit_h
          simpa [hb] using hc
        · have hc := allBits_zero punc_7_all hm_lt
          have hb : m.testBit 7 = false := by simpa [hval] using hbit_h
          simpa [hb] using hc
        · have hc := allBits_zero punc_8_all hm_lt
          have hb : m.testBit 8 = false := by simpa [hval] using hbit_h
          simpa [hb] using hc
      simp only [punc14Check, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hpunc
      rcases hpunc with ⟨⟨u, v, w⟩, hmem, ⟨⟨⟨hu_ne, hv_ne⟩, hw_ne⟩, hcol⟩⟩
      obtain ⟨huv, huw, hw14⟩ := mem_apTriples hmem
      have hu14 : u < 14 := by omega
      have hv14 : v < 14 := by omega
      rw [testBit_packBits 14 f u hu14, testBit_packBits 14 f v hv14,
        testBit_packBits 14 f w hw14] at hcol
      simp only [f, dif_pos hu14, dif_pos hv14, dif_pos hw14,
        if_neg hu_ne, if_neg hv_ne, if_neg hw_ne,
        decide_eq_true_eq, decide_eq_false_iff_not] at hcol
      let iu : Fin 14 := ⟨u, hu14⟩
      let iv : Fin 14 := ⟨v, hv14⟩
      let iw : Fin 14 := ⟨w, hw14⟩
      have hno := hNo3 iu iv iw huv huw
      rcases hcol with ⟨⟨huA, hvA⟩, hwA⟩ | ⟨⟨huNA, hvNA⟩, hwNA⟩
      · exact hno.1 ⟨huA, hvA, hwA⟩
      · have huB : iu ∈ B := by
          have hne : iu ≠ h := fun e => hu_ne (congrArg Fin.val e)
          rcases Finset.mem_union.mp (hcov iu hne) with hA | hB
          · exact absurd hA huNA
          · exact hB
        have hvB : iv ∈ B := by
          have hne : iv ≠ h := fun e => hv_ne (congrArg Fin.val e)
          rcases Finset.mem_union.mp (hcov iv hne) with hA | hB
          · exact absurd hA hvNA
          · exact hB
        have hwB : iw ∈ B := by
          have hne : iw ≠ h := fun e => hw_ne (congrArg Fin.val e)
          rcases Finset.mem_union.mp (hcov iw hne) with hA | hB
          · exact absurd hA hwNA
          · exact hB
        exact hno.2 ⟨huB, hvB, hwB⟩

private lemma card_sum_le_12_and_two_holes (A B : Finset (Fin 14))
    (hDisj : Disjoint A B)
    (hNo3 : ∀ i j k : Fin 14, i.val < j.val → i.val + k.val = 2 * j.val →
      ¬ (i ∈ A ∧ j ∈ A ∧ k ∈ A) ∧ ¬ (i ∈ B ∧ j ∈ B ∧ k ∈ B)) :
    A.card + B.card ≤ 12 ∧
      (A.card = 6 → B.card = 6 →
        ∃ h₁ h₂ : Fin 14, h₁ < h₂ ∧ h₁.val ≤ 8 ∧ 5 ≤ h₂.val ∧ h₂.val ≤ h₁.val + 9 ∧
          ∀ i : Fin 14, (i ∉ A ∧ i ∉ B) ↔ (i = h₁ ∨ i = h₂)) := by
  let U : Finset (Fin 14) := Finset.univ \ (A ∪ B)
  have hU_ge2 : 2 ≤ U.card := by
    by_contra hlt2
    have hle1 : U.card ≤ 1 := by omega
    interval_cases hcard : U.card
    · rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
      exact punctured_14_contra A B hNo3 ⟨0, by omega⟩ (fun i _ => hcard (Finset.mem_univ i))
    · obtain ⟨h, hh⟩ := Finset.card_eq_one.mp hcard
      refine punctured_14_contra A B hNo3 h ?_
      intro i hi
      by_contra hnot
      have hiU : i ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩
      rw [hh, Finset.mem_singleton] at hiU
      exact hi hiU
  have hunion_le : (A ∪ B).card ≤ 14 := by
    simpa using Finset.card_le_univ (A ∪ B)
  have hunion_eq : (A ∪ B).card = A.card + B.card :=
    Finset.card_union_of_disjoint hDisj
  have hU_card : U.card = 14 - (A.card + B.card) := by
    have hsdiff : U.card = (Finset.univ : Finset (Fin 14)).card - ((A ∪ B) ∩ Finset.univ).card :=
      Finset.card_sdiff
    have huniv : (Finset.univ : Finset (Fin 14)).card = 14 := by simp
    rw [hsdiff, Finset.inter_univ, huniv, hunion_eq]
  have hsum_le12 : A.card + B.card ≤ 12 := by omega
  refine ⟨hsum_le12, ?_⟩
  intro hA6 hB6
  have hU2 : U.card = 2 := by omega
  obtain ⟨x, y, hxy, hU_pair⟩ := Finset.card_eq_two.mp hU2
  have hex : ∃ h₁ h₂ : Fin 14, h₁ < h₂ ∧ U = {h₁, h₂} := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨x, y, hlt, hU_pair⟩
    · exact ⟨y, x, hgt, by rw [hU_pair, Finset.pair_comm]⟩
  rcases hex with ⟨h₁, h₂, hlt, hU_eq⟩
  have hmemU : ∀ i : Fin 14, (i ∉ A ∧ i ∉ B) ↔ (i = h₁ ∨ i = h₂) := by
    intro i
    have h1 : (i ∉ A ∧ i ∉ B) ↔ i ∈ U := by
      simp [U, Finset.mem_sdiff, Finset.mem_union, not_or]
    rw [h1, hU_eq, Finset.mem_insert, Finset.mem_singleton]
  have hh1_le8 : h₁.val ≤ 8 := by
    by_contra hh1_gt
    refine w33_interval_contra A B hNo3 0 (by omega) ?_
    intro r hr
    by_contra hnot
    rw [Finset.mem_union, not_or, hmemU] at hnot
    rcases hnot with heq | heq
    · have hv : 0 + r = h₁.val := congrArg Fin.val heq
      omega
    · have hv : 0 + r = h₂.val := congrArg Fin.val heq
      have hltv : h₁.val < h₂.val := hlt
      omega
  have hh2_ge5 : 5 ≤ h₂.val := by
    by_contra hh2_lt
    refine w33_interval_contra A B hNo3 5 (by omega) ?_
    intro r hr
    by_contra hnot
    rw [Finset.mem_union, not_or, hmemU] at hnot
    rcases hnot with heq | heq
    · have hv : 5 + r = h₁.val := congrArg Fin.val heq
      have hltv : h₁.val < h₂.val := hlt
      omega
    · have hv : 5 + r = h₂.val := congrArg Fin.val heq
      omega
  have hh2_gap : h₂.val ≤ h₁.val + 9 := by
    by_contra hgap
    have hh2_lt14 : h₂.val < 14 := h₂.isLt
    refine w33_interval_contra A B hNo3 (h₁.val + 1) (by omega) ?_
    intro r hr
    by_contra hnot
    rw [Finset.mem_union, not_or, hmemU] at hnot
    rcases hnot with heq | heq
    · have hv : h₁.val + 1 + r = h₁.val := congrArg Fin.val heq
      omega
    · have hv : h₁.val + 1 + r = h₂.val := congrArg Fin.val heq
      omega
  exact ⟨h₁, h₂, hlt, hh1_le8, hh2_ge5, hh2_gap, hmemU⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_14_R2.H2 := by
  intro h1 h2 h3 h4 c hwin
  by_contra hNoMono
  have hNoRed : ∀ a d : Nat, 0 < d → a + 2 * d < 186 → ¬ (∀ t ≤ 2, c (a + t * d) = true) := by
    intro a d hd hab hall
    exact hNoMono ⟨true, a, d, hd, by simpa using hab, by simpa using hall⟩
  have hNoBlue : ∀ a d : Nat, 0 < d → a + 13 * d < 186 → ¬ (∀ t ≤ 13, c (a + t * d) = false) := by
    intro a d hd hab hall
    exact hNoMono ⟨false, a, d, hd, by simpa using hab, by simpa using hall⟩
  have hRedGe13 : 13 ≤ ((Finset.range 186).filter (fun k => c k = true)).card :=
    red_count_ge_13 c hNoBlue
  have hRedLe94 : ((Finset.range 186).filter (fun k => c k = true)).card ≤ 94 :=
    red_count_le_94 c hNoRed
  obtain ⟨_, ⟨a₀, d, hd_pos, ha₀_lt, hblue_pair⟩⟩ := hwin 184 1 (Or.inr rfl) (by omega)
  let a : Nat := a₀ + 1
  have ha_pos : 0 < a := by omega
  have ha_bound : a + 13 * d ≤ 184 := by omega
  have hd_ge1 : 1 ≤ d := hd_pos
  have hd_le14 : d ≤ 14 := by omega
  let A : Finset (Fin 14) := Finset.univ.filter (fun i : Fin 14 => c (a + i.val * d) = true)
  let B : Finset (Fin 14) := Finset.univ.filter (fun i : Fin 14 => c (185 - (a + i.val * d)) = true)
  have hmemA : ∀ i : Fin 14, i ∈ A ↔ c (a + i.val * d) = true := by
    intro i
    simp [A]
  have hmemB : ∀ i : Fin 14, i ∈ B ↔ c (185 - (a + i.val * d)) = true := by
    intro i
    simp [B]
  have hDisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    rw [hmemA] at hiA
    rw [hmemB] at hiB
    have hi13 : i.val ≤ 13 := by omega
    have hbp := hblue_pair i.val hi13
    have heq1 : 1 + (a₀ + i.val * d) = a + i.val * d := by omega
    have heq2 : 1 + (184 - 1 - (a₀ + i.val * d)) = 185 - (a + i.val * d) := by
      have : i.val * d ≤ 13 * d := Nat.mul_le_mul_right d hi13
      omega
    rw [heq1, heq2] at hbp
    rcases hbp with hf | hf
    · rw [hiA] at hf; cases hf
    · rw [hiB] at hf; cases hf
  have hANonempty : A.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    apply hNoBlue a d hd_pos (by omega)
    intro t ht
    let it : Fin 14 := ⟨t, by omega⟩
    have hnotA : it ∉ A := by simp [hEmpty]
    rw [hmemA] at hnotA
    cases hc : c (a + t * d)
    · rfl
    · exact absurd hc hnotA
  have hBNonempty : B.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    let b0 : Nat := 185 - (a + 13 * d)
    apply hNoBlue b0 d hd_pos (by omega)
    intro t ht
    let it : Fin 14 := ⟨13 - t, by omega⟩
    have hnotB : it ∉ B := by simp [hEmpty]
    rw [hmemB] at hnotB
    have hpos_eq : 185 - (a + (13 - t) * d) = b0 + t * d := by
      have hsub : (13 - t) * d + t * d = 13 * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel ht]
      omega
    change ¬ (c (185 - (a + (13 - t) * d)) = true) at hnotB
    rw [hpos_eq] at hnotB
    cases hc : c (b0 + t * d)
    · rfl
    · exact absurd hc hnotB
  have hNo3 : ∀ i j k : Fin 14, i.val < j.val → i.val + k.val = 2 * j.val →
      ¬ (i ∈ A ∧ j ∈ A ∧ k ∈ A) ∧ ¬ (i ∈ B ∧ j ∈ B ∧ k ∈ B) := by
    intro i j k hij hijk
    let s : Nat := j.val - i.val
    have hs_pos : 0 < s := by omega
    have hk_lt : k.val < 14 := k.isLt
    have hk_le13 : k.val ≤ 13 := by omega
    have hkd_le : k.val * d ≤ 13 * d := Nat.mul_le_mul_right d hk_le13
    constructor
    · rintro ⟨hiA, hjA, hkA⟩
      rw [hmemA] at hiA hjA hkA
      apply hNoRed (a + i.val * d) (s * d) (Nat.mul_pos hs_pos hd_pos)
      · have h2s : i.val + 2 * s = k.val := by omega
        have hcalc : (a + i.val * d) + 2 * (s * d) = a + k.val * d := by
          calc (a + i.val * d) + 2 * (s * d)
              = a + (i.val + 2 * s) * d := by ring
            _ = a + k.val * d := by rw [h2s]
        omega
      · intro t ht
        interval_cases t
        · simpa using hiA
        · have hj_eq : i.val + s = j.val := by omega
          have hcalc : (a + i.val * d) + 1 * (s * d) = a + j.val * d := by
            calc (a + i.val * d) + 1 * (s * d)
                = a + (i.val + s) * d := by ring
              _ = a + j.val * d := by rw [hj_eq]
          rw [hcalc]
          exact hjA
        · have hk_eq : i.val + 2 * s = k.val := by omega
          have hcalc : (a + i.val * d) + 2 * (s * d) = a + k.val * d := by
            calc (a + i.val * d) + 2 * (s * d)
                = a + (i.val + 2 * s) * d := by ring
              _ = a + k.val * d := by rw [hk_eq]
          rw [hcalc]
          exact hkA
    · rintro ⟨hiB, hjB, hkB⟩
      rw [hmemB] at hiB hjB hkB
      let r0 : Nat := 185 - (a + k.val * d)
      apply hNoRed r0 (s * d) (Nat.mul_pos hs_pos hd_pos)
      · have h2s : i.val + 2 * s = k.val := by omega
        have hcalc : a + i.val * d + 2 * (s * d) = a + k.val * d := by
          calc a + i.val * d + 2 * (s * d)
              = a + (i.val + 2 * s) * d := by ring
            _ = a + k.val * d := by rw [h2s]
        omega
      · intro t ht
        interval_cases t
        · simpa [r0] using hkB
        · have hj_eq : j.val + s = k.val := by omega
          have hmul : j.val * d + s * d = k.val * d := by
            rw [← Nat.add_mul, hj_eq]
          have hcalc : r0 + 1 * (s * d) = 185 - (a + j.val * d) := by omega
          rw [hcalc]
          exact hjB
        · have hi_eq : i.val + 2 * s = k.val := by omega
          have hmul : i.val * d + 2 * (s * d) = k.val * d := by
            calc i.val * d + 2 * (s * d) = (i.val + 2 * s) * d := by ring
              _ = k.val * d := by rw [hi_eq]
          have hcalc : r0 + 2 * (s * d) = 185 - (a + i.val * d) := by omega
          rw [hcalc]
          exact hiB
  have hMirror : ∀ i j : Fin 14, 2 * a + (i.val + j.val) * d = 185 →
      d % 2 = 1 ∧ (i ∈ A ↔ j ∈ B) := by
    intro i j hsum
    have hodd_prod : ((i.val + j.val) * d) % 2 = 1 := by omega
    have hd_mod2 : d % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
      · have hmul0 : ((i.val + j.val) * d) % 2 = 0 := by
          rw [Nat.mul_mod, hd0, mul_zero, Nat.zero_mod]
        omega
      · exact hd1
    have hpos_eq : a + i.val * d = 185 - (a + j.val * d) := by
      have hmul : (i.val + j.val) * d = i.val * d + j.val * d := Nat.add_mul i.val j.val d
      omega
    refine ⟨hd_mod2, ?_⟩
    rw [hmemA, hmemB, hpos_eq]
  obtain ⟨hCardLe12, hTwoHoles⟩ := card_sum_le_12_and_two_holes A B hDisj hNo3
  by_cases hSparse : A.card ≤ 5 ∨ B.card ≤ 5
  · by_cases hd6 : d ≤ 6
    · exact hNoMono (h1 c hwin hRedGe13 hRedLe94
        ⟨a, d, A, B, ha_pos, ha_bound, hd_ge1, hd6, hmemA, hmemB,
          hDisj, hANonempty, hBNonempty, hNo3, hMirror, hCardLe12, hSparse⟩)
    · have hd7 : 7 ≤ d := by omega
      exact hNoMono (h2 c hwin hRedGe13 hRedLe94
        ⟨a, d, A, B, ha_pos, ha_bound, hd7, hd_le14, hmemA, hmemB,
          hDisj, hANonempty, hBNonempty, hNo3, hMirror, hCardLe12, hSparse⟩)
  · have hA6 : A.card = 6 := by omega
    have hB6 : B.card = 6 := by omega
    have hHoles := hTwoHoles hA6 hB6
    by_cases hd6 : d ≤ 6
    · exact hNoMono (h3 c hwin hRedGe13 hRedLe94
        ⟨a, d, A, B, ha_pos, ha_bound, hd_ge1, hd6, hmemA, hmemB,
          hDisj, hA6, hB6, hNo3, hMirror, hHoles⟩)
    · have hd7 : 7 ≤ d := by omega
      exact hNoMono (h4 c hwin hRedGe13 hRedLe94
        ⟨a, d, A, B, ha_pos, ha_bound, hd7, hd_le14, hmemA, hmemB,
          hDisj, hA6, hB6, hNo3, hMirror, hHoles⟩)

end CombinatorialReduction

end OMA.R_Green14_W_3_14_R2_H2_R1
