import OMAReductions.R_oeis_a000009_R8_H2_R1

/-!
# Divisor certificates for Sun's pentagonal partition question

Write p(n) for the ordinary partition count and q(n) for the number into distinct parts.
H1 brackets q(n) using alternating Euler sums of ordinary partition counts. The
two endpoints coincide once every relevant generalized pentagonal number is present.
H2 determines q(n) modulo four from representations of a smaller pentagonal index
as a generalized pentagonal number plus a positive square. It includes the original
index (h=0) and all allowed prime-square changes of its discriminant.

H3 involves only ordinary partition counts and finite arithmetic on indices and divisors.
For each candidate divisor it asks for one pair of truncations placing that divisor
outside the closed interval. Disjoint partition families give the preliminary
size bounds. An odd divisor of a primitive sum of two squares must be 1 modulo four.

Sources: Sun's question, https://mathoverflow.net/questions/498447 .
See OEIS A000009 and A386703, and Ono and Penniston, JCTA 92 (2000), 138–157.
Credit: @betaww
-/

namespace PartPentBounds

open OMA.S_oeis_a000009

/-- Two added ones give a partition outside the distinct partitions. -/
theorem distinct_add_previous_le (n : ℕ) (hn : 2 ≤ n) :
    strictPartitionCount n + partitionCount (n - 2) ≤ partitionCount n := by
  classical
  let appendOnes (P : Nat.Partition (n - 2)) : Nat.Partition n :=
    { parts := 1 ::ₘ 1 ::ₘ P.parts
      parts_pos := by
        intro i hi
        simp only [Multiset.mem_cons] at hi
        rcases hi with rfl | rfl | hi
        · decide
        · decide
        · exact P.parts_pos hi
      parts_sum := by
        simp only [Multiset.sum_cons, P.parts_sum]
        omega }
  have hcard : (Finset.univ : Finset (Nat.Partition (n - 2))).card ≤
      (Nat.Partition.distincts n)ᶜ.card := by
    apply Finset.card_le_card_of_injOn appendOnes
    · intro P _
      simp [appendOnes, Nat.Partition.distincts]
    · intro P _ Q _ h
      apply Nat.Partition.ext
      simpa [appendOnes] using congrArg Nat.Partition.parts h
  rw [Finset.card_univ] at hcard
  have htotal := Finset.card_add_card_compl (Nat.Partition.distincts n)
  unfold strictPartitionCount partitionCount
  omega

/-- The singleton partition and the increasing two-part partitions. -/
theorem half_le_distinct (n : ℕ) : (n - 1) / 2 + 1 ≤ strictPartitionCount n := by
  classical
  by_cases hn : n = 0
  · subst n
    change 1 ≤ (Nat.Partition.distincts 0).card
    apply Finset.one_le_card.mpr
    let empty : Nat.Partition 0 := ⟨0, by simp, rfl⟩
    exact ⟨empty, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Multiset.nodup_zero⟩⟩
  let J := Fin ((n - 1) / 2 + 1)
  have hsmall (j : J) : 2 * j.val < n := by
    have := j.isLt
    omega
  let split (j : J) : Nat.Partition n :=
    Nat.Partition.ofSums n ({j.val, n - j.val} : Multiset ℕ) (by
      have := hsmall j
      simp
      omega)
  have hcard : (Finset.univ : Finset J).card ≤ (Nat.Partition.distincts n).card := by
    apply Finset.card_le_card_of_injOn split
    · intro j _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change (({j.val, n - j.val} : Multiset ℕ).filter (fun x => x ≠ 0)).Nodup
      have hj := hsmall j
      apply Multiset.Nodup.filter
      change (j.val ::ₘ (n - j.val) ::ₘ 0).Nodup
      simp [show j.val ≠ n - j.val by omega]
    · intro i _ j _ h
      have hi := hsmall i
      have hj := hsmall j
      have hm : n - i.val ∈ (split i).parts := by
        simp [split, Nat.Partition.ofSums, show n - i.val ≠ 0 by omega]
      rw [h] at hm
      have hv : n - i.val = j.val ∨ n - i.val = n - j.val := by
        simpa [split, Nat.Partition.ofSums, show n - i.val ≠ 0 by omega] using hm
      apply Fin.ext
      omega
  simpa [J, strictPartitionCount] using hcard

end PartPentBounds

namespace OMA.R_oeis_a000009_R8_H2_R1_H2_R1
open OMA.S_oeis_a000009
open scoped Classical

/-- Alternating truncations at odd and even indices give lower and upper bounds. -/
def H1 : Prop := ∀ n r : ℕ,
  let S (M : ℕ) : ℤ := ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      if 2 * pentagonal j ≤ n then
        (j.negOnePow : ℤ) * (partitionCount (n - 2 * pentagonal j) : ℤ) else 0
  S (min (2*r+1) n.sqrt) ≤ (strictPartitionCount n : ℤ) ∧
    (strictPartitionCount n : ℤ) ≤ S (min (2*r) n.sqrt)

/-- A prime square can be removed from the discriminant before counting positive squares. -/
def H2 : Prop := ∀ h k : ℤ, (h = 0 ∨ (6*h+1).natAbs.Prime ∧
    (6*h+1).natAbs % 24 ∈ ([13,17,19,23] : List ℕ)) →
    (strictPartitionCount (pentagonal ((6*h+1)*k-h)) : ZMod 4) =
      ((h+k).negOnePow : ZMod 4) + 2 * (((Finset.Icc 1 (pentagonal k).sqrt).filter
        (fun s => ∃ j : ℤ, pentagonal k = pentagonal j + s^2)).card : ZMod 4)

/-- Separate admissible ordinary divisors using only ordinary partition counts. -/
def H3 : Prop := ∀ n : ℕ, 3000 < n → n ∈ Set.range pentagonal →
  ∀ d ∈ (partitionCount n).divisors, (n-1)/2+1 ≤ d →
  d + partitionCount (n-2) ≤ partitionCount n →
  (IsSquare (-1 : ZMod (partitionCount n)) → d % 4 = 1) →
  (∀ h k : ℤ, (h = 0 ∨ (6*h+1).natAbs.Prime ∧
      (6*h+1).natAbs % 24 ∈ ([13,17,19,23] : List ℕ)) →
      n = pentagonal ((6*h+1)*k-h) →
      (d : ZMod 4) = ((h+k).negOnePow : ZMod 4) +
        2 * (((Finset.Icc 1 (pentagonal k).sqrt).filter
          (fun s => ∃ j : ℤ, pentagonal k = pentagonal j + s^2)).card : ZMod 4)) →
  let S (M : ℕ) : ℤ := ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      if 2 * pentagonal j ≤ n then
        (j.negOnePow : ℤ) * (partitionCount (n - 2 * pentagonal j) : ℤ) else 0
  ∃ r ≤ (n.sqrt+1)/2,
    (d : ℤ) < S (min (2*r+1) n.sqrt) ∨ S (min (2*r) n.sqrt) < (d : ℤ)

/-- Strict separation is exact because both endpoints agree at the last permitted index. -/
theorem separation_iff (q d : ℤ) (s : ℕ) (S : ℕ → ℤ)
    (bounds : ∀ r : ℕ, S (min (2*r+1) s) ≤ q ∧ q ≤ S (min (2*r) s)) :
    (∃ r ≤ (s+1)/2, d < S (min (2*r+1) s) ∨ S (min (2*r) s) < d) ↔ d ≠ q := by
  constructor
  · rintro ⟨r, _, h | h⟩ eq
    · have := (bounds r).1
      omega
    · have := (bounds r).2
      omega
  · intro h
    let r := (s+1)/2
    have h0 : min (2*r) s = s := min_eq_right (by dsimp [r]; omega)
    have h1 : min (2*r+1) s = s := min_eq_right (by dsimp [r]; omega)
    have hb := bounds r
    rw [h0,h1] at hb
    exact ⟨r,le_rfl,by rw [h0,h1]; omega⟩

/-- Every odd divisor of a modulus admitting a square root of minus one is 1 modulo 4. -/
theorem odd_divisor_residue {d p : ℕ} (hd : d ∣ p) (ho : d % 2 = 1)
    (hs : IsSquare (-1 : ZMod p)) : d % 4 = 1 := by
  obtain ⟨x,y,he⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one
    (ZMod.isSquare_neg_one_of_dvd hd hs)
  have hc : (d : ZMod 4) = (x : ZMod 4)^2 + (y : ZMod 4)^2 := by
    simpa using congrArg (Nat.castRingHom (ZMod 4)) he
  have hz : ∀ u v : ZMod 4, u^2+v^2 ≠ 3 := by decide +kernel
  have not_three : d % 4 ≠ 3 := by
    intro h
    have hd3 : (d : ZMod 4) = 3 :=
      (ZMod.natCast_eq_natCast_iff' d 3 4).mpr h
    exact hz x y (hc.symm.trans hd3)
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000009_R8_H2_R1.H2 := by
  intro bounds residues separate n hn hpent _ hdiv
  let d := strictPartitionCount n
  let S (M : ℕ) : ℤ := ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      if 2 * pentagonal j ≤ n then
        (j.negOnePow : ℤ) * (partitionCount (n - 2 * pentagonal j) : ℤ) else 0
  have hd : d ∈ (partitionCount n).divisors :=
    Nat.mem_divisors.mpr ⟨hdiv, by have := OMA.R_oeis_a000009_R8.partitionCount_pos n; omega⟩
  have ho : d % 2 = 1 := (OMA.R_oeis_a000009_R8.strictPartitionCount_odd_iff n).mpr hpent
  have ph : ∀ h k : ℤ, (h = 0 ∨ (6*h+1).natAbs.Prime ∧
      (6*h+1).natAbs % 24 ∈ ([13,17,19,23] : List ℕ)) →
      n = pentagonal ((6*h+1)*k-h) →
      (d : ZMod 4) = ((h+k).negOnePow : ZMod 4) +
        2 * (((Finset.Icc 1 (pentagonal k).sqrt).filter
          (fun s => ∃ j : ℤ, pentagonal k = pentagonal j + s^2)).card : ZMod 4) := by
    intro h k ha he
    subst n
    exact residues h k ha
  have hs := separate n hn hpent d hd (PartPentBounds.half_le_distinct n)
    (PartPentBounds.distinct_add_previous_le n (by omega)) (odd_divisor_residue hdiv ho) ph
  exact ((separation_iff d d n.sqrt S (fun r => bounds n r)).mp hs) rfl

end OMA.R_oeis_a000009_R8_H2_R1_H2_R1
