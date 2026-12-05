import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1

open Finset
open scoped Classical

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1

/-- The extension rows enter only through counts of individual prime divisors
and unordered pairs of distinct prime divisors. -/
def H1 : Prop := by
  classical
  exact ∃ C J : ℕ, ∀ Y ≥ J,
    let A := (Icc (Y^3+9) (2*Y^3-9)).filter (fun m =>
      ∀ i < 9, ∀ p : ℕ, p.Prime → p ∣ m-i → p ≤ Y)
    let r := fun t : ℕ => (t.primeFactors.filter (Y < ·)).card
    A.card ≤ C * ∑ m ∈ A, ∏ i ∈ range 9,
      (1 + (r (m+9-i)).choose 2 - r (m+9-i))

/-- A sufficient lower bound for nine-row starts on the scale of the
exceptional triple-prime products. This estimate is still required. -/
def H2 : Prop := by
  classical
  exact ∀ D : ℕ, ∃ J : ℕ, ∀ Y ≥ J,
    let A := (Icc (Y^3+9) (2*Y^3-9)).filter (fun m =>
      ∀ i < 9, ∀ p : ℕ, p.Prime → p ∣ m-i → p ≤ Y)
    let P := (Ioc Y (2*Y)).filter Nat.Prime
    D * P.card^3 ≤ A.card

/-- Three distinct prime divisors above the cutoff exhaust a number of this size. -/
theorem three_large_primes {Y t : ℕ} (ht : 0 < t) (hupper : t ≤ 2 * Y^3)
    (h : 2 < (t.primeFactors.filter (Y < ·)).card) :
    (t.primeFactors.filter (Y < ·)).card = 3 ∧
    ∃ a ∈ (Ioc Y (2*Y)).filter Nat.Prime, ∃ b ∈ (Ioc Y (2*Y)).filter Nat.Prime,
    ∃ c ∈ (Ioc Y (2*Y)).filter Nat.Prime, t = a*b*c := by
  classical
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
  obtain ⟨ha,hay⟩ := mem_filter.mp ha
  obtain ⟨hb,hby⟩ := mem_filter.mp hb
  obtain ⟨hc,hcy⟩ := mem_filter.mp hc
  have pa := Nat.prime_of_mem_primeFactors ha
  have pb := Nat.prime_of_mem_primeFactors hb
  have pc := Nat.prime_of_mem_primeFactors hc
  have hsub : ({a,b,c} : Finset ℕ) ⊆ t.primeFactors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hd := (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd t)
  have hd' : a*b*c ∣ t := by simpa [hab,hac,hbc,mul_assoc] using hd
  obtain ⟨s, he⟩ := hd'
  have hlt : Y^3 < a*b*c := by
    simpa [pow_succ] using Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hay hby) hcy
  have hs : s = 1 := by
    by_contra hn
    have hpos : s ≠ 0 := by rintro rfl; simp_all
    have hbad := Nat.mul_le_mul_left (a*b*c) (show 2 ≤ s by omega)
    omega
  have eqprod : t = a*b*c := by simpa [hs] using he
  have bound (x y z : ℕ) (hy : Y < y) (hz : Y < z) (hx : x*y*z = t) : x ≤ 2*Y := by
    by_contra! hh
    have := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hh hy) hz
    rw [hx] at this
    nlinarith
  have ea : a ≤ 2*Y := bound a b c hby hcy eqprod.symm
  have eb : b ≤ 2*Y := bound b a c hay hcy (by rw [eqprod]; ring)
  have ec : c ≤ 2*Y := bound c a b hay hby (by rw [eqprod]; ring)
  constructor
  · have hsub' : t.primeFactors.filter (Y < ·) ⊆ {a,b,c} := by
      intro p hp
      have hmem := (mem_filter.mp hp).1
      rw [eqprod, Nat.primeFactors_mul (Nat.mul_ne_zero pa.ne_zero pb.ne_zero) pc.ne_zero,
        Nat.primeFactors_mul pa.ne_zero pb.ne_zero, pa.primeFactors, pb.primeFactors,
        pc.primeFactors] at hmem
      simpa [or_assoc] using hmem
    have hh := (card_le_card hsub').trans (card_le_three (a := a) (b := b) (c := c))
    omega
  · exact ⟨a, by simpa using And.intro (And.intro hay ea) pa,
      b, by simpa using And.intro (And.intro hby eb) pb, c,
      by simpa using And.intro (And.intro hcy ec) pc, eqprod⟩

/-- The quadratic divisor weight overcounts only when one of the nine extension
rows is a triple-prime product. Counting ordered triples gives an upper bound
even when several triples or offsets lead to the same start. -/
theorem truncated_moment {Y : ℕ} (A : Finset ℕ)
    (hA : ∀ m ∈ A, Y^3+9 ≤ m ∧ m ≤ 2*Y^3-9) :
    let P := (Ioc Y (2*Y)).filter Nat.Prime
    let r := fun t : ℕ => (t.primeFactors.filter (Y < ·)).card
    let W := ∑ m ∈ A, ∏ i ∈ range 9, (1 + (r (m+9-i)).choose 2 - r (m+9-i))
    let G := A.filter (fun m => ∀ i < 9, ∀ p : ℕ, p.Prime → p ∣ m+9-i → p ≤ Y)
    G.card ≤ W ∧ W ≤ G.card + 9*P.card^3 := by
  classical
  let P := (Ioc Y (2*Y)).filter Nat.Prime
  let r := fun t : ℕ => (t.primeFactors.filter (Y < ·)).card
  let G := A.filter (fun m => ∀ i < 9, ∀ p : ℕ, p.Prime → p ∣ m+9-i → p ≤ Y)
  let U := A.filter (fun m => ∀ i < 9, r (m+9-i) = 0 ∨ r (m+9-i) = 3)
  let E := ((range 9) ×ˢ (P ×ˢ (P ×ˢ P))).image
    (fun z : ℕ × ℕ × ℕ × ℕ => z.2.1 * z.2.2.1 * z.2.2.2 + z.1 - 9)
  have hrow (m : ℕ) (hm : m ∈ A) (i : ℕ) (hi : i < 9) :
      0 < m+9-i ∧ m+9-i ≤ 2*Y^3 := by
    have hb := hA m hm
    omega
  have rz (t : ℕ) (ht : 0 < t) : r t = 0 ↔ ∀ p : ℕ, p.Prime → p ∣ t → p ≤ Y := by
    simp only [r, card_eq_zero, filter_eq_empty_iff, Nat.mem_primeFactors]
    constructor
    · intro h p hp hd
      exact le_of_not_gt (h ⟨hp, hd, ht.ne'⟩)
    · rintro h p ⟨hp,hd,_⟩
      exact not_lt_of_ge (h p hp hd)
  have rbound (m : ℕ) (hm : m ∈ A) (i : ℕ) (hi : i < 9) : r (m+9-i) ≤ 3 := by
    by_contra! hn
    have hb := hrow m hm i hi
    have hz := (three_large_primes hb.1 hb.2 (by change 2 < r _; omega)).1
    change r (m+9-i) = 3 at hz
    omega
  have val (j : ℕ) (hj : j ≤ 3) :
      1 + j.choose 2 - j = if j = 0 ∨ j = 3 then 1 else 0 := by
    interval_cases j <;> decide
  have hmoment : (∑ m ∈ A, ∏ i ∈ range 9,
      (1 + (r (m+9-i)).choose 2 - r (m+9-i))) = U.card := by
    have eq (m : ℕ) (hm : m ∈ A) : (∏ i ∈ range 9,
        (1 + (r (m+9-i)).choose 2 - r (m+9-i))) =
        if ∀ i < 9, r (m+9-i) = 0 ∨ r (m+9-i) = 3 then 1 else 0 := by
      split_ifs with h
      · apply prod_eq_one
        intro i hi
        rw [val _ (rbound m hm i (mem_range.mp hi)), if_pos (h i (mem_range.mp hi))]
      · push Not at h
        obtain ⟨i,hi,h0,h3⟩ := h
        apply prod_eq_zero (mem_range.mpr hi)
        rw [val _ (rbound m hm i hi), if_neg (by tauto)]
    unfold U
    rw [Finset.card_filter]
    exact sum_congr rfl eq
  have hGU : G ⊆ U := by
    intro m hm
    simp only [G, mem_filter] at hm
    simp only [U, mem_filter]
    exact ⟨hm.1, fun i hi => Or.inl ((rz _ (hrow m hm.1 i hi).1).mpr (hm.2 i hi))⟩
  have hUG : U ⊆ G ∪ E := by
    intro m hm
    simp only [U, mem_filter] at hm
    obtain ⟨hm,h⟩ := hm
    by_cases hg : m ∈ G
    · exact mem_union_left _ hg
    apply mem_union_right
    have hf : ¬ ∀ i < 9, r (m+9-i) = 0 := by
      intro hs
      apply hg
      simp only [G, mem_filter]
      exact ⟨hm, fun i hi => (rz _ (hrow m hm i hi).1).mp (hs i hi)⟩
    push Not at hf
    obtain ⟨i,hi,hz⟩ := hf
    have h3 := (h i hi).resolve_left hz
    have hb := hrow m hm i hi
    obtain ⟨_,a,ha,b,hb',c,hc,he⟩ :=
      three_large_primes hb.1 hb.2 (by change 2 < r _; omega)
    apply mem_image.mpr
    refine ⟨(i,a,b,c), ?_, ?_⟩
    · exact mem_product.mpr ⟨mem_range.mpr hi, mem_product.mpr ⟨ha, mem_product.mpr ⟨hb',hc⟩⟩⟩
    · change a*b*c + i - 9 = m
      omega
  have ecard : E.card ≤ 9 * P.card^3 := by
    apply card_image_le.trans
    simp [pow_succ, mul_assoc]
  change G.card ≤ _ ∧ _ ≤ G.card + 9*P.card^3
  rw [hmoment]
  exact ⟨card_le_card hGU, (card_le_card hUG).trans
    ((card_union_le G E).trans (Nat.add_le_add_left ecard G.card))⟩


theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  rintro ⟨C, J, hC⟩ htail
  obtain ⟨K, hK⟩ := htail (18*C)
  refine ⟨2*C, max J K, ?_⟩
  intro Y hY
  let A := (Icc (Y^3+9) (2*Y^3-9)).filter (fun m =>
    ∀ i < 9, ∀ p : ℕ, p.Prime → p ∣ m-i → p ≤ Y)
  let P := (Ioc Y (2*Y)).filter Nat.Prime
  let r := fun t : ℕ => (t.primeFactors.filter (Y < ·)).card
  let W := ∑ m ∈ A, ∏ i ∈ range 9, (1 + (r (m+9-i)).choose 2 - r (m+9-i))
  let G := A.filter (fun m => ∀ i < 9, ∀ p : ℕ, p.Prime → p ∣ m+9-i → p ≤ Y)
  have hmass : A.card ≤ C*W := hC Y (by omega)
  have hex : (18*C)*P.card^3 ≤ A.card := hK Y (by omega)
  have hint (m : ℕ) (hm : m ∈ A) : Y^3+9 ≤ m ∧ m ≤ 2*Y^3-9 := by
    simp only [A, mem_filter, mem_Icc] at hm
    exact hm.1
  have hcount : W ≤ G.card + 9*P.card^3 :=
    (truncated_moment A hint).2
  change A.card ≤ 2*C*G.card
  have hall := hmass.trans (Nat.mul_le_mul_left C hcount)
  nlinarith

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1
