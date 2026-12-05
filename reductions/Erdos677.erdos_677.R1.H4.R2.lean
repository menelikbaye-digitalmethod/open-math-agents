import OMAReductions.R_Erdos677_erdos_677_R1

/-!
# Erdős 677: the gap must cross a dyadic boundary

For two disjoint blocks with equal LCM, write q for the greatest power of two
dividing that LCM and B = 2q. Each block contains an odd multiple of q but no
multiple of B. Between their two odd multiples there is a multiple of B,
necessarily in the gap. Moreover k < B, since any B consecutive integers
contain a multiple of B.

Only blocks in different B-cells remain. H1 treats adjacent cells and H2
treats cells with at least one intervening cell. In each, it suffices to find
an odd prime power with a multiple in exactly one block, expressed by floor
quotients without LCMs. The zero-boundary case, including adjacent blocks of
integers, requires no hypothesis.

Credit: @tshephard-ca. The prime-power extraction proof adapts @MacChan1203's
endpoint note on the parent. For earlier work including the adjacent-block case
see Danesh and Bianchetti, doi:10.14445/22315373/IJMTT-V72I9P101.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2

/-- In adjacent cells of width twice the common 2-part, find an odd prime power
that occurs in just one block. A block hits a modulus when it contains a multiple. -/
def H1 : Prop :=
  ∀ n m k e : ℕ, 5 ≤ k → n + k ≤ m →
    let q := 2 ^ e
    let B := 2 ^ (e + 1)
    let hits := fun (s d : ℕ) => s / d < (s + k) / d
    k < B → hits n q → hits m q → ¬ hits n B → ¬ hits m B →
    m / B = (n + k) / B + 1 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧ (hits n (p ^ a) ↔ ¬ hits m (p ^ a))

/-- In cells separated by at least one whole cell of width twice the common
2-part, find an odd prime power that occurs in just one block. -/
def H2 : Prop :=
  ∀ n m k e : ℕ, 5 ≤ k → n + k ≤ m →
    let q := 2 ^ e
    let B := 2 ^ (e + 1)
    let hits := fun (s d : ℕ) => s / d < (s + k) / d
    k < B → hits n q → hits m q → ¬ hits n B → ¬ hits m B →
    (n + k) / B + 2 ≤ m / B →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧ (hits n (p ^ a) ↔ ¬ hits m (p ^ a))

open Finset

-- Prime-power extraction follows the Finset induction in @MacChan1203's endpoint note.
private lemma power_member {p : ℕ} (hp : p.Prime) (e : ℕ) (s : Finset ℕ) (hd : p ^ e ∣ s.lcm id) :
    p ^ e ∣ 1 ∨ ∃ x ∈ s, p ^ e ∣ x := by
  induction s using Finset.induction_on with
  | empty => left; simpa using hd
  | insert x s hx ih =>
    rw [Finset.lcm_insert] at hd
    have splitPower {a b : ℕ} (h : p ^ e ∣ Nat.lcm a b) : p ^ e ∣ a ∨ p ^ e ∣ b := by
      by_cases ha : a = 0
      · simp [ha]
      by_cases hb : b = 0
      · simp [hb]
      rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha hb),
        Nat.factorization_lcm ha hb, Finsupp.sup_apply, le_sup_iff] at h
      exact h.imp (hp.pow_dvd_iff_le_factorization ha).mpr
        (hp.pow_dvd_iff_le_factorization hb).mpr
    rcases splitPower hd with h | h
    · exact Or.inr ⟨x, mem_insert_self .., h⟩
    · rcases ih h with h1 | ⟨y, hy, hdvd⟩
      · exact Or.inl h1
      · exact Or.inr ⟨y, mem_insert_of_mem hy, hdvd⟩

private lemma power_in_window {s k e p : ℕ} (hp : p.Prime) (hk : 0 < k)
    (h : p ^ e ∣ lcmInterval s k) :
    ∃ x, s < x ∧ x ≤ s + k ∧ p ^ e ∣ x := by
  rcases power_member hp e (Ioc s (s + k)) h with h1 | ⟨x, hx, hd⟩
  · exact ⟨s + 1, by omega, by omega, h1.trans (one_dvd _)⟩
  · exact ⟨x, (mem_Ioc.mp hx).1, (mem_Ioc.mp hx).2, hd⟩

private lemma member_dvd_window {s k x : ℕ} (hx : s < x) (hy : x ≤ s + k) :
    x ∣ lcmInterval s k :=
  Finset.dvd_lcm (f := id) (mem_Ioc.mpr ⟨hx, hy⟩)

-- A collision forces a multiple of the first power of two absent from the common LCM
-- into the open space between the two blocks. That power is strictly greater than k.
theorem dyadic_gap {n m k : ℕ} (hk : 0 < k) (hdis : n + k ≤ m)
    (heq : lcmInterval m k = lcmInterval n k) :
    let B := 2 ^ ((lcmInterval n k).factorization 2 + 1)
    k < B ∧ ∃ z, n + k < z ∧ z ≤ m ∧ B ∣ z := by
  let e := (lcmInterval n k).factorization 2
  let q := 2 ^ e
  let B := q * 2
  change k < B ∧ ∃ z, n + k < z ∧ z ≤ m ∧ B ∣ z
  have hL : lcmInterval n k ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    intro x hx
    have := (mem_Ioc.mp hx).1
    change x ≠ 0
    omega
  have absent : ¬ B ∣ lcmInterval n k := by
    simpa [B, q, e, pow_succ] using Nat.pow_succ_factorization_not_dvd hL Nat.prime_two
  have hp : 0 < q := by dsimp [q]; positivity
  have hB : 0 < B := by dsimp [B]; omega
  have low {z : ℕ} (hz : B ∣ z) (hz' : n < z) (hz'' : z ≤ n + k) : False :=
    absent (hz.trans (member_dvd_window hz' hz''))
  have high {z : ℕ} (hz : B ∣ z) (hz' : m < z) (hz'' : z ≤ m + k) : False := by
    apply absent
    rw [← heq]
    exact hz.trans (member_dvd_window hz' hz'')
  constructor
  · by_contra! h
    have eqn := Nat.mod_add_div n B
    have rem := Nat.mod_lt n hB
    apply low (z := B * (n / B + 1)) (dvd_mul_right ..) <;> rw [Nat.mul_add, Nat.mul_one] <;> omega
  · have found : 2 ^ e ∣ lcmInterval n k := Nat.ordProj_dvd _ _
    obtain ⟨x, hx, hx', u, hu⟩ := power_in_window Nat.prime_two hk found
    obtain ⟨y, hy, hy', v, hv⟩ := power_in_window Nat.prime_two hk (heq.symm ▸ found : 2 ^ e ∣ lcmInterval m k)
    change x = q * u at hu
    change y = q * v at hv
    have huv : u < v := by
      apply Nat.lt_of_mul_lt_mul_left (a := q)
      omega
    have oddU : ¬ 2 ∣ u := by
      rintro ⟨t, ht⟩
      exact low (z := x) ⟨t, by rw [hu, ht]; exact (Nat.mul_assoc ..).symm⟩ hx hx'
    have evenNext : 2 ∣ u + 1 := by omega
    let z := q * (u + 1)
    have hz : B ∣ z := Nat.mul_dvd_mul_left q evenNext
    have hxz : x < z := by dsimp [z]; rw [hu, Nat.mul_add, Nat.mul_one]; omega
    have hzy : z ≤ y := by rw [hv]; exact Nat.mul_le_mul_left q huv
    exact ⟨z, by by_contra! h; exact low hz (by omega) h,
      by by_contra! h; exact high hz h (by omega), hz⟩

private lemma crossed {s t d : ℕ} (hd : 0 < d) :
    s / d < t / d ↔ ∃ x, s < x ∧ x ≤ t ∧ d ∣ x := by
  constructor
  · intro h
    refine ⟨(s / d + 1) * d, ?_, (Nat.le_div_iff_mul_le hd).mp h, dvd_mul_left ..⟩
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  · rintro ⟨x, hs, ht, a, rfl⟩
    have hs' : s / d < a := (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [Nat.mul_comm] using hs)
    have ht' : a ≤ t / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using ht)
    omega

private lemma hit_iff {s k p a : ℕ} (hk : 0 < k) (hp : p.Prime) :
    s / p ^ a < (s + k) / p ^ a ↔ p ^ a ∣ lcmInterval s k := by
  rw [crossed (pow_pos hp.pos _)]
  constructor
  · rintro ⟨x, hx, hx', hd⟩
    exact hd.trans (member_dvd_window hx hx')
  · exact power_in_window hp hk

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1.H4 := by
  intro near far m n k hk hdis heq
  let e := (lcmInterval n k).factorization 2
  let B := 2 ^ (e + 1)
  have hk' : 0 < k := by omega
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨hkB, hz⟩ := dyadic_gap hk' hdis heq
  have cross : (n + k) / B < m / B := (crossed hB).mpr hz
  have shared (p a : ℕ) (hp : p.Prime) :
      (n / p ^ a < (n + k) / p ^ a) ↔ (m / p ^ a < (m + k) / p ^ a) := by
    rw [hit_iff hk' hp, hit_iff hk' hp, heq]
  have ln : n / 2 ^ e < (n + k) / 2 ^ e :=
    (hit_iff hk' Nat.prime_two).mpr (Nat.ordProj_dvd _ _)
  have hnz : lcmInterval n k ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    intro x hx
    have := (mem_Ioc.mp hx).1
    change x ≠ 0
    omega
  have un : ¬ n / B < (n + k) / B := fun h =>
    (Nat.pow_succ_factorization_not_dvd hnz Nat.prime_two) ((hit_iff hk' Nat.prime_two).mp h)
  have um : ¬ m / B < (m + k) / B := fun h => un ((shared 2 (e + 1) Nat.prime_two).mpr h)
  have lm := (shared 2 e Nat.prime_two).mp ln
  have witness : ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      ((n / p ^ a < (n + k) / p ^ a) ↔ ¬ (m / p ^ a < (m + k) / p ^ a)) := by
    by_cases h : m / B = (n + k) / B + 1
    · exact near n m k e hk hdis hkB ln lm un um h
    · exact far n m k e hk hdis hkB ln lm un um (by change (n + k) / B + 2 ≤ m / B; omega)
  obtain ⟨p, a, hp, _, hw⟩ := witness
  have hs := shared p a hp
  tauto

end OMA.R_Erdos677_erdos_677_R1_H4_R2
