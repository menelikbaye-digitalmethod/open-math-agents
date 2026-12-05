import FormalConjectures.ErdosProblems.«366»
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Radical.NatInt

/-! A reduction of the mixed squarefull/cubefull problem to integral points
on Mordell curves. The coordinate divisibilities encode the two different
fullness conditions. The forward construction below proves that the point
search covers every possible witness. -/

open scoped BigOperators
open UniqueFactorizationMonoid

namespace OMA.R_Erdos366_erdos_366_R1

/-- Find a positive integral point on a normalized Mordell curve with the
coordinate divisibilities required to recover the two neighboring integers. -/
def H1 : Prop :=
  ∃ b c x y : ℕ, b ≠ 0 ∧ c ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧
    Squarefree b ∧ (∀ p, c.factorization p < 3) ∧
    b * c ∣ x ∧ b ^ 3 * c ∣ y ∧ radical c ∣ x / (b * c) ∧
    x ^ 3 = y ^ 2 + b ^ 3 * c ^ 2

/-- Recover cubefullness when the cube root contains every coefficient prime. -/
def H2 : Prop :=
  ∀ c d : ℕ, c ≠ 0 → d ≠ 0 → radical c ∣ d → (3 : ℕ).Full (c * d ^ 3)

section Details

private theorem factorization_prime_product (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) (f : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ s, q ^ f q).factorization p = if p ∈ s then f p else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hs q hq).ne_zero)]
  trans ∑ q ∈ s, if q = p then f q else 0
  · apply Finset.sum_congr rfl
    intro q hq
    rw [(hs q hq).factorization_pow]
    split_ifs with h
    · subst q
      simp
    · exact Finsupp.single_eq_of_ne (Ne.symm h)
  · simp

private theorem full_factorization {k n : ℕ} (hn : n ≠ 0) :
    k.Full n ↔ ∀ p : ℕ, n.factorization p ≠ 0 → k ≤ n.factorization p := by
  simp only [Nat.Full, ← Nat.support_factorization, Finsupp.mem_support_iff]
  exact forall_congr' fun p => imp_congr_right fun hp =>
    (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸
      Finsupp.mem_support_iff.mpr hp)).pow_dvd_iff_le_factorization hn

private theorem full_normal_form {k n : ℕ} (hk : 0 < k) (hn : n ≠ 0) (h : k.Full n) :
    ∃ a b : ℕ, a ≠ 0 ∧ b ≠ 0 ∧ n = b * a ^ k ∧
      (∀ p, b.factorization p < k) ∧ b.primeFactors ⊆ a.primeFactors := by
  classical
  let s := n.primeFactors
  let a := ∏ q ∈ s, q ^ (n.factorization q / k)
  let b := ∏ q ∈ s, q ^ (n.factorization q % k)
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hs q hq).ne_zero
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hs q hq).ne_zero
  have haf := factorization_prime_product s hs (fun q => n.factorization q / k)
  have hbf := factorization_prime_product s hs (fun q => n.factorization q % k)
  refine ⟨a, b, ha, hb, ?_, ?_, ?_⟩
  · apply Nat.eq_of_factorization_eq hn (mul_ne_zero hb (pow_ne_zero _ ha))
    intro p
    rw [Nat.factorization_mul hb (pow_ne_zero _ ha), Nat.factorization_pow]
    change n.factorization p = b.factorization p + k * a.factorization p
    change n.factorization p = (∏ q ∈ s, q ^ (n.factorization q % k)).factorization p +
      k * (∏ q ∈ s, q ^ (n.factorization q / k)).factorization p
    rw [haf, hbf]
    split_ifs with hp
    · exact (Nat.mod_add_div _ _).symm
    · exact by simpa [s, ← Nat.support_factorization, Finsupp.mem_support_iff] using hp
  · intro p
    change (∏ q ∈ s, q ^ (n.factorization q % k)).factorization p < k
    rw [hbf]
    split_ifs
    · exact Nat.mod_lt _ hk
    · exact hk
  · intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    change (∏ q ∈ s, q ^ (n.factorization q / k)).factorization p ≠ 0
    change (∏ q ∈ s, q ^ (n.factorization q % k)).factorization p ≠ 0 at hp
    rw [haf]
    rw [hbf] at hp
    split_ifs at hp ⊢ with hps
    · exact Nat.ne_of_gt (Nat.div_pos ((full_factorization hn).mp h p
        (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hps))) hk)
    · exact hp

private theorem full_of_normal_form {k a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : b.primeFactors ⊆ a.primeFactors) : k.Full (b * a ^ k) := by
  apply (full_factorization (mul_ne_zero hb (pow_ne_zero _ ha))).2
  intro p hp
  rw [Nat.factorization_mul hb (pow_ne_zero _ ha), Nat.factorization_pow] at hp ⊢
  change b.factorization p + k * a.factorization p ≠ 0 at hp
  change k ≤ b.factorization p + k * a.factorization p
  have hap : a.factorization p ≠ 0 := by
    intro h
    have hbp : b.factorization p ≠ 0 := by simpa [h] using hp
    have : p ∈ a.primeFactors :=
      hs (Nat.support_factorization b ▸ Finsupp.mem_support_iff.mpr hbp)
    exact Finsupp.mem_support_iff.mp (Nat.support_factorization a ▸ this) h
  calc
    k = k * 1 := (Nat.mul_one k).symm
    _ ≤ k * a.factorization p := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr hap)
    _ ≤ b.factorization p + k * a.factorization p := Nat.le_add_left ..

private theorem two_full_normal_form {n : ℕ} (hn : n ≠ 0) (h : (2 : ℕ).Full n) :
    ∃ a b : ℕ, a ≠ 0 ∧ b ≠ 0 ∧ n = b ^ 3 * a ^ 2 ∧ (∀ p, b.factorization p < 2) := by
  classical
  let s := n.primeFactors
  let a := ∏ q ∈ s, q ^ ((n.factorization q - 3 * (n.factorization q % 2)) / 2)
  let b := ∏ q ∈ s, q ^ (n.factorization q % 2)
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hs q hq).ne_zero
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hs q hq).ne_zero
  have haf := factorization_prime_product s hs (fun q => (n.factorization q - 3 * (n.factorization q % 2)) / 2)
  have hbf := factorization_prime_product s hs (fun q => n.factorization q % 2)
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · apply Nat.eq_of_factorization_eq hn (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ ha))
    intro p
    rw [Nat.factorization_mul (pow_ne_zero _ hb) (pow_ne_zero _ ha), Nat.factorization_pow, Nat.factorization_pow]
    change n.factorization p = 3 * b.factorization p + 2 * a.factorization p
    change n.factorization p = 3 * (∏ q ∈ s, q ^ (n.factorization q % 2)).factorization p +
      2 * (∏ q ∈ s, q ^ ((n.factorization q - 3 * (n.factorization q % 2)) / 2)).factorization p
    rw [haf, hbf]
    split_ifs with hp
    · have hle := (full_factorization hn).mp h p
          (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
      omega
    · simpa [s, ← Nat.support_factorization, Finsupp.mem_support_iff] using hp
  · intro p
    change (∏ q ∈ s, q ^ (n.factorization q % 2)).factorization p < 2
    rw [hbf]
    split_ifs <;> omega

private theorem two_full_of_normal_form {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (2 : ℕ).Full (b ^ 3 * a ^ 2) := by
  apply (full_factorization (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ ha))).2
  intro p hp
  rw [Nat.factorization_mul (pow_ne_zero _ hb) (pow_ne_zero _ ha), Nat.factorization_pow,
    Nat.factorization_pow] at hp ⊢
  change 3 * b.factorization p + 2 * a.factorization p ≠ 0 at hp
  change 2 ≤ 3 * b.factorization p + 2 * a.factorization p
  omega

/-- Every witness gives a point in the normalized search family. -/
theorem point_of_witness {n : ℕ} (hn : 0 < n) (h₂ : (2 : ℕ).Full n)
    (h₃ : (3 : ℕ).Full (n + 1)) : H1 := by
  obtain ⟨a, b, ha, hb, hEq₂, hB⟩ := two_full_normal_form hn.ne' h₂
  obtain ⟨d, c, hd, hc, hEq₃, hC, hCD⟩ := full_normal_form (by decide) (by omega) h₃
  have hB := (Nat.squarefree_iff_factorization_le_one hb).2
    (fun p => Nat.le_of_lt_succ (hB p))
  have hCD := (Nat.radical_dvd_iff hd).2 hCD
  have hEq : c * d ^ 3 = b ^ 3 * a ^ 2 + 1 := by rw [← hEq₃, ← hEq₂]
  have hbc : b * c ≠ 0 := mul_ne_zero hb hc
  have hb3c : b ^ 3 * c ≠ 0 := mul_ne_zero (pow_ne_zero _ hb) hc
  refine ⟨b, c, (b * c) * d, (b ^ 3 * c) * a, hb, hc, mul_ne_zero hbc hd,
    mul_ne_zero hb3c ha, hB, hC, Nat.dvd_mul_right .., Nat.dvd_mul_right .., ?_, ?_⟩
  · rwa [Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero hbc)]
  · calc
      ((b * c) * d) ^ 3 = (b ^ 3 * c ^ 2) * (c * d ^ 3) := by ring
      _ = ((b ^ 3 * c) * a) ^ 2 + b ^ 3 * c ^ 2 := by rw [hEq]; ring

/-- The local reconstruction step holds for every positive coefficient. -/
theorem cubefull_reconstruction : H2 := by
  intro c d hc hd hrad
  exact full_of_normal_form hd hc ((Nat.radical_dvd_iff hd).1 hrad)

theorem main : H1 → H2 → type_of% @Erdos366.erdos_366 := by
  rintro ⟨b, c, x, y, hb, hc, hx, hy, _, _, ⟨d, rfl⟩, ⟨a, rfl⟩, hCD, hEq⟩ hfull
  have ha : a ≠ 0 := right_ne_zero_of_mul hy
  have hd : d ≠ 0 := right_ne_zero_of_mul hx
  rw [Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero (mul_ne_zero hb hc))] at hCD
  have he : c * d ^ 3 = b ^ 3 * a ^ 2 + 1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero 3 hb)
      (pow_ne_zero 2 hc)))
    calc
      (b ^ 3 * c ^ 2) * (c * d ^ 3) = ((b * c) * d) ^ 3 := by ring
      _ = ((b ^ 3 * c) * a) ^ 2 + b ^ 3 * c ^ 2 := hEq
      _ = (b ^ 3 * c ^ 2) * (b ^ 3 * a ^ 2 + 1) := by ring
  refine ⟨b ^ 3 * a ^ 2, Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero _ hb)
    (pow_ne_zero _ ha)), two_full_of_normal_form ha hb, ?_⟩
  rw [← he]
  exact hfull c d hc hd hCD

end Details

end OMA.R_Erdos366_erdos_366_R1
