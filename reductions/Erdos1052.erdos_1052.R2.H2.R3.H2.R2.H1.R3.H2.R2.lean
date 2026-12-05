import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R3.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R3.H2
-- Credit: @tsik2011-dev

/-!
# Core-Absorption Elimination of Prime High-Shift Exit Targets

In `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3.H2`, every high-jump exit `q ∈ E`
with `d(q) ∉ E` satisfies `5 ≤ v₂(1 + q)`, `Odd (d q)`, `32 * d q ≤ 1 + q`, and `31 * d q ≤ q`,
and `balanced_injective` maps these exits injectively onto their targets `r = d(q) ∈ S \ E`.

Unconditionally, we prove `prime_core_absorption_bound`: the number of primes `r ∈ S` whose
odd shift `d(r)` is a prime outside `S` is at most `ArithmeticFunction.cardFactors c`.
This eliminates all high-shift exit targets `r ∈ S \ E` with `32 ∣ 1 + r` and `(d r).Prime`,
reducing to:
1. Low-shift exit targets (`¬ 32 ∣ 1 + r`) with `31 * r ≤ q` (`H1`).
2. High-shift composite/Mersenne exit targets (`32 ∣ 1 + r ∧ ¬ (d r).Prime`) with `31 * r ≤ q` (`H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R2

open scoped BigOperators

/-- Low 2-adic shift primes `r ∈ S` receiving a dyadic jump `31 * r ≤ q` from `q ∈ E`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1 + q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun r => ¬ 32 ∣ 1 + r ∧ Odd r ∧ ∃ q ∈ E, 31 * r ≤ q ∧ d q = r)).card ≤ K

/-- High 2-adic shift primes `r ∈ S` with non-prime `d(r)` receiving a dyadic jump `31 * r ≤ q` from `E`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1 + q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun r => 32 ∣ 1 + r ∧ ¬ (d r).Prime ∧ Odd r ∧
        ∃ q ∈ E, 31 * r ≤ q ∧ d q = r)).card ≤ K

theorem odd_demands_divide {a c : ℕ} {S : Finset ℕ}
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q)) :
    (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q := by
  have hd := Finset.prod_dvd_prod_of_dvd (s := S) (fun q : ℕ => ordCompl[2] (1 + q))
    (fun q => 1 + q) (fun q _ => Nat.ordCompl_dvd (1 + q) 2)
  have hm := hd.trans (dvd_mul_left (∏ q ∈ S, (1 + q))
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
  rw [hbal, show 2 * (2 ^ a * c) * (∏ q ∈ S, q) = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) by
    rw [pow_succ]; ac_rfl] at hm
  have hcop : (∏ q ∈ S, ordCompl[2] (1 + q)).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr fun q _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_ordCompl Nat.prime_two (Nat.add_pos_left Nat.one_pos q).ne')).symm
  exact (hcop.pow_right (a + 1)).dvd_of_dvd_mul_left hm

theorem cardFactors_prod_eq {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ s, f x ≠ 0) :
    ArithmeticFunction.cardFactors (∏ x ∈ s, f x) = ∑ x ∈ s, ArithmeticFunction.cardFactors (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx,
      ArithmeticFunction.cardFactors_mul (hf x (Finset.mem_insert_self x s))
        (Finset.prod_ne_zero_iff.mpr fun y hy => hf y (Finset.mem_insert_of_mem hy)),
      ih (fun y hy => hf y (Finset.mem_insert_of_mem hy))]

theorem cardFactors_dvd_le {x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y) :
    ArithmeticFunction.cardFactors x ≤ ArithmeticFunction.cardFactors y := by
  obtain ⟨z, rfl⟩ := hd
  rw [ArithmeticFunction.cardFactors_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact Nat.le_add_right _ _

theorem prime_core_absorption_bound {c a : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q)) :
    (S.filter (fun r => (ordCompl[2] (1 + r)).Prime ∧ ordCompl[2] (1 + r) ∉ S)).card ≤
      ArithmeticFunction.cardFactors c := by
  set V := S.filter (fun r => (ordCompl[2] (1 + r)).Prime ∧ ordCompl[2] (1 + r) ∉ S)
  let d := fun q : ℕ => ordCompl[2] (1 + q)
  have hV : V ⊆ S := Finset.filter_subset ..
  have hdiv : (∏ r ∈ V, d r) ∣ c * ∏ p ∈ S, p :=
    (Finset.prod_dvd_prod_of_subset V S d hV).trans (odd_demands_divide hbal)
  have hcop : (∏ r ∈ V, d r).Coprime (∏ p ∈ S, p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    obtain ⟨hprime, hout⟩ := (Finset.mem_filter.mp hr).2
    apply Nat.coprime_prod_right_iff.mpr
    intro p hpS
    apply hprime.coprime_iff_not_dvd.mpr
    intro hdvd
    exact hout (((hp p hpS).dvd_iff_eq hprime.ne_one).mp hdvd ▸ hpS)
  have hVc : (∏ r ∈ V, d r) ∣ c := hcop.dvd_of_dvd_mul_right hdiv
  have hle := cardFactors_dvd_le hc.pos.ne' hVc
  have hd_ne : ∀ r ∈ V, d r ≠ 0 :=
    fun r _ => (Nat.ordCompl_pos 2 (Nat.add_pos_left Nat.one_pos r).ne').ne'
  rw [cardFactors_prod_eq hd_ne] at hle
  have hsum : ∑ r ∈ V, ArithmeticFunction.cardFactors (d r) = V.card := by
    rw [Finset.sum_congr rfl (fun r hr =>
      ArithmeticFunction.cardFactors_apply_prime (Finset.mem_filter.mp hr).2.1)]
    simp
  rw [hsum] at hle
  exact hle

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨K₂, hK₂⟩ := h2 c hc hpow
  refine ⟨K₁ + K₂ + ArithmeticFunction.cardFactors c, ?_⟩
  intro a S b u d E ha hsize interval support balance
  set exits := E.filter (fun q => d q ∉ E ∧
    5 ≤ (1 + q).factorization 2 ∧ Odd (d q) ∧ 32 * d q ≤ 1 + q ∧ 31 * d q ≤ q)
  let A := S.filter (fun r => ¬ 32 ∣ 1 + r ∧ Odd r ∧ ∃ q ∈ E, 31 * r ≤ q ∧ d q = r)
  let B := S.filter (fun r => 32 ∣ 1 + r ∧ ¬ (d r).Prime ∧ Odd r ∧
    ∃ q ∈ E, 31 * r ≤ q ∧ d q = r)
  let V := S.filter (fun r => (ordCompl[2] (1 + r)).Prime ∧ ordCompl[2] (1 + r) ∉ S)
  have inj : Set.InjOn d (E : Set ℕ) :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2.balanced_injective hc support balance
  have hex_sub : exits ⊆ E := Finset.filter_subset ..
  have hcard_img : exits.card = (exits.image d).card :=
    (Finset.card_image_of_injOn (fun x hx y hy => inj (hex_sub hx) (hex_sub hy))).symm
  have hcover : exits.image d ⊆ A ∪ B ∪ V := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hqE, hdnotE, _, hodd, _, h31⟩ := Finset.mem_filter.mp hq
    have hrdS : d q ∈ S := (Finset.mem_filter.mp hqE).2.1
    by_cases h32 : 32 ∣ 1 + d q
    · by_cases hpr : (d (d q)).Prime
      · have hdnotS : d (d q) ∉ S := fun hmem =>
          hdnotE (Finset.mem_filter.mpr ⟨hrdS, hmem, h32⟩)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrdS, hpr, hdnotS⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hrdS, h32, hpr, hodd, q, hqE, h31, rfl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hrdS, h32, hodd, q, hqE, h31, rfl⟩))
  have hA : A.card ≤ K₁ := hK₁ a S ha hsize interval support balance
  have hB : B.card ≤ K₂ := hK₂ a S ha hsize interval support balance
  have hV : V.card ≤ ArithmeticFunction.cardFactors c :=
    prime_core_absorption_bound hc (fun p hp => (support p hp).1) balance
  rw [hcard_img]
  exact (Finset.card_le_card hcover).trans
    ((Finset.card_union_le (A ∪ B) V).trans
      (Nat.add_le_add ((Finset.card_union_le A B).trans (Nat.add_le_add hA hB)) hV))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R2
