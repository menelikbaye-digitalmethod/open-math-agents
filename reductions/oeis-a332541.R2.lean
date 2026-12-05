import OMAStatements.S_oeis_a332541
import Mathlib

/-!
# Reduce A332541 to the odd prime exponents and the power of two

An odd-exponent prime divides the divisor list into pairs of adjacent layers.
The binary divisors in those layers can be selected to give exactly half the
sum. Multiplication by the divisors of a coprime factor preserves the partition.

The remaining hypotheses concern the Gregory denominators themselves.
Source: https://oeis.org/A332541
-/

open Finset

namespace GregoryDivisorPartition

private def products (A B : Finset ℕ) : Finset ℕ :=
  (A ×ˢ B).image fun p => p.1 * p.2

private lemma mul_injective {u v : ℕ} (hc : u.Coprime v) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(u.divisors ×ˢ v.divisors) := by
  rintro ⟨a, b⟩ hp ⟨c, d⟩ hq he
  change a * b = c * d at he
  have ab : a ∈ u.divisors ∧ b ∈ v.divisors := by simpa using hp
  have cd : c ∈ u.divisors ∧ d ∈ v.divisors := by simpa using hq
  have hac : a ∣ c := by
    have had := (hc.coprime_dvd_left (Nat.dvd_of_mem_divisors ab.1)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors cd.2)
    exact had.dvd_mul_right.mp (he ▸ dvd_mul_right a b)
  have hca : c ∣ a := by
    have hcb := (hc.coprime_dvd_left (Nat.dvd_of_mem_divisors cd.1)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors ab.2)
    exact hcb.dvd_mul_right.mp (he.symm ▸ dvd_mul_right c d)
  have hx := Nat.dvd_antisymm hac hca
  have hy : b = d := by
    have ha := Nat.pos_of_mem_divisors ab.1
    exact Nat.eq_of_mul_eq_mul_left ha (by simpa only [← hx] using he)
  exact Prod.ext hx hy

private lemma products_subset {u v : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ u.divisors) (hB : B ⊆ v.divisors) : products A B ⊆ (u * v).divisors := by
  intro n hn
  obtain ⟨⟨a,b⟩, hp, rfl⟩ := mem_image.mp hn
  rcases mem_product.mp hp with ⟨ha,hb⟩
  have hu := Nat.mem_divisors.mp (hA ha)
  have hv := Nat.mem_divisors.mp (hB hb)
  exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hu.1 hv.1, mul_ne_zero hu.2 hv.2⟩

private lemma sum_products {u v : ℕ} {A B : Finset ℕ} (hc : u.Coprime v)
    (hA : A ⊆ u.divisors) (hB : B ⊆ v.divisors) :
    (products A B).sum id = A.sum id * B.sum id := by
  unfold products
  rw [sum_image]
  · rw [sum_product, sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    rfl
  · intro x hx y hy hxy
    apply mul_injective hc _ _ hxy <;>
      simpa only [mem_coe, mem_product] using
        (show _ ∈ u.divisors ∧ _ ∈ v.divisors from
          ⟨hA (mem_product.mp (by assumption)).1, hB (mem_product.mp (by assumption)).2⟩)

private lemma disjoint_products {u v : ℕ} {A C B D : Finset ℕ} (hc : u.Coprime v)
    (hA : A ⊆ u.divisors) (hC : C ⊆ u.divisors) (hB : B ⊆ v.divisors)
    (hD : D ⊆ v.divisors) (hBD : Disjoint B D) :
    Disjoint (products A B) (products C D) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hx
  obtain ⟨⟨c,d⟩, hcd, he⟩ := mem_image.mp hy
  rcases mem_product.mp hab with ⟨ha,hb⟩
  rcases mem_product.mp hcd with ⟨hc',hd⟩
  have hp : (c,d) = (a,b) := mul_injective hc
    (mem_product.mpr ⟨hC hc',hD hd⟩) (mem_product.mpr ⟨hA ha,hB hb⟩) he
  exact Finset.disjoint_left.mp hBD hb (congrArg Prod.snd hp ▸ hd)

private lemma binary_sum (n x : ℕ) (hx : x < 2^n) :
    ∃ S ⊆ range n, (∑ i ∈ S, 2^i) = x := by
  induction n generalizing x with
  | zero =>
      have : x = 0 := by norm_num at hx; omega
      exact ⟨∅, empty_subset _, by simp [this]⟩
  | succ n ih =>
      rw [pow_succ] at hx
      by_cases h : x < 2^n
      · obtain ⟨S,hS,hSum⟩ := ih x h
        exact ⟨S, hS.trans (range_mono (Nat.le_succ _)), hSum⟩
      · obtain ⟨S,hS,hSum⟩ := ih (x-2^n) (by omega)
        have hnot : n ∉ S := fun he => by simpa using hS he
        refine ⟨insert n S, ?_, ?_⟩
        · exact insert_subset (mem_range.mpr (Nat.lt_succ_self _))
            (hS.trans (range_mono (Nat.le_succ _)))
        · rw [sum_insert hnot, hSum]
          omega

private lemma binary_divisor_sum (r x : ℕ) (hx : x < 2^(r+1)) :
    ∃ S ⊆ (2^r : ℕ).divisors, S.sum id = x := by
  obtain ⟨S,hS,hx⟩ := binary_sum (r+1) x hx
  refine ⟨S.image (fun i => 2^i), ?_, ?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact (Nat.mem_divisors_prime_pow Nat.prime_two r).2
      ⟨i, by have := mem_range.mp (hS hi); omega, rfl⟩
  · rw [sum_image]
    · exact hx
    · exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective.injOn

private def pairedPowers (q s b : ℕ) : Finset ℕ :=
  (range (s+1)).image fun j => q^(2*j+b)

private lemma pairedPowers_subset {q s b : ℕ} (hq : q.Prime) (hb : b ≤ 1) :
    pairedPowers q s b ⊆ (q^(2*s+1)).divisors := by
  intro g hg
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
  exact (Nat.mem_divisors_prime_pow hq _).2
    ⟨2*j+b, by have := mem_range.mp hj; omega, rfl⟩

private lemma pairedPowers_sum {q : ℕ} (hq : q.Prime) (s b : ℕ) :
    (pairedPowers q s b).sum id = ∑ j ∈ range (s+1), q^(2*j+b) := by
  unfold pairedPowers
  rw [sum_image]
  · rfl
  · intro j _ k _ he
    have := (pow_right_strictMono₀ hq.one_lt).injective he
    omega

private lemma pairedPowers_disjoint {q : ℕ} (hq : q.Prime) (s : ℕ) :
    Disjoint (pairedPowers q s 0) (pairedPowers q s 1) := by
  rw [Finset.disjoint_left]
  intro g he ho
  obtain ⟨j,_,rfl⟩ := mem_image.mp he
  obtain ⟨k,_,hk⟩ := mem_image.mp ho
  have h := (pow_right_strictMono₀ hq.one_lt).injective hk
  omega

private lemma powers_paired (q s : ℕ) :
    (∑ j ∈ range (2*s+2), q^j) = (q+1)*(∑ i ∈ range (s+1), q^(2*i)) := by
  induction s with
  | zero => simp [sum_range_succ, add_comm]
  | succ s ih =>
      calc
        (∑ j ∈ range (2*(s+1)+2), q^j) =
            (∑ j ∈ range (2*s+2), q^j) + q^(2*s+2) + q^(2*s+3) := by
          rw [show 2*(s+1)+2 = (2*s+2+1)+1 by omega,
            sum_range_succ (fun j => q^j) (2*s+2+1),
            sum_range_succ (fun j => q^j) (2*s+2)]
        _ = (q+1)*((∑ i ∈ range (s+1), q^(2*i)) + q^(2*(s+1))) := by
          rw [ih, show 2*s+2 = 2*(s+1) by omega,
            show 2*s+3 = 2*(s+1)+1 by omega, pow_succ]
          ring
        _ = _ := by rw [sum_range_succ (fun i => q^(2*i)) (s+1)]

private lemma two_power_sum (r : ℕ) :
    (∑ d ∈ (2^r : ℕ).divisors, d) = 2^(r+1)-1 := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  have h := geom_sum_mul_add (1 : ℕ) (r+1)
  norm_num at h
  omega

private lemma zumkeller_mul_coprime
    {u v : ℕ} (h : u.Coprime v)
    (hu : ∃ A ⊆ u.divisors, 2 * A.sum id = u.divisors.sum id) :
    ∃ A ⊆ (u*v).divisors, 2 * A.sum id = (u*v).divisors.sum id := by
  obtain ⟨A,hA,hs⟩ := hu
  refine ⟨products A v.divisors, products_subset hA (Subset.rfl), ?_⟩
  have hsum : (u*v).divisors.sum id = u.divisors.sum id * v.divisors.sum id :=
    h.sum_divisors_mul
  rw [sum_products h hA (Subset.rfl), hsum, ← mul_assoc, hs]

private lemma partition_two_prime (r q s : ℕ) (hq : q.Prime) (ho : Odd q)
    (hbound : q ≤ 2^(r+1)-1) :
    ∃ A ⊆ (2^r * q^(2*s+1)).divisors,
      2 * A.sum id = (2^r * q^(2*s+1)).divisors.sum id := by
  let w : ℕ := 2^r
  let M : ℕ := 2^(r+1)-1
  have hw : 0 < w := by dsimp [w]; positivity
  obtain ⟨l,hl⟩ := ho
  have M_eq : M = 2*w-1 := by simp [M,w,pow_succ,mul_comm]
  have hwlt : w + l < 2^(r+1) := by
    rw [pow_succ]
    change w + l < w * 2
    change q ≤ M at hbound
    omega
  have hylt : w-1 < 2^(r+1) := by
    rw [pow_succ]
    change w-1 < w*2
    omega
  obtain ⟨A,hA,hAs⟩ := binary_divisor_sum r (w+l) hwlt
  obtain ⟨B,hB,hBs⟩ := binary_divisor_sum r (w-1) hylt
  have hbal : 2 * (w+l + q * (w-1)) = M * (q+1) := by
    have hM : M = 2*(w-1)+1 := by omega
    have hW : w + l = (w-1)+1+l := by omega
    rw [hM, hW, hl]
    ring
  have h2q : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega)
  have hc : (2^r : ℕ).Coprime (q^(2*s+1)) := (h2q.pow_left _).pow_right _
  let E := pairedPowers q s 0
  let O := pairedPowers q s 1
  have hE : E ⊆ (q^(2*s+1)).divisors := pairedPowers_subset hq (by decide)
  have hO : O ⊆ (q^(2*s+1)).divisors := pairedPowers_subset hq (by decide)
  have hD : Disjoint E O := pairedPowers_disjoint hq s
  have odd_sum : O.sum id = q * E.sum id := by
    dsimp [O,E]
    rw [pairedPowers_sum hq, pairedPowers_sum hq, mul_sum]
    simp [pow_succ, mul_comm]
  have all_sum : (q^(2*s+1)).divisors.sum id = (q+1)*E.sum id := by
    rw [Nat.sum_divisors_prime_pow hq]
    dsimp [E]
    rw [pairedPowers_sum hq]
    simpa using powers_paired q s
  refine ⟨products A E ∪ products B O, union_subset (products_subset hA hE) (products_subset hB hO), ?_⟩
  have hsum : (2^r * q^(2*s+1)).divisors.sum id =
      (2^r : ℕ).divisors.sum id * (q^(2*s+1)).divisors.sum id := hc.sum_divisors_mul
  have htwo : (2^r : ℕ).divisors.sum id = M := two_power_sum r
  rw [sum_union (disjoint_products hc hA hB hE hO hD), sum_products hc hA hE,
      sum_products hc hB hO, hAs, hBs, odd_sum, hsum, htwo, all_sum]
  change 2*((w+l)*E.sum id + (w-1)*(q*E.sum id)) = M*((q+1)*E.sum id)
  calc
    _ = (2*(w+l + q*(w-1)))*E.sum id := by ring
    _ = _ := by rw [hbal]; ring

end GregoryDivisorPartition

namespace OMA.R_oeis_a332541_R2

open OMA.S_oeis_a332541

/-- The odd part of each denominator has a prime factor of odd exponent, expressed
as its exact prime-power factor and a coprime remainder. -/
def H1 : Prop := ∀ n : ℕ, 0 < n →
  ∃ q s m : ℕ, q.Prime ∧ Odd q ∧
    (2 ^ padicValNat 2 (a n) * q ^ (2*s+1)).Coprime m ∧
    a n = (2 ^ padicValNat 2 (a n) * q ^ (2*s+1)) * m

/-- The binary divisors span an interval at least as long as every odd prime factor. -/
def H2 : Prop := ∀ n q : ℕ, 0 < n → q.Prime → Odd q → q ∣ a n →
  q ≤ 2 ^ (padicValNat 2 (a n) + 1) - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a332541.main := by
  intro h1 h2 n hn
  obtain ⟨q,s,m,hq,ho,hcop,heq⟩ := h1 n hn
  let r := padicValNat 2 (a n)
  change (2^r * q^(2*s+1)).Coprime m at hcop
  change a n = (2^r * q^(2*s+1))*m at heq
  have hd : q ∣ a n := by
    calc
      q ∣ q^(2*s+1) := dvd_pow_self _ (by omega)
      _ ∣ 2^r * q^(2*s+1) := dvd_mul_left _ _
      _ ∣ (2^r * q^(2*s+1))*m := dvd_mul_right _ _
      _ = a n := heq.symm
  rw [heq]
  exact GregoryDivisorPartition.zumkeller_mul_coprime hcop
    (GregoryDivisorPartition.partition_two_prime r q s hq ho (h2 n q hn hq ho hd))

end OMA.R_oeis_a332541_R2
