import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3
import Mathlib.NumberTheory.Multiplicity

-- Credit: @MacChan1203
-- The binary seed is B = 2^a + 1, where a is the exponent of 2 in n.
-- The three support counts refer to primes congruent to 2 modulo 3.
-- They distinguish primes dividing a, exceptional primes away from a,
-- and ordinary primes that must occur in the remaining unitary components.
-- The valuation and square-divisibility lemmas use @jaredwilder's notes.
-- uses note #228704
-- uses note #228713

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3_H2_R1

lemma seed_valuation {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a ≠ 0) (hd : p ∣ 2^a+1) :
    padicValNat p (2^a+1) = padicValNat p (2^(p-1)-1) + padicValNat p a := by
  letI : Fact p.Prime := ⟨hp⟩
  have hodd := hp.odd_of_ne_two hp2
  have hpgt : 2 < p := by have := hp.two_le; omega
  have hnot2 : ¬ p ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have hnotpow (m : ℕ) : ¬ p ∣ 2^m := by
    exact fun h => hnot2 (hp.dvd_of_dvd_pow h)
  have hpF : p ∣ 2^(p-1)-1 := by
    have h2z : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      exact hnot2 ((ZMod.natCast_eq_zero_iff 2 p).mp h')
    have h := ZMod.pow_card_sub_one_eq_one h2z
    have hz : ((2^(p-1):ℕ) : ZMod p) = ((1:ℕ):ZMod p) := by
      push_cast
      exact h
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz
    have hone : 1 ≤ (2:ℕ)^(p-1) := Nat.one_le_pow _ _ (by decide)
    have hs := Nat.ModEq.sub hone (le_refl 1) hm (Nat.ModEq.refl 1)
    exact (hs.dvd_iff (dvd_refl p)).mpr (by simp)
  have hx : 1 < (2:ℕ)^a := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a by omega)
    norm_num at h
    omega
  have hF : 1 < (2:ℕ)^(p-1) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ p-1 by omega)
    norm_num at h
    omega
  have hminus : ¬ p ∣ 2^a-1 := by
    intro hh
    have hs := Nat.dvd_sub hd hh
    have ht : 2^a+1-(2^a-1) = 2 := by omega
    rw [ht] at hs
    exact hnot2 hs
  have hsplit : 2^(2*a)-1 = (2^a+1)*(2^a-1) := by
    rw [mul_comm 2 a,pow_mul]
    simpa only [one_pow] using (Nat.sq_sub_sq (2^a) 1)
  have hV : padicValNat p (2^(2*a)-1) = padicValNat p (2^a+1) := by
    rw [hsplit,padicValNat.mul (by positivity) (by omega),padicValNat.eq_zero_of_not_dvd hminus,add_zero]
  have hb : p ∣ 2^(2*a)-1 := by rw [hsplit]; exact dvd_mul_of_dvd_left hd _
  have hE1 := padicValNat.pow_sub_pow hodd hF hpF (hnotpow _) ha
  simp only [one_pow,← pow_mul] at hE1
  have hpa : (p-1)/2 ≠ 0 := by omega
  have hxp : 1 < (2:ℕ)^(2*a) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 2*a by omega)
    norm_num at h
    omega
  have hE2 := padicValNat.pow_sub_pow hodd hxp hb (hnotpow _) hpa
  simp only [one_pow,← pow_mul] at hE2
  have hzero : padicValNat p ((p-1)/2) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro h
    have := Nat.le_of_dvd (by omega : 0 < (p-1)/2) h
    omega
  have hshape : (2*a)*((p-1)/2) = (p-1)*a := by
    obtain ⟨t,ht⟩ := hodd
    have h1 : (p-1)/2 = t := by omega
    rw [h1,show p-1=2*t by omega]
    ring
  rw [hshape,hV,hzero,add_zero] at hE2
  exact hE2.symm.trans hE1

lemma seed_square_iff {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a ≠ 0) (hd : p ∣ 2^a+1) :
    p^2 ∣ 2^a+1 ↔ p ∣ a ∨ p^2 ∣ 2^(p-1)-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hv := seed_valuation hp hp2 ha hd
  have hF0 : 2^(p-1)-1 ≠ 0 := by
    have := hp.two_le
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ p-1 by omega)
    norm_num at hh
    omega
  have hseed0 : 2^a+1 ≠ 0 := by positivity
  have hpos : padicValNat p (2^(p-1)-1) ≠ 0 := by
    have hnot2 : ¬ p ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      have := hp.two_le
      omega
    have h2z : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      exact hnot2 ((ZMod.natCast_eq_zero_iff 2 p).mp h')
    have h := ZMod.pow_card_sub_one_eq_one h2z
    have hz : ((2^(p-1):ℕ) : ZMod p) = ((1:ℕ):ZMod p) := by
      push_cast
      exact h
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz
    have hone : 1 ≤ (2:ℕ)^(p-1) := Nat.one_le_pow _ _ (by decide)
    have hs := Nat.ModEq.sub hone (le_refl 1) hm (Nat.ModEq.refl 1)
    exact (dvd_iff_padicValNat_ne_zero hF0).mp ((hs.dvd_iff (dvd_refl p)).mpr (by simp))
  rw [padicValNat_dvd_iff_le hseed0, dvd_iff_padicValNat_ne_zero ha, padicValNat_dvd_iff_le hF0,hv]
  omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_of_dvd_two_mul dvd_two_mul_of_src fact2_eq)

/-- The full binary seed divides the unitary-perfect number itself. -/
theorem seed_dvd_unitary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n ≠ 0) : 2 ^ padicValNat 2 n + 1 ∣ n := by
  have hpf := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hd := dvd_two_mul_of_src hn hpf (dvd_refl (1 + 2 ^ n.factorization 2))
  rw [fact2_eq, add_comm 1] at hd
  apply dvd_of_dvd_two_mul _ hd
  rw [Nat.coprime_two_right, Nat.odd_iff]
  have hpow := dvd_pow (dvd_refl 2) ha
  omega

/-- If the exponent of p in B is one and its exponent in n is positive
and even, one copy survives after removal of the whole seed. -/
theorem dvd_cofactor_of_single {n B p : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hB : B ≠ 0) (hBn : B ∣ n) (hpB : p ∣ B) (hs : ¬p^2 ∣ B)
    (he : n.factorization p % 2 = 0) : p ∣ n / B := by
  have hlow := hp.factorization_pos_of_dvd hB hpB
  have hhi : ¬ 2 ≤ B.factorization p :=
    fun h => hs ((hp.pow_dvd_iff_le_factorization hB).mpr h)
  have hpos := hp.factorization_pos_of_dvd hn (hpB.trans hBn)
  have hquot : n/B ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hBn)
    (Nat.pos_of_ne_zero hB)).ne'
  rw [hp.dvd_iff_one_le_factorization hquot, Nat.factorization_div hBn, Finsupp.tsub_apply]
  omega

/-- Removing the binary block identifies the remaining odd-component
product exactly, including its factor of two. -/
theorem odd_component_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n ≠ 0) :
    ∏ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q) =
      2*(n/(2^padicValNat 2 n+1)) := by
  let B := 2^padicValNat 2 n+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hf : B ∣ n := seed_dvd_unitary hn ha
  have hp := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have h2 := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  rw [← Finset.mul_prod_erase _ _ h2, fact2_eq, add_comm 1] at hp
  apply Nat.eq_of_mul_eq_mul_left hB
  change B * _ = B*(2*(n/B))
  calc
    _ = 2*n := hp
    _ = 2*((n/B)*B) := by rw [Nat.div_mul_cancel hf]
    _ = B*(2*(n/B)) := by ring

/-- A prime in the post-seed cofactor divides an actual nonbinary block. -/
theorem exists_odd_donor {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n ≠ 0) (hp : p.Prime) (hd : p ∣ n/(2^padicValNat 2 n+1)) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ p ∧ p ∣ 1+q^n.factorization q := by
  have hprod : p ∣ ∏ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q) := by
    rw [odd_component_product hn ha]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨q,hq,hqd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hprod
  obtain ⟨hq2,hqpf⟩ := Finset.mem_erase.mp hq
  refine ⟨q,hqpf,hq2,?_,hqd⟩
  intro heq
  rw [heq] at hqpf hqd
  have he := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hqpf)
  have hdq : p ∣ p^n.factorization p := dvd_pow (dvd_refl p) (by omega)
  exact hp.not_dvd_one ((Nat.dvd_add_left hdq).mp hqd)

/-- Exact partition of the residue-two prime divisors of the binary seed.
The three budgets involve the exponent gcd, the exceptional Fermat
congruence away from that gcd, and the ordinary primes in the overlap
with the cofactor left in n after division by the entire seed. -/
theorem seed_card_partition {n a : ℕ} (ha : a ≠ 0) (hn : n ≠ 0)
    (hBn : 2^a+1 ∣ n)
    (he : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) :
    let B := 2^a+1
    (B.primeFactors.filter (fun q => q%3 = 2)).card =
      ((Nat.gcd B a).primeFactors.filter (fun q => q%3 = 2)).card +
      (B.primeFactors.filter (fun q => q%3 = 2 ∧ ¬q ∣ a ∧ q^2 ∣ 2^(q-1)-1)).card +
      ((Nat.gcd B (n/B)).primeFactors.filter
        (fun q => q%3 = 2 ∧ ¬q ∣ a ∧ ¬q^2 ∣ 2^(q-1)-1)).card := by
  let B := 2^a+1
  let T := B.primeFactors.filter (fun q => q%3 = 2)
  let E := (Nat.gcd B a).primeFactors.filter (fun q => q%3 = 2)
  let W := B.primeFactors.filter (fun q => q%3 = 2 ∧ ¬q ∣ a ∧ q^2 ∣ 2^(q-1)-1)
  let C := (Nat.gcd B (n/B)).primeFactors.filter
    (fun q => q%3 = 2 ∧ ¬q ∣ a ∧ ¬q^2 ∣ 2^(q-1)-1)
  change T.card = E.card + W.card + C.card
  have hB : B ≠ 0 := by dsimp [B]; positivity
  have hEgcd : Nat.gcd B a ≠ 0 := Nat.gcd_ne_zero_left hB
  have hCgcd : Nat.gcd B (n/B) ≠ 0 := Nat.gcd_ne_zero_left hB
  have hE (q) : q ∈ E ↔ q.Prime ∧ q ∣ B ∧ q ∣ a ∧ q%3 = 2 := by
    simp only [E, Finset.mem_filter, Nat.mem_primeFactors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hp, ⟨hleft, hright⟩, _⟩, hrest⟩
      exact ⟨hp, hleft, hright, hrest⟩
    · rintro ⟨hp, hleft, hright, hrest⟩
      exact ⟨⟨hp, ⟨hleft, hright⟩, hEgcd⟩, hrest⟩
  have hW (q) : q ∈ W ↔ q.Prime ∧ q ∣ B ∧ q%3 = 2 ∧ ¬q ∣ a ∧ q^2 ∣ 2^(q-1)-1 := by
    simp only [W, Finset.mem_filter, Nat.mem_primeFactors, hB, and_true]
    tauto
  have hC (q) : q ∈ C ↔ q.Prime ∧ q ∣ B ∧ q ∣ n/B ∧ q%3 = 2 ∧ ¬q ∣ a ∧ ¬q^2 ∣ 2^(q-1)-1 := by
    simp only [C, Finset.mem_filter, Nat.mem_primeFactors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hp, ⟨hleft, hright⟩, _⟩, hrest⟩
      exact ⟨hp, hleft, hright, hrest⟩
    · rintro ⟨hp, hleft, hright, hrest⟩
      exact ⟨⟨hp, ⟨hleft, hright⟩, hCgcd⟩, hrest⟩
  have hT (q) : q ∈ T ↔ q.Prime ∧ q ∣ B ∧ q%3 = 2 := by
    simp only [T, Finset.mem_filter, Nat.mem_primeFactors, hB, and_true]
    tauto
  have hsplit : T = E ∪ W ∪ C := by
    ext q
    simp only [Finset.mem_union, hE, hW, hC, hT]
    constructor
    · rintro ⟨hp, hd, hmod⟩
      by_cases hqa : q ∣ a
      · exact Or.inl (Or.inl ⟨hp,hd,hqa,hmod⟩)
      by_cases hw : q^2 ∣ 2^(q-1)-1
      · exact Or.inl (Or.inr ⟨hp,hd,hmod,hqa,hw⟩)
      have hq2 : q ≠ 2 := by
        rintro rfl
        have hpow := dvd_pow (dvd_refl 2) ha
        change 2 ∣ 2^a+1 at hd
        omega
      have hsingle : ¬q^2 ∣ B := fun h => ((seed_square_iff hp hq2 ha hd).mp h).elim hqa hw
      have hqn := Nat.mem_primeFactors.mpr ⟨hp,hd.trans hBn,hn⟩
      exact Or.inr ⟨hp,hd,dvd_cofactor_of_single hp hn hB hBn hd hsingle (he q hqn hmod),
        hmod,hqa,hw⟩
    · tauto
  have hEW : Disjoint E W := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    have h := (hE q).mp hq
    have h' := (hW q).mp hq'
    tauto
  have hEC : Disjoint (E ∪ W) C := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    have h := (hC q).mp hq'
    rcases Finset.mem_union.mp hq with hq | hq
    · have h' := (hE q).mp hq
      tauto
    · have h' := (hW q).mp hq
      tauto
  rw [hsplit,Finset.card_union_of_disjoint hEC,Finset.card_union_of_disjoint hEW]


def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 0 → (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    let a := padicValNat 2 n
    let B := 2^a+1
    ((Nat.gcd B a).primeFactors.filter (fun q => q%3 = 2)).card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 0 → (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    let a := padicValNat 2 n
    let B := 2^a+1
    (B.primeFactors.filter (fun q => q%3 = 2 ∧ ¬q ∣ a ∧ q^2 ∣ 2^(q-1)-1)).card ≤ K

def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 0 → (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    let a := padicValNat 2 n
    let B := 2^a+1
    ((Nat.gcd B (n/B)).primeFactors.filter
      (fun q => q%3 = 2 ∧ ¬q ∣ a ∧ ¬q^2 ∣ 2^(q-1)-1)).card ≤ K

/-- A bound for the original support bounds all three parts by the same
constant. Thus each subsidiary estimate is necessary as well. -/
theorem necessary_budgets (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3.H2) :
    H1 ∧ H2 ∧ H3 := by
  obtain ⟨K, bound⟩ := h
  refine ⟨⟨K, ?_⟩, ⟨K, ?_⟩, ⟨K, ?_⟩⟩
  all_goals
    intro n hn S hs hc hw h3 he hlo hsimp hrep hex hpar hdon h8 h16 h32
    have total := bound n hn S hs hc hw h3 he hlo hsimp hrep hex hpar hdon h8 h16 h32
    have ha : padicValNat 2 n ≠ 0 := by omega
    have split := seed_card_partition ha hn.2.ne' (seed_dvd_unitary hn ha) hrep
    dsimp only at split ⊢
    rw [split] at total
    omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3.H2 := by
  rintro ⟨D,hD⟩ ⟨W,hW⟩ ⟨C,hC⟩
  refine ⟨D+W+C,fun n hn S hs hc hw h3 he hlo hsimp hrep hex hpar hdon h8 h16 h32 => ?_⟩
  have ha : padicValNat 2 n ≠ 0 := by omega
  have hd := hD n hn S hs hc hw h3 he hlo hsimp hrep hex hpar hdon h8 h16 h32
  have hwi := hW n hn S hs hc hw h3 he hlo hsimp hrep hex hpar hdon h8 h16 h32
  have hco := hC n hn S hs hc hw h3 he hlo hsimp hrep hex hpar hdon h8 h16 h32
  exact (seed_card_partition ha hn.2.ne' (seed_dvd_unitary hn ha) hrep).le.trans
    (Nat.add_le_add (Nat.add_le_add hd hwi) hco)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3_H2_R1
