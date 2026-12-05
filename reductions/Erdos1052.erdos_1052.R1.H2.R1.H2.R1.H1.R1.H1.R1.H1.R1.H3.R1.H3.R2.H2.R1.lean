import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2

/-!
# A new repeated divisor of the large Fermat component in the six-prime case

Credit: @UlteriorAI. The Fermat factors, primality certificates, and component-divisor
lemmas are from Denyven's parent reduction (#51048) and its prerequisites. The prime
factor lemma modulo three is due to @adammcarter. The product estimate extends
@ApolloLaboratory's `member_floor` argument to a finite subset.

The cofactor left in `Q^16 + 1` after removing `2 * 278849 * 1024006657` is two modulo
three. It supplies a new repeated prime exceeding 30000. The thick-product inequality
then forces a seventh member of `S`. The admissibility inequality rules out 4481 as a
divisor of `n` and lifts the exponent at 1024006657 to a multiple of 256. When this
exponent is 256 modulo 512, two more components are forced and `S` has at most sixteen members.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H2_R1

open Finset FermatNineData FermatNineObstructions F9Supply
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22

private theorem cofactor_member {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hg : ∀ z ∈ S, 2626 ≤ z)
    (h5 : 5 ∣ n) :
    let M : ℕ := 7455602825647884208337395736200454918783366342657
    let Q : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
    let K : Finset ℕ := {2424833, M, Q, 278849, 1024006657}
    let C : ℕ := (Q ^ 16 + 1) / (2 * 278849 * 1024006657)
    Q ∣ n → n.factorization Q % 32 = 16 →
    ∃ r ∈ S, r ∉ K ∧ 30000 < r ∧ r % 3 = 2 ∧ r ∣ C := by
  intro M largePrime knownPrimes cofactor hQ he
  obtain ⟨r, hp, hd, hm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 cofactor (by decide +kernel)
  have cop : cofactor.Coprime (30000).factorial := by
    rw [Nat.factorial_eq_factorialBinarySplitting]
    decide +kernel
  have big : 30000 < r := by
    by_contra! h
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes cop hd (Nat.dvd_factorial hp.pos h))
  have fresh : r ∉ knownPrimes := by
    intro h
    have hc : cofactor.Coprime (∏ z ∈ knownPrimes, z) := by decide +kernel
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hd (Finset.dvd_prod_of_mem id h))
  have h2 : r.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun h =>
    (by omega : ¬ r ≤ 2) (Nat.le_of_dvd (by decide) h)
  have hpr := prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
  have hrn := required_divisor hn hpr hQ h2 (hd.trans (by decide +kernel : cofactor ∣ largePrime ^ 16 + 1)) he
  have ex := saturated_3 hn hs hg hp hrn h5 (by omega) (show 3 ∣ r ^ 1 + 1 by rw [pow_one]; omega)
  have two := lift_power_of_two (by decide) (one_dvd _) ex
  exact ⟨r, member hs hp (by omega) (power_divides hn hp hrn two) (by decide), fresh, big, hm, hd⟩

private theorem seven_members {S knownPrimes : Finset ℕ} {r : ℕ} (hk : knownPrimes ⊆ S)
    (card : knownPrimes.card = 5)
    (numeric : (1 + 5 / (30000 : ℚ)) * (∏ z ∈ knownPrimes, (1 + 5 / (z : ℚ))) ≤ 5001 / 5000)
    (hr : r ∈ S) (fresh : r ∉ knownPrimes) (big : 30000 < r)
    (gain : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : 7 ≤ S.card := by
  have big' : (30000 : ℚ) ≤ (r : ℚ) := by exact_mod_cast big.le
  have small : 1 + 5 / (r : ℚ) ≤ 1 + 5 / (30000 : ℚ) :=
    add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 5) (by norm_num : (0 : ℚ) < 30000) big') 1
  have gain6 : (∏ z ∈ insert r knownPrimes, (1 + 5 / (z : ℚ))) ≤ 5001 / 5000 := by
    rw [Finset.prod_insert fresh]
    have pos : 0 ≤ ∏ z ∈ knownPrimes, (1 + 5 / (z : ℚ)) := Finset.prod_nonneg fun _ _ => by positivity
    exact (mul_le_mul_of_nonneg_right small pos).trans numeric
  have lt := more_than_list (Finset.insert_subset hr hk) gain gain6
  rw [Finset.card_insert_of_notMem fresh, card] at lt
  omega

private theorem subproduct_bound {S T : Finset ℕ} {k : ℕ} (hT : T ⊆ S) (hk : k ≤ S.card)
    (hs : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∏ z ∈ T, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (k : ℚ))) ≤ 2101 / 2097 := by
  let f (j z : ℕ) : ℚ := ((z : ℚ) + 1) / ((z : ℚ) - 2 - (j : ℚ))
  have hkc : (k : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hk
  have lower (z : ℕ) (hz : z ∈ S) : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hs z hz).2
  have one (z : ℕ) (hz : z ∈ S) : 1 ≤ f S.card z := by
    have lo := lower z hz
    dsimp [f]
    rw [le_div_iff₀ (by linarith)]
    linarith
  calc
    _ ≤ ∏ z ∈ T, f S.card z := by
      apply Finset.prod_le_prod
      · intro z hz
        have lo := lower z (hT hz)
        exact div_nonneg (by positivity) (by linarith)
      · intro z hz
        have lo := lower z (hT hz)
        exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    _ ≤ ∏ z ∈ S, f S.card z := Finset.prod_le_prod_of_subset_of_one_le hT
      (fun z hz => zero_le_one.trans (one z (hT hz))) (fun z hz _ => one z hz)
    _ ≤ _ := hprod

/-- Removing an odd source with a simple prime divisor at the base exponent leaves
an exact balance for the remaining sources. -/
private theorem remaining_supply {n b p d : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hb : b ∈ n.primeFactors.erase 2) (base : ¬ p ∣ b) (degree : ¬ p ∣ d)
    (hd : p ∣ b ^ d + 1) (hds : ¬ p ^ 2 ∣ b ^ d + 1)
    (he : n.factorization b % (2 * d) = d)
    (supply : (∑ u ∈ n.primeFactors.erase 2, (1 + u ^ n.factorization u).factorization p) = n.factorization p) :
    (∑ u ∈ (n.primeFactors.erase 2).erase b, (1 + u ^ n.factorization u).factorization p) +
      1 + (n.factorization b).factorization p = n.factorization p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let e := n.factorization b
  let t := 2 * (e / (2 * d)) + 1
  have heq : e = d * t := by
    have hm := Nat.div_add_mod e (2 * d)
    change e % (2 * d) = d at he
    rw [he] at hm
    dsimp only [t]
    calc e = 2 * d * (e / (2 * d)) + d := hm.symm
         _ = _ := by ring
  have ht : Odd t := ⟨_, rfl⟩
  have val := padicValNat.pow_add_pow (p := p) (x := b ^ d) (y := 1) hpo hd
    (fun h => base (hp.dvd_of_dvd_pow h)) ht
  rw [one_pow, ← pow_mul, ← heq] at val
  have one := val_one_of_simple (by positivity : b ^ d + 1 ≠ 0) hp hd hds
  rw [Nat.factorization_def _ hp] at one
  have te : e.factorization p = t.factorization p := by
    have dpos : d ≠ 0 := fun h => degree (h ▸ dvd_zero p)
    rw [heq, Nat.factorization_mul dpos ht.pos.ne', Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd degree, zero_add]
  have component : (1 + b ^ e).factorization p = 1 + e.factorization p := by
    rw [Nat.add_comm 1, te, Nat.factorization_def _ hp, Nat.factorization_def _ hp, val, one]
  have cut := Finset.sum_erase_add (n.primeFactors.erase 2) (fun u => (1 + u ^ n.factorization u).factorization p) hb
  change (1 + b ^ n.factorization b).factorization p = 1 + (n.factorization b).factorization p at component
  rw [component, supply] at cut
  simpa only [Nat.add_assoc] using cut

private theorem exclude_4481 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hc : 6 ≤ S.card)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hf : ∀ p : ℕ, p.Prime → p < 2100 →
      p ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ p ∣ n) : ¬ 4481 ∣ n := by
  intro hd
  have hp : Nat.Prime 4481 := by norm_num
  have ex := excluded_residue hn hp hd (by decide : Nat.Coprime 83 2)
    (by decide : 83 ∣ 4481 ^ 1 + 1) (hf 83 (by decide) (by decide) (by decide))
  have two := lift_power_of_two (by decide) (one_dvd _) ex
  have hm := member hs hp (by decide) (power_divides hn hp hd two) (by decide)
  have cmp := subproduct_bound (Finset.singleton_subset_iff.mpr hm) hc hadm hprod
  exact (by decide +kernel : ¬ (∏ z ∈ ({4481} : Finset ℕ), (((z : ℚ) + 1) / ((z : ℚ) - 2 - 6))) ≤ 2101 / 2097) cmp

private theorem lift_256 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hE : 1024006657 ∣ n)
    (base : 64 ∣ n.factorization 1024006657) (hf : ∀ p : ℕ, p.Prime → p < 2100 →
      p ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ p ∣ n) (absent : ¬ 4481 ∣ n) :
    256 ∣ n.factorization 1024006657 := by
  have ex64 := excluded_residue hn prime_1024006657 hE (by decide : Nat.Coprime 4481 2)
    (by decide +kernel : 4481 ∣ 1024006657 ^ 64 + 1) absent
  have ex128 := excluded_residue hn prime_1024006657 hE (by decide : Nat.Coprime 257 2)
    (by decide +kernel : 257 ∣ 1024006657 ^ 128 + 1) (hf 257 (by norm_num) (by decide) (by decide))
  exact lift_power_of_two (by decide) (lift_power_of_two (by decide) base ex64) ex128

private theorem order_eight {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hg : ∀ z ∈ S, 2626 ≤ z)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hleft : 278849 ∈ S) (h19 : 19 ∣ n) (hE : 1024006657 ∣ n) (hf : ∀ p : ℕ, p.Prime → p < 2100 →
      p ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ p ∣ n)
    (absent : ¬ 4481 ∣ n) (he : n.factorization 1024006657 % 512 = 256) :
    10753 ^ 8 ∣ n ∧ 8 ∣ n.factorization 10753 ∧ 176641 ∣ n ∧
    n.factorization 176641 % 32 ≠ 16 ∧ S.card ≤ 16 := by
  have hp : Nat.Prime 10753 := by norm_num
  have h1 := required_divisor hn prime_1024006657 hE (by decide : Nat.Coprime 10753 2)
    (by decide +kernel : 10753 ∣ 1024006657 ^ 256 + 1) he
  have h2 := required_divisor hn prime_1024006657 hE (by decide : Nat.Coprime 176641 2)
    (by decide +kernel : 176641 ∣ 1024006657 ^ 256 + 1) he
  have ex1 := excluded_residue hn hp h1 (by decide : Nat.Coprime 283 2)
    (by decide : 283 ∣ 10753 ^ 1 + 1) (hf 283 (by norm_num) (by decide) (by decide))
  have ex2 := saturated_5 hn hs hg hp h1 h19 (by decide) (by decide : 5 ∣ 10753 ^ 2 + 1)
  have ex4 := excluded_residue hn hp h1 (by decide : Nat.Coprime 17 2)
    (by decide : 17 ∣ 10753 ^ 4 + 1) (hf 17 (by decide) (by decide) (by decide))
  have d2 := lift_power_of_two (by decide) (one_dvd _) ex1
  have d8 := lift_power_of_two (by decide) (lift_power_of_two (by decide) d2 ex2) ex4
  have power := power_divides hn hp h1 d8
  have ex16 := excluded_residue hn (by norm_num : Nat.Prime 176641) h2 (by decide : Nat.Coprime 4481 2)
    (by decide +kernel : 4481 ∣ 176641 ^ 16 + 1) absent
  refine ⟨power, d8, h2, ex16, ?_⟩
  by_contra! tooMany
  have sub : ({10753, 278849} : Finset ℕ) ⊆ S := Finset.insert_subset
    (member hs hp (by decide) power (by decide)) (Finset.singleton_subset_iff.mpr hleft)
  have cmp := subproduct_bound sub (show 17 ≤ S.card from tooMany) hadm hprod
  exact (by decide +kernel : ¬ (∏ z ∈ ({10753, 278849} : Finset ℕ),
    (((z : ℚ) + 1) / ((z : ℚ) - 2 - 17))) ≤ 2101 / 2097) cmp

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
  let a := padicValNat 2 n
  let v := n.factorization
  let P := n.primeFactors.erase 2
  let supply (T : Finset ℕ) (p : ℕ) := ∑ u ∈ T, (1 + u ^ v u).factorization p
  let cost (T : Finset ℕ) := ∏ z ∈ T, ((z : ℚ) + 1) / ((z : ℚ) - 2 - T.card)
  let L : Finset ℕ := {2,3,5,7,19,31,223,607}
  let M : ℕ := 7455602825647884208337395736200454918783366342657
  let Q : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
  let E : ℕ := 1024006657
  ¬ Squarefree (n / 2 ^ a) →
  (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
  (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) → cost S ≤ 2101 / 2097 →
  (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
  (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
    cost N ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
    ∀ z ∈ N, z % 3 = 2 → Even (v z)) →
  (∀ p ∈ L, p ∣ n) → (∀ p : ℕ, p.Prime → p ∣ n → p < 2100 → p ∈ L) →
  5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → a % 1024 = 512 →
  4 ∣ a → 16 ∣ a → a % 64 ≠ 32 → 48 ≤ a →
  2424833 ^ 4 ∣ n → v 2424833 % 16 ≠ 8 → M ^ 64 ∣ n → 64 ∣ v M → Q ^ 4 ∣ n →
  4 ∣ v Q → v Q % 16 ≠ 8 → v Q % 64 ≠ 32 → v Q % 256 ≠ 128 → v Q % 32 = 16 →
  (∀ p ∈ ({2424833,M,Q} : Finset ℕ), p ∈ S ∧ supply P p + 1 + a.factorization p = v p) →
  278849 ^ 2 ∣ n → 2 ∣ v 278849 → E ^ 64 ∣ n → 64 ∣ v E →
  (∃ r ∈ S, r ∉ ({2424833,M,Q,278849,E} : Finset ℕ) ∧ 30000 < r ∧ r % 3 = 2 ∧
    r ∣ (Q ^ 16 + 1) / (2 * 278849 * E)) →
  7 ≤ S.card → (¬ 4481 ∣ n) →
  (∀ p ∈ ({278849,E} : Finset ℕ), supply P p = v p ∧
    supply (P.erase Q) p + 1 + (v Q).factorization p = v p) →
  v E % 512 = 256 → E ^ 256 ∣ n → 10753 ^ 8 ∣ n → 8 ∣ v 10753 →
  176641 ∣ n → v 176641 % 32 ≠ 16 → S.card ≤ 16 →
  (∀ p ∈ ({10753,176641} : Finset ℕ),
    supply (P.erase E) p + 1 + (v E).factorization p = v p) → a ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
  let a := padicValNat 2 n
  let v := n.factorization
  let P := n.primeFactors.erase 2
  let supply (T : Finset ℕ) (p : ℕ) := ∑ u ∈ T, (1 + u ^ v u).factorization p
  let cost (T : Finset ℕ) := ∏ z ∈ T, ((z : ℚ) + 1) / ((z : ℚ) - 2 - T.card)
  let L : Finset ℕ := {2,3,5,7,19,31,223,607}
  let M : ℕ := 7455602825647884208337395736200454918783366342657
  let Q : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
  let E : ℕ := 1024006657
  ¬ Squarefree (n / 2 ^ a) →
  (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
  (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) → cost S ≤ 2101 / 2097 →
  (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
  (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
    cost N ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
    ∀ z ∈ N, z % 3 = 2 → Even (v z)) →
  (∀ p ∈ L, p ∣ n) → (∀ p : ℕ, p.Prime → p ∣ n → p < 2100 → p ∈ L) →
  5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → a % 1024 = 512 →
  4 ∣ a → 16 ∣ a → a % 64 ≠ 32 → 48 ≤ a →
  2424833 ^ 4 ∣ n → v 2424833 % 16 ≠ 8 → M ^ 64 ∣ n → 64 ∣ v M → Q ^ 4 ∣ n →
  4 ∣ v Q → v Q % 16 ≠ 8 → v Q % 64 ≠ 32 → v Q % 256 ≠ 128 → v Q % 32 = 16 →
  (∀ p ∈ ({2424833,M,Q} : Finset ℕ), p ∈ S ∧ supply P p + 1 + a.factorization p = v p) →
  278849 ^ 2 ∣ n → 2 ∣ v 278849 → E ^ 64 ∣ n → 64 ∣ v E →
  (∃ r ∈ S, r ∉ ({2424833,M,Q,278849,E} : Finset ℕ) ∧ 30000 < r ∧ r % 3 = 2 ∧
    r ∣ (Q ^ 16 + 1) / (2 * 278849 * E)) →
  7 ≤ S.card → (¬ 4481 ∣ n) →
  (∀ p ∈ ({278849,E} : Finset ℕ), supply P p = v p ∧
    supply (P.erase Q) p + 1 + (v Q).factorization p = v p) →
  512 ∣ v E → E ^ 512 ∣ n → S.card ≤ 44 → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2.H2 := by
  rintro ⟨A, low⟩ ⟨B, high⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hs hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hthick hc2 hc44 hg hex ha hfirst hfirstRes
    M Q roots hMpow hMval hQpow hQval hQ8 hQ32 hQ128 hc4 hQ16 hc6 left right
  have hf : ∀ p : ℕ, p.Prime → p < 2100 →
      p ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ p ∣ n := by
    intro p hp lt outside hd
    apply outside
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hsmall p hp hd lt
  have h2 : 2 ∣ n := by
    by_contra h
    have hz := Nat.factorization_eq_zero_of_not_dvd h
    rw [Nat.factorization_def _ Nat.prime_two] at hz
    exact (by decide : ¬ (48 : ℕ) ≤ 0) (hz ▸ h48)
  have listed : ∀ p ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ), p ∣ n := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2
    · exact h3
    · exact h5
    · exact h7
    · exact h19
    · exact h31
    · exact h223
    · exact h607
  have small : ∀ p : ℕ, p.Prime → p ∣ n → p < 2100 → p ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ) := by
    intro p hp hd lt
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hsmall p hp hd lt
  have hQprime : Q.Prime := prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
  have hQ : Q ∣ n := (dvd_pow_self Q (by decide : 4 ≠ 0)).trans hQpow
  have hE : 1024006657 ∣ n := (dvd_pow_self _ (by decide : 64 ≠ 0)).trans right.1
  have hleft := member hs prime_278849 (by decide) left.1 (by decide)
  have hright := member hs prime_1024006657 (by decide) right.1 (by decide)
  obtain ⟨r, hr, fresh, big, rm, rd⟩ := cofactor_member hn hs hg h5 hQ hQ16
  let knownPrimes : Finset ℕ := {2424833, M, Q, 278849, 1024006657}
  have known : knownPrimes ⊆ S := by
    simp only [knownPrimes, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨(roots 2424833 (by simp)).1, (roots M (by simp)).1, (roots Q (by simp)).1, hleft, hright⟩
  have seven := seven_members known (by decide) (by decide +kernel) hr fresh big hthick
  have witness : ∃ r ∈ S, r ∉ ({2424833, M, Q, 278849, 1024006657} : Finset ℕ) ∧ 30000 < r ∧
      r % 3 = 2 ∧ r ∣ (Q ^ 16 + 1) / (2 * 278849 * 1024006657) := ⟨r, hr, fresh, big, rm, rd⟩
  have absent := exclude_4481 hn hs hc6 hadm hprod hf
  have d256 := lift_256 hn hE right.2.1 hf absent
  have qmem : Q ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr
    ⟨by decide, Nat.mem_primeFactors.mpr ⟨hQprime, hQ, hn.2.ne'⟩⟩
  have qSupply : ∀ p ∈ ({278849, 1024006657} : Finset ℕ),
      (∑ u ∈ n.primeFactors.erase 2, (1 + u ^ n.factorization u).factorization p) = n.factorization p ∧
      (∑ u ∈ (n.primeFactors.erase 2).erase Q, (1 + u ^ n.factorization u).factorization p) +
        1 + (n.factorization Q).factorization p = n.factorization p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨left.2.2, remaining_supply (d := 16) prime_278849 (by decide) qmem (by decide +kernel) (by decide)
        (by decide +kernel) (by decide +kernel) hQ16 left.2.2⟩
    · exact ⟨right.2.2, remaining_supply (d := 16) prime_1024006657 (by decide) qmem (by decide +kernel) (by decide)
        (by decide +kernel) (by decide +kernel) hQ16 right.2.2⟩
  by_cases he : n.factorization 1024006657 % 512 = 256
  · obtain ⟨power, val, d176641, ex16, upper⟩ := order_eight hn hs hg hadm hprod hleft h19 hE hf absent he
    have emem : 1024006657 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr
      ⟨by decide, Nat.mem_primeFactors.mpr ⟨prime_1024006657, hE, hn.2.ne'⟩⟩
    have eSupply : ∀ p ∈ ({10753, 176641} : Finset ℕ),
        (∑ u ∈ (n.primeFactors.erase 2).erase 1024006657, (1 + u ^ n.factorization u).factorization p) +
          1 + (n.factorization 1024006657).factorization p = n.factorization p := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · have hp : Nat.Prime 10753 := by norm_num
        exact remaining_supply (d := 256) hp (by decide) emem (by decide) (by decide) (by decide +kernel)
          (by decide +kernel) he (only_odd_suppliers hn h2 hp (by decide) (by decide) ha)
      · have hp : Nat.Prime 176641 := by norm_num
        exact remaining_supply (d := 256) hp (by decide) emem (by decide) (by decide) (by decide +kernel)
          (by decide +kernel) he (only_odd_suppliers hn h2 hp (by decide) (by decide) ha)
    exact (low n hn S hns hs hadm hprod hg hex hN listed small hthick ha h4 h16 h64 h48
      hfirst hfirstRes hMpow hMval hQpow hQval hQ8 hQ32 hQ128 hQ16 roots
      left.1 left.2.1 right.1 right.2.1 witness seven absent qSupply
      he (power_divides hn prime_1024006657 hE d256) power val d176641 ex16 upper eSupply).trans (le_max_left A B)
  · have d512 := lift_power_of_two (by decide) d256 he
    exact (high n hn S hns hs hadm hprod hg hex hN listed small hthick ha h4 h16 h64 h48
      hfirst hfirstRes hMpow hMval hQpow hQval hQ8 hQ32 hQ128 hQ16 roots
      left.1 left.2.1 right.1 right.2.1 witness seven absent qSupply
      d512 (power_divides hn prime_1024006657 hE d512) hc44).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H2_R1
