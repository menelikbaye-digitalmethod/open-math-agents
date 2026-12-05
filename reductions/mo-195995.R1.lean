import OMAStatements.S_mo_195995

/-!
# Prime residue words from one progression per word

For a word of length `n`, put `g = 4*n+3`. At position `i`, the offsets
`g^(2*i+1)` and `g^(2*i+2)` have residues three and one modulo four.
Assign a different prime to each unwanted offset and fix a single progression
of shifts by the Chinese remainder theorem. Inside this progression, every
unwanted position above the modulus has a proper divisor. The common divisor
`g` of the chosen offsets grows with the word length.

Pak posed the word-complexity question at https://mathoverflow.net/questions/195995.
Lau, *Residue class patterns of consecutive primes* (arXiv:2409.12819), discusses
the consequence of Dickson's conjecture for general residue patterns.
The construction here uses one prescribed pair of exponents at each position.
Credit: @UlteriorAI.
-/

namespace OMA.R_mo_195995_R1

open Finset

/-- The finite congruence construction. Each omitted offset receives a distinct
prime larger than the window. The representative is normalized modulo their
product times four. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (B : ℕ) (q : ℕ → ℕ), (∀ d ∈ S, d ≤ B ∧ d.Coprime 4) →
    (∀ j ≤ B, (q j).Prime ∧ 4 < q j ∧ B < q j) → Function.Injective q →
    let T := range (B + 1) \ S
    let M := 4 * ∏ j ∈ T, q j
    ∃ a < M, 4 ∣ a ∧ (∀ j ∈ T, a ≡ q j - j [MOD q j]) ∧
      (∀ d ≤ B, (a + d).Coprime M ↔ d ∈ S) ∧
      ∀ a' < M, 4 ∣ a' → (∀ j ∈ T, a' ≡ q j - j [MOD q j]) → a' = a

/-- A restricted prime-tuples conjecture. Each exponent choice determines all
offsets, all sieving primes and a unique residue class. Ask for one simultaneous
prime value in that class when it passes the local divisibility test. -/
def H2 : Prop :=
  ∀ (n : ℕ) (e : Fin n → ℕ),
    (∀ i, 2 * i.val + 1 ≤ e i ∧ e i ≤ 2 * i.val + 2) →
    let g := 4 * n + 3
    let B := g ^ (2 * n)
    let T := range (B + 1) \ univ.image (fun i => g ^ e i)
    let q (j : ℕ) := Nat.nth Nat.Prime (B + j + 3)
    let M := 4 * ∏ j ∈ T, q j
    ∀ a < M, 4 ∣ a → (∀ j ∈ T, a ≡ q j - j [MOD q j]) →
    (∀ p : ℕ, p.Prime → ∃ y : ℕ, y ≡ a [MOD M] ∧
      ∀ i, ¬ p ∣ y + g ^ e i) →
    ∃ x : ℕ, M < x ∧ x ≡ a [MOD M] ∧ ∀ i, (x + g ^ e i).Prime

/-- The common-positive-slope case of Dickson's prime-tuples conjecture
implies the analytic hypothesis. Parameterize a shift in the normalized
class `a` as `M*t+a`. -/
lemma of_common_slope_prime_tuples (tuples : ∀ (n M : ℕ) (c : Fin n → ℕ), 0 < M →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬ p ∣ M * t + c i) →
    Set.Infinite {t : ℕ | ∀ i, (M * t + c i).Prime}) : H2 := by
  suffices ap : ∀ (n M a : ℕ) (d : Fin n → ℕ), a < M →
      (∀ p : ℕ, p.Prime → ∃ y : ℕ, y ≡ a [MOD M] ∧ ∀ i, ¬ p ∣ y + d i) →
      ∃ x : ℕ, M < x ∧ x ≡ a [MOD M] ∧ ∀ i, (x + d i).Prime by
    intro n e _
    dsimp only
    intro a ha _ _ h
    exact ap n _ a _ ha h
  intro n M a d ha hlocal
  have hM := (Nat.zero_le a).trans_lt ha
  have hinf := tuples n M (fun i => a + d i) hM (by
    intro p hp
    obtain ⟨y, hya, h⟩ := hlocal p hp
    have hy : y % M = a := (show y % M = a % M from hya).trans (Nat.mod_eq_of_lt ha)
    have hdecomp := Nat.mod_add_div y M
    rw [hy] at hdecomp
    refine ⟨y / M, fun i => ?_⟩
    rw [show M * (y / M) + (a + d i) = y + d i by omega]
    exact h i)
  obtain ⟨t, ht, hgt⟩ := hinf.exists_gt 1
  refine ⟨M * t + a, ?_, Nat.modulus_mul_add_modEq_iff.mpr Nat.ModEq.rfl, fun i => ?_⟩
  · have hmt := Nat.mul_lt_mul_of_pos_left hgt hM
    rw [Nat.mul_one] at hmt
    omega
  · simpa only [Nat.add_assoc] using ht i

/-- Outside the modulus, shift by one at prime divisors of the base and by
zero at other primes. The CRT retains the specified progression modulo `M`. -/
lemma powers_locally_admissible {n M a g : ℕ} {e : Fin n → ℕ}
    (he : ∀ i, 0 < e i) (hc : ∀ i, (a + g ^ e i).Coprime M)
    (p : ℕ) (hp : p.Prime) :
    ∃ y : ℕ, y ≡ a [MOD M] ∧ ∀ i, ¬ p ∣ y + g ^ e i := by
  by_cases hM : p ∣ M
  · refine ⟨a, Nat.ModEq.rfl, fun i => ?_⟩
    exact hp.coprime_iff_not_dvd.mp ((hc i).of_dvd_right hM).symm
  have hcop := (hp.coprime_iff_not_dvd.mpr hM).symm
  by_cases hg : p ∣ g
  · obtain ⟨y, hya, hy1⟩ := Nat.chineseRemainder hcop a 1
    refine ⟨y, hya, fun i => ?_⟩
    have hz : g ^ e i ≡ 0 [MOD p] :=
      (hg.trans (dvd_pow_self g (ne_of_gt (he i)))).modEq_zero_nat
    have h := hy1.add hz
    exact (h.dvd_iff (dvd_refl p)).not.mpr hp.not_dvd_one
  · obtain ⟨y, hya, hy0⟩ := Nat.chineseRemainder hcop a 0
    refine ⟨y, hya, fun i hd => hg ?_⟩
    apply hp.dvd_of_dvd_pow
    simpa using ((hy0.add_right (g ^ e i)).dvd_iff (dvd_refl p)).mp hd

/-- An increasing list that exhausts a predicate in a finite interval
gives consecutive indices in its natural enumeration. -/
lemma nth_of_window {n x B : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (d : Fin n → ℕ) (hd : StrictMono d) (hB : ∀ i, d i ≤ B)
    (hwin : ∀ j ≤ B, P (x + j) ↔ j ∈ univ.image d) (i : Fin n) :
    Nat.nth P (Nat.count P x + i.val) = x + d i := by
  have hfilter : (range (d i)).filter (fun j => P (x + j)) = (Iio i).image d := by
    ext j
    simp only [mem_filter, mem_range, mem_image, mem_Iio]
    constructor
    · rintro ⟨hj, hP⟩
      obtain ⟨l, _, rfl⟩ := mem_image.mp ((hwin j (hj.le.trans (hB i))).mp hP)
      exact ⟨l, hd.lt_iff_lt.mp hj, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨hd hl, (hwin _ (hB l)).mpr (mem_image_of_mem d (mem_univ l))⟩
  have hcount : Nat.count (fun j => P (x + j)) (d i) = i.val := by
    rw [Nat.count_eq_card_filter_range, hfilter, card_image_of_injective _ hd.injective,
      Fin.card_Iio]
  rw [← hcount, ← Nat.count_add]
  exact Nat.nth_count ((hwin _ (hB i)).mpr (mem_image_of_mem d (mem_univ i)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_195995.main := by
  intro sieve tuples n b
  let e (i : Fin n) := 2 * i.val + (if b i then 1 else 2)
  let g := 4 * n + 3
  let d (i : Fin n) := g ^ e i
  let B := g ^ (2 * n)
  let q (j : ℕ) := Nat.nth Nat.Prime (B + j + 3)
  let T := range (B + 1) \ univ.image d
  let M := 4 * ∏ j ∈ T, q j
  have hg : 1 < g := by dsimp [g]; omega
  have hg3 : g ≡ 3 [MOD 4] := by dsimp [g, Nat.ModEq]; omega
  have he (i : Fin n) : 2 * i.val + 1 ≤ e i ∧ e i ≤ 2 * i.val + 2 := by
    cases hb : b i <;> simp [e, hb]
  have hd : StrictMono d := by
    intro i j hij
    apply Nat.pow_lt_pow_right hg
    have hij' : i.val < j.val := hij
    have hi := he i
    have hj := he j
    omega
  have hB (i : Fin n) : d i ≤ B := by
    apply Nat.pow_le_pow_right (by omega : 0 < g)
    have hi := he i
    have := i.isLt
    omega
  have hq (j : ℕ) : (q j).Prime ∧ 4 < q j ∧ B < q j := by
    have h := Nat.add_two_le_nth_prime (B + j + 3)
    exact ⟨Nat.prime_nth_prime _, by dsimp [q]; omega, by dsimp [q]; omega⟩
  have hqi : Function.Injective q := by
    intro j k h
    have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
    omega
  have hgc : g.Coprime 4 := hg3.gcd_eq.trans (by decide)
  obtain ⟨a, ha, h4a, hres, hs, _⟩ := sieve (univ.image d) B q (by
    intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact ⟨hB i, hgc.pow_left _⟩) (fun j _ => hq j) hqi
  have hM : 0 < M := (Nat.zero_le a).trans_lt ha
  have h4M : 4 ∣ M := dvd_mul_right _ _
  have hc (i : Fin n) : (a + g ^ e i).Coprime M :=
    (hs _ (hB i)).mpr (mem_image_of_mem d (mem_univ i))
  obtain ⟨x, hx, hxa, hprime⟩ := tuples n e he a ha h4a hres
    (powers_locally_admissible (fun i => by have := he i; omega) hc)
  change M < x at hx
  have h4x : 4 ∣ x := (hxa.dvd_iff h4M).mpr h4a
  have hx2 : 2 < x := by have := Nat.le_of_dvd hM h4M; omega
  have hwin (j : ℕ) (hj : j ≤ B) :
      ((x + j).Prime ∧ x + j ≠ 2) ↔ j ∈ univ.image d := by
    constructor
    · rintro ⟨hp, _⟩
      have hcop := (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hM (by omega : M < x + j)))
      apply (hs j hj).mp
      change (a + j).gcd M = 1
      rw [← (hxa.add_right j).gcd_eq]
      exact hcop
    · intro hj'
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj'
      exact ⟨hprime i, by omega⟩
  refine ⟨Nat.count (fun p => p.Prime ∧ p ≠ 2) x, fun i => ?_⟩
  change Nat.nth (fun p => p.Prime ∧ p ≠ 2) _ % 4 = 3 ↔ b i = true
  rw [nth_of_window _ d hd hB hwin i]
  have hr : x + d i ≡ 3 ^ e i [MOD 4] := by
    simpa [d] using h4x.modEq_zero_nat.add (hg3.pow (e i))
  rw [show (x + d i) % 4 = 3 ^ e i % 4 from hr]
  have h9 : (3 : ℕ) ^ (2 * i.val) ≡ 1 [MOD 4] := by
    rw [pow_mul]
    simpa using (show (3 : ℕ) ^ 2 ≡ 1 [MOD 4] by decide).pow i.val
  cases hb : b i <;>
    simp [e, hb, pow_add, Nat.mul_mod, show (3 : ℕ) ^ (2 * i.val) % 4 = 1 from h9]

end OMA.R_mo_195995_R1
