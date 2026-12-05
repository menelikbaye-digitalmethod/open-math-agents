import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R2

/-!
# Unary successors in the exponent-five branch

An odd prime dividing a simple-prime successor has a unique supplier outside the
repeated prime 3. There are at most five simple primes congruent to 2 modulo 3.
Discarding them and their immediate suppliers therefore costs at most ten vertices.
For every remaining child r of a counted p, the successor equation is
p + 1 = 2^(2*j+3) * r. The odd prime factors of r + 1 are all 1 modulo 3,
which also rules out r congruent to 19 modulo 24.

Credit: @UlteriorAI. The balance, uniqueness and 3-adic budget are from
@adammcarter's upstream reductions. The residue and divisor arguments build on
@loud-whisper's parent reduction, with its credits to @Pixelstorm44 and @physbuzz.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R2_H2_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_prime_pow exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

/-- Count the clean prime partners congruent to 1 modulo 12. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
    (P.filter (fun r => r % 12 = 1 ∧
      (∀ s ∈ (r + 1).primeFactors, s ≠ 2 → s % 3 = 1) ∧
      ∃ j : ℕ, 2 ^ (2 * j + 3) * r - 1 ∈ P)).card ≤ A

/-- Count the clean prime partners congruent to 7 modulo 24. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
    (P.filter (fun r => r % 24 = 7 ∧
      (∀ s ∈ (r + 1).primeFactors, s ≠ 2 → s % 3 = 1) ∧
      ∃ j : ℕ, 2 ^ (2 * j + 3) * r - 1 ∈ P)).card ≤ A

theorem unary_shape {P : Finset ℕ} {p r : ℕ}
    (pr : ∀ s ∈ P, s.Prime ∧ s ≠ 2)
    (closed : ∀ s, s.Prime → s ≠ 2 → s ≠ 3 → ∀ q ∈ P, s ∣ q + 1 → s ∈ P)
    (square : ∀ s ∈ P, ∀ q ∈ P, ¬ s * s ∣ q + 1)
    (hp : p ∈ P) (h7 : p % 24 = 7) (hr : r ∈ P) (hd : r ∣ p + 1)
    (only : ∀ s ∈ P, s ∣ p + 1 → s = r) (hr3 : r % 3 = 1) :
    ∃ j : ℕ, p + 1 = 2 ^ (2 * j + 3) * r := by
  obtain ⟨x, hx⟩ := hd
  have hx0 : x ≠ 0 := by
    intro h
    simp [h] at hx
  have pure : ∀ {s : ℕ}, s.Prime → s ∣ x → s = 2 := by
    intro s hs hsx
    by_contra hs2
    have hsp : s ∣ p + 1 := hx ▸ dvd_mul_of_dvd_right hsx _
    have hs3 : s ≠ 3 := by rintro rfl; omega
    have hsP := closed s hs hs2 hs3 p hp hsp
    have he := only s hsP hsp
    subst s
    exact square r hr p hp (hx ▸ Nat.mul_dvd_mul_left r hsx)
  let k := x.primeFactorsList.length
  have eqn : p + 1 = 2 ^ k * r := by
    calc
      p + 1 = r * x := hx
      _ = r * 2 ^ k := congrArg (r * ·) (Nat.eq_prime_pow_of_unique_prime_dvd hx0 pure)
      _ = _ := Nat.mul_comm _ _
  have rodd := Nat.odd_iff.mp ((pr r hr).1.odd_of_ne_two (pr r hr).2)
  have hk : 3 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at eqn <;> omega
  have oddK : k % 2 = 1 := by
    by_contra h
    have heven : k = 2 * (k / 2) := by omega
    have hpmod : 2 ^ k % 3 = 1 := by
      calc
        2 ^ k % 3 = (2 ^ 2) ^ (k / 2) % 3 := by conv_lhs => rw [heven, pow_mul]
        _ = 1 := by simpa [Nat.ModEq] using
          (show (2 : ℕ)^2 ≡ 1 [MOD 3] by decide).pow (k / 2)
    have hmod := congrArg (fun v : ℕ => v % 3) eqn
    change (p + 1) % 3 = (2^k * r) % 3 at hmod
    rw [Nat.mul_mod, hpmod, hr3] at hmod
    omega
  refine ⟨k / 2 - 1, ?_⟩
  have exp : 2 * (k / 2 - 1) + 3 = k := by omega
  simpa only [exp] using eqn

/-- Each exceptional prime is either a 2 mod 3 prime or supplies one. -/
theorem unary_count {m : ℕ} {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no3 : 3 ∉ P)
    (balance : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p) :
    let active := fun r : ℕ =>
      (∀ s ∈ (r + 1).primeFactors, s ≠ 2 → s % 3 = 1) ∧
      ∃ j : ℕ, 2 ^ (2 * j + 3) * r - 1 ∈ P
    (P.filter (fun p => p % 24 = 7 ∧ (P.filter (fun r => r ∣ p + 1)).card = 1)).card ≤
      (P.filter (fun r => r % 12 = 1 ∧ active r)).card +
      (P.filter (fun r => r % 24 = 7 ∧ active r)).card + 10 := by
  classical
  let S := P.filter (fun s => s % 3 = 2)
  let D := P.filter (fun r => ∃ s ∈ S, s ∣ r + 1)
  let U := P.filter (fun p => p % 24 = 7 ∧ (P.filter (fun r => r ∣ p + 1)).card = 1)
  let active := fun r : ℕ =>
    (∀ s ∈ (r + 1).primeFactors, s ≠ 2 → s % 3 = 1) ∧
    ∃ j : ℕ, 2 ^ (2 * j + 3) * r - 1 ∈ P
  let A := P.filter (fun r => r % 12 = 1 ∧ active r)
  let B := P.filter (fun r => r % 24 = 7 ∧ active r)
  change U.card ≤ A.card + B.card + 10
  obtain ⟨cl, _, own, _, _, sq, _, _⟩ :=
    facts pr (prime_dvd_prime_pow (z := 3) (by norm_num)) balance
  have clean3 (r : ℕ) (hr : r ∈ P) : r ∉ ({3} : Finset ℕ) := by
    simpa using (show r ≠ 3 by rintro rfl; exact no3 hr)
  have closed (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3) :=
    cl r hr h2 (by simpa using h3)
  have unique (r : ℕ) (hr : r ∈ P) :=
    own r (pr r hr).1 (pr r hr).2 (clean3 r hr)
  have square (r : ℕ) (hr : r ∈ P) :=
    sq r (pr r hr).1 (pr r hr).2 (clean3 r hr)
  have budget : S.card ≤ 5 := by
    by_contra! h
    apply budget_kernel3 pr no3 balance (filter_subset _ _ : S ⊆ P)
    have hdiv : 3 ^ S.card ∣ ∏ s ∈ S, (s + 1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun s hs => by
        have := (mem_filter.mp hs).2
        omega)
    exact ((pow_dvd_pow 3 (show 5 + 1 ≤ S.card by omega)).trans hdiv).trans (dvd_mul_left _ _)
  have sources : D.card ≤ S.card := by
    have witness (r : ℕ) (hr : r ∈ D) : ∃ s ∈ S, s ∣ r + 1 := (mem_filter.mp hr).2
    choose! g hg using witness
    apply card_le_card_of_injOn g (fun r hr => (hg r hr).1)
    intro r hr q hq he
    apply unique (g r) (mem_filter.mp (hg r hr).1).1 r (mem_filter.mp hr).1 q
      (mem_filter.mp hq).1 (hg r hr).2
    rw [he]
    exact (hg q hq).2
  have child (p : ℕ) (hp : p ∈ U) :
      ∃ r, r ∈ P ∧ r ∣ p + 1 ∧ ∀ s ∈ P, s ∣ p + 1 → s = r := by
    obtain ⟨r, hr, only⟩ := card_eq_one_iff_existsUnique.mp (mem_filter.mp hp).2.2
    exact ⟨r, (mem_filter.mp hr).1, (mem_filter.mp hr).2,
      fun s hs hd => only s (mem_filter.mpr ⟨hs,hd⟩)⟩
  choose! f hf using child
  have cover : U.card ≤ ((A ∪ B) ∪ (S ∪ D)).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hpP, h7, _⟩ := mem_filter.mp hp
      obtain ⟨hr, hd, only⟩ := hf p hp
      let r := f p
      change r ∈ (A ∪ B) ∪ (S ∪ D)
      by_cases hs : r ∈ S
      · exact mem_union_right _ (mem_union_left _ hs)
      by_cases hD : r ∈ D
      · exact mem_union_right _ (mem_union_right _ hD)
      have rprime := (pr r hr).1
      have r3 : r % 3 = 1 := by
        have hnd : ¬ 3 ∣ r := fun h =>
          no3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three rprime).mp h) ▸ hr)
        have hne : r % 3 ≠ 2 := fun h => hs (mem_filter.mpr ⟨hr,h⟩)
        omega
      have clean (s : ℕ) (hpf : s ∈ (r + 1).primeFactors) (h2 : s ≠ 2) : s % 3 = 1 := by
        have sp := Nat.prime_of_mem_primeFactors hpf
        have sd := Nat.dvd_of_mem_primeFactors hpf
        have s3 : s ≠ 3 := by rintro rfl; omega
        have sm := closed s sp h2 s3 r hr sd
        have hn : s % 3 ≠ 2 := fun he =>
          hD (mem_filter.mpr ⟨hr,s,mem_filter.mpr ⟨sm,he⟩,sd⟩)
        have hnd : ¬ 3 ∣ s := fun h => s3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three sp).mp h).symm
        omega
      obtain ⟨j, hj⟩ := unary_shape pr closed square hpP h7 hr hd only r3
      have act : active r := by
        refine ⟨clean, j, ?_⟩
        change 2 ^ (2 * j + 3) * f p - 1 ∈ P
        rw [← hj]
        simpa using hpP
      have h19 : r % 24 ≠ 19 := by
        intro he
        obtain ⟨s,sp,sd,smod⟩ := exists_prime_mod3 ((r + 1) / 4) (by omega)
        have h2 : s ≠ 2 := by rintro rfl; omega
        have sd' : s ∣ r + 1 := sd.trans ⟨4, by omega⟩
        have := clean s (Nat.mem_primeFactors.mpr ⟨sp,sd',by omega⟩) h2
        omega
      have rodd := Nat.odd_iff.mp (rprime.odd_of_ne_two (pr r hr).2)
      apply mem_union_left
      by_cases h1 : r % 12 = 1
      · exact mem_union_left _ (mem_filter.mpr ⟨hr,h1,act⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hr,by omega,act⟩)
    · intro p hp q hq he
      apply unique (f p) (hf p hp).1 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 (hf p hp).2.1
      rw [he]
      exact (hf q hq).2.1
  have hsum := card_union_le (A ∪ B) (S ∪ D)
  have hab := card_union_le A B
  have hsd := card_union_le S D
  omega

/-- Every occupied child of this arithmetic form gives a distinct counted prime. -/
theorem partners_le_unary {P T : Finset ℕ} (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (sub : T ⊆ P) (residue : ∀ r ∈ T, r % 3 = 1)
    (lifted : ∀ r ∈ T, ∃ j : ℕ, 2 ^ (2 * j + 3) * r - 1 ∈ P) :
    T.card ≤ (P.filter (fun p => p % 24 = 7 ∧
      (P.filter (fun s => s ∣ p + 1)).card = 1)).card := by
  classical
  choose! j hj using lifted
  let partner := fun r => 2 ^ (2 * j r + 3) * r - 1
  have shifted (r : ℕ) (hr : r ∈ T) : partner r + 1 = 2 ^ (2 * j r + 3) * r := by
    have rp := (pr r (sub hr)).1.pos
    have pos : 0 < 2 ^ (2 * j r + 3) * r := by positivity
    dsimp only [partner]
    omega
  have only (r : ℕ) (hr : r ∈ T) (s : ℕ) (hs : s ∈ P) (hd : s ∣ partner r + 1) : s = r := by
    have sp := (pr s hs).1
    rw [shifted r hr] at hd
    rcases sp.dvd_mul.mp hd with h2 | h
    · exact ((pr s hs).2 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp
        (sp.dvd_of_dvd_pow h2))).elim
    · exact (Nat.prime_dvd_prime_iff_eq sp (pr r (sub hr)).1).mp h
  have divides (r : ℕ) (hr : r ∈ T) : r ∣ partner r + 1 := by
    rw [shifted r hr]
    exact dvd_mul_left _ _
  apply card_le_card_of_injOn partner
  · intro r hr
    have mod4 : 4 ^ j r % 3 = 1 := by
      simpa [Nat.ModEq] using (show (4 : ℕ) ≡ 1 [MOD 3] by decide).pow (j r)
    have modProd : (4 ^ j r * r) % 3 = 1 := by
      rw [Nat.mul_mod, mod4, residue r hr]
    have hshift : partner r + 1 = 8 * (4 ^ j r * r) := by
      rw [shifted r hr, pow_add, pow_mul]
      ring
    refine mem_filter.mpr ⟨hj r hr, by omega, card_eq_one.mpr ⟨r, ?_⟩⟩
    ext s
    simp only [mem_filter, mem_singleton]
    constructor
    · exact fun h => only r hr s h.1 h.2
    · intro he
      subst s
      exact ⟨sub hr, divides r hr⟩
  · intro r hr s hs he
    apply only s hs r (sub hr)
    rw [← he]
    exact divides r hr

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R2.H2 := by
  rintro ⟨X, hX⟩ ⟨Y, hY⟩
  refine ⟨X + Y + 10, fun n h hi he hlo hs hf ho => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr h2 h3
    have rp := Nat.prime_of_mem_primeFactors hr
    have pos := rp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun e =>
      h3 ((hi r).mp ⟨rp, h2, (rp.pow_dvd_iff_le_factorization hn0).mpr e⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨pr, balance⟩ := kernel_balance_one h h3pf (by norm_num) simple
  rw [he] at balance
  have count := unary_count pr (by simp) balance
  exact count.trans (Nat.add_le_add_right (Nat.add_le_add (hX n h hi he hlo hs hf ho)
    (hY n h hi he hlo hs hf ho)) 10)

/-- Both remaining counts are bounded by any bound for the assigned hypothesis. -/
theorem necessary : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R2.H2 → H1 ∧ H2 := by
  rintro ⟨K, hK⟩
  constructor <;> refine ⟨K, fun n h hi he hlo hs hf ho => ?_⟩
  all_goals
    apply le_trans _ (hK n h hi he hlo hs hf ho)
    apply partners_le_unary
    · intro p hp
      have hm := (mem_filter.mp hp).1
      exact ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase hm), ne_of_mem_erase hm⟩
    · exact filter_subset _ _
    · intro r hr
      have := (mem_filter.mp hr).2.1
      omega
    · exact fun r hr => (mem_filter.mp hr).2.2.2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R2_H2_R1

