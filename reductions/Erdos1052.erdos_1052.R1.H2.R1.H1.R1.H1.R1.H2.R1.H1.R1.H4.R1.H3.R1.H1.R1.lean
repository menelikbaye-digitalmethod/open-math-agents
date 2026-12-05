import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1
-- Credit: @ALavault
-- Context: builds on parent reduction R3.R1 by @VestigeClub (and ancestors @adammcarter, @Rexarrior, @kofls).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1

open scoped BigOperators
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_prime_pow exists_prime_mod3)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n s : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → 33 ≤ s → padicValNat 2 n = 2 ^ s →
    (∀ p ∈ ({5, 7, 11, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n ∧ n.factorization p = 1) →
    (2 ^ (2 ^ s) + 1).Prime → (2 ^ (2 ^ s) + 1) ∣ n →
    (∃ Q1 : Finset ℕ,
      Disjoint Q1 {2, 3, 5, 7, 11, 17, 67, 83, 331, 661, 2 ^ (2 ^ s) + 1} ∧
      (∀ p ∈ Q1, p.Prime ∧ p ∣ n ∧ n.factorization p = 1) ∧
      (2 ^ (2 ^ s - 1) + 1) * (∏ p ∈ Q1, (p + 1)) = 2 ^ (2 ^ s - 16) * 40095 * ∏ p ∈ Q1, p ∧
      ∑ p ∈ Q1, (p + 1).factorization 2 = 2 ^ s - 16 ∧
      ∑ p ∈ Q1, (p + 1).factorization 3 ≤ 5 ∧
      (∀ q : ℕ, q.Prime → q ∉ ({2, 3, 5, 11} : Finset ℕ) →
        (q ∣ 2 ^ (2 ^ s - 1) + 1 → q ∈ Q1) ∧
        (∀ p ∈ Q1, q ∣ p + 1 → q ∈ Q1 ∧ ¬ q ^ 2 ∣ p + 1) ∧
        (∀ p1 ∈ Q1, ∀ p2 ∈ Q1, q ∣ p1 + 1 → q ∣ p2 + 1 → p1 = p2))) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n s : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → 33 ≤ s →
    s ∉ ({36, 38, 39, 55, 58, 62, 73, 77, 81} : Finset ℕ) →
    padicValNat 2 n = 2 ^ s → ¬ (2 ^ (2 ^ s) + 1).Prime →
    (∀ p ∈ ({5, 7, 11, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n ∧ n.factorization p = 1) →
    (∃ Q0 : Finset ℕ,
      Disjoint Q0 {2, 3, 5, 7, 11, 17, 67, 83, 331, 661} ∧
      (∀ p ∈ Q0, p.Prime ∧ p ∣ n ∧ n.factorization p = 1) ∧
      (2 ^ (2 ^ s) + 1) * 65536 * (∏ p ∈ Q0, (p + 1)) = 2 ^ (2 ^ s + 1) * 40095 * ∏ p ∈ Q0, p ∧
      ∑ p ∈ Q0, (p + 1).factorization 2 = 2 ^ s - 15 ∧
      ∑ p ∈ Q0, (p + 1).factorization 3 = 6 ∧
      ∑ p ∈ Q0, (p + 1).factorization 5 = 1 ∧
      ∑ p ∈ Q0, (p + 1).factorization 11 = 1 ∧
      (∀ r : ℕ, r.Prime → r ∣ 2 ^ (2 ^ s) + 1 →
        r ∈ Q0 ∧ 2 ^ (s + 2) ∣ r - 1 ∧ ¬ r ^ 2 ∣ 2 ^ (2 ^ s) + 1) ∧
      (∃ r1 ∈ Q0, ∃ r2 ∈ Q0, r1 < r2 ∧ r1 ^ 2 ≤ 2 ^ (2 ^ s) + 1 ∧ r1 * r2 ∣ 2 ^ (2 ^ s) + 1) ∧
      (∀ q : ℕ, q.Prime → q ∉ ({2, 3, 5, 11} : Finset ℕ) →
        (∀ p ∈ Q0, q ∣ p + 1 → q ∈ Q0 ∧ ¬ q ^ 2 ∣ p + 1) ∧
        (∀ p1 ∈ Q0, ∀ p2 ∈ Q0, q ∣ p1 + 1 → q ∣ p2 + 1 → p1 = p2))) →
    padicValNat 2 n ≤ A

lemma zmod_nat_ne_one {p a : ℕ} (hp : 1 < p) (ha : a < p) (hne : a ≠ 1) :
    ((a : ℕ) : ZMod p) ≠ 1 := by
  intro h
  have h' := (ZMod.natCast_eq_natCast_iff a 1 p).mp (by simpa using h)
  rw [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hp] at h'
  exact hne h'

private lemma pow2_two_pow_mod (m k : ℕ) :
    2 ^ (2 ^ k) % m = Nat.iterate (fun x => x * x % m) k (2 % m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul, Nat.pow_mod, ih]
    simp [sq]

private lemma dvd_fermat_of_iterate {m k : ℕ}
    (h : (Nat.iterate (fun x => x * x % m) k (2 % m) + 1 % m) % m = 0) :
    m ∣ 2 ^ (2 ^ k) + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, pow2_two_pow_mod]
  exact h

private theorem cert_s36 : Nat.Prime 2748779069441 := by
  refine lucas_primality 2748779069441 (3 : ZMod 2748779069441) ?_ (fun q hq hd => ?_)
  · rw [show 2748779069441 - 1 = 2748779069440 from by norm_num]
    reduce_mod_char
  · have e : 2748779069441 - 1 = [2 ^ 39, 5 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2748779069441 - 1) / 2 = 1374389534720 from by norm_num]
      have h2 : (3 : ZMod 2748779069441) ^ 1374389534720 =
          ((2748779069440 : ℕ) : ZMod 2748779069441) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2748779069441 - 1) / 5 = 549755813888 from by norm_num]
      have h2 : (3 : ZMod 2748779069441) ^ 549755813888 =
          ((319891390327 : ℕ) : ZMod 2748779069441) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)

private theorem cert_s38 : Nat.Prime 6597069766657 := by
  refine lucas_primality 6597069766657 (5 : ZMod 6597069766657) ?_ (fun q hq hd => ?_)
  · rw [show 6597069766657 - 1 = 6597069766656 from by norm_num]
    reduce_mod_char
  · have e : 6597069766657 - 1 = [2 ^ 41, 3 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6597069766657 - 1) / 2 = 3298534883328 from by norm_num]
      have h2 : (5 : ZMod 6597069766657) ^ 3298534883328 =
          ((6597069766656 : ℕ) : ZMod 6597069766657) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6597069766657 - 1) / 3 = 2199023255552 from by norm_num]
      have h2 : (5 : ZMod 6597069766657) ^ 2199023255552 =
          ((2000779854491 : ℕ) : ZMod 6597069766657) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)

private theorem cert_s39 : Nat.Prime 46179488366593 := by
  refine lucas_primality 46179488366593 (11 : ZMod 46179488366593) ?_ (fun q hq hd => ?_)
  · rw [show 46179488366593 - 1 = 46179488366592 from by norm_num]
    reduce_mod_char
  · have e : 46179488366593 - 1 = [2 ^ 41, 3 ^ 1, 7 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46179488366593 - 1) / 2 = 23089744183296 from by norm_num]
      have h2 : (11 : ZMod 46179488366593) ^ 23089744183296 =
          ((46179488366592 : ℕ) : ZMod 46179488366593) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46179488366593 - 1) / 3 = 15393162788864 from by norm_num]
      have h2 : (11 : ZMod 46179488366593) ^ 15393162788864 =
          ((14020222384135 : ℕ) : ZMod 46179488366593) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46179488366593 - 1) / 7 = 6597069766656 from by norm_num]
      have h2 : (11 : ZMod 46179488366593) ^ 6597069766656 =
          ((31432408609832 : ℕ) : ZMod 46179488366593) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)

private theorem cert_s55 : Nat.Prime 4179340454199820289 := by
  refine lucas_primality 4179340454199820289 (3 : ZMod 4179340454199820289) ?_ (fun q hq hd => ?_)
  · rw [show 4179340454199820289 - 1 = 4179340454199820288 from by norm_num]
    reduce_mod_char
  · have e : 4179340454199820289 - 1 = [2 ^ 57, 29 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4179340454199820289 - 1) / 2 = 2089670227099910144 from by norm_num]
      have h2 : (3 : ZMod 4179340454199820289) ^ 2089670227099910144 =
          ((4179340454199820288 : ℕ) : ZMod 4179340454199820289) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4179340454199820289 - 1) / 29 = 144115188075855872 from by norm_num]
      have h2 : (3 : ZMod 4179340454199820289) ^ 144115188075855872 =
          ((4085804930199681271 : ℕ) : ZMod 4179340454199820289) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)

private theorem cert_s58 : Nat.Prime 219055085875300925441 := by
  refine lucas_primality 219055085875300925441 (3 : ZMod 219055085875300925441) ?_ (fun q hq hd => ?_)
  · rw [show 219055085875300925441 - 1 = 219055085875300925440 from by norm_num]
    reduce_mod_char
  · have e : 219055085875300925441 - 1 = [2 ^ 61, 5 ^ 1, 19 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (219055085875300925441 - 1) / 2 = 109527542937650462720 from by norm_num]
      have h2 : (3 : ZMod 219055085875300925441) ^ 109527542937650462720 =
          ((219055085875300925440 : ℕ) : ZMod 219055085875300925441) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (219055085875300925441 - 1) / 5 = 43811017175060185088 from by norm_num]
      have h2 : (3 : ZMod 219055085875300925441) ^ 43811017175060185088 =
          ((104964652743922218297 : ℕ) : ZMod 219055085875300925441) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (219055085875300925441 - 1) / 19 = 11529215046068469760 from by norm_num]
      have h2 : (3 : ZMod 219055085875300925441) ^ 11529215046068469760 =
          ((30187677327898474062 : ℕ) : ZMod 219055085875300925441) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)

private theorem cert_s62 : Nat.Prime 12857380619375557476353 := by
  refine lucas_primality 12857380619375557476353 (3 : ZMod 12857380619375557476353) ?_ (fun q hq hd => ?_)
  · rw [show 12857380619375557476353 - 1 = 12857380619375557476352 from by norm_num]
    reduce_mod_char
  · have e : 12857380619375557476353 - 1 = [2 ^ 64, 17 ^ 1, 41 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12857380619375557476353 - 1) / 2 = 6428690309687778738176 from by norm_num]
      have h2 : (3 : ZMod 12857380619375557476353) ^ 6428690309687778738176 =
          ((12857380619375557476352 : ℕ) : ZMod 12857380619375557476353) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12857380619375557476353 - 1) / 17 = 756316507022091616256 from by norm_num]
      have h2 : (3 : ZMod 12857380619375557476353) ^ 756316507022091616256 =
          ((7964769278408344761620 : ℕ) : ZMod 12857380619375557476353) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12857380619375557476353 - 1) / 41 = 313594649253062377472 from by norm_num]
      have h2 : (3 : ZMod 12857380619375557476353) ^ 313594649253062377472 =
          ((2293461823843522808472 : ℕ) : ZMod 12857380619375557476353) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)

private theorem cert_s73 : Nat.Prime 188894659314785808547841 := by
  refine lucas_primality 188894659314785808547841 (3 : ZMod 188894659314785808547841) ?_
    (fun q hq hd => ?_)
  · rw [show 188894659314785808547841 - 1 = 188894659314785808547840 from by norm_num]
    reduce_mod_char
  · have e : 188894659314785808547841 - 1 = [2 ^ 75, 5 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (188894659314785808547841 - 1) / 2 = 94447329657392904273920 from by norm_num]
      have h2 : (3 : ZMod 188894659314785808547841) ^ 94447329657392904273920 =
          ((188894659314785808547840 : ℕ) : ZMod 188894659314785808547841) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (188894659314785808547841 - 1) / 5 = 37778931862957161709568 from by norm_num]
      have h2 : (3 : ZMod 188894659314785808547841) ^ 37778931862957161709568 =
          ((100558814481685958492679 : ℕ) : ZMod 188894659314785808547841) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)

private theorem cert_s77 : Nat.Prime 256896736668108699625062401 := by
  refine lucas_primality 256896736668108699625062401 (3 : ZMod 256896736668108699625062401) ?_
    (fun q hq hd => ?_)
  · rw [show 256896736668108699625062401 - 1 = 256896736668108699625062400 from by norm_num]
    reduce_mod_char
  · have e : 256896736668108699625062401 - 1 = [2 ^ 79, 5 ^ 2, 17 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (256896736668108699625062401 - 1) / 2 = 128448368334054349812531200 from by norm_num]
      have h2 : (3 : ZMod 256896736668108699625062401) ^ 128448368334054349812531200 =
          ((256896736668108699625062400 : ℕ) : ZMod 256896736668108699625062401) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (256896736668108699625062401 - 1) / 5 = 51379347333621739925012480 from by norm_num]
      have h2 : (3 : ZMod 256896736668108699625062401) ^ 51379347333621739925012480 =
          ((85257439451120493045172198 : ℕ) : ZMod 256896736668108699625062401) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (256896736668108699625062401 - 1) / 17 = 15111572745182864683827200 from by norm_num]
      have h2 : (3 : ZMod 256896736668108699625062401) ^ 15111572745182864683827200 =
          ((176748558441216427757439226 : ℕ) : ZMod 256896736668108699625062401) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)

private theorem cert_s81 : Nat.Prime 5241902353849032101525979137 := by
  refine lucas_primality 5241902353849032101525979137 (3 : ZMod 5241902353849032101525979137) ?_
    (fun q hq hd => ?_)
  · rw [show 5241902353849032101525979137 - 1 = 5241902353849032101525979136 from by norm_num]
    reduce_mod_char
  · have e : 5241902353849032101525979137 - 1 = [2 ^ 84, 271 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5241902353849032101525979137 - 1) / 2 = 2620951176924516050762989568 from by norm_num]
      have h2 : (3 : ZMod 5241902353849032101525979137) ^ 2620951176924516050762989568 =
          ((5241902353849032101525979136 : ℕ) : ZMod 5241902353849032101525979137) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5241902353849032101525979137 - 1) / 271 = 19342813113834066795298816 from by norm_num]
      have h2 : (3 : ZMod 5241902353849032101525979137) ^ 19342813113834066795298816 =
          ((414783744998774876489209780 : ℕ) : ZMod 5241902353849032101525979137) := by
        push_cast; reduce_mod_char
      rw [h2]
      exact zmod_nat_ne_one (by norm_num) (by norm_num) (by norm_num)

private theorem dvd_F36 : 2748779069441 ∣ 2 ^ (2 ^ 36) + 1 :=
  dvd_fermat_of_iterate (by decide +kernel)

private theorem dvd_F38 : 6597069766657 ∣ 2 ^ (2 ^ 38) + 1 :=
  dvd_fermat_of_iterate (by decide +kernel)

private theorem dvd_F39 : 46179488366593 ∣ 2 ^ (2 ^ 39) + 1 :=
  dvd_fermat_of_iterate (by decide +kernel)

private theorem dvd_F55 : 4179340454199820289 ∣ 2 ^ (2 ^ 55) + 1 :=
  dvd_fermat_of_iterate (by decide +kernel)

private theorem dvd_F58 : 219055085875300925441 ∣ 2 ^ (2 ^ 58) + 1 :=
  dvd_fermat_of_iterate (by decide +kernel)

private theorem dvd_F62 : 12857380619375557476353 ∣ 2 ^ (2 ^ 62) + 1 :=
  dvd_fermat_of_iterate (by decide +kernel)

private theorem dvd_F73 : 188894659314785808547841 ∣ 2 ^ (2 ^ 73) + 1 :=
  dvd_fermat_of_iterate (by decide +kernel)

private theorem dvd_F77 : 256896736668108699625062401 ∣ 2 ^ (2 ^ 77) + 1 :=
  dvd_fermat_of_iterate (by decide +kernel)

private theorem dvd_F81 : 5241902353849032101525979137 ∣ 2 ^ (2 ^ 81) + 1 :=
  dvd_fermat_of_iterate (by decide +kernel)

private theorem exclude_nine_exponents {s : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ (2 ^ s) + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (2 ^ s + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    s ∉ ({36, 38, 39, 55, 58, 62, 73, 77, 81} : Finset ℕ) := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) :=
    fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, _, S7, _⟩ := facts hP hK E
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  intro hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have gp := S2 2748779069441 cert_s36 (by norm_num) (hnz (by norm_num)) dvd_F36
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num))
      2748779069441 gp 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have gp := S2 6597069766657 cert_s38 (by norm_num) (hnz (by norm_num)) dvd_F38
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num))
      6597069766657 gp 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have gp := S2 46179488366593 cert_s39 (by norm_num) (hnz (by norm_num)) dvd_F39
    have g263 := S1 263 (by norm_num) (by norm_num) (hnz (by norm_num))
      46179488366593 gp (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num))
      46179488366593 gp 263 g263 (by norm_num) (by norm_num)) (by norm_num)
  · have gp := S2 4179340454199820289 cert_s55 (by norm_num) (hnz (by norm_num)) dvd_F55
    have gq := S1 11299 (by norm_num) (by norm_num) (hnz (by norm_num))
      4179340454199820289 gp (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num))
      4179340454199820289 gp 11299 gq (by norm_num) (by norm_num)) (by norm_num)
  · have gp := S2 219055085875300925441 cert_s58 (by norm_num) (hnz (by norm_num)) dvd_F58
    have gq := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num))
      219055085875300925441 gp (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num))
      139 gq 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have gp := S2 12857380619375557476353 cert_s62 (by norm_num) (hnz (by norm_num)) dvd_F62
    have gq := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num))
      12857380619375557476353 gp (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num))
      13 gq 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have gp := S2 188894659314785808547841 cert_s73 (by norm_num) (hnz (by norm_num)) dvd_F73
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num))
      188894659314785808547841 gp 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have gp := S2 256896736668108699625062401 cert_s77 (by norm_num) (hnz (by norm_num)) dvd_F77
    have gq := S1 6047 (by norm_num) (by norm_num) (hnz (by norm_num))
      256896736668108699625062401 gp (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num))
      6047 gq 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have gp := S2 5241902353849032101525979137 cert_s81 (by norm_num) (hnz (by norm_num)) dvd_F81
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num))
      5241902353849032101525979137 gp 83 g83 (by norm_num) (by norm_num)) (by norm_num)

private lemma lucas_fermat_order {s r : ℕ} (hs : 2 ≤ s) (hr : r.Prime)
    (hd : r ∣ 2 ^ (2 ^ s) + 1) : 2 ^ (s + 2) ∣ r - 1 := by
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt s r (by omega) hr hd
  exact ⟨k, by rw [mul_comm]; omega⟩

private lemma fermat_not_dvd_small {s r : ℕ} (hs : 3 ≤ s) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrle : r ≤ 13) : ¬ r ∣ 2 ^ (2 ^ s) + 1 := by
  intro hd
  have hord := lucas_fermat_order (by omega) hr hd
  have hle := Nat.le_of_dvd (by have := hr.two_le; omega) hord
  have h32 : 32 ≤ 2 ^ (s + 2) :=
    Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 5 ≤ s + 2)
  omega

private lemma factorization_prod_eq_zero {S : Finset ℕ} {r : ℕ} (hr : r.Prime)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ r) : (∏ p ∈ S, p).factorization r = 0 := by
  have hnz : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).1.ne_zero
  rw [Nat.factorization_prod_apply hnz]
  exact Finset.sum_eq_zero fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      (hS p hp).2 ((Nat.prime_dvd_prime_iff_eq hr (hS p hp).1).mp hd).symm

private lemma kernel_40095_primes {c : ℕ} (hc : c.Prime) (hd : c ∣ 40095) :
    c ∈ ({3, 5, 11} : Finset ℕ) := by
  have heq : (40095 : ℕ) = [3 ^ 6, 5 ^ 1, 11 ^ 1].prod := by norm_num
  rw [heq] at hd
  obtain ⟨x, hx, hcx⟩ := (Prime.dvd_prod_iff hc.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hcx)
    simp [this]
  · have := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hcx)
    simp [this]
  · have := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hcx)
    simp [this]

private lemma strip_five_eleven {s : ℕ} {Q : Finset ℕ}
    (hsub : ({5, 11} : Finset ℕ) ⊆ Q)
    (E : (2 ^ (2 ^ s) + 1) * 8192 * (∏ p ∈ Q, (p + 1)) =
      2 ^ (2 ^ s + 1) * 6561 * ∏ p ∈ Q, p) :
    (2 ^ (2 ^ s) + 1) * 65536 * (∏ p ∈ Q \ {5, 11}, (p + 1)) =
      2 ^ (2 ^ s + 1) * 40095 * ∏ p ∈ Q \ {5, 11}, p := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hsub,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) hsub] at E
  have hnum : (∏ p ∈ ({5, 11} : Finset ℕ), (p + 1)) = 72 := by decide
  have hden : (∏ p ∈ ({5, 11} : Finset ℕ), p) = 55 := by decide
  rw [hnum, hden] at E
  nlinarith only [E]

private lemma q0_valuations {s : ℕ} {Q0 : Finset ℕ} (hs : 33 ≤ s)
    (hQ0 : ∀ p ∈ Q0, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 11)
    (E0 : (2 ^ (2 ^ s) + 1) * 65536 * (∏ p ∈ Q0, (p + 1)) =
      2 ^ (2 ^ s + 1) * 40095 * ∏ p ∈ Q0, p) :
    ∑ p ∈ Q0, (p + 1).factorization 2 = 2 ^ s - 15 ∧
    ∑ p ∈ Q0, (p + 1).factorization 3 = 6 ∧
    ∑ p ∈ Q0, (p + 1).factorization 5 = 1 ∧
    ∑ p ∈ Q0, (p + 1).factorization 11 = 1 := by
  have hF0 : 2 ^ (2 ^ s) + 1 ≠ 0 := by positivity
  have hP1 : (∏ p ∈ Q0, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hP0 : (∏ p ∈ Q0, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hQ0 p hp).1.ne_zero
  have h2s_ge : 16 ≤ 2 ^ s :=
    (by decide : 16 ≤ 2 ^ 33).trans (Nat.pow_le_pow_right (by decide) hs)
  have h2_ndvd_F : ¬ 2 ∣ 2 ^ (2 ^ s) + 1 := by
    have hd : 2 ∣ 2 ^ (2 ^ s) := dvd_pow_self 2 (by positivity)
    omega
  have h3_mod_F : (2 ^ (2 ^ s) + 1) % 3 = 2 :=
    E11HighLevelProof.E11HighOrders.residue_source (dvd_pow_self 2 (by omega))
  have h3_ndvd_F : ¬ 3 ∣ 2 ^ (2 ^ s) + 1 := by omega
  have h5_ndvd_F : ¬ 5 ∣ 2 ^ (2 ^ s) + 1 :=
    fermat_not_dvd_small (by omega) (by decide) (by decide) (by decide)
  have h11_ndvd_F : ¬ 11 ∣ 2 ^ (2 ^ s) + 1 :=
    fermat_not_dvd_small (by omega) (by decide) (by decide) (by decide)
  have step (r : ℕ) :
      (2 ^ (2 ^ s) + 1).factorization r + (65536 : ℕ).factorization r +
        ∑ p ∈ Q0, (p + 1).factorization r =
      (2 ^ (2 ^ s + 1)).factorization r + (40095 : ℕ).factorization r +
        (∏ p ∈ Q0, p).factorization r := by
    have hv := congrArg (fun x : ℕ => x.factorization r) E0
    rwa [Nat.factorization_mul (by positivity) hP1,
        Nat.factorization_mul hF0 (by decide),
        Nat.factorization_mul (by positivity) hP0,
        Nat.factorization_mul (by positivity) (by decide),
        Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_prod_apply (fun p _ => by omega)] at hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hv := step 2
    rw [Nat.factorization_eq_zero_of_not_dvd h2_ndvd_F,
        show (65536 : ℕ).factorization 2 = 16 by decide +kernel,
        Nat.factorization_pow_self Nat.prime_two,
        show (40095 : ℕ).factorization 2 = 0 by decide +kernel,
        factorization_prod_eq_zero Nat.prime_two (fun p hp => ⟨(hQ0 p hp).1, (hQ0 p hp).2.1⟩)] at hv
    omega
  · have hv := step 3
    have ht : (2 ^ (2 ^ s + 1)).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun d =>
        (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow d)
    rw [Nat.factorization_eq_zero_of_not_dvd h3_ndvd_F,
        show (65536 : ℕ).factorization 3 = 0 by decide +kernel, ht,
        show (40095 : ℕ).factorization 3 = 6 by decide +kernel,
        factorization_prod_eq_zero Nat.prime_three
          (fun p hp => ⟨(hQ0 p hp).1, (hQ0 p hp).2.2.1⟩)] at hv
    omega
  · have hv := step 5
    have ht : (2 ^ (2 ^ s + 1)).factorization 5 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun d =>
        (by decide : ¬ 5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow d)
    rw [Nat.factorization_eq_zero_of_not_dvd h5_ndvd_F,
        show (65536 : ℕ).factorization 5 = 0 by decide +kernel, ht,
        show (40095 : ℕ).factorization 5 = 1 by decide +kernel,
        factorization_prod_eq_zero (by decide)
          (fun p hp => ⟨(hQ0 p hp).1, (hQ0 p hp).2.2.2.1⟩)] at hv
    omega
  · have hv := step 11
    have ht : (2 ^ (2 ^ s + 1)).factorization 11 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun d =>
        (by decide : ¬ 11 ∣ 2) ((by decide : Nat.Prime 11).dvd_of_dvd_pow d)
    rw [Nat.factorization_eq_zero_of_not_dvd h11_ndvd_F,
        show (65536 : ℕ).factorization 11 = 0 by decide +kernel, ht,
        show (40095 : ℕ).factorization 11 = 1 by decide +kernel,
        factorization_prod_eq_zero (by decide)
          (fun p hp => ⟨(hQ0 p hp).1, (hQ0 p hp).2.2.2.2⟩)] at hv
    omega

set_option maxHeartbeats 1600000 in
theorem main :
    H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n s hn hiff he hs hp2 => ?_⟩
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs_one : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun hge =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
    omega
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  obtain ⟨hP, E_P⟩ := kernel_balance_one hn h3pf (by decide) hs_one
  rw [he, Nat.factorization_def n Nat.prime_two, hp2] at E_P
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  change (2 ^ (2 ^ s) + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
    2 ^ (2 ^ s + 1) * 3 ^ 11 * ∏ p ∈ P, p at E_P
  have hno9 := exclude_nine_exponents hP E_P
  have hfive : 5 ∣ n := E11HighLevelProof.ElevenLeaves.five_dvd_unitary n hn hiff he
  obtain ⟨Q, hQ, E_Q, h5Q, hbanQ, hdvdQ⟩ :=
    E11HighLevelProof.E11HighOrders.stripped_data hn hiff he hfive
  rw [hp2] at E_Q
  have h2s_ge : 32 ≤ 2 ^ s :=
    (by decide : 32 ≤ 2 ^ 33).trans (Nat.pow_le_pow_right (by decide) hs)
  have h3_mod_F : (2 ^ (2 ^ s) + 1) % 3 = 2 :=
    E11HighLevelProof.E11HighOrders.residue_source (dvd_pow_self 2 (by omega))
  obtain ⟨r0, hr0p, hr0d, hr0m⟩ := exists_prime_mod3 (2 ^ (2 ^ s) + 1) h3_mod_F
  have hr0_ord : 2 ^ (s + 2) ∣ r0 - 1 := lucas_fermat_order (by omega) hr0p hr0d
  have hr0_256 : 256 ∣ r0 - 1 :=
    (pow_dvd_pow 2 (show 8 ≤ s + 2 by omega)).trans hr0_ord
  have hr0_big : 2500 ≤ r0 := by
    have hle := Nat.le_of_dvd (by have := hr0p.two_le; omega) hr0_ord
    have hpow : 2 ^ 35 ≤ 2 ^ (s + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hpow
    omega
  have hQ_p2 : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩
  have hK6561 : ∀ c : ℕ, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (e := 8) Nat.prime_three
  obtain ⟨_, S2_Q, _, _, _, _, _, _⟩ := facts hQ_p2 hK6561 E_Q
  have hr0_ne2 : r0 ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ (2 ^ s) := dvd_pow_self 2 (by positivity)
    omega
  have hr0_ne3 : r0 ∉ ({3} : Finset ℕ) := by simp; omega
  have hr0Q : r0 ∈ Q := S2_Q r0 hr0p hr0_ne2 hr0_ne3 hr0d
  have h11Q : 11 ∈ Q := E11HighLevelProof.E11HighOrders.eleven_from_large_seed
    (by omega : 12 ≤ 2 ^ s) hQ E_Q hbanQ hr0Q hr0_256 hr0_big (by omega : 3 ∣ r0 + 1)
  have h11n : 11 ∣ n := hdvdQ 11 h11Q
  obtain ⟨S1_P, _, _, _, _, _, S7_P, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := 11) Nat.prime_three) E_P
  have hF6 : ({7, 17, 67, 83, 331, 661} : Finset ℕ) ⊆ P :=
    E11HighLevelProof.E1052Strip.forced_fixed S1_P S7_P
  have hcore : ∀ p ∈ ({5, 7, 11, 17, 67, 83, 331, 661} : Finset ℕ),
      p ∣ n ∧ n.factorization p = 1 := by
    intro p hp
    have hpdvd : p ∣ n ∧ p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hfive, by decide, by decide, by decide⟩
      · have hpP := hF6 (by decide : 7 ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
        exact ⟨Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hpP).1),
          by decide, by decide, by decide⟩
      · exact ⟨h11n, by decide, by decide, by decide⟩
      · have hpP := hF6 (by decide : 17 ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
        exact ⟨Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hpP).1),
          by decide, by decide, by decide⟩
      · have hpP := hF6 (by decide : 67 ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
        exact ⟨Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hpP).1),
          by decide, by decide, by decide⟩
      · have hpP := hF6 (by decide : 83 ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
        exact ⟨Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hpP).1),
          by decide, by decide, by decide⟩
      · have hpP := hF6 (by simp : 331 ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
        exact ⟨Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hpP).1),
          by norm_num, by decide, by decide⟩
      · have hpP := hF6 (by simp : 661 ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
        exact ⟨Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hpP).1),
          by norm_num, by decide, by decide⟩
    exact ⟨hpdvd.1, hs_one p (Nat.mem_primeFactors.mpr ⟨hpdvd.2.1, hpdvd.1, hn0⟩)
      hpdvd.2.2.1 hpdvd.2.2.2⟩
  let Q0 := Q \ {5, 11}
  have h5_11_sub : ({5, 11} : Finset ℕ) ⊆ Q := by
    simp [Finset.insert_subset_iff, h5Q, h11Q]
  have E_Q0 : (2 ^ (2 ^ s) + 1) * 65536 * (∏ p ∈ Q0, (p + 1)) =
      2 ^ (2 ^ s + 1) * 40095 * ∏ p ∈ Q0, p :=
    strip_five_eleven h5_11_sub E_Q
  have hQ0_disj : Disjoint Q0 {2, 3, 5, 7, 11, 17, 67, 83, 331, 661} := by
    rw [Finset.disjoint_left]
    intro p hp hbad
    obtain ⟨hpQ, hp511⟩ := Finset.mem_sdiff.mp hp
    have hp_ne2 := (hQ p hpQ).2.1
    have hp_ban := Finset.disjoint_left.mp hbanQ hpQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbad hp511 hp_ban
    tauto
  have hQ0_mem : ∀ p ∈ Q0, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 := by
    intro p hp
    have hpQ := (Finset.mem_sdiff.mp hp).1
    have hpd := hdvdQ p hpQ
    exact ⟨(hQ p hpQ).1, hpd, hs_one p (Nat.mem_primeFactors.mpr ⟨(hQ p hpQ).1, hpd, hn0⟩)
      (hQ p hpQ).2.1 (hQ p hpQ).2.2⟩
  have hQ0_avoid : ∀ p ∈ Q0, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 11 := by
    intro p hp
    have hpQ := (Finset.mem_sdiff.mp hp).1
    have hp511 := (Finset.mem_sdiff.mp hp).2
    refine ⟨(hQ p hpQ).1, (hQ p hpQ).2.1, (hQ p hpQ).2.2, ?_, ?_⟩
    · intro h; exact hp511 (by simp [h])
    · intro h; exact hp511 (by simp [h])
  obtain ⟨hv2, hv3, hv5, hv11⟩ := q0_valuations hs hQ0_avoid E_Q0
  have hQ0_p2 : ∀ p ∈ Q0, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hQ0_avoid p hp).1, (hQ0_avoid p hp).2.1⟩
  obtain ⟨S1_0, S2_0, S3_0, S4_0, S5_0, S6_0, _, _⟩ :=
    facts hQ0_p2 (fun c hc hd => kernel_40095_primes hc hd) E_Q0
  have hF_roots : ∀ r : ℕ, r.Prime → r ∣ 2 ^ (2 ^ s) + 1 →
      r ∈ Q0 ∧ 2 ^ (s + 2) ∣ r - 1 ∧ ¬ r ^ 2 ∣ 2 ^ (2 ^ s) + 1 := by
    intro r hr hrd
    have hr_ord := lucas_fermat_order (by omega) hr hrd
    have hr_big : 33 ≤ r := by
      have hle := Nat.le_of_dvd (by have := hr.two_le; omega) hr_ord
      have hpow : 32 ≤ 2 ^ (s + 2) :=
        Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 5 ≤ s + 2)
      omega
    have hr2 : r ≠ 2 := by omega
    have hrN : r ∉ ({3, 5, 11} : Finset ℕ) := by simp; omega
    have hrQ0 : r ∈ Q0 := S2_0 r hr hr2 hrN hrd
    have hr_sq : ¬ r ^ 2 ∣ 2 ^ (2 ^ s) + 1 := by
      rw [sq]
      exact S5_0 r hr hr2 hrN
    exact ⟨hrQ0, hr_ord, hr_sq⟩
  have hQ0_forest : ∀ q : ℕ, q.Prime → q ∉ ({2, 3, 5, 11} : Finset ℕ) →
      (∀ p ∈ Q0, q ∣ p + 1 → q ∈ Q0 ∧ ¬ q ^ 2 ∣ p + 1) ∧
      (∀ p1 ∈ Q0, ∀ p2 ∈ Q0, q ∣ p1 + 1 → q ∣ p2 + 1 → p1 = p2) := by
    intro q hq hqN
    have hq2 : q ≠ 2 := fun h => hqN (by simp [h])
    have hqN' : q ∉ ({3, 5, 11} : Finset ℕ) := fun h => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h hqN
      tauto
    refine ⟨fun p hp hqp => ⟨S1_0 q hq hq2 hqN' p hp hqp, ?_⟩,
      fun p1 hp1 p2 hp2 h1' h2' => S3_0 q hq hq2 hqN' p1 hp1 p2 hp2 h1' h2'⟩
    rw [sq]
    exact S6_0 q hq hq2 hqN' p hp
  by_cases hFp : (2 ^ (2 ^ s) + 1).Prime
  · let F := 2 ^ (2 ^ s) + 1
    have hFQ0 : F ∈ Q0 := (hF_roots F hFp dvd_rfl).1
    have hFn : F ∣ n := (hQ0_mem F hFQ0).2.1
    let Q1 := Q0.erase F
    have hQ1_disj : Disjoint Q1 {2, 3, 5, 7, 11, 17, 67, 83, 331, 661, 2 ^ (2 ^ s) + 1} := by
      rw [Finset.disjoint_left]
      intro p hp hbad
      have hpne : p ≠ F := Finset.ne_of_mem_erase hp
      have hpQ0 : p ∈ Q0 := Finset.mem_of_mem_erase hp
      have hp_disj := Finset.disjoint_left.mp hQ0_disj hpQ0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbad hp_disj
      rcases hbad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hEq
      · exact hp_disj (Or.inl rfl)
      · exact hp_disj (Or.inr (Or.inl rfl))
      · exact hp_disj (Or.inr (Or.inr (Or.inl rfl)))
      · exact hp_disj (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact hp_disj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact hp_disj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact hp_disj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact hp_disj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact hp_disj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact hp_disj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
      · exact hpne hEq
    have hQ1_mem : ∀ p ∈ Q1, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 :=
      fun p hp => hQ0_mem p (Finset.mem_of_mem_erase hp)
    have hF_succ : F + 1 = 2 * (2 ^ (2 ^ s - 1) + 1) := by
      have hexp : 2 ^ s = (2 ^ s - 1) + 1 := by omega
      have hpow : 2 ^ (2 ^ s) = 2 * 2 ^ (2 ^ s - 1) := by
        conv_lhs => rw [hexp, pow_succ]
        ring
      dsimp [F]
      omega
    have hE_Q1 : (2 ^ (2 ^ s - 1) + 1) * (∏ p ∈ Q1, (p + 1)) =
        2 ^ (2 ^ s - 16) * 40095 * ∏ p ∈ Q1, p := by
      have hp1 : (F + 1) * ∏ p ∈ Q1, (p + 1) = ∏ p ∈ Q0, (p + 1) :=
        Finset.mul_prod_erase Q0 (fun p => p + 1) hFQ0
      have hp0 : F * ∏ p ∈ Q1, p = ∏ p ∈ Q0, p :=
        Finset.mul_prod_erase Q0 (fun p => p) hFQ0
      have hpow17 : 2 ^ (2 ^ s + 1) = 131072 * 2 ^ (2 ^ s - 16) := by
        rw [show (131072 : ℕ) = 2 ^ 17 by norm_num, ← pow_add]
        congr 1
        omega
      have E' := E_Q0
      change F * 65536 * (∏ p ∈ Q0, (p + 1)) = 2 ^ (2 ^ s + 1) * 40095 * ∏ p ∈ Q0, p at E'
      rw [← hp1, ← hp0, hF_succ, hpow17] at E'
      apply Nat.eq_of_mul_eq_mul_left (show 0 < F * 131072 by positivity)
      linear_combination E'
    have hv2_Q1 : ∑ p ∈ Q1, (p + 1).factorization 2 = 2 ^ s - 16 := by
      have hsplit := Finset.add_sum_erase Q0 (fun p => (p + 1).factorization 2) hFQ0
      change (F + 1).factorization 2 + ∑ p ∈ Q1, (p + 1).factorization 2 =
        ∑ p ∈ Q0, (p + 1).factorization 2 at hsplit
      have hodd_half : ¬ 2 ∣ 2 ^ (2 ^ s - 1) + 1 := by
        have hd : 2 ∣ 2 ^ (2 ^ s - 1) := dvd_pow_self 2 (by omega)
        omega
      have hvF2 : (F + 1).factorization 2 = 1 := by
        rw [hF_succ, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
            show (2 : ℕ).factorization 2 = 1 by decide +kernel,
            Nat.factorization_eq_zero_of_not_dvd hodd_half]
      omega
    have hv3_Q1 : ∑ p ∈ Q1, (p + 1).factorization 3 ≤ 5 := by
      have hsplit := Finset.add_sum_erase Q0 (fun p => (p + 1).factorization 3) hFQ0
      change (F + 1).factorization 3 + ∑ p ∈ Q1, (p + 1).factorization 3 =
        ∑ p ∈ Q0, (p + 1).factorization 3 at hsplit
      have hodd_exp : Odd (2 ^ s - 1) := by
        have hev : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
        exact Nat.odd_iff.mpr (by omega)
      have h3_dvd_half : 3 ∣ 2 ^ (2 ^ s - 1) + 1 := by
        simpa using Odd.nat_add_dvd_pow_add_pow 2 1 hodd_exp
      have h3_dvd_F1 : 3 ∣ F + 1 := by rw [hF_succ]; exact h3_dvd_half.mul_left 2
      have hvF3 : 1 ≤ (F + 1).factorization 3 :=
        Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero F) h3_dvd_F1
      linarith only [hsplit, hv3, hvF3]
    have hQ1_forest : ∀ q : ℕ, q.Prime → q ∉ ({2, 3, 5, 11} : Finset ℕ) →
        (q ∣ 2 ^ (2 ^ s - 1) + 1 → q ∈ Q1) ∧
        (∀ p ∈ Q1, q ∣ p + 1 → q ∈ Q1 ∧ ¬ q ^ 2 ∣ p + 1) ∧
        (∀ p1 ∈ Q1, ∀ p2 ∈ Q1, q ∣ p1 + 1 → q ∣ p2 + 1 → p1 = p2) := by
      intro q hq hqN
      obtain ⟨hstep, huniq⟩ := hQ0_forest q hq hqN
      have hq2 : q ≠ 2 := fun h => hqN (by simp [h])
      have hqN' : q ∉ ({3, 5, 11} : Finset ℕ) := fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h hqN
        tauto
      refine ⟨fun hqd => ?_, fun p hp hqp => ?_, fun p1 hp1 p2 hp2 =>
        huniq p1 (Finset.mem_of_mem_erase hp1) p2 (Finset.mem_of_mem_erase hp2)⟩
      · have hqF1 : q ∣ F + 1 := by rw [hF_succ]; exact hqd.mul_left 2
        have hqQ0 : q ∈ Q0 := (hstep F hFQ0 hqF1).1
        have hq_ne_F : q ≠ F := by
          intro hEq
          have hle : q ≤ 2 ^ (2 ^ s - 1) + 1 := Nat.le_of_dvd (by positivity) hqd
          have hlt : 2 ^ (2 ^ s - 1) < 2 ^ (2 ^ s) :=
            Nat.pow_lt_pow_right (by decide) (by omega : 2 ^ s - 1 < 2 ^ s)
          dsimp [F] at hEq
          omega
        exact Finset.mem_erase.mpr ⟨hq_ne_F, hqQ0⟩
      · obtain ⟨hqQ0, hqsq⟩ := hstep p (Finset.mem_of_mem_erase hp) hqp
        have hq_ne_F : q ≠ F := by
          intro hEq
          exact S4_0 F hFp (hQ0_p2 F hFQ0).2 (by
            have hbig : 33 ≤ F := by
              have := Nat.pow_le_pow_right (n := 2) (by decide) h2s_ge
              dsimp [F]; norm_num at this; omega
            simp; omega) dvd_rfl p (Finset.mem_of_mem_erase hp) (hEq ▸ hqp)
        exact ⟨Finset.mem_erase.mpr ⟨hq_ne_F, hqQ0⟩, hqsq⟩
    exact (h1 n s hn hiff he hs hp2 hcore hFp hFn
      ⟨Q1, hQ1_disj, hQ1_mem, hE_Q1, hv2_Q1, hv3_Q1, hQ1_forest⟩).trans (le_max_left _ _)
  · let F := 2 ^ (2 ^ s) + 1
    have hF_gt1 : 1 < F := by
      have : 0 < 2 ^ (2 ^ s) := by positivity
      dsimp [F]; omega
    let r1 := F.minFac
    have hr1p : r1.Prime := Nat.minFac_prime (by omega : F ≠ 1)
    have hr1d : r1 ∣ F := Nat.minFac_dvd F
    have hr1sq : r1 ^ 2 ≤ F := Nat.minFac_sq_le_self (by omega : 0 < F) hFp
    let M := F / r1
    have hr1M : r1 * M = F := Nat.mul_div_cancel' hr1d
    have hM_ne1 : M ≠ 1 := by
      intro hM1
      rw [hM1, mul_one] at hr1M
      dsimp [F] at hr1M
      rw [← hr1M] at hFp
      exact hFp hr1p
    have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd (by omega) hr1d) hr1p.pos
    let r2 := M.minFac
    have hr2p : r2.Prime := Nat.minFac_prime hM_ne1
    have hr2M : r2 ∣ M := Nat.minFac_dvd M
    have hr12_dvd : r1 * r2 ∣ F := by
      rw [← hr1M]
      exact mul_dvd_mul_left r1 hr2M
    have hr2d : r2 ∣ F := (dvd_mul_left r2 r1).trans hr12_dvd
    have hr1_le_r2 : r1 ≤ r2 := Nat.minFac_le_of_dvd hr2p.two_le hr2d
    have hr1_Q0 := (hF_roots r1 hr1p hr1d).1
    have hr2_Q0 := (hF_roots r2 hr2p hr2d).1
    have hr1_nsq := (hF_roots r1 hr1p hr1d).2.2
    have hr1_ne_r2 : r1 ≠ r2 := by
      intro hEq
      have hdvd' : r1 ^ 2 ∣ 2 ^ (2 ^ s) + 1 := by
        rw [sq]
        have h' : r1 * r1 ∣ F := hEq ▸ hr12_dvd
        exact h'
      exact hr1_nsq hdvd'
    have hr1_lt_r2 : r1 < r2 := lt_of_le_of_ne hr1_le_r2 hr1_ne_r2
    exact (h2 n s hn hiff he hs hno9 hp2 hFp hcore
      ⟨Q0, hQ0_disj, hQ0_mem, E_Q0, hv2, hv3, hv5, hv11, hF_roots,
        ⟨r1, hr1_Q0, r2, hr2_Q0, hr1_lt_r2, hr1sq, hr12_dvd⟩, hQ0_forest⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
