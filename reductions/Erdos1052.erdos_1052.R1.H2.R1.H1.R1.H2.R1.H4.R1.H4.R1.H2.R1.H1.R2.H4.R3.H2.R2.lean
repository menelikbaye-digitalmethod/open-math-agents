import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3
import Mathlib

-- Credit: @ANaka
/-! The simple primes split into a binary-seed forest and a repeated-prime-seed forest.
Claude Fable for ANaka derived and formalized the two forest product identities and
the original interval (1,2), building on the balance and squarefree lemmas of
adammcarter and aroth01. This reduction uses the edge from 11 to 3 to remove the
closed interval [11/8,16/11] from that range. The result concerns prime placements
and their valuation sums and does not assume an exponent bound. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 11 ∣ n → 13 ∣ n → ¬ 5 ∣ n →
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({17} : Finset ℕ))
    let a := padicValNat 2 n
    ∀ D : Finset ℕ, (∀ c, c ∈ D ↔ c ∈ P ∧ ∃ q ∈ P, q ∣ 2^a+1 ∧ Relation.ReflTransGen (fun c p : ℕ => p ∈ P ∧ c ∣ p+1) c q) →
    3 ∈ D → 11 ∈ D →
    let K := ∑ p ∈ D, padicValNat 2 (p+1)
    let x := padicValNat 17 (2^a+1) + ∑ p ∈ D, padicValNat 17 (p+1)
    K ≤ a → 16*2^(a-K) < 11*17^x → 17^x < 2^(a-K+1) → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 11 ∣ n → 13 ∣ n → ¬ 5 ∣ n →
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({17} : Finset ℕ))
    let a := padicValNat 2 n
    ∀ D : Finset ℕ, (∀ c, c ∈ D ↔ c ∈ P ∧ ∃ q ∈ P, q ∣ 2^a+1 ∧ Relation.ReflTransGen (fun c p : ℕ => p ∈ P ∧ c ∣ p+1) c q) →
    3 ∉ D → 11 ∉ D →
    let K := ∑ p ∈ D, padicValNat 2 (p+1)
    let x := padicValNat 17 (2^a+1) + ∑ p ∈ D, padicValNat 17 (p+1)
    K ≤ a → 2^(a-K) < 17^x → 8*17^x < 11*2^(a-K) → a ≤ A

section ForestIdentities
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq kernel_balance_one two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

variable (forest : ℕ → Finset ℕ → Finset ℕ)
variable (membership : ∀ (a : ℕ) (P : Finset ℕ) (c : ℕ), c ∈ forest a P ↔ c ∈ P ∧ ∃ q ∈ P, q ∣ 2^a+1 ∧ Relation.ReflTransGen (fun c p : ℕ => p ∈ P ∧ c ∣ p+1) c q)

include membership in
theorem mem_forest {a : ℕ} {P : Finset ℕ} {c : ℕ} :
    c ∈ forest a P ↔
      c ∈ P ∧ ∃ q ∈ P, q ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun c p : ℕ => p ∈ P ∧ c ∣ p+1) c q := by
  classical
  exact membership _ _ _

include membership in
theorem forest_subset (a : ℕ) (P : Finset ℕ) : forest a P ⊆ P :=
  fun _ hc => ((mem_forest forest membership).mp hc).1

/- A simple prime dividing `2^a+1` is a root of the a-forest. -/
include membership in
theorem seed_mem {a : ℕ} {P : Finset ℕ} {q : ℕ} (hq : q ∈ P) (hd : q ∣ 2 ^ a + 1) :
    q ∈ forest a P :=
  (mem_forest forest membership).mpr ⟨hq, q, hq, hd, Relation.ReflTransGen.refl⟩

/- The a-forest is closed under passing to the supplier. -/
include membership in
theorem up_closed {a : ℕ} {P : Finset ℕ} {c p : ℕ} (hc : c ∈ forest a P)
    (hpP : p ∈ P) (hd : c ∣ p + 1)
    (unq : ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (noseed : c ∣ 2 ^ a + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) : p ∈ forest a P := by
  obtain ⟨_, q, hq, hqd, hr⟩ := (mem_forest forest membership).mp hc
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨p1, ⟨hp1, hd1⟩, hr1⟩
  · exact absurd hd (noseed hqd p hpP)
  · have : p = p1 := unq p hpP p1 hp1 hd hd1
    subst this
    exact (mem_forest forest membership).mpr ⟨hpP, q, hq, hqd, hr1⟩

/- The a-forest is closed under passing to a supplied prime of `P`. -/
include membership in
theorem down_closed {a : ℕ} {P : Finset ℕ} {c p : ℕ} (hp : p ∈ forest a P)
    (hcP : c ∈ P) (hd : c ∣ p + 1) : c ∈ forest a P := by
  obtain ⟨hpP, q, hq, hqd, hr⟩ := (mem_forest forest membership).mp hp
  exact (mem_forest forest membership).mpr ⟨hcP, q, hq, hqd, Relation.ReflTransGen.head ⟨hpP, hd⟩ hr⟩

theorem padic_prod {l : ℕ} (hl : l.Prime) (S : Finset ℕ) (f : ℕ → ℕ)
    (hn : ∀ p ∈ S, f p ≠ 0) :
    padicValNat l (∏ p ∈ S, f p) = ∑ p ∈ S, padicValNat l (f p) := by
  classical
  have : Fact l.Prime := ⟨hl⟩
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hnot ih =>
    have hp : f p ≠ 0 := hn p (by simp)
    have hS : ∀ q ∈ S, f q ≠ 0 := fun q hq => hn q (by simp [hq])
    rw [Finset.prod_insert hnot, Finset.sum_insert hnot,
      padicValNat.mul hp (Finset.prod_ne_zero_iff.mpr hS), ih hS]

theorem val_eq_one {l m : ℕ} (hl : l.Prime) (hm : m ≠ 0) (hd : l ∣ m) (hsq : ¬ l * l ∣ m) :
    padicValNat l m = 1 := by
  have : Fact l.Prime := ⟨hl⟩
  have hlow : 1 ≤ padicValNat l m := (padicValNat_dvd_iff_le hm).mp (by simpa using hd)
  have hhigh : ¬ 2 ≤ padicValNat l m := fun h =>
    hsq (by simpa [pow_two] using (padicValNat_dvd_iff_le hm).mpr h)
  omega

/- Valuation of `∏ p ∈ D, p` at a prime `l`, for a set `D` of primes. -/
theorem val_prod_primes {l : ℕ} (hl : l.Prime) (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    padicValNat l (∏ p ∈ D, p) = if l ∈ D then 1 else 0 := by
  classical
  have : Fact l.Prime := ⟨hl⟩
  rw [padic_prod hl D (fun p => p) (fun p hp => (hD p hp).ne_zero)]
  have : ∀ p ∈ D, padicValNat l p = if p = l then 1 else 0 := by
    intro p hp
    by_cases h : p = l
    · subst h; simp
    · have : Fact p.Prime := ⟨hD p hp⟩
      simp [h, padicValNat_primes (p := l) (q := p) (fun e => h e.symm)]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']

section balance
variable {a e z : ℕ} {P : Finset ℕ}

/- **a-forest identity.** -/
include membership in
theorem aforest_identity (hz : z.Prime) (hz2 : z ≠ 2) (ha : 1 ≤ a)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : z ∉ P)
    (bal : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p) :
    (2 ^ a + 1) * ∏ p ∈ forest a P, (p + 1) =
      z ^ (padicValNat z (2 ^ a + 1) + ∑ p ∈ forest a P, padicValNat z (p + 1)) *
        2 ^ (∑ p ∈ forest a P, padicValNat 2 (p + 1)) * ∏ p ∈ forest a P, p := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨source, seed, unq, noseed, seedsq, square, _, _⟩ := facts hp hK bal
  set D := forest a P with hDdef
  have hDP : D ⊆ P := (forest_subset forest membership) a P
  have hDprime : ∀ p ∈ D, p.Prime := fun p h => (hp p (hDP h)).1
  have hprodD : (∏ p ∈ D, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p h => (hDprime p h).ne_zero)
  have hsuccD : (∏ p ∈ D, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hseedne : 2 ^ a + 1 ≠ 0 := by positivity
  have hzpos : z ≠ 0 := hz.ne_zero
  apply Nat.eq_of_factorization_eq (by positivity) (by positivity)
  intro l
  by_cases hl : l.Prime
  swap
  · rw [Nat.factorization_eq_zero_of_not_prime _ hl, Nat.factorization_eq_zero_of_not_prime _ hl]
  have : Fact l.Prime := ⟨hl⟩
  rw [Nat.factorization_def _ hl, Nat.factorization_def _ hl,
    padicValNat.mul hseedne hsuccD, padic_prod hl D (fun p => p + 1) (fun _ _ => by omega),
    padicValNat.mul (by positivity) hprodD, padicValNat.mul (by positivity) (by positivity),
    padicValNat.pow, padicValNat.pow, val_prod_primes hl D hDprime]
  by_cases h2 : l = 2
  · -- the prime 2
    subst h2
    have hodd : padicValNat 2 (2 ^ a + 1) = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      omega
    have hzv : padicValNat 2 z = 0 := by
      have : Fact z.Prime := ⟨hz⟩
      exact padicValNat_primes (p := 2) (q := z) (fun e => hz2 e.symm)
    have h2D : (2 : ℕ) ∉ D := fun h => (hp 2 (hDP h)).2 rfl
    simp [hodd, hzv, h2D]
  by_cases hlz : l = z
  · -- the repeated prime
    subst hlz
    have h2v : padicValNat l 2 = 0 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact padicValNat_primes (p := l) (q := 2) h2
    have hzD : l ∉ D := fun h => hzP (hDP h)
    simp [h2v, hzD]
  -- a simple prime candidate
  have hlN : l ∉ ({z} : Finset ℕ) := by simpa using hlz
  have hzv : padicValNat l z = 0 := by
    have : Fact z.Prime := ⟨hz⟩
    exact padicValNat_primes (p := l) (q := z) hlz
  have h2v : padicValNat l 2 = 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact padicValNat_primes (p := l) (q := 2) h2
  rw [hzv, h2v]
  by_cases hlD : l ∈ D
  · rw [if_pos hlD]
    by_cases hd : l ∣ 2 ^ a + 1
    · have h1 : padicValNat l (2 ^ a + 1) = 1 :=
        val_eq_one hl hseedne hd (seedsq l hl h2 hlN)
      have h0 : ∑ p ∈ D, padicValNat l (p + 1) = 0 :=
        Finset.sum_eq_zero (fun p hpD =>
          padicValNat.eq_zero_of_not_dvd (noseed l hl h2 hlN hd p (hDP hpD)))
      rw [h1, h0]; simp
    · have h0 : padicValNat l (2 ^ a + 1) = 0 := padicValNat.eq_zero_of_not_dvd hd
      obtain ⟨_, q, hq, hqd, hr⟩ := (mem_forest forest membership).mp hlD
      rcases Relation.ReflTransGen.cases_head hr with heq | ⟨p1, ⟨hp1, hd1⟩, hr1⟩
      · exact absurd (heq ▸ hqd) hd
      · have hp1D : p1 ∈ D := (mem_forest forest membership).mpr ⟨hp1, q, hq, hqd, hr1⟩
        have hsum : ∑ p ∈ D, padicValNat l (p + 1) = padicValNat l (p1 + 1) := by
          apply Finset.sum_eq_single p1
          · intro p hpD hne
            apply padicValNat.eq_zero_of_not_dvd
            intro hdp
            exact hne (unq l hl h2 hlN p (hDP hpD) p1 hp1 hdp hd1)
          · intro h; exact absurd hp1D h
        rw [h0, hsum, val_eq_one hl (by omega) hd1 (square l hl h2 hlN p1 hp1)]
        simp
  · rw [if_neg hlD]
    have hnd : ¬ l ∣ 2 ^ a + 1 := fun hd =>
      hlD ((seed_mem forest membership) (seed l hl h2 hlN hd) hd)
    have h0 : padicValNat l (2 ^ a + 1) = 0 := padicValNat.eq_zero_of_not_dvd hnd
    have hs : ∑ p ∈ D, padicValNat l (p + 1) = 0 :=
      Finset.sum_eq_zero (fun p hpD => padicValNat.eq_zero_of_not_dvd (fun hdp =>
        hlD ((down_closed forest membership) hpD (source l hl h2 hlN p (hDP hpD) hdp) hdp)))
    rw [h0, hs]; simp

/- **e-forest identity**, in multiplied form (no subtraction):
with `x = v_z(2^a+1) + ∑_{D} v_z(p+1)` and `K = ∑_{D} v₂(p+1)`,
`z^x * 2^K * (1+z^e) * ∏_{P∖D} (p+1) = 2^(a+1) * z^e * ∏_{P∖D} p`. -/
include membership in
theorem eforest_identity (hz : z.Prime) (hz2 : z ≠ 2) (ha : 1 ≤ a)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : z ∉ P)
    (bal : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p) :
    z ^ (padicValNat z (2 ^ a + 1) + ∑ p ∈ forest a P, padicValNat z (p + 1)) *
        2 ^ (∑ p ∈ forest a P, padicValNat 2 (p + 1)) * (1 + z ^ e) *
        ∏ p ∈ P \ forest a P, (p + 1) =
      2 ^ (a + 1) * z ^ e * ∏ p ∈ P \ forest a P, p := by
  classical
  have hid := (aforest_identity forest membership) hz hz2 ha hp hzP bal
  set D := forest a P with hDdef
  have hDP : D ⊆ P := (forest_subset forest membership) a P
  have hprodD : 0 < ∏ p ∈ D, p :=
    Finset.prod_pos (fun p h => (hp p (hDP h)).1.pos)
  have s1 : ∏ p ∈ P, (p + 1) = (∏ p ∈ P \ D, (p + 1)) * ∏ p ∈ D, (p + 1) :=
    (Finset.prod_sdiff hDP).symm
  have s2 : ∏ p ∈ P, p = (∏ p ∈ P \ D, p) * ∏ p ∈ D, p := (Finset.prod_sdiff hDP).symm
  rw [s1, s2] at bal
  apply Nat.eq_of_mul_eq_mul_right hprodD
  calc _ = (1 + z ^ e) * (∏ p ∈ P \ D, (p + 1)) *
        (z ^ (padicValNat z (2 ^ a + 1) + ∑ p ∈ D, padicValNat z (p + 1)) *
          2 ^ (∑ p ∈ D, padicValNat 2 (p + 1)) * ∏ p ∈ D, p) := by ring
    _ = (1 + z ^ e) * (∏ p ∈ P \ D, (p + 1)) * ((2 ^ a + 1) * ∏ p ∈ D, (p + 1)) := by rw [hid]
    _ = (2 ^ a + 1) * (1 + z ^ e) * ((∏ p ∈ P \ D, (p + 1)) * ∏ p ∈ D, (p + 1)) := by ring
    _ = 2 ^ (a + 1) * z ^ e * ((∏ p ∈ P \ D, p) * ∏ p ∈ D, p) := bal
    _ = _ := by ring

/- The simple primes use exactly `a + 1 - v₂(1+z^e)` factors of two. -/
theorem two_budget (hz : z.Prime) (hz2 : z ≠ 2) (ha : 1 ≤ a)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (bal : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p) :
    padicValNat 2 (1 + z ^ e) + ∑ p ∈ P, padicValNat 2 (p + 1) = a + 1 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hzpos : z ≠ 0 := hz.ne_zero
  have hprodP : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p h => (hp p h).1.ne_zero)
  have hsuccP : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hodd : padicValNat 2 (2 ^ a + 1) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have hzv : padicValNat 2 z = 0 := by
    have : Fact z.Prime := ⟨hz⟩
    exact padicValNat_primes (p := 2) (q := z) (fun e => hz2 e.symm)
  have h2P : (2 : ℕ) ∉ P := fun h => (hp 2 h).2 rfl
  have h := congrArg (padicValNat 2) bal
  rw [padicValNat.mul (by positivity) hsuccP, padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by positivity) hprodP, padicValNat.mul (by positivity) (by positivity),
    padic_prod Nat.prime_two P (fun p => p + 1) (fun _ _ => by omega),
    val_prod_primes Nat.prime_two P (fun p h => (hp p h).1),
    padicValNat.pow, padicValNat.pow, hodd, hzv, if_neg h2P] at h
  simpa using h

/- **Window.** The a-forest `D` uses `K ≤ a` factors of two, and with
`x = v_z(2^a+1) + ∑_{D} v_z(p+1)` one has `2^(a-K) < z^x < 2^(a-K+1)`. -/
include membership in
theorem window (hz : z.Prime) (hz2 : z ≠ 2) (ha : 1 ≤ a)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : z ∉ P)
    (bal : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p) :
    (∑ p ∈ forest a P, padicValNat 2 (p + 1)) ≤ a ∧
    2 ^ (a - ∑ p ∈ forest a P, padicValNat 2 (p + 1)) <
      z ^ (padicValNat z (2 ^ a + 1) + ∑ p ∈ forest a P, padicValNat z (p + 1)) ∧
    z ^ (padicValNat z (2 ^ a + 1) + ∑ p ∈ forest a P, padicValNat z (p + 1)) <
      2 ^ (a - (∑ p ∈ forest a P, padicValNat 2 (p + 1)) + 1) := by
  classical
  have hid := (aforest_identity forest membership) hz hz2 ha hp hzP bal
  have hie := (eforest_identity forest membership) hz hz2 ha hp hzP bal
  have hbud := two_budget hz hz2 ha hp bal
  have hzpos : 0 < z := hz.pos
  set D := forest a P with hDdef
  set K := ∑ p ∈ D, padicValNat 2 (p + 1) with hKdef
  set x := padicValNat z (2 ^ a + 1) + ∑ p ∈ D, padicValNat z (p + 1) with hxdef
  have hDP : D ⊆ P := (forest_subset forest membership) a P
  have hprodD : 0 < ∏ p ∈ D, p := Finset.prod_pos (fun p h => (hp p (hDP h)).1.pos)
  have hprodE : 0 < ∏ p ∈ P \ D, p :=
    Finset.prod_pos (fun p h => (hp p (Finset.mem_sdiff.mp h).1).1.pos)
  have hleD : ∏ p ∈ D, p ≤ ∏ p ∈ D, (p + 1) := Finset.prod_le_prod' (fun p _ => by omega)
  have hleE : ∏ p ∈ P \ D, p ≤ ∏ p ∈ P \ D, (p + 1) :=
    Finset.prod_le_prod' (fun p _ => by omega)
  -- K ≤ a
  have heven : 1 ≤ padicValNat 2 (1 + z ^ e) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hne : 1 + z ^ e ≠ 0 := by positivity
    apply (padicValNat_dvd_iff_le hne).mp
    have hzodd : z % 2 = 1 := by
      rcases hz.eq_two_or_odd with h | h
      · exact absurd h hz2
      · exact h
    have : (z ^ e) % 2 = 1 := by rw [Nat.pow_mod, hzodd]; simp
    simpa using (Nat.dvd_of_mod_eq_zero (by omega : (1 + z ^ e) % 2 = 0))
  have hKP : K ≤ ∑ p ∈ P, padicValNat 2 (p + 1) :=
    Finset.sum_le_sum_of_subset hDP
  have hKa : K ≤ a := by omega
  refine ⟨hKa, ?_, ?_⟩
  · -- (2^a+1) * ∏_D p ≤ (2^a+1) * ∏_D (p+1) = z^x * 2^K * ∏_D p
    have h1 : (2 ^ a + 1) * ∏ p ∈ D, p ≤ z ^ x * 2 ^ K * ∏ p ∈ D, p := by
      calc (2 ^ a + 1) * ∏ p ∈ D, p ≤ (2 ^ a + 1) * ∏ p ∈ D, (p + 1) :=
            Nat.mul_le_mul_left _ hleD
        _ = _ := hid
    have h2 : 2 ^ a + 1 ≤ z ^ x * 2 ^ K := Nat.le_of_mul_le_mul_right h1 hprodD
    have h3 : 2 ^ (a - K) * 2 ^ K = 2 ^ a := by rw [← pow_add]; congr 1; omega
    have h4 : 2 ^ (a - K) * 2 ^ K < z ^ x * 2 ^ K := by omega
    exact Nat.lt_of_mul_lt_mul_right h4
  · -- z^x * 2^K * (1+z^e) * ∏_E p ≤ z^x * 2^K * (1+z^e) * ∏_E (p+1) = 2^(a+1) * z^e * ∏_E p
    have h1 : z ^ x * 2 ^ K * (1 + z ^ e) * ∏ p ∈ P \ D, p ≤
        2 ^ (a + 1) * z ^ e * ∏ p ∈ P \ D, p := by
      calc z ^ x * 2 ^ K * (1 + z ^ e) * ∏ p ∈ P \ D, p
          ≤ z ^ x * 2 ^ K * (1 + z ^ e) * ∏ p ∈ P \ D, (p + 1) := Nat.mul_le_mul_left _ hleE
        _ = _ := hie
    have h2 : z ^ x * 2 ^ K * (1 + z ^ e) ≤ 2 ^ (a + 1) * z ^ e :=
      Nat.le_of_mul_le_mul_right h1 hprodE
    have hze : 0 < z ^ e := by positivity
    have h3 : z ^ x * 2 ^ K * z ^ e < 2 ^ (a + 1) * z ^ e := by
      have : z ^ x * 2 ^ K * z ^ e < z ^ x * 2 ^ K * (1 + z ^ e) := by
        apply Nat.mul_lt_mul_of_pos_left (by omega)
        positivity
      omega
    have h4 : z ^ x * 2 ^ K < 2 ^ (a + 1) := Nat.lt_of_mul_lt_mul_right h3
    have h5 : 2 ^ (a - K + 1) * 2 ^ K = 2 ^ (a + 1) := by rw [← pow_add]; congr 1; omega
    have h6 : z ^ x * 2 ^ K < 2 ^ (a - K + 1) * 2 ^ K := by omega
    exact Nat.lt_of_mul_lt_mul_right h6

/- **Chain coherence.** A simple prime and its supplier lie on the same side of the split. -/
include membership in
theorem mem_iff_of_dvd (hz : z.Prime)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (bal : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p)
    {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ z) (hpP : p ∈ P) (hd : c ∣ p + 1) :
    c ∈ forest a P ↔ p ∈ forest a P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  have hcN : c ∉ ({z} : Finset ℕ) := by simpa using hcz
  obtain ⟨source, _, unq, noseed, _, _, _, _⟩ := facts hp hK bal
  exact ⟨fun h => (up_closed forest membership) h hpP hd (unq c hc hc2 hcN) (noseed c hc hc2 hcN),
    fun h => (down_closed forest membership) h (source c hc hc2 hcN p hpP hd) hd⟩

end balance

/-- The pair 3,11 has abundancy 16/11; extra primes can only increase it. -/
private theorem paired_product (S : Finset ℕ) (h3 : 3 ∈ S) (h11 : 11 ∈ S) :
    16*(∏ p ∈ S,p) ≤ 11*(∏ p ∈ S,(p+1)) := by
  classical
  let U : Finset ℕ := {3,11}
  have hsub : U ⊆ S := by
    intro p h
    change p ∈ ({3,11} : Finset ℕ) at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact h3
    · exact h11
  have h1 := Finset.prod_sdiff (f:=fun p : ℕ => p) hsub
  have h2 := Finset.prod_sdiff (f:=fun p : ℕ => p+1) hsub
  have le : (∏ p ∈ S \ U,p) ≤ (∏ p ∈ S \ U,(p+1)) := Finset.prod_le_prod' (fun p _ => by omega)
  have v1 : (∏ p ∈ U,p)=33 := by norm_num [U]
  have v2 : (∏ p ∈ U,(p+1))=48 := by norm_num [U]
  rw [v1] at h1
  rw [v2] at h2
  omega

private theorem lower_window {A Y B X d s : ℕ} (split : Y*B=A) (hd : 0<d)
    (balance : (A+1)*s=X*B*d) (pair : 16*d≤11*s) : 16*Y<11*X := by
  have h : (16*Y)*(B*d) < (11*X)*(B*d) := calc
    (16*Y)*(B*d) = A*(16*d) := by rw [←split]; ring
    _ < (A+1)*(16*d) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ ≤ (A+1)*(11*s) := Nat.mul_le_mul_left _ pair
    _ = 11*(X*B*d) := by rw [←balance]; ring
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_right h

private theorem upper_window {A Y B X Z d s : ℕ} (split : Y*B=A) (hd : 0<d)
    (hX : 0<X) (hB : 0<B) (balance : X*B*(1+Z)*s=2*A*Z*d) (pair : 16*d≤11*s) :
    8*X < 11*Y := by
  have h : (16*X)*(B*(Z*d)) < (22*Y)*(B*(Z*d)) := calc
    (16*X)*(B*(Z*d)) = Z*((X*B)*(16*d)) := by ring
    _ < (1+Z)*((X*B)*(16*d)) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (X*B*(1+Z))*(16*d) := by ring
    _ ≤ (X*B*(1+Z))*(11*s) := Nat.mul_le_mul_left _ pair
    _ = 11*(2*A*Z*d) := by rw [←balance]; ring
    _ = (22*Y)*(B*(Z*d)) := by rw [←split]; ring
  have := Nat.lt_of_mul_lt_mul_right h
  omega

/- Either both 3 and its supplier 11 belong to the binary-seed forest or both belong to its
complement. This forces its 17-to-2 ratio strictly above 16/11 or strictly below 11/8. -/
include membership in
theorem forest_gap {a e : ℕ} {P : Finset ℕ} (ha : 1 ≤ a)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17 : 17 ∉ P) (h3 : 3 ∈ P) (h11 : 11 ∈ P)
    (bal : (2^a+1)*(1+17^e)*∏ p ∈ P,(p+1) = 2^(a+1)*17^e*∏ p ∈ P,p) :
    let D := forest a P
    let K := ∑ p ∈ D, padicValNat 2 (p+1)
    let x := padicValNat 17 (2^a+1) + ∑ p ∈ D, padicValNat 17 (p+1)
    K ≤ a ∧ ((3 ∈ D ∧ 11 ∈ D ∧ 16*2^(a-K) < 11*17^x ∧ 17^x < 2^(a-K+1)) ∨
      (3 ∉ D ∧ 11 ∉ D ∧ 2^(a-K) < 17^x ∧ 8*17^x < 11*2^(a-K))) := by
  classical
  intro D K x
  have sub : D ⊆ P := forest_subset forest membership a P
  have together : 3 ∈ D ↔ 11 ∈ D := mem_iff_of_dvd forest membership (by decide : Nat.Prime 17)
    hp bal (by decide : Nat.Prime 3) (by decide) (by decide) h11 (by decide)
  obtain ⟨le,lo,hi⟩ := window forest membership (by decide : Nat.Prime 17) (by decide) ha hp h17 bal
  change K ≤ a at le
  have split : 2^(a-K)*2^K=2^a := by rw [←pow_add]; congr 1; omega
  refine ⟨le,?_⟩
  by_cases ha3 : 3 ∈ D
  · have ha11 := together.mp ha3
    refine Or.inl ⟨ha3,ha11,?_,hi⟩
    apply lower_window (d:=∏ p ∈ D,p) split (Finset.prod_pos (fun p h => (hp p (sub h)).1.pos))
      (aforest_identity forest membership (by decide : Nat.Prime 17) (by decide) ha hp h17 bal) (paired_product D ha3 ha11)
  · have he11 := fun h => ha3 (together.mpr h)
    have hi' := eforest_identity forest membership (by decide : Nat.Prime 17) (by decide) ha hp h17 bal
    rw [pow_succ, Nat.mul_comm (2^a) 2] at hi'
    refine Or.inr ⟨ha3,he11,lo,?_⟩
    apply upper_window (d:=∏ p ∈ P \ D,p) split
      (Finset.prod_pos (fun p h => (hp p (Finset.mem_sdiff.mp h).1).1.pos))
      (by positivity) (by positivity) hi'
      (paired_product (P \ D) (Finset.mem_sdiff.mpr ⟨h3,ha3⟩) (Finset.mem_sdiff.mpr ⟨h11,he11⟩))

private theorem binary_forest_exists : ∃ F : ℕ → Finset ℕ → Finset ℕ,
    ∀ (a : ℕ) (P : Finset ℕ) (c : ℕ), c ∈ F a P ↔ c ∈ P ∧ ∃ q ∈ P,
      q ∣ 2^a+1 ∧ Relation.ReflTransGen (fun c p : ℕ => p ∈ P ∧ c ∣ p+1) c q := by
  classical
  refine ⟨fun a P => P.filter (fun c => ∃ q ∈ P, q ∣ 2^a+1 ∧
    Relation.ReflTransGen (fun c p : ℕ => p ∈ P ∧ c ∣ p+1) c q),?_⟩
  intro a P c
  exact Finset.mem_filter

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n up single he ha cop h7 h11 h13 h5
  obtain ⟨F,rule⟩ := binary_forest_exists
  obtain ⟨h17,hs⟩ := simple_of_unique_repeated up.2.ne' single
  obtain ⟨hp,bal⟩ := kernel_balance_one up (Nat.mem_primeFactors.mpr ⟨by decide,h17,up.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at bal
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({17} : Finset ℕ))
  have eleven : 11 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,h11,up.2.ne'⟩⟩,by decide⟩
  have absent : 17 ∉ P := by simp [P]
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17^(n.factorization 17) → c ∈ ({17} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by decide)).mp (hc.dvd_of_dvd_pow hd))
  have three := (facts hp hK bal).1 3 (by decide) (by decide) (by decide) 11 eleven (by decide)
  let D := F (padicValNat 2 n) P
  obtain ⟨le,h|h⟩ := forest_gap F rule (show 1 ≤ padicValNat 2 n by omega) hp absent three eleven bal
  · exact (hA n up single he ha cop h7 h11 h13 h5 D (rule _ _) h.1 h.2.1 le h.2.2.1 h.2.2.2).trans (le_max_left A B)
  · exact (hB n up single he ha cop h7 h11 h13 h5 D (rule _ _) h.1 h.2.1 le h.2.2.1 h.2.2.2).trans (le_max_right A B)

end ForestIdentities

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2
