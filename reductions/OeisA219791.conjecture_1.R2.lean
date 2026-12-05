import FormalConjectures.OEIS.«219791»

/-!
# Sieving the partitions of n by their prime divisors

Starting with x from 1 through n/2, discard splits for which a prime up to 2n
divides (x(n−x))²+1. For large prime divisors, count pairs (p,x) instead of
counting composite values. Each composite survivor contributes a pair using
its least prime factor. Only primes congruent to one modulo four are needed,
and the upper limit is n²/4. The incidence count allows the same x to be
counted several times, so an upper bound leaves a prime witness.
-/
-- Credit: @perturbedmuffin
namespace OMA.R_OeisA219791_conjecture_1_R2

open Finset

private theorem prime_index_of_composite {n x : ℕ} (hn : 5 ≤ n)
    (hx : x ∈ Finset.Icc 1 (n / 2)) (hc : ¬((x * (n - x)) ^ 2 + 1).Prime)
    (hs : 2 * n < ((x * (n - x)) ^ 2 + 1).minFac) :
    let t := x * (n - x)
    let p := (t ^ 2 + 1).minFac
    p.Prime ∧ p % 4 = 1 ∧ p ≤ t ∧ p ≤ n ^ 2 / 4 ∧ p ∣ t ^ 2 + 1 := by
  obtain ⟨hxpos, hxle⟩ := Finset.mem_Icc.mp hx
  let t := x * (n - x)
  let p := (t ^ 2 + 1).minFac
  have hpos : 0 < t := Nat.mul_pos (by omega) (by omega)
  have hp : p.Prime := Nat.minFac_prime (by nlinarith : t ^ 2 + 1 ≠ 1)
  have hd : p ∣ t ^ 2 + 1 := Nat.minFac_dvd _
  change 2 * n < p at hs
  have h4 : p % 4 = 1 := by
    have hp2 : p ≠ 2 := by omega
    have hr := Nat.pow_pow_add_primeFactors_one_lt (a := t) (n := 1) hp hp2 (by simpa using hd)
    obtain ⟨k, hk⟩ := hr
    norm_num at hk
    omega
  have hpt : p ≤ t := by
    have hsq := Nat.minFac_sq_le_self (by positivity : 0 < t ^ 2 + 1) hc
    change p ^ 2 ≤ t ^ 2 + 1 at hsq
    by_contra! hh
    have hle : (t + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hh 2
    nlinarith
  have ht : t ≤ n ^ 2 / 4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    dsimp [t]
    have he : x + (n - x) = n := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show x ≤ n - x by omega)
    calc
      x * (n - x) * 4 ≤ (x + (n - x)) ^ 2 := by rw [hd]; nlinarith
      _ = n ^ 2 := by rw [he]
  exact ⟨hp, h4, hpt, hpt.trans ht, hd⟩

private theorem incidence_bound (S P : Finset ℕ) (owner : ℕ → ℕ) (hit : ℕ → ℕ → Prop)
    [∀ p, DecidablePred (hit p)]
    (h : ∀ x ∈ S, owner x ∈ P ∧ hit (owner x) x) :
    S.card ≤ ∑ p ∈ P, (S.filter (hit p)).card := by
  calc
    S.card = ∑ p ∈ P, (S.filter fun x => owner x = p).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx => (h x hx).1)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p _
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxS, rfl⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxS, (h x hxS).2⟩

/-- Sieving the candidate parts by primes through 2n leaves a residue class representative. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n ≠ 6 → n ≠ 16 → n ≠ 24 →
  let F := fun x : ℕ => (x * (n - x)) ^ 2 + 1
  0 < ((Icc 1 (n / 2)).filter (fun x => 2 * n < (F x).minFac)).card

/-- A uniform upper bound on incidences with larger prime divisors up to the
square root. A survivor hit by two primes contributes twice to the sum. -/
def H2 : Prop := ∃ C : ℕ, ∀ n : ℕ, 5 ≤ n → n ≠ 6 → n ≠ 16 → n ≠ 24 →
  let t := fun x : ℕ => x * (n - x)
  let F := fun x : ℕ => (t x) ^ 2 + 1
  let S := (Icc 1 (n / 2)).filter (fun x => 2 * n < (F x).minFac)
  let P := (Ioc (2 * n) (n ^ 2 / 4)).filter (fun p => p.Prime ∧ p % 4 = 1)
  (C + 1) * (∑ p ∈ P, (S.filter (fun x => p ≤ t x ∧ p ∣ F x)).card) ≤ C * S.card

theorem main : H1 → H2 → type_of% @OeisA219791.conjecture_1 := by
  intro hsieve hlarge n hn h1 h6 h16 h24
  by_cases hsmall : n < 5
  · interval_cases n <;> first | omega | norm_num [OeisA219791.a_2, OeisA219791.a_3, OeisA219791.a_4]
  have hn5 : 5 ≤ n := by omega
  let t := fun x : ℕ => x * (n - x)
  let F := fun x : ℕ => (t x) ^ 2 + 1
  let S := (Icc 1 (n / 2)).filter (fun x => 2 * n < (F x).minFac)
  let P := (Ioc (2 * n) (n ^ 2 / 4)).filter (fun p => p.Prime ∧ p % 4 = 1)
  let hits := fun p x => p ≤ t x ∧ p ∣ F x
  have hS : 0 < S.card := hsieve n hn5 h6 h16 h24
  obtain ⟨C, hC⟩ := hlarge
  have hupper : (C + 1) * (∑ p ∈ P, (S.filter (hits p)).card) ≤ C * S.card := hC n hn5 h6 h16 h24
  apply Finset.card_pos.mpr
  by_contra hnone
  have hcomp (x) (hx : x ∈ S) : ¬ (F x).Prime := by
    intro hp
    exact hnone ⟨x, mem_filter.mpr ⟨(mem_filter.mp hx).1, hp⟩⟩
  have assign (x) (hx : x ∈ S) : (F x).minFac ∈ P ∧ hits (F x).minFac x := by
    obtain ⟨hpart, hcut⟩ := mem_filter.mp hx
    obtain ⟨hp, hclass, hroot, hbound, hdvd⟩ := prime_index_of_composite hn5 hpart (hcomp x hx) hcut
    exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hcut, hbound⟩, hp, hclass⟩, hroot, hdvd⟩
  have hcover := incidence_bound S P (fun x => (F x).minFac) hits assign
  have hmul := Nat.mul_le_mul_left (C + 1) hcover
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

end OMA.R_OeisA219791_conjecture_1_R2
