import OMAReductions.R_oeis_a105403_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Fermat

/-!
For consecutive primes p<q, set d=gcd(p-1,q-p). An equal largest factor has to
be the largest prime factor r of d. After removing d from each predecessor both
quotients have only prime factors at most r. If r=2 both primes are Fermat
primes; beyond 3 they are too far apart to be consecutive by Bertrand.
H1 isolates the 3-smooth case. H2 searches gaps divisible by 2r, r≥5.
-/
namespace OMA.R_oeis_a105403_R1_H2_R1

open OMA.S_oeis_a105403

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    let p := prime n
    let q := prime (n+1)
    let d := (p-1).gcd (q-p)
    gpf d = 3 → gpf ((p-1)/d) ≤ 3 → gpf ((q-1)/d) ≤ 3 →
    n ∈ ({30,53,217} : Set ℕ)

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    let p := prime n
    let q := prime (n+1)
    let d := (p-1).gcd (q-p)
    let r := gpf d
    5 ≤ r → 2*r ∣ q-p → gpf ((p-1)/d) ≤ r → gpf ((q-1)/d) ≤ r →
    n ∈ ({30,53,217} : Set ℕ)

theorem gpf_mem {m : ℕ} (hm : 1 < m) : gpf m ∈ m.primeFactors := by
  obtain ⟨r, hr, he⟩ := Finset.exists_mem_eq_sup m.primeFactors (Nat.nonempty_primeFactors.mpr hm) id
  simpa [gpf, he] using hr

theorem gpf_mono_dvd {d n : ℕ} (hd : d ∣ n) (hn : n ≠ 0) : gpf d ≤ gpf n := by
  apply Finset.sup_le
  intro r hr
  obtain ⟨hp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
  exact Finset.le_sup (f := id) (hp.mem_primeFactors (dvd_trans hrd hd) hn)

theorem smooth_gcd {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (h : gpf a = gpf b) :
    let d := a.gcd b
    gpf a = gpf d ∧ gpf (a / d) ≤ gpf d ∧ gpf (b / d) ≤ gpf d := by
  dsimp
  have hm := Nat.mem_primeFactors.mp (gpf_mem ha)
  have hm' := Nat.mem_primeFactors.mp (gpf_mem hb)
  have hd : gpf a ∣ a.gcd b := Nat.dvd_gcd hm.2.1 (h ▸ hm'.2.1)
  have hne : a.gcd b ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left b (by omega))
  have he : gpf a = gpf (a.gcd b) := le_antisymm
    (Finset.le_sup (f := id) (hm.1.mem_primeFactors hd hne)) (gpf_mono_dvd (Nat.gcd_dvd_left a b) (by omega))
  exact ⟨he,(gpf_mono_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b)) (by omega)).trans he.le,
    (gpf_mono_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a b)) (by omega)).trans (h.symm.trans he).le⟩

theorem pow_of_gpf_two {a : ℕ} (ha : 1 < a) (h : gpf a = 2) : ∃ k, a = 2 ^ k := by
  have hs : a.primeFactors = {2} := by
    apply Finset.ext
    intro r
    simp only [Finset.mem_singleton]
    constructor
    · intro hr
      have hge := (Nat.mem_primeFactors.mp hr).1.two_le
      have hle : r ≤ gpf a := Finset.le_sup (f := id) hr
      omega
    · rintro rfl
      simpa [h] using gpf_mem ha
  exact ⟨a.factorization 2, by simpa [hs] using Nat.prod_primeFactors_pow_factorization (n := a) (by omega)⟩

theorem impossible_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (hlt : p < q) (hqle : q ≤ 2*p) (h1 : gpf (p-1) = 2) (h2 : gpf (q-1) = 2) : False := by
  obtain ⟨a, ha⟩ := pow_of_gpf_two (by omega : 1 < p-1) h1
  obtain ⟨b, hb⟩ := pow_of_gpf_two (by omega : 1 < q-1) h2
  have pa : p = 2^a+1 := by omega
  have qb : q = 2^b+1 := by omega
  have apos : a ≠ 0 := by rintro rfl; simp at ha; omega
  have bpos : b ≠ 0 := by rintro rfl; simp at hb; omega
  obtain ⟨u,hu⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) apos (pa ▸ hp)
  obtain ⟨v,hv⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) bpos (qb ▸ hq)
  have hab : a < b := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have huv : u < v := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have h2a : 2*a ≤ b := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show u+1 ≤ v by omega)
    rw [pow_succ] at this
    omega
  have hsq := Nat.pow_le_pow_right (by decide : 0 < 2) h2a
  rw [Nat.mul_comm 2 a, pow_mul] at hsq
  nlinarith [show 4 ≤ 2^a by omega]

theorem main : H1 → H2 → OMA.R_oeis_a105403_R1.H2 := by
  intro h3 hlarge n hn
  rcases hn with ⟨hn, he⟩
  by_cases hn1 : n = 1
  · subst n
    have h1 : prime 1 = 2 := Nat.nth_prime_zero_eq_two
    have h2 : prime (1+1) = 3 := Nat.nth_prime_one_eq_three
    rw [h1, h2] at he
    change gpf 1 = gpf 2 at he
    simp [gpf, Nat.prime_two.primeFactors] at he
  by_cases hn2 : n = 2
  · simp [hn2]
  have hn3 : 3 ≤ n := by omega
  let p := prime n
  let q := prime (n+1)
  have hindex : n-1+1 = n := by omega
  have hp : p.Prime := Nat.prime_nth_prime _
  have hq : q.Prime := Nat.prime_nth_prime _
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have sq : q = Nat.nth Nat.Prime ((n-1)+1) := by simp [q, prime, hindex]
  have hp5 : 5 ≤ p := by
    change 5 ≤ Nat.nth Nat.Prime (n-1)
    rw [← Nat.nth_prime_two_eq_five]
    exact mono.monotone (by omega)
  have hpq : p < q := by
    rw [sq]
    exact mono (Nat.lt_succ_self _)
  have qle : q ≤ 2*p := by
    obtain ⟨w, hw, hpw, hwle⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
    by_contra! hh
    have hlt : w < Nat.nth Nat.Prime ((n-1)+1) := sq ▸ (by omega : w < q)
    have := Nat.le_nth_of_lt_nth_succ hlt hw
    change w ≤ p at this
    omega
  change gpf (p-1) = gpf (q-1) at he
  have hgap : (p-1).gcd (q-p) = (p-1).gcd (q-1) := by
    rw [show q-p = (q-1)-(p-1) by omega, Nat.gcd_sub_self_right (by omega)]
  obtain ⟨hd, hleft, hright⟩ := smooth_gcd (by omega : 1 < p-1) (by omega : 1 < q-1) he
  rw [←hgap] at hd hleft hright
  let r := gpf ((p-1).gcd (q-p))
  have hrp : r.Prime := by
    change Nat.Prime (gpf ((p-1).gcd (q-p)))
    rw [←hd]
    exact (Nat.mem_primeFactors.mp (gpf_mem (by omega : 1 < p-1))).1
  have hr2 : r ≠ 2 := fun h => impossible_two hp hq hp5 hpq qle (hd.trans h) (he.symm.trans (hd.trans h))
  have hmem : n ∈ ({30,53,217} : Set ℕ) := by
    by_cases hr3 : r = 3
    · exact h3 n hn3 hr3 (hleft.trans hr3.le) (hright.trans hr3.le)
    have hr5 : 5 ≤ r := by
      have := hrp.two_le
      by_contra! h
      have : r = 4 := by omega
      exact (by decide : ¬Nat.Prime 4) (this ▸ hrp)
    have hrd : r ∣ q-p := by
      have ha := (Nat.mem_primeFactors.mp (gpf_mem (by omega : 1 < p-1))).2.1
      have hb := (Nat.mem_primeFactors.mp (gpf_mem (by omega : 1 < q-1))).2.1
      rw [←he,hd] at hb
      rw [hd] at ha
      exact (show q-p = (q-1)-(p-1) by omega) ▸ Nat.dvd_sub hb ha
    have hpodd := hp.odd_of_ne_two (by omega)
    have hqodd := hq.odd_of_ne_two (by omega)
    have htwo : 2 ∣ q-p := by
      rcases hpodd with ⟨x,hx⟩
      rcases hqodd with ⟨y,hy⟩
      exact ⟨y-x,by omega⟩
    exact hlarge n hn3 hr5 ((hrp.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd htwo hrd) hleft hright
  exact Set.mem_insert_of_mem _ hmem

end OMA.R_oeis_a105403_R1_H2_R1
