import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R3.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R3.H2.R1.H2
-- Credit: @William7743

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H2_R1_H2_R1

/-!
A simple prime p with 65537 dividing p+1 cannot start a long chain of simple
suppliers of the form x ↦ 2x−1. The j-th term is 2^j(p−1)+1. At j=31
this has the proper divisor 65537, since 65537 divides 2^32−1.
Thus within the first 31 terms one must find a supplier from the binary
component, a repeated odd prime power, or a simple prime q with q+1 ≥ 8x.
The multiplier 8 follows from saturation of 3 by the component of 5.

For a related orbit sieve at other moduli, see @Pixelstorm44 in
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R2.H1.R1.
The obstruction here uses the prescribed initial residue modulo 65537.
-/

/-- A chain of primes with each successor twice its predecessor minus one
cannot reach the thirty-first successor from a base congruent to minus one
modulo 65537. -/
theorem fermat_doubling_chain_cutoff {p J : ℕ} (hp : 2 ≤ p)
    (hd : 65537 ∣ p + 1)
    (chain : ∀ j ≤ J, (2 ^ j * (p - 1) + 1).Prime) : J < 31 := by
  by_contra! h
  have hprime := chain 31 h
  rw [show (2 : ℕ) ^ 31 = 2147483648 by decide] at hprime
  obtain ⟨b, hb⟩ := hd
  have hdiv : 65537 ∣ 2147483648 * (p - 1) + 1 := by
    refine ⟨2147483648 * b - 65535, ?_⟩
    omega
  have := hprime.eq_one_or_self_of_dvd 65537 hdiv
  omega

/-- A simple supplier has a non-doubling exit among its first thirty-one
possible ancestors provided every simple prime supplies an exit or a successor. -/
theorem fermat_doubling_chain_exit {p : ℕ} (hp : 2 ≤ p) (hd : 65537 ∣ p + 1)
    (Simple Exit : ℕ → Prop) (hstart : Simple p)
    (hprime : ∀ x, Simple x → x.Prime)
    (step : ∀ x, p ≤ x → Simple x → Exit x ∨ Simple (2 * x - 1)) :
    ∃ j < 31, Simple (2 ^ j * (p - 1) + 1) ∧ Exit (2 ^ j * (p - 1) + 1) := by
  by_contra h
  have hchain : ∀ j ≤ 31, Simple (2 ^ j * (p - 1) + 1) := by
    intro j hj
    induction j with
    | zero =>
      simpa only [pow_zero, one_mul, Nat.sub_add_cancel (by omega : 1 ≤ p)] using hstart
    | succ j ih =>
      have hs := ih (by omega)
      have hle : p ≤ 2 ^ j * (p - 1) + 1 := by
        have hm := Nat.mul_le_mul_right (p - 1) (Nat.one_le_pow j 2 (by decide))
        rw [one_mul] at hm
        omega
      rcases step _ hle hs with he | hnext
      · exact False.elim (h ⟨j, by omega, hs, he⟩)
      · rw [pow_succ', Nat.mul_assoc]
        rw [show 2 * (2 ^ j * (p - 1) + 1) - 1 = 2 * (2 ^ j * (p - 1)) + 1 by omega] at hnext
        exact hnext
  exact (Nat.lt_irrefl 31) (fermat_doubling_chain_cutoff hp hd (fun j hj => hprime _ (hchain j hj)))

private theorem simple_one_mod_six {n x : ℕ} (hn : n ≠ 0)
    (bal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h3 : ¬ 3 ^ 2 ∣ n) (h5 : 5 ∣ n) (h5e : n.factorization 5 = 1)
    (hx : x ∈ n.primeFactors) (hxe : n.factorization x = 1) (hbig : 5 < x) :
    x % 6 = 1 := by
  have hxm := Nat.prime_of_mem_primeFactors hx
  have h5m : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hn⟩
  have hsub : ({x, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · simpa only [Finset.mem_singleton.mp hz] using h5m
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
  rw [Finset.prod_pair (by omega : x ≠ 5), hxe, h5e, pow_one, pow_one, bal] at hd
  have hnd : ¬ 3 ∣ 1 + x := by
    intro h
    have hh := (Nat.mul_dvd_mul h (by decide : 3 ∣ 1 + 5)).trans hd
    exact h3 ((by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left hh)
  have hnd' : ¬ 3 ∣ x := fun h => (by omega : 3 ≠ x)
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hxm).mp h)
  have hodd := (hxm.eq_two_or_odd).resolve_left (by omega)
  have hr : x % 3 = 1 := by omega
  have r2 := (Nat.mod_mod_of_dvd x (by decide : 2 ∣ 6)).trans hodd
  have r3 := (Nat.mod_mod_of_dvd x (by decide : 3 ∣ 6)).trans hr
  have bound := Nat.mod_lt x (by decide : 0 < 6)
  generalize x % 6 = k at r2 r3 bound ⊢
  interval_cases k <;> norm_num at *

theorem simple_feeder {n x : ℕ} (hn : n ≠ 0)
    (bal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h3 : ¬ 3 ^ 2 ∣ n) (h5 : 5 ∣ n) (h5e : n.factorization 5 = 1)
    (hx : x ∈ n.primeFactors) (hxe : n.factorization x = 1) (hbig : 65537 < x) :
    x ∣ 2 ^ n.factorization 2 + 1 ∨
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ^ 2 ∣ n ∧ x ∣ q ^ n.factorization q + 1) ∨
    (2 * x - 1 ∈ n.primeFactors ∧ n.factorization (2 * x - 1) = 1) ∨
    ∃ q ∈ n.primeFactors, n.factorization q = 1 ∧ ∃ t : ℕ, 8 ≤ t ∧ q + 1 = t * x := by
  have xp := Nat.prime_of_mem_primeFactors hx
  have hd : x ∣ 2 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hx) _
  rw [← bal] at hd
  obtain ⟨q, hq, hfeed⟩ := (xp.prime.dvd_finsetProd_iff _).mp hd
  rw [Nat.add_comm] at hfeed
  by_cases h2 : q = 2
  · exact Or.inl (h2 ▸ hfeed)
  by_cases hs : q ^ 2 ∣ n
  · exact Or.inr (Or.inl ⟨q, hq, h2, hs, hfeed⟩)
  have qp := Nat.prime_of_mem_primeFactors hq
  have hp := qp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)
  have he : n.factorization q = 1 := by
    have := mt (qp.pow_dvd_iff_le_factorization hn).mpr hs
    omega
  rw [he, pow_one] at hfeed
  have hle := Nat.le_of_dvd (Nat.succ_pos _) hfeed
  have xr := simple_one_mod_six hn bal h3 h5 h5e hx hxe (by omega)
  have qr := simple_one_mod_six hn bal h3 h5 h5e hq he (by omega)
  obtain ⟨t, ht⟩ := hfeed
  have hmod := congrArg (· % 6) ht
  change (q + 1) % 6 = (x * t) % 6 at hmod
  rw [Nat.add_mod, qr, Nat.mul_mod, xr, one_mul, Nat.mod_mod] at hmod
  by_cases ht2 : t = 2
  · subst t
    have eqn : q = 2 * x - 1 := by omega
    exact Or.inr (Or.inr (Or.inl (eqn ▸ And.intro hq he)))
  · exact Or.inr (Or.inr (Or.inr ⟨q, hq, he, t, by omega, ht.trans (Nat.mul_comm _ _)⟩))

/-- Exclude a chain supplied by the power of two. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    (∃ p ∈ S, 65537 < p ∧ p%16384=1 ∧ p ∣ 65537^(n.factorization 65537)+1) →
    A < padicValNat 2 n →
    ∀ p ∈ (n.primeFactors.filter fun p => n.factorization p = 1 ∧ 65537 ∣ p + 1),
    ∀ j < 31,
      let x := 2 ^ j * (p - 1) + 1
      x ∈ n.primeFactors → n.factorization x = 1 →
      x ∣ 2 ^ n.factorization 2 + 1 → ¬ 65537 ^ 64 ∣ p + 1

/-- Exclude a chain supplied by a repeated odd prime. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    (∃ p ∈ S, 65537 < p ∧ p%16384=1 ∧ p ∣ 65537^(n.factorization 65537)+1) →
    A < padicValNat 2 n →
    ∀ p ∈ (n.primeFactors.filter fun p => n.factorization p = 1 ∧ 65537 ∣ p + 1),
    ∀ j < 31,
      let x := 2 ^ j * (p - 1) + 1
      x ∈ n.primeFactors → n.factorization x = 1 →
      (∃ q ∈ S, x ∣ q ^ n.factorization q + 1) → ¬ 65537 ^ 64 ∣ p + 1

/-- Exclude a chain supplied by a simple prime with multiplier at least eight. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    (∃ p ∈ S, 65537 < p ∧ p%16384=1 ∧ p ∣ 65537^(n.factorization 65537)+1) →
    A < padicValNat 2 n →
    ∀ p ∈ (n.primeFactors.filter fun p => n.factorization p = 1 ∧ 65537 ∣ p + 1),
    ∀ j < 31,
      let x := 2 ^ j * (p - 1) + 1
      x ∈ n.primeFactors → n.factorization x = 1 →
      (∃ q ∈ n.primeFactors, n.factorization q = 1 ∧ ∃ t : ℕ, 8 ≤ t ∧ q + 1 = t * x) → ¬ 65537 ^ 64 ∣ p + 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607
    h48 hy hcard h32 hFsq h8192 hcard3 hFsource hmax p hp hbad
  have bounds {T : ℕ} (h : T ≤ max A (max B C)) : T < padicValNat 2 n := lt_of_le_of_lt h hmax
  have seed := hA n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
    h223 h607 h48 hy hcard h32 hFsq h8192 hcard3 hFsource (bounds (le_max_left _ _)) p hp
  have repeatCase := hB n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
    h223 h607 h48 hy hcard h32 hFsq h8192 hcard3 hFsource (bounds ((le_max_left _ _).trans (le_max_right _ _))) p hp
  have simpleCase := hC n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
    h223 h607 h48 hy hcard h32 hFsq h8192 hcard3 hFsource (bounds ((le_max_right _ _).trans (le_max_right _ _))) p hp
  obtain ⟨hpn, hpe, hd⟩ := Finset.mem_filter.mp hp
  have big : 65537 < p := by
    have hb := Nat.le_of_dvd (Nat.succ_pos p) hbad
    have hpow : 65539 ≤ (65537 : ℕ) ^ 64 :=
      (by decide : 65539 ≤ (65537 : ℕ) ^ 2).trans
        (Nat.pow_le_pow_right (by decide) (by decide : 2 ≤ 64))
    exact Nat.le_of_succ_le_succ (hpow.trans hb)
  have small {q : ℕ} (hq : q.Prime) (hne : q ≠ 2) (hlt : q < 128) : ¬ q ^ 2 ∣ n :=
    fun sq => (not_le_of_gt hlt) (hl q ((hS q).mpr ⟨hq, hne, sq⟩)).1
  have h5p : Nat.Prime 5 := by decide
  have h5e : n.factorization 5 = 1 := by
    have lo := h5p.factorization_pos_of_dvd hn.2.ne' h5
    have hi := mt (h5p.pow_dvd_iff_le_factorization hn.2.ne').mpr (small h5p (by decide) (by decide))
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hi)) lo
  let simple (x : ℕ) := x ∈ n.primeFactors ∧ n.factorization x = 1
  let exitAt (x : ℕ) := x ∣ 2 ^ n.factorization 2 + 1 ∨
    (∃ q ∈ S, x ∣ q ^ n.factorization q + 1) ∨
    ∃ q ∈ n.primeFactors, n.factorization q = 1 ∧ ∃ t : ℕ, 8 ≤ t ∧ q + 1 = t * x
  have step (x : ℕ) (hx : p ≤ x) (hs : simple x) : exitAt x ∨ simple (2 * x - 1) := by
    rcases simple_feeder hn.2.ne' (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
      (small (by decide) (by decide) (by decide)) h5 h5e hs.1 hs.2 (big.trans_le hx)
      with h | ⟨q, hq, hne, hsq, hdiv⟩ | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl ⟨q, (hS q).mpr ⟨Nat.prime_of_mem_primeFactors hq, hne, hsq⟩, hdiv⟩))
    · exact Or.inr h
    · exact Or.inl (Or.inr (Or.inr h))
  obtain ⟨j, hj, hs, hexit⟩ := fermat_doubling_chain_exit (Nat.prime_of_mem_primeFactors hpn).two_le hd simple exitAt
    ⟨hpn, hpe⟩ (fun _ hx => Nat.prime_of_mem_primeFactors hx.1) step
  rcases hexit with h | h | h
  · exact seed j hj hs.1 hs.2 h hbad
  · exact repeatCase j hj hs.1 hs.2 h hbad
  · exact simpleCase j hj hs.1 hs.2 h hbad

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H2_R1_H2_R1
