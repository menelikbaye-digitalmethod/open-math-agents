import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R5 of Erdős problem 396
-- Credit: @Hankyone
-- Reused, with thanks: the square sieve (congruence_count, telescoping_count, square_sieve,
-- prime_sq_not_dvd_descFactorial and the last step of the assembly) is from the merged reduction
-- Erdos396.erdos_396.R2 by @ChristFollower873461, and the treatment of the primes up to B is the
-- merged proof of Erdos396.erdos_396.R2.H1 by @SulkBash.

/-!
# Erdős 396: the square sieve sharpened by a digit sieve

The problem asks whether for every `k` there is an `n` such that `n (n - 1) ⋯ (n - k)` divides
the central binomial coefficient `C(2n, n)`.

Reduction `R2` (the square sieve of @ChristFollower873461) works on a progression
`n = M * (t + 1) - 1` on which the primes up to a cutoff `B` are harmless, and asks for more than
`(k + 1) * (T / B + sqrt (M * T) + 1)` parameters `t < T` at which every prime `p > B` dividing
`n (n - 1) ⋯ (n - k)` divides `C(2n, n)`. Here that requirement is cut down to the large primes.

A prime `p > k` dividing `n - i` (`i ≤ k`) fails to divide `C(2n, n)` only if no base-`p` digit of
`n` reaches `p / 2` (Kummer). The lowest digit is `i`; ask this of the next `R` digits. Then
`n mod p ^ (R + 1)` lies in a box of at most `((p + 1) / 2) ^ R` residues, and since `p ∤ M` each
residue is hit by at most `T / p ^ (R + 1) + 1` parameters `t < T`. So a small prime, which has
many digits, fails on a proportion about `2 ^ (-R) / p` of the parameters, and the number of
digits `R = R p` may be chosen prime by prime.

* `H1` (a lemma, Kummer plus equidistribution of the progression modulo `p ^ (R + 1)`): for one
  prime `p ∤ M` and one shift `i < p`, the parameters `t < T` with `p ∣ n - i` and
  `p ∤ C(2n, n)` number at most `T / p ^ (R + 1) + 1` times the size of the digit box.
* `H2` (a lemma, counting digit strings): the digit box has at most `((p + 1) / 2) ^ R` elements.
* `H3` (the remaining core): on every such progression, a set `G` of parameters `t < T` at which
  every prime `p > Y` dividing `n (n - 1) ⋯ (n - k)` divides `C(2n, n)`, for a cutoff `Y` of one's
  choice, larger than the square-sieve loss plus the digit-sieve loss
  `(k + 1) * ∑_{B < p ≤ Y} (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ (R p)`.

With `R p` about `log T / log p - 1` the loss of the band `p ≤ T ^ (1 / (r + 1))` is of order
`T / 2 ^ r`, so the core concerns only primes that are a fixed power of `T`, each with a bounded
number of base-`p` digits: no small prime, no prime power, and no prime below `Y` is left.
-/

namespace OMA.R_Erdos396_erdos_396_R5

open Finset

/-- One prime, one shift: the parameters where `p` divides `n - i` but not `C(2n, n)` are confined
to the residues of a digit box modulo `p ^ (R + 1)`, each hit at most `T / p ^ (R + 1) + 1`
times. -/
def H1 : Prop :=
  ∀ M T p R i : ℕ, p.Prime → ¬ p ∣ M → i < p → i < M →
    ((range T).filter fun t =>
        p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom).card ≤
      (T / p ^ (R + 1) + 1) *
        ((range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).card

/-- The digit box: residues modulo `p ^ (R + 1)` with last digit `i` and the next `R` digits all
below `p / 2`. It has at most `((p + 1) / 2) ^ R` elements. -/
def H2 : Prop :=
  ∀ p R i : ℕ, p.Prime →
    ((range (p ^ (R + 1))).filter fun c =>
        c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).card ≤ ((p + 1) / 2) ^ R

/-- The core, on the explicit progression `n = (B !) ^ ((k + 1) ^ 2) * (t + 1) - 1`: a set `G` of
parameters at which every prime `p > Y` dividing `n (n - 1) ⋯ (n - k)` divides `C(2n, n)`, larger
than the square-sieve loss plus the digit-sieve loss of the primes `B < p ≤ Y`. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧
    ∃ T Y : ℕ, ∃ R : ℕ → ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (B.factorial ^ ((k + 1) ^ 2) * T) + 1) +
          (k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
            (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → Y < p →
        let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
        p ∣ n.descFactorial (k + 1) → p ∣ n.centralBinom

/-! ### The square sieve of reduction R2 (by @ChristFollower873461) -/

/-- One congruence can hit at most once in each full block of length q. -/
theorem congruence_count (M T q i : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M*(t+1) ≡ i [MOD q])).card ≤ T/q + 1 := by
  classical
  rw [← card_range (T/q + 1)]
  apply card_le_card_of_injOn (fun t => t/q)
  · intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have he := ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' 1 he
    have ht' := Nat.mod_add_div t q
    have hu' := Nat.mod_add_div u q
    change t/q = u/q at heq
    rw [heq, hmod] at ht'
    omega

theorem telescoping_count (T B L : ℕ) (hB : 0 < B) :
    (∑ j ∈ range L, (T / (B+j+1)^2 + 1)) + T/(B+L) ≤ T/B + L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    let d := B+L+1
    have hd : 0 < d := by dsimp [d]; omega
    have hc : T/d^2*d ≤ T/d := (Nat.le_div_iff_mul_le hd).2 (by
      rw [Nat.mul_assoc, ← sq]; exact Nat.div_mul_le_self _ _)
    have hp : 0 < B+L := by omega
    have ht : T/d^2 + T/d ≤ T/(B+L) := (Nat.le_div_iff_mul_le hp).2 (by
      have hdiv := Nat.div_mul_le_self T d
      change T / d * d ≤ T at hdiv
      calc
        _ = T/d^2*(B+L) + T/d*(B+L) := Nat.add_mul _ _ _
        _ ≤ T/d + T/d*(B+L) := Nat.add_le_add_right
          ((Nat.mul_le_mul_left _ (by dsimp [d]; omega : B+L ≤ d)).trans hc) _
        _ = T/d*d := by change _ = T/d*(B+L+1); ring
        _ ≤ T := hdiv)
    change (∑ j ∈ range L, (T / (B+j+1)^2 + 1)) + (T/d^2 + 1) + T/d ≤ T/B + (L+1)
    omega

/-- Finite union bound over the large prime square divisors of the window. -/
theorem square_sieve {M T B k : ℕ} (hk : k < B) (hM : k + 1 < M)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) :
    ∃ bad : Finset ℕ, bad.card ≤ (k+1)*(T/B + Nat.sqrt (M*T) + 1) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p^2 ∣ M*(t+1)-1-i → t ∈ bad := by
  classical
  let L := Nat.sqrt (M*T) + 1
  let hit (i j : ℕ) : Finset ℕ :=
    if (B+j+1).Prime then
      (range T).filter (fun t => M*(t+1) ≡ i+1 [MOD (B+j+1)^2])
    else ∅
  let bad := (range (k+1)).biUnion (fun i => (range L).biUnion (hit i))
  refine ⟨bad, ?_, ?_⟩
  · have bound (i j : ℕ) : (hit i j).card ≤ T/(B+j+1)^2 + 1 := by
      dsimp [hit]; split
      · rename_i hp
        apply congruence_count
        apply Nat.Coprime.pow_left
        apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
        intro hd
        have := hsm _ hp hd
        omega
      · simp
    have bnd (i : ℕ) : ((range L).biUnion (hit i)).card ≤ T/B + L := by
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun j _ => bound i j)).trans
      exact (Nat.le_add_right _ _).trans (telescoping_count T B L (by omega))
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun i _ => bnd i)).trans (by simp [L, Nat.add_assoc])
  · intro t ht i hi p hp hpB hsq
    have hm : M ≤ M*(t+1) := Nat.le_mul_of_pos_right M (by omega)
    have htM : M*(t+1) ≤ M*T := Nat.mul_le_mul_left M ht
    have hterm : 0 < M*(t+1)-1-i := by omega
    have hcut : p ≤ Nat.sqrt (M*T) := Nat.le_sqrt'.mpr ((Nat.le_of_dvd hterm hsq).trans (by omega))
    let j := p-(B+1)
    have hj : B+j+1 = p := by dsimp [j]; omega
    have hjL : j < L := by dsimp [j,L]; omega
    apply mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
    apply mem_biUnion.mpr ⟨j, mem_range.mpr hjL, ?_⟩
    dsimp [hit]; rw [hj, if_pos hp]
    apply mem_filter.mpr ⟨mem_range.mpr ht, ?_⟩
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    convert hsq using 1; omega

lemma prime_sq_not_dvd_descFactorial {n k p : ℕ}
    (hp : p.Prime) (hkn : k < n) (hkp : k < p)
    (hsq : ∀ i ≤ k, ¬ p ^ 2 ∣ n - i) :
    ¬ p ^ 2 ∣ n.descFactorial (k + 1) := by
  have factor : ∀ m : ℕ, p ∣ n.descFactorial m → ∃ i < m, p ∣ n - i := by
    intro m
    induction m with
    | zero =>
      intro hd
      exact (hp.not_dvd_one (by simpa [Nat.descFactorial] using hd)).elim
    | succ m ih =>
      intro hd
      rw [Nat.descFactorial_succ] at hd
      rcases hp.dvd_mul.mp hd with hlast | hprev
      · exact ⟨m, Nat.lt_succ_self m, hlast⟩
      · obtain ⟨i, hi, hdvd⟩ := ih hprev
        exact ⟨i, by omega, hdvd⟩
  induction k with
  | zero =>
    simpa [Nat.descFactorial] using hsq 0 (by omega)
  | succ k ih =>
    intro hd
    rw [Nat.descFactorial_succ] at hd
    by_cases hlast : p ∣ n - (k + 1)
    · have hprev : ¬ p ∣ n.descFactorial (k + 1) := by
        intro h
        obtain ⟨i, hi, hdiv⟩ := factor (k + 1) h
        have heq : (n - i) - (n - (k + 1)) = k + 1 - i := by omega
        have hgap : p ∣ k + 1 - i := heq ▸ Nat.dvd_sub hdiv hlast
        have hle := Nat.le_of_dvd (show 0 < k + 1 - i by omega) hgap
        omega
      have hc := (hp.coprime_iff_not_dvd.mpr hprev).pow_left 2
      exact hsq (k + 1) (by omega) (hc.dvd_of_dvd_mul_right hd)
    · have hc := (hp.coprime_iff_not_dvd.mpr hlast).pow_left 2
      exact ih (by omega) (by omega) (fun i hi => hsq i (by omega))
        (hc.dvd_of_dvd_mul_left hd)

/-- The last step of R2: enough endpoints passing the radical test give a witness. -/
theorem square_step {k B M T : ℕ} {G : Finset ℕ} (hkB : k < B) (hM : k + 1 < M)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B)
    (hs : ∀ t p : ℕ, p.Prime → p ≤ B →
      ((M * (t + 1) - 1).descFactorial (k + 1)).factorization p ≤
        (M * (t + 1) - 1).centralBinom.factorization p)
    (hGT : G ⊆ range T) (hsize : (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card)
    (hgood : ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p →
        p ∣ (M * (t + 1) - 1).descFactorial (k + 1) → p ∣ (M * (t + 1) - 1).centralBinom) :
    ∃ n : ℕ, Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n := by
  classical
  obtain ⟨bad, hcard, hbad⟩ := square_sieve (T := T) hkB hM hsm
  have hnsub : ¬ G ⊆ bad := fun h => (hcard.trans_lt hsize).not_ge (card_le_card h)
  obtain ⟨t, ht, hnot⟩ := Finset.not_subset.mp hnsub
  let n := M*(t+1)-1
  have hkn : k < n := by
    have := Nat.le_mul_of_pos_right M (by omega : 0 < t+1)
    dsimp [n]; omega
  have hn0 : n.descFactorial (k+1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  refine ⟨n, (Nat.factorization_le_iff_dvd hn0 (Nat.centralBinom_pos n).ne').mp ?_⟩
  intro p
  by_cases hp : p.Prime
  · by_cases hpB : p ≤ B
    · exact hs t p hp hpB
    · by_cases hpd : p ∣ n.descFactorial (k+1)
      · have hp2 := prime_sq_not_dvd_descFactorial hp hkn (by omega : k < p)
          (fun i hi hd => hnot (hbad t (mem_range.mp (hGT ht)) i hi p hp (by omega) hd))
        have hv : (n.descFactorial (k+1)).factorization p < 2 :=
          Nat.lt_of_not_ge (fun hh => hp2 ((hp.pow_dvd_iff_le_factorization hn0).mpr hh))
        have hc := hp.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne'
          (hgood t ht p hp (by omega) hpd)
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
        exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ### The primes up to `B` (proof of R2.H1 by @SulkBash) -/

/-- If `p ^ (k+1) ∣ n + 1`, then each factor `n - m` (`m ≤ k`) has valuation at most `k`. -/
lemma val_le_of_pow_dvd_succ {p k n : ℕ} (hp : p.Prime) (hE : p ^ (k+1) ∣ n + 1) :
    ∀ m ≤ k, m ≤ n → (n - m).factorization p ≤ k := by
  intro m hm hmn
  have h2 : k + 1 < 2 ^ (k+1) := Nat.lt_two_pow_self
  have h3 : 2 ^ (k+1) ≤ p ^ (k+1) := Nat.pow_le_pow_left hp.two_le _
  by_contra h
  have h' : k + 1 ≤ (n - m).factorization p := by omega
  have hpos : n - m ≠ 0 := by
    intro h0
    have hnm : n = m := by omega
    subst hnm
    have h1 : p ^ (k+1) ≤ n + 1 := Nat.le_of_dvd (by omega) hE
    omega
  have hd : p ^ (k+1) ∣ n - m := (hp.pow_dvd_iff_le_factorization hpos).mpr h'
  have hsub : p ^ (k+1) ∣ (n + 1) - (n - m) := Nat.dvd_sub hE hd
  have heq : (n + 1) - (n - m) = m + 1 := by omega
  rw [heq] at hsub
  have h1 : p ^ (k+1) ≤ m + 1 := Nat.le_of_dvd (by omega) hsub
  omega

/-- Summing over the factors: the valuation of `n.descFactorial m` is at most `m * k`. -/
lemma descFactorial_val_le {p k n : ℕ} (hp : p.Prime) (hE : p ^ (k+1) ∣ n + 1)
    (hkn : k + 1 ≤ n) : ∀ m ≤ k + 1, (n.descFactorial m).factorization p ≤ m * k := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hne1 : n - m ≠ 0 := by omega
    have hne2 : n.descFactorial m ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    rw [Nat.descFactorial_succ, Nat.factorization_mul hne1 hne2, Finsupp.add_apply]
    have h1 := val_le_of_pow_dvd_succ hp hE m (by omega) (by omega)
    have h2 := ih (by omega)
    nlinarith

/-- On the progression of modulus `(B !) ^ ((k + 1) ^ 2)` the primes up to `B` are harmless. -/
theorem small_primes (k B : ℕ) (hB : 2 ≤ B) :
    k + 1 < B.factorial ^ ((k + 1) ^ 2) ∧
    (∀ p : ℕ, p.Prime → p ∣ B.factorial ^ ((k + 1) ^ 2) → p ≤ B) ∧
    ∀ t p : ℕ, p.Prime → p ≤ B →
      ((B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1).descFactorial (k + 1)).factorization p ≤
        (B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1).centralBinom.factorization p := by
  have hF : 2 ≤ B.factorial := le_trans hB (Nat.self_le_factorial B)
  have hMgt : k + 1 < B.factorial ^ ((k+1)^2) :=
    calc k + 1 < 2 ^ (k+1) := Nat.lt_two_pow_self
      _ ≤ 2 ^ ((k+1)^2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      _ ≤ B.factorial ^ ((k+1)^2) := Nat.pow_le_pow_left hF _
  refine ⟨hMgt, ?_, ?_⟩
  · intro p hp hpM
    exact (Nat.Prime.dvd_factorial hp).mp (hp.dvd_of_dvd_pow hpM)
  · intro t p hp hpB
    set M := B.factorial ^ ((k+1)^2) with hM
    have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
    set n := M * (t + 1) - 1 with hn
    have hn1 : n + 1 = M * (t + 1) := by omega
    have hkn : k + 1 ≤ n := by omega
    have hpF : p ∣ B.factorial := (Nat.Prime.dvd_factorial hp).mpr hpB
    have hpE : p ^ ((k+1)^2) ∣ n + 1 := by
      rw [hn1, hM]
      exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hpF _) _
    have hcb : (k+1)^2 ≤ n.centralBinom.factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
        (hpE.trans (Nat.succ_dvd_centralBinom n))
    have hE : p ^ (k+1) ∣ n + 1 := (pow_dvd_pow p (by nlinarith)).trans hpE
    have hd := descFactorial_val_le hp hE hkn (k+1) le_rfl
    nlinarith

/-! ### The digit sieve -/

/-- A prime dividing `n (n - 1) ⋯ (n - k)` divides one of the factors. -/
lemma exists_shift_dvd {n k p : ℕ} (hp : p.Prime) (hdvd : p ∣ n.descFactorial (k + 1)) :
    ∃ i ≤ k, p ∣ n - i := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    simpa [Nat.descFactorial] using hdvd
  | succ k ih =>
    rw [Nat.descFactorial_succ] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨k + 1, le_rfl, h⟩
    · obtain ⟨i, hi, hd⟩ := ih h
      exact ⟨i, by omega, hd⟩

/-- The digit sieve: the primes in `(B, Y]` are removed at the stated cost. -/
theorem digit_step (h1 : H1) (h2 : H2) {k B M T Y : ℕ} {R : ℕ → ℕ} {G : Finset ℕ}
    (hkB : k < B) (hM : k + 1 < M) (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B)
    (hGT : G ⊆ range T)
    (hsize : (k + 1) * (T / B + Nat.sqrt (M * T) + 1) +
        (k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
          (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p < G.card)
    (hgood : ∀ t ∈ G, ∀ p : ℕ, p.Prime → Y < p →
      p ∣ (M * (t + 1) - 1).descFactorial (k + 1) → p ∣ (M * (t + 1) - 1).centralBinom) :
    ∃ G' : Finset ℕ, G' ⊆ range T ∧ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G'.card ∧
      ∀ t ∈ G', ∀ p : ℕ, p.Prime → B < p →
        p ∣ (M * (t + 1) - 1).descFactorial (k + 1) → p ∣ (M * (t + 1) - 1).centralBinom := by
  have hone : ∀ i ∈ range (k + 1), ∀ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
      ((range T).filter fun t =>
        p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom).card ≤
      (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p := by
    intro i hi p hp
    have hpP : p.Prime := (mem_filter.mp hp).2
    have hpB : B < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hi' : i < k + 1 := mem_range.mp hi
    have hpM : ¬ p ∣ M := fun hd => by
      have := hsm p hpP hd
      omega
    exact (h1 M T p (R p) i hpP hpM (by omega) (by omega)).trans
      (Nat.mul_le_mul_left _ (h2 p (R p) i hpP))
  have hbad : ((range (k + 1)).biUnion fun i =>
      ((Finset.Ioc B Y).filter Nat.Prime).biUnion fun p => (range T).filter fun t =>
        p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom).card ≤
      (k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
        (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum fun i hi => card_biUnion_le.trans (sum_le_sum (hone i hi))).trans ?_
    rw [sum_const, card_range, smul_eq_mul]
  refine ⟨G \ ((range (k + 1)).biUnion fun i =>
      ((Finset.Ioc B Y).filter Nat.Prime).biUnion fun p => (range T).filter fun t =>
        p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom),
    sdiff_subset.trans hGT, ?_, ?_⟩
  · have hsd := le_card_sdiff ((range (k + 1)).biUnion fun i =>
      ((Finset.Ioc B Y).filter Nat.Prime).biUnion fun p => (range T).filter fun t =>
        p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom) G
    omega
  · intro t ht p hp hBp hdvd
    obtain ⟨htG, htbad⟩ := mem_sdiff.mp ht
    by_cases hY : Y < p
    · exact hgood t htG p hp hY hdvd
    · by_contra hnd
      obtain ⟨i, hi, hd⟩ := exists_shift_dvd hp hdvd
      apply htbad
      refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_biUnion.mpr ⟨p, ?_, ?_⟩⟩
      · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hBp, by omega⟩, hp⟩
      · exact mem_filter.mpr ⟨hGT htG, hd, hnd⟩

theorem main : H1 → H2 → H3 → type_of% @Erdos396.erdos_396 := by
  intro h1 h2 h3 k
  obtain ⟨B, hB2, hkB, T, Y, R, G, hGT, hsize, hgood⟩ := h3 k
  obtain ⟨hM, hsm, hs⟩ := small_primes k B hB2
  obtain ⟨G', hG'T, hsize', hgood'⟩ := digit_step h1 h2 hkB hM hsm hGT hsize hgood
  exact square_step hkB hM hsm hs hG'T hsize' hgood'

end OMA.R_Erdos396_erdos_396_R5

