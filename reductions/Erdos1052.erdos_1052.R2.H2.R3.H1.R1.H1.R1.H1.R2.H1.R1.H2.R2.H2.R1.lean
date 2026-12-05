import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2

/-!
# The clean fork of the full descent: one more generation of halves

This is H2 of the full-descent reduction R2: the first half h = 2^k·o + 1 missing from S is
composite and squarefree, its primes p are large primes of S that do not divide 2^a + 1, and
the links 2^e·o + 1 for k < e ≤ s + 29 are primes of S. Each fork prime p is fed only by
r = 2^(k+1)·o + 1, since v_p(c·∏S) = 1. Go one generation lower, to ordCompl₂(1 + p).

Proved here:
* Order bound (`fork_order`): 2 has order > s + 29 - k modulo every fork prime p. If
  p ∣ 2^n - 1 with 1 ≤ n ≤ s + 29 - k, then p divides 2^n·h - (2^n - 1) = 2^(k+n)·o + 1,
  a prime of S larger than h ≥ p.
* Exceptional: some fork prime lies in the budget set B of the parent R2
  (`exceptional_parents`). Two seeds never share such a p: p ∤ c, so `demand_budget` lets p
  divide the odd half of only one prime of S, hence both seeds have the same parent r; and two
  seeds above the same r with different heights are impossible, since the lower one would be
  the odd half of the next link of the higher one's chain and, dividing 2^a + 1, would be
  counted twice in the balance (`half_support`). So there are at most |B| of them.
* Otherwise every fork prime has a clean half: squarefree, with large primes of S that do not
  divide 2^a + 1 (`half_support`).

Left open:
* H1: every fork prime has a prime half (each branch of the fork goes on as a chain).
* H2: some fork prime is a Mersenne prime 2^j - 1 with j > s + 29 - k (a Mersenne leaf).
* H3: some fork prime has a half that is composite (a second fork).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2

/-- Every fork prime has a prime clean half: each branch of the fork continues as a chain. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ a.factorization 2 - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            (∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∀ p ∈ (2^k*o+1).primeFactors, (ordCompl[2] (1+p)).Prime)).card ≤ K

/-- Some fork prime is a Mersenne prime 2^j - 1, with j > s + 29 - k: a Mersenne leaf. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ a.factorization 2 - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            (∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∃ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ s+29-k < j)).card ≤ K

/-- Some fork prime has a composite clean half: a second fork. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ a.factorization 2 - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            (∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∃ p ∈ (2^k*o+1).primeFactors, ¬ (ordCompl[2] (1+p)).Prime ∧ ordCompl[2] (1+p) ≠ 1)).card ≤ K

/-- 2 has order larger than s + 29 - k modulo every prime factor of the fork half. -/
theorem fork_order {S : Finset ℕ} {k o s p n : ℕ} (hS : ∀ q ∈ S, q.Prime) (opos : 0 < o)
    (above : ∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) (hp : p ∈ (2^k*o+1).primeFactors)
    (n1 : 1 ≤ n) (ns : n ≤ s+29-k) : ¬ p ∣ 2^n-1 := by
  intro hd
  have ws := above (k+n) (by omega) (by omega)
  have pp := Nat.prime_of_mem_primeFactors hp
  have ph := Nat.dvd_of_mem_primeFactors hp
  have hN : 1 ≤ 2^n := Nat.one_le_two_pow
  have eq : 2^n*(2^k*o+1) = (2^(k+n)*o+1) + (2^n-1) := by
    rw [pow_add]
    zify [hN]
    ring
  have pw : p ∣ 2^(k+n)*o+1 := by
    have := Dvd.dvd.mul_left ph (2^n)
    rw [eq] at this
    exact (Nat.dvd_add_left hd).mp this
  have peq := (Nat.prime_dvd_prime_iff_eq pp (hS _ ws)).mp pw
  have ple := Nat.le_of_dvd (by positivity) ph
  have lt : 2^k*o < 2^(k+n)*o :=
    Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by norm_num) (by omega)) opos
  omega

theorem mersenne_of_half {p : ℕ} (h : ordCompl[2] (1+p) = 1) :
    1 + p = 2^((1+p).factorization 2) := by
  have := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  rw [h, mul_one] at this
  exact this.symm

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2.H2 := by
  classical
  intro h1 h2 h3 c hc hpow
  obtain ⟨M₁, K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨M₂, K₂, hK₂⟩ := h2 c hc hpow
  obtain ⟨M₃, K₃, hK₃⟩ := h3 c hc hpow
  let M := max M₁ (max M₂ M₃)
  let Z := max c M
  let budget := ∑ p ∈ Finset.range (Z+1), (c.factorization p+1)
  refine ⟨M, budget + (K₁ + (K₂ + K₃)), ?_⟩
  intro a S
  dsimp only
  intro ha ht card box hp bal
  specialize hK₁ a S ha ht card box hp bal
  specialize hK₂ a S ha ht card box hp bal
  specialize hK₃ a S ha ht card box hp bal
  set t := a.factorization 2 with ht_def
  let F := 2^(2^t)+1
  let A₁ := S.filter (fun q => q ∣ F ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₁) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M₁ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            (∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M₁ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∀ p ∈ (2^k*o+1).primeFactors, (ordCompl[2] (1+p)).Prime)
  let A₂ := S.filter (fun q => q ∣ F ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₂) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M₂ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            (∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M₂ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∃ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ s+29-k < j)
  let A₃ := S.filter (fun q => q ∣ F ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₃) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M₃ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            (∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M₃ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∃ p ∈ (2^k*o+1).primeFactors, ¬ (ordCompl[2] (1+p)).Prime ∧ ordCompl[2] (1+p) ≠ 1)
  change A₁.card ≤ K₁ at hK₁
  change A₂.card ≤ K₂ at hK₂
  change A₃.card ≤ K₃ at hK₃
  have pc : c ≤ Z := le_max_left ..
  have b1 : M₁ ≤ M := le_max_left ..
  have b2 : M₂ ≤ M := (le_max_left M₂ M₃).trans (le_max_right ..)
  have b3 : M₃ ≤ M := (le_max_right M₂ M₃).trans (le_max_right ..)
  have z1 : max c M₁ ≤ Z := max_le pc (b1.trans (le_max_right ..))
  have z2 : max c M₂ ≤ Z := max_le pc (b2.trans (le_max_right ..))
  have z3 : max c M₃ ≤ Z := max_le pc (b3.trans (le_max_right ..))
  have m1 : max 29 (max c M₁) ≤ max 29 (max c M) := max_le_max_left 29 (max_le_max_left c b1)
  have m2 : max 29 (max c M₂) ≤ max 29 (max c M) := max_le_max_left 29 (max_le_max_left c b2)
  have m3 : max 29 (max c M₃) ≤ max 29 (max c M) := max_le_max_left 29 (max_le_max_left c b3)
  have prime (q) (h : q ∈ S) := (hp q h).1
  have odd (q) (h : q ∈ S) : q ≠ 2 := by
    rintro rfl
    exact (hp _ h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  let d := fun r : ℕ => ordCompl[2] (1+r)
  let core := ordCompl[2] (∏ p ∈ c.primeFactors, (1+p^c.factorization p))
  have ledger := odd_balance_eq (by omega : 0 < a) hc (fun p h => ⟨prime p h, odd p h⟩) bal
  change (2^a+1)*core*(∏ r ∈ S, d r) = c * ∏ p ∈ S, p at ledger
  have div : (∏ r ∈ S, d r) ∣ c * ∏ p ∈ S, p := ledger ▸ dvd_mul_left _ _
  have pos (r : ℕ) (_ : r ∈ S) : d r ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+r ≠ 0)).ne'
  have separate (w : ℕ) (hw : w ∈ S) : (2^a+1) * d w ∣ c * ∏ p ∈ S, p := by
    rw [← ledger, mul_assoc]
    exact Nat.mul_dvd_mul_left _ ((Finset.dvd_prod_of_mem d hw).trans (dvd_mul_left _ _))
  have Fdvd : F ∣ 2^a+1 := fermat_dvd_pow (by omega)
  obtain ⟨B, hB, hclean⟩ := exceptional_parents Z hc.pos.ne' prime pos div
  let rel := fun (q p : ℕ) => ∃ r i : ℕ, r ∈ S ∧ p ∣ d r ∧ p.Prime ∧ Z < p ∧
    q = 2^i*(r-1)+1 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ i → 2^j*(r-1)+1 ∈ S
  let X := S.filter (fun q => q ∣ 2^a+1 ∧ Z < q ∧ ∃ p ∈ B, rel q p)
  -- two seeds above the same parent r are equal
  have lower (x r i j : ℕ) (hx : x ∈ X) (hxi : x = 2^i*(r-1)+1)
      (hyj : ∀ l : ℕ, 1 ≤ l → l ≤ j → 2^l*(r-1)+1 ∈ S) (lt : i < j) : False := by
    obtain ⟨xs, xd, xz, -⟩ := Finset.mem_filter.mp hx
    have ws := hyj (i+1) (by omega) (by omega)
    have xo : Odd (2^i*(r-1)+1) := hxi ▸ (prime x xs).odd_of_ne_two (odd x xs)
    have hdw : d (2^(i+1)*(r-1)+1) = x := (odd_half xo).trans hxi.symm
    have sep := separate _ ws
    rw [hdw] at sep
    have big : ∀ p ∈ x.primeFactors, c ≤ Z ∧ Z < p := by
      intro p hp'
      rw [(prime x xs).primeFactors, Finset.mem_singleton] at hp'
      exact ⟨pc, hp' ▸ xz⟩
    have := (half_support (seed := 2^a+1) (h := x) hc.pos.ne' (by positivity)
      (prime x xs).ne_zero prime sep big).2 x
      (Nat.mem_primeFactors.mpr ⟨prime x xs, dvd_refl _, (prime x xs).ne_zero⟩)
    exact this.2.2 xd
  have hX : X.card ≤ B.card := by
    apply Finset.card_le_card_of_forall_subsingleton rel
    · intro q hq
      obtain ⟨-, -, -, p, pB, hr⟩ := Finset.mem_filter.mp hq
      exact ⟨p, pB, hr⟩
    · intro p _ x hx y hy
      obtain ⟨hxX, r₁, i, s1, d1, pp, pz, hxi, hxc⟩ := hx
      obtain ⟨hyX, r₂, j, s2, d2, -, -, hyj, hyc⟩ := hy
      have nc : ¬ p ∣ c := fun h => by
        have := Nat.le_of_dvd hc.pos h
        omega
      have one := demand_budget hc.pos.ne' prime pos div pp
      rw [Nat.factorization_eq_zero_of_not_dvd nc] at one
      have le1 : (S.filter (fun r => p ∣ d r)).card ≤ 1 := by
        split at one <;> omega
      have eq : r₁ = r₂ := Finset.card_le_one.mp le1 _ (Finset.mem_filter.mpr ⟨s1, d1⟩) _
        (Finset.mem_filter.mpr ⟨s2, d2⟩)
      subst eq
      rcases lt_trichotomy i j with h | h | h
      · exact (lower x r₁ i j hxX hxi hyc h).elim
      · rw [hxi, hyj, h]
      · exact (lower y r₁ j i hyX hyj hxc h).elim
  have incl : S.filter (fun q => q ∣ F ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          ∀ p ∈ (2^k*o+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1)
        ⊆ X ∪ (A₁ ∪ (A₂ ∪ A₃)) := by
    intro q qh
    obtain ⟨qs, qf, s, o, k, oodd, qo, hs, hlt, six, k1, ks, above, np, sf, fork⟩ :=
      Finset.mem_filter.mp qh
    have rs := above (k+1) (by omega) (by omega)
    have kodd : Odd (2^k*o+1) := by
      apply Even.add_one
      exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right o
    have half : d (2^(k+1)*o+1) = 2^k*o+1 := odd_half kodd
    by_cases ex : ∃ p ∈ (2^k*o+1).primeFactors, p ∈ B
    · apply Finset.mem_union_left
      obtain ⟨p, pf, pB⟩ := ex
      refine Finset.mem_filter.mpr ⟨qs, qf.trans Fdvd, ?_, p, pB, 2^(k+1)*o+1, s+28-k, rs,
        ?_, Nat.prime_of_mem_primeFactors pf, (fork p pf).1, ?_, ?_⟩
      · have : 2^s*o ≤ 2^(s+29)*o :=
          Nat.mul_le_mul_right o (Nat.pow_le_pow_right (by norm_num) (by omega))
        have : Z ≤ max 29 (max c M) := le_max_right ..
        omega
      · show p ∣ d (2^(k+1)*o+1)
        rw [half]
        exact Nat.dvd_of_mem_primeFactors pf
      · rw [qo, Nat.add_sub_cancel, ← mul_assoc, ← pow_add]
        congr 3
        omega
      · intro j j1 ji
        rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_add]
        exact above _ (by omega) (by omega)
    apply Finset.mem_union_right
    push_neg at ex
    have clean (p : ℕ) (pf : p ∈ (2^k*o+1).primeFactors) :
        Squarefree (d p) ∧ ∀ r ∈ (d p).primeFactors, Z < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1 := by
      have ps := (fork p pf).2.1
      exact half_support (seed := 2^a+1) (h := d p) hc.pos.ne' (by positivity) (pos p ps) prime
        (separate p ps) (fun r hr => ⟨pc, hclean p ps (ex p pf) r hr⟩)
    have ord (p : ℕ) (pf : p ∈ (2^k*o+1).primeFactors) :
        ∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1 :=
      fun n n1 ns => fork_order prime oodd.pos above pf n1 ns
    by_cases allp : ∀ p ∈ (2^k*o+1).primeFactors, (ordCompl[2] (1+p)).Prime
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m1.trans_lt hlt, six, k1, ks,
        above, np, sf,
        fun p pf => ⟨z1.trans_lt (fork p pf).1, (fork p pf).2.1, (fork p pf).2.2, ord p pf,
          (clean p pf).1,
          fun r hr => ⟨z1.trans_lt ((clean p pf).2 r hr).1, ((clean p pf).2 r hr).2⟩⟩, allp⟩
    apply Finset.mem_union_right
    push_neg at allp
    obtain ⟨p, pf, npr⟩ := allp
    by_cases one : ordCompl[2] (1+p) = 1
    · apply Finset.mem_union_left
      have e := mersenne_of_half one
      have mers : s+29-k < (1+p).factorization 2 := by
        by_contra hj
        push_neg at hj
        have j1 : 1 ≤ (1+p).factorization 2 := by
          rcases Nat.eq_zero_or_pos ((1+p).factorization 2) with h0 | h0
          · rw [h0, pow_zero] at e
            have := (Nat.prime_of_mem_primeFactors pf).two_le
            omega
          · exact h0
        apply ord p pf _ j1 hj
        rw [← e, Nat.add_sub_cancel_left]
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m2.trans_lt hlt, six, k1, ks,
        above, np, sf,
        fun p pf => ⟨z2.trans_lt (fork p pf).1, (fork p pf).2.1, (fork p pf).2.2, ord p pf,
          (clean p pf).1,
          fun r hr => ⟨z2.trans_lt ((clean p pf).2 r hr).1, ((clean p pf).2 r hr).2⟩⟩,
        p, pf, _, e, mers⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m3.trans_lt hlt, six, k1, ks,
        above, np, sf,
        fun p pf => ⟨z3.trans_lt (fork p pf).1, (fork p pf).2.1, (fork p pf).2.2, ord p pf,
          (clean p pf).1,
          fun r hr => ⟨z3.trans_lt ((clean p pf).2 r hr).1, ((clean p pf).2 r hr).2⟩⟩,
        p, pf, npr, one⟩
  have bb : B.card ≤ budget := hB
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (hX.trans bb) ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁
      ((Finset.card_union_le ..).trans (Nat.add_le_add hK₂ hK₃))))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R1
