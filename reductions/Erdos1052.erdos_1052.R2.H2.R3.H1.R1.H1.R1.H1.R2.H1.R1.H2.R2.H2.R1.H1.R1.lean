import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R1

/-!
# Every branch below the clean fork ends: in a Mersenne leaf or in a new fork

This is H1 of the fork split R1: every fork prime p ∣ h = 2^k·o + 1 has a prime clean half.
Follow one branch p, D p, D² p, … with D x = ordCompl₂(1 + x). For an odd prime x ≥ 3,
D x ≤ (x + 1)/2 < x is odd, so the branch cannot stay prime forever (`branch_ends`): there is a
first n ≥ 1 with Dⁿ p prime and D^(n+1) p not prime. The "chain goes on forever" case is gone.

Proved here:
* Feeding forest (`root_unique`): write w → x when w, x ∈ S and x ∣ D w. Each x has at most one
  parent (`demand_budget`, as x ∤ c), and a seed q ∣ 2^a + 1 has none (it would be counted twice
  in the balance, `half_support`). So every x is reached from at most one seed.
* Exceptional: some Dⁱ p (1 ≤ i ≤ n) lies in the budget set B of R2 (`exceptional_parents`).
  The seed reaches it along q → … → 2^(k+1)·o + 1 → p → D p → … → Dⁱ p, so by `root_unique`
  there are at most |B| such seeds.
* Otherwise the whole branch is clean: every Dⁱ p (i ≤ n) is a large prime of S not dividing
  2^a + 1, and D^(n+1) p is squarefree with such primes (`half_support`).

Left open, at the end of the branch:
* H1: D^(n+1) p = 1, i.e. Dⁿ p is a Mersenne prime (a Mersenne leaf).
* H2: D^(n+1) p is composite (a new fork).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R1_H1_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2

/-- Some branch below the fork ends in a Mersenne leaf: Dⁿ p = 2^j - 1 is prime, n ≥ 1. -/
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
          (∀ p ∈ (2^k*o+1).primeFactors, (ordCompl[2] (1+p)).Prime) ∧
          ∃ p ∈ (2^k*o+1).primeFactors, ∃ n : ℕ, 1 ≤ n ∧
            (∀ i ≤ n, ((fun x => ordCompl[2] (1+x))^[i] p).Prime ∧ (fun x => ordCompl[2] (1+x))^[i] p ∈ S ∧
              max c M < (fun x => ordCompl[2] (1+x))^[i] p ∧ ¬ (fun x => ordCompl[2] (1+x))^[i] p ∣ 2^a+1) ∧
            ∃ j : ℕ, 1 + (fun x => ordCompl[2] (1+x))^[n] p = 2^j)).card ≤ K

/-- Some branch below the fork ends in a new fork: D^(n+1) p is composite, n ≥ 1. -/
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
          (∀ p ∈ (2^k*o+1).primeFactors, (ordCompl[2] (1+p)).Prime) ∧
          ∃ p ∈ (2^k*o+1).primeFactors, ∃ n : ℕ, 1 ≤ n ∧
            (∀ i ≤ n, ((fun x => ordCompl[2] (1+x))^[i] p).Prime ∧ (fun x => ordCompl[2] (1+x))^[i] p ∈ S ∧
              max c M < (fun x => ordCompl[2] (1+x))^[i] p ∧ ¬ (fun x => ordCompl[2] (1+x))^[i] p ∣ 2^a+1) ∧
            ¬ ((fun x => ordCompl[2] (1+x))^[n+1] p).Prime ∧ (fun x => ordCompl[2] (1+x))^[n+1] p ≠ 1 ∧
            Squarefree ((fun x => ordCompl[2] (1+x))^[n+1] p) ∧
            ∀ r ∈ ((fun x => ordCompl[2] (1+x))^[n+1] p).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1)).card ≤ K

theorem mersenne_of_half {p : ℕ} (h : ordCompl[2] (1+p) = 1) :
    1 + p = 2^((1+p).factorization 2) := by
  have := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  rw [h, mul_one] at this
  exact this.symm

/-- A branch of odd halves cannot stay prime forever. -/
theorem branch_ends : ∀ x : ℕ, Odd x → ∃ n : ℕ, ¬ ((fun x => ordCompl[2] (1+x))^[n] x).Prime := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    by_cases px : x.Prime
    · obtain ⟨y, rfl⟩ := hx
      have y1 : 1 ≤ y := by
        have := px.two_le
        omega
      have e : ordCompl[2] (1 + (2*y+1)) = ordCompl[2] (y+1) := by
        have shift : 1 + (2*y+1) = 2^1*(y+1) := by ring
        rw [shift, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
      have lt : ordCompl[2] (1 + (2*y+1)) < 2*y+1 := by
        rw [e]
        have := Nat.ordCompl_le (y+1) 2
        omega
      have hodd : Odd (ordCompl[2] (1 + (2*y+1))) := Nat.odd_iff.mpr (by
        have := Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + (2*y+1) ≠ 0)
        omega)
      obtain ⟨n, hn⟩ := ih _ lt hodd
      exact ⟨n+1, by rw [Function.iterate_succ_apply]; exact hn⟩
    · exact ⟨0, px⟩

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R1.H1 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨M₁, K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨M₂, K₂, hK₂⟩ := h2 c hc hpow
  let M := max M₁ M₂
  let Z := max c M
  let budget := ∑ p ∈ Finset.range (Z+1), (c.factorization p+1)
  refine ⟨M, budget + (K₁ + K₂), ?_⟩
  intro a S
  dsimp only
  intro ha ht card box hp bal
  specialize hK₁ a S ha ht card box hp bal
  specialize hK₂ a S ha ht card box hp bal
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
          (∀ p ∈ (2^k*o+1).primeFactors, (ordCompl[2] (1+p)).Prime) ∧
          ∃ p ∈ (2^k*o+1).primeFactors, ∃ n : ℕ, 1 ≤ n ∧
            (∀ i ≤ n, ((fun x => ordCompl[2] (1+x))^[i] p).Prime ∧ (fun x => ordCompl[2] (1+x))^[i] p ∈ S ∧
              max c M₁ < (fun x => ordCompl[2] (1+x))^[i] p ∧ ¬ (fun x => ordCompl[2] (1+x))^[i] p ∣ 2^a+1) ∧
            ∃ j : ℕ, 1 + (fun x => ordCompl[2] (1+x))^[n] p = 2^j)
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
          (∀ p ∈ (2^k*o+1).primeFactors, (ordCompl[2] (1+p)).Prime) ∧
          ∃ p ∈ (2^k*o+1).primeFactors, ∃ n : ℕ, 1 ≤ n ∧
            (∀ i ≤ n, ((fun x => ordCompl[2] (1+x))^[i] p).Prime ∧ (fun x => ordCompl[2] (1+x))^[i] p ∈ S ∧
              max c M₂ < (fun x => ordCompl[2] (1+x))^[i] p ∧ ¬ (fun x => ordCompl[2] (1+x))^[i] p ∣ 2^a+1) ∧
            ¬ ((fun x => ordCompl[2] (1+x))^[n+1] p).Prime ∧ (fun x => ordCompl[2] (1+x))^[n+1] p ≠ 1 ∧
            Squarefree ((fun x => ordCompl[2] (1+x))^[n+1] p) ∧
            ∀ r ∈ ((fun x => ordCompl[2] (1+x))^[n+1] p).primeFactors, max c M₂ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1)
  change A₁.card ≤ K₁ at hK₁
  change A₂.card ≤ K₂ at hK₂
  have pc : c ≤ Z := le_max_left ..
  have z1 : max c M₁ ≤ Z := max_le pc ((le_max_left M₁ M₂).trans (le_max_right ..))
  have z2 : max c M₂ ≤ Z := max_le pc ((le_max_right M₁ M₂).trans (le_max_right ..))
  have m1 : max 29 (max c M₁) ≤ max 29 (max c M) :=
    max_le_max_left 29 (max_le_max_left c (le_max_left M₁ M₂))
  have m2 : max 29 (max c M₂) ≤ max 29 (max c M) :=
    max_le_max_left 29 (max_le_max_left c (le_max_right M₁ M₂))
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
  -- the feeding forest
  let E := fun w x : ℕ => w ∈ S ∧ x ∈ S ∧ x ∣ d w
  have par (x w₁ w₂ : ℕ) (xs : x ∈ S) (s1 : w₁ ∈ S) (s2 : w₂ ∈ S)
      (d1 : x ∣ d w₁) (d2 : x ∣ d w₂) : w₁ = w₂ := by
    have nc : ¬ x ∣ c := fun h => (hp x xs).2 (dvd_mul_of_dvd_right h _)
    have one := demand_budget hc.pos.ne' prime pos div (prime x xs)
    rw [Nat.factorization_eq_zero_of_not_dvd nc] at one
    have le1 : (S.filter (fun r => x ∣ d r)).card ≤ 1 := by
      split at one <;> omega
    exact Finset.card_le_one.mp le1 _ (Finset.mem_filter.mpr ⟨s1, d1⟩) _
      (Finset.mem_filter.mpr ⟨s2, d2⟩)
  have fed (q w : ℕ) (qs : q ∈ S) (qd : q ∣ 2^a+1) (qz : Z < q) (ws : w ∈ S)
      (h : q ∣ d w) : False := by
    have sep : (2^a+1) * q ∣ c * ∏ p ∈ S, p :=
      (Nat.mul_dvd_mul_left _ h).trans (separate w ws)
    have big : ∀ p ∈ q.primeFactors, c ≤ Z ∧ Z < p := by
      intro p hp'
      rw [(prime q qs).primeFactors, Finset.mem_singleton] at hp'
      exact ⟨pc, hp' ▸ qz⟩
    have := (half_support (seed := 2^a+1) (h := q) hc.pos.ne' (by positivity)
      (prime q qs).ne_zero prime sep big).2 q
      (Nat.mem_primeFactors.mpr ⟨prime q qs, dvd_refl _, (prime q qs).ne_zero⟩)
    exact this.2.2 qd
  have root_unique : ∀ q₁ x : ℕ, Relation.ReflTransGen E q₁ x →
      q₁ ∈ S → q₁ ∣ 2^a+1 → Z < q₁ →
      ∀ q₂ : ℕ, Relation.ReflTransGen E q₂ x → q₂ ∈ S → q₂ ∣ 2^a+1 → Z < q₂ → q₁ = q₂ := by
    intro q₁ x hx
    induction hx with
    | refl =>
      intro s1 d1 z1' q₂ h2 _ _ _
      rcases Relation.ReflTransGen.cases_tail h2 with h | ⟨w, -, e⟩
      · exact h
      · exact (fed q₁ w s1 d1 z1' e.1 e.2.2).elim
    | @tail w x' _ hwx ih =>
      intro s1 d1 z1' q₂ h2 s2 d2 z2'
      rcases Relation.ReflTransGen.cases_tail h2 with h | ⟨w', hw', e⟩
      · subst h
        exact (fed x' w s2 d2 z2' hwx.1 hwx.2.2).elim
      · have := par x' w w' hwx.2.1 hwx.1 e.1 hwx.2.2 e.2.2
        subst this
        exact ih s1 d1 z1' q₂ hw' s2 d2 z2'
  let X := S.filter (fun q => q ∣ 2^a+1 ∧ Z < q ∧ ∃ x ∈ B, Relation.ReflTransGen E q x)
  have hX : X.card ≤ B.card := by
    apply Finset.card_le_card_of_forall_subsingleton (fun q x => Relation.ReflTransGen E q x)
    · intro q hq
      obtain ⟨-, -, -, x, xB, hr⟩ := Finset.mem_filter.mp hq
      exact ⟨x, xB, hr⟩
    · intro x _ y hy z hz
      obtain ⟨yX, ry⟩ := hy
      obtain ⟨zX, rz⟩ := hz
      obtain ⟨ys, yd, yz, -⟩ := Finset.mem_filter.mp yX
      obtain ⟨zs, zd, zz, -⟩ := Finset.mem_filter.mp zX
      exact root_unique y x ry ys yd yz z rz zs zd zz
  have incl : S.filter (fun q => q ∣ F ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            (∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∀ p ∈ (2^k*o+1).primeFactors, (ordCompl[2] (1+p)).Prime)
        ⊆ X ∪ (A₁ ∪ A₂) := by
    intro q qh
    obtain ⟨qs, qf, s, o, k, oodd, qo, hs, hlt, six, k1, ks, above, np, sf, fork, hprime⟩ :=
      Finset.mem_filter.mp qh
    have rs := above (k+1) (by omega) (by omega)
    have kodd : Odd (2^k*o+1) := by
      apply Even.add_one
      exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right o
    have half : d (2^(k+1)*o+1) = 2^k*o+1 := odd_half kodd
    have qz : Z < q := by
      have : 2^s*o ≤ 2^(s+29)*o :=
        Nat.mul_le_mul_right o (Nat.pow_le_pow_right (by norm_num) (by omega))
      have : Z ≤ max 29 (max c M) := le_max_right ..
      omega
    -- the seed reaches every fork prime
    have reach_chain : ∀ l : ℕ, l ≤ s+28-k →
        Relation.ReflTransGen E q (2^(s+29-l)*o+1) := by
      intro l
      induction l with
      | zero =>
        intro _
        rw [Nat.sub_zero, ← qo]
      | succ l ih =>
        intro hl
        refine (ih (by omega)).tail ⟨above _ (by omega) (by omega),
          above _ (by omega) (by omega), ?_⟩
        have lodd : Odd (2^(s+29-(l+1))*o+1) := by
          apply Even.add_one
          exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right o
        have ex : s+29-l = (s+29-(l+1))+1 := by omega
        show 2^(s+29-(l+1))*o+1 ∣ ordCompl[2] (1 + (2^(s+29-l)*o+1))
        rw [ex, odd_half lodd]
    have reach_r : Relation.ReflTransGen E q (2^(k+1)*o+1) := by
      have := reach_chain (s+28-k) le_rfl
      have e : s+29-(s+28-k) = k+1 := by omega
      rwa [e] at this
    have hne : 2^k*o+1 ≠ 1 := by
      have : 0 < 2^k*o := Nat.mul_pos (by positivity) oodd.pos
      omega
    obtain ⟨p, pp, pdv⟩ := Nat.exists_prime_and_dvd hne
    have pf : p ∈ (2^k*o+1).primeFactors := Nat.mem_primeFactors.mpr ⟨pp, pdv, by omega⟩
    have reach_p : Relation.ReflTransGen E q p := reach_r.tail ⟨rs, (fork p pf).2.1, by
      show p ∣ d (2^(k+1)*o+1)
      rw [half]
      exact pdv⟩
    -- the branch below p ends
    have exN : ∃ n : ℕ, ¬ (d^[n] p).Prime :=
      branch_ends p (pp.odd_of_ne_two (odd p (fork p pf).2.1))
    have hN : ¬ (d^[Nat.find exN] p).Prime := Nat.find_spec exN
    have hmin : ∀ i < Nat.find exN, (d^[i] p).Prime :=
      fun i hi => not_not.mp (Nat.find_min exN hi)
    have N0 : Nat.find exN ≠ 0 := by
      intro h0
      rw [h0] at hN
      exact hN pp
    have N1 : Nat.find exN ≠ 1 := by
      intro h0
      rw [h0] at hN
      exact hN (hprime p pf)
    obtain ⟨n, hn⟩ : ∃ n, Nat.find exN = n+1 := ⟨Nat.find exN - 1, by omega⟩
    have n1 : 1 ≤ n := by omega
    have primeAt (i : ℕ) (hi : i ≤ n) : (d^[i] p).Prime := hmin i (by omega)
    have hN' : ¬ (d^[n+1] p).Prime := hn ▸ hN
    have cl : ∀ i : ℕ, 1 ≤ i → i ≤ n → (∀ j, 1 ≤ j → j < i → d^[j] p ∉ B) →
        d^[i] p ∈ S ∧ Z < d^[i] p ∧ ¬ d^[i] p ∣ 2^a+1 := by
      intro i
      induction i with
      | zero => intro h; omega
      | succ i ih =>
        intro _ hi hB'
        rcases Nat.eq_zero_or_pos i with rfl | ipos
        · have mem : d p ∈ (d p).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hprime p pf, dvd_refl _, (hprime p pf).ne_zero⟩
          have := (fork p pf).2.2.2.2.2 (d p) mem
          exact ⟨this.2.1, this.1, this.2.2⟩
        · obtain ⟨s', -, -⟩ := ih ipos (by omega) (fun j j1 jl => hB' j j1 (by omega))
          have nb : d^[i] p ∉ B := hB' i ipos (by omega)
          have cleanH := half_support (seed := 2^a+1) (h := d (d^[i] p)) hc.pos.ne'
            (by positivity) (pos _ s') prime (separate _ s')
            (fun r hr => ⟨pc, hclean _ s' nb r hr⟩)
          have pr : (d^[i+1] p).Prime := primeAt (i+1) hi
          rw [Function.iterate_succ_apply'] at pr ⊢
          have mem := Nat.mem_primeFactors.mpr ⟨pr, dvd_refl _, pr.ne_zero⟩
          obtain ⟨z', s'', n''⟩ := cleanH.2 _ mem
          exact ⟨s'', z', n''⟩
    by_cases ex : ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ d^[i] p ∈ B
    · apply Finset.mem_union_left
      have hi0 := Nat.find_spec ex
      have avoid : ∀ j, 1 ≤ j → j < Nat.find ex → d^[j] p ∉ B :=
        fun j j1 jl hj => Nat.find_min ex jl ⟨j1, by omega, hj⟩
      have reach : ∀ i : ℕ, i ≤ Nat.find ex → Relation.ReflTransGen E q (d^[i] p) := by
        intro i
        induction i with
        | zero => intro _; exact reach_p
        | succ i ih =>
          intro hi
          have Si : d^[i] p ∈ S := by
            rcases Nat.eq_zero_or_pos i with h0 | ipos
            · rw [h0]
              exact (fork p pf).2.1
            · exact (cl i ipos (by omega) (fun j j1 jl => avoid j j1 (by omega))).1
          have Si1 : d^[i+1] p ∈ S :=
            (cl (i+1) (by omega) (by omega) (fun j j1 jl => avoid j j1 (by omega))).1
          refine (ih (by omega)).tail ⟨Si, Si1, ?_⟩
          rw [Function.iterate_succ_apply']
      exact Finset.mem_filter.mpr ⟨qs, qf.trans Fdvd, qz, _, hi0.2.2, reach _ le_rfl⟩
    apply Finset.mem_union_right
    push Not at ex
    have clAll (i : ℕ) (i1 : 1 ≤ i) (hi : i ≤ n) :=
      cl i i1 hi (fun j j1 jl => ex j j1 (by omega))
    have dataAt (i : ℕ) (hi : i ≤ n) :
        (d^[i] p).Prime ∧ d^[i] p ∈ S ∧ Z < d^[i] p ∧ ¬ d^[i] p ∣ 2^a+1 := by
      rcases Nat.eq_zero_or_pos i with h0 | ipos
      · rw [h0]
        exact ⟨pp, (fork p pf).2.1, (fork p pf).1, (fork p pf).2.2.1⟩
      · exact ⟨primeAt i hi, clAll i ipos hi⟩
    have Sn := (clAll n n1 le_rfl).1
    have endClean := half_support (seed := 2^a+1) (h := d (d^[n] p)) hc.pos.ne'
      (by positivity) (pos _ Sn) prime (separate _ Sn)
      (fun r hr => ⟨pc, hclean _ Sn (ex n n1 le_rfl) r hr⟩)
    rw [Function.iterate_succ_apply'] at hN'
    by_cases one : d (d^[n] p) = 1
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m1.trans_lt hlt, six, k1, ks,
        above, np, sf,
        fun p pf => ⟨z1.trans_lt (fork p pf).1, (fork p pf).2.1, (fork p pf).2.2.1,
          (fork p pf).2.2.2.1, (fork p pf).2.2.2.2.1,
          fun r hr => ⟨z1.trans_lt ((fork p pf).2.2.2.2.2 r hr).1,
            ((fork p pf).2.2.2.2.2 r hr).2⟩⟩, hprime,
        p, pf, n, n1,
        fun i hi => ⟨(dataAt i hi).1, (dataAt i hi).2.1, z1.trans_lt (dataAt i hi).2.2.1,
          (dataAt i hi).2.2.2⟩, _, mersenne_of_half one⟩
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m2.trans_lt hlt, six, k1, ks,
        above, np, sf,
        fun p pf => ⟨z2.trans_lt (fork p pf).1, (fork p pf).2.1, (fork p pf).2.2.1,
          (fork p pf).2.2.2.1, (fork p pf).2.2.2.2.1,
          fun r hr => ⟨z2.trans_lt ((fork p pf).2.2.2.2.2 r hr).1,
            ((fork p pf).2.2.2.2.2 r hr).2⟩⟩, hprime,
        p, pf, n, n1,
        fun i hi => ⟨(dataAt i hi).1, (dataAt i hi).2.1, z2.trans_lt (dataAt i hi).2.2.1,
          (dataAt i hi).2.2.2⟩, ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨hN', one, endClean.1,
        fun r hr => ⟨z2.trans_lt (endClean.2 r hr).1, (endClean.2 r hr).2⟩⟩
  have bb : B.card ≤ budget := hB
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (hX.trans bb) ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁ hK₂))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R1_H1_R1
