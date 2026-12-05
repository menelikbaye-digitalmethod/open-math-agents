import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3_H1_R1
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-!
For a = 2^t M with M odd, the Fermat number F_t is 2 modulo 3, so some
prime p ≡ 2 (mod 3) occurs to odd multiplicity in F_t. Lifting the exponent
gives v_p(2^a+1) = v_p(F_t) + v_p(M). If v_p(M) is even, the unitary
balance and the evenness of v_p(n) force a distinct odd prime-power
component with odd p-adic valuation in its shift. Both new bounds are
necessary under a bound on 2^t, since p divides F_t. The Fermat divisor
theorem recovers the original bound from the two restricted estimates.

Credit: @strantalis for the parent exponent decomposition and @AlfredMelson
for the preceding seed-lifting reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3_H1_R1_H1_R2


private theorem prime_odd_residue {N : ℕ} (hN : N % 3 = 2) :
    ∃ p ∈ N.primeFactors, p % 3 = 2 ∧ N.factorization p % 2 = 1 := by
  classical
  by_contra! bad
  have hn : N ≠ 0 := by omega
  have nz : ¬ 3 ∣ N := by omega
  have ht (p : ℕ) (hp : p ∈ N.primeFactors) : p ^ N.factorization p ≡ 1 [MOD 3] := by
    have pd := Nat.dvd_of_mem_primeFactors hp
    have pn : p % 3 ≠ 0 := fun e => nz ((Nat.dvd_of_mod_eq_zero e).trans pd)
    by_cases h1 : p % 3 = 1
    · have h : p ≡ 1 [MOD 3] := h1
      simpa using h.pow (N.factorization p)
    · have h2 : p % 3 = 2 := by omega
      have h := bad p hp h2
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.pmod_two_even h2 (by omega)
  have hprod : ∀ (T : Finset ℕ), T ⊆ N.primeFactors → (∏ p ∈ T, p ^ N.factorization p) ≡ 1 [MOD 3] := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert p T h ih =>
      intro hsub
      rw [Finset.prod_insert h]
      simpa using (ht p (hsub (Finset.mem_insert_self _ _))).mul (ih (fun x hx => hsub (Finset.mem_insert_of_mem hx)))
  have endp := hprod N.primeFactors (by rfl)
  rw [← Nat.prod_primeFactors_pow_factorization hn] at endp
  change N % 3 = 1 at endp
  omega

private theorem odd_donor {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2)
    (h2 : 2 ∈ n.primeFactors) (ev : n.factorization p % 2 = 0)
    (bal : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (oddSeed : (1 + 2^n.factorization 2).factorization p % 2 = 1) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ p ∧ (1+q^n.factorization q).factorization p % 2 = 1 := by
  classical
  let D := n.primeFactors.erase 2
  have oddRest : (∑ q ∈ D, (1+q^n.factorization q).factorization p) % 2 = 1 := by
    have he := congrArg (fun x : ℕ => x.factorization p) bal
    change (∏ q ∈ n.primeFactors, (1+q^n.factorization q)).factorization p = (2*n).factorization p at he
    rw [Nat.factorization_prod_apply (fun q _ => by positivity), Nat.factorization_mul (by decide) hn,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)),
      ← Finset.add_sum_erase _ _ h2] at he
    dsimp [D]
    omega
  by_contra! bad
  have heach (q) (hq : q ∈ D) : 2 ∣ (1+q^n.factorization q).factorization p := by
    have h2q := Finset.ne_of_mem_erase hq
    have hq' := Finset.mem_of_mem_erase hq
    by_cases eq : q = p
    · subst q
      have hpos := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos hq'
      have hpp : p ∣ p^n.factorization p := dvd_pow_self p (by omega)
      have hd : ¬ p ∣ 1+p^n.factorization p := fun h => hp.not_dvd_one ((Nat.dvd_add_left hpp).mp h)
      simp [Nat.factorization_eq_zero_of_not_dvd hd]
    · have := bad q hq' h2q eq
      omega
  have h := Finset.dvd_sum heach
  omega

/-- A Fermat divisor with odd multiplicity must be supplied to odd order
by the exponent cofactor or by a shifted odd prime power. -/
private theorem fermat_witness {n t M : ℕ} (hn : n ≠ 0) (ht : 0 < t) (h2 : 2 ∈ n.primeFactors)
    (hm : Odd M) (ha : n.factorization 2 = 2^t*M)
    (allEven : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0)
    (bal : ∏ q ∈ n.primeFactors, (1+q^n.factorization q) = 2*n) :
    ∃ p ∈ (2^(2^t)+1 : ℕ).primeFactors, p % 3 = 2 ∧ (2^(2^t)+1 : ℕ).factorization p % 2 = 1 ∧
      (M.factorization p % 2 = 1 ∨ (M.factorization p % 2 = 0 ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ p ∧ (1+q^n.factorization q).factorization p % 2 = 1)) := by
  classical
  let x : ℕ := 2^(2^t)
  have et : 2^t % 2 = 0 := by obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0); simp [pow_succ]
  have hx3 : x % 3 = 1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.pmod_two_even (by decide) et
  have hf3 : (x+1)%3 = 2 := by omega
  obtain ⟨p,hpf,hp3,hop⟩ := prime_odd_residue hf3
  have hp := Nat.prime_of_mem_primeFactors hpf
  have hdiv := Nat.dvd_of_mem_primeFactors hpf
  have hp2 : p ≠ 2 := by
    rintro rfl
    have he : 2 ∣ x := dvd_pow_self 2 (by positivity : (2:ℕ)^t ≠ 0)
    omega
  refine ⟨p,hpf,hp3,hop,?_⟩
  by_cases hm1 : M.factorization p % 2 = 1
  · exact Or.inl hm1
  · right
    have h0 : M.factorization p % 2 = 0 := by omega
    refine ⟨h0,?_⟩
    have ev : n.factorization p % 2 = 0 := by
      by_cases hpn : p ∣ n
      · exact allEven p (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩) hp3
      · simp [Nat.factorization_eq_zero_of_not_dvd hpn]
    let : Fact p.Prime := ⟨hp⟩
    have hnx : ¬ p ∣ x := fun hd => hp.not_dvd_one ((Nat.dvd_add_right hd).mp hdiv)
    have lte := padicValNat.pow_add_pow (hp.odd_of_ne_two hp2) hdiv hnx hm
    simp only [one_pow] at lte
    have eq : (x^M+1).factorization p = (x+1).factorization p + M.factorization p := by
      simpa only [Nat.factorization_def _ hp] using lte
    apply odd_donor hn hp hp2 h2 ev bal
    rw [ha,pow_mul,add_comm]
    change (x^M+1).factorization p % 2 = 1
    omega

private theorem small_fermat_divisor {t p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2^(2^t)+1) :
    2^t ≤ p := by
  obtain ⟨k,h⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 hd
  have hk : 0 < k := by
    have gt := hp.one_lt
    by_contra! e
    have eq : k = 0 := by omega
    rw [eq, zero_mul, zero_add] at h
    omega
  have le := Nat.le_mul_of_pos_left (2^(t+1)) hk
  rw [pow_succ] at h le
  omega

/-- Bound Fermat divisors occurring to odd multiplicity in both the Fermat number and M. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 0 → (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    ∀ t M : ℕ, Odd M → padicValNat 2 n = 2^t*M →
    ∀ p ∈ (2^(2^t)+1 : ℕ).primeFactors, p % 3 = 2 → (2^(2^t)+1 : ℕ).factorization p % 2 = 1 →
      M.factorization p % 2 = 1 → p ≤ C

/-- If the cofactor multiplicity is even, bound the Fermat divisors supplied to odd multiplicity by an odd prime-power component. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 0 → (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    ∀ t M : ℕ, Odd M → padicValNat 2 n = 2^t*M →
    ∀ p ∈ (2^(2^t)+1 : ℕ).primeFactors, p % 3 = 2 → (2^(2^t)+1 : ℕ).factorization p % 2 = 1 →
      M.factorization p % 2 = 0 →
      (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ p ∧ (1+q^n.factorization q).factorization p % 2 = 1) → p ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3_H1_R1.H1 := by
  rintro ⟨B,boundM⟩ ⟨C,boundQ⟩
  refine ⟨max B C,?_⟩
  intro n unit S rep card irregular no3 parity large simple allEven seed count source mod8 small257 small65537 t M hm ha
  have ht : 0 < t := by
    by_contra! h
    have eq : t = 0 := by omega
    rw [eq,pow_zero,one_mul] at ha
    have hodd := Nat.odd_iff.mp hm
    omega
  have hn := unit.2.ne'
  have hfact := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq n
  have h2 : 2 ∈ n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_two, ?_, hn⟩
    by_contra h
    have hz := Nat.factorization_eq_zero_of_not_dvd h
    omega
  obtain ⟨p,hpf,hp3,hop,hcases⟩ := fermat_witness hn ht h2 hm (hfact.trans ha) allEven (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul unit)
  have hp := Nat.prime_of_mem_primeFactors hpf
  have hd := Nat.dvd_of_mem_primeFactors hpf
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hx : 2 ∣ 2^(2^t) := dvd_pow_self 2 (by positivity)
    omega
  have small := small_fermat_divisor hp hp2 hd
  rcases hcases with h | ⟨h,q⟩
  · exact small.trans ((boundM n unit S rep card irregular no3 parity large simple allEven seed count source mod8 small257 small65537 t M hm ha p hpf hp3 hop h).trans (le_max_left _ _))
  · exact small.trans ((boundQ n unit S rep card irregular no3 parity large simple allEven seed count source mod8 small257 small65537 t M hm ha p hpf hp3 hop h q).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3_H1_R1_H1_R2
