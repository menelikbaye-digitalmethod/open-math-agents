import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R3.H3.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R3.H3
-- Credit: @PianothShaveck; prime extraction after @ChristFollower873461.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3_H3_R1

def H1 : Prop :=
  ∀ e : ℕ, 2 ≤ e → Even e → 3 ^ e ≠ 9 →
    (1 + 3 ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    {a : ℕ | 5 ≤ a ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 3 ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + 3 ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 3 ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * 3 ^ e * (∏ p ∈ S, p) ∧
        (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card *
          ((S.filter (fun t => ordCompl[2] (1 + t) = 1)).card + 3) ≤ 2 * (a + 1) ∧
        ∀ p ∈ S, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r = 3 ∨ r ∈ S}.Finite

def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
    (1 + q ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    q ≠ 3 → (∃ T : Finset ℕ,
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q^e → r ∈ T) ∧
      (∀ p ∈ T, p % 3 ≠ 2) ∧
      ∀ p ∈ T, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1+p → r = q ∨ r ∈ T) →
    {a : ℕ | 5 ≤ a ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) ∧
        (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card *
          ((S.filter (fun t => ordCompl[2] (1 + t) = 1)).card + 3) ≤ 2 * (a + 1) ∧
        ∀ p ∈ S, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r = q ∨ r ∈ S}.Finite

def H3 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
    (1 + q ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    q % 12 = 5 → ¬ (∃ T : Finset ℕ,
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q^e → r ∈ T) ∧
      (∀ p ∈ T, p % 3 ≠ 2) ∧
      ∀ p ∈ T, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1+p → r = q ∨ r ∈ T) →
    {a : ℕ | Even a ∧ q ∣ 1 + 2^a ∧ 5 ≤ a ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) ∧
        (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card *
          ((S.filter (fun t => ordCompl[2] (1 + t) = 1)).card + 3) ≤ 2 * (a + 1) ∧
        ∀ p ∈ S, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r = q ∨ r ∈ S}.Finite

theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

private theorem simple_budget {q e a r : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q)
    (ps : ∀ p ∈ S, Nat.Prime p)
    (bal : (1+2^a)*(1+q^e)*(∏ p ∈ S, (1+p)) = 2^(a+1)*q^e*(∏ p ∈ S,p)) :
    ¬ r^2 ∣ (1+2^a)*((1+q^e)*(∏ p ∈ S, (1+p))) := by
  rw [← mul_assoc, bal]
  intro h
  have cop : Nat.Coprime (r^2) (2^(a+1)*q^e) :=
    (((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_left 2 |>.pow_right _).mul_right
      ((((Nat.coprime_primes hr hq).mpr hrq).pow_left 2).pow_right _)
  have sq : Squarefree (∏ p ∈ S, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp t ht ne => ?_)
      (fun p hp => (ps p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (ps p hp) (ps t ht)).mpr ne)
  exact hr.not_isUnit (sq r (by simpa [pow_two] using cop.dvd_of_dvd_mul_left h))

theorem forced_core_exception {q e : ℕ} (hq : q.Prime) (hn : q ≠ 2) (q3 : q ≠ 3)
    (dirty : ¬ (∃ T : Finset ℕ,
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q^e → r ∈ T) ∧
      (∀ p ∈ T, p % 3 ≠ 2) ∧
      ∀ p ∈ T, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1+p → r = q ∨ r ∈ T)) {a : ℕ} {S : Finset ℕ} (ha : 5 ≤ a)
      (ps : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ q)
      (binary : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1+2^a → r ∈ S)
      (seed : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1+q^e → r ∈ S)
      (bal : (1+2^a)*(1+q^e)*(∏ p ∈ S, (1+p)) = 2^(a+1)*q^e*(∏ p ∈ S,p))
      (cl : ∀ p ∈ S, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1+p → r = q ∨ r ∈ S) :
      q % 12 = 5 ∧ Even a ∧ q ∣ 1+2^a := by
    let C := (1+q^e)*(∏ p ∈ S, (1+p))
    let T := S.filter (fun p => p ∣ C)
    have dshift (p) (hp : p ∈ S) : 1+p ∣ C :=
      (Finset.dvd_prod_of_mem (fun x : ℕ => 1+x) hp).trans (dvd_mul_left _ _)
    have budget := fun r (hr : Nat.Prime r) (h2' : r ≠ 2) (hrq : r ≠ q) =>
      simple_budget hq hr h2' hrq (fun p hp => (ps p hp).1) bal
    obtain ⟨r,ht,hres⟩ : ∃ r ∈ T, r % 3 = 2 := by
      by_contra! no
      apply dirty
      refine ⟨T, fun r pr n2 nq hd => Finset.mem_filter.mpr
        ⟨seed r pr n2 nq hd,hd.trans (dvd_mul_right _ _)⟩, no, ?_⟩
      intro p hp r pr lb hd
      exact (cl p (Finset.mem_filter.mp hp).1 r pr lb hd).imp_right
        (fun h => Finset.mem_filter.mpr ⟨h,hd.trans (dshift p (Finset.mem_filter.mp hp).1)⟩)
    obtain ⟨hr,dr⟩ := Finset.mem_filter.mp ht
    have three : 3 ∣ 1+r := by omega
    have d3 := three.trans (dshift r hr)
    have n3 : ¬3 ∣ 1+2^a := fun h => budget 3 (by decide) (by decide) (Ne.symm q3)
      (by simpa [pow_two] using Nat.mul_dvd_mul h d3)
    have np : ¬3 ∣ 2^a := fun h => (by decide : ¬3 ∣ 2) ((Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3)) h)
    have res : (1+2^a)%3 = 2 := by omega
    obtain ⟨u,hu,du,ru⟩ := exists_prime_mod3 _ res
    have u2 : u ≠ 2 := by
      rintro rfl
      have := dvd_pow_self 2 (by omega : a ≠ 0)
      omega
    by_cases uq : u = q
    · subst u
      have evenA : Even a := by
        rcases Nat.even_or_odd a with h | ⟨k,rfl⟩
        · exact h
        · rw [pow_succ, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod (2^2) k,
              show (2:ℕ)^2%3=1 by decide, one_pow] at res
          omega
      obtain ⟨k,hk⟩ := evenA
      have eqB : 1+2^a = (2^k)^2 + 1^2 := by rw [hk,pow_add,pow_two]; simp [add_comm]
      have nq4 := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
        (Nat.mem_primeFactors.mpr ⟨hq,du,by positivity⟩)
        (ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime eqB (Nat.coprime_one_right _))
      have oddq := hq.odd_of_ne_two hn
      obtain ⟨j,hj⟩ := oddq
      exact ⟨by omega,⟨k,hk⟩,du⟩
    exfalso
    have us := binary u hu u2 uq du
    by_cases ur : u = r
    · subst u
      exact budget r (ps r hr).1 (ps r hr).2.1 (ps r hr).2.2
        (by simpa [pow_two] using Nat.mul_dvd_mul du dr)
    have sub : ({u,r} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have pair := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => 1+p) sub
    have du3 : 3 ∣ 1+u := by omega
    have dd : 3^2 ∣ ∏ p ∈ ({u,r} : Finset ℕ), (1+p) := by
      simpa [pow_two,ur] using Nat.mul_dvd_mul du3 three
    exact budget 3 (by decide) (by decide) (Ne.symm q3)
      (((dd.trans pair).trans (dvd_mul_left _ _)).trans (dvd_mul_left _ _))

/-- The chain 7321 → 523 → 131 spends an inert prime before the binary seed.
This includes every core 11^(4k) for odd k. -/
theorem family_exclusion {q k a : ℕ} {S : Finset ℕ} (hq : q.Prime)
    (q2 : q ≠ 2) (q3 : q ≠ 3) (q12 : q % 12 ≠ 5)
    (base : q ≡ 11 [MOD 7321]) (hk : Odd k) (ha : 5 ≤ a)
    (ps : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ q)
    (binary : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1+2^a → r ∈ S)
    (seed : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1+q^(4*k) → r ∈ S)
    (bal : (1+2^a)*(1+q^(4*k))*(∏ p ∈ S, (1+p)) =
      2^(a+1)*q^(4*k)*(∏ p ∈ S,p))
    (cl : ∀ p ∈ S, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1+p → r = q ∨ r ∈ S) : False := by
  apply q12
  apply (forced_core_exception hq q2 q3 _ ha ps binary seed bal cl).1
  rintro ⟨T,roots,clean,closed⟩
  have initial : 7321 ∣ q^4 + 1 := Nat.modEq_zero_iff_dvd.mp
    (((base.pow 4).add_right 1).trans (by decide))
  have hit : 7321 ∣ 1+q^(4*k) := by
    simpa [pow_mul,add_comm] using initial.trans (hk.nat_add_dvd_pow_add_pow (q^4) 1)
  change q % 7321 = 11 % 7321 at base
  have first := roots 7321 (by norm_num1) (by decide) (by rintro rfl; norm_num at base) hit
  have second := (closed 7321 first 523 (by norm_num1) (by decide) (by decide)).resolve_left
    (by rintro rfl; norm_num at base)
  have last := (closed 523 second 131 (by decide) (by decide) (by decide)).resolve_left
    (by rintro rfl; norm_num at base)
  exact clean 131 last (by decide)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3.H3 := by
  classical
  intro h1 h2 h3 q e hq hn he ev nine four sq
  by_cases q3 : q = 3
  · subst q
    exact h1 e he ev nine four sq
  by_cases clean : ∃ T : Finset ℕ,
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q^e → r ∈ T) ∧
      (∀ p ∈ T, p % 3 ≠ 2) ∧
      ∀ p ∈ T, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1+p → r = q ∨ r ∈ T
  · exact h2 q e hq hn he ev nine four sq q3 clean
  by_cases rq : q%12 = 5
  · apply (h3 q e hq hn he ev nine four sq rq clean).subset
    intro a h
    have original := h
    obtain ⟨ha,_,_,S,_,_,ps,b,c,bal,_,cl⟩ := h
    obtain ⟨_,res,dvd⟩ := forced_core_exception hq hn q3 clean ha ps b c bal cl
    exact ⟨res,dvd,original⟩
  · apply Set.finite_empty.subset
    rintro a ⟨ha,_,_,S,_,_,ps,b,c,bal,_,cl⟩
    exact (rq (forced_core_exception hq hn q3 clean ha ps b c bal cl).1).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3_H3_R1
