import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R2.H2.R1.H1.R1.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R2.H2.R1.H1.R1.H3
-- Credit: @Minimisthupper

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1_H3_R2


/-! A prime supplying 271 divides neither even-exponent seed. We sieve its
successor using the mandatory simple primes, unique incoming factors and
the abundancy bound. Exactly three small suppliers survive below 166393.
The unitary balance and path bounds come from the ancestor reductions. -/
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q ∈ ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ), q ∣ n) →
    15493 ∣ n → ¬ 487 ∣ n →
    271 ∣ n → ¬ 541 ∣ n →
    18427 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q ∈ ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ), q ∣ n) →
    15493 ∣ n → ¬ 487 ∣ n →
    271 ∣ n → ¬ 541 ∣ n →
    34687 ∣ n → padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q ∈ ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ), q ∣ n) →
    15493 ∣ n → ¬ 487 ∣ n →
    271 ∣ n → ¬ 541 ∣ n →
    36313 ∣ n → padicValNat 2 n ≤ A

def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q ∈ ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ), q ∣ n) →
    15493 ∣ n → ¬ 487 ∣ n →
    271 ∣ n → ¬ 541 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 166393 ≤ p ∧ 271 ∣ p + 1) → padicValNat 2 n ≤ A


lemma no_seed (x t : ℕ) (ht : Even t) : ¬ 271 ∣ 1+x^t := by
  obtain ⟨k,hk⟩ := ht
  intro h
  have hsq : 271 ∣ 1+(x^k)^2 := by simpa [hk,pow_add,pow_two] using h
  have hzero := Nat.mod_eq_zero_of_dvd hsq
  rw [Nat.add_mod,Nat.pow_mod] at hzero
  have tab : ∀ j : Fin 271, (1+j.val^2)%271 ≠ 0 := by decide +kernel
  exact tab ⟨x^k%271,Nat.mod_lt _ (by decide)⟩ (by simpa [Nat.add_mod] using hzero)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem supplier_cases {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (he : n.factorization 17 % 256 = 0) (ha : padicValNat 2 n % 8 = 4)
    (coreN : ∀ q ∈ ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ), q ∣ n)
    (h15493 : 15493 ∣ n) (h271 : 271 ∣ n) (h541 : ¬ 541 ∣ n) :
    18427 ∣ n ∨ 34687 ∣ n ∨ 36313 ∣ n ∨
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 166393 ≤ p ∧ 271 ∣ p + 1 := by
  classical
  have pr : Nat.Prime 17 := by norm_num
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated h.2.ne' rep
  obtain ⟨hP,E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨pr,hzn,h.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({17} : Finset ℕ))
  have hn (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2.1
  have hm (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩⟩,
      by simpa using h17⟩
  let core : Finset ℕ := {15493,271,3,7,11,13,31,43,61,67,103,127}
  have sub : core ⊆ P := by
    intro d hd
    have ok : ∀ d ∈ core, d.Prime ∧ d ≠ 2 ∧ d ≠ 17 := by
      simp only [core, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      norm_num
    obtain ⟨dp,d2,d17⟩ := ok d hd
    apply hm d dp d2 d17
    change d ∈ insert 15493 (insert 271 _) at hd
    rcases Finset.mem_insert.mp hd with rfl | h'
    · exact h15493
    rcases Finset.mem_insert.mp h' with rfl | h'
    · exact h271
    exact coreN d h'
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17^(n.factorization 17) → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc pr).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨close,_,uniq,_,_,_,_,_⟩ := facts hP hK E
  have hp271 := sub (show 271 ∈ core by decide)
  have pc : Nat.Prime 271 := by norm_num
  have hd : 271 ∣ (2^(padicValNat 2 n)+1)*(1+17^(n.factorization 17))* ∏ p ∈ P, (p+1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p : ℕ => p) hp271).mul_left _
  have hd' := (pc.dvd_mul.mp hd).resolve_left (fun h => (pc.dvd_mul.mp h).elim
    (by simpa only [Nat.add_comm] using no_seed 2 _ (Nat.even_iff.mpr (by omega : padicValNat 2 n % 2 = 0)))
    (no_seed 17 _ (Nat.even_iff.mpr (by omega : n.factorization 17 % 2 = 0))))
  obtain ⟨p,hp,hdiv⟩ := (Prime.dvd_finsetProd_iff pc.prime _).mp hd'
  have hpn := hn p hp
  by_cases high : 166393 ≤ p
  · exact Or.inr (Or.inr (Or.inr ⟨p,(hP p hp).1,hpn,high,hdiv⟩))
  let forbidden : Finset ℕ := {3,5,7,11,13,19,29,61,71,107,109,139,157,181,199,241}
  have disallow (d : ℕ) (hd : d ∈ forbidden) : ¬ d ∣ p+1 := by
    intro hdp
    have tabP : ∀ d ∈ forbidden, d.Prime := by
      simp only [forbidden, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      norm_num
    have tabR : ∀ d ∈ forbidden, d ≠ 2 ∧ d ∉ ({17} : Finset ℕ) ∧
        ((d ∉ core ∧ d ≤ 241) ∨ ∃ z ∈ core, d ∣ z+1) := by decide +kernel
    have tab : ∀ d ∈ forbidden, d.Prime ∧ d ≠ 2 ∧ d ∉ ({17} : Finset ℕ) ∧
        ((d ∉ core ∧ d ≤ 241) ∨ ∃ z ∈ core, d ∣ z+1) := fun d hd => ⟨tabP d hd, tabR d hd⟩
    obtain ⟨dpr,d2,d17,⟨out,low⟩ | ⟨z,hz,hzd⟩⟩ := tab d hd
    · have hdP := close d dpr d2 d17 p hp hdp
      apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.lower_kill
        hP pr E (S := insert d core) (Finset.insert_subset hdP sub)
      rw [Finset.prod_insert out]
      have hpos : (0 : ℚ) < d := by exact_mod_cast dpr.pos
      have dle : (d : ℚ) ≤ 241 := by exact_mod_cast low
      have limit : (2:ℚ) ≤ (1+1/241)* ∏ q ∈ core, (1+1/(q:ℚ)) := by
        norm_num [core,Finset.prod_insert,Finset.prod_singleton]
      exact limit.trans (mul_le_mul_of_nonneg_right
        (add_le_add_right (one_div_le_one_div_of_le hpos dle) 1) (Finset.prod_nonneg fun _ _ => by positivity))
    · have eq := uniq d dpr d2 d17 p hp z (sub hz) hdp hzd
      have impossible : ∀ z ∈ core, ¬ 271 ∣ z+1 := by decide
      exact impossible z hz (eq ▸ hdiv)
  obtain ⟨k,hk⟩ := hdiv
  have eq : 271*k-1 = p := by omega
  -- Every other candidate below 166393 has an explicit prime factor below 410.
  have tab : ∀ j : Fin 614, (∀ d ∈ forbidden, ¬ d ∣ 271*j.val) →
      (271*j.val-1 = 541 ∨ 271*j.val-1 = 18427 ∨ 271*j.val-1 = 34687 ∨ 271*j.val-1 = 36313 ∨
        271*j.val-1 ≤ 1 ∨ ∃ f ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409] : List ℕ),
          f ∣ 271*j.val-1 ∧ 1 < f ∧ f < 271*j.val-1) := by
    decide +kernel
  have hpr := (hP p hp).1
  have hh := tab ⟨k,by omega⟩ (fun d hd => by
    show ¬ d ∣ 271*k
    rw [← hk]
    exact disallow d hd)
  dsimp only at hh
  rw [eq] at hh
  rcases hh with rfl | rfl | rfl | rfl | hle | ⟨f, -, hfd, hf1, hfp⟩
  · exact False.elim (h541 hpn)
  · exact Or.inl hpn
  · exact Or.inr (Or.inl hpn)
  · exact Or.inr (Or.inr (Or.inl hpn))
  · exact absurd hpr.two_le (by omega)
  · rcases hpr.eq_one_or_self_of_dvd f hfd with h | h <;> omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1.H3 := by

  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n h rep he ha h3 core h15493 h487 h271 h541
  rcases supplier_cases h rep he ha core h15493 h271 h541 with hq | hq | hq | hq
  · have := hA n h rep he ha h3 core h15493 h487 h271 h541 hq
    omega
  · have := hB n h rep he ha h3 core h15493 h487 h271 h541 hq
    omega
  · have := hC n h rep he ha h3 core h15493 h487 h271 h541 hq
    omega
  · have := hD n h rep he ha h3 core h15493 h487 h271 h541 hq
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1_H3_R2
